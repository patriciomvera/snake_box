import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737416605713) (lf 118211594469526) (lf 3391859)) (node (lf 114909770817677) (lf 12282388631) (lf 66528037642343) (lf 117660629778496)) (node (lf 6107127827) (lf 11806492703664571285536) (lf 134706416484532) (lf 6107127827)) (node (lf 819750800968704134) (lf 183623811153990) (lf 3359031) (lf 819750800968704134))) (node (node (lf 11208417415) (lf 106114751733905) (lf 136903762026649) (lf 3506559)) (node (lf 14161240211) (lf 136902151184567) (lf 15906660523) (lf 1884262)) (node (lf 121506572181645) (lf 5839052807) (lf 8658034801) (lf 121506572181645)) (node (lf 15637815465) (lf 131955422724240) (lf 3506497) (lf 15637815465))) (node (node (lf 10403029131) (lf 133602810945683) (lf 6241869853) (lf 102264782405656)) (node (lf 5838659591) (lf 1414163272303001642) (lf 13577380161132188991568) (lf 5838659591)) (node (lf 1318945) (lf 14564335817) (lf 3514795) (lf 1318945)) (node (lf 4094009387) (lf 133605092909203) (lf 3539279) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 12416622741) (lf 1585337443484827680) (lf 1425454)) (node (lf 119307280507017) (lf 103916399599773) (lf 134706483585203) (lf 119307280507017)) (node (lf 160532187676712) (lf 6241787981) (lf 3260709) (lf 160532187676712)) (node (lf 1360113478899417126) (lf 14564368533) (lf 3162467) (lf 1360113478899417126)))) (node (node (node (lf 9799024774) (lf 62126769446929) (lf 8120901719) (lf 3252619)) (node (lf 7674638256168252850312) (lf 66524279136309) (lf 136905372803303) (lf 136352327729216)) (node (lf 85232590957988797898440714) (lf 12953526433) (lf 13872528070710125199448) (lf 85232590957988797898440714)) (node (lf 1384489) (lf 1712209) (lf 3506487) (lf 1384489))) (node (node (lf 84122371432583) (lf 7084346957107568115856) (lf 1794139) (lf 95667175669776)) (node (lf 117108525703317) (lf 106115288703129) (lf 15839346858) (lf 2031736)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 8657969217) (lf 8117414157133615939732)) (node (lf 1400875) (lf 50033618214931) (lf 3227973) (lf 1400875))) (node (node (lf 13624270987) (lf 1089973376486105234) (lf 121510733455517) (lf 126454038577176)) (node (lf 100615582834823) (lf 12685107371) (lf 132507057856689) (lf 100615582834823)) (node (lf 4362346521) (lf 15638012041) (lf 3457297) (lf 4362346521)) (node (lf 11879686315) (lf 1089990970819895442) (lf 3490135) (lf 11879686315))) (node (node (lf 3154255887) (lf 16443154581) (lf 16309346531) (lf 119858981978166)) (node (lf 119309428007061) (lf 1581243) (lf 134156727763122) (lf 119309428007061)) (node (lf 12081004712) (lf 15906480331) (lf 3211559) (lf 12081004712)) (node (lf 11879702699) (lf 48934106587207) (lf 3457383) (lf 11879702699)))) (node (node (node (lf 4764852231) (lf 132503030849709) (lf 8120901705) (lf 3187075)) (node (lf 5570256915) (lf 66524279136297) (lf 136904835915945) (lf 136353804124246)) (node (lf 120409073868939) (lf 1679561) (lf 136905641238745) (lf 120409073868939)) (node (lf 7046832169) (lf 663569) (lf 3522875) (lf 7046832169))) (node (node (lf 110512261243017) (lf 63225610018867) (lf 1558295504352788506) (lf 117657408552976)) (node (lf 1677910035) (lf 136902151184553) (lf 200118431744044) (lf 1677910035)) (node (lf 2214813719) (lf 5973286983) (lf 3195139) (lf 2214813719)) (node (lf 1342104577746755594) (lf 120410953392339) (lf 3342663) (lf 1342104577746755594))) (node (node (lf 7453250302387237781643) (lf 4094107701) (lf 121510666272924) (lf 102265050841116)) (node (lf 118209782145159) (lf 846779546229620890) (lf 132506722107568) (lf 118209782145159)) (node (lf 4362346525) (lf 6107521035) (lf 3408159) (lf 4362346525)) (node (lf 15906250925) (lf 6241853525) (lf 3244381) (lf 15906250925))) (node (node (lf 122887) (lf 31339772698647) (lf 1612345848116068390) (lf 1490998)) (node (lf 7969822190145161576596) (lf 1532079) (lf 66528306159669) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 14027432077) (lf 3326251) (lf 56628540203047)) (node (lf 1450033) (lf 1540278906820018198) (lf 3309929) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 132503030849681) (lf 119311441764505) (lf 3383707)) (node (lf 10403111059) (lf 66524816023593) (lf 132506789159081) (lf 136354072559706)) (node (lf 981886983751221386) (lf 1630279) (lf 136905574121656) (lf 981886983751221386)) (node (lf 11342766217) (lf 132505178579089) (lf 3350935) (lf 11342766217))) (node (node (lf 2885804043) (lf 63225610002451) (lf 120410617757850) (lf 136349106503696)) (node (lf 47832447000599) (lf 1531963) (lf 132507057627309) (lf 47832447000599)) (node (lf 157232310468630) (lf 14027399367) (lf 3326211) (lf 157232310468630)) (node (lf 11745452171) (lf 120410819158163) (lf 3359055) (lf 11745452171))) (node (node (lf 112710479093899) (lf 12685058227) (lf 1585337443753328720) (lf 131951865233436)) (node (lf 101715094462613) (lf 35738222026781) (lf 1666395641519816754) (lf 101715094462613)) (node (lf 106113677893777) (lf 14698504331) (lf 3522847) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 3440993) (lf 8707709976289488486540))) (node (node (lf 95667176464518) (lf 1396146674501730326) (lf 127558852821158) (lf 126456320278586)) (node (lf 1269787) (lf 35738222010417) (lf 136905641320629) (lf 1269787)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 3522863) (lf 100616656707719)) (node (lf 62125695688745) (lf 118761685926086) (lf 3285391) (lf 62125695688745))))) (node (node (node (node (lf 1138823) (lf 62126769446957) (lf 1777753) (lf 3424627)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 13282160193960348811304) (lf 119859653066816)) (node (lf 3959644171) (lf 11806492703664302850080) (lf 136355885252788) (lf 3959644171)) (node (lf 1035927981531660455) (lf 183623811153934) (lf 3408183) (lf 1035927981531660455))) (node (node (lf 13355901063) (lf 132504104607913) (lf 136903761928345) (lf 3539327)) (node (lf 14161436819) (lf 101717107875993) (lf 15839543498) (lf 136355548954736)) (node (lf 121508719730837) (lf 6912794631) (lf 1056889) (lf 121508719730837)) (node (lf 15637881001) (lf 1728595) (lf 3522881) (lf 15637881001))) (node (node (lf 11476770955) (lf 133602945163411) (lf 6241820701) (lf 105563317338136)) (node (lf 5838921751) (lf 1414163272303001626) (lf 13577380161132188991536) (lf 5838921751)) (node (lf 2214830105) (lf 15638077641) (lf 3547567) (lf 2214830105)) (node (lf 4094042157) (lf 133605361344659) (lf 3342675) (lf 4094042157))) (node (node (lf 1171471) (lf 16443187381) (lf 1859683) (lf 102266795671606)) (node (lf 119309428007063) (lf 106115557138589) (lf 133605898215603) (lf 119309428007063)) (node (lf 1417385) (lf 7315628109) (lf 3309861) (lf 1417385)) (node (lf 1360113478899417102) (lf 16443482325) (lf 3309923) (lf 1360113478899417102)))) (node (node (node (lf 1105927) (lf 91882494582086001678942224) (lf 5973401625) (lf 3375481)) (node (lf 7674638256168252833928) (lf 35737953558569) (lf 132506789404873) (lf 1572928)) (node (lf 120407060603027) (lf 12953460897) (lf 13872528070710125199416) (lf 120407060603027)) (node (lf 3288670247) (lf 663629) (lf 3522871) (lf 3288670247))) (node (node (lf 92919001325703) (lf 8855234388183685070992) (lf 51133398212635) (lf 100065222246416)) (node (lf 954862087250813074) (lf 136902151184565) (lf 129757540335786) (lf 954862087250813074)) (node (lf 8117414157133615939724) (lf 127008023044231) (lf 1056833) (lf 8117414157133615939724)) (node (lf 32438747504683) (lf 63227757748243) (lf 3293509) (lf 32438747504683))) (node (node (lf 11476885643) (lf 1089973376620322962) (lf 121510733389981) (lf 131951596797976)) (node (lf 118207768879239) (lf 12550824107) (lf 132506990739664) (lf 118207768879239)) (node (lf 270361) (lf 8560262142083443769480) (lf 3211543) (lf 270361)) (node (lf 12684992683) (lf 5973385299) (lf 3539287) (lf 12684992683))) (node (node (lf 3154239499) (lf 9002857885867424759956) (lf 16242229475) (lf 126456051843126)) (node (lf 119309428007049) (lf 1581239) (lf 133605831098546) (lf 119309428007049)) (node (lf 1368103) (lf 13758980237) (lf 3309863) (lf 1368103)) (node (lf 11879702695) (lf 1540279456911474758) (lf 3539303) (lf 11879702695)))) (node (node (node (lf 2617434119) (lf 106114751783081) (lf 5973286937) (lf 3219847)) (node (lf 5570453523) (lf 66524279136281) (lf 128108608430249) (lf 1753174)) (node (lf 837755303000948874) (lf 1745097) (lf 136905641107641) (lf 837755303000948874)) (node (lf 7046897705) (lf 7583965201) (lf 3277117) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 63225878454323) (lf 120960977617098) (lf 119856431841296)) (node (lf 1677910023) (lf 136902151184537) (lf 16175177933) (lf 1677910023)) (node (lf 2214813711) (lf 7047028807) (lf 3227907) (lf 2214813711)) (node (lf 12550774955) (lf 133605092925651) (lf 3162443) (lf 12550774955))) (node (node (lf 9887797121271134789642) (lf 7852204085) (lf 121510263619740) (lf 105563585773596)) (node (lf 819738705199775878) (lf 1548349) (lf 1990771) (lf 819738705199775878)) (node (lf 2214797329) (lf 1486237360156401674) (lf 3440927) (lf 2214797329)) (node (lf 12684992653) (lf 7852499029) (lf 3342685) (lf 12684992653))) (node (node (lf 385039) (lf 30239992635415) (lf 1612345298024710182) (lf 105565599039546)) (node (lf 7969822186296669536392) (lf 1499311) (lf 1675403390463148084) (lf 7969822186296669536392)) (node (lf 56628540137479) (lf 15906611405) (lf 3359023) (lf 56628540137479)) (node (lf 35737416622125) (lf 119311441748167) (lf 3342697) (lf 35737416622125)))) (node (node (node (lf 10134610055) (lf 106114751766673) (lf 136903762043081) (lf 3408255)) (node (lf 12013723795) (lf 66524816023577) (lf 1080992019110232232) (lf 1785946)) (node (lf 1286173) (lf 5839069255) (lf 136905573990584) (lf 1286173)) (node (lf 15637749927) (lf 132505178546321) (lf 3375425) (lf 15637749927))) (node (node (lf 5033287691) (lf 11289920815357093109778) (lf 1810525) (lf 1179664)) (node (lf 3691175955) (lf 33539064487963) (lf 131957301805228) (lf 3691175955)) (node (lf 157232310468622) (lf 14564270279) (lf 3350935) (lf 157232310468622)) (node (lf 12550758539) (lf 133604958691475) (lf 3440975) (lf 12550758539))) (node (node (lf 95118293082253) (lf 12148170901) (lf 1585317652275527712) (lf 1277980)) (node (lf 119307280507029) (lf 11658617006051033448476) (lf 1666395641519685682) (lf 119307280507029)) (node (lf 106113677861009) (lf 119860459298954) (lf 3178789) (lf 106113677861009)) (node (lf 1433647) (lf 14295916693) (lf 3490145) (lf 1433647))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 127558852591782) (lf 131953878499386)) (node (lf 3959660571) (lf 35738221944865) (lf 134706483601589) (lf 3959660571)) (node (lf 127005875314855) (lf 5436432399) (lf 3211569) (lf 127005875314855)) (node (lf 35737416622097) (lf 118761685926038) (lf 3375473) (lf 35737416622097))))) (node (node (node (node (lf 1204359) (lf 35737416572945) (lf 5973401685) (lf 3309941)) (node (lf 7674566190327676371080) (lf 1515577) (lf 13282196222757367775272) (lf 126456722931776)) (node (lf 6107127819) (lf 12953559217) (lf 2039929) (lf 6107127819)) (node (lf 1035923583082487942) (lf 183623811121166) (lf 3424567) (lf 1035923583082487942))) (node (node (lf 13356032135) (lf 132503030800529) (lf 1117012018962530504) (lf 83572547584016)) (node (lf 86321931657363) (lf 136901614297257) (lf 15839543466) (lf 1966192)) (node (lf 6936696433977169445004) (lf 12027736550504451858438) (lf 8658034753) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 63227757764691) (lf 3547567) (lf 15637749897))) (node (node (lf 10403045515) (lf 133603213598867) (lf 6241755165) (lf 117657945423896)) (node (lf 84023517546404981246148614) (lf 1414163272302936090) (lf 13577380161132188794928) (lf 84023517546404981246148614)) (node (lf 4362346525) (lf 15638143177) (lf 3383707) (lf 4362346525)) (node (lf 7315267629) (lf 981902380739747986) (lf 3424599) (lf 7315267629))) (node (node (lf 3154255887) (lf 12685058197) (lf 23757373539) (lf 105565330604086)) (node (lf 101715094446217) (lf 106115557073053) (lf 134156727894226) (lf 101715094446217)) (node (lf 1482921) (lf 14027432139) (lf 3326245) (lf 1482921)) (node (lf 1360113478899384334) (lf 14832803989) (lf 3342691) (lf 1360113478899384334)))) (node (node (node (lf 1543626759) (lf 91882494649641645356941328) (lf 8120901717) (lf 3424633)) (node (lf 1204243) (lf 35737953558553) (lf 132506789404841) (lf 119861129461846)) (node (lf 120407060603019) (lf 869298094524989600) (lf 13872528070710125068344) (lf 120407060603019)) (node (lf 3825541159) (lf 663625) (lf 3359035) (lf 3825541159))) (node (node (lf 92919001391241) (lf 1466419) (lf 1558296054712647706) (lf 102264245534736)) (node (lf 954862087519248530) (lf 136901614280857) (lf 15168258218) (lf 954862087519248530)) (node (lf 8117414155484147122316) (lf 117661167575174) (lf 3162371) (lf 8117414155484147122316)) (node (lf 32438747488267) (lf 12470404365078758055954) (lf 3342661) (lf 32438747488267))) (node (node (lf 13624369291) (lf 3825639475) (lf 121510666338508) (lf 136349643374616)) (node (lf 118209782161559) (lf 12550824091) (lf 132506990739632) (lf 118209782161559)) (node (lf 270353) (lf 1663051) (lf 3244315) (lf 270353)) (node (lf 15906218155) (lf 6241820755) (lf 3391835) (lf 15906218155))) (node (node (lf 122891) (lf 1499191) (lf 1892455) (lf 131953610063926)) (node (lf 6789122479188201341064) (lf 1581231) (lf 2007157) (lf 6789122479188201341064)) (node (lf 30239724216359) (lf 14832771277) (lf 3244331) (lf 30239724216359)) (node (lf 11745452199) (lf 1540279456911474710) (lf 3178857) (lf 11745452199)))) (node (node (node (lf 4764917767) (lf 132503030849705) (lf 8120901657) (lf 3416479)) (node (lf 10403094675) (lf 35737953542169) (lf 136905372803273) (lf 126458467762266)) (node (lf 981886983818403986) (lf 1745101) (lf 136904835801273) (lf 981886983818403986)) (node (lf 11879653543) (lf 7583965261) (lf 3309885) (lf 11879653543))) (node (node (lf 1138699) (lf 32439284424723) (lf 120960977617050) (lf 126453501706256)) (node (lf 3691192343) (lf 136901614182553) (lf 16175177901) (lf 3691192343)) (node (lf 2214780943) (lf 7047094345) (lf 3285391) (lf 2214780943)) (node (lf 11611234443) (lf 118211795902611) (lf 3293515) (lf 11611234443))) (node (node (lf 86321394720907) (lf 7852236853) (lf 6241853473) (lf 119857237147676)) (node (lf 963870385950048390) (lf 35738222026805) (lf 63228563054643) (lf 963870385950048390)) (node (lf 88521223381137) (lf 14698520779) (lf 3473695) (lf 88521223381137)) (node (lf 15906349229) (lf 14564368595) (lf 3318163) (lf 15906349229))) (node (node (lf 96216999387275) (lf 1396146674501828646) (lf 128108608643271) (lf 117660227125306)) (node (lf 7969822190145161576584) (lf 105565600006318) (lf 1675405039931916340) (lf 7969822190145161576584)) (node (lf 10847144907794660253702) (lf 14832738445) (lf 3440943) (lf 10847144907794660253702)) (node (lf 62125695688749) (lf 119311441748119) (lf 3244397) (lf 62125695688749)))) (node (node (node (lf 11208351879) (lf 132504104607917) (lf 119311441666201) (lf 3441023)) (node (lf 14161207443) (lf 101717107974297) (lf 1117020816129196200) (lf 131956831289446)) (node (lf 103914386186389) (lf 6912811079) (lf 136904768684216) (lf 103914386186389)) (node (lf 12416589993) (lf 114912656949392) (lf 3440961) (lf 12416589993))) (node (node (lf 2885902347) (lf 133602945179827) (lf 6241869909) (lf 85772107743256)) (node (lf 5838659603) (lf 33539064422427) (lf 1974385) (lf 5838659603)) (node (lf 157232310435854) (lf 15638012103) (lf 3449251) (lf 157232310435854)) (node (lf 837765199746654346) (lf 133605361377491) (lf 3457359) (lf 837765199746654346))) (node (node (lf 112710479126669) (lf 16443154611) (lf 1585337443753328672) (lf 105564793733166)) (node (lf 101715631349911) (lf 11658630518499183001628) (lf 1666395090623021106) (lf 101715631349911)) (node (lf 105563922038928) (lf 1679437) (lf 3195173) (lf 105563922038928)) (node (lf 26941189349415) (lf 14832836821) (lf 3514795) (lf 26941189349415))) (node (node (lf 82209907429036952849072140) (lf 101717107957911) (lf 127008761233574) (lf 136351925076026)) (node (lf 6107144219) (lf 35737953509409) (lf 136905641074869) (lf 6107144219)) (node (lf 127005338427527) (lf 5436399631) (lf 3244337) (lf 127005338427527)) (node (lf 62126769446959) (lf 972895731106496662) (lf 3457393) (lf 62126769446959))))) (node (node (node (node (lf 1204363) (lf 62126769446953) (lf 5973401673) (lf 3342709)) (node (lf 7674638247921714299016) (lf 35737953558581) (lf 13282196226605859799080) (lf 131954281152576)) (node (lf 6107389979) (lf 12953526449) (lf 66527500640313) (lf 6107389979)) (node (lf 1035927981531652230) (lf 183623408467982) (lf 3473719) (lf 1035927981531652230))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 977398781112287384) (lf 85771570872336)) (node (lf 99516339658901) (lf 136901614297241) (lf 129757540335786) (lf 1982578)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 1056881) (lf 8117288054694580748428)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 3178821) (lf 8560118009301034123400))) (node (node (lf 11476787339) (lf 837769598330101906) (lf 12839352759550854397980) (lf 119856968712216)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 13577380161131920359472) (lf 118207768879251)) (node (lf 270365) (lf 14564270217) (lf 3326221) (lf 270365)) (node (lf 7315365933) (lf 1089988771796639890) (lf 3473751) (lf 7315365933))) (node (node (lf 139279) (lf 16443220149) (lf 23757471843) (lf 117659958689846)) (node (lf 119307280490633) (lf 864795044787683500) (lf 134156727894194) (lf 119307280490633)) (node (lf 1482925) (lf 14832738507) (lf 3162407) (lf 1482925)) (node (lf 1360112928808026126) (lf 16443416725) (lf 3424615) (lf 1360112928808026126)))) (node (node (node (lf 2617368583) (lf 106114751783085) (lf 5973385241) (lf 3449251)) (node (lf 1812127763) (lf 66524816023607) (lf 136904835915977) (lf 131955757547606)) (node (lf 120409073885339) (lf 178126521466952) (lf 13872528070709319761976) (lf 120409073885339)) (node (lf 3825606697) (lf 925777) (lf 3391803) (lf 3825606697))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 1558296054712582170) (lf 105562780467216)) (node (lf 1237015) (lf 106115288604825) (lf 1941613) (lf 1237015)) (node (lf 8117414157133615890572) (lf 126457260597382) (lf 3187075) (lf 8117414157133615890572)) (node (lf 1342097980676988938) (lf 12470512453668838203410) (lf 3211591) (lf 1342097980676988938))) (node (node (lf 13624500363) (lf 4094074931) (lf 121510666338460) (lf 1245208)) (node (lf 118209782145171) (lf 12550758555) (lf 132506990543024) (lf 118209782145171)) (node (lf 532513) (lf 6107537483) (lf 3359007) (lf 532513)) (node (lf 12685025453) (lf 7852433491) (lf 3490139) (lf 12685025453))) (node (node (lf 3154239495) (lf 31339772796951) (lf 1612345848116297766) (lf 136351656640566)) (node (lf 7969714099905612644488) (lf 1532087) (lf 66528306159701) (lf 7969714099905612644488)) (node (lf 30239724199943) (lf 15906513101) (lf 3309867) (lf 30239724199943)) (node (lf 792729753094504590) (lf 1540279456911376406) (lf 3211625) (lf 792729753094504590)))) (node (node (node (lf 9597689991) (lf 132504104607919) (lf 136903762043093) (lf 3359103)) (node (lf 14161191059) (lf 66524816023605) (lf 136905372803241) (lf 131956025983066)) (node (lf 981886983818403978) (lf 14228750536) (lf 136905574121688) (lf 981886983818403978)) (node (lf 12416524455) (lf 7583965257) (lf 3326269) (lf 12416524455))) (node (node (lf 1812062219) (lf 63225878470707) (lf 120960977551514) (lf 131951059927056)) (node (lf 5838675991) (lf 7084382990303170461848) (lf 15906480301) (lf 5838675991)) (node (lf 1812127759) (lf 7047159881) (lf 3293443) (lf 1812127759)) (node (lf 12550791339) (lf 133605361361107) (lf 3342667) (lf 12550791339))) (node (node (lf 95118293049483) (lf 12416622771) (lf 5973352481) (lf 126454307012636)) (node (lf 84122774184073) (lf 35738222026797) (lf 1666395641519816786) (lf 84122774184073)) (node (lf 106113677893785) (lf 13758980235) (lf 3490079) (lf 106113677893785)) (node (lf 15906218125) (lf 14832804051) (lf 3375457) (lf 15906218125))) (node (node (lf 95667176464522) (lf 1396146674501828630) (lf 127558852821190) (lf 119859250413626)) (node (lf 7969822190145161560200) (lf 1581121) (lf 136905641320661) (lf 7969822190145161560200)) (node (lf 10847144912192706764806) (lf 15906480269) (lf 3457327) (lf 10847144912192706764806)) (node (lf 35737416622121) (lf 118211661586583) (lf 3342701) (lf 35737416622121)))) (node (node (node (lf 13355835527) (lf 132503030833297) (lf 136903762043033) (lf 3473791)) (node (lf 12013756563) (lf 136901614297269) (lf 1117024664621220008) (lf 136354877866086)) (node (lf 103914386137229) (lf 6912925767) (lf 3129472) (lf 103914386137229)) (node (lf 11879653513) (lf 131955422757008) (lf 3473729) (lf 11879653513))) (node (node (lf 5033385995) (lf 133603213615283) (lf 6241869901) (lf 100065759117336)) (node (lf 3691175943) (lf 32439015923739) (lf 62129454063665) (lf 3691175943)) (node (lf 157231907782670) (lf 13490512009) (lf 3482023) (lf 157231907782670)) (node (lf 3288703019) (lf 120410953375891) (lf 3490127) (lf 3288703019))) (node (node (lf 112711552966797) (lf 12685090997) (lf 1585337443753263136) (lf 131953073193006)) (node (lf 101715094462601) (lf 106115557187741) (lf 134706483716307) (lf 101715094462601)) (node (lf 434217) (lf 6241755211) (lf 3227941) (lf 434217)) (node (lf 25841409253391) (lf 16443449557) (lf 3539297) (lf 25841409253391))) (node (node (lf 97316510998665) (lf 12416639143) (lf 1908841) (lf 1523770)) (node (lf 3959644179) (lf 11806492703664571351072) (lf 136355885498580) (lf 3959644179)) (node (lf 127005875298439) (lf 5033746447) (lf 3277107) (lf 127005875298439)) (node (lf 62125695688721) (lf 118761685827734) (lf 3482023) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19760ff82090cb9 0x197431481fd0c5d 0x19761c783808c53 0x153a355c341062d) (w 0x1ab62cd854f8c32 0x166a2bac60f0ae9 0x41c09c46af8c32 0x168e2a185a28d63)) (q (w 0x1ace2f3860f0aa5 0x155c18185410b41 0x1836307860c8b43 0x11a423b459d8b3a) (w 0x1ade20e83168d6b 0x11822b9c6190ae5 0x120428446b9829e 0x1a5408386788d77))) (q (q (w 0x1afe2a785d68d7b 0x15162a286170a3d 0x175c360c6190c2d 0x1b1623086c38a3e) (w 0x17a22c6c6190b19 0x1b0430545e98a7e 0x127a363c51f0d83 0xd9435546c98336)) (q (w 0x1b3630c85fa8d97 0x17d2367c5430ab1 0xc3c25885a90c12 0x1b460b881e08beb) (w 0xc0a369c5730bf5 0x188428f46d583fa 0x147c2a186228daf 0x17fc2aa45598ab2)))) (q (q (q (w 0x30c35846d98aee 0xb6432c46db829e 0xbfc16c86548dbb 0x1b8606583fe8dbf) (w 0x131a371c1070275 0xc0c23086e58a0e 0x1b9e2cd85d70bf6 0x9d2374c2450011)) (q (w 0xd041ff46eb851e 0x1b6409d46ed8672 0x1bc612b82468ddf 0x1472379c58d0b35) (w 0xb7c33f46f5883e 0xa8c07646f78d16 0x1bee2ee85da8df3 0x16fa2dec5ff0b79))) (q (q (w 0x14f42c245bf8bba 0x163e30a858e8a7b 0x55c34546fd8aa2 0x14ec2d646ff8a56) (w 0x147a380c565061e 0x106435b461d8c3a 0x1c0e1de83f88d6f 0x452382c53f0aed)) (q (w 0x160208ac117000e 0x15042c441178c32 0x17122c0c55704f2 0x1c1e2a985c58c1e) (w 0x14f42a9470987de 0x15dc2ff861e8e17 0x1c360f285778a3e 0x155a2bcc5430af1))))) (q (q (q (q (w 0x176c22f470f8a82 0x14d42bf45418a82 0xc3a11dc5610476 0x14ec2b245358b4e) (w 0x15cc2eb453b82c2 0x15ce1df83fa8acb 0x220dbc1b70951 0x11a4252457f813e)) (q (w 0x175c30c85b88bb7 0x1c4630a85cc8c33 0x1c4e35084890d49 0x1c5633082170d49) (w 0xe1438bc5bd0aa9 0x15d62ba85848e33 0x9941f281230159 0x996384813c815b))) (q (q (w 0x185a1f2c2d90cb5 0x161628f83010d5e 0x49a2d0c5a10279 0x1b6409e46178896) (w 0xed41fd46af83ca 0x66c26843b58832 0xd0c24e4195832a 0x195a38dc4cf099a)) (q (w 0x188238ec67901f6 0x155e2ab86218bba 0x134238fc5590279 0x17f2390c341068a) (w 0x134254453f8a7e 0x72c0ea84a88bfb 0x1c961b784ba8e47 0x20a301c60f0c05)))) (q (q (q (w 0x8a2393c043008e 0x65c0c14729833a 0x19a40b886948307 0x180430a85828e57) (w 0x1cbe305850e8e5b 0x14b22bac57503cd 0x42ad87318c22 0x1854300473382c2)) (q (w 0xd1e1a380328c03 0x14b6297852d0001 0x14be146828f0c99 0x11ca2a1c5430b21) (w 0x134256459182e2 0xd0c1ce47358096 0x12b239bc4cd099e 0x16e2023c0470092))) (q (q (w 0x11fc1a545b98d9a 0x1ce611b82c28d9b 0x16ca369c6d303c5 0x7ec31b45b38c22) (w 0x76c0fe865f8cbe 0x197e314865e8e77 0x10e2149c2930d11 0x183c2f3473d877a)) (q (w 0x183e1ee83168bcf 0x132c26781a10939 0x14741318500893b 0x68c24d473f8a2e) (w 0x13123a0c5170a36 0x1cc42d346d38da6 0x1cca2d3c30f0002 0x492117c22f046a)))))) (q (q (q (q (q (w 0x58211ac05705ca 0x14ac34547018e02 0x113c18a84508e63 0x11461de83fa889f) (w 0x1392370c6b70dc1 0xedc21a874387c6 0x145c0d1851a8e8b 0x100419d83fa8347)) (q (w 0x8ee11d81608e8f 0x1d2621c83670869 0x143230ac6150aa1 0x1172360c51f0d82) (w 0x1c4430d474b8d86 0xd3c1a885a68e9b 0x1d4623484e48e9f 0x1d4e13b870b0279))) (q (q (w 0x13423aac2230999 0x18542e647578912 0x185623f84d08b9b 0x4ec35fc6bf08c1) (w 0x4e23acc0670722 0xec41ad475b81f6 0x155c09d475d862e 0xe3c26045578a3e)) (q (w 0x1c2638481388ebf 0x17223b0c38d08c1 0x18861f7851f0c42 0x147a3b1c5590d61) (w 0xcbc1fe461b8c36 0x16b62d6830e87fb 0x17223b2c02901d9 0x30c31045c98bba)))) (q (q (q (w 0x91c00381bc8ecf 0x1dae2a186228ed3 0xfe23b6c51f058e 0x16942c5476f865e) (w 0x147c13b86230b17 0xfe401183fa8b4b 0x19742dc84c08ee3 0x162c13d45b9871e)) (q (w 0x1dbe3b8876e8cbb 0x1aea3b9c2a50a39 0x187c28f46bb8d8e 0x1b1e06181388c3f) (w 0x124423c81970a39 0x12440bd8478832f 0x13e411e84e68eeb 0x16a62d4830e8eef))) (q (q (w 0x1b0e1c786c308b1 0x1de623c80250659 0x1b2423e477b88ee 0x122428b46c988ee) (w 0x1dfe0cd849a8efb 0x1e0627c823d09d1 0xc3a3c1c107085d 0x974281430f8b56)) (q (w 0x17d22d5c4e509d6 0x186422f45f5838a 0x105c3b747858706 0x1e26210851a8f0f) (w 0x10e22e7c5dd0b9d 0x1dac28f41118222 0x1dae06182768bbb 0xd6a2eec5dd0585))))) (q (q (q (q (w 0x1e2e25284a3009e 0x1d3628f874d0859 0x4ea3c6c4890995 0x1c6409d478f80ce) (w 0xa8428d471980ce 0x197e17b865e8543 0xed235cc52b0d71 0x149c2dc43b5818e)) (q (w 0x1b9e29286e68b73 0x229bc5370001 0x14c400045398a72 0x629980008a63) (w 0x582299c55b02c1 0x157c0b0455b8aba 0x157e2b081608abb 0x147a0b0c56302c1))) (q (q (w 0x17fc2a4451f8c46 0x158630885e08a93 0x14c22b1c6110acd 0x184c2ad45318c26) (w 0x630480008ab7 0x16a22aec6090ab9 0x17e42af45678c12 0x16a62ea85b48abf)) (q (w 0xc3a29bc5d50a6d 0x16642a3430f8baa 0x15c62cc85708a8f 0x14e22cbc5990b2d) (w 0x12c2fe45398b32 0x16d60a687588b33 0x28c004832b0789 0x9f613e86f08bab)))) (q (q (q (w 0x133a2f0c2d905fd 0x15142cd45f986e6 0x17fe1eb87428bfb 0x182627383d909d5) (w 0x14e2308c7170275 0x184e09e80c1017a 0x188e190831b0b4d 0xf1238bc7110c35)) (q (w 0x28c1e24743813a 0x1e462fe83028eb3 0x4e23c9c5390b85 0xbfa3cac6d70e1e) (w 0x73425d45fd8bfa 0x1e6605783fe8f2f 0x1e6e190831b0e9d 0x17be2ad85ef0905))) (q (q (w 0x10d404c804d0011 0x1e761fd87710866 0x4bc09580950155 0x1e7e00f84008157) (w 0x120a2d7c5af0649 0x2741e447a18326 0xc9c3d1c3ff07f2 0xc9c24584768f4b)) (q (w 0x1e9618987a48f4f 0x13323d3c4690f4d 0x16aa3d4c4cf0686 0x11a425147ab88d2) (w 0x143c12984f28f5b 0xc9c23d44f38a12 0xd841af83808f5f 0x4341ac843686c3))))))) (q (q (q (q (q (q (w 0x14243d0850c8f63 0x159c2e884468a13 0x12cc1aa84a28a1b 0x174617181688acf) (w 0xe141c0803b06a5 0x1e861b580848077 0x130426383630be9 0xc641ff43638902)) (q (w 0x17d61de879c8983 0x17ca3cec2270619 0xcf423c47b38a76 0x99c28147b588fa) (w 0x1eb41b3878a8f6f 0xcac1ff47b988d2 0x1ef619483fe8f77 0xf1a3dfc3590e79))) (q (q (w 0xfaa1e3c4370142 0xe8c1f547c1863e 0x1f161a684368f87 0x1f1e2258449062d) (w 0x128c25683730f2d 0x15742b681ae8f2f 0xec2d985348f93 0x15062a086d68077)) (q (w 0x11e423b80250301 0xc9c20d83fe8b67 0x147413f85b28f97 0xc5a13fc479032e) (w 0xe6426547cd86aa 0x2f41f847cf8966 0x125418b47d18756 0xc5a3eac73f0fa7)))) (q (q (q (w 0x6f23ebc41b082e 0xcec3bd47d98096 0x108418b47db88ee 0xf8c39f47dd8846) (w 0x1aaa3efc4890efa 0x1cfa355c3dd06da 0x10ca3f0c313092a 0x16640de43c7878e)) (q (w 0xacc28e47e38952 0xc4c1a1873e8fcb 0x1fa614f851a8fcf 0x8a23f5c02d01e9) (w 0x13e43f442298392 0x1fb61e184ea8fd3 0x9fa3f7c36d062d 0x16c041427f88d2))) (q (q (w 0x13943ac84e68fe3 0x1fce25983168eb3 0x146a3fac1cd0379 0x156c2bd44fd89fa) (w 0xf6418b47f78416 0x1fee3e384368ff3 0x1ff610182070a75 0x183a3ffc0c30279)) (q (w 0x13dc272480186ce 0x9fa402c3b31007 0xc54212427f8912 0xd1421248078622) (w 0x96612c8246884b 0x1812404c48d0ea9 0x5fc23d4605861e 0x20361ea83c89017))))) (q (q (q (q (w 0x118428784bf0605 0x151437d860d0b36 0xfb225fc6d70c3a 0x150c162450f874e) (w 0xc5c1b984ca901f 0x204e158851c9023 0x146440ac3df0a01 0x2066231846e902f)) (q (w 0x2240dc4690d91 0x19ba40ec021013a 0x40c29c429b8536 0x7dc299481f81fe) (w 0x41429b482183e6 0xa5417f48238202 0xf54272429585aa 0x209e234882587be))) (q (q (w 0x133a132c0b704c9 0xf543a148298966 0x13ce30284f28e87 0x4ba302c2e50ba1) (w 0xc5a04ac12b012a 0x13e4273482b868a 0xabc0b4423f847e 0x3f409d482d8552)) (q (w 0xfe440e83fe905f 0xc5c1ee8434903b 0x20ce04d80089063 0x10e421b83d70fdd) (w 0x20d612e82468fdf 0xcba41bc4eb09ca 0xcbe20083fb0676 0x13aa41cc3bd09d5)))) (q (q (q (w 0x20ee1de84e504ba 0x13aa41ec1c10e65 0x20ee1de883b048e 0x602418c7491061) (w 0x66e23b847d0336 0x1fd625687f50945 0x20c61fd87471061 0x18b241fc327062d)) (q (w 0x180426d484183fe 0x21162bc81e09087 0xffa423c23704e9 0x1192424c345067a) (w 0x100c260484b82e2 0x7400f847c8983 0x213619383fe803b 0x1fca30ac3890c29))) (q (q (w 0x20ac28c484f8e42 0x134425d482b8de2 0x146415b8163033a 0x1f7418b86cb068a) (w 0x8fc17484a5095a 0x1394051882b0596 0x12b20cec82509ce 0x1c6211fc4a506d2)) (q (w 0xcac21343938726 0x240de817d08fa 0x28c165824702ce 0x66c1f9832c884f) (w 0x18aa415c0030372 0x1bfc1c986310ece 0x109c07681410d4a 0xc6412d86f10806)))))) (q (q (q (q (q (w 0x64043832b0046 0x44c07c801d03d2 0x5f423e85d5086e 0x91c0b381bd0012) (w 0x126c41580a30596 0xdbc1b483770966 0x91c0b2831106e6 0x76051823f0596)) (q (w 0x7b4267847d0935 0x1d640de83f303d2 0x128c1aa835706ca 0x5940b38519003a) (w 0x8fc16582470de2 0x1394051819d0622 0x131a00ec82509ce 0x1c7a011c731071e))) (q (q (w 0x30c1f6419d80e6 0xdde02e808a8597 0x191a1c9c14d0c5d 0x3ec32c44278296) (w 0x12d4252449b8cf6 0xc196819a8bab 0x20141db82f106b6 0x8fc2ea8741062e)) (q (w 0x5a437881b3095a 0x740d1851b04ae 0xcb627384e50146 0xe4a1adc31f0b71) (w 0x5040458393829e 0x18ae29585a08b73 0x1dc32f8027015e 0x1a3a013c28500e6)))) (q (q (q (w 0x14fc261866d0ffe 0xc0c2cd859f0a9e 0x18be06187528b3f 0x167c0fe866d0d1e) (w 0x9c04380630e62 0x16e40c18661050a 0x1a141ad8680804f 0xba400480270d0e)) (q (w 0x8b43ac835905e2 0x139c27280a30de2 0x8a013c4af069a 0x1a92011c6870c52) (w 0x8c32f85a10a52 0x16e409e85550a7e 0x374045866100e6 0xba442482b7015e))) (q (q (w 0xd2423f828505e2 0xd241a180270686 0xcb4189848f067a 0x12b425281d703a2) (w 0x1bc40d985d508fe 0x68c28d825702d2 0x1394051801d0a2e 0xe3c1c1401d89ce)) (q (w 0x9e293875e8047 0x1a0206ec46908f9 0x11e20c1c685063e 0xf5c1e241a388d2) (w 0xade220865a84af 0xcb634c84150c8d 0x1a6a197c3c1065d 0x6a425442b7856e))))) (q (q (q (q (w 0xf1625a84a886b7 0xe7e1cf83110741 0x117a1d0c3150739 0xce40ca459f871e) (w 0x168624c847908ee 0x56c2dcc02f01dd 0x197e30483168c63 0x44a340c4890999)) (q (w 0xe6c18b4113809a 0xd1419d86b48d1f 0x139c11e801c868b 0x1d6629186a88dff) (w 0x1936204840b0c99 0x9223afc4150c89 0x28e12e84e10146 0x926326875f0d21))) (q (q (w 0x139404d82811069 0x182441283b307f6 0x14641ef884e84bb 0x8740b442818a3a) (w 0xc7c132464d8446 0x1a46039813e84cb 0x4fa3afc0a701ed 0xe3c23048058ab2)) (q (w 0x1d0e1fa87429057 0x167a41ac2eb0ce1 0x148435d459f8a4e 0x1b0e29386c28d77) (w 0x1de03b800300f1 0x196a03cc52106c5 0x140c2734363828e 0x6c3cf45038c12)))) (q (q (q (w 0x1ad423487788f3f 0x213e1c8863a8ef3 0x1a82238c31f08e1 0x1ed424f4851863e) (w 0x1204354485388f2 0x13c0de48558d42 0x6f242bc4a50946 0x176c3d6804f0392)) (q (w 0x12163d9848490b3 0x12ea133c2670a31 0x140225dc4a5047e 0x157c2c9450187b2) (w 0x164e1de84e48abf 0x14e23b8c3bd0ee1 0x43c21b47b38166 0x4461ac8110821f))) (q (q (w 0x183a3fec7fd0b59 0x183e1fd84010676 0xd0e1a183410a39 0x9da42dc2b10a31) (w 0xaac0b4485d846e 0x5a242dc51910b6 0xe1a14fc29f054a 0x1cf2152c6d70b7e)) (q (w 0x195242fc04b009e 0x4ec371886181f6 0x2186083886090c7 0x191606180b50c89) (w 0x4bc094804100c1 0x219629186c480c3 0x199a433c0fd0ca1 0x1916322863f016e)))))))) (q (q (q (q (q (q (q (w 0x199e0f186d90dc5 0x1a7a422c8450a3d 0x20c2434c66f02e2 0x1cc1c34831877a) (w 0x21b6061827890d7 0x782419c83307f5 0x7f4180486f8352 0x21ce1aa84a890e3)) (q (w 0x526146814905fd 0x21d60c6825302c1 0x204a43bc0cb0011 0x1cc35748798922) (w 0x21f61ef84fe90f7 0x4a4092805d0899 0x1cec314868690ff 0x1cee14787908c53))) (q (q (w 0x1d82440c31f0709 0x4c0ba47618822 0xa44144853a9107 0x221e081852c910b) (w 0x147a444c4890a31 0x53c2fe480f901e 0x21ce25988729117 0x223627c82ab0a35)) (q (w 0x7ba447c0bf0a59 0xe543fe41ef8352 0x224603181ee8ffb 0x1612449c52b0bf9) (w 0xf3c27a48958a56 0x158e2b1853289eb 0x7ba44bc0fb0585 0xccc24341ef82d6)))) (q (q (q (w 0xc5a199c46f08e6 0x11ce267872106e6 0x9ea243c4c90b65 0x221a390c1e7026e) (w 0x2266299888781fe 0x1372447c0bb111d 0x181c23284d909ea 0x13d6299853b0ac2)) (q (w 0x58423284f109b1 0x1ac29b44f18bc6 0xf74239406b80de 0x14ee36c81e288e7) (w 0x12a2303c52b1115 0x1f4a445c1c903a2 0x1f4e26784d10972 0x1f4c347c3990d1d))) (q (q (w 0x122c1cd84d09137 0x227603986e28737 0x422140c2810999 0x79a084c0010a9a) (w 0xb6a2a6c13d0db2 0x10c09642db8abe 0x12de25b84a88abf 0x14ca44fc31f0b21)) (q (w 0x1c408448a1850e 0x138c00e48a380da 0x73c34044e189c2 0x6cc25b41cf83aa) (w 0x6c62b781b0896f 0x18da1a4c3490065 0x18fa271c391071e 0x190a14dc52f0536))))) (q (q (q (q (w 0x1752149c52f0526 0x1cc09e452f8366 0x161205bc0b70c6f 0x5c438648a583fa) (w 0x111422185ac8e1b 0x1116244851c8887 0x1a3634680c30cd1 0x198a453c05b0255)) (q (w 0x17409348a9820e 0x112405481269157 0x22b605380ec8893 0x3123f5c2a30fd5) (w 0x15dc0f340c58a96 0x15d62ba827a8a97 0x17722bbc5291149 0x13e428d48a5846e))) (q (q (w 0x5c423842ad855a 0x22be2b0882088e3 0x49a458c0390a6d 0x169a0e9c2e703a6) (w 0x51c32943a5874a 0x6840e481688ca7 0x22d60a386509167 0x189a45bc0fb0275)) (q (w 0x214a313c147029a 0x53431648b98302 0x22f629386a49177 0x19ea45fc6e30cfd) (w 0x12bc36948419082 0xd6400446d38352 0x53c0a586429183 0x52c0a3863c9187)))) (q (q (q (w 0x231618f869c8c7b 0x231e34c81070cf9 0x232632784150d51 0x18960a6814b0c49) (w 0x792465c0690c65 0x1a5c31988cb03fe 0x56410d830c9197 0xf4e1e984f2919b)) (q (w 0x1b12132c07304c9 0xd9c02844f3871e 0x22fe45f869a919f 0x1a6a466c2e51199) (w 0x18b2468c67f020e 0x4e40328633020e 0x6ec25648d3827a 0x1cbe2a2872e91ab))) (q (q (w 0x7d40b048d78902 0xe541cb83d291b3 0x21943a586bb0c16 0xc321e9c4810a8a) (w 0x19da240c1570c0a 0x1952328c65101fa 0x11e246dc75b0d62 0x78a23cc17b0342)) (q (w 0x55c18646ef8dde 0x76c31448dd85be 0x1b5629486d48c53 0x1f9a3b0c5230ec1) (w 0x149439d43418682 0x1cee10f889a8a4b 0x5a21d0c3130741 0x215439741cd839a)))))) (q (q (q (q (q (w 0x50e0a1875a8fcf 0x19d20eac1d50975 0x1f9c35244bb8812 0x1d6e20486928ceb) (w 0x1e621e9c3d30d41 0xef421947998632 0x19fc45b865a8fcf 0x12ee25d867c9137)) (q (w 0x15ca3dfc10d0f7d 0x10ec3a540cf819e 0xf4e26983d28ae7 0x115c0fe8855098d) (w 0x1aec277830e88af 0xe541cb82d702c2 0x21942bb86a10d4e 0xa6414b86a5029e))) (q (q (w 0x198433f868b0cea 0x1c0233ac2ef05d6 0x1b9c2618395038e 0x15dc2838299052e) (w 0x15142fd859b0daa 0x71e0fe8411081a 0x15142fd868b08ae 0xbac33086750d4a)) (q (w 0x53c1e9439585e6 0x1a941ca82eb0d16 0x1a2c0a781c6872b 0xbcc17583950cc2) (w 0x55407641c78d4a 0xfec3494395814a 0x4921e9c4030812 0x53c329445782aa)))) (q (q (q (w 0x15de0a786848a0f 0xd1e078834701d9 0x194e0aa802f0109 0x19d60b0800d1161) (w 0x4b20e3c1c70d51 0x90c3f6425b84b6 0x1b5c387889c8d77 0xbcc177867f0cc2)) (q (w 0x21441f546d58d36 0x172421d84350746 0xfae34986d70e96 0x10d421b83bf1181) (w 0xfae36a83eb0ae6 0x1a4c06788c10871 0x213a2b9c4030812 0x15041c4864f0ca6))) (q (q (w 0x10c21d8453062e 0x1fd42568437008e 0x241ac8567082a 0x1a4c06785730762) (w 0x11ac1f584030812 0xbcc0e386d505de 0x6160ca818487d7 0x23020cac8510d25)) (q (w 0xfac21a84370786 0xef42b943c38daa 0xfac3a584090d26 0xf0e1e1843b0daa) (w 0x15ec105806b1135 0x93414c855b02c2 0x177417f807b037e 0xf94427880f0b0a))))) (q (q (q (q (w 0x19fc2cd870f0d16 0x42c2a286d70d8a 0x1cd407c8009011a 0x33c004408d88d6) (w 0x23420184090d26 0xbac17786d50e6a 0x11ac1e181c7097a 0x33e0ae8060811b)) (q (w 0x13aa0aec1850505 0x572105c09f0142 0x1b143608389050a 0x10cc0ca87c2849b) (w 0x18743a585c50876 0x1dba0cac6930812 0x114c189829987ba 0x12cc0ca83bd0866))) (q (q (w 0x134025810d0952 0x2340e383c30012 0x13b412641958daa 0x26405084e907a6) (w 0xf0c0e38195013e 0x1a2a046c2f3011a 0x2341758099829e 0x6562ff844c811b)) (q (w 0x13aa0e3c3ab0749 0x10e2121c2430782 0xd64219424d87ee 0xeae41f8702874b) (w 0xfe21e1c4890fb5 0xa4c33243d38672 0x7c00d83fe8527 0xfae083842c803f)))) (q (q (q (w 0x195220ac0670c75 0xc4c226455b828a 0x5c42a545738622 0x11a41b981948a97) (w 0xdec3c141958f72 0x17e61b685f88af7 0x12722ffc71707d5 0x1dba329c36d06e6)) (q (w 0x15cc329844d07ae 0x26c1fe4655832a 0x89c2fc43fd800a 0x1c442bd88be8dab) (w 0x147c30d85410d9e 0x1dca2bdc69b0572 0x53c2bd46e7892e 0x15ee21d87310d16))) (q (q (w 0xcca1fec3fd0de1 0x6bc0af807d03ba 0xb0c0e082dd00a6 0x17c40498467058e) (w 0x151c2b885970ac2 0x16b429a830f0e9e 0x116c1a8834f0796 0x15242eb878307d6)) (q (w 0x153c2c787110bce 0xc742a885530aaa 0x1c64033878f0646 0x14e083884f0c76) (w 0x13a415083fd0a35 0x14a03ec3d707c6 0x113436a863b029a 0x14140ca86a100fa))))))) (q (q (q (q (q (q (w 0x1a6c2bd82f70caa 0x12f4227811b0ae6 0x14e15c84d30876 0x139203ec09b04f9) (w 0x1502049c51708ea 0x17fa0afc38f029e 0x15cc3b788bd0746 0x14c34d843b032a)) (q (w 0x9f61c7869680a7 0x10ec36a86250e95 0x52c32542a18806 0xa84187c74b0d86) (w 0xc760a7874a8543 0x1a2c02984030876 0x127435243238e62 0x100c21d81950d86))) (q (q (w 0x11341b985730d56 0xa821a7c05307ba 0x199a150c4030876 0x1c540a980690352) (w 0x11cc31d84a903e2 0xa8445e85270daa 0x193c1b988010d56 0x1134191834f083e)) (q (w 0x14c1ee869b0ae6 0x1a619486e080a7 0xfec41b809b09d5 0xa862c0813882a7) (w 0x14ca191c2190735 0x3443de4297852e 0x149c2958686869f 0xfae37e82c686a3)))) (q (q (q (w 0x1a1a0a8c1510cb1 0xa3433643fd8dba 0x152c332445b8c96 0x19ca239c0730d0a) (w 0x5f423e4517829e 0xabc46e417d8656 0x1a2c0af86a488fb 0xf5c14c415f86a2)) (q (w 0xd46029867e8533 0x6de1b98367036d 0x15cc14c86530899 0x10ec0af4547832a) (w 0x57e1a882e90a8e 0x53c2fc859f0cf5 0xdcc21d84a903d2 0x7c443741e986ce))) (q (q (w 0xd9c1b985f90952 0x19ec28b859e8a8f 0x7a433081710a8e 0x175c33c86730876) (w 0x198c28f85450af2 0x65414c844d00a6 0x1e420f4c7310ae6 0xa14130887f0282)) (q (w 0xc7228bc73108e6 0x11cc28b851b0806 0x8a40b484f90e62 0x125c0d482c9059e) (w 0x132c25b84a903e2 0xdcc1b6843b0bf2 0x11340db866106ce 0x1a740b8866c836f))))) (q (q (q (q (w 0x1dbc26f87408453 0x100c20f830e8593 0x1cc421d84a30592 0xdcc0af844f036e) (w 0xa6422681e906ce 0xd420dbc573032a 0x1d020dbc1b705d2 0x15cc22687d707c6)) (q (w 0xc3a1815c83d3 0x6f411e87810fd2 0x222c24b829f02d2 0xd9c2fc84cb0952) (w 0xbcc226836d06e6 0x6542b9815f0532 0x15942cf415d836e 0x1cc0d4814f03c6))) (q (q (w 0x7f421d82c90956 0xb2633d82f30cc2 0x10ec16484030d85 0xdcc1b3867b0ce6) (w 0x57c029815d03d2 0xbbc0db81950ae6 0x14e0db82eb036e 0x132a0aec5810c6d)) (q (w 0x125c409415f892e 0x6de15584fc832b 0x125c15888170329 0x5c42ba41e982ca) (w 0xb2610e87d28563 0x219a187c70707e1 0x4f218ec1390d62 0x1e641c2435180ce)))) (q (q (q (w 0x1114131850086e7 0x104c2d6444d8efa 0xbcc330440f881e 0x1fe2227c8710827) (w 0x11ce28e851b092a 0x28a255c0730709 0x28e28d828305de 0x12de1c5843f08bd)) (q (w 0x1afa26fc53b0279 0x169a27ec637071e 0x78228bc3cd0122 0x63441e41e1831a) (w 0x78c047803d0026 0x15e409e813b03ca 0x1d5a047c2510d9e 0x1a020e8c78d03a2))) (q (q (w 0x64c242453b896a 0xc0c0478300890b 0x1dfc051408f8b46 0xffc1fd851d067a) (w 0x3da153c41f054e 0x12a219ec1270d56 0x22a024c0490e4a 0x12a22a3c0ef0d56)) (q (w 0x39c045454986de 0x59424f40e7824e 0x118430c8384893f 0x14f44364551871e) (w 0x23434445618aa6 0x15c61d3874c8acb 0x137a2bac70707d9 0xa6c149435b86b6)))))) (q (q (q (q (q (w 0x10c02783788527 0x160611b827a8af7 0xe0a178c2f10cc1 0x1bf416245978c22) (w 0x17c61d383f0858b 0xc7646d831d0ced 0x17fe25183650f15 0x11da308c43b08bd)) (q (w 0x1b9223bc77b0672 0x186630f87910a7e 0x186a32ac5c907e1 0xdfc1f846679086) (w 0x1be21bfc431027e 0x1b5a015c02b0192 0xe6404540c98e62 0x18dc178443180ba))) (q (q (w 0x99e12f82668d63 0x8ea35fc7db032d 0x6442f7423b849e 0x43e1aa810e8323) (w 0x1ad423483390cbd 0x1cc436f8682849f 0x101420385ac8673 0x197e18f86208bdf)) (q (w 0x44e21981130869 0x186a2f0c1450bc1 0x156c341461b8e62 0x19f414786728ab7) (w 0x19dc2ad83388dab 0x1a5c083867a8673 0x197632e851e8ab7 0x4ea36ec2370ed9)))) (q (q (q (w 0xa1c14582d71132 0x1e442c286cf017e 0xbdc398851f0e3e 0xb0c16a85328dbf) (w 0x2282370c137111e 0x1b843ca85a5110e 0x1cc428f8543045e 0x1b403886e185ee)) (q (w 0x1b7c16b828b0dcb 0x15142cd83010606 0x1e8236fc2f70e62 0x5542dc46f186ca) (w 0x1a618880688b73 0xffa249c4930695 0x56c04546f9883e 0x30c18787fe8dfb))) (q (q (w 0x1c060a58648861f 0x15222f8c31f0be1 0xf641e4454986ca 0x1a940fe868a87b3) (w 0x20341ec851a8e0f 0x1c561ab84a887b3 0x82a2acc5590dc5 0xcd424246e388d2)) (q (w 0x1176204845c866b 0xd3e18b87d7069d 0x56c11082af0619 0x1c66293882a8e2f) (w 0xa62046c5230119 0xc4432942998626 0x159639885648a47 0x113a27ec52709f9))))) (q (q (q (q (w 0x14ac25f444f8a52 0xbdc3988300897f 0x4f42a7859b0603 0x236282808c8a53) (w 0x1542290c52111ad 0x149c279452b8a4e 0x33606682a689e7 0xa02153c41f0ee1)) (q (w 0x15f410645278912 0x6a42a6420d8aba 0x12e625c84ce8a9b 0x24a03ec07d09d1) (w 0x173409d409389ee 0x22cc265442d885a 0x8fc25985ff099e 0x191c05a86688aa3))) (q (q (w 0x454020812e8abb 0x74c09440418232 0x3c40ad8032822b 0xb1443140f381e6) (w 0x194409d41d390c2 0x91427542c590c6 0x11408c42458782 0x50409585068afb)) (q (w 0x191e36a86628b9b 0x19b4343828f0d45 0x1cc31486ee8ca7 0xe5606383948dab) (w 0x4a21f2c3e50cfd 0x73425640418082 0x8dc35341cd8946 0x1aac40842c7858e)))) (q (q (q (w 0xe3c34343dd87ba 0x1c961c7867a8ddf 0x1d0623481970399 0x1bfa0afc4b302bd) (w 0x52c13246ff89f2 0x1d0e27b831684cb 0xee1c0835f0075 0x1f223a6c6ff0399)) (q (w 0xb0c160803d037e 0x10243b886928e9f 0xf743ef476d8806 0xaa418647738912) (w 0x194643086508ef7 0x110a3bfc8a90cd1 0x110e22f86b9080e 0xcba22fc73d00a5))) (q (q (w 0x134c3f04005800a 0x64c0c6846e865f 0x1a041b787568327 0xecc20c83fa8e7b) (w 0xd1440e87b48f07 0x20ca3ccc469064e 0x1e861d98609104a 0x1b122a8c5670aa1)) (q (w 0x1b4c25647b98812 0x6941a444a38946 0x209c1a283168693 0x7ec032808e868b) (w 0x22b2369c51f095b 0x1864432429d853a 0x754252461983fa 0x9fc0f581a283ab))))))))) (q (q (q (q (q (q (q (q (w 0x1f428d41eb8912 0x1f61d984f707f6 0xc4c20b83b30edd 0xf4e1e9876e894b) (w 0x966123825904b5 0x96e1fc847502a5 0x13a423a809b0801 0x11d412244e589ca)) (q (w 0x139428883f904b6 0x139614a889884b7 0x16b23dec3cf075d 0x1d2c362843d071a) (w 0x1b5c37d84b7081e 0x10ec3e28022881f 0x39e0aa80e68f87 0x10d41a6843b0f09))) (q (q (w 0x184421947858872 0x165c2a7834d0bae 0x10ce3c280f90276 0x2d43ca82bb04ed) (w 0xdfa2cbc51f0b16 0x11da05ec3a9017a 0x16921bfc1d10912 0x1cc43ca85fd0576)) (q (w 0x41c09f43a985ee 0x73e0e782e6827f 0x17f61f183d709d1 0x19e033837306a1) (w 0x14d206ec0dd0d4d 0x11621a8c43d087e 0xc5a1b9c43f0716 0x1a9a03ec7d700fa)))) (q (q (q (w 0xd142fa443f9072 0x1e1641a87308c23 0xfac16247d38186 0xc0cd43eb8ca2) (w 0x13ae27586a68fb7 0x13aa1f5c62707d5 0x13561d1846309aa 0x220423881f10c29)) (q (w 0x15e42de85e903ca 0x171e0b885cb0b8e 0x172e174846910ad 0x11ac313c2e910ad) (w 0x11aa3efc167111a 0x1c8c2ea83650e86 0x874267830d0396 0x76c28d87df02d2))) (q (q (w 0x72e2228731032a 0x1c8e0b481b7062d 0x12540e584b50966 0x1f9445e8731032a) (w 0xfba0e5c7310566 0xfaa2e3c31f0b8e 0xf1c0d48237025e 0x89c42c85490d4e)) (q (w 0x1cc417481db061a 0x9a413383710966 0x19fc3c2816710b6 0x122439882e900e6) (w 0x1a0432684b30f1a 0x12243c683dd0d96 0x12cc03985c70d42 0x22f43c287dd0186))))) (q (q (q (q (w 0x108c20f84210d26 0x1cc415981cb0806 0x1cf442887088397 0x196c3e987dd01f6) (w 0xc2c0a082e90cfe 0x1a4c20181cb02ae 0x99e45e8731083e 0x6a411f85d50e45)) (q (w 0x1c1423781e708c6 0x5c42a985550bce 0x196c3508065116e 0x12543c2867f0c76) (w 0x11fc45e8195088a 0x56c0ab82670fca 0xba415981cb0282 0x11cc27541cb8e62))) (q (q (w 0xa14116823708c6 0x5c4150827b08de 0x1a0426686a108fe 0x3ec31e821d096a) (w 0x50c2a985e70a7a 0x2d4174867f0cb6 0x72c32787310f0a 0x22340db87d48287)) (q (w 0x17a440c85d4836f 0x9ec15885870352 0xc24020426782e2 0x146c1dd83db076e) (w 0x1a9c2fe84f709d2 0x1cc133822d046e 0xb9418b86a108fe 0x50c3d48681099a)))) (q (q (q (w 0x6dc0b4821d096a 0x2d4174867f032a 0x72c32787310f0a 0x52c2a684a88287) (w 0x5a4164836500e6 0x76c23681710fbe 0x1cc43c280b5032a 0x12cc18a81cb0c9e)) (q (w 0x122439f41b78286 0xc540db86a104fe 0x50e45e81db0286 0x9ec2c385e908e1) (w 0x1464350847f02e2 0x8dc0b482ab1112 0x2d433f86a703d2 0x12d40e5864f0f0a))) (q (q (w 0x50c25987d70d26 0x6de39882e9117a 0xd1435080730b8d 0x12cc3eb8693036e) (w 0x1e1405a81430806 0x6de0e5864f117a 0x7a60a0879d0c49 0x17ac367814b0c6d)) (q (w 0x193c05a847f08de 0x1a840b884630396 0x1e14175801d08d2 0xc1c26642a18e62) (w 0x99a155c7310a32 0x1a9c313823700e6 0x122415086a108d6 0x76c0db82ab08fe)))))) (q (q (q (q (q (w 0x1e1405a82e90cfe 0x72c3278731117a 0x1cc0f4835a836f 0x132c0f883050d96) (w 0x1e1439880b5099a 0x11ec35042678c9e 0x1cc357816b02e2 0x7c4182833b03d2)) (q (w 0x99c2598281062e 0x6dc28983df0a22 0x50c45e8785016a 0x50e39881cb0c9e) (w 0x1d620dbc073027d 0xbb433041438286 0x50e39881430397 0x1612002c0050d4d))) (q (q (w 0x19ec34383fd02a2 0x1cc2ab41e98286 0x6d408c42678286 0xa8604a81d90256) (w 0x97c097837100c1 0x40405e425f84c2 0xaae3cd8382817b 0xac63d584fb0ea1)) (q (w 0x63c11b82870e9d 0x8dc0ef865c8593 0x1a9a0efc1430dba 0x11a437f43058bb6) (w 0xc2e1de86a68613 0x1a9a11ec23d0d4d 0x13e435342418482 0xd6e27386a68677)))) (q (q (q (w 0x1a9a1ddc4e90d4d 0x134c27f43bd88d2 0xfae37486a687bf 0xf22181c1430605) (w 0x50c23043c989a6 0x108e0a1850a8843 0x1a9a1d9c3b30d4d 0xf0435343b7876e)) (q (w 0x11860a184c48783 0x1162234c1430985 0x134c12544598286 0x11c627b86a68497) (w 0x131a17fc14305fd 0x50c38f44738286 0x11ae269846a8987 0x1d2a262c4d30e7d))) (q (q (w 0x1d1435344c78286 0x139e2d586a6899b 0x1692274c1430b69 0x1e0435344f78286) (w 0x13ee0a1876689f3 0x1e8a27fc7ab0d4d 0x1e9c353450b89a6 0x146635a86a68a27)) (q (w 0x1b022a2c1430a89 0x50c28445498286 0x147e0a1851e8a13 0x1b5a2a6c1430c39) (w 0x50c30f45578286 0x169630486a68b0b 0x1a9a2d5c1430f29 0x1eb4353427f84fe))))) (q (q (q (q (w 0x171e26987a48b6b 0xf1a2eac7030d4d 0x134c1a043c789a6 0x176e3f486a68683) (w 0xa522f4c81b0d4d 0x20ec35342958286 0x7600e86a68bd7 0x1a9a2fec1430d89)) (q (w 0x1de435345038a06 0x18763b886a68c13 0x15022c9c5930d4d 0x97435345418286) (w 0x187e41b86a684bb 0x1772312c85f0d4d 0x50c0a445dd8286 0x18f641886a68293))) (q (q (w 0x2052152c1430549 0x2164353465d89a6 0x1ad63bb86a68d03 0x1c32360c1431089) (w 0x50c0ce46c58286 0x1b2e0a1880e833b 0x1cba36bc1431149 0x90c35346e98286)) (q (w 0x1aee35d86a68487 0x1a9a37fc1430ec5 0x14c353420b8416 0x152e0a1854a80a7) (w 0x1a9a0a9c1530d4d 0xeac35347038fce 0x138627086a68757 0x12da226c4d30899)))) (q (q (q (w 0x50c04744b78286 0x15c60a18570811f 0x1a9a384c1430f21 0x134c280470d911a) (w 0x17860a185e08a03 0x1b72127c24f0d4d 0x68c35346dd8286 0x197e0a1865e8347)) (q (w 0x201222ec14308b9 0x50c310471f8286 0x1c8e269887c8c43 0x1a9a1ecc4d307b1) (w 0x50c33342a7854e 0x24e04986a68ccf 0x1a9a397c8030d4d 0x117c35345f58bea))) (q (q (w 0x1cc63a086a688bf 0x1562163c4d3058d 0x1db435345598286 0x110e0a184428e7f) (w 0x1a9a3a0c7bf0d4d 0x1d343534245848a 0x1b4e0a186d28e87 0x1dca3a2c7990d4d)) (q (w 0x1b8c35344d389a6 0xd161a286a68dc7 0x18620f5c1eb0d4d 0x50c20746198286) (w 0x1d2e3d086a6881f 0x1a9a228c4510d4d 0x50c251474d8f06 0x12b60a184ac8947))))))) (q (q (q (q (q (q (w 0x1a9a272c14309c9 0x96c35344a5894a 0x165e0a1859684b7 0x1ee2219c1430865) (w 0x50c1b9474f8286 0x1f603e86a68287 0x1a9a1b9c6110d4d 0xab435345cb8b96)) (q (w 0xac615886a6855b 0x19ea184c3090d4d 0x12c2af43fd87fa 0x25408c812a8abf) (w 0x118419a84688233 0xe5e1cb87fc866b 0x13da230c4f30cf5 0xd541e34469846e))) (q (q (w 0x17142a643c7862a 0x175c21046118a1e 0x2de05b840b0a9e 0x1c0a210c0730e3d) (w 0x13b4211454f86aa 0x1d4603286c48d4f 0xa3c211859d05fd 0x51407e82668847)) (q (w 0x9dc441827481fb 0x87c02d808a828b 0x20b401480f6843f 0x77e0ef871e8b3b) (w 0x14cc0b681f903c9 0x78a3acc135111e 0xaf412882dd0386 0x119443a84d885bb)))) (q (q (q (w 0xb7416081ab0ec7 0x5bc29b85e30b2a 0x40c09980ff02e2 0x8dc0ef84f704f6) (w 0x147c2a1858b0af2 0x136216ec54d0c06 0x94412a88471096 0x6b429b87590bc6)) (q (w 0x4c436b86dd0356 0x180c16e80bf0176 0x147c2a685790b16 0x15d409e4131846e) (w 0x82c04d863c85bb 0xf7204dc5eb087e 0x184434d420b8ae6 0x98c0b440b98172))) (q (q (w 0x85410884450efa 0x85614782fe8423 0x12fa17fc3e50d15 0x15021f2c28f0812) (w 0x7fc3a84397872e 0x12fe32a855683ff 0x21022b9c75b0d51 0x55c093413f827e)) (q (w 0x15d60a58640824f 0x18d40a680650985 0x9ec11b88ba80cb 0x194469867102e2) (w 0x153429e85570e1e 0x3e421081ca80cb 0x155c37d84588b2b 0x49c21d840309c6))))) (q (q (q (q (w 0x1bf22f1c6b700b2 0xb940b485e30442 0x1654092833d05c6 0x38c07086b700b2) (w 0x55c06a80af01b6 0x36e175800301a6 0x3862ab85bf0709 0xc640e580e380e6)) (q (w 0xb4271833d87f2 0x20b40b483c901ee 0x49c17182e500a6 0xc5402c8617024a) (w 0x1940e5459582ae 0x2bc17583f708f6 0xef43b7433d867a 0xc5c19e83b302a6))) (q (q (w 0x34c06d80d50b2a 0xe920a9c2eb0006 0x138c0a983b10f8e 0x6640cf831711ba) (w 0x1654018802d034a 0x34c06f80d501b6 0x9aa0a9c2eb0006 0x6662ea824b07be)) (q (w 0x8aa0cfc3c900a5 0x49402b805505da 0x37c0a984810c0a 0xbac00180d302ae) (w 0x3dc11a882c82a7 0xc069815702a6 0x1920a9c0db05d6 0x14c17480658b8e)))) (q (q (q (w 0xd9c18b835905d6 0x198403b812b00a2 0x83c02b81c9119a 0x23020e4c157061a) (w 0x4843d8420f8006 0xe7c126834a8457 0x83c115812b0f8e 0x5a40d0871701ae)) (q (w 0x55c06c830d014e 0x164467812a841f 0x8ac03283168457 0x15e40f181a905d2) (w 0x55c05782eb0a3e 0xd2c18c80e080cb 0x1641cf84e3062e 0x83c03280530256))) (q (q (w 0x84c330807700e6 0x7240b487170342 0x354057830d03e2 0x35c06c80db02ae) (w 0x34c0a980a9014e 0x232a032c2eb0006 0x1a843628171027e 0x1c3c2bc87b10ce2)) (q (w 0x2bc17585570a3e 0x38616f866100e6 0x181407083270925 0xc6407140e1873e) (w 0x1441bc84a10d92 0x1dc330887906ae 0x232a028c4e3073e 0x21043878579036e)))))) (q (q (q (q (q (w 0x1b140b885570a3e 0x1ec433880510d42 0x198403980e1062e 0xb7c30280af05d6) (w 0x35c06d80d505da 0xbac00180d30152 0x54c032811f0246 0x20c02486fc80a3)) (q (w 0x47c02882210e4e 0x35c03282e50c0a 0xc069815702a6 0x1084330404985d6) (w 0x12417680af01f2 0x14624b86f48093 0x69c1d98031062d 0x1adc127818707a6))) (q (q (w 0xc4016839c80cb 0xc5c3d885c68063 0x69c0548123030e 0x1adc032803101ee) (w 0xbac3aa84d10966 0x88c18682ed0006 0x3da018c157055e 0x1adc18b876f07b6)) (q (w 0x19c42a586a080cb 0x12cc1ab84a90352 0x694032807780e6 0x91c018848d0932) (w 0xbac0b282af05d2 0xc6176866102ae 0x1adc02c85990249 0xc1a484c90ebe)))) (q (q (q (w 0x1640974065814e 0xcc3af86b707ba 0x67a019c0a70006 0x3dc19f83f90332) (w 0xc44189841d00c2 0x29c03286f50066 0xba4113821d02d2 0x18140ab82eb0902)) (q (w 0x13402583c48067 0x3644168057024a 0x12401886050066 0xc06a80d302ae) (w 0xce43b803185d6 0x12602f81d70e6d 0x4bc2fc84b50e6d 0x20b417287f10092))) (q (q (w 0xbac01980d50036 0xc1c06f80d902ae 0x56411384308037 0x136259871a8093) (w 0x19c202bc21d0971 0x166124864f0172 0x148c10b87df0c99 0x189a030c4b30bf2)) (q (w 0x59c38682ed08d6 0xc3415980aa80cb 0x19340b482e500be 0x654259831500ca) (w 0x85c3ec406580c2 0x59c171804d0256 0xd94254837102ca 0x1362598311093a))))) (q (q (q (q (w 0xbb433080770379 0x134326871b02c6 0x19424e83650952 0x12cc18882eb00c2) (w 0x20240b4404d85d2 0x1eec1e340618966 0x6d4004801b0b6a 0x25405583650542)) (q (w 0x15c2fc830d03b2 0x18410e82e500be 0x12cc02682e9062a 0xc341cc825e8037) (w 0xb8c0b385f9099e 0xdb43f1812a80bf 0x59c259836506e2 0x462030c21705c6))) (q (q (w 0x6f443984a906d6 0x15ec38a40658966 0xb8c0b384b300ca 0x142c02c869280cb) (w 0x85c030806480b3 0x12cc174801b00be 0x16618a805880cb 0x16423a87d9094d)) (q (w 0xbac1548261024a 0xd1a03bc2e302ce 0xc0038031014e 0x12a423a81bd00b2) (w 0xdd41b380770c4e 0x18426580650896 0x17c10b82270b96 0xba4175801b02ce)))) (q (q (q (w 0x6e259804d1012 0x1cf424484c503d5 0x6e18a804d0036 0xf2c0488793075d) (w 0x1c418f865f097e 0xde26185ab006e 0x1c22026c2ab0709 0x42c094405984e2)) (q (w 0xf8c1b9405f8f8e 0x144c2b38593062e 0x11fc3534061877a 0x1de1de809a80cb) (w 0x10d2048c2d9112d 0x16ca055c3550eba 0x2e61de8165047a 0x2e40e6817b048d))) (q (q (w 0x4ea05cc3bd0346 0x1eca06bc06d020a 0x1a3c26740b18162 0x4ec356830281b7) (w 0x12c444285f681bf 0xe3c0138473038a 0x110417d8396804f 0x386101820705b6)) (q (w 0xef40d1806506b5 0x9dc13c822d02d6 0x2132032c53d0c1a 0x1ba2071c317068a) (w 0x1aa4338868b051e 0x12cc02b85ca820b 0x17a425985ff020a 0x15e28c847f077a)))))))) (q (q (q (q (q (q (q (w 0xc2c02b85110039 0x146406e840102fe 0x5f43a28403068a 0xef400187bb0656) (w 0xf043a584fe803b 0x2e202bc3bd000e 0x22e2082c247093e 0x6e4082850302ca)) (q (w 0x38c188823f06d2 0x241de861f0766 0xfea082c01d00ae 0x38e1a280e30766) (w 0x241b488d50209 0x15c07183bd0966 0x128c2ad4105803a 0x138c31486d500e6))) (q (q (w 0x11e40d285cd010e 0x140c0b482e70172 0xbac33083bd008e 0x79c36c82c4808f) (w 0x9a42e6855f00e6 0x214c1ad816b0f6e 0xbac0238165047a 0x117c33084b3020a)) (q (w 0x6ec2da836f0086 0x12c02781b9036a 0xc5400e80570012 0xef4071823f0352) (w 0x1dd435a8168808f 0x10b433b404b877a 0xbfc328807303a6 0xd6c12c82b70a0e)))) (q (q (q (w 0xe8c398870d0676 0x12c0cd861f07e6 0x6d40dd845f0cc2 0x1cd402183570372) (w 0x8fc0d4801d000e 0x10e02383bd01c6 0x7b40c081630ed1 0x96c27581a30482)) (q (w 0x241e082450486 0x8fc00e80470086 0x10fa021c3bd01c6 0x10c312863d0afe) (w 0xef400e80e3047e 0x147c039808e8087 0xd42025c1fd008f 0xe3406b804f911e))) (q (q (w 0x155c2fe84c70e1e 0x14c41c685ae80af 0x16fc05f8383070e 0x4e2043c5570986) (w 0x1eba05cc2770e16 0xcac06e40e39092 0x1a1a00ec01d0042 0xff44494021829e)) (q (w 0x19d445b41058d0e 0x1c3c11981bf031e 0x1774365810503d2 0x196433d85570b56) (w 0x416343815107fa 0x17f2091c2670cc1 0x130a094c62106fa 0x546039813f8186))))) (q (q (q (q (w 0x183a082c49b0209 0xd842a04153818e 0x17bc0ba838b063e 0x4a429b85390ad6) (w 0x16ac261810300e2 0x55e2ab85bf033a 0xc5a0acc2d30581 0x1f1c21a83c70772)) (q (w 0x59613381ca82c7 0x59e2ab85bf0099 0xfea0bdc2f30245 0xa64229417d818e) (w 0xc600380308303 0x2da0c3c19f04ad 0x102c13240b78296 0x66615e81e2832b))) (q (q (w 0x15e409d819f8602 0x32428f870f0b46 0x101c202850c8343 0x16f42a086b906c2) (w 0x6962a285d70b0a 0xe3412a81c30321 0x152437486070e12 0x10d20c8c14f0e9e)) (q (w 0x42c1b141b58616 0x18f4022879f0012 0xa437840458616 0x42c31d87030012) (w 0x1adc1b1814d0f8e 0x11431e84510e8e 0x52c32781410616 0x5a441688ac808b)))) (q (q (q (w 0x17404182210436 0x53c31d868b0052 0xc5c0a08363029a 0x193c3a6800900d2) (w 0x27c1dd410b8296 0x29409781270f6e 0x18ec345805d00a6 0x107c1b1814d029e)) (q (w 0xf043a383fb062e 0x1d340a0810b024f 0x42e022814b0c9e 0x193c3a68141024d) (w 0x17ec01341278296 0x1a8442a85450a42 0x12433886a5003a 0x53c31d868b05d6))) (q (q (w 0xd741b186a9029a 0x5c20186b7083e 0x42c0938009003e 0x5e0a5864f008a) (w 0x43c04a83c90801 0x10ec33f86f70632 0xe3c3618131070a 0x16f403983150282)) (q (w 0x53c02e81470b0a 0x20a2013c14d0c76 0xe12022c399044e 0x1a941c780270982) (w 0x53c31d868b008a 0x16f40398363029a 0x53c34581cb0b0a 0x1a2c1758671002e)))))) (q (q (q (q (q (w 0xca40044017829e 0x9e0548097062e 0xc5c00c83b50011 0xfec01385b901de) (w 0x1adc0a0836307fe 0x5e0a5864f002e 0x5c00cc14d0c75 0x9e1f980a2802f)) (q (w 0x213c25685df0d71 0xcac40540458c76 0x2342024c6a10e26 0xbbc20082670616) (w 0x34400b82f30cc2 0x1cec31d40a38006 0xa1406f816903f6 0x9c46885db0dce))) (q (q (w 0xbac345830b07e6 0x57c0b4402785de 0x100c02283990e76 0x9401383fb09f2) (w 0x198400b80730146 0xc175868b05e6 0x11b4252834f01a2 0x228a012c4bd0092)) (q (w 0x9e2f8831f0fa2 0x116160803d0585 0x1262ee826f0b55 0x156416b80390f91) (w 0xa2c11b85dd0dba 0x121c34040a3850e 0xef430f40d1877a 0x42e1c7843281df)))) (q (q (q (w 0x4cc28784550ae1 0xc7c152410f826a 0x94419b8484824f 0x175c18083030e32) (w 0x1f5c3be41318b36 0x1f5c22241b78e7a 0x98c0db41b98e7a 0x1bcc10a41b98372)) (q (w 0x1d8402741bb8e72 0x13e38786fb01ae 0x16ac03881010a71 0x35c20780b10986) (w 0x1502058c5570e1e 0x16fc1c5838306be 0x41c33941bd8aae 0x14b41a841c38d06))) (q (q (w 0xe041c180110662 0x4606b81010856 0x131a062c5310189 0x14d20e2c535081a) (w 0x35c4478057081a 0x147a0e4c5570e1e 0x2d40ce41d3811e 0x76629e854c83af)) (q (w 0x1cca0a5c14b0c9d 0x8ba0f4c1ab035a 0xb0c36581ab035a 0x16ca0d6c51f0a86) (w 0x6b433041eb877a 0x5c38f8075017e 0x19fc34d8063020e 0x1adc04183650fde))))) (q (q (q (q (w 0x2b408f80e7083a 0xcc076811d01ea 0xabc23e82d3072a 0x6241108717005a) (w 0x50417586710296 0x1743768316802f 0x39406c80830112 0xb618680410152)) (q (w 0x2409780e9003d 0x5c302401f80b6 0xaa400b816880bb 0x52c0a0805d061a) (w 0x1fc43e3801e80eb 0x7e004802900d2 0x1f1c07286ed0115 0xc4086812b024a))) (q (q (w 0x52c03a805b003e 0x7e0a0805d061a 0x29402f841d0c61 0x52c02e801f018e) (w 0x3ac1fd401f8282 0x46422b85470142 0x31c052816900b6 0xf5c0c3405d800e)) (q (w 0xdda034c04107f6 0x1a435b80eb0d56 0x229c0b440698082 0xfec0c3802d0afa) (w 0x17403480a901d2 0x174019830d0552 0x5040a5830d0552 0x5c302801f002e)))) (q (q (q (w 0x32c3b2401f85d2 0x9ac3918052805b 0x17c04a8125013e 0x3c4017807f083e) (w 0xce05380c7072a 0x14c125872304d5 0x494097841f021a 0x24018805501e2)) (q (w 0xaa4053802d0066 0x52c174816905d6 0x7c10d80170282 0x5c00f821b0ba2) (w 0x153a00bc1470cb6 0x5c00c401f8f8e 0x11cc18c86cc802f 0x22c03181f1070a))) (q (q (w 0x5c04c4019810a 0xb63a38316802f 0x12018c0af08d1 0x2844554005818e) (w 0x2941da83fb062e 0x7f40e94033818e 0x156159844480a7 0x72202ec3a30ccd)) (q (w 0x15142eb86ff096e 0x1a629c85ee80bf 0x1d62fe86150dd1 0x78203fc1010b55) (w 0x15c43414083831e 0xdc34a40858386 0x9ec11684d48113 0x130a045c171113e))))))) (q (q (q (q (q (q (w 0xedc39740958252 0x4ec01f8126813f 0xe343e081c700da 0x1b3c2e285bd06c2) (w 0x161426385fd0182 0xc7c32f851f0a9a 0x217417c82c88143 0x1b4081871e814b)) (q (w 0xa440ba85690a62 0x162c11b885d04f6 0x30c2c040a78a3e 0x2b606186708153) (w 0x1ffa063c5630289 0x14e42f240d98ac2 0xdec21740e588ce 0x1c42d340e78a82))) (q (q (w 0x72403a84c3081a 0x19f4384876103e2 0x4043bf84b70c8e 0x35c37d81c3020e) (w 0x72203ac5570e1e 0x12dc33e86630ec2 0x19c2074c5570df6 0x16ac07386a9009e)) (q (w 0x13e2ab870f0276 0x22fa033c40300cd 0x198403985570e1e 0xb54211817681cf) (w 0x20842b4848309de 0x14b429885f30b5a 0x3ae0fb80130a72 0x14dc1a9801510d5)))) (q (q (q (w 0x79c15f84f10b52 0xbcc03a401581d6 0x186c38882f3009e 0x198403988be80eb) (w 0x2642ab870f00ea 0x10c34940758d36 0x3b605780c301d7 0x3c4014809d01a9)) (q (w 0x1864209409d81ee 0x19ec078c38f01ab 0x41c0bd40f58cfa 0x1a64078869681ef) (w 0x3c603a80f501ee 0x224c27b823101c1 0x19ec206852501d2 0x118433e86630c8e))) (q (q (w 0x17c208805681c3 0xf241ed804080bf 0x5541fd85c70066 0x155c2e7804e8067) (w 0x1d407880e1020e 0x2bc16980328083 0xce434986330876 0x100c19684f71126)) (q (w 0xf942d182090a82 0xe3c2798237051e 0x1a5c334851f0a4a 0x3c402086770d32) (w 0x1992019c14f00ea 0x1a0c37f817b00be 0x132020c6730386 0x1a4c1c7810f087a))))) (q (q (q (q (w 0x147c36780bd002e 0x172400b86930b9e 0x1a4c04285570b7e 0x1a1c0208683002e) (w 0xce03a80330d12 0x1a92026c05f0dfd 0x4c4239404f80ea 0x16fc008405f871e)) (q (w 0x155c27985410d9e 0x2161c7817b0a3e 0x21413e80d50d31 0x167c0088718810b) (w 0x154c2ec85bb0272 0x191c1c780ed00ca 0x46019867d0cc6 0x3aa06ac0ed0cdd))) (q (q (w 0x2bc1c780d50e9e 0x13c04280110dfe 0xd82008c0750066 0xb641ff850d0632) (w 0x10442068693015e 0xea444985bf0806 0x155c27983e50a82 0x19a413e828f0cee)) (q (w 0x1d404280110d32 0x1043444011809e 0xce0a780118022 0x4d4036862307dd) (w 0x50c22c843d02ce 0x15142eb838f0812 0x155c2e485cf017a 0x5c349851f0d9e)))) (q (q (q (w 0x1a2403a86870d06 0x52008c0110066 0x155c2df810301fe 0x7dc28f85790986) (w 0x1d840de826703e6 0x168c0cf85450bae 0x56039851f0af2 0x1aa4179866102f6)) (q (w 0x11b430d86010cfe 0xce25e80110852 0x1aa4020c5250ce1 0x6bc29b856e809f) (w 0x1b3c2df806680eb 0x19e28f85570bfa 0x15ac278872d0289 0xfec1df8008810b))) (q (q (w 0x40c27484030f76 0x2fc0428537006a 0x1d4c34980af0176 0xa3c10082050c5e) (w 0x11b4338863b046e 0x19fc02786a90022 0x18e201ac4150066 0x180400a404f8da6)) (q (w 0x13c00ac2670c36 0x10a4236867f006a 0x1fea01ac4bd0022 0xb1a027c7b10156) (w 0x13c07c80df1122 0x1a4c32d80e30f8e 0x1dac048816b015e 0x45c2c686eb10ba)))))) (q (q (q (q (q (w 0xa3c11b83030b36 0x62c0ec8846809f 0x12f416b82d50fee 0x212048c28f00f6) (w 0x4c0c581bf0a6e 0x1634375885d0582 0x24410a859b022e 0x8dc236810301fe)) (q (w 0x1b403a4013851e 0x163c09d82c700eb 0x211c2c485830e1e 0x2ec05f87f70316) (w 0x6ec05c82d705aa 0x1ec25e804f0026 0xa3c11b86610432 0x1aa421480150ce2))) (q (q (w 0x12f401980350cfe 0x104a009c46d0022 0x17ec02f403380e6 0x541c78618806b) (w 0x11b417986610d52 0x13e1478670802b 0x224c11b82d5018d 0x80c103804f0ce2)) (q (w 0x186428f80410b16 0x5435486a5071e 0x4c008842908da 0x14c20940138cfe) (w 0x170401140158066 0x7f4251808f069a 0x64444382968067 0x68406081f703e6)))) (q (q (q (w 0x1024039809504ce 0x1aa41798661009f 0x1a4c25e867f08da 0x14e009801100c2) (w 0x1aa402fc4090129 0x1843498053015a 0xca029c0130022 0xce03986a3071e)) (q (w 0x1a4c20484f3009d 0xc2c12e84fe809f 0x1984019804f077a 0xef4008846d05e6) (w 0xce029867f0026 0x130c10182070dc9 0x17c33786a30dbe 0xcc04d8693015a))) (q (q (w 0x4c1de801100a6 0x3ba008c68b0cfe 0xef426683b70dc6 0x1a2c0a780108027) (w 0xce1c880668023 0x3ec16c80490bc1 0x1a92024c5450b36 0x13e0398433071e)) (q (w 0x1a4a029c0bf0279 0xafc13d405f8c7a 0x216025867a80cf 0x4ec0cf88871041) (w 0x24614a80c4811f 0x167c3b0840d00f1 0x1a6a03cc38f09e6 0x24204dc67f01ee))))) (q (q (q (q (w 0x40c07f808f024e 0x6741338073069a 0x11ac17986610fea 0x9b42bc85570e1e) (w 0x23400586a10006 0x1aa42a2859b0a3e 0x14cc443878e8007 0x5cc0c581710fee)) (q (w 0x85437582d505ae 0x1043508671046e 0x12f433f80030d52 0x155c38785450b36) (w 0xe008854d0a7a 0x15142eb85fb00f1 0x4435086a90d4a 0x22001c68b0006))) (q (q (w 0x232439f81530e82 0x6d43a4843b098e 0xe8c3e0400b8616 0x15cc22e843b086a) (w 0x175c07c800b0d26 0x1a842ab85c90a8a 0x19fc35480fb0cb6 0x2e008800311a2)) (q (w 0x10605780c300bd 0x1b410382030dc1 0x2c0bd405f8dbe 0x19c4026869a80f3) (w 0x13633f86a900f2 0x11443a3801f0d6d 0x196c349864f0616 0x19c402480c3016a)))) (q (q (q (w 0x1e42d580af0cfe 0xe026800b0006 0x17d2005c10b0d45 0x1c642cf84030876) (w 0x44c4398180803f 0xc2c00386250e82 0xe001868a800f 0x10940d3404d829e)) (q (w 0xa8c0bc87eb07c2 0xa740b4802b044a 0xe243778029043e 0x4d433888810aca) (w 0x197c27d85bf015e 0x230c34281410aae 0x1a4c34484090726 0x4428380170306))) (q (q (w 0x17f2001c003009a 0xe8426280118806 0x33a014c4890712 0x82c3ee865d04d2) (w 0xb4c17f851d1112 0x12cc3848895050a 0x7443ab878d03e2 0xa600184890052)) (q (w 0xae3ab821901cd 0x3e408a80810259 0xf9c2d5831d039e 0x11143be80af04c6) (w 0x1c3c20b844d07f6 0xd04269868f0aae 0xe9c34d404d8006 0x180c3be84ed09ae)))))))))) (q (w 0x11dc23180110a9a 0xac1c4804d0d26 0x4600184890052 0x1d5c22282110e51) (w 0x122423b837f0786 0x53 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(1,16644571322),(2,1035946122064060530),(3,72846267120461842547302514),(5,74962256239666164584939534),(8,596756922445281246864336232480),(9,8523382167482679083122),(10,100612897775648),(11,1761313),(12,500951143757960956655310732688917821005904),(13,8892303533760411074717),(14,127008022519922),(15,12987494234415069798432),(16,131954281152545),(17,183626025746446),(18,9187564034427335008370),(19,6936868841790956772222886811451407),(20,75264524642109967228731536),(22,968390482211733654),(24,680106769611423799),(25,14428667921),(26,1020098864315165348949819490336),(27,4206321569051258912790),(29,100948737437589397385576518),(32,986372988440338455),(33,127008022642802),(34,1414163272303001611),(35,35737349513248),(36,292766415063351325),(37,62126769430560),(39,1080984321185407008),(40,9187564034427402395801),(41,1288059732145324039),(42,9187564043225643098265),(43,409875948293586967),(44,2398324453952643661847),(46,116006262300722),(47,34154552746585473159389190),(48,1085494518487900274),(50,127247965455200005283831830),(51,93693927983656080322551830),(52,3283912300070531317766),(53,222654258888719),(58,1697298636805591130118),(59,8523382168582190710898),(62,9187446934790850691186),(63,50029926727699),(65,1360118426701742121),(66,8855274860649296289824),(67,252565762649705129088590659594),(68,69521277921717156292329494),(69,886458763679773548573985464342),(73,75264155639667351533183090),(74,48384350355478),(76,1572897),(77,119859251175456),(78,4381530376503201160564180564213905),(79,1121520566727778418),(80,517970587902730272),(81,2332702429154313579237805771718682),(82,6369444173129997105282663248674838),(83,2454456319080673122457855635636230),(84,11437499287489785290790),(86,12214525975),(88,6107168793),(91,47834124902425),(94,12766687287315840819219),(100,3506368),(102,9187559539076192723097),(104,596756921264644585206809165938),(107,157236269940747),(108,3209985700643714891790),(109,1085497266796888209),(110,127006881923186),(114,513464784553852934),(116,74960263824607592638054423),(118,127001243869207),(121,4381495708741934918596408827347078),(126,50032141525021),(130,72542633564357355266506770),(132,27202970889757340920266758),(133,986403774698618894),(136,120410617634955),(145,11677204506),(147,56630687907854),(159,47832447057934),(164,1441187618913443865),(168,47832447180832),(171,26296313472584309996175378),(172,1414234190802993194),(174,2066283060076048810006),(175,1121528812326723753),(176,222104838832168),(177,66196584731170742476103795),(178,12952272922),(179,3357699280767576850446),(189,12281184282),(190,972895731106128019),(193,1035945574924869696),(194,8892366585803186692230),(201,1612345298024603689),(202,56630687686681),(203,1121523315976634537),(204,91276150149420264703877134),(205,8523413684433464967302),(206,3154378774),(208,58030837683970552075911182),(209,127558852329586),(210,27204041035124439351820316),(216,1819486138248028170),(219,9187577559523090161840),(220,9187564043225575891120),(222,5167644686),(226,14315218387336159625248),(227,34759827421229969580310534),(229,1581102),(230,124258371403944),(234,131956563484842),(235,30239724142617),(236,311),(239,4243016879570935824406),(244,17833574512392270791196678),(245,8560329681782390980722),(247,792729751214448679),(255,508963386433069073),(262,33852284366665173325643792),(266,11806461178467179749408),(276,8855473083357954695207),(279,17833685210871661313736710),(285,34456636623030742931537938),(286,100617462112370),(290,1017931725836279922),(292,136353804386393),(307,3154378778),(318,131956025802833),(319,9187564043225642942578),(320,1121528813937164464),(329,1116998272919207993),(333,1116992773347090489),(335,136901614297260),(339,9187464955233519591538),(342,1121515066619011186),(344,1117019715275235442),(355,11585073224686030372890),(357,1540279456911474743),(365,2250764014361208225820),(366,3247018815222586720270),(376,1531950),(386,129757875617906),(388,136904701288562),(389,120410953375858),(391,3210102802481504583694),(401,1085494517279613073),(407,1121528812863561843),(409,891425031574052344718489354278),(410,7464223873909382567510261274902572),(417,136903225057464),(418,127008157302898),(424,213311497658440),(457,12886081569),(461,1085494517279621265),(469,69823546729544850863652978),(475,120410819158130),(478,15504007282),(481,9187564043226314383574),(483,990912328907726963),(492,9187460449436949430387),(501,842271545871089778),(521,1499182),(528,3154329622),(531,119856968712225),(537,986403772484026382),(543,1017933926738837618),(545,123323420500377219753050141),(548,66196547657538609962229900),(550,9187564043225643245683),(551,11806740428032691372064),(557,8855256894083166642233),(565,15436898419),(568,136905641074802),(594,1121522765482598514),(597,183623811121199),(603,193520154026016),(605,1117010367815032890),(607,47834259308566),(609,2147663886),(611,6174736416),(614,1017933926604423282),(623,1771099123350495215630),(624,1121512317907263602),(626,6490532023206920968054703158140934),(627,1117016966630621298),(629,124258908258418),(632,1000367381845531651190460612648),(633,7584022560),(634,916111901088980375006439899176),(635,30790016974870),(636,1121511768218574962),(637,48384350666807),(638,508955139558866966),(640,134704335847539),(644,931039717331005828323848421448),(651,28110587807869520008265734),(655,432),(658,544971292731113504),(659,1121528813870055600),(660,2398346971950310670350),(661,508955141102370830),(662,213856219643910),(663,132506319282349),(667,222652312666118),(668,224851335921670),(669,1121528813869990061),(670,3449143),(671,3481969),(673,3547451),(674,413),(677,463901001343385614),(678,420),(680,132506319429812),(683,428),(684,50031738748942),(685,1080983769819512859),(686,981884784526180375),(691,132506319544525),(698,102264782405665),(699,126456722931745),(700,3547439),(706,424),(712,13208332681418425950255),(715,2250768520160596983833),(718,534848433988481306033139097735),(719,193521630543904),(720,1085494518957547689),(721,3547457),(722,124259109585010),(725,2147696662),(726,224306009833544),(734,3481935),(735,3514703),(738,3449175),(740,3514711),(743,3514715),(749,1121515066753458290),(755,3449191),(759,224306345467980),(762,990912329042026610),(769,3449203),(770,106115557032093),(772,1044962121505898610),(776,517963990832963606),(777,15090724729618744590346),(782,986407080079450226),(789,2398328957551801188366),(795,157233317150742),(798,986406526230118514),(802,117659959230487),(808,119859250954267),(809,9150666030035837517881),(819,63779392602162),(838,981902378725490711),(839,132505379938449),(840,157233317101590),(855,1771099121151471960078),(856,157242712391702),(857,2941215),(858,1121520564311597170),(859,119311441690777),(861,1017933924591100018),(862,1035947773545725979),(863,9187523510829668024489),(864,26391433527334),(865,7584055384),(866,463901001410535438),(867,1288077325875019802),(871,3547423),(872,11142297321521979711530),(875,517946946456313882),(877,10551947485561072607287),(878,517946396431958042),(879,292766415063482400),(883,1121528812863414441),(885,11437526296992653131814),(887,131954280898624),(892,1121514518004048022),(896,126454038577185),(898,3481903),(899,131954280636463),(903,3514655),(910,1035930179346415643),(912,767614100285683728870908674075),(914,131953878245434),(917,8486484158686758821927),(921,1918659564040838266886),(925,1121528812594897041),(926,1121528813870227632),(929,1121520565586559090),(932,120410617782426),(944,193522167259168),(945,8195009662498524279108251458830375),(949,1396163716999209010),(954,1121523315976364201),(957,7121289988699447361689),(959,981886985562406939),(963,9187514494833447813320),(964,1121530461929537689),(965,129757540466892),(971,131956563747018),(984,120960977182859),(986,127008761258150),(989,1040450275608019079),(990,12470525977662262501394),(993,12323411414226354020366),(994,120960977158219),(995,121510733349021),(997,1121523315238314134),(998,120410751983816),(999,132506722082961),(1000,1540294300318351379),(1003,136903762043084),(1005,8523413684433464967307),(1010,1121523865061171353),(1017,132507057684680),(1018,1017924578943811722),(1021,986399382491603098),(1023,1288077325875019790),(1027,136354006221005),(1039,224854087524358),(1041,222657211752454),(1047,1288079523354746894),(1050,1581110),(1055,1040449725651321031),(1059,11437499272096421175334),(1063,1179729),(1076,9150620988537844391975),(1077,183623408468015),(1078,1396163716999208998),(1081,132505849667754),(1084,1121523315305357481),(1085,216198623187435542),(1091,213858971246598),(1095,213858702778378),(1097,35738154893344),(1100,2176950012070290743302),(1102,1288079525166833696),(1111,1598813605334491183),(1114,102265050841121),(1119,1288149352677900302),(1121,12886147105),(1122,1080990361923018823),(1123,1117012566838542363),(1128,14631256091),(1130,124258371461259),(1132,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1e2c0cb84b502d1 0xc241de8551068a 0x4600180110057 0x1362ac800d00bd) (w 0x1e62e981bd088d 0x19c4468804d0b55 0x136352867f0d36 0x14a008c0110136)) (q (w 0x176c0b4405380e2 0xfd414140818dce 0x5a428a84f9047a 0x2043eb815f0f9e) (w 0xbcc39d8025030a 0x962528389109e 0x1344259849500f9 0x214209407d899e))) (q (q (w 0x1f6347807c8103 0xb1c13a81f103dd 0x198411b80a30dbe 0x41c03182670ce2) (w 0x150c2a6853d0ab2 0x26c33f869b0a3e 0x1f610c807c80c7 0x21625280330c5a)) (q (w 0x30c05e80690129 0x35c02980850d26 0x1c3c2e485cf096e 0x198c2a285570bae) (w 0xcc31d40698cee 0x19c203ec4a500fa 0x1a3404440858db6 0x1a4c2ab870f010a)))) (q (q (q (w 0x4417a806900fa 0x4603180030136 0x132031c05f0d49 0xfea008c09b0022) (w 0x1cf40db87d70a02 0x149c29d829e809b 0x198403981a103e2 0x1a6001867f05e6)) (q (w 0x13d203ec797086d 0xb5c15d8035040e 0x1414352844f05aa 0x166c034867f08da) (w 0x5ec2a686030a8a 0xedc04940358006 0x5fc06e87b5062e 0xd541ac83450012))) (q (q (w 0x1dd435d86b5039a 0x440018035077a 0x1a61d88786806b 0xc5a042c41b065d) (w 0x21403480898ace 0xd4001808588d6 0x17bc263408d8022 0x2462f780a0811f)) (q (w 0x1a8421d87c5024d 0x40c309808f811e 0x1cc13381bd01f2 0x155c38782f30cc2) (w 0x4433f808d0d26 0x2cc272408d806a 0x7f40fb81f30c96 0x1cc133819d0342))))) (q (q (q (q (w 0x166c1798661019a 0x23404080030a8a 0x207c0484093806a 0x6f4261813b0182) (w 0x69204ac5570e1e 0x414048811b0716 0x155c2e4831f0fa2 0xe3c22181a48123)) (q (w 0xc7c2a285d70122 0x254038806d0a72 0x155c2e4831f0fa2 0x24400a869c8123) (w 0x23404080930d26 0x5601a80110852 0xc2c2198025009d 0x207c047402580e6))) (q (q (w 0x6740de80f90182 0x19fc012869304ce 0xc179866100e6 0x560088015006a) (w 0x6e402682850061 0xcc31d82190a4e 0x19fc00182f50ce2 0x1b7c31b80a4804b)) (q (w 0x14f42a186710186 0x155c2a6851f0e1e 0x9633f80250d26 0x14e40e3838b0885) (w 0x1f4425f806d004e 0x1ffc3638053080e 0x198c050831f0186 0x1c3c2a285d70cf2)))) (q (q (q (w 0x55a013c5570b92 0x2a43b580ff031a 0x1c3c11b80c30d8e 0xc62a6853d0aae) (w 0x21434980270ce2 0x540088003004a 0x17c40f813a804b 0x9e2ab870f00a6)) (q (w 0x17c01383d100f1 0x15142eb84f30b3e 0x155c38780530092 0xce00a8670804f) (w 0x10a433f80270d49 0x5400880250ce2 0xd61538008804f 0x9c00a80770021))) (q (q (w 0x122419186088093 0x13c1de8028809f 0xc013801505ea 0x18c33f40298092) (w 0x19c406184c300e2 0x5402486930052 0x1c3c31b81ca802b 0x107c32740298aae)) (q (w 0x13e07680288093 0x13c02fc77f02c9 0xacc327404f85d6 0xe8c26d84ed0a36) (w 0x1534301804907f6 0x30c05a8693015e 0x12602782370052 0x1eec079809707b1)))))) (q (q (q (q (q (w 0x1f2c159887907f6 0x15c34986410806 0xa405780c3016a 0x12602780490cee) (w 0x231c07f800f014d 0x130c2d5863704f6 0x153429e85570e1e 0x22740d7400f846e)) (q (w 0x1b5c0e085570e1e 0x156401c80010ada 0x41c36e80bb017e 0x13bc29585088003) (w 0x17cc2d68325081a 0x99c0de881f0b62 0x1d84176866100e6 0x30c05f80010d32))) (q (q (w 0x182c2eb846d001e 0x6024804f0a8a 0x1fc29683510389 0x12dc02980d701d2) (w 0x433e86770ec2 0x155c2eb870f0092 0x17a000c2eb0a8a 0x1d2000c00105d6)) (q (w 0xd4c043400f8382 0x6f440f81030b6e 0x11b40e5807304ce 0x2fc05d80c30852) (w 0x20fa000c0010cfe 0x1adc1fd83ff0762 0x20d400080288073 0xa623887888003)))) (q (q (q (w 0x12624585a103d5 0x1f92027c8070689 0x7a40f14053883e 0xc3202bc51f0af2) (w 0x17e0f881dd02b2 0x15c232825309b1 0x5b440f85e500be 0x150c14280a902de)) (q (w 0x4cc07f853d0c06 0x10842a6851f09ee 0x30c0a0846d046e 0x5c34982eb0ce2) (w 0xd7c28b40578002 0x1b0c18d83210596 0xfc2ab85c909f6 0x8e4276866680c7))) (q (q (w 0xc8415981090a36 0x12ac20184bb07d2 0x16fc011803f00c6 0x51c2ba84210aae) (w 0x15c33d8073071e 0x1a4c17586710186 0x59a01fc001002e 0x1c943088101080a)) (q (w 0x15c01f842100e6 0x1a4c17586710186 0xfe0e58001002e 0x6ac29b85e50ec5) (w 0x11416080ff103e 0x153430182370dae 0x1160b7851f0a86 0x1140ef81330331))))) (q (q (q (q (w 0xbb4330804580be 0x15e42a182850152 0x153428f84f70a7a 0x5c34980c30282) (w 0x15e1758671046e 0x5a4302877b084d 0x202fc141020e 0x167202bc46d00ae)) (q (w 0xf541ed844900b6 0x58c21a83170012 0x1a4407c87b1078e 0x198406181410f8e) (w 0x89c1cd857505da 0x1c3c01f814d0c5a 0x1a4c02b88b50aae 0xbac0008671002e))) (q (q (w 0x100c02a84ba80b7 0x16c308867680ab 0x1a4c17586710186 0xfc02b857500aa) (w 0x11201fc001002e 0x147c2a185790282 0x8dc06184f7050a 0x1a4c2a6853d0152)) (q (w 0x1161758671002e 0x5ac13d82bf03cd 0x1f41aa83170f6a 0x14f406180f90266) (w 0x1a4c28f85790a9a 0x19840618691002e 0x1a4c2ab870f077a 0x40098671002e)))) (q (q (q (w 0x1fd202ac2eb007e 0x12ac1a683190fb6 0x41c2ad827d0046 0x16fc34886610266) (w 0x19c406185570e1e 0x400b869305d6 0x15401f83bd0cc2 0xef4024405585da)) (q (w 0xef400980888093 0x6c25a878a8027 0x1a440a0865100be 0x1824027848d01a2) (w 0x4c2ab870f0056 0x30c33083bd0092 0x5c34982eb0ce2 0xbb402a803f0002))) (q (q (w 0x5c405440018cfe 0x5c3498671008a 0x7d4117401385d6 0xf3c1d6401b83f2) (w 0x3a01fc4dd09b2 0x3436b86dd0176 0xc6437c864a801b 0x16dc1a9886b0046)) (q (w 0x2fc05a81bd103e 0x155c2df80af026e 0x174005400f8206 0x63c399828904a6) (w 0x152c36288470356 0x170c01f846502e2 0x4dc40f800f0bca 0x10a4301810301fe))))))) (q (q (q (q (q (q (w 0x6740618693017e 0x19842a6853d046e 0xbb4330826705da 0x7c40ea830c8017) (w 0x6a4142815b0d8a 0x211c31981370aba 0x1cac0ff827b0e42 0xbac08386bd0ab6)) (q (w 0x15e42a6853d0cc2 0x8dc000846b0a3e 0xbb4330800b04ce 0xafc00d86d08017) (w 0x3e4020819c801f 0x11fc029401b84ce 0x119c144846f118e 0x7e42f282751132))) (q (q (w 0x1b1440f82bf0356 0x2fc346855d0a96 0x15342f3853d026e 0xbac000872b0d7a) (w 0x1bc0074045820e 0x1cac02284c304f6 0x41c08186bd0ab6 0x15e42a6853d05d6)) (q (w 0x6c13380010a3e 0x2e17686610016 0x1dfc03987c30b3d 0x16fc133866101f2) (w 0x19842a285570bae 0x2c17682eb0cda 0x19840ec80128017 0x18c011400f85da)))) (q (q (q (w 0x4e34e869f0812 0xbc1a181210031 0x10dc3fd8403013a 0x8c1a680630872) (w 0x1c7431a82b3071e 0x1a4c0a0869d0e02 0x15142fd814d0ce2 0xbac00b85570b7e)) (q (w 0x6609980f90002 0x6e0b880670a95 0x19c434980190025 0xbac00b85570b7e) (w 0x4cc00d81330002 0x198433886930186 0x5c176854d0a7a 0x1082009c2eb0016))) (q (q (w 0x198400980198186 0x19c400b869305da 0x6a009c2eb0016 0x5c34980c30266) (w 0x1af400d81ca8047 0x19c434980c30266 0x5c2a6853d0026 0x4e00082eb0016)) (q (w 0x4c17680190cc1 0xbac33880170d26 0x152c34a400b8016 0x4e07c81370082) (w 0xeb41e583cd098d 0x63c0b082530cce 0x152c36288470356 0x170c01f846502e2))))) (q (q (q (q (w 0x4dc40f85370bca 0x40c0838237017e 0x1534301853d01fe 0xbe0ce86608037) (w 0x198401780c30035 0x6e176866104ce 0x64c0b082890665 0x153429e85e704ea)) (q (w 0x39415f81ab0bda 0x1a54009888f0a6e 0x41c08180410e56 0x48c05f80bb01f2) (w 0x198425e800105d6 0x2c176801b005e 0x3c009c2eb0ce2 0x36c24a87f2801f))) (q (q (w 0x89c15980290502 0x170c3de85088037 0xc6c443881f0bda 0xfb407f81070642) (w 0x6c34f840909f6 0x14f401187010c6a 0x155c2a6860b0b92 0x1a4c06184bd0a8a)) (q (w 0x5341758671002e 0x3c00082ed0cc2 0x1a4a000c0130016 0xbac33880170032) (w 0x4c17686610002 0x14dc0d840018cfe 0x152c362803d037e 0x2e05d80bf026e)))) (q (q (q (w 0xe3c2cf831f0075 0x5f2007c407080a 0x76c17a4013877e 0x6e0ed827e8033) (w 0x7aa011c1db0335 0x76c024402983b6 0x5e00b8692805f 0x1a4a001c0010005)) (q (w 0x1a2a007c01f001e 0x4013801f8002 0xee0008098804f 0x342d54027804e) (w 0x147c36788bf11a2 0x1a9400784f2801b 0x16fc2a285d70d42 0x400884290aae))) (q (q (w 0x3e01d801f004e 0x9600080250ce5 0x1f5c1978069062d 0x9c0188692804f) (w 0xc012846b0ace 0x9e0008099001e 0x3c013800d0049 0xd2006c0010132)) (q (w 0xda003c007000a 0x1c34986a10186 0x34001800f0852 0xa342cb81488007) (w 0xc2a2859b0c9e 0x7a001c01f0cfe 0x26400080030022 0x400c40038002)))))) (q (q (q (q (q (w 0x1afa001c00304da 0x11341fd40078922 0xc00a868a801b 0x12bc19a40038002) (w 0xe01d8002801f 0xca008c41f0025 0x26400f80030002 0xe15c80018002)) (q (w 0x2009c2e90001 0x6cc000401585e2 0x7e1f580008033 0x2012c2d10001) (w 0xb34000402785de 0xce16780008063 0x201ac2e10001 0xc16d40378222))) (q (q (w 0xf646a80008077 0x201fc52f0001 0x1ac40004041848a 0x2e001800a8003) (w 0x1992001c0030475 0x1a4c0398183061e 0x130c005813a808b 0x32438780730017)) (q (w 0x13e33286850093 0x5402580150026 0x1a74024866c8097 0x126009804b002a) (w 0x1b04041806b11b1 0x5c42c287050a96 0x6a40ea80248097 0x8b411c82310096)))) (q (q (q (w 0x1a140b8886d04f6 0x30c2a6853d08d6 0x543388017029e 0x8600980490042) (w 0x2a024c2b500a1 0x1cc005c5570e1e 0x19c435080150097 0x63c0df820c80a3)) (q (w 0x1cc362854b05fa 0x12f4009839300f6 0x14f413d823104f2 0x5c400b80c30a9a) (w 0x840288671002a 0x5c0098576802f 0x99c00a401780a2 0x5e00b802181f2))) (q (q (w 0x792028c08b07e1 0x4fc349405380b2 0x15e0ce801480ab 0x11a02cc0130d15) (w 0x164023c2f70e0e 0x107c006405b802a 0x190c05780c30d26 0x132006c1d70986)) (q (w 0x2bc02981f10372 0x5428f84c30af2 0x54009800d00aa 0x79c13984dc801b) (w 0x1d2423181a90746 0x147c2bc856710e6 0x193a026c54d0c06 0x2bc00a804d0072))))) (q (q (q (q (w 0xec11884f08073 0x1aa407e8823042a 0x7cc0fb80390d36 0x180c09d805301f2) (w 0x2fc38785a30af2 0x155c28f854d016a 0x15423680150986 0x16c00b8059001a)) (q (w 0x9c338801500e6 0x340a78058801b 0x6401a8024801b 0x6618f8050802f) (w 0xef4021804101a5 0x1bbc05b4025803a 0x1cc31540358c86 0x1a9432281fd0073))) (q (q (w 0x14fc00783048077 0x15540d481c104a2 0x1cc31b84df0a52 0x540fe846d001a) (w 0x5401a803b08b6 0x3401286450d26 0xf0c00d400f9186 0xef400a8505001e)) (q (w 0xd2007c00d004a 0x6e46186930076 0x1a2400080650aa5 0x182201ac00d0cca) (w 0xac41898169091a 0xee1de803f09ce 0xec1d1807305b9 0x3c14982490036)))) (q (q (q (w 0x191434980151186 0x1f32007c00d004a 0x1c0148743091e 0x1a8c032866c800f) (w 0x18dc315855303fa 0xd4006801500e6 0x1a2c02380148037 0x1a82014c8c3004b)) (q (w 0xd6338815d02e2 0x2d401dc00b0c91 0xd40398671002a 0xcc4394047802a) (w 0xb6185863d005a 0x18fa019c28d0075 0xb42ae80330162 0x1cc0068057015e))) (q (q (w 0x11c14d84a5002a 0x1a2c461800d0052 0xd400a4029801e 0xa3400c86488067) (w 0x179c2e2853d002a 0x18fc0ca866a806b 0x5431b8553006a 0xa434986450066)) (q (w 0x9c00788c30d16 0x54039810a801f 0x3e009800e8053 0x1e5a00cc0190029) (w 0x17d403083ab06ce 0xef404f800f083e 0x5404f8007001a 0x1e00683bd004e)))))))) (q (q (q (q (w 0x10fc00e8037003d 0x7e00683bd0616 0x194c27e84090d51 0x169200dc0150036) (w 0x6a018c4cd0062 0x6e00f8693015a 0x542b3802f062d 0x6c00683bd0062)) (q (w 0x1642003c027000e 0x231434e87ff0d66 0xa1c457401b80e6 0x7e06c86af08ce) (w 0x1cc02283a30215 0x30c02b402f802a 0x30c00f40318d26 0x1a1c03982290036))) (q (q (w 0x2200dc015001a 0xa9c1858011006e 0x1a82008c00d001e 0x14f42e285e70032) (w 0x1a4c06180010aa6 0x9c33880070022 0xc2c01486a48003 0x21a443d4011801a)) (q (w 0xbc0fe8039051e 0x6c34980150186 0x400380110d26 0x106401640018ce2) (w 0xdc004861d0196 0x3c006830b000a 0x19c400380010062 0x340154001804e)))) (q (q (q (w 0x1e0258694800b 0x5a401080170cad 0x324387800b105e 0x13840038073002a) (w 0xab402b80af07f6 0x34007841f0092 0x540008025000a 0x21aa000c6710062)) (q (w 0x5ac13d85870b7a 0x5a4116848d0346 0xf415884eb069a 0x8c004831907ee) (w 0x10c00e8041015e 0x341de803f002a 0x140a88692800b 0x19c40008025002a))) (q (w 0x5c400186ea800b 0x2ec0f981f70d42 0x15c29288930a7a 0x54354828f0a9a) (w 0x540278671001a 0x2640138001000a 0x26 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h59 h61 h62 h79 h95 h97 h103 h112 h117 h125 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1196,(R (R Z2222 u111 111) u123 123),Z3835⟩,⟨Z394,(R u95 Z1379 95),Z2652,Z4068⟩,⟨(R u15 Z631 15),(R Z1630 u31 31),(R (R Z3016 u114 114) u126 126),(R u15 Z631 15)⟩,⟨(R Z964 u81 81),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3572,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1225,Z2265,Z3885⟩,⟨(R u65 Z450 65),Z1427,(R u117 Z2733 117),(R (R Z4157 u62 62) u126 126)⟩,⟨Z715,(R u39 Z1764 39),(R u63 Z3269 63),Z715⟩,⟨(R u82 Z1009 82),(R (R Z2062 u103 103) u112 112),Z3618,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1271,(R u48 Z2333 48),Z3924⟩,⟨(R u15 Z530 15),(R (R Z1469 u31 31) u61 61),(R Z2880 u55 55),(R u15 Z530 15)⟩,⟨Z777,(R u98 Z1836 98),Z3337,Z777⟩,⟨(R u18 Z1081 18),Z2106,Z3688,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1328 82),(R u48 (R Z2460 u47 47) 48),(R (R Z4033 u62 62) u126 126)⟩,⟨Z600,Z1534,Z2948,Z600⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1916 34),Z3493,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3765,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1202,(R u48 Z2229 48),Z3854⟩,⟨Z404,Z1398,Z2678,Z4077⟩,⟨Z643,(R u95 Z1638 95),(R Z3092 u59 59),Z643⟩,⟨Z970,Z2011,Z3578,Z970⟩⟩,⟨⟨Z172,Z1229,Z2276,Z3900⟩,⟨Z498,Z1432,(R (R (R u117 Z2750 117) u119 119) u125 125),(R (R Z4167 u62 62) u126 126)⟩,⟨Z720,Z1781,(R u63 Z3273 63),Z720⟩,⟨Z1023,Z2077,Z3635,Z1023⟩⟩,⟨⟨(R u65 Z233 65),(R Z1286 u81 81),Z2362,Z3934⟩,⟨Z546,(R u95 Z1475 95),Z2898,Z546⟩,⟨(R u15 Z783 15),(R u98 Z1841 98),Z3395,(R u15 Z783 15)⟩,⟨(R u82 Z1103 82),(R Z2115 u97 97),Z3722,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1334 82),(R u117 Z2525 117),Z4040⟩,⟨Z607,(R u127 (R u95 Z1583 95) 127),(R (R Z2961 u123 123) u125 125),Z607⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),Z3500,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u95 Z1157 95),Z2172,Z3789,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1212,(R u48 Z2240 48),Z3866⟩,⟨(R u1 Z424 1),Z1403,Z2682,Z4122⟩,⟨Z664,(R u98 Z1735 98),Z3111,Z664⟩,⟨(R u18 Z983 18),(R u48 (R u39 Z2020 39) 48),Z3596,(R u18 Z983 18)⟩⟩,⟨⟨Z187,Z1239,(R (R Z2302 u47 47) u61 61),Z3907⟩,⟨(R u15 Z513 15),Z1438,(R (R (R Z2778 u50 50) u53 53) u62 62),(R u15 Z513 15)⟩,⟨(R u15 Z725 15),(R u34 Z1801 34),Z3319,(R u15 Z725 15)⟩,⟨(R (R Z1048 u17 17) u53 53),Z2091,Z3651,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨Z244,(R u18 Z1299 18),(R (R Z2379 u112 112) u126 126),Z3945⟩,⟨Z558,(R Z1498 u125 125),(R (R Z2910 u119 119) u128 128),Z558⟩,⟨(R u48 Z793 48),(R u39 Z1867 39),Z3462,(R u48 Z793 48)⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),Z3745,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1349,(R (R Z2619 u55 55) u59 59),(R (R Z4049 u62 62) u126 126)⟩,⟨Z614,(R u127 (R u95 Z1594 95) 127),Z2969,Z614⟩,⟨Z935,(R u98 Z1944 98),Z3525,Z935⟩,⟨Z1182,(R (R Z2196 u47 47) u59 59),Z3799,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1218,Z2253,Z3881⟩,⟨(R u65 Z443 65),Z1412,Z2692,Z4131⟩,⟨(R Z670 u79 79),Z1746,(R (R Z3119 u123 123) u128 128),(R Z670 u79 79)⟩,⟨(R u82 Z999 82),Z2053,Z3613,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1251,(R (R Z2328 u111 111) u125 125),Z3916⟩,⟨Z522,Z1447,Z2795,Z522⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1826 98),Z3327,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u117 Z1065 117),Z2097,Z3680,(R u117 Z1065 117)⟩⟩,⟨⟨Z282,(R u82 Z1319 82),(R u48 (R Z2456 u47 47) 48),Z3957⟩,⟨Z594,Z1503,(R (R Z2934 u59 59) u61 61),Z594⟩,⟨Z817,(R u117 Z1898 117),Z3467,Z817⟩,⟨Z1126,(R u98 Z2151 98),Z3760,Z1126⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1366 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z4059⟩,⟨Z618,Z1617,Z2995,Z618⟩,⟨Z951,Z1955,Z3543,Z951⟩,⟨Z1189,(R (R Z2217 u111 111) u123 123),Z3823,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1197,Z2223,Z3837⟩,⟨Z400,(R Z1391 u123 123),(R Z2670 u50 50),Z4069⟩,⟨(R u15 Z632 15),(R Z1631 u31 31),(R (R Z3017 u114 114) u126 126),(R u15 Z632 15)⟩,⟨(R Z965 u81 81),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3574,(R Z965 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1226,Z2269,Z3886⟩,⟨(R u65 Z452 65),Z1428,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4163⟩,⟨Z716,(R u39 Z1765 39),(R u63 (R u48 Z3270 48) 63),Z716⟩,⟨(R u82 Z1011 82),Z2064,Z3619,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1277,(R u48 Z2342 48),Z3925⟩,⟨(R u15 Z531 15),(R (R Z1470 u31 31) u61 61),(R Z2881 u55 55),(R u15 Z531 15)⟩,⟨(R u15 Z778 15),(R u98 Z1837 98),Z3339,(R u15 Z778 15)⟩,⟨(R u18 Z1087 18),Z2109,Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨Z300,(R u82 Z1329 82),Z2488,Z4034⟩,⟨Z601,Z1538,Z2958,Z601⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3495,(R u82 Z906 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3773,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1205,(R u48 Z2230 48),Z3858⟩,⟨Z405,Z1399,Z2679,(R (R Z4078 u62 62) u126 126)⟩,⟨Z651,(R u95 Z1640 95),(R Z3093 u59 59),Z651⟩,⟨(R u18 Z971 18),(R u48 (R u39 Z2013 39) 48),Z3579,(R u18 Z971 18)⟩⟩,⟨⟨Z175,Z1231,Z2285,Z3901⟩,⟨(R Z509 u66 66),Z1433,(R (R u117 Z2751 117) u125 125),(R Z509 u66 66)⟩,⟨Z721,Z1792,(R u63 (R u48 Z3274 48) 63),Z721⟩,⟨Z1025,Z2080,Z3639,Z1025⟩⟩,⟨⟨(R u65 Z237 65),(R Z1287 u81 81),Z2364,Z3936⟩,⟨Z547,(R u95 Z1484 95),(R (R Z2906 u119 119) u128 128),Z547⟩,⟨(R u48 (R u15 Z784 15) 48),Z1850,Z3424,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1107 82),(R u34 Z2119 34),Z3724,(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1337,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4044⟩,⟨Z611,(R u127 (R u95 Z1586 95) 127),(R (R Z2964 u123 123) u125 125),Z611⟩,⟨Z917,(R u98 Z1938 98),Z3505,Z917⟩,⟨(R u95 Z1160 95),(R (R Z2191 u47 47) u59 59),Z3792,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1213,(R u48 Z2241 48),Z3868⟩,⟨(R u1 Z426 1),Z1404,Z2683,(R (R Z4123 u62 62) u126 126)⟩,⟨(R Z665 u79 79),(R u98 Z1736 98),Z3113,(R Z665 u79 79)⟩,⟨(R u18 Z985 18),(R u39 Z2021 39),Z3602,(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1242,(R (R Z2323 u111 111) u125 125),Z3908⟩,⟨(R u15 Z517 15),Z1439,(R u117 Z2782 117),(R u15 Z517 15)⟩,⟨(R u15 Z726 15),(R u34 Z1802 34),Z3321,(R u15 Z726 15)⟩,⟨(R u117 Z1058 117),Z2093,Z3661,(R u117 Z1058 117)⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1303 18),(R (R Z2381 u112 112) u126 126),Z3946⟩,⟨(R Z559 u79 79),Z1500,Z2912,(R Z559 u79 79)⟩,⟨(R u48 Z795 48),(R (R Z1877 u33 33) u53 53),Z3463,(R u48 Z795 48)⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),Z3749,(R u82 Z1119 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1355,(R (R Z2620 u55 55) u59 59),Z4050⟩,⟨Z615,(R u127 (R u95 Z1597 95) 127),(R (R Z2990 u50 50) u62 62),Z615⟩,⟨Z937,(R u98 Z1948 98),Z3536,Z937⟩,⟨Z1184,Z2198,Z3800,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1222,Z2257,Z3882⟩,⟨(R u65 Z446 65),Z1413,(R Z2696 u114 114),(R (R Z4132 u62 62) u126 126)⟩,⟨Z671,(R u39 Z1751 39),(R (R Z3120 u123 123) u128 128),Z671⟩,⟨(R u82 Z1000 82),Z2056,Z3614,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1260 u17 17),Z2329,(R (R Z3917 u62 62) u126 126)⟩,⟨(R u15 Z524 15),Z1453,(R (R Z2805 u114 114) u126 126),(R u15 Z524 15)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1827 98),Z3328,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u117 Z1069 117),Z2100,Z3683,(R u117 Z1069 117)⟩⟩,⟨⟨Z287,(R u82 Z1322 82),(R u48 (R Z2457 u47 47) 48),(R (R Z3960 u62 62) u126 126)⟩,⟨Z595,(R Z1525 u62 62),(R (R Z2935 u59 59) u61 61),Z595⟩,⟨Z820,(R (R Z1900 u97 97) u103 103),Z3488,Z820⟩,⟨Z1129,(R u98 Z2152 98),Z3762,Z1129⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z4061⟩,⟨(R u15 Z621 15),Z1620,Z3001,(R u15 Z621 15)⟩,⟨Z952,(R u39 Z1962 39),Z3546,Z952⟩,⟨Z1190,(R (R Z2219 u111 111) u123 123),Z3826,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1199,(R u48 Z2224 48),Z3848⟩,⟨Z401,Z1394,(R Z2671 u50 50),Z4073⟩,⟨(R u15 Z633 15),(R u95 Z1634 95),Z3071,(R u15 Z633 15)⟩,⟨(R Z966 u81 81),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3575,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1227,(R Z2270 u112 112),Z3895⟩,⟨Z486,Z1429,(R (R (R u117 Z2748 117) u119 119) u125 125),(R (R Z4164 u62 62) u126 126)⟩,⟨Z718,(R Z1770 u33 33),(R u63 Z3271 63),Z718⟩,⟨(R u82 Z1012 82),Z2067,Z3620,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R u48 Z2344 48),Z3929⟩,⟨Z536,(R (R Z1471 u31 31) u61 61),(R Z2883 u55 55),Z536⟩,⟨(R u15 Z780 15),(R u98 Z1839 98),Z3341,(R u15 Z780 15)⟩,⟨(R u18 Z1089 18),(R Z2112 u97 97),Z3719,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1331 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4035⟩,⟨Z605,Z1540,(R (R Z2959 u123 123) u125 125),Z605⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z3496,(R u82 Z907 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),Z3774,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1208,(R u48 Z2235 48),Z3860⟩,⟨Z406,Z1400,Z2680,Z4114⟩,⟨Z653,(R Z1658 u128 128),(R Z3094 u59 59),Z653⟩,⟨(R u18 Z972 18),(R u48 (R u39 Z2016 39) 48),Z3589,(R u18 Z972 18)⟩⟩,⟨⟨Z184,Z1235,(R (R Z2299 u47 47) u61 61),Z3902⟩,⟨(R Z510 u66 66),Z1436,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z510 u66 66)⟩,⟨Z722,(R (R Z1794 u97 97) u103 103),Z3317,Z722⟩,⟨Z1037,(R Z2086 u33 33),Z3641,Z1037⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),(R (R Z2376 u112 112) u126 126),Z3938⟩,⟨Z548,(R u95 Z1485 95),(R (R Z2907 u119 119) u128 128),Z548⟩,⟨(R u48 (R u15 Z786 15) 48),Z1852,Z3445,(R u48 (R u15 Z786 15) 48)⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3735,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1341,Z2594,Z4046⟩,⟨Z612,(R u127 (R u95 Z1588 95) 127),Z2965,Z612⟩,⟨Z922,(R u98 Z1942 98),Z3521,Z922⟩,⟨(R u95 Z1166 95),(R (R Z2193 u47 47) u59 59),Z3793,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1215,(R u48 Z2242 48),Z3875⟩,⟨(R u65 Z437 65),Z1406,Z2690,Z4127⟩,⟨(R Z667 u79 79),(R u98 Z1739 98),Z3117,(R Z667 u79 79)⟩,⟨(R u82 Z997 82),(R u48 Z2025 48),Z3603,(R u82 Z997 82)⟩⟩,⟨⟨Z194,Z1247,(R (R Z2325 u111 111) u125 125),Z3912⟩,⟨(R u15 Z518 15),Z1440,(R u117 Z2783 117),(R u15 Z518 15)⟩,⟨(R u15 Z729 15),(R u34 Z1811 34),Z3324,(R u15 Z729 15)⟩,⟨(R u117 Z1059 117),Z2094,Z3668,(R u117 Z1059 117)⟩⟩,⟨⟨Z275,(R u18 Z1306 18),(R u48 Z2448 48),Z3951⟩,⟨(R Z564 u79 79),Z1501,Z2932,(R Z564 u79 79)⟩,⟨Z814,(R u117 Z1886 117),Z3464,Z814⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3756,(R u82 Z1120 82)⟩⟩,⟨⟨Z329,(R (R Z1363 u31 31) u59 59),Z2623,Z4054⟩,⟨Z616,(R u95 (R Z1600 u79 79) 95),(R (R Z2991 u50 50) u62 62),Z616⟩,⟨(R Z940 u17 17),(R u98 Z1949 98),Z3539,(R Z940 u17 17)⟩,⟨Z1186,Z2200,Z3813,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1223,Z2258,Z3883⟩,⟨(R u65 Z447 65),Z1423,(R Z2697 u114 114),Z4154⟩,⟨Z703,(R u39 Z1752 39),(R (R Z3122 u123 123) u128 128),Z703⟩,⟨(R u82 Z1007 82),(R (R Z2059 u103 103) u112 112),Z3616,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1265,(R u48 Z2330 48),Z3918⟩,⟨(R u15 Z525 15),Z1455,Z2859,(R u15 Z525 15)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1828 98),Z3333,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1070 u81 81),Z2102,Z3684,(R Z1070 u81 81)⟩⟩,⟨⟨Z288,(R u82 Z1323 82),(R u48 (R Z2458 u47 47) 48),Z4019⟩,⟨Z597,(R Z1526 u62 62),(R (R Z2938 u59 59) u61 61),Z597⟩,⟨(R (R Z828 u79 79) u112 112),Z1905,Z3489,(R (R Z828 u79 79) u112 112)⟩,⟨Z1130,(R u98 Z2154 98),Z3763,Z1130⟩⟩,⟨⟨Z377,Z1370,(R (R Z2646 u119 119) u123 123),Z4063⟩,⟨(R u15 Z622 15),Z1623,Z3007,(R u15 Z622 15)⟩,⟨Z962,(R u39 Z1965 39),Z3547,Z962⟩,⟨Z1191,(R Z2220 u123 123),Z3829,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1200,(R u48 Z2228 48),Z3849⟩,⟨Z402,Z1395,(R Z2673 u50 50),Z4075⟩,⟨(R u15 Z634 15),(R u95 Z1637 95),Z3091,(R u15 Z634 15)⟩,⟨(R Z969 u81 81),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3577,(R Z969 u81 81)⟩⟩,⟨⟨Z139,Z1228,(R Z2271 u112 112),Z3896⟩,⟨Z497,Z1430,(R (R u117 Z2749 117) u119 119),(R (R Z4166 u62 62) u126 126)⟩,⟨Z719,Z1780,(R u63 (R u48 Z3272 48) 63),Z719⟩,⟨Z1021,Z2076,Z3632,Z1021⟩⟩,⟨⟨(R u65 Z232 65),(R Z1282 u81 81),(R Z2354 u62 62),Z3930⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),(R Z2884 u55 55),Z542⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1840 98),Z3380,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),Z3721,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1332 82),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4039⟩,⟨Z606,(R Z1548 u126 126),(R (R Z2960 u123 123) u125 125),Z606⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z3498,(R u82 Z910 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3787,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1210,(R u48 Z2236 48),Z3861⟩,⟨(R u1 Z417 1),Z1401,Z2681,Z4120⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3096 u59 59),Z654⟩,⟨(R u18 Z981 18),(R u48 (R u39 Z2019 39) 48),Z3591,(R u18 Z981 18)⟩⟩,⟨⟨Z185,Z1236,(R (R Z2300 u47 47) u61 61),Z3903⟩,⟨Z512,Z1437,Z2753,Z512⟩,⟨Z723,(R (R Z1795 u97 97) u103 103),Z3318,Z723⟩,⟨(R (R Z1046 u17 17) u53 53),(R Z2089 u33 33),Z3644,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),(R (R Z2378 u112 112) u126 126),(R (R Z3939 u62 62) u126 126)⟩,⟨Z554,(R u95 Z1487 95),(R (R Z2909 u119 119) u128 128),Z554⟩,⟨(R u48 (R u15 Z787 15) 48),(R u39 Z1854 39),Z3460,(R u48 (R u15 Z787 15) 48)⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3739,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1344,(R (R Z2616 u55 55) u59 59),Z4048⟩,⟨Z613,(R u127 (R u95 Z1592 95) 127),Z2968,Z613⟩,⟨Z934,(R u98 Z1943 98),Z3524,Z934⟩,⟨(R Z1178 u119 119),(R (R Z2195 u47 47) u59 59),Z3794,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1217,Z2252,Z3880⟩,⟨(R u65 Z441 65),Z1407,Z2691,Z4129⟩,⟨(R Z668 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3118 u123 123) u128 128),(R Z668 u79 79)⟩,⟨(R u82 Z998 82),(R u48 Z2028 48),Z3604,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1248,(R (R Z2326 u111 111) u125 125),Z3914⟩,⟨(R u15 Z519 15),Z1441,(R u117 Z2789 117),(R u15 Z519 15)⟩,⟨(R u15 Z735 15),(R u34 Z1813 34),Z3325,(R u15 Z735 15)⟩,⟨(R u117 Z1064 117),Z2096,Z3670,(R u117 Z1064 117)⟩⟩,⟨⟨Z281,(R u82 Z1316 82),(R u48 Z2453 48),Z3955⟩,⟨Z593,Z1502,(R (R Z2933 u59 59) u61 61),Z593⟩,⟨Z815,(R u117 Z1888 117),Z3465,Z815⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3758,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1364 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z4055⟩,⟨Z617,Z1606,Z2994,Z617⟩,⟨(R Z941 u17 17),(R u98 Z1950 98),Z3540,(R Z941 u17 17)⟩,⟨Z1187,Z2211,Z3817,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1224,Z2259,Z3884⟩,⟨(R u65 Z449 65),Z1424,(R Z2699 u114 114),Z4156⟩,⟨Z714,(R u39 Z1763 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z714⟩,⟨(R u82 Z1008 82),(R (R Z2061 u103 103) u112 112),Z3617,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1268,(R u48 Z2331 48),Z3923⟩,⟨(R u15 Z529 15),Z1464,Z2878,(R u15 Z529 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1829 98),Z3335,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),Z2103,Z3686,(R u18 Z1077 18)⟩⟩,⟨⟨Z293,(R u82 Z1325 82),(R u48 (R Z2459 u47 47) 48),Z4030⟩,⟨Z599,Z1529,Z2946,Z599⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z3491,(R u18 Z891 18)⟩,⟨Z1141,(R u98 Z2157 98),Z3764,Z1141⟩⟩,⟨⟨Z391,(R u95 Z1372 95),Z2647,(R (R Z4064 u62 62) u126 126)⟩,⟨(R u15 Z630 15),(R Z1629 u31 31),(R (R Z3012 u114 114) u126 126),(R u15 Z630 15)⟩,⟨Z963,(R u39 Z1971 39),Z3559,Z963⟩,⟨Z1192,(R (R Z2221 u111 111) u123 123),Z3830,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
