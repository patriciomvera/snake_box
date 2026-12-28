import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2253810 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14027399367) (lf 14020102025499227619436) (lf 131953610063926)) (node (lf 10773348927599370633250) (lf 12617996333166656897094) (lf 3359035) (lf 16107044965)) (node (lf 96768768688294) (lf 62129454243913) (lf 3457393) (lf 96768768688294)) (node (lf 94905178124558541550665770) (lf 132507057856689) (lf 16107044888) (lf 94905178124558541550665770))) (node (node (lf 5033287691) (lf 14027432077) (lf 778303) (lf 16912449594)) (node (lf 100617059377319) (lf 136354006221012) (lf 3424585) (lf 133057014022256)) (node (lf 1466419) (lf 61030211084331) (lf 3449251) (lf 1466419)) (node (lf 4228341807) (lf 16443662563) (lf 11678277678) (lf 4228341807))) (node (node (lf 3422740499) (lf 62128917192783) (lf 3482023) (lf 16644595832)) (node (lf 15637749927) (lf 106993846205060452603936802) (lf 3375457) (lf 15637749927)) (node (lf 12416622771) (lf 68727060930605) (lf 3539327) (lf 12416622771)) (node (lf 696393) (lf 9150688575524852891828) (lf 15704809578) (lf 696393))) (node (node (lf 48932092846103) (lf 47834460741651) (lf 3326251) (lf 126458199326806)) (node (lf 4094042157) (lf 61029942616135) (lf 3211625) (lf 4094042157)) (node (lf 66524279136309) (lf 7584211023) (lf 16241278992) (lf 66524279136309)) (node (lf 56630687948871) (lf 13872528070710125068344) (lf 126455514972206) (lf 56630687948871)))) (node (node (node (lf 1105927) (lf 15638077641) (lf 16980549869) (lf 548922)) (node (lf 1482921) (lf 14497276102) (lf 3506491) (lf 16644874360)) (node (lf 1450033) (lf 66528037642313) (lf 3359091) (lf 1450033)) (node (lf 11585104751532957909034) (lf 132506990543024) (lf 1335324) (lf 11585104751532957909034))) (node (node (lf 25839664226315) (lf 52232104534087) (lf 8658067553) (lf 14362894422)) (node (lf 127005875364007) (lf 16913170636) (lf 3457359) (lf 138554706460786)) (node (lf 92484965266054652776169490) (lf 109412288176133265261609002) (lf 3375485) (lf 92484965266054652776169490)) (node (lf 1548473) (lf 68727597867123) (lf 1335354) (lf 1548473))) (node (node (lf 29139004497941) (lf 53331750395921) (lf 3490065) (lf 13825212494)) (node (lf 32438747504683) (lf 8929260084949279064226) (lf 3490145) (lf 32438747504683)) (node (lf 1499191) (lf 139104396091627) (lf 11677319184) (lf 1499191)) (node (lf 1745091) (lf 2039991) (lf 16643981347) (lf 1745091))) (node (node (lf 10330573028832560971784) (lf 12470512450370236071954) (lf 3506479) (lf 136353804124246)) (node (lf 12684992683) (lf 13208364209916567142438) (lf 3359083) (lf 12684992683)) (node (lf 66524279119897) (lf 7449960495) (lf 1335320) (lf 66524279119897)) (node (lf 118211393167559) (lf 16712016057) (lf 136351119769646) (lf 118211393167559)))) (node (node (node (lf 13356032135) (lf 58829174300683) (lf 1056879) (lf 786490)) (node (lf 1876149) (lf 53332287348761) (lf 3547567) (lf 131956831289446)) (node (lf 62125695672337) (lf 136905372803303) (lf 3539315) (lf 62125695672337)) (node (lf 33539064438813) (lf 67627817787475) (lf 13825064988) (lf 33539064438813))) (node (node (lf 9346855575561) (lf 100949364644899552838074382) (lf 3162371) (lf 15435874371)) (node (lf 1384489) (lf 12987084341976450662480) (lf 3342675) (lf 1384489)) (node (lf 133052988022946) (lf 129758144512170) (lf 3473789) (lf 133052988022946)) (node (lf 1597507) (lf 68727597867093) (lf 13825761358) (lf 1597507))) (node (node (lf 47830433718291) (lf 62128917192721) (lf 3391773) (lf 128656685744206)) (node (lf 90068884478223274941366282) (lf 893029) (lf 3309923) (lf 90068884478223274941366282)) (node (lf 11437260579666835947558) (lf 139104127639725) (lf 1597456) (lf 11437260579666835947558)) (node (lf 1745101) (lf 1892567) (lf 11677417518) (lf 1745101))) (node (node (lf 319523) (lf 1761367) (lf 3309875) (lf 15435874400)) (node (lf 15906349229) (lf 15638257831) (lf 3244397) (lf 15906349229)) (node (lf 12416639145) (lf 110620845065368920025317422) (lf 548888) (lf 12416639145)) (node (lf 127007083520135) (lf 8389615723) (lf 13087719478) (lf 127007083520135)))) (node (node (node (lf 22541666230281) (lf 5167996941) (lf 1007711) (lf 15704342586)) (node (lf 56628540153895) (lf 53332287332377) (lf 3260741) (lf 131957099724906)) (node (lf 11879702697) (lf 136905372803241) (lf 3252619) (lf 11879702697)) (node (lf 16980091061) (lf 13651140117479000129618) (lf 16107044892) (lf 16980091061))) (node (node (lf 10035389090457605750796) (lf 1695942) (lf 3326211) (lf 16107044931)) (node (lf 7046832169) (lf 12987084341976450662480) (lf 3473751) (lf 7046832169)) (node (lf 4094107701) (lf 68727060930667) (lf 3408255) (lf 4094107701)) (node (lf 811075) (lf 139104933028083) (lf 1335392) (lf 811075))) (node (node (lf 47832446984199) (lf 131955422773452) (lf 3309861) (lf 138552290541646)) (node (lf 1417261) (lf 1941733) (lf 3424615) (lf 1417261)) (node (lf 12416639143) (lf 9298226494919463764140) (lf 1875984) (lf 12416639143)) (node (lf 1630279) (lf 2039929) (lf 117659421818926) (lf 1630279))) (node (node (lf 1368227) (lf 48934106488855) (lf 3473719) (lf 16643981408)) (node (lf 91277957943850287122169894) (lf 15503777959) (lf 3342703) (lf 91277957943850287122169894)) (node (lf 1116994424628740264) (lf 111225344864161882050265136) (lf 786456) (lf 1116994424628740264)) (node (lf 8486466154191170060422) (lf 8255266875) (lf 12214640694) (lf 8486466154191170060422))))) (node (node (node (node (lf 1335431) (lf 14564270279) (lf 114852675792889672658419772) (lf 133053121708086)) (node (lf 1384611) (lf 12617996333166656897046) (lf 3391803) (lf 16108003440)) (node (lf 11812593834) (lf 62129454243881) (lf 3482023) (lf 11812593834)) (node (lf 11585104751533025091634) (lf 132507057660081) (lf 16241279000) (lf 11585104751533025091634))) (node (node (lf 15944059559947) (lf 1941709) (lf 14093889000143992897598) (lf 13825065027)) (node (lf 96218610196615) (lf 136354006221000) (lf 3342667) (lf 136355548954736)) (node (lf 32439284441139) (lf 59930565173323) (lf 3506553) (lf 32439284441139)) (node (lf 4228309039) (lf 16309313715) (lf 12214255651) (lf 4228309039))) (node (node (lf 5570224147) (lf 53331750412305) (lf 3514795) (lf 16912449603)) (node (lf 15637815465) (lf 106994141370980030466244642) (lf 3408225) (lf 15637815465)) (node (lf 12685058227) (lf 110016382146554406048989228) (lf 196624) (lf 12685058227)) (node (lf 696397) (lf 2040051) (lf 16107044899) (lf 696397))) (node (node (lf 48932092846089) (lf 63227623530515) (lf 3408175) (lf 128657222615126)) (node (lf 7315267629) (lf 57731273252903) (lf 3228009) (lf 7315267629)) (node (lf 31339772715033) (lf 7584210991) (lf 16643981328) (lf 31339772715033)) (node (lf 47834057990151) (lf 13872528070709319761976) (lf 128654538260526) (lf 47834057990151)))) (node (node (node (lf 1543626759) (lf 14564270217) (lf 16980484285) (lf 1597498)) (node (lf 1876137) (lf 1777753) (lf 3522875) (lf 16912449637)) (node (lf 26941189365777) (lf 66528037642281) (lf 3391859) (lf 26941189365777)) (node (lf 1548349) (lf 132506722107568) (lf 11677319196) (lf 1548349))) (node (node (lf 43431850270731) (lf 100949364644900102929465414) (lf 8658034801) (lf 786499)) (node (lf 127005338427527) (lf 6510338135) (lf 3490127) (lf 138555109113976)) (node (lf 92487031319405306755432466) (lf 109412288176133265261412394) (lf 3391869) (lf 92487031319405306755432466)) (node (lf 1548465) (lf 66528306159701) (lf 1335363) (lf 1548465))) (node (node (lf 46731190542357) (lf 62127843418129) (lf 3522833) (lf 13825253454)) (node (lf 58827831877675) (lf 8929278099347788546210) (lf 3514795) (lf 58827831877675)) (node (lf 34638441930803) (lf 132507057873101) (lf 12214255632) (lf 34638441930803)) (node (lf 1679561) (lf 1990887) (lf 16644333688) (lf 1679561))) (node (node (lf 156132597465100) (lf 7852433491) (lf 3522863) (lf 138552827412566)) (node (lf 15906218155) (lf 13208364209366475784230) (lf 3391851) (lf 15906218155)) (node (lf 66524279021593) (lf 7449927759) (lf 11677319192) (lf 66524279021593)) (node (lf 127007486189767) (lf 16711884985) (lf 138550143057966) (lf 127007486189767)))) (node (node (node (lf 108862792335495) (lf 12175328511995280900106) (lf 1056863) (lf 827450)) (node (lf 1026919682631073954) (lf 66526426882121) (lf 3178821) (lf 133056342933606)) (node (lf 62125695639569) (lf 132506789404873) (lf 3277173) (lf 62125695639569)) (node (lf 68723570860061) (lf 67627817787443) (lf 14362001436) (lf 68723570860061))) (node (node (lf 26939175854089) (lf 13960339654) (lf 3187075) (lf 15436636262)) (node (lf 3825541159) (lf 1585320401457315920) (lf 3359063) (lf 3825541159)) (node (lf 133053122240674) (lf 15839617194) (lf 3506557) (lf 133053122240674)) (node (lf 581699) (lf 68727597867061) (lf 14362001443) (lf 581699))) (node (node (lf 30238247673863) (lf 132505178595533) (lf 3522845) (lf 131955220676686)) (node (lf 129204361732267) (lf 958565) (lf 3342691) (lf 129204361732267)) (node (lf 11437260579666835947542) (lf 139104396091597) (lf 13825064976) (lf 11437260579666835947542)) (node (lf 1876173) (lf 1892535) (lf 11677491246) (lf 1876173))) (node (node (lf 352291) (lf 52232775721043) (lf 3359031) (lf 15704342624)) (node (lf 8707709976289488486540) (lf 128108608413863) (lf 3309933) (lf 8707709976289488486540)) (node (lf 16711622839) (lf 1974385) (lf 1597464) (lf 16711622839)) (node (lf 127008023109831) (lf 8389615675) (lf 113261912113206) (lf 127008023109831)))) (node (node (node (lf 40133852274697) (lf 7315529805) (lf 1007679) (lf 16107044922)) (node (lf 30239724199943) (lf 53332287234073) (lf 3293509) (lf 133056611369066)) (node (lf 16174686383) (lf 136904835670185) (lf 3375481) (lf 16174686383)) (node (lf 16980091053) (lf 13651140117479000129586) (lf 16241279004) (lf 16980091053))) (node (node (lf 10035389090457605750792) (lf 1712209) (lf 3350935) (lf 16107724912)) (node (lf 7046897705) (lf 1585337444088873040) (lf 3490135) (lf 7046897705)) (node (lf 7852204085) (lf 62129722712141) (lf 3441023) (lf 7852204085)) (node (lf 1630403) (lf 139104664576181) (lf 1876131) (lf 1630403))) (node (node (lf 13745439023113) (lf 131955422773448) (lf 3326245) (lf 14362083414)) (node (lf 4094009387) (lf 2007269) (lf 3457383) (lf 4094009387)) (node (lf 101167352135846) (lf 9298240007367613317292) (lf 15435874320) (lf 101167352135846)) (node (lf 47834058006599) (lf 66528306077785) (lf 11677728814) (lf 47834058006599))) (node (node (lf 1400995) (lf 52232641470535) (lf 3506487) (lf 16912449632)) (node (lf 91277957943850287122169870) (lf 1044962122311188646) (lf 3375473) (lf 91277957943850287122169870)) (node (lf 33539064487979) (lf 111225898279995991998988336) (lf 1875992) (lf 33539064487979)) (node (lf 1646665) (lf 2072701) (lf 15369420854) (lf 1646665))))) (node (node (node (node (lf 1597575) (lf 15638012103) (lf 14020102025499227619388) (lf 136351656640566)) (node (lf 1482915) (lf 12617996333166656798742) (lf 3440955) (lf 16242221170)) (node (lf 11812593830) (lf 66527500754985) (lf 3506545) (lf 11812593830)) (node (lf 11585104751533025091626) (lf 132506990739664) (lf 16643981336) (lf 11585104751533025091626))) (node (node (lf 24740957921293) (lf 1695823) (lf 8658067577) (lf 13826023502)) (node (lf 100616656707719) (lf 2072789) (lf 3359055) (lf 138554572243056)) (node (lf 32439284424723) (lf 59930565173291) (lf 3187075) (lf 32439284424723)) (node (lf 1432179320012849198) (lf 134156727894194) (lf 12215148598) (lf 1432179320012849198))) (node (node (lf 5570453523) (lf 62127843434513) (lf 3547567) (lf 16913031292)) (node (lf 15637881001) (lf 133606435250403) (lf 3440993) (lf 15637881001)) (node (lf 16443154611) (lf 110016824868412175078228012) (lf 229392) (lf 16443154611)) (node (lf 11953940565911115726914) (lf 2040039) (lf 16107462768) (lf 11953940565911115726914))) (node (node (lf 10330573028832560988180) (lf 63227757748243) (lf 3440943) (lf 131955757547606)) (node (lf 7315365933) (lf 13208364209916567371846) (lf 3309929) (lf 7315365933)) (node (lf 66524279136297) (lf 7449960551) (lf 16912449552) (lf 66524279136297)) (node (lf 56630151012359) (lf 16712114409) (lf 131953073193006) (lf 56630151012359)))) (node (node (node (lf 4764852231) (lf 8560262142083443769480) (lf 139104597409980) (lf 13825065018)) (node (lf 1482925) (lf 66526426882133) (lf 3162431) (lf 16913309820)) (node (lf 62125695688745) (lf 108807456308923179341512744) (lf 3424627) (lf 62125695688745)) (node (lf 33539064504349) (lf 1085497268139327664) (lf 12214255644) (lf 33539064504349))) (node (node (lf 43431850270727) (lf 100949364644900102929465358) (lf 8658034785) (lf 1597536)) (node (lf 6715398561535624495238) (lf 6510338127) (lf 3277139) (lf 6715398561535624495238)) (node (lf 100067639189666) (lf 109412288176132714901618730) (lf 3416479) (lf 100067639189666)) (node (lf 1515697) (lf 66528306159669) (lf 1597603) (lf 1515697))) (node (node (lf 1736853) (lf 62128917192777) (lf 3375385) (lf 15369617486)) (node (lf 32438747488267) (lf 827491) (lf 3539297) (lf 32438747488267)) (node (lf 31339772796951) (lf 132507057873069) (lf 475152) (lf 31339772796951)) (node (lf 1745097) (lf 1990871) (lf 16912769148) (lf 1745097))) (node (node (lf 156134677913620) (lf 1777877) (lf 3162419) (lf 827488)) (node (lf 12685025453) (lf 128108608643271) (lf 3457387) (lf 12685025453)) (node (lf 11511308765289616048152) (lf 7449927727) (lf 12214255640) (lf 11511308765289616048152)) (node (lf 113812943986823) (lf 1121530463204868280) (lf 12214288438) (lf 113812943986823)))) (node (node (node (lf 1122313) (lf 5436448843) (lf 1056831) (lf 1876026)) (node (lf 1368103) (lf 66526426882073) (lf 3195205) (lf 136354877866086)) (node (lf 11879702701) (lf 132506789404841) (lf 3309941) (lf 11879702701)) (node (lf 68723570810909) (lf 64329148555347) (lf 786460) (lf 68723570810909))) (node (node (lf 44533509398543) (lf 1704143) (lf 3195139) (lf 15704342595)) (node (lf 7046766631) (lf 1585337444088922200) (lf 3408215) (lf 7046766631)) (node (lf 1482805) (lf 15772434602) (lf 3359103) (lf 1482805)) (node (lf 614467) (lf 112434676543674628493180980) (lf 14362632278) (lf 614467))) (node (node (lf 47830433718279) (lf 132505178595529) (lf 3178789) (lf 133054732320846)) (node (lf 95669055742114) (lf 1876195) (lf 3359079) (lf 95669055742114)) (node (lf 11437260579666835849238) (lf 139104396091565) (lf 14362001424) (lf 11437260579666835849238)) (node (lf 1876181) (lf 1761463) (lf 13087653934) (lf 1876181))) (node (node (lf 417827) (lf 48934106587159) (lf 3408183) (lf 16107044960)) (node (lf 1433647) (lf 15504007367) (lf 3342701) (lf 1433647)) (node (lf 16711622837) (lf 111225898279995991999184976) (lf 13825064984) (lf 16711622837)) (node (lf 118211393151111) (lf 8255332459) (lf 117659958689846) (lf 118211393151111)))) (node (node (node (lf 2885787659) (lf 1712333) (lf 909407) (lf 16241279034)) (node (lf 56628540203047) (lf 66526963769369) (lf 3342661) (lf 136355146301546)) (node (lf 16174686381) (lf 9150634525732254580904) (lf 3408249) (lf 16174686381)) (node (lf 138551150149804) (lf 13651140117478999998514) (lf 16643981340) (lf 138551150149804))) (node (node (lf 10035389090457605734408) (lf 53331750412365) (lf 3416479) (lf 16241942642)) (node (lf 11879653543) (lf 1859683) (lf 3539287) (lf 11879653543)) (node (lf 4094074901) (lf 62129722712109) (lf 3473791) (lf 4094074901)) (node (lf 1859779) (lf 139104933028021) (lf 15435874339) (lf 1859779))) (node (node (lf 31337759301653) (lf 131955422757064) (lf 3162407) (lf 14362124374)) (node (lf 3020251149) (lf 1892455) (lf 3506535) (lf 3020251149)) (node (lf 1515577) (lf 7584211051) (lf 15704342544) (lf 1515577)) (node (lf 56630151028807) (lf 13872528070710125199448) (lf 11677769774) (lf 56630151028807))) (node (node (lf 1466531) (lf 52232641470487) (lf 3522871) (lf 15436914790)) (node (lf 91277957943850287122137102) (lf 1908841) (lf 3408241) (lf 91277957943850287122137102)) (node (lf 67624059232307) (lf 111225898279995991730552880) (lf 15435874328) (lf 67624059232307)) (node (lf 7047028807) (lf 68727732084845) (lf 126456051843126) (lf 7047028807))))) (node (node (node (node (lf 13020446854) (lf 14564335817) (lf 14020102025499227553852) (lf 138550679928886)) (node (lf 1417385) (lf 12617996332616565440534) (lf 3473723) (lf 16643981413)) (node (lf 11745444006) (lf 57731273269289) (lf 3539313) (lf 11745444006)) (node (lf 11585104750433446281258) (lf 132506990739632) (lf 16912449560) (lf 11585104750433446281258))) (node (node (lf 42333143965709) (lf 61028331806791) (lf 8658067569) (lf 14362001475)) (node (lf 100617059360903) (lf 2072781) (lf 3408207) (lf 136355683172466)) (node (lf 63225878470707) (lf 109412288176133265261609034) (lf 3219847) (lf 63225878470707)) (node (lf 12685090993) (lf 2007157) (lf 475171) (lf 12685090993))) (node (node (lf 15944596496403) (lf 62128917192781) (lf 3383707) (lf 117661569302606)) (node (lf 1400875) (lf 8634112179769926238370) (lf 3473761) (lf 1400875)) (node (lf 9002857885867424759956) (lf 110016824881924623227781164) (lf 1335312) (lf 9002857885867424759956)) (node (lf 1679555) (lf 2040023) (lf 16241680498) (lf 1679555))) (node (node (lf 10330573028832560988168) (lf 12470386349580669698066) (lf 3457327) (lf 133055269191766)) (node (lf 11879686315) (lf 13208364209916567371814) (lf 3342697) (lf 11879686315)) (node (lf 66524279136281) (lf 7449960527) (lf 229400) (lf 66524279136281)) (node (lf 98530627489893313900199942) (lf 16712114361) (lf 133052584837166) (lf 98530627489893313900199942)))) (node (node (node (lf 4764917767) (lf 58829174317131) (lf 1056891) (lf 14362001466)) (node (lf 1876141) (lf 66526963769431) (lf 3350935) (lf 128658296356966)) (node (lf 62125695688721) (lf 108807751488355205353373736) (lf 3506547) (lf 62125695688721)) (node (lf 68723570860085) (lf 1990771) (lf 475164) (lf 68723570860085))) (node (node (lf 43433863553039) (lf 100949364644900102929432590) (lf 8657969249) (lf 1876163)) (node (lf 8486322021408760414342) (lf 6376054863) (lf 3293523) (lf 8486322021408760414342)) (node (lf 1089971177462849698) (lf 15839617250) (lf 3441021) (lf 1089971177462849698)) (node (lf 12617973936) (lf 68727329415253) (lf 13825064995) (lf 12617973936))) (node (node (lf 30238247673875) (lf 62127843385361) (lf 3522841) (lf 126457662455886)) (node (lf 58827831894059) (lf 860261) (lf 3260771) (lf 58827831894059)) (node (lf 34638307581975) (lf 139104127639757) (lf 548880) (lf 34638307581975)) (node (lf 1876169) (lf 1990839) (lf 100067235512366) (lf 1876169))) (node (node (lf 156134677913612) (lf 2007253) (lf 3277107) (lf 1876064)) (node (lf 15906250925) (lf 15638257863) (lf 3178861) (lf 15906250925)) (node (lf 12416639157) (lf 7449731119) (lf 475160) (lf 12416639157)) (node (lf 118210990497927) (lf 8389615731) (lf 12214362166) (lf 118210990497927)))) (node (node (node (lf 13745036271623) (lf 7315497035) (lf 1007727) (lf 15435874362)) (node (lf 30239724216359) (lf 66526963769429) (lf 3227973) (lf 138553901154406)) (node (lf 132503030849709) (lf 136904835915977) (lf 3342709) (lf 132503030849709)) (node (lf 68723570745373) (lf 64329148424243) (lf 15435874332) (lf 68723570745373))) (node (node (lf 10035389073414974177288) (lf 13960339654) (lf 3293443) (lf 15705071722)) (node (lf 3825606697) (lf 1585337444088922192) (lf 3424599) (lf 3825606697)) (node (lf 7852171315) (lf 1941613) (lf 3383707) (lf 7852171315)) (node (lf 680003) (lf 112434676557187076642734132) (lf 786467) (lf 680003))) (node (node (lf 47832447000599) (lf 114912791199944) (lf 3260709) (lf 136353267253326)) (node (lf 128654404575394) (lf 1908965) (lf 3408231) (lf 128654404575394)) (node (lf 11437260579116744491030) (lf 8855504637150434525356) (lf 786448) (lf 11437260579116744491030)) (node (lf 1026937276964864194) (lf 1117025763931635894) (lf 113261375242286) (lf 1026937276964864194))) (node (node (lf 811043) (lf 52232775720983) (lf 3424567) (lf 16241279072)) (node (lf 26941189316623) (lf 127008828350631) (lf 3285391) (lf 26941189316623)) (node (lf 16711622825) (lf 111225898279995991999184944) (lf 14362001432) (lf 16711622825)) (node (lf 127007486173319) (lf 8255332411) (lf 12214599734) (lf 127007486173319)))) (node (node (node (lf 2885804043) (lf 15906513101) (lf 909375) (lf 16643981370)) (node (lf 88858040197222780681601030) (lf 136903762043081) (lf 3162439) (lf 138554169589866)) (node (lf 16174686377) (lf 1925227) (lf 3424633) (lf 16174686377)) (node (lf 4228341815) (lf 13651140116928103333938) (lf 11677319203) (lf 4228341815))) (node (node (lf 5570207763) (lf 53331750412361) (lf 3449251) (lf 16643981379)) (node (lf 12416524455) (lf 63229100089443) (lf 3318163) (lf 12416524455)) (node (lf 7852236853) (lf 68727060930637) (lf 3506559) (lf 7852236853)) (node (lf 630857) (lf 9298276040563618513108) (lf 15436374118) (lf 630857))) (node (node (lf 48929945346057) (lf 63227757764691) (lf 3211559) (lf 15369683030)) (node (lf 7315234859) (lf 57731273482279) (lf 3539303) (lf 7315234859)) (node (lf 31339772813337) (lf 7584211047) (lf 16107044880) (lf 31339772813337)) (node (lf 56630687899719) (lf 13872528070710125199416) (lf 15369355310) (lf 56630687899719))) (node (node (lf 1859747) (lf 47834326425623) (lf 3277113) (lf 15705350250)) (node (lf 91277957943849737030778894) (lf 66528037642343) (lf 3441009) (lf 91277957943849737030778894)) (node (lf 67623924949035) (lf 132507057856721) (lf 15704342552) (lf 67623924949035)) (node (lf 99135754527527676485877768) (lf 68727329366077) (lf 128655075131446) (lf 99135754527527676485877768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab62ab810f0bb5 0x8aa1a2c2d10689 0x1abe1208361055a 0x1ac61af83610c9d) (w 0x8d2359c20703ad 0x178235ac2390402 0x179235bc69106c6 0x1ade35b835f06da)) (q (w 0x119235cc53709a9 0xbfc33c46bb8a42 0xa742be46bd8ce2 0x1602360c2ff0d7f) (w 0x1b0e3518675053a 0x1afe34a86bf0ce1 0x13fa362c5210a3d 0xdf4363c51f0a42))) (q (q (w 0x147c29084c48d93 0xf84366c2b90d97 0x1b4617f83dc8d9f 0x1b4e22385350845) (w 0xf8236ac5370a35 0x14d236bc43f0a3e 0x108c26086d98a6e 0x146a36ec2b90db7)) (q (w 0xbfc36882e50d72 0x9442ad46df86be 0x110426d455b8d22 0x146a371c2eb0dc3) (w 0x1b9621186d98db2 0x11ca373c51b07bd 0x6f419746d58daa 0x1bae29b84fa8dd3)))) (q (q (q (w 0x130415c45358a6a 0x112626584488ddb 0x1b42377c09d01f1 0x14fc21146c98d92) (w 0x1bce0ec82388de3 0x1a4237ac2510571 0x3ea37bc35d06ca 0x149423646f9819e)) (q (w 0x814179831c88db 0xecc0c784028df7 0x87c1c34403884a 0x1bac26a46fd8716) (w 0x1b1c1bb46ff86ea 0x109419c82ff07c6 0x504096470186ca 0x3a4075840c8e07))) (q (q (w 0x1c1e1a483848e0b 0xcba384c311070d 0x14b4261470b8692 0x16d4003470d8a56) (w 0x111c294470f8c52 0x1c4e26584c88e23 0x12aa254c5030951 0x1c5623484ab8996)) (q (w 0x55438bc43f08ed 0x1c6e29684828e33 0x19162e68645000d 0x1c762dc862d000d) (w 0x1c7e30585a9000d 0x116c0e2843b0939 0x14ee29d84228e43 0x196a391c44108cd))))) (q (q (q (q (w 0x1a392c2ad055e 0x14dc23945bb8b76 0xf8436a81548e4f 0x11ea394c6790bee) (w 0x148425b44438886 0x12ce29b84b2896f 0x1694003472b8a36 0x140c29e472d8be2)) (q (w 0x119e21184670e5f 0x75a235c44508d5 0xa3c3024731854e 0x1302399c5f70bea) (w 0x1cde14287358966 0x101239cc52d0a55 0x16d4049473b87de 0x124c0e2473d8cbe))) (q (q (w 0xb6416d840c8e7f 0x1a342e680928e83 0x20421d845a8b9b 0x116e155860e8877) (w 0x46c0d7468d8c22 0x1d1638d84748e87 0x1304252c5370949 0x1a923a4c22f0e8f)) (q (w 0x19823a5c5eb0236 0x19e23a6c6650622 0x19e23a7c429084a 0x18123a8c42b085e) (w 0x12e23a9c5f7085a 0x1aec23b47558dc2 0x7e60dd81f88d77 0x1a3abc2ff05d1)))) (q (q (q (w 0x19823acc5a10baa 0x1a3adc64706d6 0x19ca3aec6250b62 0x10b434a475f857e) (w 0x82418e47618ce2 0x1a623b1c389070e 0x4123b2c36506be 0x1a8a050c0a10232)) (q (w 0x1d463a88675085a 0x17923b3c4410a01 0x178a3b4c69906d2 0x1da63b4836306ba) (w 0x1dae2ec828f0bd1 0x1db62ed83690ce5 0x1dbe16c821f06b5 0x19dc28f83a907c1))) (q (q (w 0x19c427f83cb087e 0x1074209870106f6 0x1af41ba47718672 0x19dc27d83cb0ee7) (w 0x1ca423983a9088e 0x5642fb805702aa 0x1dc40848105012a 0x108420e8413052a)) (q (w 0xaac19c867902ba 0x13a629b84e88ee3 0x1dd61ba86c707c5 0x19e43bbc2950af1) (w 0x7dc11b47798556 0xbe40d681048ef7 0x56400880ae8efb 0x1c040848105017e)))))) (q (q (q (q (q (w 0x1df42dc815d0ce2 0x15e43b8823b046e 0xaac32486790ef2 0x94c1c54701855e) (w 0xf8c3b182fd06b2 0x111c33b851b0796 0x23439484730752 0x17dc0bc805702aa)) (q (w 0x41404a80bf02b2 0x104c2bc82950236 0x19bc33c815d0842 0x19ec33987010cea) (w 0x1c0615582af0c92 0x6123b8c0110471 0x18442ca8193019e 0x12043bcc4210832))) (q (q (w 0x21c04681788efb 0xe1c12983590eff 0x1af433a81ad0716 0xea433b83cf0796) (w 0x146c1f183e105fa 0x15e414a877d088e 0x192433c815d0826 0x19cc33d866f055e)) (q (w 0x1c0615587010bb6 0xd623bec5210a19 0xe1c080821f01d6 0x27433a85db0716) (w 0x54417e86bd012a 0x10f428d847507be 0xe6c284850b088e 0x19bc21084190826)))) (q (q (q (w 0xea43398671057e 0x18423c0c6790cf6 0x6b43c08783824e 0xf542fb83d102ba) (w 0x1c0432d83cd0cee 0x1e1e08d85da8f0b 0x54435e809d0cea 0x10f428d847507be)) (q (w 0x1e04284850b088e 0x108420c84130736 0xea43398671057e 0x19d23c0c6790cf6) (w 0x14dc2844789870e 0x1e2e19b83868a6f 0xe2c1c3821f06b1 0x14223c6c08b018a))) (q (q (w 0x64c1cd84050e22 0x1e3e20c8413024e 0x1c3c8c1f50471 0x1e5636582ba8f27) (w 0x71e0e381c90551 0x14ba0e4c51b07c5 0x64c28f8405087e 0x1e5e1d4868d07c2)) (q (w 0x18323ccc29d0ae9 0x111c284839b024e 0x15d414e83e10a36 0x193c32a83a9057e) (w 0xf541e883cd0be6 0x106420986470ca2 0x8da3cdc2ad02ba 0x1c0fa82bb0476))))) (q (q (q (q (w 0xe3c20982dd07ae 0x8ec1c4855a8f3b 0x104c20082bb066e 0xe24332455b8832) (w 0xaec19b83390476 0x1e7e20c84130802 0x1e7c1e8879d0ab5 0x9441c486988ab7)) (q (w 0x100415d83370476 0x1e7620c84130aba 0xce411d83890d41 0xf3420082bb066e) (w 0x13143ce879f0ab6 0x147c21e843f0a56 0x106420983e10a3a 0x19941e686a08a3f))) (q (q (w 0x15841e685548ab7 0x814177831c8f3b 0x156c3c6838b05ae 0x1e7e11d823704a2) (w 0x94c3d0c2d906b1 0x1a4a3d1c38b070e 0x199a3d2c3d1079a 0x1e943d3c6610796)) (q (w 0xce417f87748f4b 0xd623bac41d0826 0xb5c18e87630396 0x1a6a3d1c78d0f46) (w 0x156c3ba8663079a 0x1e7c3d282dd0f46 0x1dfc28f83a90f3a 0x1e5c333451f82ba)))) (q (q (q (w 0x147c1e783d50b26 0x57420c8413035a 0x71c38087850f36 0x156e3c2829d0a3f) (w 0x2142da83d502f1 0x1ce428e40838106 0x1b0419c83df0802 0x6b428f87a30d86)) (q (w 0xf343bf85830752 0x15dc2bf83d507a2 0x106420980830ab6 0x1c043c2879b02ba) (w 0x27408285ea8107 0x111c26a82e7012a 0x1a9417f83e30a36 0x161c0d6829d0f46))) (q (q (w 0x57420e84130efe 0xf5430382ad0cb2 0x1aa41e88697057e 0x20c335869f079a) (w 0x19a2041c7850e02 0x172c32086570f26 0x1c043c282ad0106 0x147e08d83868107)) (q (w 0xce404e86650bb2 0x11d42038151066e 0x120c223843d0a52 0x64c09381830902) (w 0x1064209868d0b26 0x19ac33185f50842 0xf240ae86610cce 0xf1c1f483c3078a))))))) (q (q (q (q (q (q (w 0x4142ed455b8106 0xbaa360c095013a 0x11e422084db0de6 0x108420e86c102aa) (w 0x15e415f8057035a 0x17dc33886770c92 0x5742ad82ab0ce6 0x1c941e183c50792)) (q (w 0x542041c083078e 0x10c22adc0ff0d76 0x422a87018a4a 0xa741f047758102) (w 0x1e5e296850a8f0b 0x11d41f0827702a5 0x142c223843d0a36 0x9de21084130a12))) (q (q (w 0x9cc0a986d507c1 0x104c13b839d04fa 0x19a2139c4210832 0x19ac33083a9078a) (w 0x14241cd42778f4a 0xa742bb427d888e 0x56c04a82ea8f37 0xe6c1cc812104f6)) (q (w 0x107420c84d50a12 0x19e40b3857884f7 0x19a23cec5f70a13 0x19823cfc69507a2) (w 0x1e7e3cf83c5078e 0x1e8e1e183c70ccd 0x1e8c35383cd0cd1 0x17d41e786668f53)))) (q (q (q (w 0xf541e686028f57 0x4840ad47ab8f56 0x10c400047ad812a 0x1b5c29744318866) (w 0x10140b3829d0a5f 0x106420982770f3e 0x1c6c26b46d78cd6 0x49c17381810f5f)) (q (w 0xaec14e87a9057e 0xe1c1c482fd0476 0x101c19b83390cca 0x106420984c10a52) (w 0x3e23d8c421083a 0x10f43d884630212 0x6142408483088e 0x107420c80cf013a))) (q (q (w 0x1ce427e47b18842 0xce4128837b080e 0x104c084811b0cca 0x35a3d9c41d0832) (w 0x1ed608181af01d2 0x15543d885d90f66 0x16d42bb86630dae 0x1b5e2c9866b0326)) (q (w 0x17643d8c11b0715 0x33c11d866505fa 0x61415d86d107ba 0x10f424084c30a3a) (w 0x1014294852b088e 0x19a433083a9053a 0x1eac2fa83c907a6 0x164c34681930dae))))) (q (q (q (q (w 0x196c331866b0aee 0x20c21084190826 0x1ece2dc87b48daf 0xdec3dac23b0469) (w 0x101c295843d09fa 0x42408d86750672 0x107420c84130f66 0x13f639286490ce6)) (q (w 0x165433d81930c21 0xaac33d808309fa 0x59c13944fd8dae 0x19dc33c81270752) (w 0xe72139c3cb078a 0xaac13947b38752 0x6043a2815684e7 0x19dc3dbc1270e8b))) (q (q (w 0x1eb41cd47b98786 0x10fc231850d01f2 0x120c24280cf087a 0xea415f87790c22) (w 0xf4c33c86770ce2 0x107420c83c9079e 0x1c8c07c450d8842 0x19c40c0809d090e)) (q (w 0x64c0678273024e 0xaac210841d0832 0x11940b387188ef3 0x2741e180f90cf2) (w 0x9cc3bc86710cee 0xaac210841d00ae 0x14342fb4719819e 0x165408486110e32)))) (q (q (q (w 0x9ea286c2ab0af2 0xea415f84050e22 0xf4c33c86770ce2 0x106420983c9079e) (w 0xcc07f427b8556 0x10fc226846500ce 0x5542398477088e 0x108420e8167052a)) (q (w 0x1ee433c403380ae 0x1c6433886c10066 0x108420c80cf04e6 0xf8a019c0570556) (w 0x1842139c1550daa 0x155c13d85f70066 0x176c28681af0316 0x19cc2ca857909fa))) (q (q (w 0x20c36b82ab0cf6 0x20e3b881048067 0x118a13dc0e701ad 0x1136241843f8a5a) (w 0x9ee083827b0209 0x9ec03c807b020d 0xafc1d4878e84f7 0x16fc2e385890b52)) (q (w 0x1c2e585c10b4a 0x6740d744778c8a 0x13f60438089023e 0x17a223bc79108ed) (w 0x11da286c61f019e 0xf341e883c707aa 0x195223bc1c70066 0x17ca2c4c677055a)))))) (q (q (q (q (q (w 0x195a2d4c5f7055a 0x19ea322c679055a 0x183236bc659055a 0x193c2c882bf0f1e) (w 0xea41e882ad0ca2 0x59c3c187808e23 0x191436b87110af2 0xf5423b85890b52)) (q (w 0xcc1e683d1078e 0x11de12a81d68067 0x108420c81270311 0x1116222848a8e23) (w 0x64c1978337080d 0x197c33585930592 0x104c11c81f503ee 0x1012245c2ab0832))) (q (q (w 0xf1c0c986450752 0x122c32386d70b22 0x106420981c7000e 0xe3c15582ad0066) (w 0x104c0c984048917 0x1ec24546d78832 0x122e24084470a52 0x1c6632383c70cad)) (q (w 0x1e123bcc2bd065d 0x122c388478182ce 0x1e4c306448b818e 0x122c22d82ad038e) (w 0x1e543c0445b80f6 0x1e4c2f9448b853a 0x1e1603d83d50f07 0x1dbe082811b0edd)))) (q (q (q (w 0x35438780a7046a 0xf4c164832f01d6 0x191c32f807b0bea 0xab41c781c70f0a) (w 0x116e019845b0556 0xf6c19b877905c9 0x135c15d86d7080e 0x111c21e84c10a52)) (q (w 0x76411d84810906 0x64c11c8235030a 0x19ac323868d0b26 0x108420e84190826) (w 0x1e9406382ad0066 0xf6e155845b0f52 0xf6c1e687930ca9 0x116c03d82ad038e))) (q (q (w 0x171c164833487b7 0x274175445b8d0a 0x41c26a85d90daf 0x14a40ec8011088e) (w 0x1c3c0c984070472 0xaf419b868d0b26 0x19ac32383350666 0xb740e3845b079a)) (q (w 0x106420987a50f56 0xaac1568033083a 0xbd411c445b87b6 0x191c19a82c909ab) (w 0xab4019865f0b6a 0x116c1c783db0556 0xb54164468d838e 0xf4419a878580fe))))) (q (q (q (q (w 0xf6c01981c70d1a 0x11e21edc45b071e 0x14a439d445b8882 0x49c0c18481088e) (w 0x19ec21084190826 0x31c0c2468d87b6 0x176c22381070902 0x1ca41f0809d0a36)) (q (w 0x10642098057052a 0x15e433c81490842 0x192411c80110a12 0xf2c392865b0ce2) (w 0x1a3433b83cd0786 0x1dbc06a468d87b6 0xcbc008872981d6 0x192411c8235066a))) (q (q (w 0xf4c1ea87850e4a 0x16e43168033079e 0x8e4324476f87b6 0xcd4394832e8f1f) (w 0x1b0404e87868e53 0x10f426b825d05d6 0x107420c81850906 0x8e40ec82350842)) (q (w 0x1b061ed87250c92 0x101c04e86e30a61 0xccc08383370bb6 0xaf410e86c1018e) (w 0x7b40fb86710e52 0x8e411a81d90022 0x106420987250c92 0x19ec2dc8033083a)))) (q (q (q (w 0xf6c3b785f70c22 0x19e41d486768067 0x1a3401983c7079a 0x1c740c9876f0bee) (w 0xf6c33d86110b2a 0xe2410482568067 0xaac32343db870e 0x1e6415d45318c92)) (q (w 0x104c2808441098e 0x1b2c1f14441855a 0x1a361a483308a03 0xd2433a82450ee5) (w 0x1b0620e8413066e 0x62404a80c7020d 0x1064239848102a2 0x2742ed46e38842))) (q (q (w 0x108409386e302a2 0x9441be46e388e6 0x1c442b7472985fe 0xdd427d84470902) (w 0xd242c082ff04a2 0xcd419780c7066e 0x15f42b985430f0a 0x107420981670b06)) (q (w 0x1c62240c3cd07a2 0x12042e586410f26 0x9c41e38509055a 0xaac33444818066) (w 0xd2412e47198a12 0xcbc0f6876f843e 0x1e1411c82350ee7 0xf1431686490e3a)))))))) (q (q (q (q (q (q (q (w 0xb243b947878786 0x18a43878239046a 0x16d6323865f0b6a 0x1c9401987870556) (w 0x15da3b9c3c3078a 0x1c64155878782ce 0x120624087730a12 0x1c662fb83c90cf1)) (q (w 0x1dce1e483c70be9 0x17c42fa85a50f05 0x8d40f6825c8b4b 0xd241a780070472) (w 0xb24392832f0c92 0x17dc1e783d307aa 0xcc31685b90cde 0xf4c1ea85b4869f))) (q (q (w 0xaac3d5838f0b4a 0x1204019834f055a 0x1206093839e869f 0x16961e283c30591) (w 0x16d61e783d30591 0x8d4100876f065d 0xa94398476f8472 0x6ec3b782d50e63)) (q (w 0x1dbe11c82350402 0x7bc00347838066 0x944220837483df 0x193c329855305fe) (w 0x110620e84130c92 0x184436086eb0dc5 0x110415686710aae 0x19141ea85a9069e)))) (q (q (q (w 0xcdc3c18589078e 0x1e14019832f0692 0x18921a7c3cd07a2 0xd3c220c62d055a) (w 0x1c94298434f8f06 0xd3e3c1834f0a63 0x1cc2360c43f0a15 0x1b8e11c81bb03d2)) (q (w 0x40a276c50309d9 0x40a281c0e901da 0x16ec37140bd817a 0x136a0fac1f50376) (w 0x1074175815108b6 0x9ec2ed445b8842 0xca2ddc095013a 0x7bc0eb41f583ea))) (q (q (w 0x6ec2dc866f03df 0x16c432681ee8b73 0xa9415385b9055a 0x7be0dd803303ea) (w 0x13aa0fac1270305 0x16e623a85b18a5a 0x1b8e38e82ad0eb9 0xeb418280cb0101)) (q (w 0x1e041f1871108aa 0x127c28d84830866 0x11d40f38447087a 0x2540a8845b08e6) (w 0x7ec10581670026 0xa9c14581d70aea 0x1084209828904da 0x188c2d7800904e2))))) (q (q (q (q (w 0x193c15f864d0c96 0x49c11c83d1055a 0xcc15686510c1a 0x19141ea85a9069e) (w 0x1b8c1e68589078e 0x1032065c1ef0472 0xe6c0c58337074e 0x13ac2858183064e)) (q (w 0x11d4114843d0906 0x49c2dd815108b6 0x14243248611057e 0x162406586730ce2) (w 0x107420c82390b52 0xf541a780330842 0x7bc1e683d1078e 0x32c11c84408197))) (q (q (w 0x197c39840cb83de 0x8d410081bb0066 0x7be06585310472 0x7bc155866f0e61) (w 0x8e411a81bb0402 0xce06585310066 0x8da065c171035d 0xe0c1ab41ef84aa)) (q (w 0x8a622281808417 0xbea144c3130709 0x10fc275434f812a 0x104e17e83e28707) (w 0x136220cc33906f5 0x7cc11c44338a42 0x7a60f4823283e7 0xe141c480c30639)))) (q (q (q (w 0x10f635d80f88187 0x1a21fc29507c1 0x124a220c5730ad2 0x111e0e280010e02) (w 0x116e09181250ee9 0x55a239c7210101 0xb54163443d887a 0x120e2658504858f)) (q (w 0x1e12249c1930309 0x1b641f042f785ee 0xad226cc3a90846 0xf4416444eb8db6) (w 0x88c1ac42c9879a 0x14160d085ec86b3 0xe2a285c11f070d 0x1cd415c45318622))) (q (q (w 0xbf41c54569850a 0xa7436683e28ae7 0x41a2d4c2ff0b13 0x120c26440bd817a) (w 0xae43a3822a8907 0x110e22184ba8b5f 0xad22ddc24106e9 0x14e42114645853a)) (q (w 0x14ac29685388c97 0x12740e246bb8846 0xbac0a78284893b 0x1b3615e8334829f) (w 0xb94211872f09b5 0x136e2f286b705fe 0xb92366c0eb0d99 0xbfc12086d98dfe)))))) (q (q (q (q (q (w 0x132c25d46e386d6 0x1bae22285408977 0x11f237fc4230312 0x54c2a0847d8922) (w 0x15c0b387018846 0x1c8612e82348e23 0x1c842eb81e10dc5 0xac2371c5db0bca)) (q (w 0x53a390c3750906 0xd6a0a7c4b509ae 0xcdc2ef86e30d9a 0x35419a44d78bc2) (w 0xfcc2e843a38746 0x1b8e0c985d08d9b 0x132c3668533080d 0x8d411d82b10992))) (q (q (w 0x14e40a784228a67 0x1b34203852b0a5a 0x14cc2eb836b03c2 0xe8c1d282bd0dc6) (w 0xcc3b584d7069a 0xa942f5858b0bb6 0x17840e883370b42 0xf342ec83cf0b9e)) (q (w 0xf2c13783c30bd2 0x179421785da829f 0xd3621485da83a3 0x7441a483a38bd6) (w 0x88c0eb414f829e 0x53e2ef85d5029e 0xb920e8c5350845 0x125c0e244d785fe)))) (q (q (q (w 0x14ae0cf85d0892f 0xf7224dc49b0389 0xe9c299c2b10d96 0xa742b54535881a) (w 0x16863a482b88a73 0x1782371c6eb0845 0xff436f44db89b6 0x136c17f82410db2)) (q (w 0x136e2f0836b0bca 0x135a36cc6e30305 0x1b7e2f085e50d6e 0x6ba371c42d0bb5) (w 0xbf41c346eb8316 0x136c15285ea8e4b 0x7841e1876b0bd2 0x1de42f083cd0bb2))) (q (q (w 0x1cbe1e785cf0a56 0x14fc36883fd0845 0xac426484cb0a46 0x8d42f5823b0e42) (w 0x14ac39785d7054a 0x53c2f286b705fe 0x17a41e785cf0bc2 0xf341e185db0ed6)) (q (w 0x122424985d08a7f 0x31c26486cd0996 0x17ac19982b10b16 0x30c11d852b054a) (w 0x177c2ed876b0a7e 0xf3c2e783c3029e 0x78426d4493879a 0xaf410e82350bae))))) (q (q (q (q (w 0x1cc4197852b0bd6 0x17642f085d50bbe 0x132410e80c28993 0x124c0eb85db0ed6) (w 0x173c0a785d50bbe 0xf0c2f483cd079e 0xf0c2f486e30066 0x1326162832e8927)) (q (w 0x173a0a7c14f0926 0x6f43c2449382e6 0xbde0dd82f68997 0x4c2163c07f058d) (w 0x1e4056413180fa 0xefe16d83be815b 0xb2a1e0c2db0781 0x1ec06a42cb80fe))) (q (q (w 0x35e03d80d681ab 0x4ca057c079015d 0xb5c37d413380fa 0x4be03e812e89b7) (w 0xd5a096c07d0259 0xb641ad435785b2 0xc7616b831c86b7 0x169203ec07d0e05)) (q (w 0x1fc2da453f80fe 0xb2603f82c88b4b 0x1b42039c07301a1 0xb3c18640d18856) (w 0xed616983b4861b 0x84a201c3f30805 0xb3c1874213836a 0xb4e16983b6861f)))) (q (q (q (w 0x4a2095c0750255 0x1c404f407580ea 0x4a61688346813f 0x9a21a1c2d10685) (w 0x6dc1334269836e 0x79e0d981e684cf 0xb0a160c0770581 0x10b43c042c380ee)) (q (w 0x82e16c820a868f 0x19a21dbc42f0de9 0x10b424545b58f0e 0x15a615585688917) (w 0x1c822d7c2ad0b5d 0x10b42d446cd885e 0x14d621685348b53 0x221bc4370001))) (q (q (w 0x10d400044398872 0x10d622a80808003 0x20222ac4570101 0x12340d2408188b2) (w 0x115e24a81c4834b 0x7fa0e2c4990389 0x13e41b841ff8942 0x11662a0842286e3)) (q (w 0x1142211c53d0845 0x14840ff44518a5a 0x112e248844a83ff 0x114a227c491089d) (w 0x149424f44538922 0x1176292845c891b 0x20d2c5250349 0x149c22b40018a4e))))))) (q (q (q (q (q (q (w 0x124628c84e288af 0x133a24ac519092d 0x13dc22a449789ee 0x71627b81c488ab) (w 0x10da24cc4bf095d 0x12fc24d4437897e 0x118624784608937 0x1a21cc48f0871)) (q (w 0x214003407980f2 0x1fe03f8006810b 0x1a03dc07b000d 0x16fc003448f8b56) (w 0x12862e38006893f 0x1a257c5c5000d 0x170400344bf8b96 0x1e2a38006899f))) (q (q (w 0x24a001c0030125 0x6e416040938b5a 0xb0e0dc82c28583 0xb0a160c2cd0581) (w 0x6f416342c3859a 0xb2e16a82ca89c7 0x14fa26dc0c109b5 0x6f42d244f7837a)) (q (w 0xb260de82c889f3 0x123a03fc1bd00fd 0x18bc049448f8362 0x82e10f820a8127) (w 0x128224fc633093d 0x18ec25744a18c7a 0x12fe32084be895f 0x1a267c637099d)))) (q (q (q (w 0x68c28240078aa2 0xa4c146849a8a0b 0x14860ec82328a33 0xdea249c19f0925) (w 0x3bc3d0452583a2 0x1d62293c3850716 0x574375452d8006 0x149619c85248a7b)) (q (w 0xdac01681e5045d 0x14fe19b840083cb 0x177c0ba81770a59 0x124e24985d08a83) (w 0xd6a2a3c337065d 0x5740d7435b81d6 0x169602b82828aa3 0xe62272c49b09c9))) (q (q (w 0x126c27945ab8f2e 0xcfc23944f38686 0x77c24e433f8682 0x7460e8837483bf) (w 0x6641a0c5df0a59 0x14b612086dc88e7 0x2ec18645ad86c2 0x170628583408b7f)) (q (w 0x10022e2c43b09e9 0x3941a145c78672 0x6fc2e5c4010e76 0x10ec27384f5061a) (w 0xf8407280bb0272 0x1b14200873b07ba 0xac426184c50e72 0x8141008384861b))))) (q (q (q (q (w 0xe2410483868c5f 0xf8c09d83b48c67 0x27c17546d187ba 0x8400584388dd7) (w 0x9a237ac22f0456 0x1bee14082850086 0x10c13486f50961 0x1322381c281050a)) (q (w 0x7ec0e244c98692 0x177437d84ad029e 0xf820e2c5e70ba6 0x1384256c3dd0b7e) (w 0xf4c2e7445788ae 0xcba0a6c39d029a 0x84109434b8696 0x172a270c22f0456))) (q (q (w 0x115c278851d0e72 0x13c222bc3a9092a 0x146c2e584ad0922 0xa0425a84b30e72) (w 0x8fc11e845704be 0xea41b3836b044e 0xd9c1b583a9061a 0x3b40cc85c0847b)) (q (w 0x5360a68282847f 0xe4016802b0871 0x10ec0a6802504ca 0x12b409a80bb09ce) (w 0x10341d383c107c2 0x14dc362823f0a6a 0x1304262844b0966 0x8ec1588549099a)))) (q (q (q (w 0x18cc2c587070212 0xa9439881fb0626 0x17842f185eb0692 0x17541b58367047a) (w 0x167c2e985dd0bbe 0x16b42f285d90bd2 0x178211ec4eb071e 0x8f42f3836b0796)) (q (w 0xf442f0423d89d6 0x8f611e84eb06d6 0x8fe202870d0569 0x8f2186c3a90b8d) (w 0x174211ec5e90a72 0x12462f3845787ee 0x103224ac3f90ba1 0x47c1a083bb0332))) (q (q (w 0x178c1a48633023a 0x179c1f985eb07f2 0x70c36844ad87ee 0x10ec27a8517068a) (w 0xf8c07180b70276 0x1d9c362837d01a2 0xac436684c7098a 0x90429c80b785fe)) (q (w 0x1cc42f084ad0bca 0xfe42f385eb0796 0x177c2ea83f707e6 0x174420b859f0bba) (w 0x1b4a09dc23d0bd2 0x4ec2ed423d87ee 0x13ac148856a8277 0x4ec1e285e106d6)))))) (q (q (q (q (q (w 0xcd4111835a895b 0x12b42ed435b865e 0x139e36d82b6895b 0x12b42ec83c70275) (w 0x13c60b981ae895b 0xadc28bc70d080d 0x124425645358326 0x9b410e86b28923)) (q (w 0x16b61de8340895b 0x10322dfc23b0711 0xf0c09d45c1866e 0xd54206413b8922) (w 0x175425682348923 0x171e09d85d70bbe 0x10322e5c0eb01a9 0xa442d246b386a2))) (q (q (w 0x1b4612882b68b4b 0x178a36dc23b056d 0x8d42eb46fb865e 0x8ec273470d8276) (w 0xdea397c3c50d6e 0x115c39747478906 0x15041f6472f8bce 0xdfc0eb826f0e93)) (q (w 0x8d410f872f04aa 0x1754197833501d6 0x177c27b813b0bae 0x1c322e3c5db0b8e) (w 0xd9436984c10db6 0x17842e385e307ea 0x171e2f385db078a 0x1b3436dc2510a91)))) (q (q (q (w 0x1adc17f832f066e 0x1cbe1d4873a8e1b 0x1792365c6cb0569 0x11ca386c5e10e1a) (w 0x1c2c2f544738336 0x14fc2f547798752 0x1e061a3856a8a7f 0xac426286c50ef2)) (q (w 0xf542e782350476 0x171c2f483d10e1a 0x177c16485db0bce 0xcfa386c13b0bae) (w 0x14e4386477982ca 0x1c362e385e90bb6 0x17841b2853909d5 0xb9a3c1c3f507a2))) (q (q (w 0x178a3c2c3050132 0x17a42ed870d0f06 0xac2386c5e70b8e 0x1e0e36984c10db6) (w 0x173c2b586cb068d 0x17943c186b707a6 0x171c2f4870d0ed6 0xe5c0a947938bb6)) (q (w 0x15c0b385a5072f 0x130425984cd08fa 0x179c2f487958ad6 0x176c2e3870d0bb2) (w 0xad435b83d30b9e 0x1dac2f287830f26 0x1e0e2ed85c70e1a 0xbf4383853f0709))))) (q (q (q (q (w 0x14a415883dd0476 0xdc229fc4c10a36 0xcbc21d84cb05ba 0x1cec19b80e50272) (w 0xc7c2cf85dd0802 0x2ec261873906e6 0x131436283e107ba 0x95439840e58bce)) (q (w 0x3942f5870706e3 0x131436283dd05fa 0xad42eb85df0baa 0x39609d853f0da6) (w 0x175439882550469 0xea42f585d70bbe 0x17a409d878301ca 0x171c386876b0bce))) (q (q (w 0x1b143c040e58bb6 0x17841e985cf098a 0x178c26086d306ca 0x17841e985cf0f2a) (w 0x178c26086d306ca 0x17a42f380e5056a 0x171c386876b0bb2 0x3962f384570bb6)) (q (w 0x91c11981d90389 0xff41d886cd0476 0x131425986c501a2 0x11da0e2c2ff0982) (w 0x9b40eb425384a6 0x80e101823287fb 0x142a096c1430259 0x9540f44457862a)))) (q (q (q (w 0xfc40e285e283d3 0x4ec2eb82b509d6 0x17841c785e50d6e 0x13043da82b0838b) (w 0x178c1f883650da6 0x178409d85d7029e 0xf341e1876b0bd6 0x4ec2eb81ef0796)) (q (w 0x17642f485eb038a 0xf0c1e6876b0796 0x15aa0e2c5db01ca 0x7140ec828500ae) (w 0x173c15a84c10966 0xf342ec83c30ed6 0x7162ed80e5079e 0x1b4a23bc6db0bc9))) (q (q (w 0x2dc15884c1092a 0x17742f286b708ee 0xf2c2f0838f0b3e 0xf0c2f483cd0ed6) (w 0x18bc0f740b787f6 0x13aa158c349029e 0xf0c1e6876b092a 0x2dc15885e306ca)) (q (w 0xf2c2f0813b0bae 0x2de2ed80e5038a 0x39612683090a65 0xdf209dc13f07bd) (w 0x4fe12883b70906 0xfb20e2c2ff06f9 0x47c2a08341077a 0xac61c2838b06aa))))))))) (q (q (q (q (q (q (q (q (w 0xe24206811d0b59 0x15040d7447788e6 0x11cc23b83550702 0x6ba158c2b10632) (w 0x9bc0eb447788e6 0xc64239821d081a 0x177c2ea820906fe 0xd041de840c86ff)) (q (w 0xe1c285811d08e6 0x14ce2048748892b 0x12d229fc3bb0819 0x15c39b45ab8b56) (w 0x17842e782b303c2 0x15241e283c90486 0x15ac14f85d90516 0x1754398842d0bd2))) (q (q (w 0x2dc21485eb0bbe 0x1cc214fc5db0bae 0x17ac2ef85d50406 0x12b414f80b7069a) (w 0x17a214fc5df0baa 0xac42f5434d8dc6 0x10bc21485e90bca 0xa7c05b85db085a)) (q (w 0xe8e1d180b68563 0xdfc24a83550a65 0x2dc2ed842f0bca 0xa7e1d182b1053e) (w 0xd32158c4370a29 0x103205bc0b7053e 0x145c15a429f81de 0xdfe265835a869b)))) (q (q (q (w 0xc0c21d43a3878a 0x9341e2849d0bc2 0x6540cb83af048e 0xddc203840106f6) (w 0x1ce41d185e30672 0xad426384c30ece 0x167c2e985dd0b16 0x179420f841b082a)) (q (w 0x6bc084828b0bd6 0xeda1d1c5e7016e 0x152424ac2510e8e 0x176c1e183a28a2f) (w 0x178c27b835a8747 0x130c39c84070672 0x106c20a85df056a 0x62c2f585e5016e))) (q (q (w 0x105411f45338516 0x62c05b85ad8836 0x176c29983a28b8f 0x105428b43a387d6) (w 0xfae08480b7083e 0xf442ec825f0299 0x65418585e1067e 0x1cec1ee80d107c2)) (q (w 0x12cc29b87390d8a 0xad426084c3098a 0x17741d480e50b16 0x106c20a859f0ba6) (w 0x73415040e5816e 0x3942f383cd029e 0x6bc1f583390bc6 0x5362f4828b0bb6))))) (q (q (q (q (w 0xf8a1f5c2ff0d91 0x173c17f81fb0ef2 0xf2c1e785e1029e 0x1b1420383390bc6) (w 0xad426184c50e72 0xea41d983b10bce 0x17740a6818b0b8e 0x106c20a859f0ba6)) (q (w 0x17a414585db016e 0x98c0a58074829b 0x11b416083990736 0xcfc21d843509a6) (w 0x5360a685e48297 0x179a131c52f0e75 0xea4236c5e10796 0x1b141f183e105fe))) (q (q (w 0x2dc20a82b5098a 0x5340ae828b0a2f 0x17ac2f283a30bd2 0xec419f414d8bb6) (w 0xc240a543a38766 0x65c0ca81930616 0x10041f083dd01a2 0x10541d4873b061a)) (q (w 0x1ce426085370836 0x52e26286c50986 0x53e1d181fb029d 0x10541d480e50801) (w 0xf8a072c0b70836 0x1054185830d82d6 0x169412f833e8747 0x17640ca83010606)))) (q (q (q (w 0xf1c20285e70bc2 0x173c1d383c3078a 0x174c2ee83c907da 0x1304259841b0b3e) (w 0x162c2b584c30e72 0x9441be82fd092a 0xad426387670a92 0x6bc084841f082a)) (q (w 0xbfc2364195816e 0xdf40ca85e901ca 0x6bc084854904a2 0x131c3b385e5083e) (w 0x105415a84c30e72 0x17ac2ed814d016e 0x177c27b832e829b 0x15ac1d1814e832b))) (q (q (w 0x6542f480e50bce 0x101c19b83390bc6 0x1b140a6818b0b8e 0xad426184c50e72) (w 0x10542cf85d30bba 0x176c2f280b70836 0xf1c2ec40e58bd6 0x17a20a6c56b0522)) (q (w 0x176c072814d0a72 0x53624980b681cb 0x5742f585170bc9 0x176c072814d0bd2) (w 0xa740a685e8829f 0x176c072856b029e 0x5360c9840681cb 0x53e184830b067d)))))) (q (q (q (q (q (w 0x17b20cac35d0831 0x90c2a5430987e6 0x80e10382028617 0x1cb2103c11b0201) (w 0xbc408043b18006 0xece15c85f685e3 0x412202c0d70201 0xcdc2df44198236)) (q (w 0x1ce438984010576 0xf5a15dc51d0a46 0x722163c2c7074a 0x73415144018966) (w 0x17ec1d841cd8542 0xa8e3b986048543 0x2ba1d8c29d0522 0x304057446d85f2))) (q (q (w 0x152c12185f68927 0x1804122854a8a2f 0x4ac1f983b48a3b 0x4ae09b84710a2a) (w 0x1d8a09bc5b902a9 0x95a238c087022e 0x14be08d838b0dfa 0x41a06dc0db0ee9)) (q (w 0x8e2299c07b00f2 0x33c33941bb8376 0x11340c045398c22 0xcd42e5832e889b) (w 0x171e23580f88b7f 0x1dd22e5c12702a1 0x3fa166c1b9059a 0x274338444d889a)))) (q (q (q (w 0x7b60f681ee8d6f 0x9542938205046d 0x95612a81f883df 0xa7415dc2bb07c1) (w 0x6b40b986690752 0xa74131452782ba 0x8ec2b942638752 0x48c0c781808ae7)) (q (w 0xafc194418f833e 0x7e610281f88d93 0x8e01180250ee9 0xdf2366c2410aa5) (w 0x90439046db848a 0x1adc2fb46e3885e 0x1b8e1b086e28d6f 0x11622ddc42f0b75))) (q (q (w 0xc25042298452 0x45400146fd8d0a 0xc38f470d8232 0x67c38f47218c2a) (w 0x68c29547378e5a 0x1ec03c81008a57 0x1e8239dc0930006 0x87e1c3838b043e)) (q (w 0xcca3a3c6cb07c1 0x9bc1e0474986a2 0x11c61aa84708783 0x1dae12182510ca5) (w 0x10541db86cd0571 0xa742b346cd8842 0x9142d447798b3a 0x105412185a08f03))))) (q (q (q (q (w 0x16a22d0c421083e 0x176c2f2878384a2 0x17a42b585490bc2 0x1c840cf82a08f27) (w 0x1e661a483868f2b 0x6842e781ad0205 0x98a3d0c3d5033e 0x1b242ff42638326)) (q (w 0xbf41c38799066e 0x131427486c507c6 0x107c20d84150982 0x136e26d823689d3) (w 0x90c1c581050be6 0x181a364c5cf0476 0x1b2415c84e904c6 0x1eac2fe87830c02))) (q (q (w 0xa743d080c707a2 0x6b42c6854b0bee 0x67c0d0856d0c0a 0x9c40ae8421082a) (w 0xaea131c3c707aa 0x35c1a486210752 0x40c08280bf0ec6 0x187430b87830c36)) (q (w 0x106c20a83cd07a2 0x18543bf815d0842 0xa741ea85ed0a56 0x98c2b783c70c3e) (w 0x1e0c1e886168577 0x108415d811b0c36 0xf542f6852b02ba 0x98c2b783c70c3e)))) (q (q (q (w 0x98c2a682630c22 0xaee121848a84c7 0x5cc15081a30a81 0x17da245c17702ea) (w 0x1d1a274c5db0346 0xd5a295c421082a 0xf2c16342238446 0x88e111840c86af)) (q (w 0xdf2364c29d0929 0x72c12d47a186c6 0x90415b425984b2 0x1eb617f837684b7) (w 0x7423dcc3490819 0xca20e8c4270672 0xfcc21147bb819e 0x19ec21686aa8f7b))) (q (q (w 0xa542b7474f8e9e 0x15da3e0c61f0f7f 0x196a3e1c56d07aa 0x1f161ea8669053a) (w 0x1f143e3c3b10bed 0xa5433c47c38f86 0x1f160cf87c30522 0x1f142c2828f0af1)) (q (w 0x15b23e1c19f0f86 0x1f0c1e487c58f8e 0xa3c3bb47c3833e 0x161414886788eef) (w 0x1e6c32d47c78eee 0x1f263e386690f37 0x1f2e2ba82910c8d 0x1f3633982910afd))))))) (q (q (q (q (q (q (w 0x1f3e2c182910ced 0x1f4608a819b035d 0x87a0f7c1cb03dd 0x7842b447d38632) (w 0x3441af86e48fab 0x1f5e06383328dcb 0xb2a37cc3690df1 0xb5427b42cb837a)) (q (w 0x13e616a84f889ef 0x82a164c2d50591 0xb641ac420b81de 0x11b6008846c86b3) (w 0x6523bbc7770f35 0xd842dd4195884e 0x4ae1c9812a8b77 0x1cba0c7c3f3031d))) (q (q (w 0x23c2384393884a 0x39601980e488e3 0xb32371c2ad0dc5 0x10bc12d42cd80ee) (w 0x1b6e1b086da84b7 0x1f4a397c3f90f75 0x10ac372479b810e 0x136621284d88dcb)) (q (w 0xcfa29ac3f30a69 0x10bc24a433f85a2 0x53e167814e892b 0x1e4a167c429047d) (w 0xd740e847938066 0x1b2621686c883a3 0x1692293c4290a4d 0xab412d45a58556)))) (q (q (q (w 0xab61b4872e84b7 0x14d226cc3ef09b1 0xfc40e845358852 0x90c017822e83a3) (w 0xeca397c2ab03c2 0x67c3e18421082a 0x8ba3ddc4c10767 0x108420f802d03c6)) (q (w 0x8c1d1860483c7 0xf43008135078a 0x54084811b0e1a 0x1cdc0558013020a) (w 0x1440ec81e10bfa 0x1f0c21082830502 0x17e42d185ef0bf6 0x112c2c6856d0966))) (q (q (w 0xecc26286c5099a 0x1eec252854b03c6 0x1f4e0cf81a10b9e 0x1cc400a81f10419) (w 0x53c0118607007a 0x73412f82fd0746 0x180c1bd837d0c0a 0x180412c8135078a)) (q (w 0x42408d870d0796 0x107c20a80ab020a 0x17ec0d085cf0f86 0x15b42fc85a30bde) (w 0x112c0cf858d0a96 0x1b142638767099a 0x1413883b3098a 0x44c1a48600829f))))) (q (q (q (q (w 0x132c21a803d065e 0x4f40c8805b0c0e 0x1bc0358535071e 0x70c10b821904d2) (w 0x15b42fc831f09c2 0x112c2c685f70a96 0x8ac1d984cd08a6 0x129437a84b10946)) (q (w 0x67c2f785a30f76 0xba202dc421083e 0x10d403480b30176 0x1b40128031031a) (w 0x83c39f804b00d6 0xac218805b0bfe 0x7842d085690456 0x105439b814f0bfa))) (q (q (w 0x17bc3e18421083e 0x15b435c85f90b46 0x114c227858d0bee 0x78c11283b3099a) (w 0x67c3dd84a50a96 0xf2c2fe40258fa6 0x994142860303c2 0x10843e9802500a2)) (q (w 0x15b43dd84b30f86 0xafc3754025833e 0x1cdc0a785fd060e 0x128c22f870309c2) (w 0xac02886f50002 0x16842b4828103fe 0x6fc0e0801b03b6 0x107c20a81e3004a)))) (q (q (q (w 0x17bc0d087c30842 0x1ae425984a50b46 0x17dc2a5856d0f76 0x8941d984c5033e) (w 0xc0429786008003 0x8940ee81ff05fa 0xf442fe402583f6 0x173c3e1801b004a)) (q (w 0x13142a5856d0342 0x67c00085f50766 0x96023806a8037 0x67c00083d10be9) (w 0x17f417f82a28063 0x46c300837d0062 0x173c20f84150212 0xecc26387670342))) (q (q (w 0xb32018c19f0002 0xb9c11680250056 0x126c04f8217004e 0x44421a808108ba) (w 0x79436d86e30756 0xe8c17f80d102d2 0xf4430285fd0f02 0x107c20a87730f56)) (q (w 0x17bc3e181a10842 0x1ae425285f90b46 0x17dc2a5856d0f76 0x1d9c26684530b1a) (w 0xecc26286c5098e 0x6c0cf80010bea 0xf6c10e83888037 0x14d42058606804b)))))) (q (q (q (q (q (w 0x17dc2108025066e 0xc40d782250b1a 0x180400085f504c6 0xb9a000c19f0036) (w 0x714300401b857e 0x107c20a81090236 0x18142fe8083004b 0x17cc1d984c70ece)) (q (w 0x67c0d080010b9e 0x17f4012810500f2 0x1d9c1e183cb0c0a 0x17cc0dd83b3098e) (w 0x67c0d085cf0002 0xc60dd8078804b 0x42f981050ee2 0x12e0cf81a10b9e))) (q (q (w 0x46402dc46d0471 0x6842e780010be6 0xcbc13d4069833e 0x18041bd833700d2) (w 0x132c02581090236 0x131c3b3841f082a 0x940d085cf0766 0xbd42a34025833e)) (q (w 0x46c300823906f6 0x1054082827b0212 0xecc2638767083e 0x42f981a10b9e) (w 0x6ba025c025033e 0xbe411c40698efe 0x17cc012804b013f 0x1472000c19f0002)))) (q (q (q (w 0x1ed42f981050236 0x40cf81a10b9e 0x40cf8516804b 0x4417984928097) (w 0x152c12885f68167 0x2cc1c580bb8c02 0x17cc000823b046e 0x96012819f0096)) (q (w 0x173c012811b0175 0x6000819f0342 0xb5c078873b0681 0xf8a012c38b0712) (w 0x5740b985e90d96 0x1f0c0d08421082a 0x10541a6404b8002 0x17aa05dc4210836))) (q (q (w 0x62c05d813d8816 0x1f0c2ed804b035e 0xe2419b838b05fa 0x6ba025c23b0342) (w 0x1cec0a7c16f0332 0xd540dfc0a1031b 0x196412185648383 0x15141218590838b)) (q (w 0x7340c980ba839b 0x35a0e2c7c3038a 0x29c38e41cd81d6 0x8d40e28001020a) (w 0xb5c19b804b0382 0x8ec000838b0712 0x7060e681008097 0xba20e2c16f035d))))) (q (q (q (q (w 0x25408241cd83c2 0x77626982c283b7 0x79611a82550471 0x3ac28184f10ec5) (w 0x2a40508103011e 0x71c03c41f1820a 0x6bc053873b0332 0x920ffc00102b2)) (q (w 0x2440e781d304ae 0x6840ac81af03fe 0x41405081f10002 0xf8c2f440258002) (w 0x6bc17e815d02e6 0x35407580e9070e 0x43e181a1082a 0xd5429a85ea839f))) (q (q (w 0xc342f441f1866e 0x11c02480230792 0x3cc0c5806d00de 0x18cc17e82570442) (w 0x40f883870712 0x15ac2e985dd0b3e 0x131436284cd08a6 0xae426084a503c6)) (q (w 0x176c21084150f86 0x6842a485d90bae 0xf4c3b140478096 0xe1c06083c90093) (w 0x29423b406d8bbe 0x14d42f5875902b2 0x4210806d066e 0x6842c585db0096)))) (q (q (q (w 0x5c40b7834080db 0x50c1e78130814b 0x11c05281af02b6 0x73c2c5800100da) (w 0x1f0c15c84c50d8a 0x176c210804b082a 0x9400083d50342 0xe1c3628412804b)) (q (w 0x17a415c81f1098a 0x10540ae8173014a 0x12c00087c30842 0x122023c1a10b16) (w 0x177c000808701e2 0x124000406d8342 0x1d62024c1a10bbe 0x2240ce8731000a))) (q (q (w 0x1b42ef86330092 0x6842ed8047035e 0xafc37982e4800b 0x179c1e985e30bc2) (w 0x14d42f583cf0692 0x162c20f8005066e 0x1f0c15c84c10d72 0x176c210804b082a)) (q (w 0x160d08001004a 0x68419b85350279 0xf2400240498842 0x6bc024838705fa) (w 0x12c2c585db008e 0x792002c1a10002 0x41405380a907aa 0xb5c16c8386808f)))))))) (q (q (q (q (q (q (q (w 0x9402380048093 0x10842d640058002 0x11e1e48000804b 0xae4366876b0abd) (w 0xb92025c421082a 0xa12036c281072a 0x10540f082ff0802 0x10543ea40a58842)) (q (w 0x1a5c17f86aa81e7 0x91411a8648827b 0x154a0acc23b0aae 0x5641208251046a) (w 0x8d43b541cf8476 0x8ec0e786750abe 0x1425741e3800a 0x7c60008105014e))) (q (q (w 0x408280a70061 0x7fe20f87568063 0x106c0c983a9059d 0x1c3a106c7c30842) (w 0x41400080a707aa 0x405384be8433 0x7fc0f0875c8443 0xae424f84c10d72)) (q (w 0x2543e18421082a 0x1c7400080a9014e 0x29c02382190442 0x7c40f18001020a) (w 0xf4c3c940318062 0x11c01880050002 0x8c01e41e38342 0xcec0ef86de83e3)))) (q (q (q (w 0x174c2ee85e5057e 0x38c21d86fb0bc2 0xeac1ba837d066e 0x179c2ec82ff01a2) (w 0x13e41e783d50bc2 0x1ae43b386c507a6 0xedc26084c7098a 0x1524058816904a2)) (q (w 0x6bc23985db0ad6 0x1f0c210841f082a 0x167c00285e50002 0x11c01885e90bba) (w 0x3940f1815d0342 0x160d080050062 0x1032016c02d0075 0xf4c0004031834e))) (q (q (w 0x179c10685e88077 0x40d083cf0792 0x6842c585db0bd6 0x17540f68084808f) (w 0x16fc10785e281c7 0x14437a825f093a 0x78407982810b5e 0x7ec07185d70486)) (q (w 0xf542f385d90e62 0x12cc02384f9079e 0x105415a84c1094a 0x177c3e18421083e) (w 0x17842e985dd0b3e 0xd042ed85d50076 0x1524000811d023e 0x11e0d0856b000a))))) (q (q (q (q (w 0xdf417f83c90bd1 0x9441db84c70ece 0x107c20a85db0a92 0x42400087c30842) (w 0x179401d85e1000a 0x1922023c1a1008e 0x972071c557048a 0x39612c821d0d6a)) (q (w 0xbfc349820d0b2d 0x68600083cf07a6 0x920d3c37301c9 0xc040c9833f075e) (w 0x1a54353859d0606 0x4f40d085c90c7e 0xdf41bd8337081a 0x105415c84c70ece))) (q (q (w 0x4243e18421083e 0xf3c1e981cf000a 0x1b209ec0010792 0xf7411a864903c2) (w 0x13fc25986b90d8a 0x19dc32d837d09f6 0x4f435e87190ce2 0x107c20a81ab034e)) (q (w 0x4240cf87c30842 0xf241e783d3039e 0x1b6002800107aa 0xbfc353413d826a) (w 0xbfc34e419f8d26 0x1c3429941a18d1e 0x69e08a81190126 0x1a240efc1690f05)))) (q (q (q (w 0x19f4337857b0ab2 0x14210806d034e 0x41e483d3008e 0x10541f5406d827a) (w 0x1408487c3083e 0x1c3424f413d839e 0x78e053815a839f 0x4f40e78145093e)) (q (w 0x11c03683a705b6 0x4f600083d3000a 0xb6c386814503c5 0x14036813d097e) (w 0x1b600083c9008e 0x1b603681ad0009 0x4f63448003097d 0x51633383a90cd5))) (q (q (w 0x46c072c0e50469 0x7fe0028047039f 0x11c036811b095d 0x6401e420d800a) (w 0x6441098081004e 0x10e421b81870946 0xac028844b088a 0x160407985af099a)) (q (w 0x16640f0804b0b42 0xc7c33a86650486 0x9ec09083d5018e 0x2405381e3020e) (w 0x69c09a816f041a 0x1f0c20f841b082a 0x170c2af81090002 0x1a4434086830c72)))))) (q (q (q (q (q (w 0x46c0ff86530076 0x60368005008e 0x108420a82430b11 0x2626d8104800b) (w 0x124200cc11f0195 0xa74295403b8782 0xb54001807e807b 0x12e1d48604808f)) (q (w 0x1460bb8119035d 0x1b42036c2ff07bd 0x65203fc421082a 0x105432240a78906) (w 0x94436740cb8842 0xfbc35d8392830f 0x7843814191884a 0xa5402b8272832b))) (q (q (w 0x49c0a941ff82ce 0x15ec0018440841b 0x19fc00184ce841f 0x866001807a8427) (w 0x87632680030eb9 0x1a3a110c11f035d 0x174212ac36d06d2 0xab212cc0b70002)) (q (w 0x27415f80f90706 0x1bf424f8369019e 0xc39082130542 0x4cc0268505028e) (w 0xf24019826d04b2 0xe041f683c50786 0x103416c83370692 0x47408482210e86)))) (q (q (q (w 0x1b0407c404d835e 0xafc04e81478736 0xf14150849f024e 0x1c7c06780010792) (w 0x1a34109836907ea 0xc1a086fd00f6 0xee41de80470126 0x1d0c02683a705b6)) (q (w 0x6bc08e81090442 0x55c13f839e809b 0x1c5c3be822185d6 0x60424384850dc2) (w 0x81c1a080cf013a 0x1a341098365057e 0x62c03c807b093e 0xfdc0008093008e))) (q (q (w 0x6640cd8721024e 0xc0d5804884bb 0x9b6026819b0332 0xf141e1825d0df9) (w 0xf2415083c70e7a 0x9b4026819b0332 0x9b6205838684bb 0x97408f804d0632)) (q (w 0x9761fc8184809b 0x1c84156809d026d 0x81c15f85410916 0x1e424f807b00ae) (w 0x83c04986fd0e7a 0xd5400182130542 0x57416c83370692 0x1340bb817302ea))))) (q (q (q (q (w 0x4de1e283c70786 0xf9c09b8031070d 0x542018c04d07d2 0xafc04e82ad0b72) (w 0x1392026c1270346 0x2e4187821704d6 0xcb41cf839b03fa 0x13407c82e705d6)) (q (w 0xdb41fa82bf019e 0x11e427686e10e46 0x49c0a884750f2e 0x195209bc1a3013a) (w 0xfd430c41fd805e 0x10b4273420787ee 0x10b414e84ea84e7 0xa8601986770b06))) (q (q (w 0x172a151c0030e39 0x35c08142cd8002 0xa8e33782a285f3 0xc0633e8003093d) (w 0x8b607d87150459 0x1a52183c5c708b1 0x1ef2186c605013a 0x36a187c001084e)) (q (w 0x7e07e80f9003e 0x1c1a06dc0010db1 0x8ca18cc3bf04a6 0xa240eb834b05da) (w 0xefc12983190692 0xdbc1b4865085db 0xd06000860c867f 0xdd60f0836b045d)))) (q (q (q (w 0xe0621382450a49 0xe4e33383ef0da5 0xddc12380df0689 0x10ea06fc3630f42) (w 0xca2123c16502c2 0xd74292434589da 0x91c24e437787e2 0xe8e11a8646872b)) (q (w 0xebe38480eb043d 0xd7419c8345061d 0xbf43c543b387e6 0xfae23e82cc877f) (w 0x46c33287290aa9 0x2543a244018212 0x40818105018e 0x11061e586608827))) (q (q (w 0x1f240c3445d86be 0x9dc2bb81670cb6 0xfec2fa83c50f3e 0xd7c330841d084e) (w 0x61e2aa811b0cca 0xcc32d825109cd 0xfcc0008277884e 0x183c08d86650aaa)) (q (w 0xf2c3ad4187830e 0x117e044810500b6 0xe1c0bc83650e99 0x34c07587430cc6) (w 0x11b6332873d01d2 0x21c05f819d0e85 0x1994081810508da 0x11761fd845f08ba))))))) (q (q (q (q (w 0x1c5c15a80610599 0x60424484850e26 0x41420980c7012a 0x164c2bb81930206) (w 0x10441f980010cb6 0x11743338127083a 0x1860c385f50c1e 0xe8a0c3c2f30471)) (q (w 0x10a4273823b0486 0x4019865b0aaa 0x186030860f07e6 0x5060a181410e85) (w 0x1cc20a1c3150f31 0x9ac16943a38c66 0x41fb81f485a7 0x13341f587a483eb))) (q (q (w 0x427582b506ca 0xd84072864687d7 0xfdc3d344138cca 0x1d9c20982730802) (w 0x196c12882b7098e 0x10ac2aa80010066 0x183c334811b0cca 0x1b6215806c84e7)) (q (w 0x7041fc809507d5 0x183c3cc83870cc6 0xf2c1fb866687d7 0xbfc209866109d6) (w 0xf8c17e83eb0cca 0x1f2415a84c50d8a 0xcc32d842d0b6a 0x19ac2fa860f0002)))) (w 0x9ce139866900c2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(1,1026919682631073927),(2,299612925157396176192720281617),(3,1097744),(4,9150634513636217192623),(12,132503769112745),(13,108203104102101054196080678),(15,225993278109537287556041821817481411195216556070158342),(17,16616688715103144019930474951534026758),(18,4612208489316382924860),(22,82209907568657337390530567),(24,16980582641),(25,95),(29,76473708765689468830515373),(30,4464634536725028732953),(35,124806650757288),(36,16175112368),(37,9150404784419448447030),(38,284758853980834193189330411567),(40,136901815558313),(45,113811668664487),(48,963870387560489046),(52,1116996073896149165),(54,13872496542763753201720),(57,10994736874783114616842),(58,11289668611578937106450),(60,13020487814),(61,13020520582),(62,12416630963),(63,1585329197751459857),(64,14905419600110310195234),(65,113811266068615),(66,13020602502),(73,107214464712872),(79,15503843495),(80,12282355881),(82,2454451367623817491130021256298518),(83,13023964328121953026096),(86,819750800968704134),(87,1035927981128999046),(89,128106460790951),(91,95663820357678),(93,4612172460519363960892),(94,11745444009),(97,74962293209726508034818248),(101,1585333595797970969),(104,13872496542763753201752),(106,11678351531),(107,15704883371),(109,38690127728669758805467186),(111,500956126577885104443526716218820102840363),(113,113257281749073),(114,1966287),(121,255044967790932805512935759894),(148,13429788193594314162220),(149,14905523218638552064018),(150,12685066419),(151,133053122248883),(152,16241819827),(153,16241836211),(155,163354646046384696539016463816118745096239),(157,113643749955250745678168117),(158,1116991675178483832),(159,2596428236965589709277856065257489),(160,132503299317935),(161,9335137998015349260457),(162,9298249001915302977622),(163,166077071196106332299838998073416224161830),(165,480499473734255572127530975720889215369245),(166,114852675792889672121147421),(167,139100503318704),(172,7584088145),(195,128108608479399),(198,76472970630178407433207976),(199,11585118260682304167978),(200,37783396492997436016934972),(202,31243321877583242780879330199899178652751905701922),(207,9150675058121249792105),(208,9150639029324163661929),(210,1751934893556154414),(211,125356406612143),(221,1695939),(223,9335079422629200126124),(224,1067481766359851174),(226,103366375415984),(227,2064579),(228,15200693644016407478328),(230,108202919607636519172038694),(231,13892985007),(232,37783101309060161110409278),(237,11812593703),(238,224308023345251),(239,299615645461932319828399562769),(241,828762948696924295),(242,1085493968396476550),(243,12027664488512367419398),(244,132505581248713),(246,132505044328583),(247,1135039612953682121),(248,24846642980786600741089406530492738447876611440646),(249,15503909071),(250,1414193508939948087),(252,1049465171377447046),(254,8929151935873978343439),(255,316949223900415307494430392345),(257,14564319433),(259,15704481907),(261,130307833077937),(262,93695994050526330485137430),(263,98967590600728),(265,1053941280395296874),(268,8412589094906856038568),(270,927840490828922958),(271,9298244509318241452204),(272,33801217618638075006651443673821836336131027124262),(273,9335151511563211866284),(276,2596450519885927753596649456681002),(278,18278791686639621810442803507880083470),(286,124826313759667768529502267),(287,316950433490448332410413842492),(291,123617129618052973334986786),(297,8892357580805304344770),(298,128658296397871),(300,11677712430),(301,193521630584911),(302,11585037197538614534186),(305,14429921343),(307,1522263958689046546),(308,1522279351851835410),(310,1139543212446687408),(313,1117010367547301974),(315,529876120247520236040469594129),(317,15704907942),(318,15237560107818021568562),(324,1085497268072218825),(335,1139544858761240749),(336,8928773637358066974782),(337,98967590600800),(342,13355929156955920621615),(344,13761568335255637671942),(349,36574286124860231406264337),(352,194620672491619),(353,194621209395299),(355,614092012594657280800752844978),(356,1859799),(357,16242262243),(358,11437499272096421175334),(359,37783433390982036238041148),(361,13724936103172250427444),(374,41211037658921112185037891920174112962),(376,1049465718582927530),(379,133056142303399),(380,128654673043628),(384,1035926881885814886),(387,2596450519885927753590051581542438),(388,100063947743286),(389,819708463931842614),(390,9150620988537844391975),(391,15643401986588910796859),(396,41211037658921112185042395519801483458),(398,1117020816129196200),(415,128656685785135),(416,13825065023),(417,13429734148749316948012),(418,128452869835063674763231274),(419,13872496542762679066649),(421,132506923581645),(422,316950433490412303613394878524),(423,1044962122311188519),(427,614092012926716688526034256050),(428,138554371817644),(429,138554573152482),(440,9335137994165582422210),(442,100949106390486919353589774),(443,316950433158366405036788400176),(447,1135040163112378598),(448,20771662167918654304475664884731084817),(449,2973999),(457,8377234393969408288019229319020606),(458,20106601885204116591857456178595725346),(459,767558189680284468151704805398),(465,9335137998564903895216),(471,623997044324487282614945054891),(472,819708464468508697),(473,37783101309056862575353898),(474,13724936101522781667380),(475,12987016787982040104977),(479,132502963200105),(480,136355885498548),(493,1085497266394464432),(510,1026940025743933634),(513,14020088512500382261301),(514,1053939081573400742),(524,16174669990),(529,15643415502335595233342),(536,14351864145614343323654),(537,3449191),(538,14315123789751604543522),(539,14942159955973048975366),(540,15089733908562725388294),(541,15089887040847405711394),(542,2231218577591130044095430696157206),(543,113643749955257344492765209),(544,133605024907350),(545,2810167),(546,3547451),(547,2028448957264014187361744988487686),(548,3514641),(549,3547409),(550,20272958154299069681152071912466464782),(551,3547417),(552,3416349),(553,3547421),(554,14794739135668052885538),(555,132506990731433),(556,15938563407514948059198),(557,16616688732438838669006218255830958086),(560,3350827),(563,11179303436497883742270),(565,3547439),(568,9335169526511208620205),(574,3547447),(576,111830139837875022511693879),(577,3023201),(582,3187015),(583,1097795),(586,279807698323468965197577060369),(587,3285347),(588,3318099),(589,14942313105852063088706),(592,16241442930),(594,3383631),(596,3481935),(597,3514703),(598,125358889902274),(599,16107225200),(601,3383639),(603,3449175),(605,3514711),(612,1139544312562671847),(613,16242229475),(618,15504007375),(619,108203325476542386793103430),(620,309521584070634995852476137528),(624,6775141881294957445108094821040198),(625,15705358563),(627,38690127728671410354782270),(628,100067235856447),(629,38690127728671410354847806),(630,3481963),(633,2271899778577775247328590166507564),(635,2040035),(636,1859767),(638,138554639843497),(640,13023977843318680387640),(642,12214329391),(644,136345884762167),(645,132506990739625),(646,1116988373153439787),(652,122408203798455938494070850),(655,132506990739631),(656,13960339527),(659,40047334266768899632771504210495324185),(661,4464634536726706511928),(662,2596450520793212571762660645396542),(664,1121528813870252208),(665,13020553350),(666,37782916796577929243353117),(667,3383667),(668,128649303285803),(669,15495841549745918820414),(670,11811659833),(671,1139544312226742453),(675,15772434541),(680,12617908281),(685,2231218577893545975447024340090894),(692,38689205292383034577305622),(697,132502963167313),(722,12618009843415447429145),(724,299615645461932319830211756057),(725,12655015937498684342354),(728,3416427),(730,1117010361103884343),(733,13577312604388730871887),(735,15772434606),(736,139104597016685),(738,13466573562360965169186),(742,1135006073687965820),(791,132506990485703),(793,132506990485680),(805,15348267597156242407486),(854,95665095704625),(855,12322934001327489499206),(856,126457662546031),(857,1139544861915447469),(858,1695945),(859,1035927976296177703),(860,3383655),(862,1117019159009239136),(863,136354877718617),(865,136355548889177),(866,3449209),(867,3088753),(868,2454451369740175590262812298125329),(871,316949224343182218854134317112),(873,15237587132713985097790),(874,3088695),(875,108202919603130169624551471),(878,316949526353276193626913374270),(880,3481959),(882,302093943871829718097587798078),(883,15200693644017212915768),(884,15839617219),(886,15200693630821596856400),(887,747749032988717620942231429162),(888,15790989454925271646270),(889,1695815),(890,556757449782777159774275282973507859963922),(891,131956831281259),(892,91277847263391892245962766),(894,1089970077414260850),(895,316949526353262665233898815530),(896,2596450519885927753594450164989974),(898,139104596893867),(900,1121528814205984944),(901,139104396075234),(904,21270122686145037905733796470563684377),(905,3514721),(906,2744623),(907,3449143),(908,8053850166),(909,3416379),(910,1097824),(911,1097786),(912,98967590600762),(913,3481903),(914,132506990280809),(915,3383607),(917,3088727),(918,12214911030),(919,826977195503139602116999766033),(920,139103523373250),(921,1117010367546597430),(922,2892119),(924,3416445),(925,8412526042313250930856),(926,963869287847886934),(928,16980418748),(929,132503769120943),(931,38690090862204860699967544),(932,139103992914090),(933,1135004421198839854),(935,16913465473),(936,16644964481),(937,136351656714294),(938,2941271),(939,108203325476542386792874022),(943,1053905541636317280),(944,136354877939814),(945,74962293209726508034556072),(946,131957099716711),(947,3481969),(948,131957100232815),(949,1080977166776803345),(950,128654538301536),(951,16980467919),(952,13892903047),(954,2028404384168011861222355525255174),(955,14362288217),(956,136345952133148),(957,127007553347719),(958,3449203),(961,299615645461932319828600889361),(962,108203325463027739284398121),(963,963836846482595895),(964,1062977067220336736),(966,76171219020309195453202601),(967,13288341582),(968,14430101639),(970,819754099772031039),(971,3416435),(972,1139543212648366256),(973,9298280541963685331113),(974,136351656443961),(975,8053899350),(976,111225898279992691584794671),(977,16711041110),(978,7651246166),(980,8053997654),(981,7651115062),(982,911162559004888583535338512432),(983,2941243),(984,132506722107567),(985,111830250549877308759097394),(986,1695825),(987,2474738716595103508243006213111830),(988,1139544862318485692),(991,66526426882106),(992,136345415245882),(994,12214542390),(995,16643727447),(996,16644751449),(997,963883576465236046),(998,128649974718551),(999,133048558100567),(1000,139100570378413),(1003,15839617067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2253810,get4 s2253810 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2253810 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19941ec835f0f3d 0x427343eb8062 0x10041fb87a28803 0x10bc2aa825107d6) (w 0x1cf21f5c0310cca 0xcc1f544018336 0x18433582730cb6 0x49406d40618c1e)) (q (w 0x59404b815084e7 0x104e16182e687d7 0x13aa20ec36d0881 0x196c21480330f92) (w 0x1842ec8001083a 0x1076335860f07e6 0x164c3e48193059d 0x51432d803307e6))) (q (q (w 0x19ac3078669083a 0x10760c98592828b 0x13ca22ec3c30289 0x92420381810192) (w 0x14a438d829b0532 0x192c13b84eb09ce 0xf14330836d0726 0x432e8627063e)) (q (w 0x196c214803307e6 0xda406782288493 0x9242bb42298002 0x10a411486630aaa) (w 0x49c1f980330cb6 0x51422e841d0cce 0x1842ec85f50c1e 0x7743c241458cd6)))) (q (q (q (w 0x776092845b0872 0x198a124c7990cc9 0xd8c1b486650992 0xa660a280610bb2) (w 0xa6e1cd82d3073d 0xe7c1d5804304cd 0x432587970736 0x42c2aa42678932)) (q (w 0x616000818485a7 0x42417e82ff0491 0x2c00780fd05d2 0x4243cc400f86da) (w 0xbfc006866501fa 0xb0c17382eb05fa 0x3c0aa824709a6 0x61406680c903ba))) (q (q (w 0x16cc32e86270cc6 0x3604e836d0002 0x77600080cf04b9 0x3240b0800f0ee9) (w 0xfac0a88157019a 0x16cc32e86270302 0x32007c09d0002 0x774331800f024e)) (q (w 0x1c6c235847d0866 0x192c22c853b04e6 0x1002006c00106da 0x9bc176400f8332) (w 0xd2422b800f081a 0xa6433286630c8e 0x197c1b1836906de 0x51403085d90c52))))) (q (q (q (q (w 0x10b4006844082c3 0xb041d6839a83bb 0x199a124c4d10102 0x1c6c0ee81f583ea) (w 0x3433081610c96 0x17642fa860f0002 0x10b4019814500c2 0x1552006c65b0cd2)) (q (w 0xd243b140298052 0x116c058810d0cca 0x2c08482d30052 0x197431380ff01f2) (w 0xb7400085b30cbe 0x47c3cc410d813a 0x77617e82ff0cca 0x3c39e83490a7d))) (q (q (w 0x3e17f81dd0cca 0xa5c24b85130769 0xb9c1ef83e30586 0x4743cc41dd885a) (w 0xbf417f800f0cca 0x1b1421981dc801f 0x4086815484bb 0x146c0ee410d813a)) (q (w 0x43423c87270dc2 0x19a41fd825d08ca 0x1e1c091809d0cc6 0x198c333800f02fe) (w 0x196c20b83f907ee 0x183c03085d9028a 0xf8a086c5f50cd2 0x544393851b0f92)))) (q (q (q (w 0x27432d842d0002 0x3c03085d90bea 0xfe433183f70cce 0x4340a286690c1e) (w 0x4362fa85b5001a 0x554014800b08b5 0x42d9865d0c4e 0xfdc08687a484bb)) (q (w 0x7d2006c00d0c1e 0x4325871b0786 0x199421783630bea 0x1764019860f0062) (w 0x196c0a2800d00c2 0xfdc1e18666821b 0x36307800d021a 0x407080c901f1))) (q (q (w 0x145414b83b481c3 0x2e421b83df07c6 0x554005825d0052 0x3fc07c81090aa2) (w 0x189c091812502f6 0x62c1fd80010b66 0x196c334842d071e 0xdb404e80e10d8a)) (q (w 0xc7c00784128053 0x33c37f40b9871e 0x91c26980b90cc6 0x10cc070802902a2) (w 0x116429d846b08fa 0x16cc32e8669085a 0xdb432d80330002 0x51430783c3013a)))))) (q (q (q (q (q (w 0x1842ec85f5001a 0x2e600086fe8053 0x116423e85b50599 0x4360008669085a) (w 0x934277848d03cd 0xba43d080df0482 0x5b206fc42f06da 0x115400f847f009e)) (q (w 0x3f400580df0606 0x2e09c809d06da 0x33c0058109035d 0xb340ab815d0172) (w 0x11f421984fb01c2 0x116429d86d308d6 0xf640188665085e 0xa43338127021a))) (q (q (w 0x1974313836d013a 0x17d430780010b66 0x5141fd80610bb2 0x340c5865b0066) (w 0x58408687a48017 0xcc32d800b0cc2 0x1bfa00fc60f0bea 0x199c0938001085a)) (q (w 0x134c1d6843a8053 0x99c02182c1073a 0x432587970492 0x10c2da87008087) (w 0x3340648249086e 0x199c0938029019e 0x7c04d80970882 0x10b40b0864b0f2e)))) (q (q (q (w 0x16cc32e86270cd2 0x17642fa860f0002 0x198432d803300c2 0x2c33083c50016) (w 0x146c09d81dc8017 0x54423c87270dc2 0x404e800f0f0e 0x199c33183fb0bea)) (q (w 0x51403085d90f4a 0x5f420b840f0cb6 0x2c1fb83f9001a 0xf0c334400d8c1e) (w 0x2c1fb8667001a 0x33c0c0400b8c1e 0x3e2e28128801b 0x1a3a00fc5b10559))) (q (q (w 0x1952014c6f70eca 0x1bb2021c69b06ce 0x90c32b40618486 0x25e15a82b7051e) (w 0x26e0d981b7050d 0x25407b8105016d 0xfbc34d40c98212 0x78436b40cd87e2)) (q (w 0xad4147856281bf 0xd743294097812e 0x9042af40e186ce 0x193a07bc76b0aa6) (w 0x1a8a07ec36f06da 0xadc15a8251051e 0x1fe0a5807e821b 0x19d2091c3f10ce5))))) (q (q (q (q (w 0x24c10c4125884e 0x157c1a4855c8127 0x96c24185ba8253 0x1d602280748273) (w 0x1952003c003000d 0x143434e413b87ee 0x36e09380da828b 0x52e25284b30329)) (q (w 0xbaa0b0c09d0399 0xc257416d83c2 0xe1c078821e8007 0x5f612f844682f7) (w 0x84a0cac09d0035 0x1a6a0e6c72107f2 0x776103861d07f2 0x1a7a0f3c19b0075))) (q (q (w 0xc434e41f587ea 0x1532109c69f0d32 0x11a10cc6170e5e 0x1a72123c19b0332) (w 0x88a124c61f07f2 0x1862126c08d0332 0xfc4310425d87e6 0x10a4352425f87f2)) (q (w 0xfe42ff4267885e 0x33c34c42738bda 0x33c22642978c36 0xb0628282588533) (w 0xcba06dc3f701b5 0xfcc35442c385b2 0xfbc30e42d387ee 0x6ba169c2d30c42)))) (q (q (q (w 0xd2422b42ed823a 0xe34180028607 0x195a1b1c1e10d21 0x187a1c9c575053a) (w 0xa742a1439d853a 0xadc1c982430ac6 0x156400343b5856a 0x161c14e86aa800f)) (q (w 0xe761ce856e87d7 0x10062c382910cd5 0x193a209c2910af9 0x195c2a986530f06) (w 0x97c12e441d8aea 0x79e04681e684bb 0xf4c21cc4cb0e15 0x3340fa86a88877))) (q (q (w 0x97c12e869e819b 0x1954121856083eb 0x97e179838a84bb 0xbce31080cf0d3d) (w 0x11061ea83c90cd1 0x722176c19b05d9 0xa7c11141c98da6 0x111e0cd86b2853f)) (q (w 0x14b2226c2ff0391 0xf04223445b87ee 0xc22d8720888f 0x1e8210ec21d0dfa) (w 0x116e17f8251021e 0x155433282770cd5 0xb3a13bc4eb051e 0x1a4c33083a9051e))))))) (q (q (q (q (q (q (w 0x3d42df445d8d2e 0xf3c1e984cb08bf 0x95416984ea88db 0x11bc03a44738f92) (w 0x14dc22a839b0732 0x13040b58169032e 0xea4065852b004a 0x163c30e861f057e)) (q (w 0x184c31086190c2e 0x11cc000856f0b4e 0x11b41ea83c90f92 0x5241e782d307a6) (w 0x16041488664804b 0x32e3e6866280eb 0x5a630782190c19 0x65e2b782910c1d))) (q (q (w 0x187430f83a90079 0xf6000856f0c42 0x8662b1802f0cad 0x60a0fec1fd0ac1) (w 0x40c441838002 0x60600081808313 0x1be20d2c0010349 0xabc1ba43998002)) (q (w 0x79e01881e686eb 0x8f2223c08d088d 0xdbc397423d8002 0x11b621587ac88ab) (w 0x3206fc36b01bd 0x10ac22d400d87f2 0x5361f9814c88b7 0xea237c0490ec5)))) (q (q (q (w 0xfe4114403b811a 0x5861b581608453 0x1b3a007c2d1001d 0xdbc11642d1885a) (w 0xc6616d8318845b 0x43209fc42f027d 0xda414c410d8556 0xe061b383808533)) (q (w 0x52a04bc2ab012d 0xfbc293414b855e 0xabe21082c08557 0x832160c35f09ad) (w 0xd7c236420d8002 0x36000800c8843 0xa621bbc42706ed 0xfc41c0429987f2))) (q (q (w 0x109e07580928703 0x11b630d84950a99 0x1532239c2ff027d 0x186c30b861f08b6) (w 0x13ac26380010ece 0x4390445b856a 0xec390421d843a 0x11de1e982548077)) (q (w 0x1da40ee83d308b5 0xcd222dc7c901ea 0x111c07a80d509f2 0x142a06ac02508b6) (w 0x4c40ad80c10816 0x354044811f035e 0x42754131804a 0x1cc222dc72102b7))))) (q (q (q (q (w 0x129403044798122 0x11e40f681690c1a 0x56c305854d0e3e 0x7743e483d308b6) (w 0x9406a82ed0876 0x56c01d40618262 0x1840b8816f0352 0x35421d81dd08ee)) (q (w 0xf3c1e480250f92 0xce4339402587aa 0x40c981908077 0x19c41b680618c22) (w 0x19e42ca867707a6 0x3561e780250cf6 0x42411d82fd0719 0x7841cc837505ca))) (q (q (w 0xcf43394131805e 0x93c24d8081065e 0x10841be83370496 0x13ec1d683ab02d6) (w 0xfdc11e86e50392 0x1ab435e86110002 0x19e431585570cea 0x1f1c33685b70af2)) (q (w 0x19c427c86770cb6 0x6ac1d1416987a6 0xe120c8c40d02d7 0xe9c1ee82fd06e2) (w 0xcdc09886490322 0x10cc2d884ab0652 0x146c15f80cf08d6 0x116429d864b0de2)))) (q (q (q (w 0x41fb823d0ce6 0xdb40b486110876 0x3d433b83d30ce2 0x18b433786790aae) (w 0x354012865b0f8e 0xfdc2a640d5879e 0xfdc2b741318ac2 0xfe42b741698b06)) (q (w 0xf2406a41918afe 0x92e3e0860e81ab 0x722122c24506e9 0x9a2127c7770d7a) (w 0x1b1c06842698932 0x94405340d18842 0x1a8c34e8563021a 0x29e33c86690d56))) (q (q (w 0x19c419c83a901a1 0x19ec33b86750ce6 0x188419c861a81a3 0x9dc000846d0c32) (w 0x4240688029019a 0x42405381af0f92 0xf413b40a7835e 0xf60ae8029019a)) (q (w 0x1364068c0010c21 0xa401e867b0cee 0x187a01ec7c902ba 0x1f2401e867902b6) (w 0xf4c0668029014e 0x15342398610807b 0x420f861b0c2e 0x29c3df860e814f)))))) (q (q (q (q (q (w 0xdac32940a78002 0xf2086c6b10d22 0x163a01ec3d306fe 0x169c308854d00fe) (w 0x187430d86130c12 0x165203fc0010c42 0x9dc33d867700c2 0x1f2401480cd00fe)) (q (w 0x13ac19c80ba80c3 0x19e435586a30d3a 0x3340c587c900c2 0xf4c265835b0052) (w 0xd94349403d807a 0x3ac08140618d36 0x5bc23780490e76 0x6412c87430236))) (q (q (w 0x1fe1e980d5007a 0x431080bb0c21 0x336275871c8177 0x18342c887390299) (w 0x117415a836b0986 0xdac324415b85a6 0xdac32c42778ce2 0x9dc22e815b0673)) (q (w 0xcdc16981e5019a 0x19e41a686aa819b 0x9640f180cc82b7 0xb4c19b815b01aa) (w 0x3c40ce81410176 0x6ac0c5846f066e 0x13f43e480d504b2 0xf4c01e807f0352)))) (q (q (q (w 0xd7c226403d879e 0x2ee060840480ff 0xe62060c6ad0ce9 0xd9c32740cd88d6) (w 0x56e19c86968283 0x35201ec3d50079 0x187a06ac25907aa 0x10d2053c001014e)) (q (w 0x1534088811303be 0x169c30b856f0c22 0x29c30f861b0c26 0x13aa053c001034a) (w 0x11cc30b411183ba 0x4fa089c61f0c36 0x44c1fb86a1033e 0x664050821c8227))) (q (q (w 0x4c40898109035e 0x1f4407280f70dba 0x3d405387c9007a 0x1082089c14901aa) (w 0x4c608481ab0b82 0x6bc0cc80a10545 0x1b9427d83a70262 0x19c433c83f7047a)) (q (w 0x44c30886750cee 0x29c3e4803d0fa2 0x44e0a480d501ea 0x44e08980e50219) (w 0x4c60c580c70301 0x19e2089c3cf0225 0x7740888675049e 0x44c05387c902ba))))) (q (q (q (q (w 0x29e0a480d501ea 0xc0415187830ab1 0x83c001813d0e76 0xa40534111888e) (w 0x57406a803d0222 0x44c0d6817102de 0xa3c15140a7879e 0x1bf2088c73d027a)) (q (w 0x185a089c72107ee 0x676349813f87ee 0x69630883f70ced 0x6a635083f70c35) (w 0x29a0d6c3f70c3d 0xfe433940a787aa 0x25400d41df8c22 0x286050873a83c7))) (q (q (w 0x46c2388049037d 0xf4c01e80a701aa 0x29e09d860c807b 0xe8a06ac3a9047d) (w 0xdac306413b8816 0xcdc23741bf8c2e 0x5060a0868e841f 0x194210ec2530465)) (q (w 0x5060a0836506d6 0x5f211fc3f30cb1 0xb54161417d84ca 0xb5c16c8384849f) (w 0xb5e14a85748587 0x8e219cc0950599 0xd8434c434d83ee 0x119c07f435b81c2)))) (q (q (q (w 0x19421bfc033013a 0x552070c0e106b6 0x19d20b2c1650132 0xd9c339403b8076) (w 0xd24319435b8c92 0x19242168656870b 0xa8c216813c8733 0xe8e08f811d027b)) (q (w 0x33c0a2842d0ce5 0xe321d5c03304b2 0x19621c6c355023a 0x19ea1eec6490852) (w 0x49433d403b8076 0x1074324412584ce 0xd9c34e42678066 0xd9c34f441d8cae))) (q (q (w 0xcc3a3443b8cb2 0xa060198280889b 0xad215cc0330571 0xcc1db42b58066) (w 0xade01982b6876f 0xa12159c0330565 0xcc14342858066 0xa0e0198282850f)) (q (w 0x8aa117c033045d 0xcc118422b8066 0x116e01984ea8463 0x16a222ec03309b1) (w 0xcc38044678066 0x11ce019871088db 0x116223bc0330da5 0xcc29d44598066)))))))) (q (q (q (q (q (q (q (w 0x120e019864a88ff 0x108a242c0330de1 0xcc27044238066 0x123601986f48917) (w 0x14d205cc0330171 0xcc11e44918066 0x2de01980b6847b 0xb3a249c0330929)) (q (w 0xcc36e42cf8066 0x74601981d0892b 0x1e0a168c03305a1 0xcc36444978066) (w 0x126e01984e68933 0x8b224ec0330dc9 0xcc12c422d8066 0xe06019838084b3))) (q (q (w 0xeca187c033061d 0xcc11443b38066 0xdde01983768453 0x322183c033060d) (w 0xcc04d40c98066 0xed601983b48137 0x9206dc03301b5 0xcc03f40258066)) (q (w 0x72601981c880ff 0x35201ec0330079 0xcc29640d58066 0x1a8401886a88067) (w 0xa1224fc42f0852 0x46c05b44af8976 0x64c30b44b18092 0x5d439d44bf8b2e)))) (q (q (q (w 0x430e44c982ee 0x134606780b8899f 0xff631e868507f9 0x18f434281cb0e61) (w 0x72c10183fc8397 0x10b424f86a68397 0xff61d4843e8407 0x51a21fc2bf0ced)) (q (w 0x1044207809d024e 0x1c5407f4147882a 0xe9427c8356893f 0x103c2d5828086af) (w 0x135e093815689a7 0xd3a26cc6e90c6d 0x1ba4398434f83b2 0x1d9c21144db8692))) (q (q (w 0x139618a838a89c3 0xada273c4ed0845 0x90415c44eb84a2 0x13c6055810689df) (w 0x88e04683bd0445 0x1212279c4770dcd 0xda423b44ff8956 0x140415a43f187e2)) (q (w 0x140e1b686ee8a03 0x181a286c0010bd9 0x10a43a986010062 0xec415a83b70a27) (w 0xf2c16582fa8a2b 0x73e0e781048a2f 0x10a424d451d8ee2 0x147628e872c8a4b))))) (q (q (q (q (w 0x12120fcc2ef03f1 0xdac0f082ef895e 0x144e2178512895f 0xdac293c23d0bd9) (w 0xae429384c08a57 0x17dc28982430f8a 0x1062293c51d0be6 0xd84300872d0156)) (q (w 0x130429585fd0a4e 0x14742f982430572 0x152c3e285f70a26 0xce1b080328a4f) (w 0x17dc28e830b0be5 0x17dc28985688a57 0x7841e683c30e66 0x17cc30183cb0bfa))) (q (q (w 0xc2c29387ab0a3a 0xc2e2fb851d0be6 0x984245848d0945 0x12cc0a582810386) (w 0x125426083f9094a 0x40f0836b0572 0x17b4185852b0297 0xf2c1e185fd0e66)) (q (w 0x149c30187ab079a 0x14742f985f70a26 0x3a0e1c5a30bde 0x139c196400f842e) (w 0x3c42058358842f 0xa34149839484c3 0x10341d3849d07be 0x13b4195803b0676)))) (q (q (q (w 0x1af423b84230a36 0x3ac23786750ea2 0x21c06380e901ce 0x19b42db862b01b2) (w 0xf3c2fb83c30cf2 0x19c41b283cd0cb6 0x19cc1fc80010796 0xd5408e846e81cf)) (q (w 0xf0c043874f0ea2 0xbc43c4428d8796 0xa4e339876d06ba 0xfd4178c4730af1) (w 0x1d42185c1270002 0x1eca19dc74f03ce 0x9d622e846d04ea 0x1db41ae81170ce9))) (q (q (w 0x47401d41178ce6 0x120c20685b1055a 0x1844046833b0782 0x45c1c780ed01de) (w 0x10cc110403b8ce6 0x118c23287970e2e 0x196c0938503013a 0xf141e387190ce2)) (q (w 0x1844067803b07b2 0xee08b81090ce6 0x37c110c1d90f1d 0x108c04e86e105d6) (w 0xa3433885f70cb6 0x19dc1e583cf079a 0x19c201dc1170076 0x37e1e983cf087e)))))) (q (q (q (q (q (w 0x10343ce82750cf5 0x49c33c83c10cb6 0x19c430883c507a2 0x17dc046838f057e) (w 0x9d6241879701be 0xc94210811d0ce9 0xf2c33c86710a06 0x1c8c13a86770786)) (q (w 0x3b408484230ece 0x37c2fb811701de 0x19cc2ed80d10076 0xf1415f867081bf) (w 0x37c146833b0cee 0x3442ed86730076 0x37e1fc86108077 0x19cc06f81150075))) (q (q (w 0xecc2a881368077 0x33c15f866d0c56 0x3be1f381ae81db 0x19d41c383e9035d) (w 0x2dc08180c70766 0x4206867b01da 0x19c415f83d90e32 0x154402640ed878a)) (q (w 0xcdc07581030bb6 0x1c6433880ef01da 0x5e2076c3d9078a 0x21c04681af007a) (w 0x19cc01d80ed0676 0xc2c2fb40ed871e 0xf441e982930cb6 0x33c0c240ef8ce6)))) (q (q (q (w 0xb9c04a81010bb6 0x108c35e871b0dc2 0xd9415f86750906 0xcec077867108de) (w 0xec33980870cf2 0x3c40c58001071e 0x652077c0ed01d2 0x66c37081250e4a)) (q (w 0x1db4114800d090e 0x40c33881270bb6 0x3bc1ec83c50e32 0x3b40c580f101d2) (w 0x36308803b0ce6 0x2640b282790ead 0x11f428c818f0102 0x854370807f0e36))) (q (q (w 0x1e74241845903a2 0x184400080e7061e 0x16dc31580d9018e 0x17dc33c828d0cda) (w 0xd941e6865b079e 0xf0c35e86730ce2 0x39e00686770796 0x5843ab85210c91)) (q (w 0x108c0e886e10476 0x40c2ed80d1013a 0x19e4146803b01ce 0xf3432d83cf0bee) (w 0x1af4339867106ca 0x3433b83cb0786 0x584110875681cf 0x34404e84230dc2))))) (q (q (q (q (w 0x13ca076c3650bb6 0xe9c30880010f3a 0x19ec07681030e0a 0xa3401d86bd01ce) (w 0xf3c2fb83c30cf2 0x19c41b283cd0cb6 0x19cc00686770796 0x58411082e881cf)) (q (w 0x10c2076c09d06ca 0x10d402080590042 0x5540a8837f0656 0x18443ce80cf0806) (w 0x1b8423e80ed060a 0x108c22c85290b62 0x34404e83f10906 0x3ac33d81030bb6))) (q (q (w 0x19d42378355066e 0x17dc32d836501ce 0xf3414686790ce2 0x19dc1e183cb079e) (w 0x18ac06c8087001a 0xec339866d0b6e 0x21c1aa846e801b 0x19cc06f800c8077)) (q (w 0x10609380b8801b 0x1662a181670ac5 0x15c14284430419 0x3460f986668173) (w 0x119a06cc457048d 0x1d7c33840df8482 0x3b6148854281cf 0x38e07b80e30ce9)))) (q (q (q (w 0x3be30b83f30d2d 0x5141d5842d0c21 0xe6401883dc81e3 0x1c7c00881ce8203) (w 0xa1208bc2390002 0x596148814580ae 0xd020c7c0b30715 0x40d185d1022e)) (q (w 0xf2401e41178a1a 0x45e08b8415039f 0xa7a0e8c6b50e61 0x1d440e741f38772) (w 0xf210ac3c9039f 0x9d61e482218e9e 0x9e62ab842d0ac5 0x742149c4f90e15))) (q (q (w 0x10b401886410d12 0x4ea0e8c031007a 0x19bc14fc019023e 0x212173c62d042a) (w 0x7b423c40858c5a 0x18b417382a3010a 0x79c10a827503a2 0x21610a8275079e)) (q (w 0x21432481010049 0x9610a8117016e 0x1d3c01d80a90209 0x5cc0b8803d0e76) (w 0xee08d804902de 0x40a042c7d10319 0x21413a40a981d2 0xee08d803b0092))))))) (q (q (q (q (q (q (w 0xec04480870141 0x28201dc11b0092 0x21608d80490112 0x9610a803b0049) (w 0x109a01dc28f0569 0xf3c0ee408985b2 0x5c621482b48143 0x13aa0b9c1a30a05)) (q (w 0x10bc277418d885e 0x16002811683a3 0xff20f6c0010531 0xb0c0614215884a) (w 0x9d63a087308187 0x45a079c0f3022d 0xdb41bf40a5814a 0xb9e216844c8533))) (q (q (w 0x2120cac3650329 0x10a422d4085810e 0x35621280d485d3 0x5f2182c42d0a01) (w 0xaac005417d836e 0x1fe215807e8557 0x3520d1c1a30531 0x10bc01940d587de)) (q (w 0x48e091867a8067 0xa6631a83f90c11 0x6f61ab81bd0749 0x6f40b383a705cd) (w 0x9cc13881dd0492 0x7741e182910142 0xb9a0dec1df0322 0x59c1734271851e)))) (q (q (q (w 0x6f41e6800a84e7 0x5aa050c1dd0142 0x5ae205866f0c5a 0x86c108805502f9) (w 0xab4196828506ea 0x16c425b84ab0af2 0x3ec231846508d2 0x9640788557005e)) (q (w 0x7ec26987430212 0x1cc40f0816f038a 0x18b433880e70546 0x19dc33685b70cb6) (w 0x103c0b587410032 0x18440f384150822 0x19cc012803d07a6 0x53c042873a8033))) (q (q (w 0x8841e9811b08e2 0xcdc00f84a680ab 0x110415f83db08aa 0x8941e786a7054e) (w 0xa4c34e83d30d2a 0x187c34480550bd2 0x158c01282210cf2 0x12ac22a8440803f)) (q (w 0x7c08480fb08d2 0x9411282190ac6 0x1a5420a84110cf2 0xf430f83ab0bd2) (w 0x88434480550526 0x6200fc1cf07a6 0x10341d383d50f92 0xafc2d882ad066e))))) (q (q (q (q (w 0xf3c07d867708c6 0x104414980f10ce6 0x4240cc83d30ce2 0x8840a78557005e) (w 0x19bc02a80b7004a 0xf420a801f085a 0xf42168611039e 0xa4c0064019803e)) (q (w 0x7c01e842d0546 0xa7c0e782210032 0x884216866f0c5a 0x6600f81cf007a) (w 0x6200fc0eb08dd 0x10bc2ca40198792 0x12542928400804b 0x19ec1f98610807b))) (q (q (w 0x21627f824480ab 0x125a073c0d30205 0x80412b414f82ce 0x5ae1c3838b06a6) (w 0x37a019c0330d45 0xdac34a40df82ce 0x784140416f8cae 0xcbc044833482fb)) (q (w 0x7161b484d0837b 0x5a20e7c3630ca5 0x7ee145828500ae 0x8462f683f70c05) (w 0x244045808f0225 0x90402b85688433 0x103c30d81a502d2 0xcbc1a482110516)))) (q (q (q (w 0x7840ee82d309ee 0x6741e483c70016 0x13040e84169878a 0x1a840fd81a50966) (w 0x5a60f0816907ee 0x72c1fb860b0959 0x72e10c82d3046a 0xd240e58169014d)) (q (w 0x674108800b065e 0xf141e484f7078e 0x5a614582d303ba 0x67630583f70c79) (w 0x81409c8233014d 0xfb2053c2fd0412 0xcdc0d480a702ea 0x774398840d0f72))) (q (q (w 0x5a41de819d0432 0x694169819905a6 0x86439882d2814f 0x1c141984139833a) (w 0x132c089835107ca 0x77409c83170636 0x16fa09cc0a705a6 0x29c08980d309ee)) (q (w 0x44c1a8833303ba 0x5dc0ee82d3014e 0x774204832e814f 0x29c1f684f705a6) (w 0x181a053c1690272 0x6400541398612 0x17f402b857c82d3 0x29a0bbc17d0506)))))) (q (q (q (q (q (w 0xfcc2b740a78786 0x8fc306417d8b0e 0x15341f98564833b 0x59c00c858c8353) (w 0x195c01986788397 0x72e0e585668067 0x12cc39383970505 0x186415f861683f7)) (q (w 0x8460678172840b 0x125210cc2c90669 0x23c0e6421b8486 0x10a410941cd8116) (w 0x8542b34213885a 0x31c0c441cb8396 0x8fe20986708443 0x160b382fd0009))) (q (q (w 0x19e200bc0170059 0xb62fb857903fe 0x5a200fc01f0205 0x9a409542578b4a) (w 0x16940a980450257 0x133423e841b00ae 0xb4a022c4c10966 0x9a60ee82c90e16)) (q (w 0x1ea2079c05701e5 0x133c22d82a10f9e 0xa4e33b82838406 0x126a0b8c28f02e1) (w 0xdbc11284cf04ba 0x1f5a14fc2030bce 0x126407d82ad866e 0xb2635384cf021e)))) (q (q (q (w 0x1c2c3dc80d907ad 0xb2435082690692 0xb4426683a708d6 0x160c14e81670572) (w 0x180c2b0825d03fa 0x179c1b782250032 0x1a9c16981dd0406 0x11206cc29f014e)) (q (w 0x199c2d2804584d6 0x1a4c26083d10966 0x90406f81d105a2 0x19da0e8c167053a) (w 0x135426540d981b2 0x36606c86550b7e 0x1a6c1b481dd0525 0xa1206cc5e701b2))) (q (q (w 0x1a9a0fec1e1051e 0xa4c0e8c0a703a2 0x1952149c6770b06 0x64301829301ca) (w 0x1bcc2b442938d42 0x19543d280570f9e 0x944149836106be 0x180c2b086770406)) (q (w 0xa4e35085830032 0x55214fc23b0a41 0x80c33b42c982ce 0xc2604180ae85a3) (w 0x1cc1a1846109e9 0x37400e80270642 0x8da00ec06f080e 0x11140c2402784be))))) (q (q (q (q (w 0x1be0c982b7099a 0x1bc11d818f046d 0x40c0828677018e 0x1aa430e80190236) (w 0x3642cd82d305a2 0x63433b406f8d42 0x133c23b84c10ac2 0x130c15b867680e7)) (q (w 0x41c278807881bb 0x37438d8185018e 0x8d411d80d90c7a 0xb44039835f0d26) (w 0x1bc354859b0326 0x1c92037c61d05a6 0x59c14e83e30236 0xf14353407381b2))) (q (q (w 0xadc26286c500e6 0x19dc203833704ba 0xd84120852480e7 0x37614a814480f3) (w 0x6430180730b05 0x195433b80790d42 0x130c3498739099e 0x97429282b706d6)) (q (w 0x64c03786550cee 0x1aa430e84cf0b36 0x362037c2d305a2 0xfec03740738236) (w 0xae414780d080df 0x18408280270476 0x9e38980d90086 0x66437e81430871)))) (q (q (q (w 0x9c1c2844704ea 0x19dc31e80310d4e 0x1aa40c2848900e6 0xe1426d404380de) (w 0xf4402b866680f3 0x41404a858302aa 0x57400c8603099e 0x9c23d80610e86)) (q (w 0x1e401886a70cee 0x46c0c5868501b2 0x1bc35480d90086 0x10e3198274804f) (w 0x9c01882a10d4d 0xb4403786a9099e 0x2ee04380ba80c3 0x18f434283850e61))) (q (q (w 0x18408d81dd01a3 0x18603786a901b2 0x1a4c0cf835f06f9 0x50e03080e480df) (w 0xd1c2d281670089 0xf442c1849b0cce 0x1bc0a1865506c2 0x180c08484cf07b2)) (q (w 0x12cc12882030032 0x1b1426387670982 0x1a8433b818d098a 0x1952022c56100c2) (w 0x29c24283610286 0x63438980450d4e 0x1a8426786770406 0x1582022c56100c2))))))))) (q (q (q (q (q (q (q (q (w 0x29c3538167092e 0xeba030c6030d26 0x2cc11b406f8622 0x7e41c540b3820a) (w 0xdc416941438466 0x1a1413480830286 0x412041c0d90c7a 0x29c06c83d7013e)) (q (w 0xf440308582813f 0x6404186a1013e 0x1a840e8858280c3 0x1954041c0190c06) (w 0x344169406180c2 0xa0c030828303ba 0x184039808280c3 0x4408340738506))) (q (q (w 0x8e402284a1018e 0x18430e80730caa 0xbdc19a406181b2 0x1ce06c81070472) (w 0xd84041c11b0d41 0xd74041409f8caa 0x1cc03080d90d36 0x36404f8045018e)) (q (w 0xa4a022c61d00c2 0x105c101861d004e 0x3640308103018e 0x2cc1c54027808a) (w 0x1860638102808b 0x87a013c0270ced 0x6408d817b00d2 0x1ce1e6802680d3)))) (q (q (q (w 0x10bc2c280310b01 0x20e2148587085a 0x27e300842f0bed 0x1802041c0830af1) (w 0x15a2059c58100ae 0x772068c1e10486 0x13a417840d98796 0x10bc29c41078cf2)) (q (w 0x9640788031052e 0x19cc217821281e3 0x184421482f28287 0x50c06780f501e2) (w 0xa8c21485cc81e3 0x19c42148696828b 0x190c214862a831f 0x10a4336419f8062))) (q (q (w 0x10a430341d18d16 0x2a0eec0190bee 0xe7c17583c704fe 0x64208840f057e) (w 0x55c21984630f2e 0x10540b984650e2e 0x15c04141f9813a 0x84e1e180268407)) (q (w 0xf140c781dd03f2 0x87e08481210e9e 0x1740b1802300d5 0x17242ce804f00a6) (w 0x20c02c863f0d0e 0x1c5c0a88509085a 0x3e4231846508a2 0x1d4c08484150822))))) (q (q (q (q (w 0x17609a80190062 0x17404e83d10ec1 0x87c01887530242 0x17600c80f10286) (w 0x1ae00c82030ea5 0x4f400c805d0016 0x3c40a1821f0062 0x4ca02ec11f023a)) (q (w 0x622099c0190796 0x4cc18642038e36 0x10f2099c0310032 0x1d4c09984150822) (w 0x3c409080190062 0x80e10184748267 0x10b4308850902a6 0x48420a840f0266))) (q (q (w 0xc400c87530212 0x1740788143043e 0x4ba099c12500bb 0x643a881f30446) (w 0x1f202ec13300ba 0x17602e81af0032 0x1f620a84110ab5 0x187a097c3c5031d)) (q (w 0x1882099c611085a 0x4b210fc6110852 0x47c3cd412d8032 0x176096805c8483) (w 0x1d3a096c2410e9d 0xbf40bd42418786 0x60424386e1032a 0x6ac1208027024e)))) (q (q (q (w 0x62c0a180f1081e 0x1d3c097821f03ba 0x87c02b84d6825f 0xf0c01383c70016) (w 0x2740418019082a 0x63c0b984650e2e 0x5d40d78109078a 0x774078812f0e9e)) (q (w 0x57409b821e82f7 0x51408e81af033e 0xf0c0c78027025a 0xdcc097817b078a) (w 0xf640ee81d10286 0x1ebc0c0412d8e9e 0x104420781270036 0x18b421686408037))) (q (q (w 0x66c0cc813c825f 0x1d040f481d6828b 0x51409782a5054e 0x5ee09680310202) (w 0x5ec0c7c38f07ad 0x5ee00c812d0062 0xc4c0f580ad05f5 0x1d0412981d70ef6)) (q (w 0xb2c0bd82a5054e 0x40407a8019071e 0x4b40188145025e 0x4f41dd82c6815b) (w 0x1741e583cd051a 0x4b4018812f0032 0x5ec056802682f7 0x94c0f58236815b)))))) (q (q (q (q (q (w 0xb1a0bdc2a50e62 0x67e01880190812 0xe24129826f058d 0x641e683cb033e) (w 0x47c0458031025e 0x62c00d8132833f 0xbf43b08275013a 0x1d4c28584570c66)) (q (w 0x47c018812f0032 0x1340bd87608037 0x9840d7815d0266 0x1d4c0a1801b066e) (w 0x22c018812f0032 0x2b40cf8027023e 0x3c402e812d0202 0x6bc062850a8037))) (q (q (w 0x1c6c0c2404d823e 0x9e401780ff08c6 0x27420a8411081e 0x9e2056c0190ea6) (w 0x2b43b040c5805e 0x134099818b08ae 0x4b401880f10036 0x5842b98374809b)) (q (w 0x10cc25583cd0016 0x31407f846508d2 0x6c07884150822 0xc43a9809d023e) (w 0x1d82056c019025a 0x4b401880ad0796 0x7b41a7822e815b 0xc54272823b018a)))) (q (q (q (w 0x13b419482bf0ec2 0x49c0c084870952 0x1044207818b0266 0x47c00c80310ea6) (w 0x145c05f81ae82f7 0x47c112816a817f 0x3fc1c1832882d7 0x1044207809d057e)) (q (w 0x5ac05f419f882a 0x3140cf8761062a 0x2b401382cb02f6 0x3c408f804d066e) (w 0xc43a981430036 0x9d2026c019025a 0xc4056c145025e 0x574093807c817f))) (q (q (w 0x145c04a81af0266 0x643a9819f0ec2 0x3c405f8201028a 0x4b402680310286) (w 0x27424f837480fb 0xf3400583cb0ec2 0x1044105807d004e 0x8ec00c8753082a)) (q (w 0x4b4018801b01e2 0x1ac26b813280fb 0xf4417d800b012a 0x9c165819f0ec2) (w 0x4f423283bb0e2e 0x10c084811d01f6 0x1054208807d081a 0x51409780190ea6))))) (q (q (q (q (w 0x50c07880bf0402 0x824096804d0062 0x1ae096804d017e 0xe3409e83bb0749) (w 0xf34005816105fa 0x3fc01384650866 0x138c3b0809d033e 0x17407884150822)) (q (w 0x643a981430036 0x1ac0968031009a 0x9c093818880bb 0x118c38d83cb0266) (w 0xc4c1c5810901f6 0x3c420a8411081e 0x4b401880190ea6 0x1cc202ec05d00d6))) (q (q (w 0x1740968031025e 0x9a02ec06b0586 0xa2423c406b8796 0xc408e813d025e) (w 0xe9c0a3813280fb 0x1f43b082bf081a 0x42400c87530286 0x4f429f802701e2)) (q (w 0x31402e8337023a 0xc402681450036 0x49c099407d825a 0x10341d380bf8736) (w 0x1f411d822d0646 0x118c3cb853f004e 0x42408e80fb027a 0x3c420a8411081e)))) (q (q (q (w 0xcdc00c87530286 0x1340a280c500ba 0x10c09680310036 0x514062805d066e) (w 0x4b4018812f009a 0x10bc308401b8036 0x942cc404d8c36 0xc21782a2804b)) (q (w 0x1760cc82228007 0x1a4203ec12703f1 0x194a07fc671085e 0x3fa096c649085e) (w 0x134099c07d078a 0x7cc013810901e2 0x80c10641478036 0x84c02b840f024e))) (q (q (w 0x1340b0c3c70016 0x51c0d7815d0106 0x50c00d80f10032 0x51e00d8019013e) (w 0x5ae00d8019013d 0x5ee31d842f0c59 0xca4085815f001d 0xafc03e8137065a)) (q (w 0x18e42af83c501fe 0x104420785c30d02 0x50c1ec801b01e2 0x1ab4099400f8162) (w 0x3c407a800f085e 0x13b404181430036 0xc0938181090e 0x103c1e18027009a))))))) (q (q (q (q (q (q (w 0x62c1fd801b01e2 0x5ac0a381990336 0x1f61dd824c801f 0x49400d800f0ea1) (w 0x6e22f800f8036 0x2c61e283c30996 0x3c3a883030159 0x3ea056c0b10e9e)) (q (w 0x1044288846b0fae 0x4040628109082a 0x4bc05683130632 0x47409e853f04de) (w 0x1ee41a4874100f2 0x1d3c0078303028a 0x2fa056c0b10ea2 0xe9c00c8753081e))) (q (q (w 0x4f429f80270f72 0x5143a08079023a 0x3c3a783490606 0x2b605680b10ea2) (w 0x1d3c05682bd0e15 0x2b60588751001e 0x47c16a812f0275 0x1d3c00d8751048e)) (q (w 0x14fc1d140bf8162 0xb5426580bf00f2 0x1d3c1a480ad0036 0x3e00780b10ea2) (w 0x1d4408d812f0085 0x6e20a800f016e 0x46c024807905f1 0x3c05b801b06aa)))) (q (q (q (w 0x40a00dc751082a 0x105400780b7022a 0x1f440ae81608087 0x105400780b70106) (w 0x6400d8031013e 0xc40268043018e 0x88c00140438036 0x3c05b80510086)) (q (w 0x10e00d8031082a 0x5d402380930669 0x3c05b801b00a2 0x11e0218741082a) (w 0x58c132806303e1 0x5c1068287050a 0x13ec225847d0966 0x19d42ab83790a0e))) (q (q (w 0x104433685b70c56 0x12600c809f00ae 0x1d4159873502c9 0x20c024842f00c7) (w 0x12600c800b013e 0x1d6094842f0aad 0x2c04f80630105 0x73a031c42f0032)) (q (w 0x3da049c1d90472 0x24c031823b046a 0xf1400c800b085e 0xa6c13282b080c7) (w 0x8ac16f8021073e 0x1e5c00b8157048a 0x12d4225847d0952 0xa2c14284bd0972))))) (q (q (q (q (w 0x12402b82fd07da 0x1ad409681e10106 0x16dc315867502b2 0xf1407f807500c6) (w 0x94005804d024e 0x5ec19b8731078e 0x4d41de840d013e 0xf641fd8411081e)) (q (w 0x9c0848741063e 0x11c20a81af0786 0x64021801b0062 0x6c01880510006) (w 0xe20a800f016e 0x10c00180d30e91 0xe20a800f016e 0xcbc27b813b0ea1))) (q (q (w 0xc20586e9049e 0x861d080268037 0x9620a840f0f6d 0x6e00181ab0035) (w 0x2dc17c81ab0005 0xc0cd8415001e 0x6e3a780038036 0x3c05b811b0249)) (q (w 0x492021c003082a 0x10c08140478006 0x10e20a800f016e 0x92024c3c30035) (w 0x2c02b821f03b6 0x62c0248027078e 0x46c02180c70032 0x77420a800f016e)))) (q (q (q (w 0x6c02380830006 0x961f483868007 0x1d0c02881750112 0x2dc023811b0006) (w 0x10c00d8415001e 0xd84270837c8007 0x68434c400f8006 0xc14e845a8037)) (q (w 0x11e16280268087 0xf82024c0030569 0xc1f1404d8006 0x1d600183de80c7) (w 0x101a041c00306f5 0xc15b40898006 0x27e1c784ca8127 0x116a056c0030ad1))) (q (q (w 0xc23640b18006 0x3160018472817f 0x1162069c00308ed 0xc23f40f18006) (w 0x3fe001848481ef 0x8f2080c0030845 0xc24a410b8006 0x496001849a823b)) (q (w 0x8a2094c00303fd 0xc183412d8006 0x25e0018096825f 0x36a099c0030769) (w 0xc0a640db8006 0x4f61c782d2826f 0x7220a1c38f03cd 0xe3c0d241458006)))))) (q (q (q (q (q (w 0x44e1c78112828f 0x1020a6c0030345 0xc25740418006 0x57e001821682b3) (w 0xea0a5c0030295 0xc177403b8006 0xf6001803c82c3 0x712042c0030109)) (q (w 0xc01641638006 0x76001801c805b 0x3420b5c0030435 0xc08340d18006) (w 0x9e03e80268007 0x1ca03ec1bd0051 0x4084800f028e 0x51c02041078c22))) (q (q (w 0x40c063861100e6 0x192407186bd020e 0x642fb8791078e 0xf44338867506be) (w 0xc2413b8040820f 0x1cc05180c7028e 0x41c08d84190206 0x642fb861107a2)) (q (w 0x41e043878c8147 0x5d630683670c31 0x5ee08082bf0689 0x62620f8369016d) (w 0x58a0cdc127017d 0x11c2fe4163824e 0x2340bc82ec808f 0x50c1098149010e)))) (q (q (q (w 0x23608d8078810f 0x1fa0a1c0010c2d 0xd8430d4179851e 0x15bc1d482ba833f) (w 0x188430686110a9a 0x15c10641a18c3e 0x3da0d1c5f70c22 0x1f2c32441a58efa)) (q (w 0x3b60768556835f 0x71611d853101c5 0x45c30882430565 0x4a0e4c0010a9a) (w 0x19c38f80150156 0x59c056844f03b2 0x15bc12184cd00ae 0x18443e481c90a9a))) (q (q (w 0x430f811702d2 0x42f68259078a 0x7540e982a88027 0x1f41b684b0802b) (w 0x22c047830105aa 0x6f40e640678122 0x124260806701a6 0x1ac10980730222)) (q (w 0x23c04582d50122 0x634003407d8cde 0x130411d82c30d06 0x22c048810b024a) (w 0x40a003c66f011e 0xcc433f81890356 0x13342228181018e 0xf44344873d0076))))) (q (q (q (q (w 0x49c0038067078a 0x642fd807d0226 0x23c04582d50122 0xb6c206818b0cde) (w 0x1e00a861505b2 0x1e00380010c29 0x87200ac72b00c5 0x1c3984067800e)) (q (w 0x22e00381a680fb 0xdc2047c0070991 0x1c09d4091800e 0x1e600380788157) (w 0x1aa003c0070119 0x17dc0c9812d024e 0xc005408d8032 0xc4035812707a2))) (q (q (w 0x1adc2ca808d0cf6 0x2dc3b680cf025e 0x77c33981090236 0x184400c85f70002) (w 0x1adc0b1806a8007 0x405b80190bee 0x44602b82c8811b 0x2c10986790af2)) (q (w 0x642fb800100e6 0xb3429e812c8227 0x19cc0468113024e 0x1db407b8717016e) (w 0x23600c85f70002 0x234006c00d05f1 0xe00181df0c22 0xc43cd806f015d)))) (q (q (q (w 0x28c299408d8032 0x1ed41bb40a38c5a 0x55404a81050212 0x1c5c051800b00ae) (w 0x17dc33d812301ee 0x89408b85790032 0x28e339867506ba 0x22c1ae819b004d)) (q (w 0x1844001800d0cea 0x19cc005805703be 0x45c2bc80190bee 0xce413d408b844a) (w 0x19d41ae80f70e2e 0x1cc10386110006 0x642fb86730116 0x28a045c225022e))) (q (q (w 0xe02045c08b0006 0x184400680010212 0x155c33980030cea 0x28e33d808b0c92) (w 0x8c21b802b0071 0x13c19e80b50102 0x5c1068083059a 0x1c5c27d8135004e)) (q (w 0x34c00782a30892 0x46408a80ff01ee 0x433a80e30212 0x77c3088003001a) (w 0x22c1ad86490146 0x16dc2ca85790aae 0x17dc339866d0c56 0x174151400d8032)))))))) (q (q (q (q (q (q (q (w 0x14409880bc802f 0x14241098127002e 0x19d41ae80f1088a 0x77c30880030002) (w 0x642fb86730fa2 0x36a00bc00d02ba 0xc0c9867506ba 0x642fb86730c22)) (q (w 0x84c2ca80170cf6 0x3400c85f70a12 0x624067815e801b 0xa640dc81b504b2) (w 0x5e3048001063e 0x57a013c2fd0609 0x6e40da829900c2 0x1202015c367063e))) (q (q (w 0xe60db81b907ee 0x12ec04d80570ae1 0x14603580390a1e 0x182402883d10c4d) (w 0x8ec17e87b080a3 0x130428d82b300c6 0x6cc14782810966 0x84c31f862b036e)) (q (w 0xcd202ec0730c4e 0xe428884450442 0x27c30483f7024e 0x1e202ec05100ba) (w 0x5fc32180f90212 0x11f40a8860907e6 0x137c23586e10202 0x2740d981b905d6)))) (q (q (q (w 0x18c402e85d306da 0xbc2a7405d80a2 0x16c08240618462 0x18fc018811b09fa) (w 0x5740a4857102ce 0xbaa02dc62300ba 0x6cc07b843303b6 0x15c203cc36b0372)) (q (w 0x1e4053863f02ce 0x144318805b0236 0x6cc030405b80ba 0x18bc061405d836a) (w 0x174311809100ce 0xfcc3218349054a 0x1b842558101014e 0xdb404e82eb09ba))) (q (q (w 0x6cc304805b0ba6 0x14431881b90362 0x16c000860880b7 0x1824000802a80b7) (w 0xae02d86350236 0xc9c17e83370a3d 0x40421984ed05ca 0xac08b829901ee)) (q (w 0xd940dc81b50366 0x144318805b0c6a 0x5e02d8635002e 0x84c31882c10c7d) (w 0xae0dc81b300d6 0xae015843301ed 0x14601c83f70349 0x15c202dc6af0c55))))) (q (q (q (q (w 0x17631381b301ba 0x172030c6b500f9 0x29c31f82c10eaa 0x5c31c81b90366) (w 0x18e4318835f0056 0x1cc1128117002e 0x174028860880bb 0x18c41af8225022e)) (q (w 0x14202ec0170c72 0x401540518002 0x18e4318835f00a2 0x12ac02d402b802e) (w 0x29c31f82c109ba 0x6d40d986090056 0x5c31c86310372 0x1ac015c05d0c46))) (q (q (w 0xe6304850f0072 0xae015834d091d 0x6cc015805b0c45 0x12ac00b8639036a) (w 0x642f740178072 0x37c30d4017802e 0x17b42b7861f0c2e 0xae00081170c22)) (q (w 0xc43cc80050c3d 0x7840b240058002 0x1cc035800b0c2e 0x4c0a140398bda) (w 0x45c005805703fa 0x187c2f6856f01ea 0x9b2028c0010062 0x15343ca80050176)))) (q (q (q (w 0x14413187430332 0x17b4043856f0236 0x1cd40e440058002 0xc4308839d000a) (w 0x185a002c0190002 0x65c02b80d1078a 0xe40d082630556 0x188404984c10966)) (q (w 0x15bc308854d0486 0x45c11280190bda 0x1d0a028c001000a 0x14608d80510152) (w 0xd2c30c81e30809 0xcdc1c383db05fa 0xf14044809f0c2e 0x14404787430316))) (q (q (w 0x1ae408d841f0836 0xe40d084c30e72 0x188404984c10966 0x15bc308854d0486) (w 0x45c11280190bda 0x641578001000a 0x141e3802a800b 0x292015c01907a2)) (q (w 0x15bc125816700ae 0x2c30f80130286 0x17b4002861b0a0a 0x4e00c80010056) (w 0x38c308829101e5 0x45c11281430ade 0x42f6800b000a 0xac00983c50032)))))) (q (q (q (q (q (w 0x1617f80628003 0x1c403b816d0b79 0x4e11f86608017 0xf4058824301d9) (w 0x4078402b8002 0xf614882b28073 0x3ea028c19301a9 0x40a9405b8002)) (q (w 0x19e000815680bb 0x1172038c0010161 0x405f40778002 0x20600080c480f3) (w 0x3da044c00101a5 0x407f408b8002 0x26e000811c8127 0x492011c0170045))) (q (q (w 0x4094409d8002 0x29600080c88147 0x51203fc00100fd 0x417440a98002) (w 0x2c60008158815f 0x52a05ac0010a49 0x40b04017802e 0x2160008084816f)) (q (w 0x7ea019c0010065 0x401640bd8002 0x2fe000816a805b 0x10a007c001001d) (w 0x40bc40438002 0x316000817a8187 0x312000c0010221 0xdac04240c586ca)))) (q (q (q (w 0x32600c8514810b 0x15d2069c10709f9 0x189206ac65702ce 0xe6a03dc07b0376) (w 0xdbc12c40db85be 0xe74139856e81bf 0x59c03b40ed8c3e 0xe2078c61f0c42)) (q (w 0x19cc0ef8611019a 0x7600e8184819b 0x32c14e83c70d39 0xa7c04d40f38afe) (w 0xf205bc207016e 0x94404d40f58e26 0x46c34c80290aba 0x15c07980b681ef))) (q (q (w 0x2de00c85ff0afe 0x3a407580250e85 0xa4012c10301ae 0x2c432880f7016e) (w 0x84c10383c50d1e 0x642ff866300ae 0x1572014c0f30afe 0xf1c01440b1817e)) (q (w 0x26c2b980a88053 0x1a4048838a816f 0x1a6405b81410c6e 0x59c07b868f00fe) (w 0x1a7400c85ff0afe 0x22074c0f30052 0x148c38982b30476 0x50407482fd00c6))))) (q (q (q (q (w 0x3dc03f8699016e 0x15fc34e81670d1e 0x3cc01480190bfe 0x2f4260400987a2) (w 0x3cc035804904e2 0x15c014869d02ce 0x17fc2bf80090cc6 0x7c06b40e98032)) (q (w 0x28a00fc1030176 0x8ec04a80ad05c2 0xe1c1c581c10147 0x1a6405b8057003e) (w 0x3a434780f70186 0x59c07980090cc6 0x17fc2bf80290d3a 0x1ec400d40098032))) (q (q (w 0xf4031823b05fa 0x11ec39387130a36 0x1cc331805700ba 0xa434e816701e6) (w 0x81c00c85ff0afe 0x1ac00480a10242 0x592004c009040e 0x26c25d823b0a42)) (q (w 0x198c2bf85ff0126 0x6e1e380cb0032 0x95200fc2070425 0x96400f801b078a) (w 0x32c058401b8012 0x96400d833f0ca2 0x6e05383c70012 0x1c412c83d104a9)))) (q (q (q (w 0x6c34e829d0012 0x642ff80570cc6 0x81c039401f8afe 0x17fc02b8663003e) (w 0x12200fc57f0032 0x48402e847b0e26 0xa614e81670142 0x964038806b04a9)) (q (w 0x7c014829d0012 0x17fc2bf801b0d3a 0xf44331403d8032 0xb9c12a84c1017a) (w 0x2412c80710092 0x7c014829d02ce 0x17fc2bf801b0d3a 0x4a004c03d0032))) (q (q (w 0x3d423d401386d6 0x6e05c820d044e 0x39a00bc0170159 0x42405b401f822a) (w 0x2861c2807c807b 0x1aaa056c36b0b21 0x77a058c61f07e6 0xd8433a40b78012)) (q (w 0xb5c32b40b98c92 0x30e0cf860c8177 0x19ca05bc3f9016d 0x5406e40098012) (w 0x32e25f8696802b 0x195c06a80bb0009 0x372002c6530c9e 0x35405d806305c2))))))) (q (w 0x18e0b7864f0aea 0x33c10880350299 0x185c29086d6806b 0x18bc11940bb840a) (w 0x1f6048807d0692 0x48c0c70081 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11437526309087280939033),(1,16175153248),(2,931005871798895170283389960247),(3,139104396075183),(4,1917034),(5,13208904645169312817187),(6,15704907872),(7,4501514517922997461040),(9,1035945569489199183),(10,299612924825390815511258259481),(11,18943588268311194510422012579210027042),(12,183),(13,156548333789684844199066545717839078301718),(14,4237569029563800549258090021227696505493889041),(15,15772016813),(16,16443531378),(17,2028369718219765427300904573444102),(18,1121528814071316655),(19,1049405240141086776),(20,70726698891486824186978326),(21,76170222391684819883581519),(22,9150404772873166839846),(24,16980582641),(25,9150666037728392446040),(26,6125589790014956169613668967112721),(28,28992028782),(29,193522167455831),(30,596723975637659053820148645937),(32,4501523528419377602602),(33,549505682375450649),(34,8892267506062165672111),(35,8670992131822111735862),(36,23623114840),(37,9150404784419448447030),(38,1693419988130136120),(40,37783396492990288788676637),(42,16912441440),(44,136343267500048),(45,11142328842871013457934),(46,1396146674501828630),(48,16980238530),(49,7627032836921786525695664682811447),(51,1396146124410372118),(52,9298276038364058419375),(53,1892466),(54,13872496542763753201720),(55,76171514199766513923522731),(56,67077592064088),(57,1761394),(58,1693419988130267192),(59,4612231017211601027128),(60,4501500980734158323734),(61,11476713550),(62,1139543212648161474),(63,4501550551669362327608),(64,36876702105755818997989401),(65,13577312605488510795824),(66,36876406926325443863912462),(67,139104395567159),(68,27716960366),(69,28186722414),(70,75264524655593275434262662),(71,1121498023853416620),(72,6309335975592506908727),(73,28723593326),(75,1585403422101479511),(77,549499634189008976),(78,67077592064080),(79,15436898419),(80,1139543212648054960),(81,284503808834762981438220434295587145457686),(82,3288653839),(83,2039931),(84,4501550550020161994808),(85,1139543209896550576),(86,113257147588636),(87,563017031013376088),(88,138555109105784),(89,1080963973643952151),(90,563017031013376080),(91,15704481851),(92,131955220668512),(93,59487699464737529654689477724962480175),(94,1022573837773095336522956595222),(95,4501501003276361523217),(96,131953073061937),(97,131955220668474),(98,4501523527323087593514),(100,1585320398772445201),(101,138553900974141),(102,8633571675234860654606),(104,31133418919791602167889937),(105,1135039612953428137),(106,1117005962520502327),(107,15704883371),(108,15705366651),(109,916112505588842246404217126951),(110,12618117929805699014681),(111,11677851727),(112,131957100494959),(113,16107814993),(114,1966287),(118,1116956485772329015),(119,138553901146214),(120,623996737443894346852602404889),(126,126457662529583),(133,227056869556283),(134,131956832059503),(149,37178786004719637736349714),(150,481918149437308975),(153,193530691174497),(155,1711436585125765149),(156,138550679920694),(158,16912441459),(159,126452092526694),(160,128658297176175),(163,8255332448),(167,36574175471427282517827601),(173,1135033563760001135),(177,4501523526770110160943),(178,12618009843414642122777),(180,1753174),(183,1117019165250486383),(184,1585335796432117847),(185,11142297321521979711530),(186,128656685785146),(187,103371643899028217363316815),(190,16912441368),(192,11585104750433446281258),(193,1414197357230645298),(195,128108608479399),(196,11677851755),(199,1117019165787865203),(200,15704481816),(202,108203104088588605979025455),(203,117654254460986),(206,138552290533454),(208,9298276019114617552951),(209,93698466152943330861187097),(212,16912441360),(214,136347697217651),(215,117661569327182),(223,126457662529594),(225,12215246902),(226,1121523314634129489),(227,2064579),(229,13872514559911175839772),(242,1085493968396476550),(247,1135039612953682121),(250,16913350779),(259,15704481907),(263,9150670554525783621741),(264,91277847448039477437923375),(265,2039922),(266,113643639274792352479641625),(268,15772344490),(291,139103456174248),(292,136355146326136),(299,12618536770069407916057),(300,1425454),(301,193521630584911),(307,9150666050928168779832),(315,126457662529632),(318,15237560107818021568562),(342,15771476011),(345,193520556769360),(358,11437499272096421175334),(359,4612235521360111796284),(380,128654673043628),(385,1139543212648358057),(386,544992736026755128),(398,1117020816129196200),(419,13872496542762679066649),(457,1117005963795832910),(462,136345952133178),(472,819708464468508697),(475,1585329197751664657),(479,132502963200105),(501,1135043453861503065),(524,16174669990),(526,1117021364273741935),(537,3449191),(541,1135035762783256687),(546,3547451),(548,3514641),(551,3547417),(553,3547421),(559,15772434479),(565,3547439),(574,3547447),(584,4612172460518827057181),(585,34156213174251582262738961),(587,36574175471427282584936465),(601,3383639),(605,3514711),(620,15839289450),(635,2040035),(644,136345884762167),(665,13020553350),(675,15772434541),(735,15772434606),(860,3383655),(862,1117019159009239136),(863,136354877718617),(865,136355548889177),(866,3449209),(874,3088695),(889,1695815),(900,1121528814205984944),(901,139104396075234),(905,3514721),(914,132506990280809),(922,2892119),(924,3416445),(929,132503769120943),(933,1135004421198839854),(951,16980467919),(952,13892903047),(956,136345952133148),(958,3449203),(968,14430101639),(988,1139544862318485692),(996,16644751449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 5 s2253810 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8408f82470f71 0x17401f812a81cf 0x1c2a01fc26b00ca 0x33202ec0a101ce) (w 0x9640608557005e 0x28600c81c280cb 0x3060cb83c70739 0x4fc1c883d104ad)) (q (w 0x12cc3628497009a 0x6b426084c502ce 0x30404d83b7014e 0x186c2b7854d04a2) (w 0x15bc1ce80f0809b 0x24604882188183 0x962066c3d10d7d 0x38c04e40e782c6))) (q (q (w 0xfdc02640e981ca 0x2f41a3404d81d2 0x2f62ba80d500ae 0x2cc00dc1670035) (w 0x1b1405e83610b02 0xcc15984c1098a 0xf141e881690f92 0x13420b810d0186)) (q (w 0xce07280e30032 0xeb401180a5006d 0x1b404c800f00be 0xf4433886bd00fe) (w 0xb340b4804f00a6 0x19e4284808100f2 0x184409385b70cda 0xe423e80930892)))) (q (q (q (w 0x3e0a380890a36 0x19c05285470105 0xf1c0b4808500ae 0x3c1e2809f0ce2) (w 0x49c2ca85570af2 0x13ec01c847d0c22 0x19d432481470112 0x39407180330172)) (q (w 0x340328648801f 0x39400780e10066 0x187c0a78616801b 0x592007c56f0a9a) (w 0x96c1c940238de6 0xce049809b0e26 0xd1a00bc1e1002d 0x1a540b38057007e))) (q (q (w 0x2c00b81770afa 0x12cc35c86c5000a 0x1304262844f08fa 0x5a43e482b3099a) (w 0x3c019800580e6 0x3407280e30032 0x1b0c00280be8017 0x2c329861b0abe)) (q (w 0x34072801901c6 0x394035810d0426 0x18b40304005801a 0x1f240f080148017) (w 0x2c133807302d2 0x19c428486790af2 0x1f22005c6750d7a 0x2c02a807f00e6))))) (q (q (q (q (w 0x142433c86750ce2 0x34002821300d6 0x1ee40d580aa800b 0x2e385809f0042) (w 0x1418f834909b2 0x1c404887c8801b 0xea007c13d0182 0x2c40be80230e6a)) (q (w 0x15c068401580e2 0x674077817d0352 0x5a43e4801500e2 0x56006800f00e6) (w 0x188430f83a901d9 0xcd43c8807a802f 0x63c04f8021844a 0xdac1c940338032))) (q (q (w 0x2b42cb40378d7e 0x56c0b7803700a2 0x5400680170066 0xb842598164802f) (w 0x59c0b883050982 0x18842b7861f0c2e 0x106405180448067 0x15c1b682590e96)) (q (w 0x642c386970d56 0xdb400e403786e6 0x150c2b3857d0326 0x111422984170046) (w 0x1ce426084b3099a 0xcc1b980490986 0x1cc0b487c9006e 0x140068015002e)))) (q (q (q (w 0xcdc3928304803b 0x165c2be813702ce 0x1ce4362806306d6 0x130c262811b0966) (w 0x5bc04b82590982 0xcc00e80fd02b6 0x5c03981690f92 0x560068005002a)) (q (w 0x8e40f280110831 0x5e1e380118b7e 0x7604f8015000a 0x6ba011c3c70029) (w 0x6ba015c0710056 0x122438980490026 0x62c08180c70302 0x46c00f808f0e86))) (q (q (w 0x3f40df8259024e 0x7401181690056 0x54053800d000a 0x1f2006c0150426) (w 0x4e18f834909b2 0x7dc17a85330b7d 0x3400981c70472 0x49c13e4015800a)) (q (w 0x4cc07684c107ee 0x91c15e87b9074e 0x1ac01883030e16 0x7600a8005001a) (w 0x1aac32c80570035 0x72c2ce401b8b0e 0x7c0c98182803f 0x131422286c50036)))))) (q (q (q (q (q (w 0x5a43e48097099a 0x684007812707a2 0x1ac00e813d002a 0x3600683c5001a) (w 0xc42b780430c3d 0x46c081400f800a 0x21c06b80e7002b 0x46c022401b840e)) (q (w 0x6c007401d8032 0x3410380050012 0x62408d82f88037 0x34004801b003f) (w 0xa200dc005010e 0x15bc30f800f00ae 0x3e0028031001a 0x5cc02c803d0ac5))) (q (q (w 0x11ac04d80cf006a 0x2dc03840238072 0x1f2400a8189001e 0x6c039816901ae) (w 0x3400480870062 0x7412c400f800a 0x188405a823b0176 0x6e0fa808b0866)) (q (w 0x1a406981ef0639 0xffc1f5401d8236 0xafc01180c50736 0x4b4067808b0efa) (w 0x96409680cb024e 0x6c09381f5003a 0x9608d80248067 0x6540628109077d)))) (q (q (q (w 0x4b406580cf0422 0x49c019802504b2 0x11ac00280090036 0x7d404584330072) (w 0x2ba00dc00d001e 0x4da012c621073a 0xfac3bc80d3041e 0x11ac10880230212)) (q (w 0x9404485290072 0x2bc34b402383ea 0x7412c80230d7e 0x3c0fa80050012) (w 0x6e00d8213001a 0x5400e87710119 0x6c0c4811b0832 0x340048005001e))) (q (q (w 0x24c3898132801f 0xc4006800f0282 0x15c0b4401b800a 0x9240c8802900e6) (w 0x14018801b040e 0x90c05a401b801a 0x76310854d0c1a 0x31c067801504b1)) (q (w 0x1cc01581688047 0x7d400e80230082 0x1400781410036 0x1f22007c00d0012) (w 0x6e16e8071019a 0x7c002800f0062 0x14043800d0012 0x3c06c801a803b))))) (q (q (q (q (w 0x6e00783c5001a 0x1064037818700d1 0x46c06c801d002a 0x34004801b0312) (w 0x9a00ac00f000a 0xe4c034841d01aa 0x71419b8490803f 0x10ec2c8801f0e12)) (q (w 0x62408d801502ea 0x36400e801b06ce 0x140068009001e 0xc316800a8013) (w 0x1dc01087c88017 0x3633c867b013e 0x37400082e30151 0x3403981690f92))) (q (q (w 0x24c01c84bb08fa 0x19e402a86710af2 0x27c0108010801b 0xb8425d80dc801f) (w 0x5a4000802d08f6 0x106404a800f00e6 0x1424006836d04b2 0x633885790cf2)) (q (w 0x4109809f002d 0x600580030032 0xea416680db00e9 0x78406e400d824e) (w 0x1424006807302d2 0x19ec33885790cf2 0x11f404984bb0c92 0x1df4044851b0072)))) (q (q (q (w 0x184400082770116 0xcd2006c00b00aa 0x27c0938181018e 0xe4222800d0426) (w 0x19ec0c9800104ee 0xc308800b00aa 0x37c04040018b2a 0x19e40b48649000e)) (q (w 0xfdc01883d10026 0x1844001806b024e 0x68c36a82148007 0x19e428483d102d2) (w 0xc33d83c500d6 0x1400485790002 0x70c12c40018032 0x1605082588007))) (q (q (w 0x43c24982ad00b5 0x1334235836f005e 0x1e121829d0566 0x1c300810b00b9) (w 0x17b414e82b30982 0x90c002836f0ada 0x17c42a5876f0be6 0x1e00c80010bee)) (q (w 0x1c30280a70139 0x1dbc2f9836f0486 0x17fc2a585f7000a 0x11a002c0010032) (w 0xb3c27b836d0096 0xc1d8845f00e2 0x181c0c981390bee 0x15b4002858d0bda))))))) (q (q (w 0x1600080190bfe 0x15b42a580c90bed 0x141fc80890982 0x1e00c80010bda) (w 0x400383690005 0x50032 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 5 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h59 h79 h80 h95 h96 h101 h105 h109 h119 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u75 := (R u80 (R u79 (R u77 Z751 77) 79) 80)
  have u71 := (R u80 (R u79 (R u77 Z752 77) 79) 80)
  have good : Claims4 f s2253810 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1826 98),(R Z3198 u46 46),Z4046⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2191 u59 59),Z3589,Z4145⟩,⟨(R (R Z1177 u95 95) u119 119),Z2653,Z3829,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1469,Z2898,(R Z3936 u76 76),Z1469⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1944 98),(R u63 Z3246 63),(R Z4064 u93 93)⟩,⟨Z948,(R (R Z2272 u76 76) u112 112),Z3654,Z4162⟩,⟨Z1235,Z2704,Z3861,Z1235⟩,⟨(R u63 Z1568 63),(R u123 Z2940 123),Z3982,(R u63 Z1568 63)⟩⟩,⟨⟨(R u1 Z420 1),Z2019,Z3335,Z4100⟩,⟨(R u82 Z1000 82),Z2511,Z3758,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2768,Z3886,(R u82 Z1316 82)⟩,⟨(R u34 Z1720 34),Z3015,Z4008,(R u34 Z1720 34)⟩⟩,⟨⟨Z575,Z2068,Z3525,Z4118⟩,⟨(R u18 Z1087 18),Z2600,Z3794,(R u18 Z1087 18)⟩,⟨Z1398,(R u63 Z2814 63),(R Z3915 u72 72),Z1398⟩,⟨Z1763,(R Z3094 u59 59),Z4028,Z1763⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1837 98),(R u110 Z3220 110),(R Z4051 u93 93)⟩,⟨(R u82 Z907 82),(R (R (R Z2218 u75 75) u105 105) u111 111),Z3595,Z4150⟩,⟨Z1182,Z2664,Z3833,Z1182⟩,⟨(R Z1473 u13 13),(R (R Z2909 u119 119) u128 128),(R Z3942 u78 78),(R Z1473 u13 13)⟩⟩,⟨⟨Z303,Z1969,(R u63 Z3267 63),Z4082⟩,⟨Z961,(R (R u110 (R Z2381 u78 78) 110) u112 112),Z3684,Z4166⟩,⟨Z1256,Z2722,Z3873,Z1256⟩,⟨(R u96 (R u80 Z1644 80) 96),Z2966,(R Z3986 u93 93),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨Z471,Z2026,Z3397,(R Z4105 u112 112)⟩,⟨Z1025,Z2538,Z3762,Z1025⟩,⟨Z1341,Z2781,(R Z3900 u72 72),Z1341⟩,⟨(R u98 Z1732 98),(R u127 (R u123 Z3051 123) 127),Z4013,(R u98 Z1732 98)⟩⟩,⟨⟨(R Z591 u16 16),(R Z2089 u45 45),Z3542,Z4122⟩,⟨(R u82 Z1107 82),(R Z2619 u59 59),Z3801,(R u82 Z1107 82)⟩,⟨Z1410,(R u63 Z2821 63),(R Z3921 u76 76),Z1410⟩,⟨Z1777,(R u123 Z3106 123),Z4032,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1868,(R u63 Z3234 63),(R (R Z4056 u93 93) u112 112)⟩,⟨(R u82 Z914 82),Z2230,Z3620,Z4154⟩,⟨Z1198,Z2678,Z3841,Z1198⟩,⟨Z1508,Z2918,(R Z3949 u78 78),Z1508⟩⟩,⟨⟨Z354,Z1984,Z3317,Z4091⟩,⟨Z970,(R Z2456 u46 46),Z3706,Z970⟩,⟨(R (R Z1286 u73 73) u93 93),(R (R Z2748 u119 119) u125 125),Z3877,(R (R Z1286 u73 73) u93 93)⟩,⟨Z1659,Z2977,Z3994,Z1659⟩⟩,⟨⟨Z516,Z2031,Z3452,Z4109⟩,⟨Z1046,(R u34 (R u18 Z2560 18) 34),Z3773,Z1046⟩,⟨(R Z1363 u59 59),Z2788,(R Z3905 u72 72),(R Z1363 u59 59)⟩,⟨(R u98 Z1739 98),(R u127 (R u123 Z3061 123) 127),(R Z4018 u93 93),(R u98 Z1739 98)⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3560,(R Z4135 u112 112)⟩,⟨(R u82 Z1120 82),(R u123 Z2629 123),Z3813,(R u82 Z1120 82)⟩,⟨(R u96 Z1425 96),Z2829,(R Z3926 u76 76),(R u96 Z1425 96)⟩,⟨Z1782,(R u63 Z3126 63),Z4037,Z1782⟩⟩⟩,⟨⟨⟨Z158,(R u34 Z1912 34),(R u63 Z3239 63),(R Z4060 u93 93)⟩,⟨Z926,Z2236,Z3637,Z4158⟩,⟨(R u96 Z1213 96),Z2691,Z3854,(R u96 Z1213 96)⟩,⟨(R u96 Z1539 96),(R Z2933 u59 59),(R Z3957 u78 78),(R u96 Z1539 96)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z2010 u71 71) u101 101) u111 111) u119 119),Z3327,Z4095⟩,⟨(R u18 Z983 18),(R Z2460 u16 16),Z3721,(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),Z2755,Z3882,(R u18 Z1299 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2992,(R Z4000 u112 112),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z532,(R (R Z2061 u72 72) u112 112),Z3495,Z4113⟩,⟨Z1076,(R u98 (R u82 Z2586 82) 98),Z3787,Z1076⟩,⟨(R u123 Z1376 123),Z2804,(R Z3911 u72 72),(R u123 Z1376 123)⟩,⟨Z1746,Z3071,Z4023,Z1746⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z2179,Z3577,(R Z4139 u112 112)⟩,⟨Z1151,(R u123 Z2640 123),Z3825,Z1151⟩,⟨(R Z1444 u76 76),Z2882,(R (R Z3931 u76 76) u112 112),(R Z1444 u76 76)⟩,⟨Z1796,(R u63 Z3139 63),Z4042,Z1796⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1827 98),Z3199,Z4047⟩,⟨(R u82 Z901 82),(R Z2193 u59 59),Z3591,Z4146⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2654,Z3830,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R Z1470 u13 13),Z2901,(R Z3937 u76 76),(R Z1470 u13 13)⟩⟩,⟨⟨Z249,(R u110 (R u98 Z1948 98) 110),(R u63 (R Z3247 u59 59) 63),Z4079⟩,⟨Z949,(R (R Z2274 u76 76) u112 112),Z3670,Z4163⟩,⟨Z1236,Z2706,Z3863,Z1236⟩,⟨(R u63 Z1571 63),(R u123 Z2953 123),Z3983,(R u63 Z1571 63)⟩⟩,⟨⟨(R u1 Z421 1),Z2020,Z3337,Z4101⟩,⟨(R u82 Z1009 82),Z2513,Z3759,(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),Z2776,(R (R Z3895 u72 72) u76 76),(R u82 Z1319 82)⟩,⟨(R u34 Z1723 34),(R u127 (R u123 Z3045 123) 127),Z4009,(R u34 Z1723 34)⟩⟩,⟨⟨Z585,Z2074,Z3538,Z4119⟩,⟨(R u18 Z1089 18),Z2604,Z3795,(R u18 Z1089 18)⟩,⟨Z1402,(R u63 Z2815 63),(R Z3916 u72 72),Z1402⟩,⟨Z1764,(R Z3096 u59 59),Z4029,Z1764⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1840 98),(R u110 Z3223 110),(R Z4052 u93 93)⟩,⟨(R u82 Z909 82),Z2223,Z3596,Z4151⟩,⟨Z1185,Z2665,Z3835,Z1185⟩,⟨Z1500,(R (R Z2910 u119 119) u128 128),(R Z3943 u78 78),Z1500⟩⟩,⟨⟨Z304,Z1979,(R u63 Z3269 63),(R Z4085 u112 112)⟩,⟨Z962,(R u63 Z2388 63),Z3686,Z4167⟩,⟨Z1260,Z2724,Z3874,Z1260⟩,⟨(R u96 (R u80 Z1646 80) 96),Z2968,Z3991,(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨Z472,Z2027,Z3399,Z4106⟩,⟨Z1032,Z2539,Z3763,Z1032⟩,⟨Z1342,Z2782,(R Z3901 u72 72),Z1342⟩,⟨(R u98 Z1735 98),(R u127 (R u123 Z3055 123) 127),Z4014,(R u98 Z1735 98)⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R u34 Z2125 34),Z3543,Z4123⟩,⟨(R u82 Z1109 82),(R Z2620 u59 59),Z3803,(R u82 Z1109 82)⟩,⟨Z1414,(R u63 Z2823 63),(R Z3922 u76 76),Z1414⟩,⟨Z1778,(R u123 Z3107 123),Z4033,Z1778⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),(R Z1877 u45 45),(R u63 Z3235 63),(R Z4057 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2231,Z3632,Z4155⟩,⟨Z1201,Z2679,Z3847,Z1201⟩,⟨Z1510,Z2919,(R Z3950 u78 78),Z1510⟩⟩,⟨⟨Z359,(R (R (R Z2005 u101 101) u111 111) u119 119),Z3318,Z4092⟩,⟨(R u18 Z972 18),(R (R Z2457 u16 16) u46 46),Z3716,(R u18 Z972 18)⟩,⟨(R (R Z1287 u73 73) u93 93),(R (R (R Z2750 u101 101) u119 119) u125 125),Z3878,(R (R Z1287 u73 73) u93 93)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2978,Z3995,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z520,Z2040,Z3458,Z4110⟩,⟨Z1053,(R u34 (R u18 Z2561 18) 34),Z3774,Z1053⟩,⟨(R Z1364 u59 59),Z2793,(R Z3906 u72 72),(R Z1364 u59 59)⟩,⟨(R u98 Z1740 98),(R u127 (R u123 Z3062 123) 127),Z4020,(R u98 Z1740 98)⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z2171,Z3572,(R Z4136 u112 112)⟩,⟨Z1126,Z2630,Z3816,Z1126⟩,⟨(R u96 Z1427 96),Z2859,(R Z3927 u76 76),(R u96 Z1427 96)⟩,⟨Z1789,(R u63 Z3128 63),Z4038,Z1789⟩⟩⟩,⟨⟨⟨Z159,(R u34 Z1917 34),(R u63 Z3240 63),(R Z4061 u93 93)⟩,⟨Z934,Z2241,Z3639,Z4159⟩,⟨(R u96 Z1217 96),Z2693,Z3858,(R u96 Z1217 96)⟩,⟨(R u96 Z1541 96),(R Z2934 u59 59),(R Z3958 u78 78),(R u96 Z1541 96)⟩⟩,⟨⟨(R Z378 u16 16),Z2011,Z3328,Z4096⟩,⟨(R u18 Z985 18),(R (R Z2461 u16 16) u46 46),Z3722,(R u18 Z985 18)⟩,⟨(R u18 Z1303 18),Z2756,Z3883,(R u18 Z1303 18)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2998,Z4004,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z567,(R (R Z2062 u72 72) u112 112),Z3496,(R Z4115 u112 112)⟩,⟨(R u18 Z1081 18),(R u98 (R u82 Z2587 82) 98),Z3789,(R u18 Z1081 18)⟩,⟨(R (R Z1388 u75 75) u95 95),Z2805,(R Z3912 u72 72),(R (R Z1388 u75 75) u95 95)⟩,⟨Z1751,Z3085,(R Z4025 u112 112),Z1751⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z2181,Z3578,(R Z4140 u112 112)⟩,⟨Z1153,(R Z2643 u119 119),Z3826,Z1153⟩,⟨Z1452,Z2883,(R Z3933 u76 76),Z1452⟩,⟨Z1799,Z3177,Z4043,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1828 98),(R Z3200 u46 46),Z4048⟩,⟨(R u82 Z903 82),(R Z2195 u59 59),Z3593,Z4148⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2656,Z3831,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R Z1471 u13 13),(R (R Z2906 u119 119) u128 128),(R Z3938 u76 76),(R Z1471 u13 13)⟩⟩,⟨⟨Z261,Z1958,(R u63 Z3265 63),Z4080⟩,⟨Z951,(R u110 (R u109 Z2361 109) 110),Z3680,Z4164⟩,⟨Z1247,Z2707,Z3866,Z1247⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z2963 u105 105) u125 125),Z3984,(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨(R u1 Z426 1),Z2021,Z3339,Z4102⟩,⟨(R u82 Z1011 82),Z2525,Z3760,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z2778,(R (R Z3896 u72 72) u78 78),(R u82 Z1323 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3049 123) 127),Z4010,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z588 u16 16),Z2080,Z3539,Z4120⟩,⟨(R u18 Z1094 18),(R Z2615 u59 59),Z3799,(R u18 Z1094 18)⟩,⟨Z1403,(R u63 Z2817 63),(R Z3917 u72 72),Z1403⟩,⟨Z1765,(R u123 Z3099 123),Z4030,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1850,(R (R Z3225 u125 125) u128 128),(R Z4053 u93 93)⟩,⟨(R u82 Z910 82),Z2226,Z3606,Z4152⟩,⟨Z1189,Z2670,Z3837,Z1189⟩,⟨Z1506,(R Z2911 u128 128),(R Z3944 u78 78),Z1506⟩⟩,⟨⟨Z307,Z1982,(R u63 Z3270 63),(R Z4086 u112 112)⟩,⟨Z964,(R u63 Z2390 63),Z3703,Z964⟩,⟨(R (R Z1282 u73 73) u93 93),Z2726,Z3875,(R (R Z1282 u73 73) u93 93)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z2969,Z3992,(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨(R (R (R (R Z507 u66 66) u73 73) u76 76) u78 78),Z2028,Z3432,Z4107⟩,⟨Z1037,(R u34 (R u18 Z2551 18) 34),Z3764,Z1037⟩,⟨Z1344,Z2783,(R (R Z3902 u72 72) u93 93),Z1344⟩,⟨(R u98 Z1736 98),(R u127 (R u123 Z3056 123) 127),Z4016,(R u98 Z1736 98)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R u110 (R u98 Z2154 98) 110),Z3553,(R Z4133 u112 112)⟩,⟨(R u82 Z1113 82),Z2623,Z3806,(R u82 Z1113 82)⟩,⟨(R Z1420 u32 32),(R u63 Z2824 63),(R Z3923 u76 76),(R Z1420 u32 32)⟩,⟨Z1779,(R Z3123 u128 128),(R Z4034 u93 93),Z1779⟩⟩⟩,⟨⟨⟨Z141,(R u34 Z1906 34),(R u63 Z3236 63),(R Z4058 u93 93)⟩,⟨Z917,Z2233,Z3633,Z4156⟩,⟨(R u96 Z1210 96),Z2680,Z3848,(R u96 Z1210 96)⟩,⟨Z1519,Z2920,(R (R Z3952 u78 78) u112 112),Z1519⟩⟩,⟨⟨Z363,(R (R (R (R Z2008 u71 71) u101 101) u111 111) u119 119),Z3319,Z4093⟩,⟨(R u18 Z974 18),(R (R Z2458 u16 16) u46 46),Z3718,(R u18 Z974 18)⟩,⟨Z1288,(R (R (R Z2752 u101 101) u119 119) u125 125),Z3880,Z1288⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2990,Z3996,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z521,Z2043,Z3488,Z4111⟩,⟨(R (R Z1070 u69 69) u93 93),(R u98 (R u82 Z2577 82) 98),Z3784,(R (R Z1070 u69 69) u93 93)⟩,⟨(R Z1366 u59 59),Z2794,(R Z3907 u72 72),(R Z1366 u59 59)⟩,⟨(R u98 Z1742 98),(R u127 (R u123 Z3063 123) 127),Z4021,(R u98 Z1742 98)⟩⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z2174,Z3574,(R Z4137 u112 112)⟩,⟨Z1129,(R u123 Z2634 123),Z3817,Z1129⟩,⟨(R u96 Z1433 96),Z2880,(R Z3928 u76 76),(R u96 Z1433 96)⟩,⟨Z1790,(R u63 Z3135 63),Z4039,Z1790⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u110 (R u98 Z1942 98) 110),(R u63 Z3244 63),(R Z4062 u93 93)⟩,⟨Z935,Z2242,Z3641,Z4160⟩,⟨(R u96 Z1223 96),Z2697,Z3859,(R u96 Z1223 96)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z2935 u59 59),(R Z3959 u78 78),(R (R Z1551 u78 78) u93 93)⟩⟩,⟨⟨(R Z379 u16 16),Z2013,Z3331,Z4098⟩,⟨(R u82 Z997 82),Z2488,Z3724,(R u82 Z997 82)⟩,⟨(R u18 Z1305 18),Z2757,Z3884,(R u18 Z1305 18)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3004,Z4005,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z568,(R (R Z2063 u72 72) u112 112),Z3498,Z4116⟩,⟨(R u18 Z1082 18),Z2594,Z3791,(R u18 Z1082 18)⟩,⟨Z1394,(R u63 Z2808 63),(R Z3913 u72 72),Z1394⟩,⟨Z1752,(R Z3092 u59 59),Z4026,Z1752⟩⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z2183,Z3579,Z4142⟩,⟨Z1154,Z2647,Z3827,Z1154⟩,⟨Z1454,Z2884,(R Z3934 u76 76),Z1454⟩,⟨(R u34 Z1802 34),Z3182,Z4044,(R u34 Z1802 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u98 Z1836 98),(R Z3201 u46 46),Z4049⟩,⟨(R u82 Z906 82),(R Z2196 u59 59),Z3594,Z4149⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2657,Z3832,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R Z1472 u13 13),(R (R Z2907 u119 119) u128 128),(R Z3939 u76 76),(R Z1472 u13 13)⟩⟩,⟨⟨Z262,Z1964,(R u63 Z3266 63),Z4081⟩,⟨Z960,(R u110 (R u109 Z2363 109) 110),Z3682,Z4165⟩,⟨Z1248,Z2721,Z3868,Z1248⟩,⟨(R u96 Z1643 96),Z2965,(R Z3985 u93 93),(R u96 Z1643 96)⟩⟩,⟨⟨Z460,Z2025,Z3341,Z4103⟩,⟨Z1023,Z2537,Z3761,Z1023⟩,⟨Z1337,Z2779,(R Z3899 u72 72),Z1337⟩,⟨(R u98 Z1731 98),(R u127 (R u123 Z3050 123) 127),Z4012,(R u98 Z1731 98)⟩⟩,⟨⟨(R Z590 u16 16),(R Z2086 u45 45),Z3540,Z4121⟩,⟨(R u82 Z1103 82),(R Z2616 u59 59),Z3800,(R u82 Z1103 82)⟩,⟨Z1404,(R u63 Z2820 63),(R (R Z3918 u76 76) u78 78),Z1404⟩,⟨Z1768,(R u123 Z3101 123),Z4031,Z1768⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1855,(R u63 Z3232 63),(R Z4054 u93 93)⟩,⟨(R u82 Z912 82),Z2229,Z3613,Z4153⟩,⟨Z1192,Z2673,Z3840,Z1192⟩,⟨Z1507,Z2912,(R (R Z3945 u78 78) u93 93),Z1507⟩⟩,⟨⟨Z310,Z1983,(R u63 Z3272 63),Z4090⟩,⟨Z967,(R u63 Z2399 63),Z3704,Z967⟩,⟨(R Z1283 u93 93),(R (R (R Z2747 u101 101) u119 119) u125 125),Z3876,(R Z1283 u93 93)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2971,Z3993,(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨Z515,Z2030,Z3439,Z4108⟩,⟨Z1038,(R u34 (R u18 Z2557 18) 34),Z3771,Z1038⟩,⟨Z1358,Z2787,(R Z3904 u72 72),Z1358⟩,⟨(R u98 Z1737 98),(R u127 (R u123 Z3057 123) 127),Z4017,(R u98 Z1737 98)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R u110 (R u98 Z2160 98) 110),Z3559,(R Z4134 u112 112)⟩,⟨(R u82 Z1115 82),(R u123 Z2628 123),Z3810,(R u82 Z1115 82)⟩,⟨(R u96 Z1421 96),(R u63 Z2826 63),(R (R Z3924 u76 76) u93 93),(R u96 Z1421 96)⟩,⟨Z1781,(R u63 Z3125 63),Z4036,Z1781⟩⟩⟩,⟨⟨⟨Z146,(R u34 Z1911 34),(R u63 Z3238 63),(R Z4059 u93 93)⟩,⟨Z922,Z2235,Z3635,Z4157⟩,⟨Z1212,Z2681,Z3849,Z1212⟩,⟨Z1520,Z2922,(R Z3955 u78 78),Z1520⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3325,Z4094⟩,⟨(R u18 Z981 18),(R (R Z2459 u16 16) u46 46),Z3719,(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),Z2753,Z3881,(R u18 Z1297 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2991,(R Z3999 u112 112),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z522,(R (R Z2059 u72 72) u112 112),Z3493,Z4112⟩,⟨(R (R Z1074 u69 69) u93 93),(R u98 (R u82 Z2583 82) 98),Z3786,(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z1367 u59 59),Z2802,(R (R Z3909 u72 72) u112 112),(R Z1367 u59 59)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u123 Z3068 123),Z4022,(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z2177,Z3575,(R Z4138 u112 112)⟩,⟨Z1135,Z2636,Z3823,Z1135⟩,⟨(R u96 Z1438 96),Z2881,(R Z3929 u76 76),(R u96 Z1438 96)⟩,⟨Z1791,(R u63 Z3137 63),(R Z4041 u112 112),Z1791⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 Z1943 98),(R u63 Z3245 63),(R Z4063 u93 93)⟩,⟨Z938,Z2257,Z3642,Z4161⟩,⟨(R u96 Z1226 96),Z2700,Z3860,(R u96 Z1226 96)⟩,⟨(R u63 Z1566 63),(R Z2938 u59 59),Z3981,(R u63 Z1566 63)⟩⟩,⟨⟨(R u1 Z415 1),Z2016,Z3333,Z4099⟩,⟨(R u82 Z998 82),Z2499,Z3756,(R u82 Z998 82)⟩,⟨(R u18 Z1306 18),Z2767,Z3885,(R u18 Z1306 18)⟩,⟨(R u34 Z1719 34),Z3012,Z4006,(R u34 Z1719 34)⟩⟩,⟨⟨Z574,Z2067,Z3500,Z4117⟩,⟨(R u18 Z1083 18),Z2598,Z3792,(R u18 Z1083 18)⟩,⟨Z1397,(R u63 Z2811 63),(R Z3914 u72 72),Z1397⟩,⟨Z1754,(R Z3093 u59 59),Z4027,Z1754⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z2185,Z3585,Z4144⟩,⟨Z1155,Z2652,Z3828,Z1155⟩,⟨Z1465,Z2897,(R Z3935 u76 76),Z1465⟩,⟨Z1824,Z3195,Z4045,Z1824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=5) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 5 217 checked1 prog2 ready2)
