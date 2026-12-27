import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2514915 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 10805829777) (lf 129207314784459) (lf 3547567)) (node (lf 43433863553039) (lf 1053944578930204810) (lf 1744981) (lf 3375485)) (node (lf 47830836387863) (lf 12148170901) (lf 121510733389981) (lf 126458467762266)) (node (lf 102814874558611) (lf 103916399599773) (lf 24831082546) (lf 102814874558611))) (node (node (lf 11208417415) (lf 100617059377319) (lf 14027432139) (lf 3359063)) (node (lf 113811198697611) (lf 26941189349391) (lf 52232641372183) (lf 119856431841296)) (node (lf 100615985488019) (lf 101167352135846) (lf 1612345848116297766) (lf 100615985488019)) (node (lf 8043618171440365453450) (lf 1515697) (lf 3187075) (lf 8043618171440365453450))) (node (node (lf 1812062219) (lf 7046766601) (lf 12322848423588720623686) (lf 3408231)) (node (lf 97316510998665) (lf 3288719405) (lf 48934106603545) (lf 1277980)) (node (lf 101715094462613) (lf 12416639129) (lf 128108608430249) (lf 101715094462613)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 3473689) (lf 8117414157133615939732))) (node (node (lf 15944059559947) (lf 58827831894059) (lf 114912791199944) (lf 3482023)) (node (lf 12013723795) (lf 3959873587) (lf 121510733439179) (lf 119858981978166)) (node (lf 17044376608787) (lf 103366643826858) (lf 1062978719843958954) (lf 17044376608787)) (node (lf 87421577519247) (lf 13490512009) (lf 3522863) (lf 87421577519247)))) (node (node (node (lf 9799024774) (lf 10805780625) (lf 120410416439435) (lf 3342661)) (node (lf 43432789794823) (lf 7315234829) (lf 14564368595) (lf 3539325)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 6376087631) (lf 128658296356966)) (node (lf 120409073885339) (lf 4228341815) (lf 7047159865) (lf 120409073885339))) (node (node (lf 1122313) (lf 127005875314855) (lf 14832771277) (lf 3490135)) (node (lf 113811198828687) (lf 11142112670088899641358) (lf 12617996332616565440534) (lf 86871619387416)) (node (lf 118208171532423) (lf 1515577) (lf 127558852821190) (lf 118208171532423)) (node (lf 33537051025429) (lf 178126521466952) (lf 3293443) (lf 33537051025429))) (node (node (lf 9597722763) (lf 15637749927) (lf 113813078204559) (lf 3539303)) (node (lf 7674638256168252850316) (lf 11879702701) (lf 5973385241) (lf 102265185058846)) (node (lf 119309428007063) (lf 833265998702641304) (lf 59930565173323) (lf 119309428007063)) (node (lf 1302559) (lf 118211393151111) (lf 3178789) (lf 1302559))) (node (node (lf 112710479093899) (lf 102816082665643) (lf 1728595) (lf 3391859)) (node (lf 14161436819) (lf 102816619602099) (lf 990912328639266970) (lf 113262180548666)) (node (lf 32437539397643) (lf 102816283967642) (lf 7315742797) (lf 32437539397643)) (node (lf 87971601760398) (lf 15638143177) (lf 3408183) (lf 87971601760398)))) (node (node (node (lf 4764852231) (lf 1482925) (lf 981897982156300426) (lf 3490121)) (node (lf 113809185431691) (lf 15906218155) (lf 16443449557) (lf 3441023)) (node (lf 100615582834835) (lf 11437260579666835947558) (lf 6375989279) (lf 100615582834835)) (node (lf 120407194820747) (lf 4228309023) (lf 206715166064696) (lf 120407194820747))) (node (node (lf 110511187370119) (lf 127005875298439) (lf 14832738445) (lf 3490139)) (node (lf 7600842271574581174410) (lf 97318524477583) (lf 118211661586583) (lf 119856968712216)) (node (lf 7896026202252887867526) (lf 3825655849) (lf 127558852591782) (lf 7896026202252887867526)) (node (lf 103914386186389) (lf 14228750536) (lf 3449251) (lf 103914386186389))) (node (node (lf 10403045515) (lf 12416524425) (lf 114363102445710) (lf 3457387)) (node (lf 5570224147) (lf 11879686289) (lf 119311240331416) (lf 1294366)) (node (lf 119309428007061) (lf 32439015923739) (lf 1630362445917470762) (lf 119309428007061)) (node (lf 86440483642843358226989070) (lf 1035941177416278150) (lf 3211559) (lf 86440483642843358226989070))) (node (node (lf 918828891648401546) (lf 129205167038635) (lf 5839151123) (lf 3252619)) (node (lf 117108525703317) (lf 100067639189650) (lf 1810525) (lf 128655343566906)) (node (lf 50029859659795) (lf 4094124077) (lf 130307900154029) (lf 50029859659795)) (node (lf 18144022470673) (lf 1663051) (lf 3211577) (lf 18144022470673)))) (node (node (node (lf 13355786375) (lf 56628540153895) (lf 5436448843) (lf 3440975)) (node (lf 113810124972175) (lf 15906349229) (lf 1761367) (lf 86871082516496)) (node (lf 118208171548823) (lf 101717107957927) (lf 1884387) (lf 118208171548823)) (node (lf 6862900449933387776138) (lf 12685025441) (lf 208914457788476) (lf 6862900449933387776138))) (node (node (lf 900812294115631238) (lf 1035927981531652230) (lf 52232104534087) (lf 3162467)) (node (lf 82209907356971112272592904) (lf 96768768688270) (lf 118761685827734) (lf 100066027552796)) (node (lf 31337759301641) (lf 11511025036863824265240) (lf 7047274569) (lf 31337759301641)) (node (lf 121506572181645) (lf 47834057990151) (lf 3383707) (lf 121506572181645))) (node (node (lf 13624369291) (lf 1400875) (lf 5436465225) (lf 3375473)) (node (lf 10403094675) (lf 32439284441139) (lf 12765570287955625001034) (lf 1425454)) (node (lf 7969822190145161576596) (lf 11584834533905444192282) (lf 129207851638955) (lf 7969822190145161576596)) (node (lf 86441664369572064459407374) (lf 99135754527527676485877768) (lf 3408175) (lf 86441664369572064459407374))) (node (node (lf 17043571204103) (lf 129205167022219) (lf 981902380739747986) (lf 3449251)) (node (lf 1237015) (lf 4094107701) (lf 6241820701) (lf 128656685744206)) (node (lf 87421711769747) (lf 12685107381) (lf 202317388120112) (lf 87421711769747)) (node (lf 88521357631633) (lf 12175328513094859710474) (lf 3473723) (lf 88521357631633))))) (node (node (node (node (lf 1138823) (lf 88521223381137) (lf 120410282221707) (lf 3178821)) (node (lf 25840603750411) (lf 1417261) (lf 5973385299) (lf 3391869)) (node (lf 30238247673863) (lf 12685090997) (lf 121510666338508) (lf 128657491050586)) (node (lf 120407060603027) (lf 12685058205) (lf 24830951474) (lf 120407060603027))) (node (node (lf 13355901063) (lf 96218610196615) (lf 14832738507) (lf 3408215)) (node (lf 96217938911367) (lf 25841409253391) (lf 12617996333166656897094) (lf 1179664)) (node (lf 118208171532435) (lf 101167352135830) (lf 1612345848116068390) (lf 118208171532435)) (node (lf 8043618172539877081226) (lf 1515681) (lf 3195139) (lf 8043618172539877081226))) (node (node (lf 2885804043) (lf 11879653543) (lf 12322848423588720623630) (lf 3424615)) (node (lf 114910844559497) (lf 3288719401) (lf 5973401673) (lf 128653330300956)) (node (lf 119307280507029) (lf 101717107875993) (lf 15638249672) (lf 119307280507029)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 3408159) (lf 8117414157133615939724))) (node (node (lf 42333143965709) (lf 58827026554891) (lf 114912791199888) (lf 3506545)) (node (lf 14161207443) (lf 3691405331) (lf 121510733439131) (lf 1490998)) (node (lf 17044376608779) (lf 103366643826842) (lf 129207784521898) (lf 17044376608779)) (node (lf 720663361889681550) (lf 14564335817) (lf 3277107) (lf 720663361889681550)))) (node (node (node (lf 1105927) (lf 160532187676712) (lf 129206509461643) (lf 3162439)) (node (lf 43433863667727) (lf 11879686315) (lf 14832804051) (lf 3359103)) (node (lf 30238650327047) (lf 1499191) (lf 6376087583) (lf 30238650327047)) (node (lf 102815008776339) (lf 4228341807) (lf 25233784920) (lf 102815008776339))) (node (node (lf 13745036271623) (lf 100617059360903) (lf 15906513101) (lf 3359067)) (node (lf 6420178585566483398790) (lf 11142112669538808283150) (lf 119311441748167) (lf 100065759117336)) (node (lf 118209782210711) (lf 31339772813337) (lf 127558852821158) (lf 118209782210711)) (node (lf 51131384569883) (lf 1679561) (lf 3326211) (lf 51131384569883))) (node (node (lf 10403029131) (lf 12416589993) (lf 114363102478534) (lf 3359083)) (node (lf 7674638256168252850312) (lf 11879702697) (lf 5973286937) (lf 113260301500446)) (node (lf 119307817394325) (lf 1531963) (lf 59930565173291) (lf 119307817394325)) (node (lf 18144022454287) (lf 127007486173319) (lf 3195173) (lf 18144022454287))) (node (node (lf 95118293082253) (lf 96218878664843) (lf 5839167571) (lf 3424627)) (node (lf 1220629) (lf 100617462112403) (lf 120960977617050) (lf 119859250413626)) (node (lf 50029725442059) (lf 1548349) (lf 7315742765) (lf 50029725442059)) (node (lf 87421510402190) (lf 14564270217) (lf 3424567) (lf 87421510402190)))) (node (node (node (lf 9597689991) (lf 12081004712) (lf 1053955576194228362) (lf 3162443)) (node (lf 87420906365063) (lf 12685025453) (lf 14564368533) (lf 3473791)) (node (lf 118207768879251) (lf 11437260579666835947542) (lf 1859683) (lf 118207768879251)) (node (lf 120409073901723) (lf 4228243487) (lf 25502253148) (lf 120409073901723))) (node (node (lf 92919001391241) (lf 819750800968704134) (lf 15906480269) (lf 3244381)) (node (lf 7600842271574581174406) (lf 96218744414351) (lf 118761685926086) (lf 1245208)) (node (lf 7896026205551422750854) (lf 3825655833) (lf 127008761233574) (lf 7896026205551422750854)) (node (lf 121506572230805) (lf 1630279) (lf 3482023) (lf 121506572230805))) (node (node (lf 11476787339) (lf 15637881001) (lf 113813011087502) (lf 3506539)) (node (lf 5570256915) (lf 11879653521) (lf 1794139) (lf 126454441230366)) (node (lf 119309428007049) (lf 11584834534455804051498) (lf 1630362445917274154) (lf 119309428007049)) (node (lf 86441664369572614550798358) (lf 1035945575462789254) (lf 3244331) (lf 86441664369572614550798358))) (node (node (lf 918828892453707914) (lf 102816082649227) (lf 12470404365078758055954) (lf 3375481)) (node (lf 117110136316053) (lf 102266662445202) (lf 6241869909) (lf 119860592590926)) (node (lf 32437673615371) (lf 4094124061) (lf 15906717868) (lf 32437673615371)) (node (lf 18144022437905) (lf 58829979639883) (lf 3359035) (lf 18144022437905)))) (node (node (node (lf 10134610055) (lf 30239724199943) (lf 6241755211) (lf 3457359)) (node (lf 113811198713999) (lf 15906218125) (lf 52232775721043) (lf 100065222246416)) (node (lf 100615582834823) (lf 101717107957911) (lf 1917155) (lf 100615582834823)) (node (lf 8043492070650799079562) (lf 1548465) (lf 778303) (lf 8043492070650799079562))) (node (node (lf 900812294652502150) (lf 1384489) (lf 43435743043599) (lf 3309923)) (node (lf 82209907429028706310520840) (lf 96768768655502) (lf 118211594469526) (lf 102265050841116)) (node (lf 48932092846089) (lf 12416639157) (lf 7047274537) (lf 48932092846089)) (node (lf 121508719730837) (lf 12027664488512367419398) (lf 3375377) (lf 121508719730837))) (node (node (lf 13624500363) (lf 32438747504683) (lf 5436465169) (lf 3408241)) (node (lf 12013707411) (lf 3691421747) (lf 12765570287955625000986) (lf 102266795671606)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 129758144512202) (lf 7969822190145161576584)) (node (lf 88521357615255) (lf 14027399367) (lf 3440943) (lf 88521357615255))) (node (node (lf 43431850270727) (lf 837765199746654346) (lf 117661972979858) (lf 3473785)) (node (lf 17044108140563) (lf 11363464596172608782356) (lf 6241755165) (lf 1753174)) (node (lf 87421711769739) (lf 12685107373) (lf 202317387923504) (lf 87421711769739)) (node (lf 10805829789) (lf 120410416455883) (lf 3506491) (lf 10805829789))))) (node (node (node (node (lf 1204359) (lf 10805813401) (lf 129206375243915) (lf 3227973)) (node (lf 43432789794827) (lf 4094009387) (lf 6241820755) (lf 3416479)) (node (lf 47832447000599) (lf 12416622741) (lf 121510263619740) (lf 1884262)) (node (lf 102814874558603) (lf 12684992669) (lf 203416228479026) (lf 102814874558603))) (node (node (lf 13356032135) (lf 127005338443943) (lf 15906480331) (lf 3424599)) (node (lf 113810124955783) (lf 11142112670088899674150) (lf 12617996333166656897046) (lf 126453501706256)) (node (lf 118209782145171) (lf 101167352037526) (lf 1612345298024710182) (lf 118209782145171)) (node (lf 33537319477275) (lf 1450145) (lf 3227907) (lf 33537319477275))) (node (node (lf 5033287691) (lf 12416524455) (lf 12322848423588720590862) (lf 3457383)) (node (lf 6493974569610265067656) (lf 3288719377) (lf 48934106505241) (lf 95668115193886)) (node (lf 101715094462601) (lf 12416622745) (lf 15638003880) (lf 101715094462601)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 3490079) (lf 8117414155484147122316))) (node (node (lf 86321394720907) (lf 10994520702001000833034) (lf 114912791167120) (lf 3539313)) (node (lf 12013756563) (lf 3959840787) (lf 120410684874907) (lf 126456051843126)) (node (lf 32437673631771) (lf 103366643761306) (lf 1941613) (lf 32437673631771)) (node (lf 87971601793174) (lf 15638077641) (lf 3424565) (lf 87971601793174)))) (node (node (node (lf 1543626759) (lf 1417385) (lf 129207314768011) (lf 3211591)) (node (lf 87420906365067) (lf 12684992683) (lf 14295916693) (lf 3383707)) (node (lf 47832447049751) (lf 31339772796951) (lf 6376054863) (lf 47832447049751)) (node (lf 120407194820755) (lf 4228341791) (lf 25233784888) (lf 120407194820755))) (node (node (lf 84122371432583) (lf 127005875364007) (lf 14027432077) (lf 3391835)) (node (lf 7600770206283894702214) (lf 97318524510375) (lf 119311441748119) (lf 113259898847256)) (node (lf 118209782145159) (lf 3825655861) (lf 1044962122311188646) (lf 118209782145159)) (node (lf 51131384602653) (lf 1745097) (lf 3350935) (lf 51131384602653))) (node (node (lf 11476770955) (lf 11879653513) (lf 936862535504150670) (lf 3391851)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 119311441764505) (lf 117658348077086)) (node (lf 101715094446217) (lf 33539064487963) (lf 59930564976683) (lf 101715094446217)) (node (lf 18144022421519) (lf 127008023044231) (lf 3309861) (lf 18144022421519))) (node (node (lf 112710479126669) (lf 129204361732267) (lf 6107619411) (lf 3473779)) (node (lf 86321931657363) (lf 102816485367955) (lf 120960977551514) (lf 1523770)) (node (lf 50031738724379) (lf 33539064504349) (lf 893005) (lf 50031738724379)) (node (lf 1318945) (lf 15638012041) (lf 3473719) (lf 1318945)))) (node (node (node (lf 10134560903) (lf 1368103) (lf 1053962173263995018) (lf 3342667)) (node (lf 113809185431687) (lf 11879686285) (lf 16443482325) (lf 3506559)) (node (lf 87421443301511) (lf 11437260579666835849238) (lf 7181492323) (lf 87421443301511)) (node (lf 120409073868947) (lf 12685090977) (lf 25502253116) (lf 120409073868947))) (node (node (lf 110511187435657) (lf 1035923583082487942) (lf 8707854109071898132620) (lf 3318163)) (node (lf 44532435656719) (lf 792729753094504590) (lf 972895731106496662) (lf 126454038577176)) (node (lf 31338296188951) (lf 3825639449) (lf 1908841) (lf 31338296188951)) (node (lf 121508719763613) (lf 47834058006599) (lf 3514795) (lf 121508719763613))) (node (node (lf 13624270987) (lf 15637749897) (lf 1712209) (lf 3539307)) (node (lf 5570453523) (lf 797232803100295312) (lf 51133398278171) (lf 128653464518686)) (node (lf 6789122479188201341064) (lf 11584834534455804051482) (lf 1630361895557480490) (lf 6789122479188201341064)) (node (lf 86441664369572614550798350) (lf 5973286983) (lf 3309867) (lf 86441664369572614550798350))) (node (node (lf 1171471) (lf 129205167055019) (lf 120410953392339) (lf 3408249)) (node (lf 954862087250813074) (lf 102266796662930) (lf 6241869901) (lf 1687630)) (node (lf 50029859659787) (lf 4094074909) (lf 15906472108) (lf 50029859659787)) (node (lf 18143888220177) (lf 50033081278475) (lf 3391803) (lf 18143888220177)))) (node (node (node (lf 11208351879) (lf 56628540203047) (lf 7315497035) (lf 3490127)) (node (lf 96217938911371) (lf 1433647) (lf 52232775720983) (lf 102264245534736)) (node (lf 118207768879239) (lf 101717107859607) (lf 1892455) (lf 118207768879239)) (node (lf 8043618172539944263826) (lf 1548449) (lf 25636356158) (lf 8043618172539944263826))) (node (node (lf 900812294652559497) (lf 3825541159) (lf 52232104534031) (lf 3342691)) (node (lf 82209907429036952849072140) (lf 96218677297294) (lf 1777753) (lf 113260167282716)) (node (lf 84626873552489231146975240) (lf 101717107974297) (lf 860233) (lf 84626873552489231146975240)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 3490065) (lf 6936696433977169445004))) (node (node (lf 7453250302387237781643) (lf 58827831877675) (lf 114912858316945) (lf 3441009)) (node (lf 14161191059) (lf 3959857203) (lf 12765570287955624935450) (lf 113261912113206)) (node (lf 7969822190145161560200) (lf 103916399583387) (lf 129758144512170) (lf 7969822190145161560200)) (node (lf 88521357615247) (lf 14564270279) (lf 3457327) (lf 88521357615247))) (node (node (lf 25840603766799) (lf 1053944579064430763) (lf 119860996235410) (lf 3187075)) (node (lf 17044108140551) (lf 12416622771) (lf 12839352759550854397980) (lf 128657222615126)) (node (lf 102815008792731) (lf 12685107357) (lf 202317119488048) (lf 102815008792731)) (node (lf 88521357598865) (lf 129206509478091) (lf 3522875) (lf 88521357598865))))) (node (node (node (node (lf 1204363) (lf 10805813393) (lf 129207314800843) (lf 3293509)) (node (lf 25840603750407) (lf 4094042157) (lf 6241853525) (lf 3473789)) (node (lf 30238650327059) (lf 12685058197) (lf 6376087639) (lf 1917034)) (node (lf 120407060603019) (lf 851282596235411612) (lf 2007252) (lf 120407060603019))) (node (node (lf 7305658333200028598407) (lf 100616656707719) (lf 13758980237) (lf 3473751)) (node (lf 113811198697607) (lf 11142112670088899674126) (lf 12617996333166656798742) (lf 128652524994576)) (node (lf 100615985488007) (lf 100617260679318) (lf 127008828350631) (lf 100615985488007)) (node (lf 51129505521691) (lf 103366442483872) (lf 3260675) (lf 51129505521691))) (node (node (lf 5033385995) (lf 11342766217) (lf 12322848423038629232654) (lf 3506535)) (node (lf 7674566190327676371080) (lf 3288670225) (lf 5973401625) (lf 100066161770526)) (node (lf 119307280507017) (lf 12416524441) (lf 1925227) (lf 119307280507017)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 3522847) (lf 8117414157133615890572))) (node (node (lf 95118293049483) (lf 10994736874783114616842) (lf 114912656949392) (lf 3359091)) (node (lf 14161240211) (lf 11289668611578937106450) (lf 120960977617098) (lf 128655075131446)) (node (lf 50029859676187) (lf 846779546229620890) (lf 893035) (lf 50029859676187)) (node (lf 87971601793166) (lf 14027399305) (lf 3359031) (lf 87971601793166)))) (node (node (node (lf 2617368583) (lf 1482921) (lf 1053962173398221003) (lf 3342663)) (node (lf 96216999387275) (lf 11611234445) (lf 14832836821) (lf 3408255)) (node (lf 87421443301523) (lf 30239992635415) (lf 6376054815) (lf 87421443301523)) (node (lf 102815008776331) (lf 4228309039) (lf 25233653816) (lf 102815008776331))) (node (node (lf 92919001325703) (lf 127005338427527) (lf 15906611405) (lf 3473755)) (node (lf 7600842263877932630150) (lf 97318524510351) (lf 119311441649815) (lf 117657945423896)) (node (lf 6715326495144419672198) (lf 31339772715033) (lf 1044962122311188646) (lf 6715326495144419672198)) (node (lf 51131384569869) (lf 1745101) (lf 3416479) (lf 51131384569869))) (node (node (lf 13624254603) (lf 15637815465) (lf 114363102478478) (lf 3441003)) (node (lf 1204243) (lf 11879702673) (lf 119311441666201) (lf 119857371365406)) (node (lf 119307280490633) (lf 33539064422427) (lf 1630362445917470794) (lf 119307280490633)) (node (lf 17044242358287) (lf 963883583378350214) (lf 3326245) (lf 17044242358287))) (node (node (lf 112711552966797) (lf 102815948431499) (lf 50033618214931) (lf 3539315)) (node (lf 99516339658901) (lf 102816619585683) (lf 120410617757850) (lf 126456320278586)) (node (lf 32437673615379) (lf 4094124085) (lf 892973) (lf 32437673615379)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 3522871) (lf 18144022470681)))) (node (node (node (lf 11208302727) (lf 30239724216359) (lf 1053962173398212746) (lf 3359055)) (node (lf 96217938927759) (lf 15906250925) (lf 14832803989) (lf 3539327)) (node (lf 100615985504407) (lf 11437260579116744491030) (lf 194620672491619) (lf 100615985504407)) (node (lf 120409073868939) (lf 1548473) (lf 25502122044) (lf 120409073868939))) (node (node (lf 110512261243017) (lf 1035927981128999046) (lf 1695823) (lf 3514795)) (node (lf 44533509529617) (lf 96768768688294) (lf 118761685926038) (lf 86871887822876)) (node (lf 48930482233367) (lf 3825541145) (lf 860263) (lf 48930482233367)) (node (lf 103914386137229) (lf 56630687948871) (lf 3547567) (lf 103914386137229))) (node (node (lf 11476885643) (lf 8560118009301034123400) (lf 5436465229) (lf 3285391)) (node (lf 10134659219) (lf 1466419) (lf 51133398212635) (lf 100067235512366)) (node (lf 7969714099905612644488) (lf 11584834534455803985946) (lf 130307900334251) (lf 7969714099905612644488)) (node (lf 86441664369572614550765582) (lf 5973352521) (lf 3359023) (lf 86441664369572614550765582))) (node (node (lf 43431850270731) (lf 129204361715851) (lf 120410953375891) (lf 3424633)) (node (lf 954862087519248530) (lf 1482805) (lf 6241869853) (lf 126457662455886)) (node (lf 50031738740763) (lf 4094009373) (lf 202317388120144) (lf 50031738740763)) (node (lf 88521357631641) (lf 12175256455500821782538) (lf 3440955) (lf 88521357631641)))) (node (node (node (lf 13355835527) (lf 10847144907794660253702) (lf 6241787981) (lf 3162451)) (node (lf 113810124955787) (lf 26941189349415) (lf 52232641470487) (lf 113259361976336)) (node (lf 118209782161559) (lf 100617327796375) (lf 1612345848116297798) (lf 118209782161559)) (node (lf 8043618172539944263818) (lf 12416589985) (lf 3162371) (lf 8043618172539944263818))) (node (node (lf 1138699) (lf 3825606697) (lf 52232104501263) (lf 3359079)) (node (lf 82209907429036952849072136) (lf 1450033) (lf 5973401685) (lf 119857237147676)) (node (lf 84122774184073) (lf 12416639145) (lf 860201) (lf 84122774184073)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 3522833) (lf 8117288054694580748428))) (node (node (lf 1155085) (lf 32438747488267) (lf 114912858284177) (lf 3457393)) (node (lf 10403111059) (lf 32439284424723) (lf 12765570287405265141786) (lf 117659958689846)) (node (lf 1269787) (lf 846779546229620890) (lf 129758144315562) (lf 1269787)) (node (lf 88521357582479) (lf 15638012103) (lf 3506479) (lf 88521357582479))) (node (node (lf 43432789811215) (lf 1053937981860438154) (lf 119861130453138) (lf 3219847)) (node (lf 30238650343447) (lf 12685058227) (lf 121510733455517) (lf 1785946)) (node (lf 120407194837147) (lf 103916399665309) (lf 24831082578) (lf 120407194837147)) (node (lf 10805829785) (lf 113813212455051) (lf 3350935) (lf 10805829785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2e35182c50db1 0x113a386c3e30761 0x12ca387c45307b6 0x1f415347118766) (w 0x1c56346863e8e27 0x190c38bc6790bb5 0x1c6e29b87048e33 0x113a38ec0530155)) (q (w 0x19e433b471f88ba 0x1c860bb86ec8cef 0x175a391c4cf0761 0x14dc2c545d78d1a) (w 0x1c040bb86ee8e4b 0x16e4345859c8e4f 0x1cae34686728e53 0x19ca396c68d0d15))) (q (q (w 0x1a342f9472f8e2a 0x1cc62d986448be7 0x1cb433947338a4a 0x179a39ac59d0e5b) (w 0x101c273472b8e56 0x1ce612485448e6f 0x1c3239dc01b08a1 0x1cfe228873d8842)) (q (w 0x1a2c3a0c68d0cb1 0x117422f83b08d17 0x1d162db85c68e87 0xaf22dec6370b79) (w 0x874152474784ea 0x46c11583248e93 0x1d362eb86588e97 0x1a5a3a7c6950b39)))) (q (q (q (w 0x171e2e3859d0b6e 0x1d460f480df03cd 0x12e23a9c0f90645 0x6342754755823a) (w 0x1bec28386fe8eaf 0x1d6e0bb81d48eb3 0x13b239fc73f08a5 0x142c368475d80a2)) (q (w 0x984153475f8dfe 0x1d8e11785308ec3 0x15e23b2c12b03d5 0x12e23b3c2c30a7e) (w 0x18fa3b4c3db07c6 0x1542af463f8e82 0xe8c0f4476b8572 0x1cf6244873c8edb))) (q (q (w 0xea431986710c09 0x8b429544fd89fa 0x18ce08c81e88c0b 0x1a023b7c0a903cd) (w 0x198430d47718b72 0x187631b861c8c37 0x1b223b9c5b10bd5 0x61c00447758712)) (q (w 0x1a3431547778306 0x1de62da85fa8c57 0x18c23bdc6850be9 0x18ac34047798ef2) (w 0xea42d686088efb 0xf1c225477f8b9e 0x1a46348859c8f03 0x1772391c4cd0e45))))) (q (q (q (q (w 0x27c37a47838b66 0x143437d47858012 0x4643c4c7850f0f 0x7fc0f381e5021e) (w 0x1e362eb86808f17 0x1e3e37a80a90db1 0x6760cf80070339 0x18820cfc6790c49)) (q (w 0x189633986218d1a 0x16742ee86610d25 0x17823c8c2a90bbb 0xb8418b45e18b6e) (w 0x1e5634286828f27 0x1e4a2dac5b50b89 0x27c0f345c58712 0x180c1d44797831e))) (q (q (w 0x82c2d685ce8f33 0x16bc33485828b5b 0x1e6e20484ec8b9f 0x7923cec09d03cd) (w 0x1e860c5879f821e 0xd823d1c50f0da1 0x223d2c36300ae 0x1ea636c87a784e6)) (q (w 0x1eae0c7818b0011 0x1eb60c7809d03d5 0x7aa3d7c2750abd 0x1dec2f447b18152) (w 0x1ed61d181e48f67 0x185a3dbc2e106a9 0x6340f247b98ee2 0x1ef6342862c8f77)))) (q (q (q (w 0xefc22847bf8c46 0x148c39886268f83 0x17aa3e1c4a70c4f 0x102427347178e2e) (w 0x1f1e11682bc8f8b 0x1bea3e4c5370a45 0x145436a47cb8f46 0x1f3e28a87068f9b)) (q (w 0x1bfa3e8c501037d 0xae23e9c6c102ce 0x1f5e05087d584e6 0x75a34ac6370d29) (w 0xba41b045c78b8e 0xbbc19147d986f2 0x108423347db8222 0x1f76228845307c6))) (q (q (w 0x1bfa32fc5b30cbd 0x15d23efc6c109ee 0xebc23347e18856 0x1a3432547e3875a) (w 0x11423f3c6730fcb 0x9841ab47e98796 0x1bb436087eb86e6 0x166c0af819302fe)) (q (w 0x83410883488fdb 0xfc423484ee8693 0x1d363a685788fdf 0x1052335c6790cd5) (w 0x14c06247f18842 0x1d0432547f3809a 0x1a3634686668c97 0x13ac27784230825)))))) (q (q (q (q (q (w 0x19ba3fbc0a90feb 0xf2401347f98b6e 0x1b8410e87008ff7 0x1ffe34686588ffb) (w 0x200633486850bd1 0x1dc62cb87710ccd 0x154a401c3c908a5 0xd8a325c57b0c96)) (q (w 0x19d2402c2fd0606 0x142437f46758f2a 0x19f42cf48078dea 0x82c00085c91013) (w 0x203634286689017 0xc4a407c68d0ce5 0x20462cd85811002 0x17a42c7849d0625))) (q (q (w 0x19a42dc85af0ce6 0x163a24ec59b0cce 0x127c24d83130e56 0x126e2cd849d0b06) (w 0x1aca24ec2150a49 0x1902333c78b0666 0x161429286690d0a 0xe224fc49f0942)) (q (w 0x167c00044a187d6 0xf6c1e9459f8b42 0x19a63ca865a8b43 0xd4a3c5c02308a1) (w 0x17642d785f505c2 0x20563d983169027 0x164240bc18d0011 0x113a395c3150e56)))) (q (q (q (w 0xa022d0c4530b42 0x1a142ec48198516 0x141240ec5f51037 0xb8418941b5836a) (w 0x20860c984ea903f 0x1aa2411c21d0629 0x29c13d48258666 0x209e02981890eee)) (q (w 0x20a62cd82e106b1 0x17f2415c21d0555 0x3e40f545b78b6e 0x20b605287888bfb) (w 0xd542f9c5f30d01 0x20c605281e8905f 0x1bb2419c5b30bd9 0x20d616b82e106d2))) (q (q (w 0x15c41bc0590ac5 0x20be41785969073 0x5e43ef86c106e6 0x1eac37682e10012) (w 0x20ee0af875f0b36 0x1aca41ec5650ab9 0x2106199883f83fe 0x160a421c40708a5)) (q (w 0x211618888019002 0x211e02980550ac5 0x1bd224dc2e10935 0x21263c38759080e) (w 0x185a425c5370b21 0x144436846178e82 0x1d7c20387418dea 0x85412c82bc909b))))) (q (q (q (q (w 0x17d62fa8828909f 0x1fea428c2750571 0x1bd23fdc243049a 0x1d3415348538f0e) (w 0x1d362cd86d90e16 0x21560ca847709dd 0x792415c59b1055 0x2166277885781c6)) (q (w 0x12d639181130969 0x82c30f867d0b91 0x216e0ca84ea8c3f 0x17e4328c6610ca1) (w 0x1bb413088290aaa 0xa3414982b88cc3 0x217612182b88527 0xc44419c8330c89))) (q (q (w 0x193242fc59b0a4a 0x16dc1a948618d0a 0x14b6123852c90c7 0x1e1240dc81b0c99) (w 0x201c432c437014a 0x21a60c586ec90cf 0x17d62ec85af0be9 0x13ba309c67d0c25)) (q (w 0x85418a486b880e 0x21be2b3859890db 0x21c6052802103d5 0x12dc439c3dd07a1) (w 0x10e429248758976 0x16c432686430aaa 0xaac2ec85db0b5e 0x10e62cd851504c2)))) (q (q (q (w 0x190a2d7c5670af5 0x91419146438cf2 0x1c64291464d846a 0x21de1e384528e33) (w 0x79a43cc051089d 0x12ea43dc2b900ae 0xec243ec021004a 0x2a4227487f891e)) (q (w 0x17bc3fc85849103 0x12da3fcc3170a2a 0x108c275488387ba 0x221e0c681ea910b) (w 0x15e239ec73d0971 0x152e15285210a96 0xa92444c3c90975 0xb5c19347178e2e))) (q (q (w 0x163c40785829117 0x2236263858e901f 0x160a447c2d706d1 0xb841b987718ee2) (w 0x1ece3d983129123 0x20ce29188330629 0x19642ed86450a95 0x17b42dc85b10b66)) (q (w 0x14dc18a85e70bd6 0x152e10e859b0666 0xaf22d8c48b08f9 0x19442a945b384ee) (w 0xa9c3c685988b73 0x179e2cd82610ace 0xc9a2f5c0a908a5 0x193607286458c9a))))))) (q (q (q (q (q (q (w 0x166c41482e10f65 0x440486028f1b 0xb7c40546038752 0xe140de42df85b2) (w 0x2340f347b380ce 0x202e1bd83649013 0xc5a3bfc77f0415 0x1c5e10e859b0e2e)) (q (w 0x1d52449c3dd079d 0x101c22547558e46 0x220e44184ba912b 0x1462442c88509dd) (w 0xbac19148978a4e 0x170e34285c285d7 0x1cb62ce872d0b1d 0x14c244cc7bd0d1d))) (q (q (w 0x104a44dc3e507b6 0x227627584e700b2 0xda244fc19306c5 0x22860c984ef0ab2) (w 0xea2a7c5670a9d 0x946128801907c2 0x228e0bb838d03a5 0x74a2e1c5c30c59)) (q (w 0xea316c38d02ca 0x229606680c90026 0xaf2453c3c70975 0x16443c485d90ba) (w 0x22a6347859c90f3 0x18a2455c17f03cd 0x1a56253859d0d2a 0x89e11383430649)))) (q (q (q (w 0x167434186850d1d 0xea2341c5930687 0xb40aa46098c12 0x1a3e34085948d0b) (w 0x147a36bc3910dad 0x18a231fc5770c7e 0xe4434a46298c6e 0x16dc34b4695821a)) (q (w 0x22be2ce8359115b 0x1a5c2f7c6010bdd 0xccc458c59d0626 0x7c22548b3820a) (w 0x6c22948b5889e 0x22e644483c9116f 0xc5a45dc37306a9 0x1cd439248bd8bde))) (q (q (w 0xc8c0108234917f 0x4340e948c18642 0x1a2e345859c9187 0x14ca462c3cb0a65) (w 0xea239cc5290e72 0x100427343a98c0e 0x18c631b86308c0f 0x1672463c19709dd)) (q (w 0x1b12456c355115a 0x226426d46c58dae 0xdf41b146d78b3a 0x232607081e49133) (w 0x128a465c3c70965 0x219c3af48cd8c4a 0x233e3c787ca90cf 0x228a3c4c7890f95))))) (q (q (q (q (w 0x46c11348a38a16 0x23464208740844f 0x2461c3911185 0x16ac00045a98b52) (w 0x168e2d180008b57 0x22d2c5a50001 0x172410540018b4e 0x17262e5820a8b4f)) (q (w 0xbea105c5cd0415 0x18441ec42fb8bca 0x172e34b859c87b3 0xbea2cec6930b39) (w 0x18dc1ec42fb8cf2 0x16fe30085be87b3 0x182a2e6c67d0c71 0x19fc2d145e58cfa))) (q (q (w 0x172633f85c88b47 0x22d2c6710b49 0x18d42d440018cae 0xea631a83a88b53) (w 0x233a2d5c5ff0b55 0x143c46145ff8f0e 0x182e1c587ea8c03 0x112a308c50f0d29)) (q (w 0x233439246358766 0x18e60b688ba8c6f 0x9fa1ebc3d70efd 0xa3413f465780ae) (w 0x39c338c36906c6 0x1a2c2bd4679800e 0x163c31284a48cfb 0x112c02a84148c4b)))) (q (q (q (w 0xed4301467f88a2 0x14c13f43b58772 0xd8c1b4837b0773 0x1652349c1e70c07) (w 0x68234ac57b0cd2 0x159c33e41a1800a 0x1a5e1e684ba8cfb 0x1fae3a785b503a5)) (q (w 0x136a45dc1230011 0x414312477d8efa 0x198e31886628c4b 0xdcc0b6877d0b2d) (w 0x15fc2a485928efb 0x136a2a4c79509b2 0xa442ba48c38c56 0x233e2ad8563119b))) (q (q (w 0x1d4a469c01d0011 0xccc312475385ae 0x235604981e88c4b 0x145439287e70a9d) (w 0x1df627b877c8fcf 0x235e2b7856d0efd 0x15da40bc191102d 0x183c1de468b8d16)) (q (w 0x101c46748d98b56 0x237627b859691b7 0x237e0b384f709b5 0x164a470c119096d) (w 0x38c23e48e38ace 0x1602472c4b90966 0x145c2c048e78a26 0x11400685aa91d3)))))) (q (q (q (q (q (w 0x239a022c4450882 0x35423948eb85ae 0x84a06ac5810afe 0x4b434b44738706) (w 0x23b61d984b88d2f 0x13b2417c2e1105d 0x14aa477c197081a 0x12e2478c53307be)) (q (w 0xbfc17848f3879a 0xda447bc36511eb 0x9e40c2836491f3 0x13b4073847a91f7) (w 0x23fe072832291fb 0x19e2480c3b70945 0x9c41b2467981d2 0xf6c472490386f6))) (q (q (w 0xf0c4724905875a 0x104c2764907875a 0x57406b80f68827 0x13fc1d840d782b6) (w 0x10bc46645018a02 0x23ca466c55b0ac6 0xbf417949098252 0x8c4485c327064a)) (q (w 0x15c13d490d824e 0x15c62ad85630ae2 0x1c32487c12d11e5 0x139a386c48f0852) (w 0x39417848fd91fa 0x15fa488c36106ca 0x56a489c6910cd6 0x11b448049158066)))) (q (q (q (w 0x245e07f81d29203 0x31248cc4290761 0xfc431a491b80d6 0x23761b988dc8c6b) (w 0x18ac251863509b1 0xebc47e46358c42 0x14a248ec8db119a 0x2640f3491f878e)) (q (w 0x248e24487369243 0x9ea47ec3fb11f9 0x1cec25c49258522 0x244229473b8792) (w 0x1e6430983f8924f 0x184e1d788fc87f3 0x13b247ec4071239 0x14c227491d8a02))) (q (q (w 0x248a494c40b0ac6 0xfa439c4923891e 0x24b608681d69257 0x113a31ac46d0c69) (w 0x108c43f492f87e2 0x24ce03a844e9263 0x79a38fc3fd0e3d 0xb9a49ac45300b2)) (q (w 0xf2c22942e78bc6 0x24de244847c8bc7 0xf1c25c80e31195 0x39c06f88a69273) (w 0x24ae49585289277 0x129249ec42b0761 0x11b4251493f88da 0x250e09081e49283))))) (q (q (q (q (w 0x12a2312c46d0c49 0x1efe23684d90f7e 0x194a4a2c2d70641 0x16dc1ab46538c3a) (w 0x252604c81e8928f 0x252e1f4824f0a89 0x22213c42700e1 0x178a4a6c02101c6)) (q (w 0x13ac37045e3880e 0x12ec22484ee929f 0x9d41b4495188ee 0x255616782ba92a7) (w 0x114a4abc2590571 0x256644483c909ca 0xf2425c84890e7d 0x14fc46b495b9112))) (q (q (w 0x9e41b4453f8a7a 0x5bc0b985aa92bb 0x5c40ba85a892bf 0xd9417f836892c3) (w 0x25960c4836492c7 0x158a4b3c27506c9 0x28422949698a32 0x217411b82bc92d7)) (q (w 0xaec40c82bc90bb 0x13b407384e69033 0x25be33b858a92db 0x10424b8c0a908a1) (w 0x10462b1855d084a 0x148a4b9c38508e5 0x71a397c5910e5e 0x229206cc1c301b2)))) (q (q (q (w 0x2296066825507da 0x84a4bac225056d 0xd824bbc37b06f2 0x84a4bcc36501ca) (w 0x7524bdc345068e 0xec24bec1670a16 0x10742bb497f8782 0x191c30e84570882)) (q (w 0x2220ec7150cb2 0x12c427780df00a2 0x11243e583c90ebe 0xe5c1b244418e82) (w 0xc9419382fd05e6 0x28436c821d0dc6 0x854004805300a2 0x1d041e387050792))) (q (q (w 0x20ba220c4410f96 0xfec4b684f106e6 0x1d040af859b0e46 0x1f2c23b80df096e) (w 0x65437681830d82 0x24cc0e8482f8ebe 0x166c1aa85fb0b6a 0x1c341b982e10e82)) (q (w 0x12dc0af83fb12da 0x1f2c3a0847701be 0x1bb40c186c10da2 0xaf20e8c75f032a) (w 0x217c12c86d9042a 0x1f3c3c6866105c2 0x1c1c19983f10892 0xec4247892312da)))))))) (q (q (q (q (q (q (q (w 0x1acc07f81ef03a2 0x1b4436086ed105e 0x12dc0c1819502be 0xefc1d9893b0e0a) (w 0x1d7c23b80df0976 0x74637187cb0e82 0x24f22fdc51b0a65 0x1e3644a855b0ed2)) (q (w 0x874417c88b0dc5 0x178434682a90b0a 0x217e2cd86650cb2 0x13a4445c0df0011) (w 0xf2404a84509267 0x260e24784ea9303 0x85415449858762 0x4940968008930f))) (q (q (w 0x14824c5c7cb1313 0x146c495498d8c86 0x1f2c45c8932931f 0x13a245cc75f0e82) (w 0x112c229870d00a2 0x1c3445c49338812 0xc9c38a849c9173 0x10a4233449d8d02)) (q (w 0x28405380089323 0x261e2f089869327 0x241d8842b1251 0x156c3e583c9077e) (w 0x22524cac84d0e82 0x158c14889950fc2 0x11dc23a85190ab6 0x21343af87410f96)))) (q (q (q (w 0x225438684b28523 0x223c2c249978e6e 0x19642b2857a911f 0x12e24ccc5d70abe) (w 0xaa24cdc4b3129a 0x85439549999332 0x146c29485330a6a 0x166c26686b30666)) (q (w 0x1b8c25e80f9132e 0xf1c46589331316 0x1d043e588a70ebe 0xfec45c8780933b) (w 0x146c29483e90762 0x232c4cb8933133a 0x1d043e583c7114e 0x22e4225499d8ebe))) (q (q (w 0x1f2c25989330976 0x1c1245cc7410ebe 0x265c383899d0fce 0x1d0445c83f1097a) (w 0x22e63e584b30ebe 0x22425c6731095 0x265e07089338036 0x3840728983096d)) (q (w 0x198442e86d89307 0x1f3c38386ed02ca 0xda437186d10e0a 0xaec1cd83628cc3) (w 0x1bb40b28828933f 0x85410e86d9133e 0x193c2db86430a4a 0x198412c85550caa))))) (q (q (q (q (w 0x13bc37183f10892 0x12dc36080df1316 0x1b441d9848f09fe 0x267438287cf0e0e) (w 0x22e41e480091306 0x193e3e5875f0e82 0x85429287151095 0x12f419183270652)) (q (w 0x13ac06f81d1096e 0xecc3af89830c9e 0x244ce87050f9e 0x1d043e588b90792) (w 0x19861b986c08c9f 0x212e27884ff0b2e 0x59427484ff0d81 0x14ec30f49a182be))) (q (q (w 0x147c06a825d05ba 0x1c54346835706aa 0x1a2434083730b6e 0x166c27f884b0d82) (w 0x12043af84d30f46 0x231c37689a10f8a 0x1c1c3e7864f0812 0xecc4ce87050ebe)) (q (w 0x35636887411172 0x13bc25b80571115 0x35442689230ac6 0x1f2c45c83c90ebe) (w 0x3564ce85190e82 0x12061fd88cd0e6d 0x1bb41b9849d10dd 0x37c0ca80e503a2)))) (q (q (q (w 0x140443c86c10012 0x13bc27384f10852 0x1f3c38383c90766 0x3541d883fb0902) (w 0x14643e588b9077e 0x267438287410ebe 0x746048800881ab 0x15e4290829f0aa1)) (q (w 0x120632f87310ca2 0x16bc32c868d0afd 0x14643c687070f9e 0x115425684690a3a) (w 0x25438584e50896 0x11dc0288009014e 0x12ac3af84750e7e 0x12763a080d50f96))) (q (q (w 0x199412c85e1054d 0x14d428d857d0abe 0x127438285310a66 0x25421586d90e16) (w 0x241d880a7003a 0x1d4028845507c6 0x166c272873f0896 0x1d7c23a84770e82)) (q (w 0x127606a87cb0956 0x147e3af884d09d9 0x3543e584ab1255 0x1d044c9873e8a77) (w 0x12ac3af847508ee 0x1d022bfc0d50f96 0x187e24e875f0f36 0x12b4234885f0b5d)))))) (q (q (q (q (q (w 0x1c143e787070db2 0x1f2c06a851b0a76 0x15fc385849d0a3e 0x112c1f887e68aff) (w 0x7404a857f08aa 0x11dc3a0861f0012 0x1c1438384ab097a 0x1d7c06a851b0a76)) (q (w 0x1d424e851f0f96 0x1d7c23a87410e7e 0x127606a87cb0956 0x6c255c75d0011) (w 0x35423b84b908a6 0x1d0424e87cb0ebe 0x159c38d863e8a3f 0x265438387cf0e0a))) (q (q (w 0xecc1e387050a32 0x11dc3a084550a3e 0x1d7c3e580d508ea 0x1cec255844e8a3f) (w 0x35423b87410a3e 0x12ae24e87cb0ebe 0x161433686510a9d 0x1f3c38383f108d2)) (q (w 0xefc4cd889b0e0a 0x102423a83fb0762 0x1d7c06a849d0e82 0x147e255884d0f96) (w 0xd8c146899f04fd 0xb5c17086ed06d2 0x266c42684e50a3e 0x1b8c23b80090036)))) (q (q (q (w 0xec41df84b91316 0x1f2c06a847507f6 0x1d7c2558409093a 0x1024004873b0e82) (w 0x11dc3a0849d0956 0x12763e5875f01aa 0x11dc3a0809503a1 0x2563e5875f01aa)) (q (w 0x984336888f0dd9 0x11a43a6848104b2 0x1f3c383849d09c6 0x1c143af80d50522) (w 0x74604a80750db2 0x19242f0870b0551 0x110405085250db2 0x241d98075012a))) (q (q (w 0x1f3c45a844b089e 0x166c3c087050522 0x13843e584770e82 0x2563af80d5093a) (w 0x1c1c38d856703a1 0x1d04270870f0522 0x11d424e84290762 0x1f2c3af80d5012a)) (q (w 0x146c10a899883a3 0xf9422a85291136 0x1c3c00d871d03a2 0x1da41df84e10b36) (w 0x1a8c36c807d0e16 0x127421483b108be 0x1d7c3e580d508ea 0x7463688741012a))))) (q (q (q (q (w 0xefc0e8899308a5 0x138404a84290762 0x35423b8475093a 0x2563e587410ebe) (w 0x2423b818d09dd 0x17fc0548807013a 0x35604a80a3053a 0xf744c284230ead)) (q (w 0x63409184b70976 0x17fc051800908ee 0x2740548807053a 0x221a06ac0d5012a) (w 0x139443e41d18246 0x4a40f581931032 0x74420184010012 0xa4604a880710a6))) (q (q (w 0xc421dfc3a50575 0x20a42fb877311a2 0xb841d282b904b2 0xefc10a822b0dc6) (w 0x1bb4004812903d2 0x166c0af81930322 0x354403885303a2 0x14043304441812a)) (q (w 0x13c44484481900e 0x1b0444284ed08d2 0x1b8c40381e703f6 0xa4422081eb0256) (w 0x127604a885301aa 0x1ea4276843100b9 0x4a4004849d0dda 0xa74148844103d6)))) (q (q (q (w 0x354403885303a2 0xe9415c4291812a 0x11d4277805b0863 0x240f382910762) (w 0x7ac40381d10252 0x110404a885301aa 0xe944ab88288523 0x141402d84ec893b)) (q (w 0xeb41d583a50572 0x4a400481e70522 0x11040f5880703a2 0x7ec04a885301aa) (w 0x25406a844103ce 0x110649b84b88523 0x63c00483c91112 0x22255c1eb10d2))) (q (q (w 0x63c3ac84e18252 0x7a40f3819310d2 0x119a271c6ed012a 0x17ac228890707fe) (w 0x1ea442e83c70fba 0x4ac09481230012 0x8043768291053a 0x1d6404a80d509c6)) (q (w 0x35404a87590956 0x22255c6ed0522 0xd8c438851f81c2 0xe941ce87d70576) (w 0x138c255819303d6 0xa4406a80950dda 0x13b424589188957 0xf6e1ed853b89de))))))) (q (q (q (q (q (q (w 0x10240c885eb1102 0x15fe14880950012 0x842f588491031 0x25400181290046) (w 0x8dc10682808bff 0x165230fc81910ba 0x159c0fd86c106e6 0xb8418b85e90f2a)) (q (w 0x21243838819042a 0x48c00380f90b36 0x37c0f381210dc6 0x12ac1a585ff0afe) (w 0x13bc06a80950522 0x17fc2bf80df01c6 0x12ac1a5829101aa 0x127424f88148aff))) (q (q (w 0x1bec2cd82e10a2a 0x101c272870710fa 0x9438286e30bd6 0xefc10a822f0456) (w 0x57c0c8818d0012 0x2542bf81eb03d2 0x1276255829101aa 0x127e42e80570c3d)) (q (w 0x7ac0f480570861 0x1142218c0d5012a 0x187e2f5857f8fe2 0x18fe15e80571031) (w 0x17ac327c73d08a1 0x1342330c3c91112 0x20ec371466d83fe 0x3943b683230d13)))) (q (q (q (w 0x198421881eb0012 0x354148849d0eb2 0xefc0f34431812a 0x48c00482bd00ae) (w 0x10c42ff849d0eb2 0x25414884ab0696 0x7ec0f3466181aa 0x48c004871d82f6)) (q (w 0x17fc24e8759012a 0xa44255834b0862 0x1f8c472473781aa 0x21741e384510fba) (w 0x17a43bd882904b2 0x166c10082e1062e 0xa441a585ff01f2 0x10c409586e301aa))) (q (q (w 0x198410a8759012a 0x1bfc39b86c102da 0x2172330c4ab093a 0x15c2f58737878e) (w 0x2433081e700b2 0x10c42ff812b0246 0x12ac1a5849d0eb2 0x35604a80d50522)) (q (w 0x79c09481910011 0x201c04a81d103d2 0x48c3dd429190a6 0x127623b88748863) (w 0x252255c27311f1 0x26122ffc807102e 0x23442c74661910a 0x1d3611683248e83))))) (q (q (q (q (w 0x21723abc4b109dd 0x114422783c700b6 0x1d7e04f89348ebb 0x14a429982490465) (w 0x1e6e17083108f1b 0x79443380a50c99 0x312326c12b03d2 0x24ec0f247a38742)) (q (w 0x4a40f447bb8246 0x1d7c3dd88670012 0x1d644038095078e 0x201c06a864c8f77) (w 0x193604a87bb0eb2 0x12ec15483b30e31 0x1d404c80e70e16 0x166c091875103ca))) (q (q (w 0x1b6410e8759100e 0x1934371871b01aa 0x1c6604a87bb0e0a 0x1d7c19983b31065) (w 0x4a408c80090d66 0x1c6443381e901f2 0x1934371821d0e36 0x2542cd87bb0e0a)) (q (w 0x35436c8759100e 0x222424484b88c9b 0x2943f447198792 0xb8419386e28ebf) (w 0x10bc28247bb85ae 0x20741a947cb8abe 0x35438547d7854e 0x4a4004808d0fbb)))) (q (q (q (w 0x214c0f281230522 0x1e3438247e7812a 0x146c13087170fe3 0x3e406a86d90e0e) (w 0x1f9c27784b1106a 0x15402988f90dda 0x1b8c09481230012 0xa4442981e50256)) (q (w 0x20423f3c64d012a 0x1f9c2b185130cce 0x154371883501f2 0xa44094800900a6) (w 0x214c0f2812b0246 0x24c3ee4667812a 0x25414886670bfe 0xd64414882e8fcf))) (q (q (w 0x1f9c15385d90ef6 0x35436c859b04c2 0x64c376815f00ea 0x199c0f085ff003a) (w 0x1f9e32680950522 0x20462b189250ab5 0x17dc33585850a26 0x1b8c170837306aa)) (q (w 0x13943f387071216 0x7400f84bb08d2 0x17fc0f086ed0d82 0x64c0bf8191031a) (w 0x214c148866702be 0x25432680d50b36 0x2440b88588523 0x101c04a809f014a)))))) (q (q (q (q (q (w 0x205a333c2910c9a 0x79c0f484530046 0x25432684070cce 0x114c14846678522) (w 0x19340f388170046 0x17e23f3c09503d2 0xfc43f685670b72 0x79c27182610fce)) (q (w 0x25406a86d90c9a 0x154a271c6670e0e 0x1c2c2b382a71036 0x1a4c1f886ed04c2) (w 0x35436c859b09de 0x26403a86670e0e 0x205c0f280e301c2 0x138c052809f0012))) (q (q (w 0xa4604a864d0522 0x14c2271c12303c9 0xf1c29945f987d2 0xfec29d844a8c9b) (w 0xf6c22746678756 0x6440f343db88a6 0x1f9e1e183b08d27 0xc8a3f6c3c70f19)) (q (w 0x8d4107824505e6 0x110425d48159216 0x63c28e88149037 0x35414881db0012) (w 0x804385481d812a 0x35414880951053 0x8742fa82a4905f 0x166c130881d0dc6)))) (q (q (q (w 0x63c37686d902be 0x20bc04a80d50012 0x15c28e89688beb 0x17d4383800900b2) (w 0x2402c88770e0a 0x35432286888beb 0x394148809503b6 0x205c2fa80071276)) (q (w 0x1423e45f5812a 0x76c2fa88890e32 0x1a72344c291012a 0xb842c14719858a) (w 0x17d44ac8688903b 0x17d6148809503b6 0x1c1c22a85131251 0x1c6c2a5857d0a42))) (q (q (w 0xc542f6865f0e62 0x874417851d0b36 0x1b642fa87650dc6 0x48c00480f901aa) (w 0x25408c86b30252 0x1d9437182911082 0x17d40f580950bea 0x1024004454b812a)) (q (w 0x20ce2f082a48d13 0x48c004840b0a35 0x17d43b281290f1a 0x21dc06a83c7012a) (w 0x1b622fac54b0e0a 0x1cf4453483581aa 0xf1c43b84510bea 0x229a2a5c54b0e0a))))) (q (q (q (q (w 0x17d61e388770c9e 0x12e2327c3c70a61 0xf21efc3e907be 0x9c29883e904aa) (w 0x87438283cd11e6 0x2042cd82a9042a 0x152c36c86f50d46 0x139425d403d81aa)) (q (w 0x1c1c38d83cd0abe 0x35436c825904c2 0x201c0c986ed0bfe 0x116c2bd85650afa) (w 0xa4404a82010d46 0xd6239ec82f0dea 0x184120873d05be 0x2fc2be857b0512))) (q (q (w 0x1dec2de8659017a 0xf42ec85df0bae 0x804351808108b6 0x7b42cd882f03fe) (w 0x57c06a86d90522 0x64c37685ff0016 0x7ac0bf86c10dea 0xf604a854b100e)) (q (w 0x14942aa88610c81 0x10e428a843f087a 0x18606a86d9042a 0x204205fc0810551) (w 0x242c118851901aa 0x1c1c13080608483 0x21f438284e50482 0xf4371890b0462)))) (q (q (q (w 0x35436c86ed0dea 0x7ac0c881930bfe 0x7442a58807012a 0xf62a58807012a) (w 0x1c1424083c30f19 0x1dec2aa83530a2a 0xc4c2f685e90ca2 0x98428d82e111a2)) (q (w 0x3e406a86d90b36 0xfc4275812b0dc6 0x76c277840d0e0e 0x48c09480090522) (w 0x152c4038095007a 0x90647c86ec80c3 0x201c277805b00c2 0x24095829103b6))) (q (q (w 0x25401e81230252 0x8743fc40618a96 0x1c1c28d87f10b36 0xbc417f836504f2) (w 0x3e406a86d905ae 0x4ac371829103b6 0x25409181290012 0x18401e84b108d2)) (q (w 0x17a43ca85968513 0x19d42c6435986d6 0x85429785350b2e 0x166c4688359062a) (w 0x10e6278836b0522 0x10e41ac88230e09 0x1b64148859b11a2 0x146c27684f101aa))))))))) (q (q (q (q (q (q (q (q (w 0xda41b1827900b6 0xa440ed80f90512 0x4a4004812b0dc6 0xf425880950246) (w 0xa262a5880700c2 0x166c46888010625 0xb8423480f90522 0x4ac37182890dda)) (q (w 0x152c0308095007a 0xdcc0fd86c0807b 0x1602030c291012a 0xd4c2fb82898cd6) (w 0x35436c82610b36 0x74322431380c2 0x35418982d70f76 0x254148803d03be))) (q (q (w 0x20aa189c7050a2a 0x18418986e31026 0xf403a859b04c2 0xc4e38280d50db2) (w 0x20342aa87ef0b09 0x145441585d910c2 0x260c44281b486b3 0xbfc178847710b6)) (q (w 0xd6412c836906ca 0xf40ee80750dc6 0x35436c80950522 0x7c43941b5900e) (w 0x165a17fc4bb096e 0x154276843989e2 0xa4404a81dd0012 0x10f61b58807007a)))) (q (q (q (w 0x10f400e83950649 0x7741b4836505de 0x1a0418986ed036a 0xbfc23485850d1a) (w 0xf4148809503be 0x163a21ec7050a2a 0xc9425c8329097a 0xaac0048215003e)) (q (w 0x19cc21e825900a6 0x1614337868d0bc2 0x1b6403a859b036a 0xbfc23b846901aa) (w 0xf4148809503be 0xc4c37687050a2a 0xb5c30141b5900e 0x35418986ed036a))) (q (q (w 0x254148803d03ba 0x233427641b58a8e 0x176c33b87408627 0x1b8c25e843d9056) (w 0x7400f83270972 0xda412c80530012 0x1b640ee807505ae 0xbfc23b870501aa)) (q (w 0xf4148809503be 0x10f4371443f900e 0x1c1406a86d900ea 0x10f625e803d0522) (w 0x10f41928329101d 0x7400f84b9097a 0x11a412c80530012 0x2540ef82ff08ee))))) (q (q (q (q (w 0x10fc403803d0522 0x1a0441e8594887b 0x146423485830d1a 0x10f41b2836b087e) (w 0x77c17f81b50e0e 0x254148803d03ba 0x13b42178560836b 0xa642ba443d8802)) (q (w 0xb844688844887f 0x1b64148859b043a 0x74485448181aa 0x1204371454b902a) (w 0x3540da86ed0a96 0xbfc23b84690e0a 0xf4148809503be 0x12f447641b5900e))) (q (q (w 0x7400f85328903 0x12dc1e186608a97 0x1842f345618976 0xe7438383650dda) (w 0x14c03a81fb0f96 0x1b6404686a3058a 0x77427684f101aa 0x2541488055100e)) (q (w 0x1540ee84ef08ea 0x254148803d100e 0x177e2cd87d68baf 0x14c42f3c3df0cd9) (w 0x23cc00f801d08ea 0x7742b084770012 0x77c0da85d7100e 0x6d61488095007a)))) (q (q (q (w 0x21921efc3df0a85 0xa440ef81dd12a2 0x150e04a803d036a 0x16422b0c2c51069) (w 0x14dc19985230902 0xa440ef81ff0d66 0xaa42ed86430cee 0x6d404c86a30ac2)) (q (w 0x166c41a821d012a 0x2042240c03d00ea 0x3a428c84bb0892 0x1204371864505de) (w 0xa440ef80d50e0a 0x2540da80a5013e 0x175e01e854310ce 0x24e429884890bcd))) (q (q (w 0x77c2eb83c7114e 0x219c0da8291012a 0x17ea2a1c543007a 0xe8c19245d7878e) (w 0x175c38284810dc6 0x6d414881df0a86 0x1f72240c095007a 0x6d404a803d0132)) (q (w 0x1bb41ce83628a87 0x1e34289858505c2 0xf1c0ee80d50616 0x2445380e908d2) (w 0x77c0da80a5013e 0x17644068291012a 0x120410a85430552 0xf403a859b106a)))))) (q (q (q (q (q (w 0x175e1d183228a87 0x229c07485430dc6 0x77c052809f0012 0x25401e81b50522) (w 0x145440887068a87 0xbbc38282150a4a 0x12ec22483b30a32 0x150c11c864501d2)) (q (w 0x27c240800901aa 0xa4404a81df014a 0xaa22a1c03d036a 0x150c32485e10ac2) (w 0x1d42cd88350d46 0x6d424082150132 0x7aa01ec095007a 0x220dac18d01c6))) (q (q (w 0x4c2240c1270242 0x150e001800703fe 0x13b42b0c48b08f5 0x10242f3c8c70bb7) (w 0x13bc07485d68bd3 0x214c42483da8bdb 0xc00381308bef 0x199c44d84668bf7)) (q (w 0x8c01088530fd2 0x1d6404a819303d6 0x17dc3ac45ff807a 0x176c27745f7807a) (w 0x13b2301c4090bb7 0x15c646d88cd0ae2 0xa4404a88410935 0x126e371803d0df6)))) (q (q (q (w 0x77c05285ed0f11 0x1d64429829103ba 0x24f22f6c095007a 0x214c227870f0fc6) (w 0x21242af85ed007a 0xf412c82610e0e 0x254100849b106a 0x77c2eb46418522)) (q (w 0x222ebc0950522 0x7ac09381210c06 0x1dec1ab815f0bae 0x177c15382d70bb2) (w 0x20d43ac88530b36 0x126c030803d105e 0xc922ebc641012a 0xe8c0ed8817004a))) (q (q (w 0x214c14883db08a6 0x25424d803d0eb2 0x25122ebc5d700ea 0x16dc1528353042a) (w 0x154c32a85df8bc2 0xa442cd83a30ace 0x126c030882f106a 0x101c38383f10c82)) (q (w 0xf442987590bae 0xc84093851e80c3 0x3a4191449b864a 0x126c438894d0012) (w 0x214c27684eb0812 0x18437680950326 0x7aa2ebc03d0eb2 0x96403a8369063e))))) (q (q (q (q (w 0x180e10a82a50552 0x4842048561118d 0x17da2b0c3250936 0x21bc38388490bda) (w 0x180c2ec879509e2 0x64c42985d70ac2 0xf403086ed0eb2 0x166c04a8835105e)) (q (w 0xc7c3c281ea8bb3 0x17641b5836305de 0x1e1c2eb856110e2 0x1bb404a819310a6) (w 0x158601e875900c2 0xbbc18d882d03d5 0x1d6404a819310a6 0xe541b145d7807a))) (q (q (w 0x64c14885610bae 0x1d6403086ed012a 0xd643f84395807a 0x101c22487070a36) (w 0xb5c074825909de 0x20d406a836306ca 0x1d6403086ed0326 0x1e1403a83950dc6)) (q (w 0x1e1c04a8853014a 0xd66148839d007a 0xa3413f80070bd1 0x23d2146c19306d2) (w 0x214c06a828d01c2 0xd640f585f7072a 0x25403086ed0326 0x17fa06ac03d0eb2)))) (q (q (q (w 0xf6c204851f0402 0xb5c12c87170e0a 0x3e406a836306ca 0xe54371835903d6) (w 0x20bc03086ed0326 0x1d644298291012a 0x1c1201ec835007a 0xdbc1a94061843a)) (q (w 0x17e204ac38905b2 0x5ec0f340d58782 0x15742128562851b 0x20404586988523) (w 0x1b2c03e869e86b3 0xedc222435986b2 0x109622d857c872b 0x11261c9838f0d8d))) (q (q (w 0x1b8a2b0c08b0b8d 0x1b4066406180c2 0x157421f83648baf 0x218c2e5443f8522) (w 0x17562d485d48bb3 0xb24109426584ca 0xda22f6c2cb0bd3 0x28c0f445f78326)) (q (w 0x1dd436345f9822a 0x180e0c6879e8bff 0xae415b805111a5 0xe441c686da8c83) (w 0x192617883628c8b 0x1b1232ac18f0011 0xbc41af44498892 0x199e2fc86d88cc3))))))) (q (q (q (q (q (q (w 0xd92336c2690425 0x24137866f831e 0x1bb43d086670426 0x199e371838f0712) (w 0x19022ffc6450bfd 0x9a4322c36512f2 0x199c22485ff0426 0xd1c1d083970746)) (q (w 0x110a224c341068a 0x116c1f985af0c2e 0x62c0f546178b36 0x8d233ac10f0ccf) (w 0x7a441886c58152 0x1b1600e86c48e2f 0xd8239ec8f1079d 0x91415b43038606))) (q (q (w 0xc40ab47418496 0x1d6605181ea8063 0xa4e134829306c9 0x1bb2181c2fd0605) (w 0x1a5c17f47758f56 0x1e26095876c8f0f 0x1eee36c838b0ee9 0x1eea362c8a70d89)) (q (w 0x91436282ff045a 0x39c07283270f12 0x11f217fc12b0012 0x1443b646c5875a) (w 0x1ed217fc12b05fe 0x243217fc2ff0256 0x144854789800a 0x1db23ddc12b05fe)))) (q (q (q (w 0xbfc09587bb003a 0x1eee04e800885ff 0xe2437147cb8146 0x138a17fc2ff0faf) (w 0xbfc37647dd82f2 0x48c094865485ff 0x1fbe17f81e903ce 0x1fba271c18b09c5)) (q (w 0x1fbe17f84e30f96 0x1fc643e80250881 0x1d623f7c3a30fdd 0x1fdc0e847598252) (w 0x64c3ac800908ee 0x223fbc27504e6 0xd923fcc08d0126 0x64c1b2480183ba))) (q (q (w 0x203e00f881a900f 0x12da324c8050c91 0xe3c371481188fa 0x14c1b248138db2) (w 0x206a40ac18f03ce 0x64c0f4801f09c6 0xbfc1d1812903ca 0x20ae17883689047)) (q (w 0x4ac0f38053100a 0x208c004818f03ca 0xbfe17f83a309c6 0x1896263859b0c49) (w 0x20160f3899706c5 0x208e1af80e10cc1 0x2012416c5150dc9 0xe3c36c4805902a))))) (q (q (q (q (w 0x204c2fc86b2905f 0x20ee1c886d0906b 0x20d641a883d8dc6 0x2116004818f03cd) (w 0x78e0c5810f03c5 0x1f2c4094845908a 0x211642287a11093 0x84c1bc82ed06bd)) (q (w 0xabe15782c90596 0x116c43787b90885 0x20f442286b28f73 0x23241b14835906a) (w 0x5f43e581e6908b 0x9d420847cb9026 0x212642481e68823 0x1d1c425c02103d1))) (q (q (w 0x1bf2426c0090146 0x28c0f481290c4a 0x213437380090e06 0x64c0c788351026) (w 0x198c26e46259092 0x1f7c1f9845b0b5e 0x1bfc2cd86f50d46 0x1f2c0f480230c3e)) (q (w 0x21240c9818f02be 0xafc05186250a8e 0x192a312c813059e 0xe9a325c3f308b6) (w 0xaec1ae80210eda 0x28c42486250c82 0x21240c780091026 0x18940c581e68c4b)))) (q (q (q (w 0x1c42b87f48cc7 0x1db60c588448dfb 0x1c1c35183f30f71 0x1f7c2cd80750f1e) (w 0xdac04b829d0dfe 0x9d437e876d06fa 0x62c40986630152 0x23241b446638c4a)) (q (w 0x1896312818b0cc6 0x65427780e906c5 0x1896312883c8cc7 0xaea3b6c5670da9) (w 0x1f2e2a587b9845e 0x20d600d80210575 0x8fc17c841f07ad 0x16542c98577050e))) (q (q (w 0x61c27642878af2 0x16c2ad43d7881a 0xeac23245778aba 0x15c1b1446388c6) (w 0xaec029828088cb 0x211629b85788b27 0x2126104803502ad 0x1a2a426c3f309b9)) (q (w 0xfa42a2468b8ace 0x214e130855087d3 0x1cce28a87330b39 0x151242bc44902b1) (w 0x131c35943e587ca 0x1fbc42fc6fb10b3 0x27407480088fdf 0x1d943ac84b70646)))))) (q (q (q (q (q (w 0x14c15b48638256 0xc8407082f290cf 0xe943204869864a 0x2404e805703d2) (w 0x12dc19280e70456 0x1fbc42f812b10c6 0x1f5c1c686d1097a 0x1eea3f7c38b0db2)) (q (w 0x7fc42b81e901b6 0x45c19283230456 0x1b6422484bd0dc6 0x1b441c583890fde) (w 0x2843ae4389871a 0x1d7613b876a8893 0xaea3b5c8670575 0x1d923ddc24f0492))) (q (q (w 0x105438747ef8f56 0x7bc48b48578756 0x1f5604e87d490c7 0x199c004818f03d5) (w 0x13c427587de8ccf 0x21c61f0803890cf 0x57200ac0150071 0x20c2d5487381de)) (q (w 0x13c21348878c12 0x2226283893e884f 0x2412447c50b11bd 0x142c3ad489187c6) (w 0x1d6e28489008a17 0x1122287c50f1259 0x6c3c344498006 0x1bf60c686fc8f0f)))) (q (q (q (w 0x2ca2efc38b0bbd 0x142a058c0b10006 0x141c4a040b3871a 0x143e1c8850e8a17) (w 0x187a255c0070955 0x141c3df461f8152 0x141e28386348f7f 0x68231ac5150a41)) (q (w 0x101c1ed41a18006 0xcfc19d82129173 0x232609082ea918f 0xc8c00480e910e9) (w 0x1411a48d185fe 0x9b428d423585e6 0x234e0bc894285e7 0x8ac32080570011))) (q (q (w 0xbfc191832501ca 0xedc313875a91bf 0x1d6e02b86408c4f 0x15123e1c59b0f85) (w 0x231a476c52b11e2 0x23d619f88ed05e6 0x240615b87d7064a 0x6c28f88f50641)) (q (w 0xaec15b876b1202 0x159c2a848f58fae 0x14dc2c886730fca 0xe3436987cd0daa) (w 0x1bea2c8c3290712 0x3943da47e5876e 0x1f5c0048121064e 0x23d413685910146))))) (q (q (q (q (w 0xadc12c82bb0ed6 0xc82193c7d7118e 0x1f5c1938325132e 0x1c92193c76b0576) (w 0xedc22286190cee 0x1a8c3c786fb08b6 0x1d41c4838b0b36 0x17242f883388b23)) (q (w 0x17261c686d08673 0x250a2f8c8c90425 0xa3230cc12111fe 0x27443d428d813a) (w 0x8ac30c80090f6b 0x1cbc3f286f490f7 0xca410a83890a6e 0x8b4110871705fe))) (q (q (w 0x1f5c193887b063a 0xc9c11687050b92 0x142c37f431d8fae 0x1ec446f818d0df6) (w 0x2432381210c52 0xae41d9805b0a46 0x1bd43c789711102 0x1c6c38286a308b6)) (q (w 0x8ac10a83890716 0x8043eb8327045a 0xf4a285c455063a 0x15c229870f0eca) (w 0x231c464471780b6 0x215c3f2c26d0426 0x237c0c6822107a6 0x1c5c004812103d6)))) (q (q (q (w 0x8ac11680a90572 0x187a1e9c7d7064e 0x7ac0c683d30fca 0xae438b80090242) (w 0x8b411582210152 0x23421e9c7d7064e 0x182238bc121000e 0xf6402284a308d6)) (q (w 0x107409c861d0c52 0x1cbc29187c30c8e 0x1acc37a86fb076e 0xe242cd871b0e0a) (w 0x8ac10a8717019e 0x7fc3eb8327045a 0x1161e9850b063a 0x27423e88170ec9))) (q (q (w 0x21d425c88d10912 0x33e116822b0256 0x1d941e888170d89 0x2740958875019e) (w 0x8b411580090df6 0x1141e987d7064e 0x3e440b81ea808b 0xedc31387c30dfe)) (q (w 0x1c6c38286f50b22 0x8541c480450932 0x1f5c193822b045a 0x1b4418e820107a6) (w 0x1161c586d9071a 0x21a2067c38b0db1 0x16c13d41398452 0x23a218ec55d0ab6)))))))) (q (q (q (q (q (q (q (w 0x238a193c5a70b9a 0x8ac00443d18f2a 0x7a41cf85f10936 0xb24165878f0902) (w 0x1f5c1c586a308b6 0x11416780cf008a 0x1c6c3e1438b819e 0x3e437d8705042a)) (q (w 0x1ec43b287c7057a 0x220443c83b300b6 0x1a8c22d86f512e2 0xe241c5809d059e) (w 0x115406780450fae 0x1a8c22d86f48717 0xf4e0508008873f 0xe2e1c6838b0da1))) (q (q (w 0x15d21c6c96f0cb9 0x15f2148c55d0522 0x11415f8389071a 0x1cf429943898716) (w 0xe361d281e68717 0xf6637f88890df5 0xe9419282b103d1 0x33c02287d70742)) (q (w 0x1c6c1c4441d8b92 0xe263eb80cf045a 0x27415e80570719 0x48406780450012) (w 0x1f5c2e4841d024e 0xbfc19140458712 0xe2613a8644819f 0xd8a1c6c0510159)))) (q (q (q (w 0x195c1b1441d81be 0x12061bc82110fb2 0xc22244c3370efd 0x11542d744a38b0e) (w 0x164617482128a17 0x25e41b280590335 0x172629b858c8b37 0x19122e6c9750a31)) (q (w 0xe9431245f1874a 0x191e1ce86248c4f 0x5860b181610b55 0x16ba0b1c4910b0d) (w 0x1642248c86f0cd2 0x244232ec2d105a6 0x6c19246698606 0xa5c2ae46c5803a))) (q (q (w 0xb1434c47178522 0x1cf609283228e5f 0x1dfe029805b089d 0xc8c19282290b21) (w 0xd0e1a185968f1f 0x25d23e1c4550889 0x1f5e13a87c78596 0x235c29f84c30b15)) (q (w 0x131c082872a8fcb 0x1d0410944c78666 0x87436e472b8606 0x59435f47418dee) (w 0x1bd41f986fe90f7 0x1141c786da918f 0x21ee0bb887a9193 0x1abe08680ff0d5d))))) (q (q (q (q (w 0x234636d82610dcd 0x1c246fc0f9096d 0x1c60e381c10096 0x1ada3cdc0450f35) (w 0x1aea47ac16d02ee 0x40436f48ff82ce 0x1a8a357c6af0d56 0x20cc2e541f383e6)) (q (w 0x20ce022859c8dbf 0x22b2480c10d0629 0x6c0f248ad808a 0x242e2198574920b) (w 0x44c486c11d0011 0x246620e8008922f 0x223a492c08b0de9 0x18a41ec49298b86))) (q (q (w 0x2076236881c925b 0x1c2249ac3930da1 0xaa43b086e7043a 0xd8418c82b68e13) (w 0x24f622d867c9273 0x163249fc21511d9 0x20140f247358e6a 0x1c5c14c8644900b)) (q (w 0x250613a855d0522 0xc924a2c03d0e51 0x16524a8c2310236 0x8bc46249598ace) (w 0x25a61768362918b 0x8543cd496f8302 0x14ac3dd88ec92e3 0xcc419685ac9307)))) (q (q (q (w 0xc8400f851e930b 0x94c3dd876b0e9a 0x8b429988ed049e 0x5e43cf46058c0a) (w 0x1d3603a892e82f3 0x22a23cfc36b074d 0x19442a847bb901a 0x1f5c4bb8644925f)) (q (w 0x28415c498b84ea 0x2656203896c9327 0xaea4cbc08b03a9 0x2022115c6c50456) (w 0x10244a6499982f6 0x22d620388b4933b 0x17a22f8c39d0be1 0x17a628c898b0fae))) (q (q (w 0xdf40be81fb1009 0x267e0b9859e9317 0x26862b3892f1065 0x22024a3c9470b95) (w 0x1372440c3f108aa 0x255a2a6c5990a9a 0x1d415d495780ea 0x269610a82b69347)) (q (w 0x1e6a4d3c10b0b3d 0x217c39649a5934a 0x1143db49a9807a 0x1c3c4c8844e8f6f) (w 0x26ae17088ac9323 0x26b619882170621 0x26be15581cf062d 0x169c4cfc16f133d)))))) (q (q (q (q (q (w 0x26bc1b8821b042e 0x17844578353012a 0x1142e585b70bde 0x269e08389a69363) (w 0x176602282610bb1 0x16a24d9c63b11d1 0x26ca4dac0870106 0x1abc36649b38b52)) (q (w 0x211c02b83da8d9b 0xa5c2af49b78ac6 0x9841a949b98516 0x22a443085549377) (w 0x88443449bd8a2a 0x270604580b2937f 0x75c10a80f90649 0xcf619e88729387))) (q (q (w 0x55a4e2c0551371 0x11b43b849c787ce 0x29c3dc477185ae 0x27261d9844c8f73) (w 0xe24e5c0a70579 0x36c17849cd87da 0x1abc08286a8939f 0x22c0eb46a98932)) (q (w 0x1e424e9c10113a3 0x1440cd4791843a 0x3e44c3832493ab 0x25f24c3c5c70b96) (w 0x9bc1b2497d8b6a 0xc002819a93af 0xc00281a28337 0x17762ee82aa93b3)))) (q (q (q (w 0x276e0c281810011 0x9ea37cc5670df1 0xa2c10949dd8fe6 0x278610e863493bf) (w 0xb524f1c23311d9 0x1b224f2c20f0422 0x1a7a4f3c6e90116 0x232436c469f858a)) (q (w 0xdcc3db48c98c4a 0x27ae0f886c093d3 0xaa24f6c40d0011 0x20435049c39386) (w 0xb1415449ef8de6 0x3d24f7c6a113de 0x27c60de81c3092e 0x81c4f9c2d1074d))) (q (q (w 0x15f429f857a93eb 0x83c09c851893ef 0x12ec012887493f3 0x108c02e4875864a) (w 0x27d61c289f493f7 0x149e19285270975 0x12e24fec92b0971 0x94601d825107d6)) (q (w 0x1f435081770d39 0x21da4ffc1d703a6 0x61c2744a018122 0x27f61e389fc89d3) (w 0x1142493c40b124d 0x26743c04a0387ca 0x1ce41f288cb120e 0x23b41e3891f1256))))) (q (q (q (q (w 0x15c62038570933b 0x120209cc20f0271 0x1194004448185d2 0x119617487d906f2) (w 0x149a3ecc9030425 0x1642b188970882 0xba413c87d9032e 0xbbc19282310012)) (q (w 0x20dc00442e98646 0xe9a220c90304e2 0x12e2293c37d040e 0x5dc37947d9878e) (w 0x75c0e9808b13ce 0xf742684837926a 0x702268c4b70976 0xb041054a05840e))) (q (q (w 0x8c2578892940f 0xa5e14b82d49127 0x28261028973074d 0x268436f8513127d) (w 0x444175493f84c2 0x230411a886885d7 0x13402b81bc846b 0xe0c077829104f6)) (q (w 0xb4c4ee82909417 0x27d450582350066 0x1afa11ac5190412 0x1d3235fc62d1146) (w 0x159c341474d88aa 0x261e03e898693bb 0xc843d280211231 0xe9c4fa865d0f1e)))) (q (q (q (w 0x614405491986fa 0x23ec0044a0b84de 0x8a4127852a91f7 0x202c0c28008941b) (w 0xdf41d382130516 0x146c506829d0902 0xdf410283a711f6 0xe9a240c3410fb6)) (q (w 0x22405c37d040a 0xdec4f948fb84f2 0xd044a8848093e7 0x283620580088903) (w 0x79a507c6c50011 0xe9c0bd82d5138a 0xb560fd89730012 0x126a349c08d0d25))) (q (q (w 0x235224dc0090462 0x4ac0f449c5824e 0x186450747f98ff2 0x283e0f281e900a2) (w 0x17d2508c1ff022e 0x24ec0044a13813e 0xea49dc051015e 0xee06280c907ce)) (q (w 0x4ac0f2893b03d1 0x285e04f81ea942b 0x33a14dc29b1215 0xdfc4b740cf8256) (w 0x5e60fb81789217 0xd520fbc30b0d51 0x1141ab4355808a 0xd4e022835286af))))))) (q (q (q (q (q (q (w 0x1d8231cc0450c71 0x14341ca46a9808a 0x7e60fc8998872b 0x218a20ec0e10839) (w 0x14344e947618722 0x1e461c787908a1b 0x1c22431c045115d 0x14442b04709808a)) (q (w 0x158602289468a23 0x2402457c393135d 0x11440f43918722 0x24061c789ac903f) (w 0x26ea284c5091099 0xe4c286484d808a 0x14461c985108a1b 0x104a4a3c0550bcd))) (q (q (w 0x1fd423d848b075e 0xd9414583b88827 0x5f41be81e7074e 0x5f41be88048773) (w 0x6c4a3800892df 0x64c0f381e51286 0x79418d8362928f 0xd9218dc17d06fa)) (q (w 0x1b140048053073a 0x1d94095832305de 0x64c3f887ee9333 0xbbc4cc812b03ba) (w 0xe8c09583250646 0x2666145827e8fe3 0x1c1a4d6c12b141d 0xf4431149af8ace)))) (q (q (q (w 0x1c1c2f387df07b2 0xe741b2827900b6 0x1bec0ff885903f6 0x49c00481db01f2) (w 0x14fc2ca41218242 0x19dc3ca84f90b16 0x1a444548343066a 0x49e02283730e5a)) (q (w 0x1e5405e81af11c5 0x1a54332865b0b7e 0x1bd41cf80810af6 0x159c14e870b0d46) (w 0x1c1c44a86fe8103 0x145423686f508aa 0x160c212857d0766 0x1a3432f85230a42))) (q (q (w 0x162c339867b0e2a 0x275a05ec71b0e0a 0x1e3c118849b0eea 0xb5c1778215017a) (w 0xe8c1ce8323064a 0x80438586a30242 0x216409386ed053a 0x1b040ff86b30df6)) (q (w 0x20342a440bd83f6 0x1f44e141218f7a 0x6be14e86a30e16 0x76e0f683410412) (w 0x21c041847111b1 0x14f40eb84a5094e 0x22fc2c581010a1a 0x1ca433988590d66))))) (q (q (q (q (w 0x1a440cf85cb0e8a 0x1e0c3a281db07a3 0x1b440f6859d0b96 0x2f605e89350df6) (w 0x159c47181ab0b29 0x1e0c2da81ae8a1b 0x24d4368859d0e9e 0x98416286a68a43)) (q (w 0x79441887748a47 0x188437a83d901f2 0x1c9431b8673076e 0xede37d86ff08da) (w 0x7940f486c50ee9 0xedc42f81170682 0x28421dbc34b128e 0x22fc42f85498682))) (q (q (w 0xede1db86ed008a 0x1a0432d850b0a0d 0x7d404088e30242 0x1c2c35186c10fbe) (w 0x48637f846d053a 0x1c1c090831b0771 0x1dc41b44121853a 0x63c40a827906d6)) (q (w 0xda630c849a8637 0x2014339815f1185 0xda41948397111a 0x25bc3ef431b8636) (w 0x217c35981210636 0x1bec37f846d017a 0x7940c783688243 0x251c09081170682)))) (q (q (q (w 0x45e05e83b70e0a 0x4e416a893f0e0d 0x49c19486c10c32 0x1c2c42f86b31352) (w 0x2f41db87050f12 0x45c3768045053a 0x23400441178a92 0x2364e281e71286)) (q (w 0x1b0446981f90011 0x205c37f846d0efa 0x2364e2808d0eea 0x45a090c8dd0dfd) (w 0x23605e86fb011a 0x1acc080892d0e9d 0x24d437d86d110be 0x90c4604117811a))) (q (q (w 0x1b0416b84810642 0x18c4335888f0b06 0x1bfc236874f0d22 0xa741d386fb0da2) (w 0xd0a0fcc341126a 0xdac1be82d58fbe 0x24d405e811703f2 0x4444341f9811a)) (q (w 0xf6425481d90986 0x106c279832301f2 0x137c26d82d705ca 0x1bb40bb846d0b06) (w 0x16d437d86d10dfe 0x1d3c0cf866b0f7a 0x23449a86911152 0x45e08b834103f2)))))) (q (q (q (w 0x7bc38d89190d81 0xf442c5832903e6 0x1bec42f86b31352 0x25920fcc7290ce6) (w 0x1b0412c82e586fa 0x148403e81f1054e 0x1b4414e86a30e16 0xc6e49a859d0f06)) (q (w 0xc84460823108c9 0xda6169865d0426 0x89c38388ef0011 0x165410984f10ace) (w 0xe9c1b583790686 0x1a0418d89f306d2 0x7e439483410fb6 0x24d405e829d0da2))) (q (q (w 0x18b20fcc117011a 0x107c4fb422783de 0x1a0c1d384fd057e 0x11ac10987e50706) (w 0x14f425289f50272 0xcd419b86c10e36 0x162c08081f30652 0x1acc1e889a9024e)) (w 0x1ca4339865910be 0x4063768691033e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,900812294585450633),(24,65289410570967669760229511),(29,435805674616520401644369838214),(30,95),(34,516155),(48,126456051392551),(56,544755279439118145865691332752),(64,7600707135541703082013),(70,963870936242307119),(74,1414162722278776874),(88,927837191354318991),(89,10551947470165694996494),(94,963870936376524847),(95,91276814245717717129936913),(103,968374537145278527),(106,1040450824827379878),(107,534854176828936409132123234440),(108,8117414157133615882380),(128,291312614347302468242170225359625226936351),(139,981902378792632367),(144,208921839493149),(156,1040433780853498025),(176,1841989291971141638),(177,2007257),(188,87421711753363),(205,981871590655615111),(206,981886983952629915),(208,981886983818403975),(215,50184158065644466706212941568409862175),(218,986404327542382734),(232,986406526565638286),(237,6125995857319572493612755601186847),(241,6899802946929194852494),(249,79167052046361),(251,711652309847171095),(252,963873136876175407),(261,222104838832168),(275,86441664356061265778647062),(277,828762948562706567),(282,4766935765498053662707839245951121),(288,819748601005752378),(296,64986588856281901023961222),(306,17531121683048928624328710),(323,114861530153473962161111097),(324,28253634610),(326,788217906391654539),(328,129207784276138),(329,842269349196808334),(331,1067450430144184464),(333,1941645),(343,6899879516919020281999),(362,981870486982475836),(367,17833685210871661313736710),(370,120409073991837),(371,14757656497436332810258),(372,581901641863153700030205198486),(373,828762948898070675),(377,124806315221163),(381,15532428756830967447572),(383,118209916428351),(385,102816753819818),(393,1058470171944501402),(398,8707921672960638042284),(403,111829549483492577735180328),(412,2103172047373022330904),(414,65288746582760457151651976),(417,51683221028924),(420,101717040799896),(425,1414163272303001642),(426,1414163272303001626),(427,1414163272302936090),(428,927828394320977935),(452,1058449279075877039),(453,8523413693231168536710),(454,7600770212331275804806),(456,11437373169657520111647),(458,12322888959833724805134),(463,13825605713),(468,222656742391880),(474,26297235985448724523532298),(479,96218408820878),(489,932341339932188806),(491,1058466873409249419),(492,1540350933690155030),(493,986402131404865678),(495,128108541436054),(498,15638077608),(500,15638143144),(508,32039633624114613744893962),(520,71032730812578761746538634),(521,70730241085243671794827402),(526,103366643605651),(530,1657381842778980369),(531,111611974123661),(536,986406526632845459),(540,25503178812),(542,8670987648569556943002),(543,1058470169796755610),(544,8670987630975223218310),(548,7933036814229268979851),(561,14027440272),(569,103915392925853),(576,8523238035799982415919),(580,25390246441296929262764057),(584,481935743032721456),(589,8523224525001234464906),(590,69521315270132641979064454),(591,579425458483194356600140841094),(592,977373487780929670),(593,7822266265150013456532),(597,842273197621723275),(602,7933045819780329840787),(611,3837314614587719729177),(616,968390482211307670),(624,968361341193699466),(625,968376734960574611),(628,8117553796212875042955),(640,121510733349021),(644,12765628834750780792858),(646,208914390163483),(647,10551929453568162258958),(648,355810211233259542),(655,98416425255046),(656,55617339922251832002732064),(657,8633724777281293246507),(659,842274297200484497),(662,8560329705973257412745),(669,986403230916870298),(671,59930430832692),(673,7896026207201227104395),(677,127008760782983),(678,7708172336237054321208571025776666),(679,199018786078794),(688,423371354281426970),(696,8670987648569691291822),(699,129758144512139),(703,70730204160228680669446282),(712,842273747646120104),(713,70729023428980979902275750),(717,65893947393870761792094364),(718,28454928446),(719,213856219643910),(720,8486466158039661658246),(721,216055242899462),(722,218254266155014),(723,213308745809960),(724,222652312666118),(725,224851335921670),(726,224853617901608),(727,202317320814640),(728,121510666330258),(729,1058442130840731787),(730,3514655),(731,3547451),(732,1914089222441615402),(734,3514641),(737,2842911),(738,1396148323769171990),(739,3468267126628559273998),(740,25233776696),(741,28991799358),(742,1022413884181790889),(743,27985068082),(746,164378196393990),(747,62871706577752443885592712),(748,3948026603128125538351),(749,986405979695562898),(750,3468267134875634810894),(751,1072111691360620170398830813226),(752,3547439),(753,8671010166567827783815),(754,3187015),(755,66196584740194434405253259),(756,1058470719552651439),(757,932356186829086879),(758,12081045679),(759,3547447),(760,102816082641057),(761,3121467),(762,1040449725315334286),(763,986391134678106271),(764,788217906391621767),(765,963870386017198219),(766,87421510336535),(767,102266796490815),(768,10551929453568162258970),(769,986376289995923603),(770,127008761110703),(771,1058466873409683661),(772,224306009833544),(773,11585037195888474431514),(776,396364600662482975),(777,990912328907743437),(779,32342123337931753961693198),(781,3481935),(782,3514703),(783,70730204160225930347012234),(786,102816552321087),(787,102816552460351),(788,3514711),(789,3383643),(790,86441664356061815668711446),(792,3514715),(793,968361891486441614),(794,1612347497450889254),(796,1414180314733232157),(799,8633913992245169840270),(800,792729753094414482),(801,3449191),(802,846779546095444138),(803,103916399673407),(804,6936818046562150334610),(805,32644945142697761582694417),(806,1040455773166624934),(807,1044962121573064870),(808,3481963),(809,2974031),(810,842260551895761030),(811,1053937981860438171),(815,3481969),(816,56826413423925238221193362),(817,986399381686542483),(819,842260551560183942),(820,846779546699481258),(821,3449203),(822,842272098110234792),(823,846779545692659851),(824,8633918497494601515146),(826,842260551761551502),(827,3449209),(828,1053958323832209555),(830,481936842544365616),(831,8634058125577939419334),(833,59379936886846),(834,55616491349509745386070151),(836,986402131471908998),(837,481942341042176062),(839,27649736764),(840,28186492990),(841,986376289995858059),(843,1040449725516931207),(847,927820693310414895),(852,11142315338119512449038),(855,963870386016215063),(863,708167594684214036332414230550),(870,7896026205551489368087),(875,3468402267056396288026),(879,3468267135425726201894),(892,128656685768782),(894,8634062628074900676755),(900,747786514375139103323181146126),(901,11678122033),(902,14832836817),(903,113813011112078),(904,118761685925959),(905,91276186993368266130579473),(907,129207784317098),(908,837748699420827695),(909,1884265),(910,87421711663243),(911,1058459725644046478),(912,102260688543771),(913,119311441690777),(914,25233776728),(915,8486484160886587252763),(916,27716730942),(917,842274846889312426),(918,51682952593464),(919,711647909250457630),(920,3481959),(921,3948067154217207840806),(922,57180913385528),(923,532376786146502467953674535046),(924,127008761249990),(925,972895730972352647),(926,968375087236792467),(927,977397681265098894),(928,8486430115490425069607),(929,116562259992721),(930,3547423),(931,1058448728514674830),(932,91277699689437103546294314),(933,828762948495417479),(934,113804889907215),(935,28723363902),(936,87971601735822),(937,101167351095319),(938,968386083359498375),(939,8080642289268698595479),(940,968370137823658119),(941,792729752087707787),(942,1062978716488294539),(943,1040445877024710791),(944,86441664338046867269173273),(945,1044962120431952007),(946,968374535870169230),(947,202317387653161),(948,118211527385238),(949,96768768655499),(950,128653464543262),(951,932341340871843994),(953,3449143),(954,87421577379898),(955,120407060603014),(956,2842939),(957,3416379),(959,114363102224523),(960,1040449725382910154),(961,3481903),(962,716152614698401870),(963,7933045820878834753671),(964,1040433780786192519),(965,936862532081139847),(966,8523413684433464967302),(967,8523238036351483216022),(968,3800452647788931833870),(969,11437260581316103290902),(970,3416445),(971,932347937941610635),(972,213310893555784),(973,1396148323836420134),(974,788217906391629963),(975,101166882226237),(976,842261101920067731),(977,6826015962937036996744),(978,103366643826827),(979,842269349062525062),(980,842267148361449518),(981,102815008776326),(982,842269348257251467),(983,1062978718233223343),(984,932341340804694166),(985,6383294111765882896523),(986,792729752423358603),(987,1414163272303042586),(988,1040445325188653191),(989,24898158654),(991,3394610784962370650134),(992,968388282987126926),(993,12323366345242449592334),(994,990912328639307915),(995,127005338452137),(996,196819494158374),(997,1040455770549117063),(998,1053929181136314398),(999,15704318051),(1000,66196252509633430609363084),(1001,119857236664347),(1002,842269899086880907),(1003,1058472918575866025),(1004,1040450275608486038),(1006,968361891486474387),(1007,14631010397),(1008,15906513068),(1009,14295900304),(1010,13872442483623359578152),(1011,1040449725651321031),(1012,1040445877024571527),(1013,3468267126628559306774),(1014,69823804979453883109982342),(1015,7932942225441410891910),(1016,968376736504094879),(1017,6494024117452704669832),(1018,8634062630277010899082),(1019,8080642281020750913695),(1020,7932924198398517723281),(1021,64987400553562886739443847),(1022,8486484158686758821927),(1023,3039601),(1024,6936818038314403881103),(1025,968387732895285383),(1026,846779545021571226),(1027,986391685037899935),(1028,720663361889640587),(1029,842274297200484505),(1030,3416435),(1031,8043748772530420310151),(1032,8043753311868604825746),(1033,12215238719),(1035,120407194820742),(1036,8633913992245169733770),(1037,981902929555538066),(1038,1666381895745101879),(1039,1396148323836420118),(1040,990912328639144095),(1041,56826413423925238221193367),(1042,711652307833905182),(1043,66196326350660617758793871),(1044,95668317446193),(1045,6899902037667010003090),(1046,1035927977034801206),(1047,11677458487),(1048,932333094467453063),(1049,28454928443),(1050,96768768532615),(1051,47524322924691855586246767918727815190),(1052,129207784136843),(1053,10603716663),(1054,12215107647),(1055,10805829656),(1056,88521356812343),(1057,1058466322848465038),(1058,202317388111920),(1059,129207784038539),(1060,7969898747490334834833),(1061,752189109372567687),(1062,11585037196439035723823),(1063,96216797241383),(1064,1058448728581857422),(1065,13355929156955920621615),(1066,986406529451647123),(1067,8634058125027780444298),(1069,990912328639144083),(1070,8486322025257252274310),(1071,14362542169),(1072,3416427),(1073,423370803921633306),(1074,113810124980367),(1075,115459191160925),(1076,837770698043064486),(1077,1058466323049865370),(1078,11437733460926311882774),(1079,208914390679612),(1080,896308694488260742),(1081,65288783476248604570755208),(1082,69521167673662056447795350),(1083,1040449725315760270),(1084,114363102093451),(1085,981870484633411611),(1086,118211594215559),(1087,121510599164104),(1088,932341340804096075),(1089,118211594494102),(1090,120410617782426),(1092,1540281106246066198),(1093,85222285721734),(1094,206714024951833),(1095,1558295504352436253),(1096,119861197545673),(1097,119310837670039),(1098,1058466322915647686),(1099,15235342503),(1100,102816283861146),(1101,127007620407462),(1102,8634067138824709456076),(1103,986391685037965471),(1104,71032767710572707816292511),(1105,10551947470165694996502),(1106,70427603630808318149271692),(1107,1040449725517127830),(1108,27918057534),(1109,986376289995956366),(1110,423371354281492506),(1111,6288294709540321106910483858055195),(1112,3468267139824309649430),(1113,3468379733113528795161),(1114,1058466322915647623),(1115,932356186828890247),(1116,1058466322848104590),(1117,968361341193633926),(1118,15975159621249294188566),(1119,56631157784638),(1120,8486331036855090659496),(1122,1040455772629491847),(1123,119860592730187),(1124,100067236380735),(1125,1040450275608510671),(1126,129207784677578),(1127,129207784538314),(1128,8633913996085943459883),(1129,824246703410618515),(1130,720663361621205127),(1131,490938543704014888),(1132,30830486416546749686562822),(1133,1058470171944542412),(1134,208913316667421),(1135,118761685925911),(1136,972895731106177177),(1137,25502244956),(1138,981903480452710598),(1139,24832139314),(1140,1666526482799575090),(1141,24832139443),(1142,127008760987814),(1143,1058466873409495179),(1144,127008761258150),(1145,1040450275608019079),(1146,711654509138894875),(1147,6899902037117254189202),(1148,842273197286178962),(1149,1058448728246075526),(1150,1058470171944599759),(1151,6862891406993494630427),(1152,1396146124410445865),(1153,129205167038618),(1154,720663361889624199),(1155,1040451375187288265),(1156,1040450275608092807),(1157,102816485187731),(1158,968358042658816138),(1159,1040450275608289415),(1160,846779546498138282),(1161,53882378666046),(1162,65288783422205408773849233),(1163,118207768879242),(1164,69822365993791349700403345),(1165,53199119357155448965939336),(1166,986399382491603098),(1167,1044962122311327951),(1168,932333094467485841),(1169,1058466323519676623),(1170,113252852031503),(1171,1058459725174284427),(1172,1292583126337576989),(1173,127008761389254),(1174,1932164101271388182),(1175,1914089222441812010),(1176,121510599155912),(1177,83022926962826),(1178,10603716655),(1179,119861331779730),(1180,56826413437437686773571754),(1181,69823398966408086924943494),(1182,3948026613573687312401),(1183,571979076982296105656370200623),(1184,129207784399023),(1186,3383358),(1188,932333094467453073),(1189,15638143153),(1190,116009685147786),(1191,8117513248419844145206),(1192,1040432681274515591),(1193,1058448728716075162),(1194,96218408689806),(1195,96768767647759),(1196,25502244924),(1197,968387729405624455),(1198,1058448728715903115),(1199,1842004685268148230),(1200,1824007878944710662),(1201,102816485294234),(1203,1058449279075868826),(1204,846779546430816403),(1205,932356186829086859),(1206,120960977551507),(1208,1396207697665654839),(1209,12684951709),(1210,1040428282691272873),(1211,12685107368),(1212,103366643761299),(1213,12416549017),(1214,129660651740331165289259022),(1215,1040448076048335047),(1216,968388282986668167),(1217,1040455770481934478),(1218,224853953536044),(1219,3732416481538330180594455690862609),(1220,118209782145162),(1221,12550660253),(1222,1896072624640639014),(1223,128658364375238),(1224,995409330659524750),(1225,932341891634380939),(1226,1058466873409659027),(1227,708130115142863273691581767706),(1228,1053939631262097546),(1229,972895730300936330),(1230,8523413693780991475863),(1231,1751932692720738310),(1232,481939042507120682),(1233,96768768655375),(1234,93698245062271104039977015),(1235,1751930493697449994),(1237,423371354281533466),(1238,968375087236645023),(1239,1917037),(1240,28411933724469953783218207),(1241,111829549483491476075790342),(1242,1823983689688825871),(1243,8670987648569691422859),(1244,129206173704365),(1246,3948067154217476276266),(1247,6863017558368784343209),(1248,86441553765684210439553055),(1251,65289705903524282327285908),(1252,936862535503691847),(1253,932341341542989959),(1254,1049431081818857606),(1255,100067639189653),(1256,708130115142863273691581767702),(1258,8043492070650799079567),(1260,981886983952621703),(1261,102814874558598),(1262,58830181072958),(1263,98967926169768),(1264,13208350699117684908079),(1265,8523413675636835025030),(1266,99517682008208),(1267,7600896314764337471503),(1268,1414162722278580250),(1269,85764121813009),(1270,1058466322579603590),(1271,747781677786245809525953519654),(1272,465519862336850895076083253388),(1273,842274296999182481),(1274,101166680875153),(1276,1022419382344016041),(1277,66800715464475091397607563),(1278,1040455773166624918),(1279,47524322875161557932398246693529968662),(1280,8523364149786708156555),(1281,1049452525919731854),(1282,8117414155484147122321),(1283,1819482840048721960),(1284,828759099734991001),(1285,102815948316811),(1286,1058459725509836934),(1289,8523364149783822516363),(1290,571993284664942018605995917446),(1291,932332544376094859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514915,get4 s2514915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49e4f28383074d 0xaa4360821510d2 0x1c2c0d7807d03e2 0x220cfc29d0d46) (w 0x157c460840d12a2 0x159412c870705ae 0x16542ef860b115a 0x6be14e837302ca)) (q (w 0x304004811b02a9 0x46e0e081c7030e 0xf744a5831f0a61 0xc2419e8155046a) (w 0x238c2c380350e0e 0x46c27884ff0a02 0xbac0d786c101de 0xafc16882d30426))) (q (q (w 0xd04376829d074e 0x8344fc831c806b 0x254408880088237 0x157c4608323081a) (w 0x1584456825905ae 0x46c4b986c102ca 0x16542b285670e0e 0xd040cf803506d6)) (q (w 0x1bec36886ed0202 0x1a043bd87830b6a 0x22a42ce874f0b96 0x24d405e829d0e52) (w 0x7e408b84d3011a 0x23622d8394806b 0x159c49f88450e09 0x2f6419865f008a)))) (q (q (q (w 0x23b2080c2990521 0x22fc3824111845a 0x600082e6822f 0x46e35189eb0da1) (w 0x1a040d7c9590e0d 0xbfc49a41f18e52 0x8d60f786c083f3 0x11a421287ff0b05)) (q (w 0xc8c43a871b05ae 0x4ac41486a30dea 0x1c6c39a42998402 0xbfe16286a485cf) (w 0x1b0218dc60f0775 0x83c4df41218242 0x132446b8286863b 0xc7e19b83350996))) (q (q (w 0x1c2c35189870da1 0xcde0f6820703f6 0x1b0424d8a130101 0x33c10082ef0e0e) (w 0x2060f689350256 0x19344fe82491339 0xdd42d640cf923e 0x1a043048767035e)) (q (w 0x132c26484fb0cb2 0x1cb414189dd0e52 0x1b0435982130ace 0xdcc0f841af8e0e) (w 0x4e20f8c6c10dda 0x5941aa4139867e 0x28044c4424986e6 0x24dc4794283941a))))) (q (q (q (q (w 0x1fe40c9893b0f0e 0x4ac27181e503d2 0x1a8c385893c867b 0x26ca1b4c7070dea) (w 0xa9c0ea825f06a2 0x203407e80fb0d52 0x22a42e385e10e8a 0x5ec00440fb8b96)) (q (w 0x1e2409588d303ca 0xede48383b0872b 0x1acc38581f301f5 0x285207dc6d90dda) (w 0xcfc18e43b98f12 0xdac12c8352863b 0x10962c982b687a3 0xc941d982150f91))) (q (q (w 0x119608f83410972 0x1fc4235c0350db1 0xc7e18f86b2894b 0x14843ca865f0412) (w 0x1c6c08b88a90b3a 0xe8c0f6893505ce 0x129625286d90987 0x126c040809f06d1)) (q (w 0x8c417782e90fde 0x7ec19283230452 0x2061d1812b0402 0x33c28689970de9) (w 0x1d3c2da851b0e0e 0x23ea114c8a90f2a 0xb5c34b83610e7a 0x2034489858108d2)))) (q (q (q (w 0x3f40b042319152 0x1bd4045851103aa 0x144c28b80cf0c7a 0x1acc11485470462) (w 0x81c10485b50d82 0x24d436885210e9e 0xe8c1ce81ed0102 0x1b6423584a50a3a)) (q (w 0xca40fc82e68103 0x586232831e81fb 0x12f43ca86430cbe 0x45c45486910b3a) (w 0x3f44d6893505ce 0x1b640fcc7050e36 0x22118c46b0102 0x138c50982e99062))) (q (q (w 0x148218fc12b067a 0xa0c37a433d8236 0x1acc0f782290a22 0x3e4096811f024a) (w 0x1b0419e89f30f1e 0x148208fc6d1126a 0x120448c86b303e6 0x110208fc6d1023e)) (q (w 0x9c44bc836111d6 0x276c18c836283df 0x7bc28d81af0a56 0x84c25e8535121e) (w 0xcfc1cb858f0b1a 0x47c194833b0682 0x22a4348880d0cee 0x11ac040831f126a)))))) (q (q (q (q (q (w 0xa62040c6d90462 0x130c09081f10ae2 0x146407e81f9066e 0x1144548795006a) (w 0x3f604086d90dda 0x205c15480750ec9 0x20a41928121042a 0x114095878903f6)) (q (w 0x92208fc6d90dda 0x1acc36082270ea6 0x1b4429081db040e 0x1e0c0f683a3023e) (w 0x16dc3a785b51066 0x11445487950b96 0x48208fc6d90dda 0xe541dc87f90862))) (q (q (w 0x2624191412b8dda 0x157c2c6840d0652 0x13e42b282590a7e 0x16541ab82d705ba) (w 0xdcc0b282490686 0x16dc360812103e2 0x19dc45487950b96 0x48637680450d22)) (q (w 0xd440d7c8e711d9 0xaa40ec82a7042a 0x49414186f50116 0x4b602280f9025a) (w 0x1d404585f50de9 0x4b419282150552 0xe9c15f80bd0e0e 0x67c4fa82130706)))) (q (q (q (w 0x1d3c2da88330f06 0x1bb402288a9101a 0x1f407d40bd8272 0x1bb402286d90d46) (w 0x7640af89f081f7 0x1bd2092c0f9024a 0xecc1e380cd0f86 0x1d409284b904a2)) (q (w 0x243c07d806b0076 0xe5c3968213097a 0xca419d83a10682 0x4ac3688121017a) (w 0x3f428e8139023e 0x22a430d85b50f2a 0x11401a88330e9e 0xd604086d90dda))) (q (q (w 0xe8c11587a70be1 0xab41b0403b874a 0x19b449c40818642 0xcec1d0833f072e) (w 0xd8c3d2888a817b 0xb2c2c8808081f7 0x3ec19140818592 0xe9c115803b05de)) (q (w 0x147c192403b8102 0x8ac110876b0642 0x2f401d839b12ee 0x1d2c004403b806a) (w 0x1574136821305d6 0x15942b387070aee 0xb9c42f84bf050e 0x1c6c18e8519022e))))) (q (q (q (q (w 0x11439486810cb2 0xec01a86fb0dda 0xb9c25e81608103 0x1a0432c871b022e) (w 0x11434886430e52 0x20401d86ed0e0a 0x1143dd85808103 0x181416b85130dda)) (q (w 0xd4040822d0642 0xca417340818076 0xec37680450102 0x44417982b68077) (w 0xcfc109803b045a 0xd4040833b0742 0xee22a89c8806b 0x25b2040c1fd0f41))) (q (q (w 0x55205ec407119a 0x6f207dc0ed0406 0x12840aa40fd8406 0x12f446f411182b2) (w 0x47e38b82b8822f 0x48602c80510b41 0x2252092c49d0df5 0x203a095c4070a76)) (q (w 0x65c2f3412d800a 0x12340ab4139800e 0x67e23b885a82c3 0x1b2c35e82490dd1) (w 0x227420684e683b7 0x7c6234858283df 0x23520fbc1f70d99 0x45441841f98252)))) (q (q (q (w 0x8863af800883fb 0x1b9c35c860b0db5 0x8a6139885c844f 0x7aa115c84703cd) (w 0x8c6094822d814a 0x55c0ad830501ed 0xa0e215855a84a3 0x12e214cc423081d)) (q (w 0x1b42173c01f0036 0x140a0f9c6b303e6 0x1772175c3ab075a 0x1d52177c03d043a) (w 0x44c0ab42f3878a 0x223c365430581da 0xf343b1431d8d7a 0xf341178532863f))) (q (q (w 0xc8e1a3880a8643 0x18e2192c03d0dad 0x74a19bc8dd0be6 0xf40eb41d3807a) (w 0x75601e81d483af 0x13720ecc03d03b1 0xf426d433b807a 0xcfe01e84d8867b)) (q (w 0x12a21a0c03d094d 0xf426f4351807a 0xe5601e844286d3 0x111a1d1c03d0889) (w 0xf42e343b9807a 0x103e01e872c878b 0x22c2220c03d0c59 0xf44594443807a))))))) (q (q (q (q (q (q (w 0x111e01e85ca888b 0x22a2232c03d0d21 0xf43a7446b807a 0x126e01e859c8903) (w 0x1faa24ec03d10c5 0xf434544a1807a 0x129e01e8732894b 0x22fa254c03d1225)) (q (w 0xf43b044c3807a 0x136e01e868289b3 0x22b21a1c03d0685 0xf449e44dd807a) (w 0x139e01e89a089bf 0x176227cc03d0a99 0xf433e44fb807a 0x140e01e89b089fb))) (q (q (w 0x1b7a283c03d1379 0xf43c8450b807a 0x144601e85608a1b 0x2772290c03d1355) (w 0xf416a453f807a 0x152601e86be85ab 0x20da2a6c03d13fd 0xf401a4561807a)) (q (w 0xf601e89d0806b 0x12022bbc97d0901 0x18a41a0457d8c62 0x1abc0fb86c68683) (w 0x162e00e823683ef 0x163e0e988a311fd 0x164613a859b0ac5 0x6fa096c01b0259)))) (q (q (q (w 0x22c1d1459380ca 0x16b623b88a68b3b 0x16fe0df870d02b9 0x171e0ab870d0199) (w 0x7642e5c745088d 0x17760c7895c8bb3 0x11aa2efc42b0abd 0x1c3ad45e78f2a)) (q (w 0xc040a580f48be7 0x1340e281c30926 0x614003836506c6 0x52e130849c81eb) (w 0x2252249c1ff03c9 0x1c4a1eec3e307ba 0xf8e0e48935058a 0xf4a2d8c5b1096d))) (q (q (w 0x15fc22943d39396 0x65407187f48aff 0x23432985508c0b 0x186611786668c17) (w 0xcfa192c46d0649 0x11b41b4462188da 0x170e2e183688c47 0x4e613f805b0271)) (q (w 0x18b6003805b1055 0x75209cc13904f9 0x143436d463780fa 0xcf231cc7090dde) (w 0x163c375433d88da 0x173c23545498a92 0x7622e7c46d0b1f 0x10ec1a846538116))))) (q (q (q (q (w 0x136221dc36903b2 0x179c43744d982ce 0x16e62dc849a8bcf 0x191232dc37d06c9) (w 0x1976134837b0592 0x1a3a32fc6510935 0xada332c567128a 0x25fa2c5c2b90b16)) (q (w 0x1d0c227845107f6 0x19b611789ca8ccf 0x16e233dc61d0901 0x195c1b045b987e6) (w 0x178431c465786c6 0xaac29187188cfb 0x115c30445238552 0xd04240445788b2))) (q (q (w 0xdd41bb85a68683 0xdde314848086eb 0x111a22cc65f0aa9 0xdcc29045558cfa) (w 0x191a32fc1650c13 0x38406f8363006a 0x226443385968c8f 0xdac323846b0f2a)) (q (w 0x37c07086ed06c6 0x9e447b464781c6 0x22f422345dd8bba 0x1276170849c8cfb) (w 0xeea26cc92909b1 0x101c4db468387aa 0x65433c87f48d17 0x90c3a3468d800e)))) (q (q (q (w 0xfba348c2750572 0x3944ea45418a82 0x91418c82328d2b 0xfac43f4319803a) (w 0x6f21f5c15502b2 0x9e433741818302 0x1a5e20e81ea8cdf 0x3321dcc08b0771)) (q (w 0x263423246af8412 0x1afe3e787048d73 0x157a2efc4210bbd 0x172c05946c5880a) (w 0x116e22d83a28167 0x17660e4883b0bb1 0x17ea366c0450dd9 0x1b5e01182730e6e))) (q (q (w 0x1143ba8025077d 0x2236fc5eb0152 0x1ec401186d70c8e 0x1b3431281ff0dbe) (w 0x2a418580450bd6 0x224423345eb8da2 0x4c420483ff0892 0xe9441a44498012)) (q (w 0x11260ff82010892 0x1894224839d0839 0x4143df44498616 0x1bec3ef86b30dfe) (w 0x191e1f883b30792 0x191c2bf82750be1 0x1eb40c9818b0012 0x7ec0ff844903d6)))))) (q (q (q (q (q (w 0xc2e054830b0c4a 0x2a43b780df03d1 0x17ac18586cc8893 0x1b8c41786f50da2) (w 0xc090430b806a 0x17ae01a883c8243 0x1142185c30b0392 0x2522323c4530842)) (q (w 0xd1c1d346d78402 0xf236fc20905a6 0xe3c3a4403d8726 0x7be3e281ee8e13) (w 0x1812179c3ab05e5 0x192c18543ab800e 0x185e30b830a8c0b 0x15821c9c3930a99))) (q (q (w 0x164316454d8392 0x177600385dc8ac3 0x1bea177c38f05dd 0x29c501462d8c02) (w 0xf2c3b187b9049e 0x24241e6892a814f 0x1c4e07789de8c97 0x2fe351870b017d)) (q (w 0x1ae233dc67b0119 0x14ea35cc7050d7e 0x1aca38ac05100aa 0x3fc3704235846a) (w 0x3fc22147298d62 0x1cb636886b30666 0x68c0ce804b038d 0xdac10281c0833b)))) (q (q (q (w 0x1cd6199840e8e67 0x1b2c37981770dd1 0x1cb639686e28e6f 0x105a136c26d0b15) (w 0x3fc250441780aa 0x16e22c5c6e30d66 0x1bfc37a8707135e 0x1d262e486d28e7b)) (q (w 0xe522ffc0350bfd 0x44c07d474b873e 0xc16391830481f7 0x7023a7c9250da1) (w 0xf4c15e419d833a 0x132c19a848887a7 0xc040de43358992 0x3b40c0435f86be))) (q (q (w 0xcde17083368303 0xe52244c57d0a11 0x1a541b044c987e6 0x23d435d44cb86ca) (w 0x1a5643d86eb02ce 0x1b9a35dc0e308fd 0x98438446eb905a 0x248c1ee83b08ea7)) (q (w 0x1d6e12a89cc8eab 0xd0a3afc40b12d5 0x2414455476186e6 0x172c0ea476382fe) (w 0x1c1c35f854e8b97 0x1d9e49684808ecb 0x156e213829b0ab5 0x21aa3b8c01b0f15))))) (q (q (q (q (w 0x8a206fc0e301be 0xd42114c0030142 0x1d41e2435186ee 0x152c11789828ef7) (w 0x14ac12988ec8efb 0xfb412a85448f0f 0x13c44b687de87db 0x406080855c8f13)) (q (w 0x12a23c5c1190925 0xfcc2d4863b0a2e 0x22ec1c543f587ea 0x14cc15e802304e6) (w 0x1e4601a88128f1f 0x7a40f581fb0341 0x146408f41a18252 0x17344bb411f84ea))) (q (q (w 0x10440048967055e 0x9d404e80a303ba 0x19bc4bc8008855f 0x1d1c08f8399045e) (w 0x189413a82af10a2 0xd418584370bd6 0x1e4402284d30dda 0xcfc069833a823f)) (q (w 0x1ec03b862b04ca 0x185c30282850cb2 0x1a8c1f984910b5e 0xa740228707135e) (w 0x7ec3ef811f0f22 0x10dc100839f09a6 0xd436686250616 0x189c36640778bd6)))) (q (q (q (w 0x255c2a9407b806a 0x1e4430d86510992 0x1ec21b8201073e 0x17ac185856707e6) (w 0x1ee01a86cd0c4a 0x167c081802b0279 0x34c0b581a906ea 0x1a1c284833f0b32)) (q (w 0xb1c03d85c10c5e 0x1a8c36086e300ee 0xc2c38383f30ace 0x1f7c10081ed023e) (w 0xd4366862503f6 0x1b8a015c4d30bd6 0x189401580779082 0xae2f580350d9a))) (q (q (w 0xd4366883f0c49 0x1aca015c02b0bd6 0x1bd203dc6e3098e 0x267a069c7070912) (w 0x1140eb81d300f2 0x47e0c488988207 0xda209ec0231085 0x18c40b884a101a2)) (q (w 0x6c3a340d18902 0x42421d416b8042 0x16c2bf41a988de 0x90c29841d388a6) (w 0x5dc0ec4265849e 0xb1e24a8586855f 0x6960d381a50b2d 0x69e2b5825d0aa1)))))))) (q (q (q (q (q (q (q (w 0x163a12ec37309b9 0xb841a1852109aa 0xdd613085028677 0x96448843f385c2) (w 0x1c1429b807a8877 0x198c2ed407b80c2 0x4141ec446f8326 0x41437d44898d66)) (q (w 0xdb416e83548923 0xdb604582ae85bb 0x17da24ac0351221 0xc22263c7f501d2) (w 0x94c0ae416382c6 0x172a1f6c3ed0a8a 0x540ac408b8116 0x83c43980ef07ce))) (q (q (w 0xf9e1388910802b 0x132627a856d09b5 0x13a20d4c1710351 0x19f226ac4090a02) (w 0xe3c24e82e10546 0x13a61ac852289bb 0x126a284c0a90be9 0x231c3a5861b0056)) (q (w 0x1c1a291c6f50dfe 0x1bfc015853f8a7e 0x1e5446e86ec8ad7 0x161e37f802b08d6) (w 0x1822146c1fb0519 0x64c37686c102be 0x7ec01a86e30eb2 0x165e051812903d2)))) (q (q (q (w 0x21f22ccc2590939 0xc012899b126e 0xac37f4025800a 0x1d640c980248b3f) (w 0x28c09481e9077e 0x1eac4b185e8804b 0x944a083bf84ea 0xb562cf82d48b83)) (q (w 0x1d92015c02b0dc1 0x126c3288707118e 0x1ec411488ba8b97 0x12ac26345cd804a) (w 0x170401a87f711f2 0x12ac2cf85ca8957 0x172e2e080350b9a 0x33c25587df0ad5))) (q (q (w 0x17040fd851b0b96 0x1e7427180088957 0x1952255c0250956 0x96255818b004a) (w 0x13dc1b984f906ad 0x17f440f416d82da 0x7460e880090322 0x24ba1abc2e10885)) (q (w 0x1bba1b9c49b0a2a 0x70a255c6f1094e 0x18d20d1c0d90346 0x278436d44f98a6e) (w 0x52a2b5c6f10dde 0xddc444414b85c2 0xebc24b83ea86ef 0x125e03e850c87d7))))) (q (q (q (q (w 0x170600187e70f19 0x222e5c4dd0bb1 0x48c27041a18342 0x1a4c218800889c3) (w 0x146c29745cd83f2 0xb0c15445e9842a 0x7344d385a7042e 0x70418089ce8bef)) (q (w 0x161c360460586c6 0x78e0f180088b0f 0x1aca30bc59f0e79 0xe3c015461b911a) (w 0x103c186858e8057 0x1aac358846d06ee 0x1bb4082881e871f 0x9d428d458f8dc6))) (q (q (w 0xbe01781548c4f 0x21cc0df82eb0071 0x134135821301de 0x28c11782bc8c57) (w 0x194631484888c5f 0x19564c180a90715 0x189e33686271189 0x63c2fd81ff0f39)) (q (w 0xe7434b466f8f5a 0x189c00484490316 0x189e05480350cde 0x146c3d5822f0f1d) (w 0x1eaa343c1e703d2 0x79c0f4868702d6 0x78a0f4c627074a 0xeac30b41e383fe)))) (q (q (q (w 0x8bc30c81e30262 0x189c01a866f0576 0x7a415c825910a2 0x89428d865483c7) (w 0xde410980a30fae 0x146a1d5c1e303d3 0x19a41d343bf877e 0xac44008619806a)) (q (w 0x28c1df838b0566 0x78e31381e30756 0xdca158c03511f1 0xb1424b42b38ace) (w 0xeae07188648717 0xefe04887430899 0x113645181770b85 0x6c29988430a35))) (q (q (w 0x13c02c81be892f 0x1bfc22686ec809f 0x80e1018592889b 0x1a9a2c9c4b108fd) (w 0x170e34d86a513c2 0x9642c282e10481 0x1c1c38285070a2a 0xc2c232866b0dc6)) (q (w 0xfc44218469086e 0x6c011845309ca 0x125c01a80e30266 0x38c09980230042) (w 0x906071847f006a 0xabe39782af0e31 0xd409787e30e75 0x12b425888e501c6)))))) (q (q (q (q (q (w 0x8140df44978482 0x1f8c3bd84508a0f 0x1b4447284370616 0x14402485068c4f) (w 0x46c004840b08a6 0x3e424b811d0c4e 0x2394245848d01c6 0x125e12084ad0962)) (q (w 0x189e12080e31219 0x57c1b381c50d29 0xa6c10882f10942 0x14642ae82910202) (w 0xa6e07c844c838b 0xb0c16082db0415 0x1843848961115e 0x17842f786ff0dc6))) (q (q (w 0x5ac36c84470942 0x3e421b830b0536 0x71412c87050016 0x123407c84370616) (w 0xfc425688e50916 0x1b44258801b08a6 0x38c01a8627025e 0x196a0e2c4690482)) (q (w 0x136436084a102be 0xc2c371844d0d66 0x156437f80f9086e 0x11a436881c50c9a) (w 0x6c22983f1129a 0x38c01a8627025e 0xda20e2c2410962 0xdf40e0815f0afa)))) (q (q (q (w 0x1edc3bc83688417 0x674376836b02ee 0x1b4437f82350416 0x4bc00d845307e2) (w 0x7140f686e30c4e 0x38c23484370616 0x2394245848d006a 0x249c12084ad0962)) (q (w 0x71612084b1092e 0x226c119820d0fc1 0x14c38a85190abe 0x210c203868b0ebe) (w 0x210c00d8009112a 0x12c401a80e3038a 0x38c49941c58482 0x82e12084b108a6))) (q (q (w 0x190c1c584f90d4d 0x1c14371821d08ca 0x25ac36c87ed0da2 0xc2c1058003077e) (w 0x11d42588035086e 0x82e0e282410a36 0x146c32686bf0951 0x253423484370616)) (q (w 0x9040e2820b0812 0xa6e00d857e8417 0x82c25880e30012 0x13e2161c1c50482) (w 0x1b2411486d9043a 0xb0c3e6858505c2 0x19ac32186d508d2 0xd436386d308ca))))) (q (q (q (q (w 0x8a621b830b038a 0x904114851b019d 0x1fb411c4229838a 0xb6c167899285b7) (w 0x1f8c048845300b6 0xd44cd80210cfe 0x23941d781c50a36 0x82c12084ad0962)) (q (w 0x2840e982bc85b7 0xe4c101854886cf 0x13c02484528407 0x1374376404f837e) (w 0x13c34a81d90727 0xc2c10181ed0dc6 0x1642294203886e 0x12042da820300a2))) (q (q (w 0xc09783670db2 0x8a407c84370616 0x2394245848d01c6 0xb6c10584ad0962) (w 0x80e01a81c50482 0x80c20a88b70011 0x12c447283af01c6 0x714120820b095a)) (q (w 0x13e0c2804e838b 0x13c37f888f0d81 0xc2c240863103da 0x16c47c404f886e) (w 0x10dc18584a102be 0xc2c1e2807508a6 0x714161804f086e 0x3e4472848d0916)))) (q (q (q (w 0x12b401a80e308d2 0x8a4120820b0962 0x1a741f986a6809f 0x80e20386ba838b) (w 0x82e1d783fb08f1 0x13c05287e308a1 0x38c01a81310046 0x13940f3820108f6)) (q (w 0x82c0528203082a 0xd407181310bf6 0x38c3444131809e 0x2392101c04f0252) (w 0x4c410184b1095a 0x8043f1867e8417 0x105404f805903ce 0x13c101820b075e))) (q (q (w 0x1382101c1310962 0x13c09882030816 0x4c408c847e8263 0x45434480e3009e) (w 0x45602780e30262 0x1c1437682c50ea5 0x178437187070d46 0x4541ed4131888e)) (q (w 0x114a101c04f0756 0x80c02781e1022a 0x12c41a886fa83c3 0x10dc18581e10766) (w 0x164a0f0c46901f2 0x114a101c1e101c6 0x80c23f81290f0a 0x38c21b811503c2))))))) (q (q (q (q (q (q (w 0x1e4c468404f809e 0x1b1c10e84ab054a 0x1a9a08ac72f0da6 0x1b8c10e838b094e) (w 0x11943b981150e0a 0x1dfa08ac4470bc2 0xd9432482f1002a 0x61409782050f4a)) (q (w 0x119a00ac37d0006 0x6c3b8864710ae 0x4520f0c0090046 0x3e40f080150e22) (w 0x10dc185804f1196 0x27e04f871c822b 0x45608a81290012 0x786094828d0011))) (q (q (w 0x80e00480230535 0x12ac1a982e10dc5 0xdac165876b042a 0x25ec1d981c30c56) (w 0x16c13581d31322 0x127c1028259009a 0x28400a812f10ba 0x1b640f082030006)) (q (w 0xc2c22385b7022a 0x45602788cb086e 0x1dac06282471411 0x25ec0268205059e) (w 0x217413b811504d6 0x13c00180351196 0x133439f41158142 0x135408a41d3895e)))) (q (q (q (w 0x232c42e805b0e1e 0xc01a80a103a6 0x61c277405b809e 0x13c25941158812) (w 0xc5c17086ec83c3 0x1c14371821d0407 0x172a105c4650ee6 0x1b9438086ef02ee)) (q (w 0x8743e442298da6 0x119432182290dc6 0x1c4c07e4229806a 0x19241d3806506ca) (w 0xdf400a81850dbe 0x1b6410280f90452 0x16c1d984370616 0x4bc02781151196))) (q (q (w 0x78401a80030266 0x5601a80030266 0x16fc1be87810415 0x1b641028035037a) (w 0x1a41ff84370616 0x45402881d2822b 0x50c0a481470e46 0x4cc07c805b002a)) (q (w 0x5601a8003025e 0x10a416984730339 0x1a44fa80c7018a 0x16e0c2818700a2) (w 0x67421a83850ae5 0x454278853e822b 0x118c2ff85190ac6 0x10bc362898e83a7))))) (q (q (q (q (w 0x176436441e180ae 0x16ca114c3590a42 0x84c11486d9044a 0x4541b58383070a) (w 0x1b8c0e981e1033a 0x1440af8069006a 0x61402b818700b2 0x1c8c102805b08c6)) (q (w 0xa9c15786fe80b7 0x111c12c85b50bc2 0x2c41ac805d0902 0x185a08ac5ff0db2) (w 0x146c49581d304b2 0x24c408a82cb0eba 0x1f44283842f099e 0xe0c1c2821306fa))) (q (q (w 0x1c8c0348205037a 0x45416986ae822b 0x16fc1c183850426 0x1c8c034805b037a) (w 0x224c0a18149028e 0x4bc102813301f2 0x16e00a80350006 0x120439b861d0745)) (q (w 0x4562ff83590452 0xecc08a876b0db1 0xe7c37181438966 0x5740198247049a) (w 0xe144bd821308fa 0x6f41b5838306fa 0xd41d780690fa2 0xad436c4147840a)))) (q (q (q (w 0x141c02680490416 0xd4258848b0a62 0x3e40a185ff01f2 0x4cc0a383b10dc6) (w 0x4bc02d801501f2 0x7ba0a1c0350006 0xe7c0a184750a02 0xec440583a706d6)) (q (w 0xcc12a8247049a 0x16c0a38205006e 0x51407c8133002a 0xde01a8003025e) (w 0xd447c82f50945 0x84c0328039075a 0x25cc0de8067009a 0x4bc1028145006e))) (q (q (w 0x25ea01bc0350006 0x81401b815d0f66 0x16c01a8003025e 0x136483820a806f) (w 0x50e01a82991206 0x1b6428d85c10aa9 0x50c206865b028f 0xd6402e84230762)) (q (w 0x232436c80b10386 0xb24033828b13ea 0x8141d382bf006a 0x100c4f6814680cf) (w 0xd410288c90006 0x51e0dc84ec8287 0x1404231875707dd 0x47c0a181470386)))))) (q (q (q (q (q (w 0xafc078813f05e2 0x84c165824f0dbe 0x8140a083a701de 0xd44114143806a) (w 0x1a44fd81c2828f 0x52402683b08293 0x17841538259028e 0x81407c8035088e)) (q (w 0xe8c3a082a8809b 0x1204223861d0bc2 0xd640a1804c828f 0xb2c46486d90162) (w 0xafc03382130dbe 0x81409980f9074e 0x3bc0a0805b002a 0xc097803701e2))) (q (q (w 0xecc0a3404d806a 0xd415f824f07de 0x170c14f83e280cf 0xf5c27486390da2) (w 0x1784232864306b2 0x27ba0a1c5ff088e 0x1c14286821d055e 0x16d42f081430dc6)) (q (w 0x95c29a8481088e 0x3e401a823900ce 0x1b641ac89730006 0xe7c231837d0bfe) (w 0x19c1e1854080cf 0x172033c46312e6 0x50e1eb840304fa 0x120430e83950de9)))) (q (q (q (w 0x2c413e805d07e2 0xe7c2ff86d906b2 0x1ce41d981148293 0x101402e84350aae) (w 0x118c05886d90292 0x17601a839f0dc6 0x16d42f0836d13dd 0x111c39787190d3e)) (q (w 0x1c14286821d0902 0xec40a186e300ba 0x1b64058835900ce 0xe141b580f9006a) (w 0x1b8a02ec37d0bfe 0x1dcc10a80f90406 0x174165876b08ca 0x16c09f80f1036e))) (q (q (w 0x5044b98133002a 0xdc0dd8003025e 0x1341be85ff006a 0x18741d186f480bb) (w 0x17fc47284810766 0x814062807506fa 0x13b416986af08aa 0x17416980c500aa)) (q (w 0x1344b981bb036e 0x4cc01b813f01e2 0xd4001812f040a 0x1b6201bc05b002a) (w 0x93437182b50452 0x25ec0ae8033048e 0xdac1c289730362 0x1440af8205006a))))) (q (q (q (q (w 0x1b4a026c18500ae 0x1b2a02ac5d90a1a 0x12042ec861d0746 0x1b8c02a85310766) (w 0x1b641ac839f006a 0x1761d382bf0bfe 0xe9c12782cb0486 0x57c10283470dbe)) (q (w 0x110c17086c880cf 0x45607c83290bb2 0x1740c285ff02be 0xc119815f040a) (w 0xd407c818500ce 0x4562ff811480bb 0x3bc01c82eb0339 0xb240a1c21310e6))) (q (q (w 0x81408a83a700ba 0x614026806702be 0x5402d8037030e 0x3e401a8003025e) (w 0x50a02ec0350dc6 0xc15c82c912f6 0x10d41db4143840a 0x6cc078805508c6)) (q (w 0x12c02e875b02ba 0x4541d38297057e 0x57c36c83590dc6 0x1640338143040a) (w 0x3e400a804d0266 0x1440c3818500ae 0xc097805b006e 0xb1c1844055806a)))) (q (q (q (w 0x4fc109819d05ea 0x32406382d10742 0x19c0258051040a 0xdc0c38185009a) (w 0xc097801500b6 0x84a02cc0f9006a 0xe9c4fa80c310e6 0x5143d1405d840a)) (q (w 0x144102805900ba 0x61402680670096 0x4bc00a805b006e 0x15407c80350006) (w 0xe3c39a86e2802b 0x17f4436402b8056 0xa042f9876b00a6 0x1dcc4d24037934a))) (q (q (w 0x11401a86e308ca 0x1564b886ec809b 0x139a02cc0350dc6 0x116c1d985330a26) (w 0x1bd402c82bb00ea 0x120430e82010d46 0x1bb402284650ee6 0x142437d405984b2)) (q (w 0x85418a80f9020a 0x1acc02c80a90576 0x1b8c232877303fe 0x1663768045006a) (w 0xc5441a895b0921 0x2a415d8215046e 0x234092800880b7 0x1d405181df0a46))))))))) (q (q (q (q (q (q (q (q (w 0x16c37a89710576 0x13413580590e0a 0x80435181ff0d66 0x11943b984810c3a) (w 0x11438380350dc6 0x1dcc01b820d0dda 0x1b8c376804508ca 0x163c37d4037806a)) (q (w 0x231c30184310d66 0x28c04b874b0012 0x120430e8075013a 0x11438384650ee6) (w 0x18fa026c6f50dda 0x114232877312e2 0x16601a86e30dda 0x34c41880230c3d))) (q (q (w 0x64c3ba86ff0fbe 0xd2c312817d031e 0x13202dc15f006a 0xd402d80590152) (w 0x1dbc01a804c80b3 0x1bf4463404d80b2 0x1894240861d0e96 0x28c04b8009009a)) (q (w 0xd43838075013a 0x79c02c876f0dea 0x165c0e8404d80b2 0x94376816d0dfe) (w 0x16605480350dc6 0x96427e88810aa5 0x85415d82bd057e 0x16437d8105062a)))) (q (q (q (w 0x1dcc2db868110c2 0x111c4a2846b0c62 0x1b8c4d7848108ca 0x1acc0fd86c1006a) (w 0xc2c054804d03fe 0x7aa02cc707086e 0x96430b87f5129a 0x167a02dc2b90faa)) (q (w 0xe6415684fd100e 0x64c30b405d857e 0x17415c805b04b2 0x134100839f0e0e) (w 0x1a5c209405b80b2 0x96413986170326 0x16c15d82bd0732 0x16e02c804d004a))) (q (q (w 0xdc02282bf09bd 0x1c1c02d80378dda 0x1bd402682010d46 0xdc383405b80b2) (w 0x1bd402682010d46 0xecc2f4403780b2 0x14d4382845b062a 0x129433d861d0ee6)) (q (w 0x1a8c383848108ca 0x1afc305405d8dea 0x96413481e30e0a 0x41402e859f098e) (w 0x26bc01b80250df6 0xd43718707073e 0x80435181ff0d66 0x77403a80590dea))))) (q (q (q (q (w 0x2740518009009a 0xd403b403780b6 0x105c3c4404d806e 0x1d4422486fd02f2) (w 0xe6c2f387b50012 0x1342fc870706d6 0x112443c822080b3 0xe7c22a871b0ede)) (q (w 0xafc16784fd0af2 0x251432c8059074e 0x1341948707135e 0xd437183330d66) (w 0x18943764037806e 0xd40268037008a 0x17244768704806f 0x1dcc18a82150a36))) (q (q (w 0x1acc07f84650cee 0x1b44371883b068a 0x1361948035006e 0x1c14476865d00a9) (w 0x19dc3b9851b0b92 0x20ec026821308ca 0xca401a86e3006e 0x8d40af8898809b)) (q (w 0x16641d83c50bb2 0xb5c17086ed1346 0x914125883b0e5a 0x1341a386b301fe) (w 0xd437180370da2 0x4342c48340809b 0xecc10a86fb0722 0xe7c29488ed019e)))) (q (q (q (w 0x15e42d787050a6a 0xafc16582cf108a 0x146c332836b074e 0x11944a287730cb2) (w 0x20ec383804d135e 0xdc36880350dc6 0x17c412c82b2809b 0xd4371883b0e0a)) (q (w 0x16e383804d006e 0x185c26b89fd0c59 0x107433184db0dfe 0x144c1f887cb0f4e) (w 0x16d443085510aa6 0x26bc12c848108d6 0x20ec1ce83a50be2 0xdc36880350dc6))) (q (q (w 0x16c383804d03da 0x1a8c03f874a80b7 0x14540d3405d8dea 0xcbc195821f0b4e) (w 0x1744170881f062e 0x1a8c08180790b46 0x1b0410282070d66 0xf14220817302de)) (q (w 0x7b401a86e30942 0x1dcc24085b50dda 0x1c1c235886108ca 0x59430486ec80cf) (w 0x3fc35982050d82 0x1bb401a86e300ce 0xd4371883b053a 0xdc026805b0da2)))))) (q (q (q (q (q (w 0x1b040b2858a806f 0x7b401a82070412 0x232c02787d8809b 0x14040c181c0809f) (w 0x13c386878080b7 0x1de1bf896880cf 0x236c20382831169 0x4a404981ea80f3)) (q (w 0x13b44b6819880ff 0x25e42a8008811b 0x1a4414989630425 0x123c268409d84ea) (w 0x83413640c3896e 0xf1c30886fa818f 0x3e42fa40c98766 0x942f540d38df6))) (q (q (w 0x11602286ed0f22 0x104c074839d113d 0x189418584370fea 0xd4366866f0326) (w 0x1462081c0450bd6 0x259c481809d03d2 0x17ac0c981031282 0x167c3c886cd008a)) (q (w 0x111a04ec481008b 0xe041f34103808a 0x23bc21786c4822b 0x25e200809704f2) (w 0xd4a092c04508d5 0xf441d3412f86d6 0x43c2494133856e 0x4fe0228944821f)))) (q (q (q (w 0xaa20a1c0450649 0x1141534145808a 0x57602282a48293 0x75a0b6c0450555) (w 0x1140ea4199808a 0x6ce02281d8834f 0xc420dbc0450629 0x11418b41b9808a)) (q (w 0x74602283c48377 0x110a0e9c045081d 0x11422241d5808a 0x766022846483af) (w 0x12820eec0450935 0x11425341df808a 0x7a602284a883c3 0x136a0f7c0450985))) (q (q (w 0x1141a14203808a 0x88602284fc8417 0x15da114c0450a15 0x11422c4233808a) (w 0x90602285b88473 0x1ae205fc045017d 0x11439a4243808a 0x956022872c8497)) (q (w 0x18da059c0450165 0x1141fa426b808a 0x9de022876684db 0xcea068c04501a1) (w 0x114264427d808a 0x22e022808a8503 0x6a203dc04500f5 0x11433241a9808a))))) (q (q (q (q (w 0x51e02281468507 0x1d82145c0450565 0x1141a8428d808a 0xa5e02283568527) (w 0x4c214cc04506ed 0x1143294131808a 0xa9602283728537 0x17da153c0450cf9)) (q (w 0x11402642a9808a 0x11602285ce809b 0x1b4200ac0070029 0x84408a4235846a) (w 0xaae24486fa822b 0x1942012c02503c5 0xd3c0a441e38932 0xabe20483da855b))) (q (q (w 0x21dc01a805710b9 0xf6c05080030812 0x184a02bc0a10812 0x113c38783b10852) (w 0x15e20480a100ae 0x113c02b82cf0fc5 0xf6c20480a10be6 0x1a6202bc4090142)) (q (w 0x23e409840a1838a 0x1a2c0298091000e 0x102427680670a32 0xd402b86d9055e) (w 0x24620480070bb6 0xfda098c5190d15 0x214c11c86150ad2 0x1b9c46886db0b56)))) (q (q (q (w 0x218408681090dd6 0x57c1134109824a 0x65c08185b7030e 0x1b6409880350122) (w 0xc6c0f041c580ae 0x15ac10e85ab0a72 0x9220f0c14b0dde 0x78437886c305c2)) (q (w 0x3408481c5020e 0x16d42db8643034e 0x27408181d903be 0x57c01f84d3086e) (w 0x4c402b86d9030e 0x42601a8091032e 0x1b1c36a814b0d91 0x4860908090838b))) (q (q (w 0x8740f082e30375 0x176437786f1010e 0x190c08185ef0b96 0xb74154422783b2) (w 0x18e437886c30582 0x41c08581cd03c2 0x190c0908499044e 0x40c0ec85e10b6e)) (q (w 0x4c40e281090dc6 0x1b6401a803f086e 0x65c0c3815f00ae 0x176201fc0910322) (w 0x1b640cb815f0726 0x1bec371810d00ae 0x144204803f10ee 0x1b2201fc0350122))))))) (q (q (q (q (q (q (w 0x1b8c01f86b70c12 0x6440cb818702be 0x2201fc0350122 0x24601f8057932a) (w 0x772084c5990571 0x22090c6350e62 0x4d40dd41319096 0x4d62f782e10f36)) (q (w 0x17841b7825f0551 0x172c0818521093a 0x14820e2c0350dc6 0xd437181c506e2) (w 0xd41a489f4838b 0x27c27082e8839b 0x4b40d0409f8fba 0x5f40bf817b0012))) (q (q (w 0xa5a0bdc1ed0fba 0x1b8c0d0c6ed0666 0x79407c86b3006a 0x19820f0c1ed02f6) (w 0x1240f0837d06be 0x7940f384e100a6 0xd40f687dd02f6 0x1dd440480088093)) (q (w 0x5ee0fc834b09c6 0x7b40bd85cd0b0d 0x12436081f50d46 0xb842c040498d66) (w 0x96c12f82de83c3 0x40c2db83550a22 0x82c27b86c083eb 0x8e619b86c0844f)))) (q (q (q (w 0x4de0e98137052d 0x3fc0d0837d0711 0x8d43688037059e 0x1acc01a86e303e6) (w 0x4dc37641a18092 0x18209bc6e30666 0x841f285590a5e 0x260440183c9036e)) (q (w 0x1d43a785ef12b6 0x57c4ed85d90206 0x3fc09b836306c2 0x68436c80490da2) (w 0xd437186b30666 0x73410982fd0706 0x195c1f986ec8043 0xe9c17e80210e0e))) (q (q (w 0x7b40e682130706 0x68436c80350dc6 0x11ca010c0490da2 0x95209bc3a713ea) (w 0xa9a0e6c03505c2 0x1240e642a780c2 0x149c37680350dc6 0x184327874e839b)) (q (w 0x17bc16b81b700b2 0xa5c376810304aa 0x7341948253048a 0x1b8c36880ff0042) (w 0x1b6402486b3006a 0xc043d240218342 0x1661c18065037a 0x276c02c80770011))))) (q (q (q (q (w 0x19616882d30426 0x14c41f489070a89 0x6dc10a8061079a 0x95203bc1030bde) (w 0xd403b811f05ae 0x1acc19986d101fe 0x19616986d900ca 0x140c4cf825b0b4d)) (q (w 0xd437182e1038a 0x40c10d813480ef 0xd4371832f00ee 0x1b6402486d10d66) (w 0xa5c37682f70342 0x84c07f80650dda 0x8416982d10da2 0x1acc01a86e303da))) (q (q (w 0x12411a81a10092 0x1962d1860c8043 0x86024802103e5 0x1262e589e70bb1) (w 0x47403bc0150011 0x16542ce86f8826b 0x27436886810c3a 0x1fcc36c86c5027e)) (q (w 0x12ec00483b3011e 0x108429d8937025a 0x33422a845d0856 0x133c391806d018a) (w 0x269c2ec408f8066 0x6c4047815a8343 0xdac07d813502aa 0xb4c36f8033068e)))) (q (q (q (w 0xec2047c1ed0042 0x314065806d0ed2 0x674078814d0282 0x68c06c8051074e) (w 0xd14109806b0386 0x7b40108973074e 0xb9a036c4f1011e 0x71c48d80c582a2)) (q (w 0x84c004806b005a 0x2406281c68197 0x61c06540c580d6 0x1b4278808f0306) (w 0x840f683a7068a 0x70c035821280db 0x841d3834500da 0x25cc278808f03da))) (q (q (w 0xdac105406d811e 0x23c109406d80da 0x7b403683a7068a 0x140406240cb8042) (w 0x2401682f31236 0x5343b480cc818b 0x61c0e181bd0a02 0x32c03580c5002a)) (q (w 0x7b403683a70042 0x16c26788488197 0x1b4065811301da 0x12da02dc1ed0042) (w 0x3f42e380e702a6 0x3b4109806b0346 0x672036c0070226 0x1c342eb40cb8b62)))))) (q (q (q (q (q (w 0x674065872302a6 0x3c40a888108197 0xe9c1a2806d0196 0xe9c1a2806d026a) (w 0x16c04781ed0042 0x246a02dc08f12e6 0x9bc004802d025a 0x604062837d0c32)) (q (w 0xd14109806b1416 0x8402d880b06fa 0x84a02dc08f03da 0x474342406b85a2) (w 0x240c2805880db 0x1ac1a280ef00da 0x8402d808f03da 0x164485821280b3))) (q (q (w 0x16602d82d1011e 0x3040de80e502c5 0x3bc08980fb02b2 0x56417a816280d7) (w 0x1b40358009002a 0x84c01a834501de 0x23c0f6802100b2 0x23c4b9805b05a2)) (q (w 0x9440b084b680b3 0x16c25e81d280b7 0x7b40048917005a 0x1bb40d289e8805b) (w 0x40c3d286810b6e 0x1b8c01682f1027e 0x841d38329006a 0x1bfa016c1ed05a2)))) (q (q (q (w 0x12dc2348477111e 0x74c04e84bd0c62 0xe9c194802d0226 0x16436f821305a2) (w 0x207a016c02103da 0x1b0202dc1d3022e 0xb63688059005a 0x15d413c85610abd)) (q (w 0x35c0ad83af122e 0x25c07b806c80d7 0x82c16a84f1033e 0x1c1c03584cd0e46) (w 0xdac01a83870506 0x841a381ed0066 0xce02c802d0426 0x1b0437681650a41))) (q (q (w 0xd4371803306f6 0x1b44016836b00b2 0x1b4432f86ec805b 0x16401a86e30d82) (w 0x16648083268067 0x52403a85f50e9d 0x1e941b0891704b2 0x1b428989e280d7)) (q (w 0x1ac16b83010b02 0x40c2f086d9041e 0x1c5a035c1d90cd6 0x184384824304b2) (w 0x1ac28c87050e36 0x1b6415f81030bc2 0xcc1bc83a7059e 0x1b8c0f6802d068a))))) (q (q (q (q (w 0x682016c021006a 0x85c10d85a7133e 0x5240a2825f04b6 0x49a019c1030bc2) (w 0xb408d81ed068a 0x44c004406b8042 0x12ea036c20f0222 0xfac280847d0032)) (q (w 0x1408e82f302aa 0x44400a806c811f 0x560778345041e 0x10cc21387af006d) (w 0x540478071038e 0x84077834500d6 0x46c1c181ed0422 0x14642ad406d805a))) (q (q (w 0x4c18f806d1032 0x5542a281c7002e 0xc08e82f3011e 0x3bc1c1806b002a) (w 0x7b41078211068a 0x56016811b0042 0xe9c4bd828f0c81 0x7040e381830bda)) (q (w 0x84a035c11b03da 0xbe08e897b005e 0x1dac21280570159 0x55416582470576) (w 0x1da02bc1ed0222 0xb408d80210226 0xe5c1be805680db 0x1ac1c2802f00da)))) (q (q (q (w 0xb408d802103da 0x5dc2884057802a 0x96436886ed0dfe 0xc8c1d382b706d6) (w 0x4440aa82cb048e 0xb408d802103da 0x1c8c25b406b80da 0x2410980e700de)) (q (w 0xe5c0e081c70096 0x7b4036806b068e 0x54016811b0042 0xa3c322406b80ae) (w 0xbc1c281c7033a 0x15c03580050bda 0xb408d802103da 0x6425c4057802a))) (q (q (w 0x1bc39181570033 0xe9a035c11d005e 0x1c61a38155049a 0x1bc18288710969) (w 0x2407380710426 0x71c025806b00da 0x46c01081ed0382 0x2ea025c015005a)) (q (w 0xe7c09f85bb058a 0x157c22780a106b2 0x17c213842d0866 0x57c29086ec80bf) (w 0x564391805f037e 0x25cc13d80ab068e 0x1b6401a86e3000e 0x1b41be836b00ae)))))))) (q (q (q (q (q (q (w 0x12c1c2802f0052 0x8400a802d0236 0x42c2ec402983da 0x1bb435181f500fa) (w 0x1a40df815f0da2 0x25ec11d81590e46 0x1b8c014800912e6 0xdac02b86d9006a)) (q (w 0xe14017806d06fa 0x54016811b0096 0x552014c1ed0042 0xbc0368029072e) (w 0x840f6804b070a 0xa600a802d0236 0xc2025c7770235 0x12e2018c4cf023a))) (q (q (w 0xc4036815707c2 0x840f68501099e 0xc6014802d0236 0xdac09f86810871) (w 0x7b4175803900e2 0xc4014802d0042 0xca40e9402980da 0x5540ab84bd00af)) (q (w 0x7b4010806d0052 0x6f448889d88053 0xc401a829513be 0x540178385041a) (w 0xa4016811b03da 0x172438240318042 0x4fc25e867311e6 0xe9c08e832903a6)))) (q (q (q (w 0xa401783850062 0x840f6811b002a 0x4740364029805a 0x100c48e402f8042) (w 0x9341d381b108fa 0x12e41f083b10072 0xbc0ad80f1096e 0xa4076800903da)) (q (w 0x64016811b0042 0xbc01081ed02b6 0xb641b782fa8033 0x1bb401981d9065a) (w 0xff44dc40318da2 0x9c29880b10c72 0x40c2f08145042a 0xe7c1ac81468067))) (q (q (w 0xb41d983cd0792 0x125201cc6d9006a 0x46c10989df070a 0xd6202fc02d002a) (w 0x17c01980750e7e 0xbc01a80f10072 0x133c2a2814f0e46 0xb2436c82bf0032)) (q (w 0x84c1c281ed074e 0xb408d80150052 0x10144dc40338042 0xc603e80308073) (w 0x282c01c80a10da2 0xafc01a86e30236 0xcc00482c90db2 0x7b41098385074e))))) (q (q (q (q (w 0xa407680eb002a 0x8400c87230236 0xc43514033805a 0xd437180318da2) (w 0xa401680eb0e16 0x10ec0a44039853a 0xd400a81030bc2 0x17e016811b06fa)) (q (w 0x241ff899101e9 0x46c03a83590ff6 0x1a415f805e80d3 0xcc01c880b06fa) (w 0x3b401780190e46 0xb408d80210052 0x4fc2b2868e8073 0x17e11180090eba))) (q (q (w 0x152c09685591239 0xadc15d83df0012 0x17c08d82570ed6 0x53c267802f006e) (w 0x6c4076836b0032 0xb2c01481ed074e 0x8401980390db2 0x2200cc02d0236)) (q (w 0xce3b582bb05ce 0x1a8c16281150061 0x197402a80328063 0x40c01885ef0db2) (w 0xca401a86e301d6 0x3b41a3821302a2 0xb408d80150052 0xc600c83a10042)))) (q (q (q (w 0xdc383870b0441 0xca018c02d0062 0x8dc28686d90592 0x2dc02783c90e0a) (w 0xd4371839f016a 0xd1c10984b90d46 0xb408d801501da 0x84014801902a2)) (q (w 0xe9a00ac031005e 0xd144f28155060e 0x3dc02b81548033 0x12f4266817f0032) (w 0x28c00982e7025a 0x18cc08c800503f2 0x5e42c340198f16 0x14400484e30862))) (q (q (w 0x5400c878b0c66 0x1b6200ac1ed0042 0xf3440d40198296 0x1e642f283bc8043) (w 0xb60b881de8053 0xbe11f823d02b9 0x1b62018c65d0db1 0x1a4436c403384d2)) (q (w 0x1463be86d88073 0x15601a82c9018d 0x176202bc7210dfd 0x17442d1808502e6) (w 0x207c0dd8331043e 0x17e08185ef05c2 0x18f2034c10d0b89 0x16ac22b406b8b56)))))) (q (q (q (q (q (w 0x4425f802880db 0xa4c14c81b307aa 0x106c08187450536 0x11b404e863106d2) (w 0x175413340118286 0xf0422f844a8053 0x1c61ba86d880df 0x1de03482150a65)) (q (w 0x13aa042c10b0331 0x1654278834d03e2 0xec2047c15f0406 0x21204bc7430f82) (w 0xdc36c40858112 0x5bc007805e8113 0x77c2a681bb0e6e 0x2742da81c903a2))) (q (q (w 0x28617081d90ee6 0x1b641338547006d 0xa1404e85b51382 0x10c2d285d30a42) (w 0x1274083810b0166 0x28437f86f502ee 0x1b8a050c6ed0a3a 0x28605080a3806a)) (q (w 0x181c01b80710e0d 0x12dc44185010e46 0x160c12484690d82 0x3e408686fb05c2) (w 0x5bc02f40718dda 0x21403881df007a 0x9542da866b0b6e 0xb8404e81d90206)))) (q (q (q (w 0x14740e480350dda 0x11d43f3403d8142 0x221202fc4b70972 0x12dc19087230eee) (w 0x160c2c084690a26 0x19ac37482e103b6 0x1c608185b703b2 0x160428b825f00d5)) (q (w 0x19ac17083750a06 0x1c436c806b83b2 0x42c07f86fb0d5a 0x72407c810d020e) (w 0xf437480a10a3a 0x1744035821e80e3 0x5bc198800f0b46 0x77c0ea81bb0082))) (q (q (w 0x7643b9807103a2 0x147401e86e905c2 0x69a007c0350dc6 0x1d404e85b500ae) (w 0x43437d80f90bea 0x834413403d801e 0x4ac033808d0bbe 0x101c44a87550a8a)) (q (w 0x7428d864f01aa 0xfc2d680090a96 0x13c1e385f5007a 0x72407c810d0df6) (w 0x15c0ef401d801e 0x22e401b403d803a 0x7440ef807502be 0x10600e803d001e))))) (q (w 0x1b0427f80f10e65 0x59433384fb04aa 0x1bb4351870705c2 0x57c45c81c9006a) (w 0x7440ef807500fa 0x1b6400e803d001e 0x7c0a30082 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(7,127006075519007),(8,30830966099433467278475286),(10,1761313),(12,783685162994425882),(16,8523377664980147126407),(18,1040434330005242015),(20,32038231518424478720802822),(21,8043600154838335938607),(22,409845160357314579),(23,1360118426701742121),(24,12550774830),(25,102815948431406),(26,183),(27,1917103),(28,1058448728111824942),(29,932356183070220359),(31,14698537099),(34,6107619378),(36,510087517065607604627390545942),(37,8080385558247724072993),(38,88520417304607),(39,127008090284239),(40,127008760717358),(42,129208052736173),(43,119859249930267),(44,7505259108215772595936200474615852),(45,11437949715072487456823),(46,1504315534903689247),(47,8523382169133892862102),(48,126456051392551),(50,179771359182854),(52,11437373171306787553311),(54,3099417839384939020294),(55,1040445326933696657),(59,767592648161838597147948671007),(60,1058470171944542343),(61,1035927980054601775),(63,968361341395017863),(64,842260551761551505),(66,10551893424771143294983),(68,1916974),(69,355810211233259546),(71,14021191948285157793819),(72,1058466873409659014),(74,1414162722278776874),(75,7933054828629254611086),(78,428),(79,968387730076852381),(81,54),(83,127007485976711),(94,1058470171944542355),(95,11142617126025870827558),(97,995413729242972310),(100,8523328116583991533599),(103,127008761372879),(104,409868250168680467),(105,1040445322906222615),(111,1058466322848080019),(128,129207784415402),(129,432),(132,6494042121949837451290),(135,87421510426771),(136,455612715245090992391564951686),(141,86871888756769),(143,120409074057373),(144,58830852251686),(146,416),(150,119861197004935),(151,1414234190802993194),(152,6161933183980342984842),(153,777481961752963220729441509426),(155,6789194545029247639697),(156,8634062632473886818475),(158,8670956116771471474823),(159,413),(161,50583642497050),(162,1360113478899384334),(164,1360113478899417102),(165,481917599413035034),(181,1058448728514551943),(182,1360112928808026126),(189,968376734960574609),(204,1288047087694561294),(205,981871590655615111),(210,208909424107547),(211,1288047087694594062),(212,856757880895007686586643243027),(215,1666458866995740722),(218,986404327542382734),(219,1396146674501730326),(220,1396146674501828646),(221,1396146124410372118),(232,17594266599438),(233,720952),(234,30790016974870),(235,47832447205401),(236,420),(238,424),(239,17594266632214),(240,203416228290615),(241,15828288283530352058423),(244,802898),(247,843864),(249,86871620321313),(251,963870386419859479),(252,968361891486376071),(254,932333094467477639),(257,884828),(261,753724),(275,10469728316),(276,26391433527334),(277,8670987616130876784779),(278,932332544376094855),(280,968387730009702535),(281,409845160357371918),(284,85768014356535),(288,486447589735653418),(293,5906030617),(298,100066162573362),(302,32438948700186),(306,127006882013353),(309,10551749296938616569873),(310,30830966076933064280391686),(315,119861129445398),(318,50031806079031),(320,745549),(321,876604),(323,114861530153473962161111097),(324,28253634610),(325,7181492266),(326,6174498845),(328,129207784276138),(329,47834259308566),(332,50033685356566),(333,10551893420373029634070),(338,59380809392170),(339,8486321959278500765718),(341,12618554848794045513783),(342,91276150149420264703877134),(344,102815746965650),(362,14631010364),(370,120409073991837),(373,14832845001),(375,463901001343385614),(383,1035907085977919535),(385,102816753819818),(393,1058470171944501402),(396,833264349032538255),(398,104579684166878301086433358),(410,400862152103395353),(412,2103172047373022330904),(414,1558296054712688666),(415,1558296054712647754),(425,1414163272303001642),(452,1058449279075877039),(453,463901001343295505),(454,7600770212331275804806),(458,1504246261309063182),(463,13825605713),(468,222656742391880),(474,26297235985448724523532298),(476,12322780866295170981919),(489,932341341542989970),(492,1540350933690155030),(493,986402131404865678),(494,1058466323519627465),(498,15638077608),(502,8597155625830064529556),(505,481917599413035039),(508,32039633624114613744893962),(520,71032730812578761746538634),(521,70730241085243671794827402),(536,986406526632845459),(542,8670987648569556943002),(543,1058470169796755610),(548,932341340871843987),(567,8080637785668333297823),(590,32439284351002),(613,65893393987035604224016527),(625,968376734960574611),(627,58830449238058),(636,196819762864166),(640,121510733349021),(646,463901001410535438),(647,10551929453568162258958),(648,32989308600346),(655,98416425255046),(656,32989308706842),(662,8560329705973257412745),(673,7896026207201227104395),(679,199018786078794),(696,8670987648569691291822),(712,581900130816564151434351984796),(717,65893947393870761792094364),(720,8486466158039661658246),(723,213308745809960),(724,222652312666118),(725,224851335921670),(727,202317320814640),(730,3514655),(731,3547451),(734,3514641),(740,25233776696),(741,2176963524517836308502),(748,247715023680618510),(749,986405979695562898),(750,8670811987840037240971),(752,3547439),(753,8671010166567827783815),(759,3547447),(760,102816082641057),(768,10551929453568162258970),(769,986376289995923603),(770,66497856896849516015362202),(779,128657491869738),(781,206718387281976),(782,3514703),(784,1558296054712688714),(785,1558295504688332826),(788,3514711),(791,1040427732599824519),(792,3514715),(799,8633913992245169840270),(801,3449191),(805,1040455773166231687),(813,102815746990234),(817,986399381686542483),(820,846779546699481258),(821,3449203),(822,1040445325121503367),(824,8633918497494601515146),(826,842260551761551502),(828,1053958323832209555),(833,12027678003709698695174),(838,8634062628076712738963),(852,11142315338119512449038),(875,113810125013137),(879,103365435662481),(885,1053968768856514614),(892,128656685768782),(901,11678122033),(907,129207784317098),(909,1884265),(911,1058459725644046478),(913,119311441690777),(914,25233776728),(915,8486484160886587252763),(916,8043600154838469697559),(917,842274846889312426),(919,711647909250457630),(920,3481959),(930,3547423),(931,1058448728514674830),(932,1693479914332160030),(934,113804889907215),(935,113260301246479),(945,986376289995956359),(950,128653464543262),(951,932341340871843994),(953,3449143),(961,3481903),(963,127008761127078),(966,8523413684433464967302),(971,932347937941610635),(973,1396148323836420134),(975,101166882226237),(980,842267148361449518),(981,102815008776326),(983,1062978718233223343),(995,127005338452137),(996,196819494158374),(1001,119857236664347),(1007,14631010397),(1010,13872442483623359578152),(1012,1040445877024571527),(1014,69823804979453883109982342),(1018,8634062630277010899082),(1022,8486484158686758821927),(1026,846779545021571226),(1038,1666381895745101879),(1039,1396148323836420118),(1040,990912328639144095),(1042,711652307833905182),(1048,932333094467453063),(1052,129207784136843),(1056,88521356812343),(1062,11585037196439035723823),(1063,96216797241383),(1069,990912328639144083),(1071,14362542169),(1072,3416427),(1075,115459191160925),(1077,1058466323049865370),(1083,1040449725315760270),(1090,120410617782426),(1098,1058466322915647686),(1099,15235342503),(1100,102816283861146),(1104,71032767710572707816292511),(1106,70427603630808318149271692),(1107,1040449725517127830),(1111,6288294709540321106910483858055195),(1116,1058466322848104590),(1123,119860592730187),(1126,129207784677578),(1127,129207784538314),(1128,8633913996085943459883),(1132,30830486416546749686562822),(1136,972895731106177177),(1137,25502244956),(1139,24832139314),(1140,1666526482799575090),(1142,127008760987814),(1144,127008761258150),(1145,1040450275608019079),(1148,842273197286178962),(1150,1058470171944599759),(1152,1396146124410445865),(1153,129205167038618),(1160,846779546498138282),(1162,65288783422205408773849233),(1168,932333094467485841),(1170,113252852031503),(1184,129207784399023),(1191,8117513248419844145206),(1193,1058448728716075162),(1194,96218408689806),(1197,968387729405624455),(1199,1842004685268148230),(1201,102816485294234),(1210,1040428282691272873),(1211,12685107368),(1212,103366643761299),(1217,1040455770481934478),(1218,224853953536044),(1221,12550660253),(1226,1058466873409659027),(1228,1053939631262097546),(1231,1751932692720738310),(1235,1751930493697449994),(1239,1917037),(1242,1823983689688825871),(1251,65289705903524282327285908),(1261,102814874558598),(1282,8117414155484147122321),(1283,1819482840048721960),(1291,932332544376094859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xfb200ec72300bd 0x12f442f838701da 0xf2c06483a70012 0x14cc107820d049e) (w 0x7b4478852b11da 0xd400786e3002a 0x207c10a8329007b 0x1dcc28d810d00d2)) (q (w 0x1b8c00a86fb03b2 0xfc3768035001e 0xa4c23686fe8083 0x1da02fc10d0766) (w 0x1dcc02f86ed0a36 0x1b8c00a86fb03b2 0x1060208035001e 0x1bb4170828903b1))) (q (q (w 0xd42b885130dc6 0x1dcc03b40418082 0x1b8c00a86fb03b2 0xb844738035001e) (w 0xd437181d90cd6 0xd4371805f0dda 0x17e00780150df6 0x26c4aa40418082)) (q (w 0x1614234886b0096 0x29c01e85130a36 0x19ac1948069042a 0xb840ec81d50ee6) (w 0xd4371810d0392 0x10400780150df6 0x271a01ec6ed007e 0x21ac44a81f301ba)))) (q (q (q (w 0x60c1e083dd00de 0x37c20381ed0a02 0xf601e805e8083 0x19ac354851703c1) (w 0x12e08185e103b2 0xafc14f812f074d 0x257c31e804b00bf 0x16dc19480690436)) (q (w 0x40c0ea81cb0ee6 0x724170804903b2 0x1b8c08681ed0a3a 0x3c00a86fb006a) (w 0x6ba01ec6ed007a 0x1a410a81330596 0x1dcc33585b70652 0xb840ec810303aa))) (q (q (w 0xd4371810d03da 0x3c37680150df6 0x23a2007c03d0db2 0x1484426895f0c7a) (w 0x16dc0ec866b05c2 0xab201ec21b0206 0x17c01e85cb0396 0x40c2db85e103da)) (q (w 0xb8408681d50652 0x1bec0ec877300d2 0xf601a86e3002a 0x6ec19482150265) (w 0x16dc0ec877303aa 0xca43cf40498206 0x1b9c46884e68097 0xd400783f30dd6))))) (q (q (q (q (w 0x874034405f8e0e 0x5437d86e3007a 0x17c36c403d806a 0x213c034405f806e) (w 0x1d40ec8773093a 0x1c12033c10d0bb2 0x8643cd406b801e 0xe9c4cf85a70652)) (q (w 0x81c042836b06e2 0x1bd404a8353059e 0xfc4203825900ba 0x1b040af83130522) (w 0xd437182e102ca 0x18742da80550a32 0x16dc0ec8773013a 0x17c00780570206))) (q (q (w 0xa14014405580d6 0x148424e81070086 0x77c2da81a7001a 0x151c01a86e3013a) (w 0xa602a805f053a 0x143415f8101074d 0x1ca412c83290412 0x22bc3cd86a1039e)) (q (w 0x1c9c3fe838b0376 0x1dcc36c803502ee 0x146408185e103b2 0x4da021c2e1001e) (w 0x10f415f8723122a 0x73c36082590a1a 0x57c0b28043115e 0x13408185e100be)))) (q (q (q (w 0x1464382838b0d46 0x1acc07c879b0652 0x1bec17082a701fe 0xd436c806100d2) (w 0x10e00781d90ee6 0x96c4d389010b4d 0x148424e808305f2 0x1e6c1538043034e)) (q (w 0x1dcc04e85b505c2 0xa436c806103b2 0xd43718035001e 0xc4c1f8805c8053) (w 0x1240af82cf11fa 0xb8401e86d900ce 0x1bec08681ed0a32 0x1dcc04e861d0dc6))) (q (q (w 0x17c01a801503b2 0x19a007c029001e 0x1bec01e86d900ae 0x7643b9800f0dc6) (w 0x3e01a8029002a 0x854288804b036d 0x1dcc15c82bb04b2 0x1941dd402983b2)) (q (w 0xf6086810b020e 0x1b42007c00f0dd9 0x10e007815f1242 0xa2024c00f0da1) (w 0x144c0f04029859e 0x96419483a70e2e 0x148424e881f06d6 0x12436b80f90dda)))))) (q (q (q (q (q (w 0x76433581030bde 0xb3c084404b8086 0x6400786c90136 0x1c1c021800f0d92) (w 0xa400c404d8096 0x1b5c04c80f90dda 0x12c3838043009a 0x63406f81e48033)) (q (w 0x1124098863e8053 0x4f2021c76f0152 0xa40048831014a 0x1d342a9404b807e) (w 0x1c2c13086a90af6 0x26bc38380430db2 0xfc36886ed0096 0x196408185e1001e))) (q (q (w 0x640928861027e 0x207404f86fa8033 0x1bb400786d10472 0x76433580190dfe) (w 0x1bea00cc0350dc6 0xa1c35987e511c2 0x12f419683310666 0x7bc2c684690906)) (q (w 0x1c14170871b0b06 0x19cc340866b0dda 0x12409f81d90cb2 0x12e0c8822a8087) (w 0x136218864b0011 0x16a4360816904b9 0x180c004800b0ec6 0x1bec0eb84710d66)))) (q (q (q (w 0x145c025863b009a 0x19ac2c185810a26 0x1b4437682e103b2 0x10c28e8547001e) (w 0x18f44c2805a8017 0xdc423486fb0a2e 0x9f42c180450b02 0x40c2f782e10a3a)) (q (w 0x1bb437f81d90cd6 0x2e00580430a8e 0x52c30b89af011d 0x1bb401b86d904c2) (w 0x4fc0ec86810cd6 0x1b8c00587070032 0x13c382400b806a 0x11a4433400f897a))) (q (q (w 0x9740af828d0b06 0x1b0417081d90cd6 0x2c02481fb0dda 0x3e007885e8017) (w 0x1b6200cc2cf0db1 0x8bc36c403784ea 0x12614e80ae8087 0x9fa025c2bb0db1)) (q (w 0xaf436c404d853a 0x15613986d8809f 0x1b6202bc2cb0db1 0xb3436c405b844a) (w 0x17e14e867880bb 0x1e32032c7af0db1 0xa743f64067853a 0x1ae4ba86d880d3))))) (q (q (q (q (w 0x1b62037c4110db1 0x1cac36c40718e8e 0x1f62f886d880ef 0x4e2042c29d0ce1) (w 0x164436c408d853a 0x2564a986d8811f 0x1a3204cc3890db1 0xa744cc409b853a)) (q (w 0x28614e8318813f 0x2fa053c66d0db1 0xf4c36c40a9853a 0x2be4a086d88157) (w 0x1b62058c16b0db1 0x18bc36c40b39306 0x9601286d8816b 0x1b6205bc29d0e15))) (q (q (w 0x5437d40bb8f8e 0x2e00580a2817f 0x101c03c88cd0121 0x106020899480f3) (w 0x256a048c4070bb5 0x2a051c0a50252 0x146405740c18696 0x26bc15240af8016)) (q (w 0xb9400540c58e0a 0x2be0578088818f 0x2a064c0c50e0d 0xde400540cb85da) (w 0x35e138800a81ab 0x2a06cc2790015 0x65c0054037806e 0x37e0ca800a81bb)))) (q (q (q (w 0x2a072c1890015 0x63c00540e78326 0x3b60be800a81d7 0x2a077c18b0015) (w 0xd8400540f186fa 0x3de1b1800a81eb 0x2a019c0330015 0xd6c005405580aa)) (q (w 0x3f6137800a81f7 0x2a084c35d0015 0x228400541138f56 0x17e02f800a822b) (w 0x2a08bc9030015 0x216c005406580ca 0x4764bc800a8233 0x2a093c43f0015))) (q (q (w 0x2014005412b8562 0x4c633a800a825f 0x2a037c06f0015 0x138c005407180e2) (w 0x4d6181800a8267 0x2a09bc59b0015 0x198c005413992ee 0x1de03b800a827b)) (q (w 0x2a03ec07d0015 0x276c00540818102 0x51e4c5800a8283 0x2a042c0850015) (w 0x2444005414b8cd2 0x23e047800a829b 0x2a04ac0950015 0x196c005414f9042))))))) (q (q (q (q (q (q (w 0x54e44c800a82a3 0x2a04cc0990015 0x26c00540398072 0xc6018800a8137) (w 0x2a0abc5dd0015 0x132c005415b91f2 0x6060800082bb 0x2a060c11f0015)) (q (w 0x258c00540b18162 0x586237800a823f 0x2a0b1c7a90015 0x9400541658c0a) (w 0x5a63cb800a804b 0x1b92005c17b0015 0x20e4037416b8516 0x2c409a815480df))) (q (q (w 0x8cc39440b1806e 0x4d604e85b50332 0x1b2c367876d0481 0x5ac37341558daa) (w 0x4c00b807082d7 0x69c00681de8027 0x22006c09d0b6a 0xa4a00bc0df01ba)) (q (w 0x1bfc371846d021a 0x25404440dd8df6 0x2bc0288162812b 0x143c368416f8a36) (w 0x84c02d80b300ea 0x25402881630196 0x2bc06786fb0066 0xdc04e85b50a36)))) (q (q (q (w 0x11a4236894e8167 0x1b9c471858309e2 0x76405986810cd6 0x1bec04a82d7027e) (w 0xdc28d80af019e 0x5be01b816e8167 0x4d40618a050d81 0x2b40e886df03ee)) (q (w 0x16c02b804b00ea 0x3843fa821302aa 0x1407480db0196 0xdc12c80b302de) (w 0x25407d80550066 0x1e1c1d3404b815e 0x32c109805b00ae 0xcc057805102c6))) (q (q (w 0x12c0f6851b01f6 0x84a025c095006e 0x2bc05d811f0062 0x4e2025c04b00a3) (w 0xdc04440558176 0x69c03a8026806f 0x2740ef85b501f2 0x2ac44b8452804f)) (q (w 0x23c08e815d026e 0x29c00b814100aa 0x15601b804b015e 0x12a02bc0df0011) (w 0x9942a24017802e 0x7c01386d080b7 0x5c0218013009e 0xdc025815f015e))))) (q (q (q (q (w 0x1741c68038802f 0x354109403980d6 0x15401c805d8062 0x1ae057804b006e) (w 0x3e425d811103ed 0x6403e86d103be 0x225c2ba83af08fa 0x844180807100ca)) (q (w 0x4740a5815d026e 0x1ac04c814d01ea 0x57c05781410072 0x15400b806f006e) (w 0x11436740398096 0x3c407a82d7004e 0x13c00f812d0df6 0xe4021819b0026))) (q (q (w 0x12c0af80af002e 0x2c200bc089006e 0x7cc08d81410026 0xe9c07a80190602) (w 0xc4109807700ba 0x12c0f680af0176 0xd40448017006e 0x5e01b80508027)) (q (w 0x2bc01980b50011 0x9400980ef01d6 0x4e00980af002e 0x3dc00bc36b05a9) (w 0xbc428c807902a6 0x21401f82d48033 0x6407b836b01e2 0x5a00cc01305e2)))) (q (q (q (w 0x5e28c80bd01e2 0x35c10986df04a9 0x5e00b80f705ae 0x5c03080b70451) (w 0x4c00c80c904b2 0x1d3c177401784b2 0x96400987050dc6 0x14640934017802e)) (q (w 0x89c3814019802e 0x13c408c401f8506 0xdac02f801f0416 0x5c0a8814d02b6) (w 0x6ea00bc0130032 0x26d450340198546 0x1e0c1778229005e 0x6ec083821d03ba))) (q (q (w 0x7643b9821d0372 0x121420f83a8803f 0x15e4101863b0a7a 0xb042b785170af6) (w 0x19642c180590b02 0x7643358773027e 0x1b4417b801f004b 0x47c07b825905ae)) (q (w 0x151c009801701aa 0x9e12c811e803f 0x15b42b783350671 0x7bc0178483050e) (w 0xbe29b85830b92 0x47c07b825905ae 0x19cc32c82f701aa 0x7743c1813f0d02)))))) (q (q (q (q (q (w 0x7c37281d90cd6 0x32200fc013002e 0x5e00b801f004e 0x52200fc21d0451) (w 0x562013c1dd0f06 0xd14104872301e6 0x1a9435a871f012e 0xf5401e40318dee)) (q (w 0xc410e81ef0f92 0x1cc430080ff0df6 0x3e4135808b03ba 0x69c041807503be) (w 0x5c0af809d0b6a 0x401740318026 0x233c12c83f101a2 0x1e438f82910dc2))) (q (q (w 0xc437286dd0d36 0x9ac0d380750106 0x57c28c808b001a 0x16d417b8211002e) (w 0x1a043398659013a 0x19ac0ee8783027e 0x6368801303b2 0x183c39286830f91)) (q (w 0x41c382821d0b56 0x19cc006808b0c02 0x77c0ee8731027e 0x2742da81a70106) (w 0x1b8c009801702be 0xbe080814c801b 0x1cbc36f88250e91 0x42406b801f0426)))) (q (q (q (w 0x4fc33986d304b2 0x400686c7005e 0x600b85190026 0x77439884f90e0d) (w 0x4c0008705043a 0xfc401d8524801b 0x153c15182a10af6 0x4fc32c816b0ace)) (q (w 0x49443081d90c86 0x1d437386e50dd6 0x1b1c04581a70dba 0x57c0818745001a) (w 0x600980170002 0x1d140ef860101a5 0x4340e8400d8206 0x364004401f8df6))) (q (q (w 0x23cc25b84770256 0xcb41868024805f 0xbc012c4bd03a6 0x1d1407c81a702be) (w 0x151c28e810303a2 0x7e000801f0026 0x18741dc826d0dfd 0xb5c0a9402f813a)) (q (w 0xbc3798583063a 0x12e425b83b308d2 0x764335809d0c62 0x41c07c8547004a) (w 0x69c0af81d10216 0x43437d81030e8a 0x4c28e801f03a2 0x4a00fc6d10002))))) (q (q (q (q (w 0x7e368801f124a 0x11a40b6830f0b05 0x74095888504b2 0x19ac08185e10136) (w 0x1acc07c801303b2 0x13cc036401d81fe 0x1bfc4718263072a 0x743838617118e)) (q (w 0x41c09f86810c3a 0x69c0af81d10216 0x1bec009809d0b6a 0x7604e85b50a1e) (w 0xdac35e820502c9 0x80c2ca84f10356 0x57c00e86f90d5a 0x16d40e881a701fe))) (q (q (w 0x1d3c09f8681013a 0x1b44009801f0002 0x144c23481e8803b 0x43437d80cf114e) (w 0x1f4a00fc1d101f2 0x33c43b855902a2 0x96006815f1172 0x1bfc1ea802d11b1)) (q (w 0x94016c27701ba 0x340af81cf1172 0x20c03a84370a3a 0x4c00e801f010e) (w 0x642a940258002 0xf6c04283f105ae 0x17bc03a8013007e 0xb409288610206)))) (q (q (q (w 0x20c21b851d0ace 0x73c383815f010e 0x146c0678075001a 0x400e801f004a) (w 0xd437186d10026 0xfc02b88b88003 0x156409e85da801b 0x6ec280821511e2)) (q (w 0x31c07882d702ca 0x540f680e50182 0x69414d40198dc6 0x6400ec6c10dea) (w 0x2742da86e3021a 0x4fc34081030bde 0x660098001017e 0x5d425f82810769))) (q (q (w 0x1bfc1ec80110352 0x1b8c08680dd0dea 0x27431886290b6a 0x64008c015017e) (w 0x66009851d0002 0x31c20980fd0119 0x5400e809b01ca 0x2742da86e3021a)) (q (w 0x2fc00c813f0d02 0x4200cc0130002 0x4c00080190a3a 0x43449285d88023) (w 0x4c00080bf0dc6 0xd4008801702be 0x362f1800c8023 0x1c1c14181ad11c5)))))))) (q (q (q (q (q (q (w 0x6942ec8075001a 0x434360813f0d02 0x405f80350dc6 0x104048400d8022) (w 0x660728001002a 0xe9c05083e50fd1 0x23c40338529041a 0x6428d808d013e)) (q (w 0x3c40b285010782 0x3407280c1018e 0x400a81ed0026 0x360088035007e) (w 0x1c1c03084f90e09 0x1e40ec8643006a 0x44009800d0a32 0x1b040b38142801b))) (q (q (w 0x6605f86ff0fbe 0x8541d3805b0a61 0xbac0ea81bb0652 0x7b40a9816505ae) (w 0x17bc07880350dc6 0x188c37f401d8206 0x176403a845307e2 0x274318801d02be)) (q (w 0x2fc01a86e3021a 0xd400880dd0766 0x400680150032 0x1c6c03081208033) (w 0x121c27a83f90e0a 0xa6419e862307aa 0x27431880dd0dfe 0x4342ec8083002a)))) (q (q (q (w 0x57c05f80350dc6 0x3400c8035002e 0x4421b80010026 0x6c02440018da2) (w 0x7aa006c1e703ca 0x4600980490a3e 0x56c17882110099 0x48c0f54015810a)) (q (w 0x55c00980490012 0x12409840178002 0x22003c0070102 0xaa00cc00102ae) (w 0x21200ec6fb10be 0x7e009803f0a3e 0x82012c0050029 0x8609480ef01ce))) (q (q (w 0x400b82010265 0x33200bc0350032 0xf3c23088a50a5a 0x1cc28282d3075a) (w 0x22140a781150426 0x4bc07180e101aa 0x51c08b820103ca 0x82a015c013000e)) (q (w 0x6d4016c36b10ce 0xac008804901ee 0x5c00e814702ae 0x401a8019000e) (w 0xd403d40118026 0x5c00886fb0026 0x40098019000e 0x2dc2d74011806a))))) (q (q (q (q (w 0x5e1cf813f0cb2 0x2402981e70402 0x4438380010256 0x80400540098026) (w 0x443838013002e 0x2a437a400b8002 0x5e08185e100c2 0x24003809b0039)) (q (w 0x400980110016 0x2dc0134007806a 0x1d40ad825900fe 0x4c002812903d6) (w 0x2601a8001000e 0x2e100809303cd 0x217c371824b0d65 0x340ff8009006a))) (q (q (w 0x4c00380030016 0x408980038002 0x2610081f8800f 0xc01080170025) (w 0x40038009006a 0x260a186fe800f 0x3b400386fb0fbe 0x4001815f01ce)) (q (w 0xe7407480f6800f 0xbbc17f400b914e 0x49c12c80270dc6 0x1b5c03a800b0a32) (w 0x64091813303d6 0x1c11880350026 0x804490400b8002 0x56c12c80c4801b)))) (q (q (q (w 0x146c03480350e0e 0x8c400580350026 0x512008c001000e 0x40c2f08061016e) (w 0x4409181eb00ea 0x2c28d8069001a 0xd400080130462 0x44c000400b800e)) (q (w 0x400580070146 0xa41ce81608017 0x78c3714011880e 0x14740078017813a) (w 0x1c00880350df6 0x3e000810f0016 0x18c20c80750171 0xfc41fc813b0b42))) (q (q (w 0x130419f8047036e 0x11b419e8105098a 0x1b0403086ff0d66 0x18c42f786a30dc6) (w 0x27408180170b7a 0x1f7c2a386fb086e 0x64008810f001e 0x3401a800b0026)) (q (w 0x360008147000e 0x27431886210dfd 0x8c3ef845307e2 0x14052822d0122) (w 0x1c0008147001a 0x5a2002c00b0df6 0x3601a8a170a86 0xd400280150025)))))) (q (q (q (w 0x4003800b001a 0x1b8c420861a801f 0x7c0f280350df6 0x2c002813f0ce6) (w 0x4007810f000e 0x1b8c42f82aa8023 0x5601a809d0c52 0x4007810f0016)) (q (w 0x1400680250022 0x1c01a80010026 0x408980058016 0x540ff81fc801b) (w 0x2c00280e7001a 0xb2002c001000e 0x640a3812f01c6 0x7940f3801b006a))) (q (w 0x21400281ed0002 0x6c00181690a3e 0x400981e503ce 0x2fa001c00503da) (w 0x3b43ef815f0012 0x4002800301ce 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h48 h55 h57 h59 h61 h95 h96 h97 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s2514915 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z811 96),Z1886,Z3620⟩,⟨Z310,(R Z1074 u81 81),Z2117,Z3873⟩,⟨Z519,(R u82 Z1322 82),Z2364,Z4127⟩,⟨Z650,Z1534,(R (R (R (R u57 Z2934 57) u58 58) u59 59) u61 61),Z650⟩⟩,⟨⟨(R u65 Z128 65),Z948,(R u98 Z1932 98),Z3716⟩,⟨Z342,Z1132,Z2188,Z3908⟩,⟨Z550,(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z550⟩,⟨Z669,(R u128 (R u96 Z1650 96) 128),Z3318,Z669⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z986 18),(R Z1979 u55 55),Z3786⟩,⟨Z391,(R u56 Z1186 56),Z2227,(R (R Z3952 u48 48) u112 112)⟩,⟨Z594,(R u96 Z1426 96),Z2683,Z594⟩,⟨Z720,Z1778,Z3436,Z720⟩⟩,⟨⟨Z249,Z1038,(R (R Z2058 u112 112) u120 120),Z3830⟩,⟨(R u65 Z446 65),(R u57 Z1248 57),Z2307,Z4040⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),(R Z2751 u125 125),Z619⟩,⟨Z761,(R u98 Z1829 98),Z3543,Z761⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z820 96),Z1893,Z3641⟩,⟨Z318,(R u18 Z1095 18),(R u98 Z2145 98),Z3879⟩,⟨Z525,Z1337,(R u63 Z2396 63),Z4153⟩,⟨Z654,(R u63 Z1566 63),(R u60 Z3091 60),Z654⟩⟩,⟨⟨Z141,Z952,(R u98 Z1942 98),Z3722⟩,⟨Z346,(R Z1154 u55 55),(R Z2196 u59 59),Z3919⟩,⟨Z556,Z1394,(R (R Z2641 u119 119) u123 123),Z556⟩,⟨Z677,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3325,Z677⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1000 82),Z1997,Z3792⟩,⟨Z403,(R u96 Z1210 96),(R u60 Z2239 60),Z3965⟩,⟨Z601,(R Z1444 u124 124),Z2706,Z601⟩,⟨Z724,Z1790,Z3488,Z724⟩⟩,⟨⟨Z282,Z1051,Z2064,Z3835⟩,⟨(R u65 Z452 65),Z1262,(R Z2324 u111 111),Z4053⟩,⟨Z626,(R (R Z1499 u95 95) u125 125),(R u56 Z2756 56),Z626⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1839 98),Z3574,(R (R Z775 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z910 82),(R Z1900 u97 97),Z3658⟩,⟨Z330,(R u82 Z1109 82),(R u98 Z2157 98),Z3883⟩,⟨Z541,(R Z1363 u59 59),(R u63 Z2402 63),Z541⟩,⟨Z659,(R u63 Z1572 63),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z659⟩⟩,⟨⟨Z176,Z963,(R u98 Z1949 98),Z3739⟩,⟨Z350,Z1161,Z2211,Z3930⟩,⟨Z562,(R u60 Z1403 60),(R (R Z2645 u119 119) u123 123),Z562⟩,⟨Z703,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3333,Z703⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),Z3806⟩,⟨(R u1 Z421 1),(R u96 Z1222 96),(R (R Z2275 u112 112) u124 124),(R (R Z3972 u48 48) u112 112)⟩,⟨Z607,Z1464,(R (R Z2722 u55 55) u61 61),Z607⟩,⟨Z745,(R Z1795 u97 97),Z3500,Z745⟩⟩,⟨⟨(R Z296 u66 66),Z1058,(R u57 Z2080 57),Z3854⟩,⟨Z498,(R (R Z1285 u81 81) u121 121),Z2329,Z4060⟩,⟨Z631,(R u62 Z1509 62),Z2789,Z631⟩,⟨Z779,Z1852,Z3582,Z779⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z926,(R u34 Z1906 34),Z3683⟩,⟨Z335,(R u82 Z1120 82),Z2170,Z3897⟩,⟨Z545,Z1369,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z545⟩,⟨Z665,(R u96 Z1646 96),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z665⟩⟩,⟨⟨(R Z190 u66 66),(R Z969 u81 81),Z1969,Z3765⟩,⟨Z375,(R (R Z1179 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3944⟩,⟨Z573,(R Z1415 u32 32),(R u56 Z2653 56),Z573⟩,⟨Z715,Z1764,Z3341,Z715⟩⟩,⟨⟨(R u65 Z238 65),Z1023,(R u56 Z2017 56),Z3826⟩,⟨(R u65 Z437 65),Z1236,(R Z2297 u61 61),(R (R Z4025 u48 48) u112 112)⟩,⟨Z614,(R Z1473 u61 61),Z2745,Z614⟩,⟨Z750,Z1824,Z3538,Z750⟩⟩,⟨⟨Z305,Z1069,(R Z2112 u97 97),Z3861⟩,⟨Z512,(R u18 Z1299 18),(R u62 Z2348 62),Z4109⟩,⟨Z645,(R u96 Z1527 96),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z645⟩,⟨Z805,(R Z1875 u33 33),Z3594,Z805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z814,Z1887,Z3632⟩,⟨Z314,Z1076,(R u34 Z2119 34),Z3874⟩,⟨Z520,(R u82 Z1325 82),(R (R Z2376 u112 112) u126 126),Z4128⟩,⟨Z651,(R u96 Z1538 96),(R (R (R (R u57 Z2935 57) u58 58) u59 59) u61 61),Z651⟩⟩,⟨⟨(R u65 Z129 65),Z949,(R u98 Z1936 98),Z3718⟩,⟨Z343,Z1141,(R Z2191 u59 59),(R (R Z3909 u48 48) u112 112)⟩,⟨Z551,(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z551⟩,⟨Z670,(R u128 (R u96 Z1651 96) 128),Z3319,Z670⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z997 82),(R Z1982 u55 55),Z3787⟩,⟨Z398,(R u56 Z1189 56),(R u60 Z2231 60),Z3956⟩,⟨Z595,Z1428,(R (R (R Z2694 u114 114) u120 120) u124 124),Z595⟩,⟨Z721,Z1780,Z3462,Z721⟩⟩,⟨⟨Z262,Z1039,(R (R Z2061 u112 112) u120 120),Z3831⟩,⟨(R u65 Z447 65),(R u57 Z1251 57),Z2309,(R (R Z4041 u48 48) u112 112)⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z620⟩,⟨(R Z771 u95 95),(R u98 Z1836 98),Z3559,(R Z771 u95 95)⟩⟩⟩,⟨⟨⟨Z88,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1894,Z3642⟩,⟨Z320,(R u82 Z1103 82),(R u98 Z2148 98),Z3880⟩,⟨Z529,Z1341,(R u63 Z2398 63),Z529⟩,⟨Z656,(R u63 Z1568 63),(R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64),Z656⟩⟩,⟨⟨Z146,Z960,(R u98 Z1943 98),Z3733⟩,⟨Z347,(R Z1155 u55 55),Z2198,Z3923⟩,⟨Z557,Z1397,(R (R Z2642 u119 119) u123 123),Z557⟩,⟨Z681,(R u98 Z1735 98),Z3327,Z681⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z3801⟩,⟨Z404,(R u96 Z1213 96),(R u60 Z2243 60),Z3969⟩,⟨Z604,Z1447,Z2707,Z604⟩,⟨Z726,Z1791,Z3489,Z726⟩⟩,⟨⟨Z287,Z1052,(R u57 Z2067 57),Z3837⟩,⟨Z459,Z1264,(R (R Z2325 u111 111) u125 125),Z4055⟩,⟨Z627,Z1500,(R u56 Z2757 56),Z627⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1840 98),Z3575,(R (R Z776 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1901 u97 97),Z3661⟩,⟨Z331,(R u82 Z1113 82),(R u98 Z2158 98),Z3884⟩,⟨Z542,(R Z1364 u59 59),Z2488,Z542⟩,⟨Z660,(R u63 Z1573 63),(R (R u62 (R (R Z3198 u58 58) u61 61) 62) u64 64),Z660⟩⟩,⟨⟨Z184,(R Z964 u81 81),(R u98 Z1950 98),Z3745⟩,⟨Z351,Z1167,(R (R Z2217 u111 111) u123 123),(R (R Z3931 u48 48) u112 112)⟩,⟨Z564,(R u60 Z1404 60),(R (R Z2646 u119 119) u123 123),Z564⟩,⟨Z704,Z1746,Z3335,Z704⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3808⟩,⟨(R u1 Z424 1),(R u96 Z1225 96),Z2276,Z3975⟩,⟨Z611,(R Z1469 u61 61),(R (R Z2724 u55 55) u61 61),Z611⟩,⟨Z747,(R Z1796 u97 97),Z3521,Z747⟩⟩,⟨⟨(R Z298 u66 66),Z1063,(R Z2086 u33 33),Z3858⟩,⟨Z501,(R (R Z1286 u81 81) u121 121),(R u62 Z2335 62),Z4104⟩,⟨Z632,(R u62 Z1510 62),(R (R (R Z2801 u114 114) u120 120) u126 126),Z632⟩,⟨Z782,Z1866,Z3589,Z782⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z934,(R u34 Z1910 34),Z3684⟩,⟨Z336,(R u82 Z1121 82),Z2171,Z3901⟩,⟨Z546,Z1370,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z546⟩,⟨Z666,(R u128 (R u96 Z1647 96) 128),(R u63 Z3246 63),Z666⟩⟩,⟨⟨(R Z191 u66 66),Z970,Z1971,Z3773⟩,⟨Z376,(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3945⟩,⟨Z585,(R u96 Z1421 96),(R u60 Z2656 60),Z585⟩,⟨Z716,(R Z1768 u33 33),Z3392,Z716⟩⟩,⟨⟨(R u65 Z239 65),Z1025,(R u56 Z2021 56),Z3827⟩,⟨(R u65 Z440 65),(R u57 Z1239 57),(R Z2299 u61 61),Z4034⟩,⟨Z616,Z1478,(R (R Z2747 u119 119) u125 125),Z616⟩,⟨Z751,(R u98 Z1826 98),Z3539,Z751⟩⟩,⟨⟨Z307,(R Z1070 u81 81),(R (R Z2114 u97 97) u121 121),Z3862⟩,⟨Z513,(R Z1311 u58 58),(R u62 Z2349 62),(R (R Z4115 u48 48) u112 112)⟩,⟨Z646,(R u96 Z1528 96),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z646⟩,⟨(R u96 Z806 96),Z1880,Z3595,(R u96 Z806 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z815 96),Z1888,Z3635⟩,⟨Z315,(R u18 Z1081 18),(R u34 Z2122 34),Z3875⟩,⟨Z522,(R u82 Z1328 82),(R (R Z2381 u112 112) u126 126),(R (R Z4135 u48 48) u112 112)⟩,⟨Z652,(R u96 Z1540 96),(R (R (R u57 Z2938 57) u59 59) u61 61),Z652⟩⟩,⟨⟨(R u65 Z130 65),Z950,(R u98 Z1937 98),Z3719⟩,⟨Z344,(R Z1151 u55 55),(R Z2193 u59 59),Z3912⟩,⟨Z554,(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z554⟩,⟨Z674,(R u128 (R u96 Z1652 96) 128),Z3321,Z674⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z998 82),(R Z1983 u55 55),Z3789⟩,⟨Z400,(R u56 Z1192 56),Z2232,Z3963⟩,⟨Z599,(R u96 Z1432 96),(R (R (R Z2699 u114 114) u120 120) u124 124),Z599⟩,⟨Z722,Z1781,Z3465,Z722⟩⟩,⟨⟨Z275,(R Z1044 u17 17),(R (R Z2062 u112 112) u120 120),Z3832⟩,⟨(R u65 Z449 65),(R u57 Z1254 57),Z2320,Z4044⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2753,Z621⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1837 98),Z3566,(R (R Z773 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z906 82),Z1898,Z3644⟩,⟨Z328,(R u82 Z1107 82),(R u98 Z2152 98),Z3881⟩,⟨Z531,Z1344,(R u63 Z2399 63),Z531⟩,⟨Z657,(R u63 Z1569 63),(R (R u60 (R (R Z3093 u58 58) u59 59) 60) u64 64),Z657⟩⟩,⟨⟨Z172,Z961,(R u98 Z1944 98),Z3735⟩,⟨Z348,Z1156,Z2200,Z3928⟩,⟨Z558,(R u60 Z1398 60),(R Z2643 u119 119),Z558⟩,⟨Z687,(R u98 Z1736 98),Z3328,Z687⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1008 82),(R Z2006 u111 111),Z3803⟩,⟨Z405,Z1214,Z2253,Z3970⟩,⟨Z605,Z1453,Z2710,Z605⟩,⟨Z729,Z1792,Z3495,Z729⟩⟩,⟨⟨Z288,Z1053,(R u57 Z2076 57),Z3839⟩,⟨Z486,Z1267,(R (R Z2326 u111 111) u125 125),(R (R Z4056 u48 48) u112 112)⟩,⟨Z628,Z1506,(R u62 (R u56 Z2767 56) 62),Z628⟩,⟨Z777,(R u98 Z1841 98),Z3577,Z777⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z917,(R Z1903 u97 97),Z3670⟩,⟨Z333,(R u82 Z1114 82),(R u98 Z2160 98),Z3885⟩,⟨Z543,(R Z1366 u59 59),(R u57 Z2499 57),Z543⟩,⟨Z663,(R u96 Z1644 96),(R (R u62 (R (R Z3199 u58 58) u61 61) 62) u64 64),Z663⟩⟩,⟨⟨Z185,(R Z966 u81 81),Z1955,Z3756⟩,⟨Z362,(R Z1176 u95 95),(R Z2218 u111 111),Z3934⟩,⟨Z571,(R u60 Z1410 60),Z2647,Z571⟩,⟨Z713,Z1751,Z3337,Z713⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1012 82),Z2011,Z3809⟩,⟨(R u1 Z426 1),(R Z1231 u120 120),Z2283,Z3976⟩,⟨Z612,(R Z1470 u61 61),(R (R Z2726 u55 55) u61 61),Z612⟩,⟨Z748,(R u34 Z1801 34),Z3524,Z748⟩⟩,⟨⟨Z300,Z1064,Z2091,Z3859⟩,⟨(R Z509 u66 66),(R (R Z1287 u81 81) u121 121),(R u62 Z2337 62),(R (R Z4105 u48 48) u112 112)⟩,⟨Z633,(R u62 Z1519 62),(R (R (R Z2805 u114 114) u120 120) u126 126),Z633⟩,⟨Z788,Z1867,Z3591,Z788⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z935,(R u34 Z1911 34),Z3686⟩,⟨Z340,Z1129,Z2177,Z3902⟩,⟨Z547,Z1375,Z2594,Z547⟩,⟨Z667,(R u128 (R u96 Z1648 96) 128),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z667⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z972 18),Z1973,Z3774⟩,⟨Z377,(R (R Z1181 u95 95) u119 119),Z2223,Z3949⟩,⟨Z586,Z1423,(R u60 (R u56 Z2664 56) 60),Z586⟩,⟨Z718,(R Z1769 u33 33),Z3397,Z718⟩⟩,⟨⟨Z244,Z1032,Z2041,Z3828⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),(R Z2300 u61 61),Z4038⟩,⟨Z617,Z1481,(R (R Z2748 u119 119) u125 125),Z617⟩,⟨Z752,(R u98 Z1827 98),Z3540,Z752⟩⟩,⟨⟨Z308,(R Z1071 u81 81),(R (R Z2115 u97 97) u121 121),Z3866⟩,⟨Z517,(R u82 Z1316 82),(R Z2351 u48 48),Z4119⟩,⟨Z647,(R u96 Z1529 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z647⟩,⟨Z808,Z1881,Z3596,Z808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z817 96),Z1892,Z3639⟩,⟨Z317,(R u18 Z1087 18),(R u34 Z2128 34),Z3877⟩,⟨Z524,(R u82 Z1331 82),(R u63 Z2394 63),(R (R Z4136 u48 48) u112 112)⟩,⟨Z653,(R Z1551 u126 126),(R (R (R (R Z3012 u114 114) u121 121) u124 124) u126 126),Z653⟩⟩,⟨⟨Z139,Z951,(R u98 Z1938 98),Z3721⟩,⟨Z345,(R Z1153 u55 55),(R Z2195 u59 59),Z3913⟩,⟨Z555,(R (R Z1393 u95 95) u123 123),Z2636,Z555⟩,⟨Z675,(R u96 (R Z1653 u95 95) 96),Z3323,Z675⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z999 82),(R Z1984 u55 55),Z3791⟩,⟨Z401,(R u56 Z1201 56),(R u60 Z2233 60),Z3964⟩,⟨Z600,(R u96 Z1437 96),Z2700,Z600⟩,⟨Z723,Z1789,Z3467,Z723⟩⟩,⟨⟨Z281,(R Z1046 u17 17),(R (R Z2063 u112 112) u120 120),Z3833⟩,⟨(R u65 Z450 65),(R Z1256 u17 17),(R (R Z2323 u111 111) u125 125),Z4045⟩,⟨Z622,(R Z1498 u125 125),(R u62 (R u56 Z2755 56) 62),Z622⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1838 98),Z3572,(R (R Z774 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z907 82),(R Z1899 u97 97),Z3651⟩,⟨Z329,(R u82 Z1108 82),(R u98 Z2154 98),Z3882⟩,⟨Z539,Z1355,(R u63 Z2401 63),Z539⟩,⟨Z658,(R u63 Z1571 63),(R (R u60 (R (R Z3094 u58 58) u59 59) 60) u64 64),Z658⟩⟩,⟨⟨Z175,Z962,(R u98 Z1948 98),Z3738⟩,⟨Z349,Z1158,Z2205,Z3929⟩,⟨Z559,Z1402,(R Z2644 u123 123),Z559⟩,⟨Z691,(R u98 Z1739 98),Z3331,Z691⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z3805⟩,⟨Z406,(R u96 Z1216 96),Z2258,Z3971⟩,⟨Z606,Z1455,(R (R Z2721 u55 55) u61 61),Z606⟩,⟨Z735,(R Z1794 u97 97),Z3496,Z735⟩⟩,⟨⟨Z293,Z1057,Z2077,Z3841⟩,⟨Z497,Z1273,(R (R Z2328 u111 111) u125 125),Z4059⟩,⟨Z630,(R u62 Z1507 62),(R u62 (R u56 Z2768 56) 62),Z630⟩,⟨Z778,Z1850,Z3579,Z778⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z922,(R Z1904 u97 97),Z3680⟩,⟨Z334,(R u82 Z1115 82),(R u98 Z2161 98),Z3886⟩,⟨Z544,(R Z1367 u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z544⟩,⟨Z664,(R u128 (R u96 Z1645 96) 128),(R (R u62 (R (R Z3200 u58 58) u61 61) 62) u64 64),Z664⟩⟩,⟨⟨Z187,(R Z967 u81 81),Z1958,Z3763⟩,⟨Z373,(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3940⟩,⟨Z572,(R u60 Z1414 60),(R u60 (R u56 Z2652 56) 60),Z572⟩,⟨Z714,Z1763,Z3339,Z714⟩⟩,⟨⟨(R u65 Z237 65),Z1021,(R u56 Z2014 56),Z3823⟩,⟨(R u65 Z434 65),Z1235,Z2285,Z4017⟩,⟨Z613,(R Z1471 u61 61),Z2733,Z613⟩,⟨Z749,(R u34 Z1810 34),Z3536,Z749⟩⟩,⟨⟨Z304,Z1065,Z2103,Z3860⟩,⟨(R Z510 u66 66),Z1288,(R u62 Z2339 62),Z4108⟩,⟨Z634,(R u62 Z1520 62),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z634⟩,⟨Z804,(R Z1874 u33 33),Z3593,Z804⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z940 u17 17),(R u34 Z1916 34),Z3697⟩,⟨Z341,Z1130,Z2183,Z3906⟩,⟨Z548,Z1381,(R (R Z2615 u55 55) u59 59),Z548⟩,⟨Z668,(R u96 Z1649 96),Z3317,Z668⟩⟩,⟨⟨Z194,(R u18 Z981 18),Z1976,Z3784⟩,⟨Z378,Z1182,(R u60 Z2226 60),Z3951⟩,⟨Z593,(R u96 Z1425 96),(R u60 (R u56 Z2665 56) 60),Z593⟩,⟨Z719,Z1777,Z3399,Z719⟩⟩,⟨⟨Z247,Z1037,Z2044,Z3829⟩,⟨(R u65 Z443 65),Z1247,(R Z2302 u61 61),Z4039⟩,⟨Z618,(R Z1494 u95 95),(R (R Z2750 u119 119) u125 125),Z618⟩,⟨Z755,(R u98 Z1828 98),Z3542,Z755⟩⟩,⟨⟨Z309,(R Z1072 u81 81),(R (R Z2116 u97 97) u121 121),Z3868⟩,⟨Z518,(R u82 Z1319 82),Z2362,(R (R Z4124 u48 48) u112 112)⟩,⟨Z648,Z1532,(R (R (R (R u57 Z2933 57) u58 58) u59 59) u61 61),Z648⟩,⟨(R u96 Z809 96),Z1882,Z3613,(R u96 Z809 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
