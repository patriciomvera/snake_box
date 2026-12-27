import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849709) (lf 6510321693) (lf 128653330300956)) (node (lf 113811198697611) (lf 103916399648939) (lf 1117024664621220008) (lf 128657893703776)) (node (lf 3246879176145877778440) (lf 8560262142083443769480) (lf 139104664576181) (lf 3246879176145877778440)) (node (lf 96218610196615) (lf 5839167571) (lf 8658067569) (lf 96218610196615))) (node (node (lf 13355901063) (lf 102816485367955) (lf 6510338079) (lf 138549069316126)) (node (lf 3422773267) (lf 139100905906333) (lf 139104396091627) (lf 138554706460786)) (node (lf 102815008792731) (lf 14832771277) (lf 1117025763931635894) (lf 102815008792731)) (node (lf 12416524425) (lf 14564368533) (lf 3309875) (lf 12416524425))) (node (node (lf 11476787339) (lf 16443220149) (lf 15101264080) (lf 136351656640566)) (node (lf 117108525703317) (lf 56630687899719) (lf 7449960495) (lf 117108525703317)) (node (lf 990895282651824268) (lf 114363102478534) (lf 1024123) (lf 990895282651824268)) (node (lf 837765199746654346) (lf 66526426882073) (lf 3219847) (lf 837765199746654346))) (node (node (lf 25840603750411) (lf 66524279136281) (lf 15638257863) (lf 1966192)) (node (lf 87421443301511) (lf 1035941177416278150) (lf 1990771) (lf 87421443301511)) (node (lf 18144022437905) (lf 123709085573321) (lf 139104597410012) (lf 18144022437905)) (node (lf 4058562945784431853582) (lf 136904298930377) (lf 113259898847256) (lf 4058562945784431853582)))) (node (node (node (lf 9799024774) (lf 132503030833297) (lf 123709890928797) (lf 138548935098396)) (node (lf 113811198828687) (lf 103366643826842) (lf 4501501008774590709802) (lf 138553498501216)) (node (lf 972878684850667668) (lf 113813212455051) (lf 1135043461982863540) (lf 972878684850667668)) (node (lf 127005875364007) (lf 7718199315) (lf 8657969249) (lf 127005875364007))) (node (node (lf 110511187370119) (lf 133603213598867) (lf 6376054863) (lf 126455514972206)) (node (lf 10403111059) (lf 4228341815) (lf 139104127639725) (lf 10403111059)) (node (lf 102815008776331) (lf 1695823) (lf 576527280542253112) (lf 102815008776331)) (node (lf 58827831877675) (lf 1761367) (lf 3293509) (lf 58827831877675))) (node (node (lf 13624500363) (lf 279253966913847318) (lf 194620672491619) (lf 117660227125306)) (node (lf 1237015) (lf 12027736546106405347334) (lf 1974385) (lf 1237015)) (node (lf 34636696870935) (lf 113813011087502) (lf 8255332411) (lf 34636696870935)) (node (lf 11879686315) (lf 123709622509781) (lf 102264245534736) (lf 11879686315))) (node (node (lf 81605370723237347941498886) (lf 136901614297241) (lf 127008828350631) (lf 123159127523406)) (node (lf 118207768879239) (lf 5973352521) (lf 549502933931933746) (lf 118207768879239)) (node (lf 53328528777241) (lf 123709085573265) (lf 1139544861982818492) (lf 53328528777241)) (node (lf 97318524510351) (lf 9150593986187843240136) (lf 128653061865496) (lf 97318524510351)))) (node (node (node (lf 9597689991) (lf 1080961229026295952) (lf 139103053717661) (lf 113260301500446)) (node (lf 792713258540826760) (lf 68723570860077) (lf 129758144512170) (lf 136354877866086)) (node (lf 1269787) (lf 128656552321162) (lf 2040023) (lf 1269787)) (node (lf 1035927981128999046) (lf 133055135768722) (lf 3227907) (lf 1035927981128999046))) (node (node (lf 900812294115631238) (lf 3825639475) (lf 4722803383716721393744) (lf 102266795671606)) (node (lf 14161240211) (lf 4228309023) (lf 1135037413930401964) (lf 14161240211)) (node (lf 1286173) (lf 4058707078566841499718) (lf 16712114361) (lf 1286173)) (node (lf 96218878664843) (lf 423386199232135190) (lf 3318163) (lf 96218878664843))) (node (node (lf 112710479093899) (lf 12416639143) (lf 16242229475) (lf 133053390143546)) (node (lf 47830836371475) (lf 127008023060679) (lf 132507057660081) (lf 47830836371475)) (node (lf 3468267126078467915790) (lf 53331750412305) (lf 2072701) (lf 3468267126078467915790)) (node (lf 11879686285) (lf 136904298930391) (lf 136349106503696) (lf 11879686285))) (node (node (lf 87420906365063) (lf 1116994424628740264) (lf 66528037642343) (lf 136353267253326)) (node (lf 100615985488007) (lf 15638012103) (lf 134706483716275) (lf 100615985488007)) (node (lf 160532187676712) (lf 132505178579089) (lf 1056831) (lf 160532187676712)) (node (lf 792729753094504590) (lf 549490837760393290) (lf 86871887822876) (lf 792729753094504590)))) (node (node (node (lf 10134610055) (lf 63225878437907) (lf 1135028616360984732) (lf 128653464518686)) (node (lf 936845489248239752) (lf 103916399599773) (lf 1941613) (lf 136355146301546)) (node (lf 2080595979) (lf 7315529805) (lf 1990839) (lf 2080595979)) (node (lf 15637749927) (lf 14832804051) (lf 3244303) (lf 15637749927))) (node (node (lf 5033287691) (lf 12685090997) (lf 123709890961617) (lf 123157516910646)) (node (lf 99516071190675) (lf 1745097) (lf 7584211023) (lf 99516071190675)) (node (lf 990878240020267148) (lf 114912858300615) (lf 136905641238713) (lf 990878240020267148)) (node (lf 102816082649227) (lf 1777753) (lf 3178861) (lf 102816082649227))) (node (node (lf 1171471) (lf 828762948696850582) (lf 495453140528414758) (lf 1753174)) (node (lf 84023517546404981246148614) (lf 118211393151111) (lf 1085497268139327664) (lf 84023517546404981246148614)) (node (lf 87421510402190) (lf 62128917192721) (lf 139104664527069) (lf 87421510402190)) (node (lf 8707709976289488486540) (lf 136903762043033) (lf 95667712540696) (lf 8707709976289488486540))) (node (node (lf 113810124972175) (lf 32439015923739) (lf 136905372803273) (lf 128657222615126)) (node (lf 7896026202252887867526) (lf 14027399305) (lf 68727597867123) (lf 7896026202252887867526)) (node (lf 12081004712) (lf 132506252353681) (lf 909375) (lf 12081004712)) (node (lf 1450033) (lf 1810525) (lf 113260167282716) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 8389369885) (lf 131951865233436)) (node (lf 96217938911367) (lf 103916399583387) (lf 1925227) (lf 131956428636256)) (node (lf 84122774184073) (lf 1663051) (lf 139104933028053) (lf 84122774184073)) (node (lf 127005338443943) (lf 7718215763) (lf 8658067553) (lf 127005338443943))) (node (node (lf 13356032135) (lf 133603213615283) (lf 778327) (lf 100067235512366)) (node (lf 10134659219) (lf 851282596235411612) (lf 132507057873101) (lf 138555109113976)) (node (lf 102814874558611) (lf 15906513101) (lf 2039929) (lf 102814874558611)) (node (lf 15637881001) (lf 16443482325) (lf 3326259) (lf 15637881001))) (node (node (lf 13624270987) (lf 1499191) (lf 123709823844560) (lf 138550679928886)) (node (lf 117110136316053) (lf 56630687948871) (lf 7449927759) (lf 117110136316053)) (node (lf 1302559) (lf 936862535504150670) (lf 8389615675) (lf 1302559)) (node (lf 1053944579064430763) (lf 66526963769429) (lf 83572547584016) (lf 1053944579064430763))) (node (node (lf 25840603750407) (lf 101717107974297) (lf 15638257831) (lf 1982578)) (node (lf 100615985504407) (lf 1035945575462789254) (lf 64329148555347) (lf 100615985504407)) (node (lf 53328528793625) (lf 132505178595529) (lf 139104597409980) (lf 53328528793625)) (node (lf 4058562945784431820814) (lf 123709622395033) (lf 117657945423896) (lf 4058562945784431820814)))) (node (node (node (lf 1543626759) (lf 132503030800529) (lf 139103322218701) (lf 100066161770526)) (node (lf 7600842263877932630150) (lf 103366643761306) (lf 130307900137643) (lf 128658296356966)) (node (lf 7969822186296669536392) (lf 129206375243915) (lf 1117027414004367540) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 118211795902611) (lf 3162371) (lf 127005338427527))) (node (node (lf 92919001391241) (lf 837769598330101906) (lf 6376054815) (lf 128654538260526)) (node (lf 12013723795) (lf 4228341807) (lf 139104396091597) (lf 12013723795)) (node (lf 711654513434574986) (lf 44535523139655) (lf 576527279736946744) (lf 711654513434574986)) (node (lf 58827831894059) (lf 423386749323591750) (lf 3342661) (lf 58827831894059))) (node (node (lf 7453250302387237781643) (lf 279253416822489110) (lf 194621209395299) (lf 123157785346106)) (node (lf 30238650343447) (lf 118211393167559) (lf 62129856946257) (lf 30238650343447)) (node (lf 3468267126628559306774) (lf 1712209) (lf 1007723) (lf 3468267126628559306774)) (node (lf 12684992683) (lf 136903762043093) (lf 1179664) (lf 12684992683))) (node (node (lf 87420906365067) (lf 136901614280857) (lf 15503777959) (lf 126457662455886)) (node (lf 118209782161559) (lf 5436416009) (lf 549502933931802674) (lf 118209782161559)) (node (lf 53328528777233) (lf 132505178595473) (lf 1139544861982818492) (lf 53328528777233)) (node (lf 97318524477583) (lf 9150562459341049888920) (lf 131951596797976) (lf 97318524477583)))) (node (node (node (lf 10134560903) (lf 1080961228892078224) (lf 139103053652125) (lf 117658348077086)) (node (lf 936828446616682632) (lf 68723570860061) (lf 1062978719843958954) (lf 138553901154406)) (node (lf 2080612379) (lf 1679437) (lf 2039991) (lf 2080612379)) (node (lf 11879653543) (lf 5973385299) (lf 3293443) (lf 11879653543))) (node (node (lf 900812294652502150) (lf 12416622771) (lf 4722803383716721393696) (lf 1490998)) (node (lf 14161436819) (lf 4228243487) (lf 1135039063399170220) (lf 14161436819)) (node (lf 103914386186389) (lf 4058707078566841499662) (lf 16712016089) (lf 103914386186389)) (node (lf 129204361732267) (lf 14564384967) (lf 3162467) (lf 129204361732267))) (node (node (lf 95118293082253) (lf 12282388647) (lf 16242262243) (lf 136351925076026)) (node (lf 30238650327047) (lf 118210990497927) (lf 132506789224625) (lf 30238650327047)) (node (lf 10671571094) (lf 62127843434513) (lf 4722929499901061333084) (lf 10671571094)) (node (lf 15906250925) (lf 123709622509721) (lf 138548129792016) (lf 15906250925))) (node (node (lf 96216999387271) (lf 1116994424628740248) (lf 136905372803303) (lf 138552290541646)) (node (lf 118208171532423) (lf 13490512009) (lf 16309313715) (lf 118208171532423)) (node (lf 1417385) (lf 132506252353737) (lf 1007727) (lf 1417385)) (node (lf 96768768688270) (lf 549490837760393242) (lf 100066027552796) (lf 96768768688270)))) (node (node (node (lf 11208351879) (lf 11289668611578937106450) (lf 794719) (lf 131951999451166)) (node (lf 1204243) (lf 139100906021037) (lf 68727060930667) (lf 138554169589866)) (node (lf 3959676955) (lf 14027432139) (lf 1892567) (lf 3959676955)) (node (lf 12416589993) (lf 14295916693) (lf 3162391) (lf 12416589993))) (node (node (lf 11476770955) (lf 12416622741) (lf 123709823844560) (lf 126456051843126)) (node (lf 117108257235091) (lf 1745101) (lf 7584210991) (lf 117108257235091)) (node (lf 990895282651873428) (lf 114912858300559) (lf 1121530463204868280) (lf 990895282651873428)) (node (lf 129205167055019) (lf 53332287348809) (lf 3309933) (lf 129205167055019))) (node (node (lf 25840603766799) (lf 1515577) (lf 495453140528185382) (lf 1835104)) (node (lf 87421443301523) (lf 127007486173319) (lf 132506990543024) (lf 87421443301523)) (node (lf 18144022470681) (lf 123709085573325) (lf 139104664527037) (lf 18144022470681)) (node (lf 1433647) (lf 136904298930389) (lf 100065759117336) (lf 1433647))) (node (node (lf 113811198713999) (lf 4501284810151336230938) (lf 136905372803241) (lf 136353804124246)) (node (lf 7896026205551422750854) (lf 15638143177) (lf 66528306159669) (lf 7896026205551422750854)) (node (lf 1368103) (lf 8265082710607389065360) (lf 778303) (lf 1368103)) (node (lf 62125695688749) (lf 6510321749) (lf 117658213859356) (lf 62125695688749))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 68725987057693) (lf 133051376877596)) (node (lf 113810124955783) (lf 846779546229620890) (lf 4501501009324950700106) (lf 133055940280416)) (node (lf 828746454143238280) (lf 7181295691) (lf 139104933028021) (lf 828746454143238280)) (node (lf 100616656707719) (lf 7718232147) (lf 8658034801) (lf 100616656707719))) (node (node (lf 7305658333200028598407) (lf 102816619585683) (lf 778319) (lf 1425454)) (node (lf 10403094675) (lf 1135011022429913260) (lf 132507057873069) (lf 10403094675)) (node (lf 102814874558603) (lf 14027432077) (lf 576527280542384216) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 14832803989) (lf 3350935) (lf 8560118009301034123400))) (node (node (lf 11476885643) (lf 279253966913945638) (lf 1859683) (lf 1523770)) (node (lf 954862087250813074) (lf 56630151012359) (lf 7449927727) (lf 954862087250813074)) (node (lf 18144022454295) (lf 114363102478478) (lf 8255332459) (lf 18144022454295)) (node (lf 1053937981860438154) (lf 66526963769417) (lf 85771570872336) (lf 1053937981860438154))) (node (node (lf 43432789794823) (lf 136901614297269) (lf 128108608413863) (lf 2031736)) (node (lf 118208171548823) (lf 5436416071) (lf 67627683438675) (lf 118208171548823)) (node (lf 53328528793617) (lf 114912858284177) (lf 139104597278908) (lf 53328528793617)) (node (lf 4058562945234340462606) (lf 136904298930329) (lf 123155503644696) (lf 4058562945234340462606)))) (node (node (node (lf 2617368583) (lf 797232803100295312) (lf 123709890863261) (lf 102265185058846)) (node (lf 44532435656719) (lf 102816283967642) (lf 129207851638955) (lf 131956831289446)) (node (lf 972878684850667656) (lf 129206509461643) (lf 2040051) (lf 972878684850667656)) (node (lf 127005875298439) (lf 133055269994707) (lf 3187075) (lf 127005875298439))) (node (node (lf 110511187435657) (lf 1089971177462849682) (lf 6375989279) (lf 131953073193006)) (node (lf 14161207443) (lf 4228341791) (lf 139104396091565) (lf 14161207443)) (node (lf 837755303000948874) (lf 61028331806795) (lf 16712114409) (lf 837755303000948874)) (node (lf 58827831861259) (lf 423386749323591702) (lf 3162439) (lf 58827831861259))) (node (node (lf 86321394720907) (lf 101717107957927) (lf 133606435250403) (lf 126456320278586)) (node (lf 47830836387863) (lf 127007486189767) (lf 132507057856721) (lf 47830836387863)) (node (lf 3468267126628559306766) (lf 53331750412361) (lf 8255266875) (lf 3468267126628559306766)) (node (lf 15906218155) (lf 119311441764505) (lf 113259361976336) (lf 15906218155))) (node (node (lf 96216999387275) (lf 136901614182553) (lf 1044962122311188646) (lf 128656685744206)) (node (lf 100615985488019) (lf 14027399367) (lf 549502383035138098) (lf 100615985488019)) (node (lf 53328528744465) (lf 132506252353741) (lf 1056891) (lf 53328528744465)) (node (lf 96218744414351) (lf 8255152211) (lf 136349643374616) (lf 96218744414351)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 1135030266232471756) (lf 123155906297886)) (node (lf 936845489248256140) (lf 103916399665309) (lf 129758144315562) (lf 131957099724906)) (node (lf 3959660571) (lf 5436448843) (lf 1990887) (lf 3959660571)) (node (lf 12416524455) (lf 6241820693) (lf 3326211) (lf 12416524455))) (node (node (lf 1138699) (lf 12685058227) (lf 4722803383716721328160) (lf 113261912113206)) (node (lf 7748434236364146507923) (lf 178126521466952) (lf 7584211051) (lf 7748434236364146507923)) (node (lf 121506572181645) (lf 4058707078566841466894) (lf 16712016057) (lf 121506572181645)) (node (lf 102815948431499) (lf 14430036119) (lf 3309923) (lf 102815948431499))) (node (node (lf 112710479126669) (lf 12282388631) (lf 1892455) (lf 138550948364346)) (node (lf 47830836371463) (lf 127007083520135) (lf 132506990739664) (lf 47830836371463)) (node (lf 10671571086) (lf 62128917192781) (lf 4722929499901061333052) (lf 10671571086)) (node (lf 12684992653) (lf 136903762043081) (lf 85772107743256) (lf 12684992653))) (node (node (lf 113809185431687) (lf 1116994424628641944) (lf 132506789404873) (lf 123159664394326)) (node (lf 118209782210711) (lf 14564335817) (lf 1099011914909499570) (lf 118209782210711)) (node (lf 1482921) (lf 123709085524113) (lf 1007679) (lf 1482921)) (node (lf 96768768655502) (lf 549490837760327706) (lf 102265050841116) (lf 96768768655502)))) (node (node (node (lf 13355835527) (lf 11289920815357093109778) (lf 6510338135) (lf 133051511095326)) (node (lf 1812111379) (lf 139100906021021) (lf 13429734148749316948012) (lf 136355548954736)) (node (lf 87421711769747) (lf 14832738507) (lf 1892535) (lf 87421711769747)) (node (lf 11879653513) (lf 14832836821) (lf 3178785) (lf 11879653513))) (node (node (lf 13624254603) (lf 16443187381) (lf 15101296856) (lf 128655075131446)) (node (lf 99516339626131) (lf 14228750536) (lf 7449960551) (lf 99516339626131)) (node (lf 990895282651873420) (lf 114912858267791) (lf 8389615731) (lf 990895282651873420)) (node (lf 129204361715851) (lf 66526963769431) (lf 3252619) (lf 129204361715851))) (node (node (lf 43432789811215) (lf 66524279136309) (lf 495452590436827174) (lf 1884262)) (node (lf 100615582834835) (lf 1035945575865450695) (lf 132506722107568) (lf 100615582834835)) (node (lf 18144022470673) (lf 132505178595533) (lf 139104664395965) (lf 18144022470673)) (node (lf 34637770711055) (lf 123709622493337) (lf 102264782405656) (lf 34637770711055))) (node (node (lf 96217938911371) (lf 4501284810151336165402) (lf 132506789159081) (lf 138552827412566)) (node (lf 1253401) (lf 14564270217) (lf 139104933028083) (lf 1253401)) (node (lf 56628540203047) (lf 8855378520966094717072) (lf 576527829895462974) (lf 56628540203047)) (node (lf 62125695688721) (lf 6510321741) (lf 123155772080156) (lf 62125695688721))))) (node (node (node (node (lf 1204363) (lf 132503030849681) (lf 139103322218709) (lf 136349911810076)) (node (lf 113811198697607) (lf 103366643826858) (lf 4501501009324950700074) (lf 136354475212896)) (node (lf 972861642219094152) (lf 129206509478091) (lf 139104664330421) (lf 972861642219094152)) (node (lf 100617059360903) (lf 5839151123) (lf 8658034785) (lf 100617059360903))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 778271) (lf 117659421818926)) (node (lf 12013707411) (lf 1135011022027194524) (lf 139104127639757) (lf 12013707411)) (node (lf 102815008776339) (lf 15906611405) (lf 576527280542384184) (lf 102815008776339)) (node (lf 1400875) (lf 16443416725) (lf 3178821) (lf 1400875))) (node (node (lf 13624369291) (lf 279253966913945622) (lf 63229100089443) (lf 113262180548666)) (node (lf 954862087519248530) (lf 56630687883271) (lf 7449731119) (lf 954862087519248530)) (node (lf 17044242358287) (lf 114363102445710) (lf 1007731) (lf 17044242358287)) (node (lf 1053944578930204810) (lf 66526963769369) (lf 86871082516496) (lf 1053944578930204810))) (node (node (lf 43433863667727) (lf 101717107875993) (lf 15504007335) (lf 2064508)) (node (lf 100615582834823) (lf 5973286983) (lf 549502933931933778) (lf 100615582834823)) (node (lf 18143888220177) (lf 132506252353743) (lf 139104060407996) (lf 18143888220177)) (node (lf 97318524510375) (lf 136903761928345) (lf 126454038577176) (lf 97318524510375)))) (node (node (node (lf 4764917767) (lf 1080961229026328720) (lf 139103322218653) (lf 1294366)) (node (lf 97316511015053) (lf 1548349) (lf 129758144512202) (lf 133056342933606)) (node (lf 972878684850651272) (lf 113263389532298) (lf 2040039) (lf 972878684850651272)) (node (lf 1035923583082487942) (lf 117661972979858) (lf 3195139) (lf 1035923583082487942))) (node (node (lf 110512261177481) (lf 1089973376486105234) (lf 1843297) (lf 136351119769646)) (node (lf 12013756563) (lf 4228309039) (lf 1080994218401956012) (lf 12013756563)) (node (lf 837756402512576650) (lf 61028197556239) (lf 16712114393) (lf 837756402512576650)) (node (lf 102816082665643) (lf 423386749323493398) (lf 3211591) (lf 102816082665643))) (node (node (lf 112709673787531) (lf 12416639155) (lf 15705358563) (lf 128655343566906)) (node (lf 47832447000599) (lf 113812943986823) (lf 132507057856689) (lf 47832447000599)) (node (lf 3468267126628559273998) (lf 62128917192783) (lf 1007675) (lf 3468267126628559273998)) (node (lf 12685025453) (lf 123709622509769) (lf 123154966773776) (lf 12685025453))) (node (node (lf 113809185431691) (lf 833265998702641304) (lf 1908841) (lf 131955220676686)) (node (lf 118208171532435) (lf 14564270279) (lf 16443662515) (lf 118208171532435)) (node (lf 10625756950164750401552) (lf 123709085556881) (lf 1056879) (lf 10625756950164750401552)) (node (lf 96768768688294) (lf 6241804315) (lf 138548666662936) (lf 96768768688294)))) (node (node (node (lf 13355786375) (lf 63225878470707) (lf 1008927826794610844) (lf 126454441230366)) (node (lf 936845489248256136) (lf 139100906021045) (lf 129207784521898) (lf 133056611369066)) (node (lf 2080595987) (lf 6241787981) (lf 1990871) (lf 2080595987)) (node (lf 11342766217) (lf 14564368595) (lf 3350935) (lf 11342766217))) (node (node (lf 1812062219) (lf 16443154611) (lf 4722803383716452892704) (lf 117659958689846)) (node (lf 86321931657363) (lf 1679561) (lf 7584211047) (lf 86321931657363)) (node (lf 846763051944411276) (lf 4058707078016750108686) (lf 136905641238745) (lf 846763051944411276)) (node (lf 129205167038635) (lf 972895731106496662) (lf 3342691) (lf 129205167038635))) (node (node (lf 918828891648401546) (lf 12282290327) (lf 495453140528414790) (lf 1687630)) (node (lf 47832447049751) (lf 127008023109831) (lf 132506990739632) (lf 47832447049751)) (node (lf 10671538318) (lf 53331750363153) (lf 4722929499901061201980) (lf 10671538318)) (node (lf 15906349229) (lf 119311441666201) (lf 86871619387416) (lf 15906349229))) (node (node (lf 96217938927759) (lf 1531963) (lf 132506789404841) (lf 126458199326806)) (node (lf 118209782145159) (lf 15638077641) (lf 2007157) (lf 118209782145159)) (node (lf 1482925) (lf 132505178546321) (lf 909407) (lf 1482925)) (node (lf 96218677297294) (lf 549490837089239066) (lf 1277980) (lf 96218677297294)))) (node (node (node (lf 11208417415) (lf 102816619602099) (lf 6510338127) (lf 136350046027806)) (node (lf 5570224147) (lf 139100905971869) (lf 13429788193594314162220) (lf 138554572243056)) (node (lf 87421711769739) (lf 15906480331) (lf 1761463) (lf 87421711769739)) (node (lf 15637815465) (lf 16443449557) (lf 3326245) (lf 15637815465))) (node (node (lf 10403045515) (lf 12685058197) (lf 15101296848) (lf 131953610063926)) (node (lf 99516339658901) (lf 1630279) (lf 7449960527) (lf 99516339658901)) (node (lf 8117414155484147122316) (lf 113813078204559) (lf 8389615723) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 53332287348761) (lf 3187075) (lf 129205167022219))) (node (node (lf 43433863553039) (lf 66524279136297) (lf 128108608643239) (lf 1917034)) (node (lf 118207768879251) (lf 963883583378350214) (lf 1085497268139327664) (lf 118207768879251)) (node (lf 53328528793629) (lf 114912858316945) (lf 139104127525053) (lf 53328528793629)) (node (lf 4058562945784431853606) (lf 136903762026649) (lf 1245208) (lf 4058562945784431853606))) (node (node (lf 113810124955787) (lf 4501284809600976371738) (lf 1117020816129196200) (lf 126458870415456)) (node (lf 3246879176145877778452) (lf 15638012041) (lf 139104664576213) (lf 3246879176145877778452)) (node (lf 100617059377319) (lf 1728595) (lf 8658067577) (lf 100617059377319)) (node (lf 97318524526737) (lf 8389402717) (lf 126454307012636) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a962e581fd0c49 0x1a9e25b84b90cd5 0xd12354c2f50579 0x18a2355c34905da) (w 0x18b2314c68d0976 0x18a631484b7098a 0xaf2356c35f0689 0x12dc2be46af87ae)) (q (w 0x1ace18d86a88d63 0xd7e1af83650579 0x77a1b2c1bb03ed 0xd2c21b46b582fa) (w 0x1ae608e81548d6f 0x55a35dc1270511 0xaac31246bd81c2 0x1b06158860e8d7f))) (q (q (w 0x12f434646c38c66 0x46c0a646c5896a 0x1b2611480088d8f 0x116a365c0f502b1) (w 0x11c429546cd88e2 0x7cc02184948d9f 0x58c065814e8da3 0x128426a46d38562)) (q (w 0x1b5e250848e8dab 0x191236cc3e30881 0x110236dc667053a 0x3940ab46dd86ce) (w 0x1b8604481548dbf 0x1b8e1e980e5020d 0xaf2372c3730881 0x1104205840706c2)))) (q (q (q (w 0xb5c1a046e7887a 0x102c1ad843e8dd3 0x1b9c1f183dd057a 0x102c20382bc8dd7) (w 0x1abe1e686ae8ddb 0x22377c18903dd 0xd6c15e46f180fe 0x183a37ac6570de7)) (q (w 0xef432046f7855a 0x78a37cc6390c6e 0x1fc0aa46fb8976 0x7ca37fc1290dfb) (w 0x14f42ab47018112 0x1c162d382b48e07 0x167a383c25703ed 0x5520b8c1710b2e))) (q (q (w 0x4a42cbc62500fa 0x19143198009055e 0x1c2606d81528b3f 0x19142cf870b824e) (w 0x1c3638580088b3f 0x6ec0f7470f8c8a 0x1c4e03e81588e23 0x1bc432b47158252)) (q (w 0x1c5e15786248de3 0x1c6632b86330112 0x4a438dc1270011 0x1c7e0dd84948e3b) (w 0x1242390c08902b1 0x15fc3324723889a 0x1c9e1c283f28e4b 0x1992394c5850cc9))))) (q (q (q (q (w 0xaf2395c65b0b0e 0x1cb621f8341063a 0x1cbe2a5854f0c9d 0x7da396c35b0e59) (w 0xe1433147318312 0x1cd626386568e67 0xacc31247378c4a 0x108c32c42b38c1e)) (q (w 0x1cee22386808e73 0x1cf604081b903e5 0x136c26b82f708fd 0x12f425b86948e7f) (w 0xbd417d84dc8e83 0x1a54260862c8e87 0x12ec25a862a8c5b 0x100c344462b8c5a))) (q (q (w 0x11d4180462d8bfa 0x75c24a474586c6 0xb6c1a347478396 0x9d40ba82728e93) (w 0x9d610b827a84e7 0x1d2e1a4831b0621 0x104048474d868e 0x126c243403b8076)) (q (w 0x5cc0bb82708123 0x1d3e002812c8937 0x220d1c1a30601 0xa223a8c0f301de) (w 0x196a3a9c2330472 0x6ac0f247558836 0x1d662df858a8eaf 0x12123adc1330209)))) (q (q (q (w 0xa4c381475d8606 0x16342c580008ebf 0x163617682e28b17 0x9223b0c021068d) (w 0x16341a2476384c2 0x7240e3458d8692 0x12223b2c1f703ea 0x9842944767888e)) (q (w 0x1dae1b182bc8ed3 0x5620f2c17d03c9 0x2140ab476d8192 0x11402384968edf) (w 0x1a1c27c86848ee3 0xdea3b9c5110a2e 0x1dd626b84db05ee 0x1dde0208043092d))) (q (q (w 0x12423bcc17d03c5 0x8c0fa477b8942 0x1dfe0dd81f28efb 0x1582122c2170489) (w 0x143422847818942 0x147422847838a1e 0xe7c28547858a32 0x98406582468f0f)) (q (w 0x1abc06f83b68f13 0x91e10b82468f17 0x1e362b382410ac1 0x1e3e0e581cf03e5) (w 0x6423c8c19303e5 0x7cc0fb8193003e 0x1d9402281f68f27 0x1584120850a8f2b)))))) (q (q (q (q (q (w 0xd8c1a347978ace 0x1e6e26884ae8f33 0x3843cec0db0011 0x1e8617e81a48f3f) (w 0x54a3d1c47509a9 0xe8c2b347a581de 0x1ea61b3843a8f4f 0x1af23d5c0850011)) (q (w 0x137433047ad810a 0x19923d7c1fd08de 0x109c307426184c2 0x1ece21286568f63) (w 0x1bd632b83610de9 0x149a3dac2930bed 0xe7415e47b788e2 0x1eee04483448f73))) (q (q (w 0x1bc632b80850de1 0x183a3dec1770425 0x11fa3dfc42702ae 0x1f0626a84db033e) (w 0xaf23e1c39f0579 0x1d8a3e2c3c9079e 0xf8415e47c78af6 0x1f2e17782bc8f93)) (q (w 0x1cb23e6c4f909cd 0x1efc19f82b70576 0x1f3e3e284408e5b 0xcec21186590e5a) (w 0x1f141db472d8f7e 0x1f463b3865c8f7f 0x1cb63d9872d0ea9 0x1bc41c586f50681)))) (q (q (q (w 0x196420d865b0692 0x109432b872d0846 0xd023aac4270c1e 0x196c3aa87bf06b6) (w 0x108c20d86570cb2 0x1eba3aac72d084a 0x15dc0f1845b03f2 0x1974319817d0af6)) (q (w 0x78e15f82d70a3e 0x1ce23d7c2890c89 0x1e431285cb03c6 0x195c1a280590f76) (w 0x1ec43aa872d084a 0x183c19e815683c7 0x1d5421284270cae 0x5cc10741e383c6))) (q (q (w 0x5f422c420f8422 0x1cb610b84ea8423 0x7da3aac17d0f8d 0x1d542ef47bf837a) (w 0x324213860f01ca 0x199428f863303c6 0x1d5628d865d0a22 0x1e4c02483490f65)) (q (w 0x78c1da875100fa 0x1d54312851b0a3e 0x1bca0f1c7390f62 0x2241a443b586c2) (w 0x1ce61b383408de7 0xad400087590b4d 0x1d461b982bc8b4f 0x10f23aac06b02a9))))) (q (q (q (q (w 0xaec1f584410642 0x2a40ab4759856e 0x1ece113828c8f63 0x1f1e21f82f50879) (w 0xaf23e9c39f0ac1 0x160c333402f805e 0xd661ac84368fab 0xcca3ebc07f02ad)) (q (w 0x3340a547d98696 0x11a422847db8856 0x1f761b7843e88d3 0x1f7e20d85830af9) (w 0x1f8628b851b08a1 0x12c23f1c54f0e4d 0x9e427647e5864e 0x13dc29242798912))) (q (q (w 0x11cc26e47e788de 0x46c156814a8fd3 0x1fb608d83f48fd7 0xe061c383810b4d) (w 0xe1e1f183dd0579 0x1d423e4c3db0f91 0x44c1fa475186da 0x1f923f7c54b060a)) (q (w 0x1f9626e84d503a6 0xa1a3f8c3050911 0x14aa3f9c2370482 0x17523fac471078e) (w 0xfd23fbc5c302ba 0x7da3fcc54107fe 0xfc1a247918f22 0x129c24747fb808e)))) (q (q (q (w 0x1e41a344a7860e 0x1ffe06483ae8ffb 0xeba400c05d029d 0x1004219480381ae) (w 0xac406b814a900b 0xd361a68436900f 0x10ca404c3ff0865 0x30c085480b87f2)) (q (w 0x16ae2d582b48187 0x562406c47108ad 0x15042be480f80fe 0x204e16183309023) (w 0x2056149811504f5 0xd0240bc6ed0879 0x1da240cc345003a 0x841a447698782))) (q (q (w 0x100c1fa481b82b2 0x207e0108156903b 0x20861a0881905c5 0x10ea411c2c30755) (w 0x1582412c3270646 0xc1c410482789fa 0x20ae15e83b51053 0x149215ac5a90569)) (q (w 0x1fb22d4c4710b0a 0x4541fa47ed8a9e 0x124187482d8a9e 0x1582417c491091e) (w 0x1102418c4ff080e 0x1352419c43f073a 0x16042be483588e6 0x1eae03f87aa906f))))))) (q (q (q (q (q (q (w 0x1d12210c4210da5 0x109c3f546d3859a 0x1efe03e87be8e8b 0xd623f5c41b0ff1) (w 0x15043ef43598b12 0x167e2cf86c28fbf 0x1e223fcc2a90495 0x10741d747898562)) (q (w 0x20ee2a083f09073 0xfca41ec41b1011 0x161c3fa483f8836 0x164e2c980008feb) (w 0x22cac5950001 0x1644000458f8b1e 0x16462df85b28003 0x166a2d6c5bf0b59))) (q (q (w 0x17042c7459b8b7e 0x62de80008b1f 0xad22c9c5b10b25 0x16942d142b58b62) (w 0x16562d285948b47 0x201a2d2c3230f35 0x109c3f645b18856 0x16f62c1883c8b67)) (q (w 0x1f8a2dfc42b1005 0xafc1a045c18846 0x12f418288128f37 0x1fb625e857c8fc7) (w 0x74c0b9847f09b9 0x201e3e088038962 0x136a409c54b0af9 0xc141fb483d864e)))) (q (q (q (w 0x16862c985a09083 0x1f02421c1130b61 0x12fc40948458956 0x211e02183109027) (w 0x12c2424c3470682 0x212e26a84dd03a6 0x21362b281d7095d 0x3123f7c4030fdd)) (q (w 0x4e409e80a3047e 0x10343ee40c582a6 0x213e02081c48fbb 0x1f6a428c3530665) (w 0x35c0a748538226 0x11dc0e7820c90ab 0x12ac26a84db0ace 0x216608a83f290af))) (q (q (w 0x10c00182e3068d 0x208442ec31110b7 0xf0406683ac90bf 0x3c4076800890c3) (w 0x219614e856490c7 0x22433c4b90af9 0x128441748698036 0x127415a85ba90d7)) (q (w 0x12761c28822856b 0x16a22ddc07102ad 0x111c242482389f2 0x1f6e0b087da90db) (w 0x21be25f83050661 0x139a3afc4030ebd 0x21342b04871870a 0x100c1f9484d8a06))))) (q (q (q (q (w 0x9042b348738226 0x21de2a383f090eb 0x5e243cc31d091d 0xc14436487b839e) (w 0x104420982bc90db 0x1f4a43fc56710fb 0xbb426a47d3873a 0xbdc26b488185e2)) (q (w 0x16d4224488389b6 0xa2c11a822c8893 0x1b52442c28d0b6b 0xa2a443c2f505f6) (w 0x1d4421f4889824a 0x222c1e4843c9117 0x223e44386e4911b 0x14aa448c4ab0f2d))) (q (q (w 0xa6c0bc489384b6 0x225e1828332912b 0x123a44cc4ab0ac1 0xf2c15e489b8946) (w 0xf7c15e43d587aa 0xc8435443df87ce 0xa6c2b343e7873a 0xa5c2b246a98952)) (q (w 0x2bc116489d8a0a 0x159a44fc2870516 0x432450c4a90542 0x72410648a38056) (w 0x229e3a886d4914b 0x22a614f82a102f1 0x137a455c34b09b9 0x75c2b248ad8412)))) (q (q (q (w 0x22c62568562915f 0x5523cdc3030f35 0x1e6c1f848b380f2 0xe141d5479b8756) (w 0xd041778820916b 0x22e61f38560916f 0x1fb2426c84d0579 0x5c08547ed8a8a)) (q (w 0xb22085c2e30042 0x3e1d683ab001e 0xd123cdc3850f35 0xc3424b88bb8082) (w 0x226e183889a917b 0x2d23cdc5470f35 0x13e438140bb8176 0x22fe15c84168e07))) (q (q (w 0x13e421884cb0aa5 0x230618e87b88997 0x1ab2461c30d0689 0xc7c26a46ad860e) (w 0x231e1838340918b 0x20a23b5c35d0ed5 0x1f4c15e4829856e 0xd1a464c4a1110e)) (q (w 0x211e16b86e9108e 0xfa615b82bb07d1 0x232e1a4804702a9 0x200a466c0d70e89) (w 0x23144254803863e 0x200e40187c0918b 0x13b2114c2290519 0x13e429248cf842a)))))) (q (q (q (q (q (w 0x234608e80b48a4b 0x12ba448c2bb1121 0xb3c1a348d38576 0x235e1c283ac91ab) (w 0x3b40a948d9819a 0x2376287882a91b7 0x212246fc2ef1091 0x238615b82ef110e)) (q (w 0x86e10d85a30b55 0x17022d1c40107e9 0xf8437645c1822a 0x1582471c441087e) (w 0x1bb421f452f8a5e 0x1406280856291cb 0x21da473c4cd0ac1 0x14dc2b04877870a))) (q (q (w 0x1fe2474c4ab09aa 0xd6c3e447f9842e 0x23b60e9856291d7 0x18f2477c44508b1) (w 0x12fc31a48f18a96 0x6e414548f38c7a 0x23de08e800891eb 0x2247cc1bb0519)) (q (w 0x113424b48fb808a 0x23f608f88f6889b 0x10761df841d086d 0x164a47fc1bf0519) (w 0xaf22c9c1170232 0xa32480c40d0812 0x20fa481c28b046a 0x14cc26a49058802)))) (q (q (q (w 0x242623181ee920f 0x7ca485c07303e9 0x6ec145490d840e 0x244626981f4921f) (w 0x2442489c20103e5 0xe5c1c7446388c6 0x1e440c881f69223 0x245e11a8564922b)) (q (w 0x7da48cc46b03ed 0x81c0fa491b8046 0x247e0448346923b 0x248622784f50a41) (w 0x55a3a5c74b123d 0xc7c18749238112 0x10fa492c4970922 0xc743e5492786d2))) (q (q (w 0x6423e5c345068e 0x2940a0446b88d6 0x6640c84929827a 0x24b60c181ee9257) (w 0x24be14580af050d 0x15a498c1cf09b5 0x4ee09c813b03aa 0x5320eac30507e9)) (q (w 0x24ce089814d884e 0x121a49ac16b0be1 0xd8c1a044878356 0x24e611b822c926f) (w 0x24ee05580190011 0x24f60b982010e7d 0x24fe0e78235054d 0x22124a0c0ab0011))))) (q (q (q (q (w 0x1fc46549438372 0x251607981569197 0x3e24a3c2f3020d 0x1e6207cc003000e) (w 0xbc41a34799859e 0xb8a425c3631096 0x10241da494986c6 0x33c3b1494b8882)) (q (w 0x253604287488ec7 0x1f2e22088330f95 0x5524a7c369124e 0xb343764951810a) (w 0x255617882e292a7 0x5524abc2ef05c5 0x111c2744959823e 0x256e23c84d489d3))) (q (q (w 0x2576248831f092d 0x257e02f80670b8d 0x257c308805b0b99 0x257e16183348b9b) (w 0xeb238bc7170c65 0x5942e5496181ae 0x12424b1c65b0c1e 0x2644b14965894a)) (q (w 0x195c033860e92cf 0x774272857c92d3 0xcd41d5845708b6 0x15d42d141dd8586) (w 0x20c0ab445b8af6 0xfd22d1c0e109cb 0x224b5c57b0aea 0x7bc00d803f125e)))) (q (q (q (w 0x6bc4b6c28b03e6 0x7bc01f886892df 0xe1441f486983e6 0x25ce094828a92e3) (w 0x225a4bac3990721 0xe8c285497786a6 0x25ee2b389798ac6 0x112a4bec24f050d)) (q (w 0x9440f745918b22 0x26060d7817892ff 0x25f23dbc5710f6d 0x1b0c13182671302) (w 0x260e37b86450566 0x25de2bd857912ed 0x5e44c181cf12fd 0x98c13386451302))) (q (q (w 0x25fe37b82b30d86 0x19824c1c0830011 0x198c27c87b70e7e 0x73c332865d0a32) (w 0x96c133817903ae 0xc8c25847b78472 0x1c3a4c2c4d709ba 0x7bc0fa81b90106)) (q (w 0xaa40cd8195054a 0x1c5c31982710936 0x8e42a8897f0f6e 0x126e041878e854b) (w 0x73c24d819103dd 0x9b438b81790396 0x25fc11c82a504d2 0x172c4bb8660854b)))))))) (q (q (q (q (q (q (q (w 0x7fc10080590e32 0x5e44c081ef03ee 0x18cc15486450e2e 0x6e4041870c8937) (w 0x1c5c4bf81ef03ea 0x66c31982a90c8a 0x36c09381588e1b 0x2435e897e8f6f)) (q (w 0xaa432281f70372 0x260a4bbc7170c66 0x1c5c4bb898780fa 0x111c3f8497792fe) (w 0x8cc35d89769313 0xaa4322870d0936 0xa96152897f0c66 0x13e4223857510e1))) (q (q (w 0x147c28c86590cc6 0x7d40d889828937 0x56235dc20103de 0x126c332470d930e) (w 0xa9632e82a504d2 0x25fc38b85a30321 0x63a24dc2a5032a 0x25de0ab876f0112)) (q (w 0xa9615282510935 0x1eba24dc3bd0cb1 0x9c415482330472 0x72c14447af8c66) (w 0x18941558645051a 0x98c126818902f2 0x9c24c1c1950f5e 0x9360ca8233049a)))) (q (q (q (w 0x18cc0c582a90b3d 0xaac322459f8e2e 0x6240c686250e3a 0xaa438e8644831b) (w 0x63438b86330316 0x262e1a88434831b 0x225a2cfc59f0549 0x26362bd857906a2)) (q (w 0x6342cf82691305 0x19122cfc2a512fe 0x147431949838d7e 0x1474152498f8552) (w 0x264e38589869323 0x19144c889958e2e 0xa96152898f12fe 0x7dc15481b90c89))) (q (q (w 0x36c38b86330012 0xa940ab80e301c2 0xa1a152c97f0b3e 0x1e14127849103ae) (w 0x5e4152865f036e 0x191438b826704c6 0x25fa127c6250556 0xb0c32c459f82a6)) (q (w 0xa2c32249918cba 0x5e415481b30f1e 0x9a4135826d0c66 0xaa41318632932f) (w 0x66c4ccc64502f2 0x7dc0fa81bb0366 0x124423888ee9337 0x23be10081d30cc2))))) (q (q (q (q (w 0x197c2bc826302f2 0x19740ca817b054a 0x79c4bf859f031a 0xa1c322418d849e) (w 0x18cc13882a90472 0x65412781e7031a 0x26620c6c24d0cca 0x17da4ccc1bb0366)) (q (w 0x12540908303103a 0x5e415481d30c8a 0x634134826b0c66 0x167c088857b0aea) (w 0x6544cc81f312fe 0x93c152865f1336 0x26643c28924831b 0x1c3c154863304ce))) (q (q (w 0x634044808300fa 0xa9432f897f049e 0x93e4cb87ae831b 0x266c32281950e3a) (w 0x1c5c31989870552 0x63407180e101b6 0x6364bf82a50cbe 0x93e4cd8195049d)) (q (w 0xa1c2b184fd0459 0x9ac0bc829b03a6 0x167e11c8286854b 0x49c152824d04e2) (w 0x18cc1548645049e 0x7cc0c6866712fe 0x9364cd81951332 0x5e433288ef0cb9)))) (q (q (q (w 0x93413182690312 0x5ec0ca899903e6 0x2142126c5791336 0xc0c32b857b0af2) (w 0x804377893c849f 0x12a424a824f0cc2 0x9a413381791332 0x1640c6866704c6)) (q (w 0x93403b85cb0112 0x6540f7424f92fe 0x1bbe0bc82a58336 0x6ec49782390536) (w 0x93c31982a90c8a 0x199c4bf824d130e 0x25e4354424d831a 0xa1c113829b0952))) (q (q (w 0x19140bc81b70536 0xaac131826904ce 0x199c12686250e2e 0x1464285424d831a) (w 0x9a42b385630746 0x5e40c686670536 0x25f2127c26304ce 0x199c14d824f039a)) (q (w 0x98c1338179031a 0x261c3ca870c849f 0x15e4182833684d3 0x196432e82c30af6) (w 0x22432b851f0a3a 0x9a4003876500b2 0x25fc071824d0cbe 0x93c32282ab0c4a)))))) (q (q (q (q (q (w 0x15d44b8424d84a2 0x7d40cd8980849f 0xa6c44f425183ee 0x6540bc898104d3) (w 0x168c38e470d84a2 0x25fc0ba826b0f5e 0x18cc15486450e2e 0x264c386470f849a)) (q (w 0x634333897f0e1e 0x18cc15486450e2e 0x2654322470d849a 0x7ca387c6330552) (w 0x260414d84fd11da 0x9440ca817904e2 0xe3e1cc838e84a3 0x9ac3d786bd0e39))) (q (q (w 0x1c34387825102ea 0xaa4322871712fe 0x634333824d0c66 0x9363d3850a831b) (w 0x1962014c029020d 0x6cc3b242518fc6 0x12b449e439983ee 0x1c3625484908d7b)) (q (w 0xa2a387c08302b1 0x167a3d3c1af0f1e 0x934284459f8466 0xffc2008608849b) (w 0x1ebe0c381f68a13 0x93a40ec71d0c95 0x1d4426e424f8802 0x23b6154863290a3)))) (q (q (q (w 0x128426b48ef8c8a 0x25f63ca815492f3 0x1e924bfc0450f25 0x49c3d24993823a) (w 0x20fe1ff883e8f4b 0x10ca4cbc8050bed 0x10414549998a12 0xa224cdc12902aa)) (q (w 0x158a49dc1551276 0x266c49d44fd89fa 0x266e19384ae9277 0x1b0c38b85a30bbd) (w 0x240948154933b 0x1b0c2ef89950f6e 0x6540fa47b7933a 0x26760938154932b))) (q (q (w 0x267e38b898702a9 0x6ec49249a18242 0xc14088896a9347 0x159c2d2843e92d7) (w 0x100c20086670cb6 0x6bc141896b07f2 0x1d2c0fa81f70cae 0x4a40ab8021003e)) (q (w 0x55a4b5c7170906 0x197c1b289a5803e 0x261c2fb800912d6 0x267c09489a10e2e) (w 0x248628a892092d7 0x6924cec99d12d5 0xf8417d82fd04e6 0x102420682bd0882))))) (q (q (q (q (w 0x9424cfc0fd087e 0x9cc287865d0af6 0xaf417c82f7034a 0xd2c07e8409081a) (w 0x4e4192813a834b 0x196a0d2c99f034a 0x54c05181a5131a 0x7a40f681790cbe)) (q (w 0xa3414c82950376 0x49c00387b70512 0x1c6402c896b0f4a 0x1c5c4ce80770b96) (w 0x15ec2bc87d88147 0xbec3d041a5860a 0x10fc22082730dda 0x263432d81a511c6))) (q (q (w 0x7a40f681790cbe 0xa3414d82970376 0x49c3db80fd0512 0x172c38c805912d6) (w 0x69638b899d00ee 0x111427184f50cc5 0x15c41f884890aae 0x100c2bd85790aea)) (q (w 0x54c12080ad060a 0x6ec0d7865f054e 0xa24146828f034e 0x267438c896b024e) (w 0x199c05185f70e2e 0x2ac0a940a3834a 0x25ac09380a3015b 0x696284862c8147)))) (q (q (q (w 0x9462b1899b0ac9 0x9ce0f781bb1309 0xc9627a8517071d 0x242a244c18b03e9) (w 0x28c36144e38302 0xdbc1ba82bc8147 0x814100817886df 0xc8437684168aaf)) (q (w 0x2592316c3a310fa 0x66c26b47a18366 0x1f6601681068f6f 0x21d625088750f01) (w 0x18b62b1862d0acd 0x225a239c47309ad 0x153c42c4897884a 0x141414b856290b3))) (q (q (w 0x1bb41f086e492cb 0x2636250856292d7 0x15824cdc38509d9 0xddc15e499d8a0a) (w 0xda403d8344933f 0x1f563ea865a9343 0x15aa429c57110a5 0x4224d3c87d0542)) (q (w 0xf0431349a9831a 0x1764289851f0c5e 0x257c33845d98c46 0x164044834b0d22) (w 0x187c0ab84410a3a 0xefc1e086870c82 0xd2c19a46238772 0x17942f084410586))))))) (q (q (q (q (q (q (w 0xef402c80890bce 0x176c2f681570a3a 0xab41dc86230bae 0x188e15582a90bb2) (w 0x189e3df807d12f9 0x18cc317c51f0cb1 0x19041e085da9357 0x95c3138008935b)) (q (w 0x188e31180ed01e2 0x15ec2bc83c10c3e 0xaac2ec89ab135a 0x189e1548277055a) (w 0x26b431386230bad 0x15ec2bc82771356 0xaac15485d9055a 0x176628986328557))) (q (q (w 0x1202154c2a90556 0xf042f242ab85ee 0xefc3434481877a 0x178a240c4810bda) (w 0x195a311c675078e 0x1bcc32b462792be 0x1204311867a9357 0x188e20088588903)) (q (w 0x15aa33dc04103dd 0x12be15d8407095e 0x144c28f849b0cc9 0x26be17c8030935b) (w 0x26a40a980a5130d 0x260c47780e302ae 0x1bdc15482770772 0x1b460de86d08553)))) (q (q (q (w 0x1b9233dc67b03e9 0x17324d4c2b7070e 0x18724d8c36706f2 0x6640fa49b38a2a) (w 0xadc42549b5833e 0xadc18886aa9097 0x20e61618838936f 0x43a4dcc57908b9)) (q (w 0x1842ca49bb817e 0x141c15e49bd8b56 0xf7c13589ba8a0f 0xbec17f810e937f) (w 0x74c2d242ff88fe 0x25d605889748b4b 0x11aa38cc7190d85 0xd8c4ad446b8046))) (q (q (w 0x1c0e2bf870292b7 0x235a4b0c42b12c1 0x3842dd49c18846 0x1f8e21287e29387) (w 0x2052439c42710e5 0x10943f748158a82 0x1b1e21386c68fdf 0x238224ec4250939)) (q (w 0x10ac42a48e185ea 0x121e2a6848690ab 0x214a2a6c14312cd 0x15fc2be485382b6) (w 0x219e2c488668aff 0xfda215c42b10c1 0x106c21a48618846 0x109e21388d892cf))))) (q (q (q (q (w 0xeaa41bc4b5106d 0x161c21b48d98852 0x9e62a48278938b 0x772265c5770995) (w 0x10b42be41dd898e 0x15de20d8432885b 0x1b1a439c54110e5 0x108c45a42ad855a)) (q (w 0x215615888548d8f 0x250a243c4c1090d 0x14f42bf48b5800e 0x107e20f88668aff) (w 0x1d2a409c4251025 0x14fc41b474b8112 0x219e2118876906f 0x772265c56f0995))) (q (q (w 0x108c3cd41dd8852 0x21de02383108f37 0x1d3a406c4b71019 0x1194495474f8006) (w 0xd442e944658046 0x7340e349438ce6 0x27262458049138f 0x272e04487bb03e6)) (q (w 0x19ee0f7867b138d 0x19624e3c2b70961 0x273e33189cd893a 0x23b415485190a3e) (w 0x1bdc4e5865713a3 0x136c33d81890cba 0x9dc4c188ed0696 0x272e14987028cf7)))) (q (q (q (w 0x15c428c85250cc5 0x128433388ed0552 0x11bc33d834b09b6 0x23b445585130cca) (w 0x2f605e88d08a4b 0x13e405e875f0bed 0x1cfc0bc84a10cce 0x3b42b8817f04a6)) (q (w 0x1e143d0851d0dee 0x146433182771306 0x2f647685130cca 0x189e02c80890c4d) (w 0x15ec2bc80bd03ea 0x9dc4c186f70a4a 0x147c32c851d0cba 0x189c0ac40bd91da))) (q (q (w 0x197432c80bd0162 0x15ec2bc851d0a3e 0x3b413b89830a4a 0x195a05ec8ed0dee) (w 0x189e0448525893a 0x5fc0e381cd0e7d 0x196431381f503e6 0x144c28f865d0cc6)) (q (w 0x260c154851d0a32 0x23b437b800704ee 0x56437b40bd817a 0xaa42bd82c30ffe) (w 0x1b2c32c81890cba 0x7d40c38009008a 0x2f44c388ed03e6 0x73637b82771306)))))) (q (q (q (q (q (w 0x189e3dd89490de5 0x1b2c31381cd0cad 0x61c00480450092 0x261c0fa81f30312) (w 0x9dc37b8983017a 0x15ec1d740bd91da 0x19cc1618692839b 0x5d428e818e8cf7)) (q (w 0x1d7e4e3847e831f 0x236a3ffc95f0cb1 0x26dc17148ab823a 0x2526024858c91a3) (w 0x23ea4afc51311d9 0x261c0fa81f3030e 0xc0c43049c7815e 0x55a4eac34513a7))) (q (q (w 0x9dc4c186f703da 0x127432b808903e6 0x260c28f86590552 0x146433186f704ee) (w 0x275e476851d0cba 0x11c44eb889304b1 0xaa42b8851d0cba 0x2f433089c70cca)) (q (w 0x1bdc13b898312be 0x5a42fb489391da 0x24022886892bf 0x23b444980f101da) (w 0x224e13b89830dee 0x73415f82c31355 0x7cc0c480490cba 0x19644c3800903ea)))) (q (q (q (w 0x32407880f501da 0x260c37b88ed0552 0x224c0ac89ab84ee 0x147c3ff49c78dee) (w 0x23b42bd85790cba 0x260c390865706a6 0x172c4c786f704ee 0x26ac4e3805900ee)) (q (w 0x1bdc33089831126 0x1b3a05ec0bd04ee 0x1b3e12d82a90ae2 0x25623ffc8c1087d) (w 0x38c0a9489380fa 0x123c02481c09357 0xb041c049c78922 0x276603b815693af))) (q (q (w 0x21824edc86302ad 0x20400449dd870a 0x12444ae84b293bf 0x55c12b897c93c3) (w 0x278e3b8800892fb 0x5544be80ed01e2 0x9624bec78502ae 0x7ac07688db015e)) (q (w 0x23b413b897d130e 0x2f637b86bf017a 0x147405e86cf0cb9 0x23b4289866511da) (w 0xc186858c817b 0x1a144e0867483d7 0xb0c15481cc8d9f 0x197447686cb0cb2))))) (q (q (q (q (w 0x189c32b876d131e 0x263c05e86610d7e 0x1c1a0e6c8ed0d96 0x7340ac88630092) (w 0x17da0e6c6bf11da 0x2432d811d08b6 0x247c181804706ce 0x2f433086bf0de6)) (q (w 0x189a22dc1cd0222 0x263c47683390a3e 0x116c35f80bd0cc2 0x2f43fd89da817b) (w 0x2f60e688ed0cae 0x198a0e6c2a90d8d 0xb0c0e682a98a32 0x274432e41cd8cb2))) (q (q (w 0xb8205ec0bd131e 0x73432b43398572 0x23b405e80890a3e 0x2f635f898f0cba) (w 0x9dc05e808312f9 0x2f637b86bf11da 0x7ba0e6c0a90255 0xcec247445b8366)) (q (w 0x2a414446bf89b6 0x1db620187028def 0x22c2476c4ad0acd 0x1f124bec4ad049a) (w 0x14095498f881a 0x276e10f817893a3 0x1df6043877d0691 0x24bc14580470255)))) (q (q (q (w 0x15ee2bd83b093cb 0x276a4b6c1bb12d9 0x279e146828b0532 0x27a614a821f0509) (w 0x18624f5c07303ed 0xf044e049ed860a 0x25ec469850a93df 0x4944f448d384a2)) (q (w 0x27c614b889493d3 0x234e46981d312f5 0x27ce4f081d30921 0x18423afc75f1309) (w 0x14f44d949f58586 0x1bbe2cf86ee93ef 0xab24fcc2970511 0x6bc49749fb80ba))) (q (q (w 0x9f605e827c93fb 0x27fe26284c10d15 0x9d2243c447090d 0x5f412242758a92) (w 0xefc4e04245855e 0x15143274a01819e 0x32c2f14a038a92 0x5a42e145e381ae)) (q (w 0x44c2fa45c382d6 0x176c0668636940b 0xdac26e45db8bc6 0x18de06b82488bc7) (w 0x1c3213dc0bd04f5 0x5f43b1470d836e 0x16dc22584588ec7 0x1f54282872a8897))))))))) (q (q (q (q (q (q (q (q (w 0x1cb61c2872c8b6f 0x1a2a503c0bd0af9 0xcd419982c3060a 0x1a9635286609413) (w 0x282e26384c10cd9 0xcd2506c0771219 0xab2507c2c30986 0x24ec0a94a1180b2)) (q (w 0x884144493b8242 0x97c12e81709427 0x97609088b282e3 0xa2212fc1230011) (w 0x47438448b38246 0x285603b81548e13 0x1d5250bc1bd03e5 0xda42204a19823e))) (q (q (w 0x10f4204836e9437 0x1f741c38441143b 0x28860888720943f 0x25e2511c35b070d) (w 0x6c4954a2588ee 0x289e2a48a069257 0x10f2514c4bd0ced 0x502515c88b07b6)) (q (w 0x2f413a41418742 0x10fc1ee836e84eb 0x85c13d4a2d887a 0x28c6262857c945f) (w 0x136c3a183270579 0x28ce3e484408e87 0x28d6204840d076a 0x10fc220840d0f91)))) (q (q (q (w 0x28e6281876a946f 0x15920b8c1710895 0x128426d444b89fe 0x28f61bc843e9477) (w 0x184a51fc40f0acd 0xe743a14a418bb6 0x13d405883248e87 0x290e1b384dc864b)) (q (w 0x74e0e481d30929 0x158a4cfc371133d 0x1e8a522c23d0472 0xddc26e4a4786ee) (w 0x291c43f4a4988ea 0x292e23e82bc90ff 0x22da526c043061d 0x1f2421e475d8eba))) (q (q (w 0x294613189ba949f 0x1a2a529c3750db1 0x199a362c6c50e82 0x168410e47418b7a) (w 0xa5414c8178843b 0x22260dc88888b43 0xa9a52ac0c91381 0xa9e144828d0396)) (q (w 0x87252bc08703e9 0x21c24440a18142 0x12260408790843b 0x14fe29f853d0d2d) (w 0xd924f5c1bb13d5 0xeec1a64a5982f6 0xeee04381f6869b 0x296e25f84b50cdd))))) (q (q (q (q (w 0x297626384c50cd5 0x13722c9c0630b25 0x297e1b5847b0416 0x29860d781ff03e5) (w 0x175a130c2610bbd 0xea61d485db019e 0x17a62f084bf0bd1 0x298e30785b10c65)) (q (w 0x29962a3854b0d2d 0x1de2533c29702f1 0x18c4de4779898a 0x24cc1c48393062a) (w 0x10cc17483f307ea 0x151c0898401086a 0x210e42186068727 0x10cc0a583ef0759))) (q (q (w 0x26f62a5868087df 0x23b2534c54b0cd9 0x12ec3374a6b8536 0x11f426e4a6d898e) (w 0x195c02f85ca94df 0x29ce1ff85d294e3 0x16e253ac3ff0c41 0x9d434245b98b16)) (q (w 0x23b615088ec8d0b 0xfd253bc11504f5 0xc561fe8435062a 0x4f212fc12504bd) (w 0xef42de4a7980a6 0x274600189d094f7 0x29f60bc89db13f1 0x43a53cc2a114f1)))) (q (q (q (w 0x99c4514a7f8062 0x22ce11288b29147 0x178e105847d0bc5 0x762540c04d0125) (w 0x76602981b7094a 0x2a0e2a0854b0d35 0x2a161ce83a5020d 0x2524cdc2171335)) (q (w 0x16aa543c1f900b2 0x2612544c3fd07f6 0x1a6a545c4d703ae 0x1b6c2fb4a8d87fe) (w 0x260e4c1857c951f 0x275e1d689d7075d 0x13b2548c15f0bed 0x10042fb4a938ada))) (q (q (w 0x2a5e2558834952b 0xe144e0814507e5 0x2a662a48644828b 0x5e23f5c3030fd5) (w 0x151434d4a9b8392 0xef416185be8a8b 0x57c0b285c4953b 0x2a7e2a5869882cb)) (q (w 0x171a550c54b0d15 0x1a820b2c165126a 0x19422a1c5490a86 0x150e2a186550a7a) (w 0x185249ac15d0bf9 0x153c3284aa38b62 0x58c2ef4aa58a8e 0x2aa62a78630954f)))))) (q (q (q (q (q (w 0xfbe1df80cd07dd 0x17120eac54b03a9 0x170e2e185d502da 0x10dc21983ff1285) (w 0x250e1df85e68bab 0x17e62f081690bf1 0x2aae2f581690c05 0x271a556c1210515)) (q (w 0x1ddc0f549c78942 0x14fc2a286a0955f 0x16c08d85c88a7f 0x125a2a2c14f0296) (w 0x27fc2be45c9837e 0x2ace23b89849563 0x1bf24f2c9e5092d 0xefc32446fd823e))) (q (q (w 0x3c42dd43bf8bba 0x2ade2028702956b 0x10cc555841f0bf1 0x2aae08f81528bf3) (w 0x1a9243bc31d10ed 0x90c1d446a583b6 0x9fe05e827e8753 0x283a40ac0bd1029)) (q (w 0x109443744298852 0x188e20d862290df 0x76237bc0ab0ded 0x5dc4be41d98412) (w 0x1cb62a3872c92fb 0x266a3bcc2af0ef1 0x161c294499b8a8e 0x28262118a08941f)))) (q (q (q (w 0x51246bc41b11ad 0x108c4eb41458846 0xe4e20d83928847 0x91a158c2b10c6d) (w 0xa640ec4247817a 0x75621281d483b3 0x51220dc5730995 0x57c1c941458a8e)) (q (w 0xadc19087c08727 0x159c2b183a3082e 0x132e23784de884b 0x18a231bc9f50c2d) (w 0x286400449d78a3a 0x110441983ea93eb 0x2ae6078876e9433 0x962149c2930ed9))) (q (q (w 0x10f20c7c235031e 0x17120a0c4090282 0x1fdc2eb423582c2 0x17140ad82348b8b) (w 0x175e1ee888a846b 0x2a942be47f7887a 0x110446f8a18954b 0x2aee1a9842891bf)) (q (w 0x2aea46fc75911bd 0x75c4f04abb80be 0x2af608a85fe93c3 0x2255fc17f0e21) (w 0xef43254ac1844a 0x130c33746498c92 0x2702337c6a70d1a 0x1fb4349468d877a))))) (q (q (q (q (w 0x12f434746a78d36 0x28a433c46978d2e 0x1d7e3af873e9453 0x2b0e33f84c30cd1) (w 0x2b160f9848b0b19 0x1852353c6a70d41 0x5960b285cf126a 0x19f249ac08103d5)) (q (w 0x1932563c689077a 0x1802564c64f097a 0xd12300c5ff097a 0x2b3624a8acb83d2) (w 0x19aa567cab10c49 0x59c2e34ad1897e 0x8d611a85c50be2 0x171634184b70cfd))) (q (q (w 0x1fd22e3c6490ca5 0x4540ea464984b6 0x285e0368a168feb 0x172a569caa70c1d) (w 0x2b56330835986b2 0x2b5e33388230cc5 0x198256cc16d0b95 0xa1256bc65d15ae)) (q (w 0x4944cc42858532 0x38c4c3815695b7 0x2b5e4d68ad695bb 0x2b5a56ec70b15b9) (w 0xef43174ad78a32 0x7ae03781ea95bf 0x32407a88d70cb1 0x172c035800895c3)))) (q (q (q (w 0x195c1a781dc95c7 0x11c4570815900f2 0x18941598ad50cba 0x2b8a0eec51f0cb2) (w 0x7740b6815511b6 0xacc38e86630bbe 0x26b4159871d1356 0xa6c53e41dd8a32)) (q (w 0x32446b434f8516 0xd3a56ac51f0cb2 0x204244858d008e 0x33441c8ae18cae) (w 0x19740dc87150c1e 0x192412c4ae38cb2 0x27e44c0464982fe 0x93c2fb4981851a))) (q (q (w 0x2b964c081110246 0x2b8c00482250c92 0x177c28f865915aa 0x6e457046498cba) (w 0x37432c80091072 0x20e632e80c901d6 0x5fc1a78125132d 0x1b41ac4ad58372)) (q (w 0xd660dc8ad503ee 0x96432c817f15c9 0xd6400482250a3e 0x221acc18d1072) (w 0x20e614e88891166 0x183a1acc3590c91 0x19241ac8add02be 0x198c41c85f7135a))))))) (q (q (q (q (q (q (w 0x191456b81dd0a32 0x197a0eec661017a 0x1ac432e43598a96 0x192628c86630a8e) (w 0x29f241cc07902b1 0x17da1a7c34f036a 0x1c74307815f04be 0x7760ee864882bf)) (q (w 0x185c2ff83930d1d 0x192614e893a8727 0x230a444cac10511 0x2b642ef48b380de) (w 0x24ee4d587551187 0x2253ec0b70209 0x5a42ef4ad591b6 0x47c0ab85f701c6))) (q (q (w 0x2a443074ad7807e 0x191431185f69523 0x6ec112828c95bb 0x274e4e9858c95c3) (w 0x2992571c4b70cb9 0x153c3224ae58a32 0x2c2cd80d88a9f 0xc54499814b0e0a)) (q (w 0xeb206cc5fb0c26 0x222218ac3bd0e66 0x210432b459b853a 0xd5c03448418cbe) (w 0x42d58599069a 0x600580d10b2a 0x274a005c02d0125 0x77433040699422)))) (q (q (q (w 0xd3603e86ca83bb 0x19921abc0ed0e41 0x29540ac41dd83ba 0x264446c459980fe) (w 0x19641c285990cae 0x14643318659077a 0x2abc44888488b33 0xfe453a86c7057e)) (q (w 0x18444e284330696 0x184c30e83bd093a 0x146422885990c2e 0x93a2ccc51f03ba) (w 0x198c32c85f70226 0x16ae4b88a28849f 0x10cc2ca82c11511 0x270406a80d10d8e))) (q (q (w 0x19743318659077a 0x34416085a68b2b 0xb064e086c701aa 0x166428c80350b29) (w 0x197425e865e8b2b 0x1b2e02488ba8b33 0x165245dc06d1219 0x1d4c0c745958a3e)) (q (w 0x265c40486da831f 0x1b6e13b89ad1112 0x13b417284fb0435 0xe141d5809b09ce) (w 0x1a843498009088e 0xfec1fe8a8d0cfa 0x26e21989c50b7a 0x2210dc5950db5))))) (q (q (q (q (w 0x28a42be44fb95c2 0x191204dc09b077a 0x86c5678595817a 0x127416086108cfb) (w 0xb1c17283808db7 0x562163c3af075a 0x1a3a1c0c4510eee 0x271a163c9c1058e)) (q (w 0x1a8430283ad9142 0x19ec1d683928c0b 0x22f430286c70db6 0xef422880350702) (w 0xff41a582c70192 0x27141fc83fb0802 0x189401a85bd0866 0x19f428f8659077a))) (q (q (w 0xe060ee821b0b2a 0xe4e30c87ed0c39 0x1944000c0010559 0x10cc1fe83fb0582) (w 0xb060ed80350726 0xb0430b80010c99 0xff416380c90e26 0xd421989c507f6)) (q (w 0x147c32c83bd03b6 0x61c0821b0b2a 0x19641de89350ba9 0x6f43bd88bb0a3e) (w 0x77422883810002 0xd642282bc8003 0x1b52000c5190001 0xfe41a587810fce)))) (q (q (q (w 0x25f2160c433138a 0xb1e4e3877b0396 0x260c1c0c4c50cb9 0x1f021c9c21b0c4a) (w 0x21241a082b7063e 0x86c2ca857c875b 0x1a608d80688bab 0x130c33683570c32)) (q (w 0x245648393097a 0x86c32c83850002 0xd5c03486168c0b 0x181434584bf0cd6) (w 0x2b2434b8009070a 0x19641c980010baa 0x202432a45d58436 0x1a453a4605877a))) (q (q (w 0x195c1ab83850866 0x18141de80090986 0x41c985950afa 0x632e821b0cb2) (w 0xef400088090d41 0x1afc0fa40018cb2 0x5e4187820502fe 0x128424788751122)) (q (w 0x1754160800080d3 0x60ee8659077a 0xd210dc5bd0ca9 0x2160c2bb06ba) (w 0x7ba000c5190a3e 0x198a1abc20502fe 0x10ce28c83938a8e 0x72c4e340018002)))))) (q (q (q (q (q (w 0x23d444445d58ef6 0x19ae11b89168c0b 0x1a2a33dc9910cad 0xbc180467d95a2) (w 0x1dac1a0402f88fa 0x1a3e09189988d17 0x2127c24f0c1d 0x48c12746a195b6)) (q (w 0x14fc04d8009024e 0x90c350851f04ee 0x1a9a04dcadf0002 0x2b7c04d85950b7a) (w 0x16f61c2883e8137 0x11443b8868f0011 0x404d851f0936 0x198c2de86668137))) (q (q (w 0x26c32c85430222 0x93a04dc51f0002 0x2014300424f8a3e 0x4a4092824f0afa) (w 0x278c53280010012 0x15f22a1c4510002 0x147c2d545bd849e 0x16f434b86010802)) (q (w 0x1dec14184248b57 0x16aa212c4510942 0x49c091842514ca 0x4440ee842f0a86) (w 0xfca2a1c09b0002 0x364200814b013e 0x93c28f85fb0c26 0x240948125013f)))) (q (q (q (w 0xef400081110486 0x150c1e283c3078e 0x49c091809e81b3 0x4088824301b2) (w 0xf141e183c7077a 0x48c212409f8a86 0x27a06cc45113c6 0x77421780d914ca)) (q (w 0xeb204fc09b0002 0x2a9206cc3ab057e 0x19b2127c09f0b2a 0xeae33e84bd0986) (w 0xf0e32e85250cc5 0xeac1c286b701b1 0x2b7c32c824f0d2e 0x202a06cc51f03ba))) (q (q (w 0x147c32c8069077a 0x12841638771127a 0x26c228800101b2 0x1632000c09f03ba) (w 0x198a034c047007e 0x197c32e8645090e 0x628c80008137 0xaca04fc33b061d)) (q (w 0x299455840d99276 0x400480d90c4a 0x199c1ff8144849f 0xbbc4a341458cc6) (w 0xf0c1b583ad05c6 0x196406e80b7077a 0x236c56989631522 0x40ee842f049e))))) (q (q (q (q (w 0xacc06c8ad4849f 0x236c49d800881b3 0xe5c4518178878b 0x222405a8295071a) (w 0x2dc06e81d9044a 0x5143ef862083b3 0x240ec82c7028b 0x19641de83c303d6)) (q (w 0x2b4c22881dd049e 0x1314548842f12c6 0x36431283c50cba 0x2206cc51f0002) (w 0xe1456e41d995ae 0x57c0ec811d0cc6 0x76606c862f0002 0xbbc17980a5020d))) (q (q (w 0x1a41d6800905c6 0x3240a2836b058e 0x196418a83bd0786 0x10bc4b18ad308a2) (w 0x189432e84c502be 0x3640ec851f0566 0x15f206cc00103ba 0xdac45941458a9e)) (q (w 0x36628c80d883b3 0x198c32f89890cad 0x1cbc1b583ab0a32 0x285c0d381b9012a) (w 0x2a4445d804d00da 0x10bc4b182070cba 0x199c22387cc80db 0xdfc29f86630cbe)))) (q (q (q (w 0x13ec112859b016a 0x2405b80dd0cba 0x51205aca9115a6 0x255426c41458b2a) (w 0xdac1a3851f158a 0x1664261865700f6 0x10bc4b18207028a 0xf1432e806d016a)) (q (w 0x14640ee800101b2 0x17dc0b585ca80db 0x4740ab8077016b 0x51656b80090152) (w 0xd1c04b802d05c5 0x19641e1807b06d6 0x10bc4b1820715a6 0x93e03d890c83d7))) (q (q (w 0x2b7c28f851903d5 0x364000806d028a 0xc0c3b3400183ba 0x366000866480db) (w 0x5160c380870ec9 0xd20eec06902a9 0xd9c1e883c9079e 0x1f04193880683d7)) (q (w 0x1f12163c3ad0596 0xea45204315860e 0x1ba418e884686ff 0xb2c37642c7858e) (w 0xea607985ba871b 0xeda07cc0f902b1 0x143c41043c385a6 0x10960dc8914878b)))))))) (q (q (q (q (q (q (q (w 0x121e3b8877702a9 0x3cc26cc08502b1 0x14fe0f1857c8a4b 0x1a522a1c2610c65) (w 0x183a2beca5b0972 0x56e2fb85df02b6 0x24022cac1e31059 0xae420a459b8dca)) (q (w 0x78c4c54415856e 0x195c25f865e8b57 0x16f6190883c8b77 0x17ee32b84c30cb9) (w 0x180619083270f81 0x19b652d857d0cd9 0x281a33ec3750881 0x7f43bc468f83c6))) (q (q (w 0x16062c0866083fb 0xfca02fc05f0ef1 0x1ca433043f383c6 0x1a5e3fa85fc8d2b) (w 0x52a350ca910cb5 0x37c083414b83c6 0x128444146a7816e 0x1afe15b88be8d6f)) (q (w 0x1a5e34086970cd1 0x196a2c4c5890cc1 0x203430b46db9186 0x1c4e1e786ec8dd3) (w 0x782392c7250ccd 0x183a2e6c5cd0d4a 0x5cc55947298fde 0x1f9e0c5890a8ecf)))) (q (q (q (w 0x11021f8c1e307e1 0x160433347ef87a6 0x1fd60dc80088b03 0x1a6a402c47b09a9) (w 0x10d2404c673097e 0x78c1fa81e3065a 0x53e0f1814e865b 0x54221ac1e3086d)) (q (w 0x78c1fa415183c6 0x10c60f1843087eb 0xec21d7c1e3075d 0x78c1fb43b183c6) (w 0xcce0f1833287ef 0xcc219ac1e30669 0x78c19b433183c6 0x10de0f1883a866f))) (q (q (w 0x289a2bfc1e30afd 0x78c007480b83c6 0x20360f18858801f 0x1fb2416c1e3106d) (w 0x78c4e247ed83c6 0x20460f18810906f 0xfba400c1e31001 0x78c35843ef83c6)) (q (w 0x1c9e0f187268d63 0x151241dc1e31461 0x78c2fc454583c6 0x60f180008bf3) (w 0x36241ec1e31081 0x643d740d983c6 0x208418f885c83c7 0x20823d7c36709b6))))) (q (q (q (q (w 0xdfc305483f906a 0x100c2ca437f8bb6 0x176e06783ae8b2b 0xcda305c37f029d) (w 0x143433148418586 0x7cc00d8190908f 0x216616185da8037 0x22f60f7892b03e5)) (q (w 0x19e61828a090cf1 0x22fe0a587451409 0x4e2461c1bb13c9 0xdb454b48f5809a) (w 0x245e02c814e9217 0x10da3a1c7430881 0x2742d344378606 0x12b4498409d872a))) (q (q (w 0x169e47b8152872b 0x14fa47bc4bb0a7d 0xef4218492b898e 0xf9c087493b8b0e) (w 0xf9c04c49478272 0xd2c49d4971820e 0x244e03e89129307 0x125247fc12911fd)) (q (w 0x1bc54049898646 0x265e25c853e9317 0x26661db851b05c1 0x27a4e2ca650a7d) (w 0x95447f409f8636 0x9563c289a30e2a 0xca42ba81491079 0xb0c2bd41498762)))) (q (q (q (w 0x564088883c8af7 0x274e30780c90aea 0x15e44e98059066d 0x120c18281490652) (w 0x19922bdc57b0586 0x177c1e089d38a26 0x27960c3836493c7 0xa324efc3bb13bd)) (q (w 0x2642502c2250152 0x5842ef49918a3a 0x28261c283b0940f 0x80c33083530b95) (w 0x197c0dd8abf06ae 0x15e419b8335060a 0x1b0c15980bd0c8a 0x1641b28148866b))) (q (q (w 0xe143078991066a 0x5fc28c86630cb2 0x2f432286c30566 0xcd615f874c8293) (w 0x199419bc9ef0bbd 0x96428980dd1323 0x1d340438009044a 0x198c0a486570372)) (q (w 0xacc0bf85190cb2 0x37605e86450d86 0x241128a0504b1 0xacc0bf83bb0912) (w 0x122605e86450d86 0x89412c80c901b9 0x5fc3a680870012 0x195c24481b90d86)))))) (q (q (q (q (q (w 0xacc05e86450292 0x3241d840dd857e 0x21c004822504b2 0x1b0c28c8663070a) (w 0x2f432282b30372 0x111c46782589423 0x1474171865d0042 0x37450889b70e9a)) (q (w 0x12240dc81bb0cbe 0x15d41c281490cae 0xacc0bf85190cc6 0x196405e86450d86) (w 0x5e206ec6c30a3e 0x19144f48125050a 0x27c41434149817a 0x1db2142c0bd0c8a))) (q (q (w 0x199c1438665051e 0x52414285130bee 0x18ba0a4c0bd0c8a 0x111c2768489870a) (w 0x15d402384970cbe 0x85428e84510cba 0x19140dc86630292 0x1b0c06e82b3017a)) (q (w 0x1b44394865e8c5f 0x199c2fb893f03ae 0x18bc1a789e70c0a 0x198c0a489db0006) (w 0x37436182b30372 0x1b0c28c80bd0c8a 0x15ee1c2857a869f 0x147c4d186590cbe)))) (q (q (q (w 0x62432e860588a2 0x1b0c15980bd0c8a 0x626331834f0652 0x197c2bd851d0cb9) (w 0x2f4322801906ca 0x18be33186c30566 0x19742bd84fb0cbd 0x18bc00480a90a3a)) (q (w 0x198c0c4851f0cb2 0xacc05e86450a32 0x6222bdc34f0d86 0x15ec36182590a32) (w 0x89c30286628313 0x191428e865d0312 0xca436182b3017a 0xc0c3e84189869e))) (q (q (w 0x840d383490a3a 0x15d40c383bb010e 0x198c0c486570af2 0xacc36185190cbe) (w 0x1974036858c844f 0x15e42ba81e90a3a 0x69c0c486570d86 0x148c3af406d8566)) (q (w 0x19140d780dd13a6 0x1b0c159851d017a 0xd3c0488660869f 0x1b428e865d088e) (w 0x1b0c2bc8575034e 0x2604333865f0cc6 0xacc06e80bd0c8a 0x244a080a9140a))))) (q (q (q (q (w 0x2f43228519044e 0x22036c6c30a3e 0x1b40dd8a0503c6 0x1b0c15980bd0c8a) (w 0x6e4040870680db 0xacc05e864500da 0x1b60c486570d86 0x146433182530291)) (q (w 0x2040fb86c301ba 0x2f432281b90cae 0xeea048c1890566 0x526112800904a6) (w 0xa3c0f1c76d0bed 0x61c00486670246 0x964142828d050e 0x62432b80dd0292))) (q (q (w 0x146433185130cca 0x1914159806d0122 0x26e20a4c6c3017a 0x9640bd81ed066a) (w 0x6bc32f89db088e 0x146433181490376 0x1b428e865d0122 0x191406e81890cae)) (q (w 0x1b636182b3017a 0xf04048c4270c1d 0x6342ef85130cca 0x198c036851f0cb2) (w 0x2452036c6c30a32 0xe141f840dd8376 0x6260d387f08293 0x63605e80a30c89)))) (q (q (q (w 0x38c4f142278a32 0x3244e0806d031a 0xcca0c6c2270cc6 0x54c03642538af2) (w 0x10fc32d4285831a 0x94e129834b06a2 0x196c21d83b90d8d 0xace1a5832b06a2)) (q (w 0x1474195c4290cb9 0xacc05e86450146 0x2ad438e425384a6 0x1b405e864502a6) (w 0x2f432280a3031a 0x6340ab806c8567 0xacc2e5825300b2 0xa143b7871c84a7))) (q (q (w 0x63403680bd0c8a 0x1d32036c2530cae 0x89c331418d8046 0xd2c41b406d80da) (w 0x89c393866284a7 0x1b41fc82850222 0x147c051406d8aea 0x2f4322806d0cb2)) (q (w 0x28e2a3853e80db 0x188a05ec3f907e1 0x292c4534227870a 0x46c0898a8e850b) (w 0xcd611c85648567 0x127a1a7c30513b9 0x33c2ec43518b72 0xf942ef83b91382))))))) (q (q (q (q (q (q (w 0x1c9442383d10cb2 0x7a445244278faa 0x160421386dc8853 0xc0c433449f8faa) (w 0x52618181488a8f 0x17da187c31d061d 0x1c944238385101a 0x1f5421384408aeb)) (q (w 0x15d62ba86448af7 0x1964392850f0655 0x16e61a5849f0cae 0x127c32b832b0cb1) (w 0x1c9428780590696 0x6ec2ba432b8af6 0x16e4538862503e6 0x2404228882f09a2))) (q (q (w 0x211c27083f90a1e 0xde424f86590e4a 0x16042bd837306da 0x109c21e832b0faa) (w 0x143c32e432b8faa 0x195a213c2c306e7 0x15ec1a5849f10de 0x1c94213832b0cbe)) (q (w 0x144424f86570cb2 0x162432d432b8e4a 0x198c1228632884f 0xe5410642458cba) (w 0x259444a8562893f 0x10a424845758656 0xeb425082850d6e 0x102c37682cb068e)))) (q (q (q (w 0xd9c0f587a9080e 0x146c288872b0d2a 0x1caa0f5c32b0fc2 0x712142c6950dba) (w 0x72436583111596 0x101c20586f50853 0x5e22bdc3290656 0x14ec0cd8581948a)) (q (w 0x134c268876b0a06 0xc7441f45898392 0x162421482b70956 0x15ee195857b084e) (w 0x12ac26a852d1131 0xcac21d8429084e 0x17662c4832a8b73 0x66c29d85030de9))) (q (q (w 0x83c10981e9136a 0x15ec2dc85d9084e 0x7ac194832b0392 0x1bd4213420f850a) (w 0x16e4203884c8b73 0xcac213836106b6 0x1704331435b8652 0x15d427e86450bee)) (q (w 0x140c0b984ad0396 0x2522203c3f90656 0x70c0e380030102 0x71e23d85748387) (w 0x182c307457589ae 0x7d402c808912c6 0x25222e0c1eb0ae2 0x7160e2884f0006))))) (q (q (q (q (w 0x1766135826d02f1 0x1df42c681ed0b82 0x14ec0e2873d0622 0x70c2ba84cd0a26) (w 0xd741b1887d080e 0x143c28181eb0cb2 0xcac10783670ed6 0x15aa203c28506b6)) (q (w 0x245a2e0c4ad0396 0x16344b1860f06fe 0x14ec3be862704da 0x5e426685130622) (w 0x71444e85750e7a 0x143c20385c10386 0xd9c1ae876b0a06 0x7ac195857106b6))) (q (q (w 0x20820e1c20f050a 0x1b2c25584790622 0xd6e3f484db09ba 0x70c1ad8441084d) (w 0xcac0f58285041e 0x83e4a988488387 0x109a1adc8cd0c65 0x198a203c32b0dce)) (q (w 0x1e0c286848f0292 0x12842b6878107f2 0x20d441445718656 0x140c302c76b057a) (w 0x12844ad86590ae2 0x256c30245718656 0x7ac2b882848c0b 0x18b20e1c1c3080e)))) (q (q (q (w 0x14ec0cd8a4510f6 0x15c619585a509a6 0x111c31982171525 0x144c2868663070a) (w 0x7ac32c865f0cba 0xcac28185750c8a 0xaf428185710a1e 0xa141b1832b06ba)) (q (w 0x18cc50085de8aeb 0x9b4313c65b0c17 0x144c331823902f2 0x12b4266850d0a76) (w 0x140c0f586590aea 0xa141b1835d057a 0x227a2bac3670656 0x914322862f8b3e))) (q (q (w 0x91612d85130a1a 0x1b4629d84cd0c59 0xa9400dc01b03dd 0x1b4428982450c4a) (w 0x140c0e185710aea 0xd8c1ae82bd0a1e 0x1dea281c32b050a 0xa1419585030f06)) (q (w 0x66c26e45038386 0x11e442f457188f6 0x136c3f484dd0956 0x8e40bc45759476) (w 0x158a37ac32b072a 0x14e62ba84cf0a72 0x2244b1835b0c1d 0x11ac14381f70c8a)))))) (q (q (q (q (q (w 0x5e442485130466 0x135425684ab041a 0x196437a85390daa 0xcac0f585750386) (w 0x1b7414285030ae2 0x81404d86248467 0x14142ad889f02f2 0x133c29d85130a1e)) (q (w 0x143424c84ad0942 0xe540bc45398656 0xcac2b3878d0ab7 0x1dec188831d0e0f) (w 0x2084228847b10b6 0x14e44ad883509aa 0x140c2ba82330a1a 0x70c14281eb0656))) (q (q (w 0x9ac29d41c3880e 0x1a541f084268467 0x1cac2b886f4850b 0xcac4708284880f) (w 0x239419542858386 0x140e3958367050a 0xf6c410890b0579 0xf14281453986ce)) (q (w 0x198a1e2c1eb050a 0x144c0f586590c4e 0x14e41e2835d07be 0x7ac0e182850a06) (w 0xf16281850d0656 0xf6c45b83290b71 0x1a540e1842703d6 0xf1434a850f078a)))) (q (q (q (w 0x139c27b8560878b 0x209c3318385088e 0x15b421387c9063e 0x23040f586590656) (w 0x139e14281c3078a 0x14dc23d849f0ad5 0xd74255857509aa 0x127e0e181eb0656)) (q (w 0x216c19584d10ac1 0xaf41cf81eb0622 0xf1414288c1093e 0x143404d45038386) (w 0x11ec28184d70932 0xa7414f82a102f2 0x1a401e832b027e 0xe84188800303d6))) (q (q (w 0x23040ed849f057a 0x140e0e183c5050a 0x17dc42981550c1d 0xc02180690a06) (w 0x127c1ef83110bbe 0x19740f5865909ce 0xa140e183c51182 0x217224fc48303b6)) (q (w 0x1cac34a82c106ce 0xcac241849f0583 0x127e1e2828503d6 0xaf434a83db084d) (w 0x70c19583071192 0x2882273c3c5050a 0x247c4ab88610042 0x198c1c280910ada))))) (q (q (q (q (w 0x1f242ef831f104e 0xcac21383e511d6 0x7ac32c83030772 0xa140e183c51182) (w 0x139c32f849f0c4a 0x216c47483108123 0xf1446081eb0656 0x24427382850386)) (q (w 0x12428989148a07 0xd7419d83110006 0x18941e280910a06 0xb04273865f093e) (w 0xa140f5832b09ce 0x143c3954091878a 0x198a24fc0910583 0xd9c41944e78a2a))) (q (q (w 0x127c0e183db0d2a 0x1a5442b832a8a07 0x8043c681788a73 0x136c26a84770a72) (w 0xd9c1c388c1063e 0x7ac195869507d6 0x2441e282850386 0x2442878503093e)) (q (w 0x15b41ea875c8123 0x111c25584990ade 0x128432f850d0cc6 0xcac383850f0cba) (w 0x1cac048842714be 0x14442ba41c3887e 0x101c0e1853b099e 0x12b40bc85b70aca)))) (q (q (q (w 0x1cac2138a5f0e0e 0x70e1958091087e 0x2441b58369084d 0x15ec122853a83d7) (w 0x1894250855f099e 0x5e42db850f040e 0xcac0f585750412 0x1cac213809114be)) (q (w 0xc440e0877a848b 0x143442d831d08a2 0x9144ad89651042 0x82410381790a1e) (w 0x7ac0e1832b0aea 0x1cac048842714be 0xaf2048c72b0a22 0xe7419584ab11c2))) (q (q (w 0x109c0f581c30122 0x1cac2138091120e 0x2384372409183d6 0x7ac0e180910dda) (w 0x144434a41c18656 0x70447186948387 0x2460f5832b0122 0x195a0e0c2f11091)) (q (w 0x15bc22b41eb8122 0x8642764245888e 0xd4210cc56d0712 0x8643f881ad0352) (w 0xb142a8856f0ada 0x109c264832b048a 0x11bc242844703d6 0xf5418984ab09aa)))))))))) (q (q (q (q (w 0x15b4223849d0cb2 0x109c1dc832b0ade 0x211c0f583050e56 0x6a632e865f0e56) (w 0xcac0d485330da9 0x71a0d4c4270e56 0x109c39584d50a6e 0x71e24e8846835b)) (q (w 0x19640f5872b0772 0x19140d684ab07aa 0x1cac195865d0352 0x6a6395850f084e) (w 0x197a0d6c09114e1 0x13442974219912e 0x1cac213832b07ce 0x15bc44b42458352))) (q (q (w 0x232432f834b03d6 0x6a4213832b06e2 0x14dc4bc8218850b 0xa141bd83230ac2) (w 0x244195856f048a 0xd2c0f584270e56 0x8660d482f507ce 0x7ac1dc849d06e5)) (q (w 0x143433183cb0cb2 0x1cac21381a9133e 0x6b610c81ad048b 0x804102899d02f1) (w 0x866213872b0656 0xa160f980590665 0x111c18281890ade 0x135c29b87810cbe)))) (q (q (q (w 0x198c160865d0432 0x9141bd850d0646 0xf9c17a81ad0c4a 0x109c0f581a90696) (w 0xcac2b7856d0e56 0x1f4c44541898122 0x6a60c484390656 0x18cc2fb821714ed)) (q (w 0x5e414b829f0c8a 0x236415f846d0306 0x1474195856d070a 0x114c2b28659051e) (w 0x10e41dc832b09c2 0x1c09d41ad8312 0x4ee11580af0546 0x133425681ad09cd))) (w 0x10e4445839f0f8a 0x6a419584a103d6 0xd6c18906da 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961887142613322904313953),(5,7674750842310646415500),(7,98531217830747915955060808),(13,8486322025807343861928),(20,7969898747490334834823),(23,4888595568657767060404891605606545),(26,76473708761179823500034248),(29,792727552393306248),(47,3800385093794521276433),(52,8486466158036507517062),(54,63),(72,1695873),(77,8929278100444548005935),(78,28110329535413350150782982),(79,114912589373578),(80,34456525915544701768908806),(81,70376462598206),(86,98416962257043),(90,85771571437601),(93,64383048328715367900954771),(94,121504222822474),(97,65289853400927223210492040),(98,66498742214450520209424524),(108,9150620989088540393569),(110,71032878246906568029356166),(124,64684246680382504472526987),(133,569517707961641409315949715604),(157,36557907963641888061532592746502717584),(160,1013427026764472460),(162,70729798237272470224715911),(164,914297802283778135),(165,279240771163602966),(166,279240771163602958),(167,279240771163570190),(168,279240221072211982),(173,86871888822305),(175,842258351462817825),(178,1008893188419747873),(184,20106885903320517882488529357302497318),(196,15034163329),(198,8634008563437687357575),(199,467997858884264306003884032134),(209,65289669010057027776749704),(210,138553498763357),(212,1085497267132702849),(214,8892371094352965263489),(224,8634125679572349976777),(225,16107888769),(226,70730646913613844503167147),(227,1121452937970376783),(230,711654513434615946),(233,129206173704365),(234,58830046748698),(236,1085496716705276043),(238,69521130766637268804395142),(241,702630269467648060),(242,33249260347934903093248014),(245,1056846),(254,4169428061659701846030),(263,626468390562259068385643585740),(264,4058752127208773836847),(269,9297996736012524929056),(270,1040445325188653191),(275,517967289300508701),(276,1094477525197996179),(281,9187577554574280925337),(282,711654513233231905),(291,517946396499173398),(294,9150688575525389566132),(295,1085481321395208337),(296,9335151511563211866284),(297,941318849084194848),(298,8670897558983347134623),(302,932347937874485393),(303,102814874558598),(304,136349642858551),(308,76473487157030168680571050),(313,623994626140594960057253593254),(314,517946946456313882),(316,284759458443721495151372623899),(317,549472143847866394),(318,549472143847800858),(319,549471593488007194),(322,53199193189141897192005706),(329,563016481592795165),(338,101716571013289),(339,9298001285247925452954),(340,1499250),(341,1117024664621293736),(342,32437740757006),(344,391843957598109727),(345,103912170577947),(346,33853944816845430664527916),(352,15503982721),(355,623996742093032372909263945935),(383,74961998034774438123348116),(391,121509860958346),(394,8670983143871089336523),(402,9003105606939358675099),(405,2064513),(406,316949526390169680674216476698),(408,495439944778072134),(409,495439944778072078),(410,1139544860908789941),(411,684613671532027926),(412,1035945026109628550),(422,7932924206644854997131),(423,4501523526771989405722),(427,1085468127255675049),(428,1917051),(429,819702964896923679),(431,116562259992721),(434,1058448728514674830),(439,123709286916241),(441,2039910),(447,963870386419859479),(448,15435948079),(451,123709622419609),(454,9335065932723656450247),(455,121510397894802),(457,1982587),(458,1139543210836074669),(460,6862977020473640075402),(468,118208171483271),(469,128658297176175),(470,74962293200719307437891782),(471,48384350666774),(472,47834259308566),(474,123709286916303),(477,932341341542989959),(479,7896044216647773003834),(481,7969961829224621981831),(490,136903762043084),(495,136903761952921),(499,14832836817),(500,1117015867454570701),(503,38689205287865687833042969),(504,67076383981642),(505,67076383981594),(506,67076383916058),(507,67075712827418),(522,138553499295945),(525,309521584070648515997811310680),(526,4722803379867624931353),(527,549501283456376894),(528,436879402505281550),(529,31133086873888624629334022),(530,69520134529876093897367686),(531,16107962497),(532,8634013089031708352683),(533,544983389170819097),(534,4722915982502626050079),(536,576514084792107088),(537,1499259),(538,576514084523606048),(539,111608819581010),(548,222108463186019),(549,1139544311153205436),(550,1094503917571096746),(557,1058442681200779430),(561,8892380109248801398926),(562,128106460790951),(564,133056142303399),(565,109413622153383),(569,1121528814205984944),(576,1117015867252736089),(579,129207784169611),(580,12281864275),(589,117655865139289),(590,517970587902730319),(595,1139539913509298381),(599,626471413208890032881357258924),(613,1085497266528452713),(620,932332544376094855),(625,792729753027223687),(626,96217938968711),(627,1892466),(628,4501528034771005661234),(637,71031291808897980798419078),(638,1139547611231781052),(640,1139544312226742453),(643,1139545409590984885),(644,138548934877277),(658,968387730009702535),(671,70376932360254),(673,136351656902713),(674,56220363553622502542663702),(675,111608148492375),(678,67707520536664406315245599),(679,1523835),(683,132503232192687),(685,9335137983169123745960),(698,76473745654659174557671600),(699,576514084792107040),(702,1080992567254704207),(703,563016481593212990),(704,1139540460513362088),(708,626472924402976965725456310443),(709,213856219643910),(710,8486466158039661658246),(711,216055242899462),(712,213862662881379),(713,1823983689688899599),(714,68724443275293),(715,87421510311982),(716,15705358447),(717,1085491220087242909),(719,102816753819818),(720,103916399558813),(721,96217938993287),(722,130307833077937),(723,716158662482149510),(724,544999334170386520),(725,4722803382616336891921),(726,3187015),(728,391843406298734618),(729,50582501416991),(730,73146911988722182323912850),(733,15705161839),(734,132505983885488),(735,396364600662482975),(736,9335151512112028033195),(737,702645114417979425),(738,1080990369439408224),(739,9150593984536695742522),(740,1058470170803527819),(742,594273484366512391469937319978),(746,76473450479738993235148974),(747,1085491220020142233),(748,136901614207129),(749,396364600662482969),(753,1085481323140030609),(756,1053955572703813656),(764,39881018436209064592321521976013946942),(765,15436726383),(768,9150670554528803823816),(770,75264524664632913168072911),(773,819738702783455319),(785,53331817357341),(788,131956831797359),(789,131957100232815),(790,1139540462124204220),(791,8929070911222122463402),(795,8486430102296889712670),(804,139100771573917),(821,139102986346675),(822,131957100494959),(823,131956832059503),(828,579425459515887713322801913870),(829,126458200178759),(830,123709555286161),(834,73148276660408640485122074),(837,1085484072322023622),(838,544998783340699670),(839,70376932360251),(842,16644964481),(843,70730425516628120187928635),(848,123155906789409),(850,131951059410991),(851,7969961800084342595720),(852,1139539913106481325),(853,113813011112078),(854,1058459725644046478),(855,119311441690777),(856,576527830096863294),(857,119311240405195),(858,33249260347934903160397866),(859,1139543212648112304),(860,87421711704206),(861,8892118868581690892434),(862,9335169526511208620205),(863,123160135016604),(864,10603716663),(865,12215107647),(866,131957100691567),(867,63227824889926),(868,1094477525801844870),(869,114363102224523),(870,4464621033075656671270),(871,8929233055646141317142),(872,5132066197616804036663893900624056),(873,8892371093803075444872),(874,1139543212648366288),(875,1139543212648317130),(876,123709018415257),(877,123155504037921),(878,132506252411087),(879,118208171548814),(880,113811198828698),(881,8302003194510626160776),(882,132506252411081),(883,139103322177743),(884,69519064343966153659957278),(885,139103322103961),(886,139103322218696),(887,842274846889312426),(888,87420973473870),(889,932356186829086879),(891,103366643605651),(892,9150593984536427307062),(893,4169243410226689130510),(894,113810125070475),(895,113812004135051),(896,932341891634380959),(897,563016481593065532),(898,213310893555784),(899,8892393614000302391425),(900,87421711753363),(901,102815008759955),(902,1139539913509134509),(903,788217356300238983),(904,1058448728581857446),(905,1139534415615697111),(906,842269348257251467),(907,12215238719),(908,100065155334207),(909,842260551895695494),(910,102815008776326),(911,1062978718233223343),(912,932341340804694166),(913,1094504467595583658),(915,549502382632525850),(917,16644833409),(918,522480784532529207),(919,15704998011),(920,1040432130981970062),(921,16241057875),(922,13825335343),(923,13825851503),(924,1085491219147604166),(925,8634085096041432768608),(927,9150670557827942449320),(928,138544975380512),(929,1085491220087177392),(930,32437740757014),(931,129206173802669),(932,1040445877024571527),(933,8634008580482332352650),(934,1053956125546889354),(935,102265051635847),(936,132506252378321),(937,102816753819802),(938,87421510361227),(939,33249407921889691792883726),(940,1117016417008984216),(941,57128534085760717537067144),(943,623996742093032377854448730280),(944,936862532081139847),(945,36573806464468972835561497),(946,8633913992245169733770),(947,9298244509318174343337),(948,4722911482202070376473),(949,132505379938511),(951,113810125013127),(952,129207784136843),(953,1008924522420543584),(954,72846488503903778604712080),(955,129207784038539),(956,463901001410535438),(957,1139543212648317098),(959,1058448728581857422),(960,1139544862318485724),(961,2040035),(962,1859767),(963,1117027414004408500),(964,544965794837291033),(965,7933045819780329840787),(966,139104060407989),(967,103915594293390),(968,96218677321870),(969,8486322025257252348046),(970,8633913992245169840270),(971,9335169527061367455956),(972,1085481323139809415),(973,7674777843014132498519),(974,716156463526002822),(975,87421443301514),(976,1085496717980590253),(977,1085497268072218825),(978,118210050646163),(979,842269349196808334),(980,1085491220020134095),(981,113810124980367),(982,113810125037703),(983,596757829582516449792287637680),(984,87421577486478),(985,1094477526070542490),(986,85770296074299),(987,1085497268139139241),(988,121510599164104),(989,936862535503962271),(990,1080963428250878096),(991,1058442130840871051),(992,9150670557827942711496),(993,134704738697416),(994,123709622509772),(995,15101296841),(996,136904298930380),(997,1013431426153570446),(998,4612235524110098907218),(999,123709488234700),(1003,113810125013131),(1004,7969898747490334834833),(1005,3210012709046534217745),(1006,123708816728209),(1007,68726859505726),(1008,1859799),(1009,481941790816600143),(1010,9298244509318241820880),(1011,1040428282691068039),(1013,111608819621914),(1014,576523981403512894),(1015,123709488234649),(1017,134702725243050),(1018,842269349062525062),(1019,132506252443801),(1020,517946396431925270),(1021,114363102093451),(1022,936862535235395729),(1023,1013429227130282184),(1024,2914864804417272725521),(1025,623996742093032377856596467912),(1026,1121528814205796521),(1027,623996742093032377856596476104),(1028,1135035762783256687),(1029,70376462598203),(1031,932332544376094859),(1032,70377133686846),(1033,70375925473342),(1034,68723436568605),(1035,139103322177736),(1036,114363102478471),(1037,7637861861061993545863),(1038,8264857502583775559738),(1039,109412078436487),(1040,8486466158589753508040),(1041,4612231017211802476632),(1042,130307229155533),(1044,8671005660219488985293),(1045,71032878418060948539039944),(1046,68727060914238),(1047,1062978719843991756),(1048,1139544312227045589),(1049,15101239504),(1051,544988887132012576),(1052,932332544376094865),(1053,576527829425438767),(1054,1053955570690310170),(1056,4058747614811778531342),(1057,74959156740737793943404575),(1058,76473708761179823231574216),(1059,2039922),(1060,1053956675907190982),(1061,9298244509316563935374),(1064,1085495068646342832),(1066,391843406298734606),(1068,3800425643785434095641),(1069,69521130771167260804972683),(1070,579425459516329135913662243016),(1073,100615985488010),(1074,1139544860908806301),(1075,63228093325386),(1076,792729753094414482),(1077,9335137998015013961932),(1078,36876480744838482845556815),(1080,549502933931933783),(1081,68724979916829),(1082,1139543212648267957),(1083,128657693171867),(1084,1062978719844114637),(1086,139103053611165),(1087,76473450484245341574242449),(1088,132506990485703),(1089,132506990485680),(1090,8929066404872709161106),(1091,1139543212648243401),(1092,6936818045460759527558),(1093,132506252443860),(1094,132506252443863),(1095,1139543212648308937),(1096,9335169527061703000269),(1097,96217939026059),(1101,1085496717980852429),(1103,8929070911221921120426),(1104,1139539913106366621),(1105,7969817691493336531089),(1108,139100905865373),(1109,100615985537171),(1110,8892393620597372199057),(1111,1139544862049927341),(1112,1139544862318100653),(1113,1058460275534078091),(1114,8929066404873044705419),(1116,1139544861982793937),(1117,1085463728873414795),(1118,8597218666330316988586),(1119,6862891391048831197206),(1120,121510599155912),(1121,71032730677460326759514268),(1122,9298244509318241714379),(1123,1058460275534569670),(1124,1139543212648243404),(1125,113812742332555),(1126,391845606865502239),(1128,579425459516324627911827079302),(1129,626472622208523650349258932401),(1130,936862535436583047),(1131,517967289367846934),(1133,100615985512595),(1134,75264303254152887746027720),(1135,74962034905761082764812440),(1136,1139543211440201929),(1139,9335151512112900833489),(1140,76473745654662473696542925),(1141,1121520016837714127),(1142,1139543211641249949),(1143,12483739711),(1144,128655075270710),(1145,1053955574717079606),(1146,8117274542246028517515),(1147,576527830096527407),(1148,1058448728716075162),(1149,94018647244934),(1150,87421711769734),(1151,1058448728715944075),(1152,123709890822301),(1153,102816485294234),(1154,549492486356312090),(1156,1049465718582927530),(1158,1085463728873414798),(1159,1058449279075868826),(1160,119311374639250),(1161,8892118868581959327883),(1162,8486322025257252274310),(1164,1040440927074992270),(1165,896312544523829383),(1166,1085463728604979342),(1167,936862535235526815),(1168,614092012926716688527107997874),(1169,113811198828694),(1170,1058470171071824010),(1171,123709823770769),(1172,990895282651816076),(1173,576527827814826031),(1174,1040428282691272873),(1175,103366643761299),(1176,1085497266528559277),(1177,279240771163627534),(1178,8671005660219421614219),(1179,1085481323207401670),(1180,1103514961828012178),(1181,544988887400505424),(1182,9150670557827942441133),(1184,98416425255046),(1185,8486186877131357364311),(1186,118208171458695),(1187,517514552801962505459857457288),(1189,1013431426690441373),(1190,1040445877024710791),(1191,123708950847630),(1192,113810125045895),(1194,1049465171377447046),(1195,1035947225669755014),(1196,87421711663243),(1197,1121528814205788361),(1198,129207784546474),(1199,85768416796697),(1200,396364601467789343),(1201,123155906691105),(1202,1139547610761617589),(1203,576514084792041504),(1204,113260301246479),(1205,1139547611097473245),(1206,1058449279075877039),(1207,846779546095444141),(1208,547222695745580433061920735368),(1209,846779545692659851),(1210,133055739748507),(1211,8486434611399444652182),(1212,1139543212648366256),(1213,9335169527061367193780),(1214,9335169527061702738093),(1215,69519950030899164897984651),(1217,941318849084227671),(1218,9298244509318241452204),(1219,96217938935951),(1220,1058460825156141226),(1221,7674777866107433869448),(1222,1139544862318485692),(1223,1013431426757615773),(1224,1116976278189826070),(1225,118208171581587),(1226,833262699832221838),(1227,576527830096666686),(1228,65289927305010855409795206),(1229,517967839056322615),(1231,132505379938449),(1232,1013423729169260689),(1233,8670987641421523443850),(1234,91819892392071),(1235,9335151509361906786461),(1236,132506252288153),(1237,100615985512601),(1238,12281716825),(1239,941344690761965702),(1240,8892344068353730928655),(1241,127004197142558),(1242,128104850071694),(1243,1053956125748215946),(1245,7969822201690302128264),(1246,128657893843040),(1247,9187397382547679944840),(1248,63227824889878),(1249,87421443252359),(1250,1089999761274945598),(1251,76473450479738993033724076),(1252,130305752514731),(1253,4612231017210392829981),(1254,963833549088817231),(1255,1089988764480766031),(1256,86871888846983),(1258,62871780211585455974137882),(1259,131953677680751),(1260,96217938968721),(1261,842273747646120104),(1262,549502382296875034),(1263,7637740269920173834383),(1264,76171182140359338062487722),(1266,8670811988390866698375),(1269,8670811983992216232071),(1270,1053929179525505054),(1271,544998782669103126),(1272,139100906021032),(1273,9298240006267967250602),(1274,716158662213771398),(1275,1040418383730794526),(1276,1139513522210095258),(1277,355816808303026193),(1278,846779546028318867),(1279,128658296397871),(1280,517967289300475929),(1281,128655343706227),(1283,83565098557457),(1284,63227757641750),(1285,128656685785135),(1286,1085463728873529489),(1287,544999333096521784),(1289,846779546430816403),(1290,96217939001489),(1292,9150598488137800417432),(1293,123709555335313),(1294,1013428677441200273),(1295,123705595469969),(1297,1013429227197423769),(1298,9335137998015349260457),(1301,136905372737756),(1302,123709823328401),(1303,4501523500931586908186),(1305,136904298856652),(1306,1121520017106133149),(1307,136904298856605),(1308,9335174032310597722319),(1309,1139543212648169648),(1310,132506252443793),(1311,1139540463197847709),(1313,1085495068646301872),(1314,139104060121269),(1315,1085497268072161425),(1316,1085494517279621265),(1317,1085495617529675945),(1318,113263389532303),(1319,136904298954956),(1320,7969817698090674757768),(1321,123708548259985),(1322,83020846137431),(1323,932341891634348167),(1324,1058448728514478119),(1326,126457662529583),(1328,842269349196734606),(1329,819741999438757914),(1330,16242262139),(1331,1139514622124327080),(1332,128656685883470),(1333,1139543211641364653),(1334,131955220668463),(1335,1085481872895901865),(1336,113259361722383),(1337,1134986277444886544),(1338,1134993974026280990),(1340,9335043388333347782801),(1341,563016480385064992),(1342,6789108968389319221384),(1343,534850550051423518200243028102),(1345,16913350779),(1346,995412625906122888),(1347,936828446481719311),(1349,9298244509318241558704),(1350,1135035756072149085),(1354,10469777501),(1356,12483256435),(1357,98967926169768),(1358,36573806509518714615291935),(1359,136355146326136),(1360,128658296496230),(1361,67705675501939922676482074),(1363,83569393541151),(1364,102266796204086),(1365,87421711728779),(1366,846779545692659869),(1371,4612231017210728382493),(1372,113811735699591),(1373,4169428079254035619857),(1374,1035913683047768091),(1376,842273747645841542),(1377,1035951073422860384),(1379,9298167937122211668057),(1380,1053968769125048378),(1382,71335294263840300300902575),(1385,86871619936289),(1388,79171347030041),(1393,15435964527),(1394,15704973435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146409d82810509 0x15bc27a85650cd6 0x134425683790696 0xe5c18283a1073e) (w 0x197c0f584391116 0x6b4227818906da 0x273c19581a90942 0x7ac3e281ad0cba)) (q (w 0x4ee0c4836d0772 0x197c1828a710665 0xcac2b781eb1192 0xde41b6834b0122) (w 0x4ee0c4813b0c4a 0x6a627a87851241 0x6b62ef80cf0c65 0x19741618219875e))) (q (q (w 0xf741dc85150a32 0x6241e4865903d6 0x270428e81ac8457 0x127432e83dd048b) (w 0xee41e4865903d6 0x8ae0c4822b0cc6 0xee43e289cd0cb9 0xa0604886570312)) (q (w 0x1962142c40b1121 0xa043e28387048a 0x198c1dc832b050a 0x6243e482458312) (w 0xa0420588e88503 0x624122813b0656 0xcac22a8034848b 0x91427088470456)))) (q (q (q (w 0x156a01ac2fb0276 0x4ec01a865d08ee 0x135419585670f1a 0x145432e40358276) (w 0x24432b83b910b2 0x9143e286590c66 0xe1c2ef85190312 0xcac01a84ab0312)) (q (w 0x14541224035848a 0x196428c82188277 0x196409d865d0586 0xd4376871307c6) (w 0x24419582450cae 0x1a5201ac1890772 0x197209dc0350a1e 0x19641dc813b038e))) (q (q (w 0x62401a869507a2 0x6b44e0403583d6 0x626207843c8277 0x71e21380350879) (w 0x197a10cc5110cb1 0x19f440b422b8fc6 0x2094247822a848b 0x244376843b06fa)) (q (w 0x196433085cb06a6 0x143c32e87830386 0xcac01a8427048a 0xbdc29d422b8d2a) (w 0xec40d686d90bb2 0x197c24784a90ab2 0xe1411581c70fc6 0x143432e867b0cc6))))) (q (q (q (q (w 0x1964289850f0f06 0xd4c34a80910386 0xd421382450b96 0xcc20e1c6610656) (w 0x1a5410c856f0586 0xd412285cb06a6 0xcac21383030cc2 0x70e34a83730386)) (q (w 0x1cac0e3c6e5102d 0x70c115c0350656 0x8aa10cc3850432 0x8660e18219108e) (w 0xc6c18e88050e0d 0x244195848f10d6 0x132c22b40918e56 0x19640bc82c3039e))) (q (q (w 0x15bc28885670f1a 0x24432f84470656 0xb0432e84e108a2 0x8ae0e1872b108e) (w 0x91628887e30cb1 0x197c32e822b0696 0x138416084510122 0x8ae0e1872b108e)) (q (w 0x24432f82450cb9 0x211c27082c108a2 0x1352122c1c30e56 0x8ac23d82450696) (w 0xc1405e81c30e56 0x8642b680910cbe 0x211c27082c108a2 0x197a048c1c30e56)))) (q (q (q (w 0x24424c84a110da 0x1cac42382c10cba 0x70c195856f0ada 0xcac01a81c3038e) (w 0x2460cd8178806b 0x137205ec99502f1 0x239c29d41c388f2 0xd601a81ea8433)) (q (w 0x7ae31289ff0a7d 0x1942115c0350a7d 0xdfc0ad874510ce 0x42c3a787210c1e) (w 0x7a41a389550042 0x5e44b286590baa 0xc4415e877b074a 0xc741fc887d072a))) (q (q (w 0x15842b1830310b6 0x14b429a84cf1042 0x144c286847908f6 0x42e28885750f06) (w 0xd419f81f703d5 0x2b4c373865a848b 0x16412283448503 0x183c1bf8281029e)) (q (w 0x5d4235850d14ca 0x144c477826b1092 0x135425584290b3e 0x14ec28885750daa) (w 0xc42122c5050216 0x3e61a2887701f2 0x3e404480790419 0x8e41358565048a)))))) (q (q (q (q (q (w 0x144c0ba85050a76 0x12b436a85110aea 0x3e608584d50956 0xd438c808903d5) (w 0x9ae2a28624848b 0x1894140c20502f1 0x1434532853f13fe 0x1b0c2888575095a)) (q (w 0x7aa151c513006a 0xc4400189150e2e 0x3e41518245068a 0x135453284ab0852) (w 0xd42ba810b0daa 0x143c28885130a1a 0xd44b3865a81f3 0xdac1b389630696))) (q (q (w 0x7ae532822a8217 0xdfa085c10b01f1 0x2a5432d42458a22 0xa740fa826a8547) (w 0x6540a782a300b2 0x9ae11c826f0336 0x22a40bc829b117d 0x9ae11c826b04da)) (q (w 0xfe40bc84ad0ac1 0x9bc136824484df 0x8e4036896304d6 0x8641b583670c1e) (w 0x144c1fc8a390aca 0x14ea085c0f90216 0x259a122c47b0f6e 0x9be1a5826b806a)))) (q (q (q (w 0x9bc2e187ad14fd 0x8fc32d836306d6 0xd9c0bc8239053e 0x8fe2af855d048a) (w 0x1a12122c4bd0d01 0x17f432581150a1a 0x2d44b342a38c72 0x8fc150829b0546)) (q (w 0xd9c2898035051e 0x26a11fc34b06d6 0x1fc0428009125e 0x24096881a80ff) (w 0xc0ee409b8622 0x26c002858c83bb 0x1fc31781dd0622 0x18b436884990a22))) (q (q (w 0xd8c3128a3910fa 0x11443bd851306ba 0x18b203fc23f0a1a 0x1fc1b1870109a2) (w 0x1284316407f847e 0x654235874c8137 0x162436881f503ba 0x144c04485111472)) (q (w 0x7120cac3630136 0x65451c88b10a22 0xd8c11f807f0136 0x65651c856480ff) (w 0x76c38b89ff03d5 0x2f20e2c5130a1a 0x14c42b084ad09a2 0x22451c82190472))))) (q (q (q (q (w 0x71451c8780817b 0x1fc0ca80bd0c4a 0x27fc28689c480ff 0x1c5c3128a390f02) (w 0x1fc1fc8195017a 0x3e408580350a26 0xc6c417407f8a1e 0x8044b740bd891e)) (q (w 0x1fe03f865681f3 0xcca085c06d0455 0x150421641958cf2 0x7761b584da838b) (w 0x7ae4d489010fed 0x26210cc47709b9 0x15da11fc05506e2 0xe9406342a3806a))) (q (q (w 0xb0600e82de818f 0x1bb2162c0b30459 0xeea16fca2d14a6 0xcf423643058316) (w 0x158a189c1f509ba 0x1dea195c2970fe6 0xbb416043318376 0x60c10c81f508da)) (q (w 0x130429f421988ee 0xcce26286b48583 0xd4653287331079 0x184430c834f0c39) (w 0xd4e44086ec869f 0x201a0e0c2b70381 0xd8e0e0884908c2 0xdee28d83b30759)))) (q (q (q (w 0xe26410831d10b9 0xd02163c511058d 0x11841b1831d863a 0x70416383890a1e) (w 0x1f143d442c78fca 0x22d428a879286c7 0x26d415543978372 0xe7e287846d09a6)) (q (w 0xe8604489191229 0x25120eac40303a9 0x128438f43af8106 0xd1c17788c08767) (w 0x1ec50d83c5868a 0xf2e1b4843f06d2 0x18cc1eec5bf0c1d 0xf8c3ff43eb8772))) (q (q (w 0xfd2203ca1b06d2 0xfac32c44278226 0x20a446382bf0a3a 0x286c1c383d306d2) (w 0x2a0c08543eb80f2 0x10a4163862a8853 0x28b4375836907d6 0x101c1b483450796)) (q (w 0xf2e553865a858f 0xfae47f81bf0b69 0x101e0b984ad0e7d 0x24b216ac2d508d9) (w 0xf042ed442d840a 0x115e464807e888f 0x18120fec05b03f9 0xef42bb446b8946))))))) (q (q (q (q (q (q (w 0x127e260868e890b 0x132e18681bd092d 0x1bb2266c0d70761 0x67c36a44ed911e) (w 0x103c21f44f59476 0x7cc0c983648a07 0xa7455641938376 0x28ec35b809a83e7)) (q (w 0x42417e87b88137 0x10c04f4505820a 0x27e09181368087 0x562296c1bf12e5) (w 0xe4c29f452f8dee 0x14ce314853e8a63 0x185229ac06d0b99 0x19fa29ccad30796))) (q (q (w 0x1f74527453b8e76 0x270432c45459202 0x14c601a85308aa3 0x125218dc31b1311) (w 0x49447a430b8616 0x124224ac6a112c6 0xc0c2ca45598376 0x157634b864a8ab7)) (q (w 0x15b60a186c102a1 0x15c604487b10dc1 0xed61da88d51055 0x15d643187ab02ad) (w 0x1cc22bdc2bf1411 0x3d44318935037a 0xc03445898112 0x10fc47086ec80d3)))) (q (q (q (w 0x1eba2cac3670dce 0x218c3b7447d88fa 0x13a22dac00312c6 0x197c32e866314ca) (w 0x9a60bb826889d3 0x13722dbca4b10a1 0x99c12c447b88f6 0x283a133c0e7030a)) (q (w 0x5742e545b9877a 0x15f20aec5f70c1e 0x3f41e5457d8652 0x6c60d889128797) (w 0x702199c2af0665 0x12dc36641c185ee 0x62c3800085ef 0x79213dc54904f5))) (q (q (w 0xadc30041e5898a 0x36601a80d88b0f 0x14d21bdc51106f5 0x58c1f7453594da) (w 0xbe15c802e82c7 0x8621f7c0e51331 0x1c1f54219840a 0xcb62b7832c87d7)) (q (w 0x20e2c4bf0389 0x161435840018a46 0x79615781e48a47 0x1962017c377005d) (w 0x75c25842af8b62 0x1616070870e8adf 0x159a2a5c54b0c31 0x18dc17b45bf863e))))) (q (q (q (q (w 0x184c30f861b0c2e 0x17363bb819285ef 0x268a2ecc66b02f1 0x12cc41745cd8b9a) (w 0x184408d86468967 0x180645785608bb7 0x2820d9c1b30035 0x4f435040a18462)) (q (w 0x181606f8a7c8463 0x1912309c6af0d4d 0x183c32b85cb13f6 0x189e0c587648c3b) (w 0x7da317c5170725 0x2564004465193be 0x19ae19488ab0de2 0x10d233cc3670d95))) (q (q (w 0xd9c2e5865b02da 0xf04291866106d6 0x145432e850d0cca 0x19642a789dd0cc6) (w 0x7c07985df06ca 0xc0c1a5800901c2 0xd437983471196 0x554088857100da)) (q (w 0x198a0b6c08902ae 0x2454226817b0ff2 0x11c02287bf0c8a 0x5b401080090e3a) (w 0x5542b885890c66 0x11604481570192 0x17dc4b185b50cd5 0x5ae32d85cb02d6)))) (q (q (q (w 0xe420b6cae30cc1 0x272426b43918a2e 0x1136044877f0e02 0x79e24681e7073d) (w 0x79c0fb84670921 0x118c379844d09a2 0x196a0f3c089123e 0x440ab40b5816a)) (q (w 0x81423d439f81c2 0x11ee2868392889b 0x12360ff820302f1 0x143651b83750a89) (w 0x27a28ac18b03ed 0x1f1c3e1409f816e 0x28720c4c40f0312 0x15163ee87cf0f8a))) (q (q (w 0x19621f2c3e51435 0xf1433e45b58a36 0x1bb41b0862900f6 0x109c30b466b8cde) (w 0x1bb417786e6884f 0x24cc30d467b8cde 0x165433d46038c06 0xeac25083528cfb)) (q (w 0xeaa1a9c67b0cfa 0x109c2ff44ed89da 0x165427644278ae6 0x109c25b860289db) (w 0x247c2bc840f07f2 0x1641a083030c52 0xd4c3768361068e 0x8d21a0c4ed0cde)))))) (q (q (q (q (q (w 0xd8448f83410dd6 0x19bc31486ed0cd6 0x8d6207835309da 0xfd21a0c0030e99) (w 0xd6429f4353822a 0x43411d810686c3 0xfd625687a28477 0x266a213c3590215)) (q (w 0x81451244ed888a 0xd8601a83608af3 0x186c30f86370dd1 0x1aa4532810a8c07) (w 0x18dc28e86c48c6f 0xa6c3548567095a 0x14c603685308c6f 0x146431b851d046a))) (q (q (w 0x8f611e83348c6f 0xcd61ed83e111b9 0x112a1edc2bb08d5 0x160c2a943e18822) (w 0x177c4af865a8897 0x154e551863888d7 0x7dc48a80230681 0x6ac19943418112)) (q (w 0x16452c86448357 0x160e36a86608667 0x108412482470665 0x150c31980cb00da) (w 0xbac04e43338bbe 0x3fc124800d00c2 0xc5c210814b0202 0x1b401a84350aee)))) (q (q (q (w 0x32c21783cb078e 0x19942ef83330c4a 0x1892006c5430c66 0x1fec407409d83d2) (w 0x168c06d88fa8197 0x3fe4ec8a15141a 0x832080c4c70afd 0x42a175ca3b09ea)) (q (w 0x1b2447c43178e6e 0x11bc23885828667 0xf2e2fd8426878f 0x1086250887910d5) (w 0x1314298c5170a61 0x281a2bbc51b0cba 0x14fa2c1c5cb03d6 0xef4129453f8b32))) (q (q (w 0x177c29c841c84a7 0x196c0a1803501ce 0x29e44ed8288883b 0xfe454a81850c8a) (w 0x94088811b0566 0x177c01383f707e2 0xe143ef81630cce 0xc0c01a806d0726)) (q (w 0x1d4331841d0cb6 0x61628e816c82c7 0xd2c1b5836902c6 0x2403a8349068e) (w 0xace48e862482c7 0xfc632e816d098a 0x177c2fb80c1020d 0xfdc1dc80cd0226))))) (q (q (q (q (w 0xe4c1c286c70762 0x33633188190606 0xda432d89ad0d8d 0x196435682bd019a) (w 0x5c01080750cc6 0xfc44e282bf059e 0x1b40b182db0046 0x19640048075006a)) (q (w 0x5c55c860e802f 0x20ca00bc5190012 0xef441b402386d2 0x5ac4d68434819b) (w 0xd2c01a83670cb6 0x183c07884d882c7 0x2a6a0b5c1110236 0x39c133825904c6))) (q (q (w 0x1f6c13f85df042a 0x5ac2ba860f034e 0x19142e5806d0a9e 0x61c1dd808703ea) (w 0x23dc33040e78012 0x153c131c03500da 0xc0c0b1881884cf 0xe14322816b07ee)) (q (w 0x189413385190cc6 0x39e00480e70a9e 0xe4c28e883b0cb9 0xd403686250a32) (w 0x58c04389e482c7 0x196400b80e70012 0x1b428e853e802f 0x5e00b8359006a)))) (q (q (q (w 0x58e00180e7800a 0x1d820b5c03511ed 0x146411742678032 0x9fe3b583ac845f) (w 0x512117c22f04b1 0x20421241458006 0x1b2c02540818006 0x1bc3fd8309009e)) (q (w 0xb3e01a892a8097 0x6421d8c1750f79 0x64600a81970002 0x21c21f8c9e10921) (w 0x107622284f90a7a 0x109621f8a230879 0x12ba28cc9430cfd 0xdbc0c4814100a6))) (q (q (w 0x506207843f0fba 0x6ec1f889f312d9 0xfc646481c68313 0x25f2257c743087d) (w 0x169a175c2eb072a 0x814189453d8f3e 0xd92189c4770306 0x1e8223bc01f0032)) (q (w 0x18dc134453f88ce 0x1243a64575835e 0x11941a340498692 0x11a424b446583ea) (w 0x119426e44698de6 0x19ae3cf892288cb 0x24da33dc06d0299 0x133c23642cd859a)))))))) (q (q (q (q (q (q (q (w 0x1a160c589ea8cfb 0xdb41b38a4d0925 0xdb626b84db08be 0x17da249c2b71089) (w 0x13240c24115822a 0x1a5628b8662830b 0x22121a9c40306a5 0xff438244038a2e)) (q (w 0x17433843fb87f6 0x33c367405d8ba2 0x13bc49c43fd8bca 0x1c4c44640af815e) (w 0x1bb42eb44ef838e 0x196228bc9a9038e 0xd9c1a245d7870a 0xae4178827e8d2f))) (q (q (w 0x220c316427f88fe 0xc7c39c42f189b6 0xd40368810863f 0x1ac62a086a28d53) (w 0x204a114c2290cc5 0x20b433046b5806a 0x83a360c6670cbe 0xb1c0ae420f8816)) (q (w 0x56c25c86570d87 0x204433346cb8d42 0x1b433082df0d96 0xd4350815d02b6) (w 0x81c39b86a88d97 0xe1c19384db058e 0x1b2c1bc8a2d0882 0x56c0ae82df0cce)))) (q (q (q (w 0x23e431246cb8d42 0x1b3e01a89968d9b 0x17ea0cac1950c21 0xe143e646d18a3a) (w 0x116e100845a8dab 0x198a347c0350d1d 0xd440546e58e46 0x88e11186628dcf)) (q (w 0x198a285c4e10a15 0x138422946c98d92 0x13c6278866288a7 0x8b2279c4f30cc5) (w 0xd421a422d89c2 0x13fe27f8662886b 0x14aa294c0350a51 0xd4293452b806a))) (q (q (w 0x155601a85548a4f 0x1482218c0350861 0x1384228452189c2 0x1ba6270878688a3) (w 0x1e5a378c8310cc5 0xd43b446f389c2 0x1bde27088b48deb 0x25d2126c4e10499)) (q (w 0xc94331470189c2 0x1c1601a87ec864b 0x198a383c4e112f9 0x13844bd44fd89fa) (w 0x1c4e27088d28e1f 0x16aa2fcc0350bf1 0x138414245ab806a 0x28e01a80a2850b))))) (q (q (q (q (w 0x227a38bc7b30cc5 0x6a4331471989c2 0x71601a81c48353 0xfaa1a7c4e1069d) (w 0xd424243eb89c2 0xe4e2708392890b 0x2212274c4e109d1 0x1384532471f89c2)) (q (w 0x9a627082688e47 0x127a1a8c4e106a1 0xf84331449f806a 0x14ce01a853287c3) (w 0x198a175c4e105d5 0xd416043338666 0xb0627082c4806b 0x11a2162c4e10ae9))) (q (q (w 0x13841fe446989c2 0x1386280866287fb 0x54c03c811d0169 0x1004343450182ae) (w 0x15d61d5822a8803 0x1c72331c66f0455 0xebc0044725875e 0x1f41cb43af8f4a)) (q (w 0x1c941d7834d0e2a 0x244c38626869b 0x1f40de8914872f 0x16ac32b43af8006) (w 0x189e2fd868e8b57 0x191e32384bf0c9d 0x141a327c6b50c69 0x12ae2b385650956)))) (q (q (q (w 0x1892283ca0b0455 0x193c31e45658982 0x24a4097813c8c7b 0x193e1fc82a2825f) (w 0x13a6319821709d1 0x1a521d4c3a913e9 0xfa238ac3b70e02 0x127431d43e98816)) (q (w 0x155624c8554893b 0x18c2202c4051395 0x1f8424747258dce 0x53401c89dc8e53) (w 0xb941fd858b0232 0x34406a88370546 0xe9428240399382 0x8e413840d18576))) (q (q (w 0x46610381c281ab 0x23ac0a6c94b0879 0xf8c48041c3946e 0x159a11cc425029a) (w 0xaee14e85030646 0x18921f1c4e7080d 0x17e0fc820100be 0x1fa212c3771159)) (q (w 0xeac26b83290a6e 0x8ac396864689af 0x4c018820903ba 0xe4c32c8109021e) (w 0x90c0bb827100da 0x6b4123401382e6 0x90c32c80130c8a 0x1a2c50580a28027)))))) (q (q (q (q (q (w 0x18942b5813710ee 0x8040e781d1016a 0x12b444188810412 0xa8435f40318572) (w 0xae42858030848f 0x1b425681770026 0x91c3794013838e 0xc615c84ad0e0e)) (q (w 0x2d41b8820909b5 0x5dc28582bd134e 0x7742834247895a 0x2d43508a0d0c4a) (w 0x15ac2e089a7039e 0xc412383a5074e 0x1b41c984ad0026 0x141c3124013838e))) (q (q (w 0x1b41c985c1141a 0x91e256820903ba 0x91c1fc893b0ab9 0x8240ee84db0696) (w 0x269c05a86a10cca 0x13dc0e38659095a 0x4e0e380310026 0x1c1a018c2a10e0d)) (q (w 0xaf417d84df039e 0x12b41f3839d07d2 0x5dc00986e90c02 0x5dc14d870e8027) (w 0xae61678656848f 0x71c31280b503ba 0x10c22f88c903e2 0x25e420384910636)))) (q (q (q (w 0x73c0e58747072a 0xe4c00987070542 0x4e256824700da 0x173c02f84e70cfd) (w 0xe020e3c529077a 0xaf43b5822b0f46 0x71c32b856309fe 0x12b42b184f70cb2)) (q (w 0x804312806d0026 0x2a6c0f9854f0cca 0x159c209817302ee 0x258c00983e3095a) (w 0x8241f141c7816a 0xaf20e3c013038e 0xeac1b041f18816 0x7c444783f511c2))) (q (q (w 0x1b40e387510882 0x12b42b3856309fe 0x73c1f141c78026 0x4e00981c703e3) (w 0x4341cd839f07dd 0x267c07286af0212 0x24c41b8837708d6 0x12b405a86a103ba)) (q (w 0x5dc13881cf0542 0x71e12184ef02e6 0x71c0f9c7070d29 0x2343bc40138026) (w 0x1994312893b0cba 0x7e410482010b96 0x159c17884e707f2 0x196428b865b0e0e))))) (q (q (q (q (w 0x4c256826103e6 0x24c454a8982811b 0x12b428b86650cb6 0x196400982610542) (w 0xae2009c08d038e 0x283418b408d80da 0xa8425680b503ba 0x4c23d81cb039e)) (q (w 0x72e4b58a2a838f 0xa840e581c70d41 0xe4c08541c78026 0x11cc1d584fd03e7) (w 0x2d4104809b03ba 0xae62568013038e 0x23b2167c4790849 0xb3e25682cf10fa))) (q (q (w 0x24178c5a30c49 0x4f408f849f05f7 0x256c3ba413d9252 0x13ac28d85d6862f) (w 0x13dc18b805f0cba 0x21f41ef807f0ac6 0x177c2e583930826 0x1924322821715b2)) (q (w 0x13f415c82cf12c6 0x17e00984ad038e 0x13a409e81d108e5 0x15ac45084f70cbe) (w 0x2b6432285df00be 0x12b427e83930486 0xae416789630c92 0x72c32d8013038e)))) (q (q (q (w 0x12b451f40138026 0x10842ba405f8542 0x12b427e839308a2 0x143c03f83290542) (w 0xff209ec8ed00da 0xf541ef86590546 0xfe4209813d0772 0x12b427e805f11da)) (q (w 0xc402fc2a10026 0x4f64ff84268063 0x17e02f86bd0c4a 0x17e02f803109cd) (w 0x71e32d85ab0b95 0x11bc1c082110cb9 0x1b940e3876b09aa 0x2a6c312877b088a))) (q (q (w 0x17c04d82090402 0xf84009817302ee 0xc42b3840f07f2 0x181a009c4ad0542) (w 0xc613580cd0802 0x17e0b981af0035 0xa6c4ff80f90c49 0x2b22066c64d0e1a)) (q (w 0x189410087a100be 0x90c0f980cd098a 0x22e403f40cd88a2 0x24f43d084d709b6) (w 0x130c26286250402 0x1fe228865d095a 0x1fe03f86e70199 0x9d2066c50f0e0d))))))) (q (q (q (q (q (q (w 0x4c066828f022a 0x143c123864500fe 0xf8c03fc4ad00fe 0x1f02066c07f108e) (w 0x1afc27e832109ce 0x158c1d1841700fe 0x12b406681cf0ace 0x8d411540138026)) (q (w 0x153c00980cd80da 0x3e613b807f09ce 0x12b407c81f10acd 0x191207cc07f108e) (w 0xf1c29341c794d6 0x158c27b865d06c2 0x1e8c11a86450536 0x1b407c81c70dda))) (q (q (w 0x4c25686f10ea2 0x1b6413041d180fe 0x1d440e386ed03a2 0x1fc42380f90de2) (w 0x211c33284ad0026 0xd54218401380fe 0x19641dc8a5480ff 0x138430289bb14fa)) (q (w 0x3e614f802d148a 0x71e32b86b50cbd 0x21f403680f90942 0x137207cc53912c6) (w 0x4dc2c6827f011e 0x238411d86d30152 0x157c1888179137e 0x1c00284a1095a)))) (q (q (q (w 0x184c05b8411133e 0x21f42f18413005a 0x8242c082fe811f 0x291c0ee84d512b6) (w 0x267c43e85e3011e 0x14e405b841112c6 0x14c04c408f81f2 0x82c53740a98412)) (q (w 0xb404780a902f2 0x258c29c887d133e 0xf2a047c6a10822 0x25c026800900ea) (w 0x23c52486b70a9a 0x258c29c802d0d42 0x221c47081c680eb 0x5f432e40f980da))) (q (q (w 0x8407d824905a2 0x291406484cf0602 0x43c083863304b6 0x5e405f80f914a2) (w 0x1d4103820b0c4a 0xb4054808f00da 0x267c35089630a72 0x104c2088963057a)) (q (w 0x1a3a03ac60f0d42 0x264c1d4408f8976 0x3e603686ce8153 0xe1400740fb8726) (w 0x28e33680a2801f 0x27020e3c4811381 0x4042f641d1819e 0x18ca080c5e10bde))))) (q (q (q (q (w 0x1cb2080c10103a2 0x4a437b41dd89f2 0x5e40c586ba83e3 0x20c28a4209800a) (w 0x91e34280088423 0x49c49781ed0a5d 0x7c40048a6704c3 0xa86481817884eb)) (q (w 0x9d215cc009024e 0x9d628e81830316 0x3ee32b80fb0cc1 0x6ec49789f1040a) (w 0xd9410880090112 0x14740f887110376 0xa0433642cf84ea 0xa24110800885ff))) (q (q (w 0x8640514301852e 0xc04044845302f2 0x7c403680830e36 0xbfc08540a38a3a) (w 0x7d41678723052e 0xa0438942ff84ea 0x158c010867c8503 0x56414482370602)) (q (w 0x4441a8430188a6 0xa22180c301062f 0xc041288237062e 0x7d40f882ff0502) (w 0x9d428782cf0146 0xaaa11bc51d0cb2 0xb6c23684d3033e 0x15ec3a5419f929a)))) (q (q (q (w 0x94609381590192 0x7d411b819f0fea 0xb3c22980a303ee 0x19640f8850f04ea) (w 0x942051c6250a3a 0x67a11bc1f10112 0x8dc004821d0316 0x14740f8850f08a6)) (q (w 0x119c0f38188833f 0x6ec1b282110742 0x19640cf851d0112 0x79e25a822a833f) (w 0x1c7414680ad0e3d 0x150a056c0830a3a 0x9cc23785270e16 0x261c33386c109f2))) (q (q (w 0x1474287866500da 0x28c05681bb03d2 0x1f404182b8815b 0x199a0c1c1ed0306) (w 0x60c05641e383c6 0x60e1088008815b 0x55409381290506 0x7c6391810a83d3)) (q (w 0xd9429682610305 0x16ec0f881838376 0x8640bc41838306 0x7a40c1421d8cda) (w 0x28e05180ad033e 0x1ed433340ad8c4a 0x1bc1af83428307 0x7a6122867e833f)))))) (q (q (q (q (q (w 0x1a8a115c4410a71 0x60c3224237958e 0x173c539826a8307 0x9461888348848b) (w 0xc2401e800b0579 0x2e1af806f033e 0x40201ec3ff0895 0x1a5432c406f80da)) (q (w 0x67e107843a8203 0xaec21f81eb06f9 0x103c3e382df0dd6 0x9d614a8a1284c3) (w 0xa82140c3510cb1 0xa860dd81930f4e 0x6ca05dc38b0175 0xdc05041b382e6))) (q (q (w 0x16c442a824b0562 0x172c0b0860e8557 0xef43a041618bbe 0xaee28d849a8573) (w 0x1f7c26486c50836 0x20b454642cf80da 0x1a62167c06d059e 0x1b454182cf03ce)) (q (w 0x2a0c0f3869a859f 0x14ca0f3c06d059e 0x35c2da42cf83b6 0x53c2c9814a85ff) (w 0xc2606b89c08603 0x42a18bc06d0d69 0x444150431b8756 0xd0e42a85b100b2)))) (q (q (q (w 0x24ca1a8c35f1165 0x684084435580da 0x68605b83d30d4e 0x6de14c81b70e31) (w 0x1b321afc4c50215 0x1c121b0c57d098e 0x1b14085437180da 0xdf6036866286ef)) (q (w 0xeda1cac4e70c51 0xf4c37183ef05e6 0xe6e036876285e7 0xe763e7840b087d) (w 0x7820a5c06d0295 0x1b40ef41e180da 0x53e036814e83bf 0x9220a8c06d02a1))) (q (q (w 0x1b4125424980da 0xe7e036857e8497 0x20b21d0c06d083d 0x1b440043a380da) (w 0xe9e0368522874b 0x1bea1d4c06d0bf1 0x1b445f43c780da 0x71603681c487ab)) (q (w 0xd20b5c06d02d5 0x1b4360403580da 0xf8e036875687c3 0xe21f4c06d0c79) (w 0x1b4155403980da 0xb3e03682ce8557 0xe3a036c06d0601 0x12f408543018722))))) (q (q (q (q (w 0xcd62888334871f 0x6da1c8c4b70215 0x14fc22d41b782ee 0x87610e83aa87df) (w 0x572051c34d0145 0xdda1fac9630b06 0x11ec08543fd9406 0x101e263810a8803)) (q (w 0x17aa205c7cb087d 0x1cc48e441193de 0x105e2fd81f28827 0x106e154851d010e) (w 0x2460fa8091045d 0xb7401280270eb1 0xed2117c4b3056e 0xec4011c22f0046))) (q (q (w 0x1400183990122 0x1e14289851d03ea 0x61c20d83650a3e 0x8bc06685d8845f) (w 0x5d412c82a90726 0x1400183990122 0x61c20d83650a3a 0x8c066823c845f)) (q (w 0x147c3c282a90726 0xec428e822f04ca 0xc1cc809103ea 0x140c3841b06ca) (w 0xd9c26880bc8047 0xbf417780248123 0x114404884411432 0x144c28f81f50a3a)))) (q (q (q (w 0x61c20d80230552 0x1e6424587c0804b 0x57430e40bd8d2e 0x104c01281eb02ae) (w 0x7d42288091017a 0xd94154851d0a26 0x106c0c381f70046 0xc00b86d08047)) (q (w 0x8c07b81f3000a 0x16c42da40238552 0x2464d28008804b 0x17ec3f388fd02a9) (w 0x2f656c80770652 0x17da066c2070cc1 0x5a425c80cd017a 0xe5c2cc40bd95b2))) (q (q (w 0x1142b886fd04ba 0x2b6405e895f0cae 0x3360228656817b 0x3f421780bd0a71) (w 0x3de07e8538817b 0x7644a686b90011 0x197c32e807906d6 0x3f439b846b0cc2)) (q (w 0x189426284bb0aca 0x1b6c21780bd01ee 0x197a05ec42f01fa 0x12d425c8625019a) (w 0x19aa066c6610976 0x140400440f78dfa 0x61e2d185a682d3 0x2d44b187371126))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c3d68168845f 0x1cda0b4c963045e 0x36c00486fd1126 0x258c05a816901c2) (w 0x5a605e842f0bbe 0x5a406680ff0e6d 0x277207fc0bd0bbe 0x20e408884e70ae6)) (q (w 0x177c0ec800901b6 0xd14181894d017a 0x1ff416b865900f2 0x3fc0b480cd06d6) (w 0x9b41ef810e817b 0x43e219810a81ff 0x21020b4c4c503e5 0x85c3c441d98986))) (q (q (w 0xa7c43e84aa845f 0x45e08b814a847b 0x258a12ec11b0c89 0x9c11d426583fe) (w 0x1c0c332426d81d2 0xb763aa800885af 0x31217eca6d0215 0x2972062c3c9131e)) (q (w 0x19b408543978a36 0xf7e2c785ae8733 0xa61eb80e90051 0x168c209c5770c49) (w 0x10f438081528837 0x1ca220fc0f3076e 0x1f141e788c1064e 0x69c0018924864f)))) (q (q (q (w 0xc9c44686a503c2 0x107c0f886db00b2 0x21436d862514ba 0x106c0388083003a) (w 0x17da00ec51b08a2 0x55a0b3c5cb02ce 0x7634a80f3003a 0xaf40bc82d30345)) (q (w 0x9c2079c05500a6 0x264288819b0a3e 0x3a4013826d021a 0x68c22089628347) (w 0x68e00e822b003a 0xa20f0c01d0455 0xa62218901026a 0x43408380c101e5))) (q (q (w 0xa44b1802704da 0x740d181e101d2 0xa422086a08053 0x1de43194029803a) (w 0x189428d851f0cba 0x26402c807303f2 0x258c01380550126 0x741e986af0d42)) (q (w 0x15140b040298052 0xa429c80f382b6 0x240421e4029803a 0x5844b1815d07a6) (w 0x4d601482f9003a 0x68e29c854502b5 0x4d600e8135004e 0x3ca0f0c3930731))))) (q (q (q (q (w 0xc041e1422b803a 0x14060843d1202 0x8ac1e980e9020e 0x31c21e42d3826a) (w 0xf4c11d810705a6 0x4d4002822b01d2 0x66c2718412818f 0x9b428f851104e2)) (q (w 0x14e409a80e9021a 0x3a600e80c712c6 0x199c0f387730b51 0x1f842b0865d091e) (w 0xf9c1dc851b0d2a 0xc8c35983d90cca 0xf344cf86610d5e 0x31c4b1853901d2))) (q (q (w 0x1a52083c01d0052 0xf6408382410a16 0x31c29c80e9079a 0x146c32e4107803a) (w 0x199c2a083a7026b 0xc8c1ec86650ace 0x258c1e6899f0cc2 0xa435783e7020e)) (q (w 0x74063853901d2 0x1894263868e803b 0x195c07289d90c8a 0x55c23580b500f2) (w 0x2a4014c46b01ca 0x2540ce80328153 0x7400440338126 0x2aac074c993018f)))) (q (q (q (w 0xa405486db01ca 0x2a60b385de8053 0xf4c08f80510189 0x10344c984430012) (w 0xf4c0544051803a 0x1f3a083c441018b 0x104a028c10700a2 0xbca074c0e91126)) (q (w 0x2c405283b7067a 0x1b7c0a9803f025a 0x3a406280a901ca 0xfe014801d00a2) (w 0x17dc33289cb0ccd 0x10fc1fc898f0c8a 0x110434a83d1073a 0x3bc1c5899880a3))) (q (q (w 0xda400e836f0012 0xf241b740a586ea 0xfc0148051014a 0x285428d897e80a3) (w 0x29628f806b13b2 0x14405282fd0c49 0x296014803f06f2 0xf3c3e2804f0065)) (q (w 0x1ac00e87ef0882 0xcc1b480a48067 0xa6014803f00a2 0x37c35381a1135d) (w 0x4d2019c3d3003a 0xfe29886570986 0x13e32e83910cc1 0xa44b1836b0a36)))))) (q (q (q (q (q (w 0x8e40ae4051807e 0xfc028836902c2 0x1fbc4b1403f8052 0xfc220405182c2) (w 0x2a61278624814b 0x11fa062c07b0c49 0x81c03d84dd136a 0x12dc26286610c4a)) (q (w 0x197401f80510216 0x184c00440e58052 0x39415b802d1316 0x14400e80a50d42) (w 0x2572052c029007e 0x79422e81a7088a 0x1ab44638059057e 0xf8a072c17d098a))) (q (q (w 0x39432f81ab150e 0x131428f863302fa 0x15432e86450c4a 0x1441eb83cd057a) (w 0x2941e986a1007e 0x208c33040e58052 0x5e414f86950cce 0xac1038265025e)) (q (w 0x1ec0498095078a 0x19741dc804b01ca 0xf3415e80550cca 0x1a8401f805107ae) (w 0x68c01480a507a6 0x105c01f802900a2 0x1643bc86248053 0x26404981f9091a)))) (q (q (q (w 0xfe02680bf0206 0xa628880290d29 0x1892025c8bb0c49 0x81c3124051891a) (w 0x2640cd810c812b 0x146c01440998056 0xa5409b40298c5e 0x6d414540a5817e)) (q (w 0xa6404f8009024a 0x14e4014801d00a6 0xa2029c9630d42 0x82c11f409f8516) (w 0x195c1b0839e81cb 0x19841d1865f06a2 0x199428f822d01ca 0x1a541e683d90d5e))) (q (q (w 0x5e40158125000e 0x199c4b1853900a6 0x3a63508029053a 0xe8c32f85550615) (w 0x144433240ef89f2 0x394330869501de 0x14c0bc85390056 0x228a072c6a112c6)) (q (w 0x39433340eb81d6 0xb5a072c6950726 0xac24a80ff07f2 0x2a077c9630a72) (w 0xfc32e400b8596 0x18cc17682d10132 0x3ac07780c1057a 0xa7407480e50cce))))) (q (q (q (q (w 0x14c0bc809f051e 0x49405289630d2a 0xfe01485390d42 0xfc01783610215) (w 0x30415e800b0cae 0x3ac11680e501de 0xa74333839301d2 0x1a544b1809f051e)) (q (w 0x4940528179000e 0x14c01485390d42 0x77c0be81348017 0x14e417a80eb0c66) (w 0x199a017c4c112c6 0xc84118829d0746 0x1984060802f057a 0x7e4105819b128e))) (q (q (w 0xec312865f0126 0x69c0dc81bf0082 0x2940bc802b0016 0x1a8429c8029024a) (w 0x25c2005c05312c6 0x5e401586050336 0x37c05b80a50272 0x7400580090246)) (q (w 0x258c35085390052 0x88405d400b80a6 0x1f6401582bd02f2 0x184c09180df016e) (w 0x13402a80090d5e 0x1a844b180530016 0x2e014801d0a72 0x286c21e82e10e29)))) (q (q (q (w 0xa400e851b0ea6 0x2e411d8109005a 0xf4c00e800901be 0x3441b7402d8016) (w 0x1104138800901be 0x7428f8511087a 0xb6016800b07a6 0x2406f8a8506dd)) (q (w 0xac00e843d0882 0xae00583d3005a 0x57400480330881 0x2c00e83d30056) (w 0x3ca00ec00b01e6 0x2a015c00b01fa 0x1892016c6cb0a8a 0xbe0d381b90a6a))) (q (q (w 0xbc34a851f0e3d 0x4943078583000e 0x74005802d02ba 0xb40ae814d0052) (w 0x2c01585df07a6 0x1c3d280c6800f 0x3d4201400b8052 0x4a40aa81530082)) (q (w 0xa400387a50016 0x2e50581f2800f 0x111a00ec4f90b71 0x8043124029857e) (w 0xb60d786248057 0x1892017c7a70c49 0xd0c31240338326 0xfe24e86348077))))))) (q (q (q (q (q (q (w 0x3632d800d0c1d 0x42a026c54f0215 0x1cbc0854053937a 0x24e150862480ab) (w 0x1a8c04cc1c50ce1 0x1b1a04fc6990c3e 0x235c32540398072 0x3c2d683fa814b)) (q (w 0xa8c21a86c705ca 0x2de3548688801f 0xfa05cc5410741 0x1134312403f83a2) (w 0x3062e380a48177 0x31e32c80d70aa1 0x86a068c12304e9 0x12f434c40df8b8e))) (q (q (w 0xdc434c40e58d22 0x80402f40e98d22 0x3ae1d3866480bf 0x18ea077c2270cb1) (w 0x192a079c63f096e 0x7fc0d940df81be 0x16448e805c81eb 0x9340ba820c80bb)) (q (w 0x1c1c04d898d10fe 0x7cc27340ff8942 0x5e41fc878c8207 0x4c19684a10af2) (w 0xca4319865b0b76 0x46c26386250ae6 0x41e081851d0c8a 0x196c33383ff0659)))) (q (q (q (w 0x15cc322811b020e 0xcbc0a841078206 0x147431980d707ee 0x196432283850236) (w 0x40c2b98107000e 0x42614283f0820f 0x40e08184bf0cbe 0x4362ef81eb0bed)) (q (w 0x199c08fc22f0526 0x191408186650c66 0x40e27381070a3a 0x23243d186ed0875) (w 0x18d2083c28506ce 0x40c0a185db004a 0x31e1de80c6825b 0x146c319865b0cca))) (q (q (w 0x128428d8659020e 0x154a083c51d025a 0x94c4ea412f877a 0xc2431c82ad00b2) (w 0xe1408d8143025e 0xc24319411b8cca 0x46c1b3819f0772 0x41c322851b0cb2)) (q (w 0x41e1c9851d025a 0x17742fa81eb0181 0xe1437a80d710e6 0x195427c851b0cb2) (w 0x147408386530c62 0x146c1ad86588183 0x30628e80c1020f 0x212208dc8cd0cb1))))) (q (q (q (q (w 0x304273412d863a 0xd1402c81508183 0xe4c12e89dd0606 0xfd4081865706d6) (w 0x147431980d70286 0x139c06080070cb2 0x40e1c284cc8183 0x3e61c980f90cad)) (q (w 0x41e322851d020d 0x304330818503e5 0x1964346865a825f 0x7743334135800e) (w 0x4d44d081610dd6 0x23c4ee86250606 0x3e4097863301ae 0x198408380070cb2))) (q (q (w 0xe4c12e86450cca 0x23e27380c10286 0x174a060c40f124d 0x53a07cc673074a) (w 0x249c0b040d381a6 0xe4c18d41078472 0x4d636281f0825f 0x4de2ff81eb0bcd)) (q (w 0x12842b383f90b65 0x9f209cc6d70606 0x69c09c828f04ba 0x2a6432284510ef6) (w 0x2a641c74139811e 0x2a6408541518cba 0x23c0a8865e82cf 0x197209cc6670272)))) (q (q (q (w 0x13a0a8c65f071e 0x4e60478a990272 0xa8c18c82e90569 0xa441c1803d04d6) (w 0x18cc10b827b07e6 0xffc53d86590a3e 0x12f427c8a990c8a 0x4e412e865d096e)) (q (w 0x61604781670cca 0x1a5c181848907ed 0x97454c867b00b2 0x5b42fd81850cb6) (w 0x18ca0c9c167011e 0x19943228193023e 0x5b40c2865b0272 0x19fa08fc167011e))) (q (q (w 0x47c34a4137826e 0x5160a286248273 0x1a5a039c0730c49 0x6161b3884b1006) (w 0x46a0c9c5fb0215 0x47c15486330272 0xb1c1fa411f8c8a 0x64432d41398286)) (q (w 0x81c48e84af012e 0xfd41b5862500f6 0x1340b685fb098a 0x23c08f86650cba) (w 0x194069404d8286 0x271c0e4809a80cb 0x17f204bc5d50ef6 0x197a04dc6890526)))))) (q (q (q (q (q (w 0x246c48a40d38aca 0x1ec232411f8692 0x284124407b86d6 0xdc0be80630496) (w 0x1e5201bc14b029e 0x1b8404485710122 0x15c41d780088123 0x50e1c9837c8143)) (q (w 0x18920b6c3710c2d 0x193c43a41918f76 0x28042f7419b877a 0x68655e8a2e833f) (w 0x68e446898f0b35 0x18920bfc17f0c49 0x6ec31241ab837a 0x21e0438624835f))) (q (q (w 0x18920c5c18b0c49 0x20c31241818302 0x22e0ed808a8107 0x18920d9c1ef0c49) (w 0x81431241b583ea 0x6f60fb86248377 0x18920dcc1b90c49 0x1dc312407d80fa)) (q (w 0x6fe0f6862480ef 0x1892044c0890c49 0x76c31541c98406 0x7763c7862483a3) (w 0x18920efc7bf0c49 0x242431241e78f22 0x7be231862483db 0x18920fac9150c49)))) (q (q (q (w 0x1bdc31241f78e96 0x7fe496862483f3 0x1892100c2730c49 0x21a431242038aae) (w 0x81e1528624840b 0x1892105c9a30c49 0xd94312420d8f42 0x89e39086248437)) (q (w 0x1892115c90d0c49 0x27f4312422f923e 0x8ee37786248463 0x189211fc3bb0c49) (w 0x2b34312424994c2 0x93e1ab8624849b 0x63a04bc1db012d 0x24d4312418f83b6))) (q (q (w 0x97627d862484a7 0x1892132c7e70c49 0x954312426d917a 0x9c6461862484ab) (w 0x1892139c90f0c49 0x156431241b18362 0x9ee198862484eb 0x189210cc2190c49)) (q (w 0x6c312427d8996 0xa461d986248037 0x1892150c42d0c49 0x1dfc31242a5860a) (w 0xad62c28624855b 0x189215bc5890c49 0x194431242bd8b9a 0x1160228624858f))))) (q (q (q (q (w 0x1892168c4e30c49 0xfbc31242d38626 0xb860ed82ea85af 0x1892172c3410c49) (w 0x20431242e98666 0xbae44986248103 0x18920c4c1890c49 0x11dc31242ed94ae)) (q (w 0xb16162862485e7 0x189217ac4690c49 0x1fd431242f988b6 0x87610e862485fb) (w 0x189202fc05f0c49 0x4643124247848e 0xc061d786248233 0x1892104c2090c49))) (q (q (w 0xd3431242118422 0x28e0518624860b 0x1892185c9870c49 0x76c4eb40dd81ba) (w 0xc660ed83948627 0x18920c3c1870c49 0x8c312431d89ca 0x3de07b86248047)) (q (w 0x34a190c5790c49 0x1ec31240d383b6 0x3fe0ed80fe80f7 0x189202ec05d0c49) (w 0x28431240918122 0x47e08f86248143 0x196207ac0f50c49 0x164422c41db800e)))) (q (q (q (w 0xbec2e143238b3a 0x26e04d868685f7 0x1c92193c4810751 0x13430740f381e6) (w 0x191454c8626865b 0x1a542428658865f 0xcce38480b48663 0x61e178879d030d)) (q (w 0x68c0f581ad0cb1 0xd0602285fa867b 0xd0e1b380890815 0xd0619683410215) (w 0x10fc41985870831 0xe041a0434986ce 0x19721a0c54f0216 0xd4c303434d86be))) (q (q (w 0xd4e23d804e86a3 0x10041a043578682 0x185c25b861a86b7 0xd9651a810686c3) (w 0xda619484a708ad 0xd74183824d09b5 0x14441a0424d8946 0xd2c2a3882086df)) (q (w 0x15c120813e86e3 0x11e408c84150466 0x2ec0bc8371017e 0x52c088826b0696) (w 0xffc1dc83bf07aa 0x1954325820d014a 0xd5c126845106d2 0x193426282530682)))))))) (q (q (q (q (q (q (q (w 0xdbc32c80d706b6 0x10dc24b40578c1a 0x15c08d860e8177 0x9bc117405786de) (w 0x1e7208cc74f05c6 0x3dc08c8227056a 0xefc06780a48233 0x29632586590bba)) (q (w 0x256c355848b0175 0xe141ff80a50232 0xc04044864b0caa 0xd5c228836900ae) (w 0x90c1a085110cb2 0x3dc3118608814b 0x33e3448385033e 0x3de2fb80f70c15))) (q (q (w 0x85c067865b102a 0x90c2888659014a 0xd04228836900ae 0x211c1ad838106ae) (w 0x1144b140578682 0x1ee04a807a808b 0x5a432e4045808a 0x90c1ab8057008a)) (q (w 0x28ca022c341108e 0xd5c022824d06ce 0x13140d040578682 0x70c0c186450216) (w 0x15c23d845106d2 0x211c1a08357008a 0x11ec0c940458682 0x3a022c0450682)))) (q (q (q (w 0x3e332865b077a 0x183a02bc2eb030d 0x27ba052c045011e 0x1b9a067c5df035a) (w 0x3360528645019a 0x11c0d582f503bd 0x263427b85b8808f 0x146c0bc8659053e)) (q (w 0x196208cc0130642 0x46428d8667003a 0x7402b8542803b 0x196200ec6650486) (w 0xc8428d81790336 0x199a009c0450026 0x742fb8013080a 0x33402286650cb6))) (q (q (w 0x42a009c0a50c8a 0x19142a4865b017a 0x4e05280450026 0x1964332833d066d) (w 0x7612181eb0346 0x199a052c243019d 0x7408485f70526 0x33e06680130c8a)) (q (w 0x181c08488150d45 0x191410b801d019e 0x25a009c013019a 0x196415c864509da) (w 0x334009865b0a36 0x29200ec0450cca 0x43204bc6650dd6 0x199c27c82930dea))))) (q (q (q (q (w 0x146c32c8097014b 0x199400e81670e6a 0x33400980450c8a 0x183c05e865a803b) (w 0x23c00e86450dce 0x2940ed408f808a 0xfe43cd40978212 0xd9c36e843f0772)) (q (w 0x59c26380970ce2 0x740ed808f0c8a 0x112009c013019a 0x114287801309ce) (w 0x760b686188027 0x1b6a022c01300a9 0x15603b830b0666 0x23e33084b50cbd))) (q (q (w 0x42a04bc013008a 0x3ac30b40a583a2 0xbac04840bd8c36 0x146c07785f6819b) (w 0x4ec32c405780ae 0x166415d80570a36 0x1994322824302ce 0x196c009804d0c1e)) (q (w 0x33e273815080af 0x15e009872f00ae 0x1bac08a84ef0501 0xa432c40eb83d6) (w 0x16ec28d8367045e 0x3ac2ef81670b32 0x199432280970026 0x33c02b804d0c1e)))) (q (q (q (w 0x197c01a80130e5e 0x1004014c0130e5e 0xd40098598806b 0xd42878028806b) (w 0x4c2cc80448053 0xde404a84ae806b 0x33e0f5815c80af 0x146c20280f70cb1)) (q (w 0x1994307865b0982 0x191432f85bb0cce 0xd401480130486 0xd2075c04d008a) (w 0x1832075c0eb09ce 0x11400986470686 0x3be04b80eb009a 0x33434b855b0bed))) (q (q (w 0x4c2dd86670112 0xcb40228029012e 0x11406980eb01de 0x4e01a850f0026) (w 0x13430683610dcd 0xadc04481568053 0x1160098633006b 0x18ca014c3fd0052)) (q (w 0xa404bc0130552 0x33600986328053 0xa601480eb8a3a 0xa4289801301e5) (w 0xe1413c89dc81df 0xa4077884681e7 0x165a014c0290a1e 0x1a6003809100d2)))))) (q (q (q (q (q (w 0x1d32048c43306ed 0x144c19640ef91a2 0x11602280f7819a 0x7a429d80f30d01) (w 0x163418180d90c96 0x147c0a284330cb2 0x6f2084c08901e7 0xc4433c80cb04ae)) (q (w 0x4241b386970926 0x2240668029008a 0xd44351404581ee 0x474181809b0002) (w 0x11c04480090b1a 0x3dc06f82b7044e 0x39c0668433008a 0x3dc15b8227008e))) (q (q (w 0x11e066851f019a 0x8bc28f89570881 0xa402383670046 0x3ca023c0f7019a) (w 0xa40228047030a 0x144c07b8089019a 0x147406682a9019a 0xd43074029819a)) (q (w 0xd4034860e806b 0x13400980290c66 0x144c00986330a3a 0x18ea014c0130c66) (w 0xd6014801306be 0x4e01a80131551 0x4c219834d0051 0xc28f80168027)))) (q (q (q (w 0xd7c30b4017800a 0x4e07580128053 0xd619483db08ad 0xc72022c8c50689) (w 0x4c197404781e2 0x13652e81f28027 0x4e04b80eb0025 0x87c009406984ee)) (q (w 0x26e1108012812f 0x4a065c2230025 0xa5400940cd852e 0x39e0d7801281bf) (w 0x4a075c6c90025 0x49400940f38252 0x426090801281ef 0x4a086c1270025))) (q (q (w 0xa1c00941158246 0x46e14580128233 0x4a08ec2890025 0xa340094121853a) (w 0xb601680128247 0x4a092c1b90025 0xa6c0094127844a 0x4ee14c80128253)) (q (w 0x4a09fc2830025 0x1fcc00941458e16 0x5a6114801282cf 0x4a0b6c92f0025) (w 0x1a440e418383f2 0x66e38e8012830f 0x4a0cfc2010025 0x86c00941a18416))))) (q (q (q (q (w 0xbe01780128347 0x4a0d5c7a50025 0x276c00941af8b3e 0x6f64fc80128373) (w 0x4a0e1c2310025 0x27c400941d18476 0x7e6124801283bf 0x4a100c25f0025)) (q (w 0x63c009420b8b42 0x83612e8012831f 0x4a0afc15f0025 0xa9c00942179112) (w 0x87e12a80128437 0x4a110c5c90025 0x1c6400942238e2e 0x8a61388012844b))) (q (q (w 0x4a117c2730025 0xcac00942318d9a 0x8ee13a80128467 0x4a120c27b0025) (w 0xcc00942438522 0x9261f580128067 0x4a126c70d0025 0x1c7c0094253855a)) (q (w 0x95e134801284ab 0x4a12ec6370025 0x2194009425f857a 0x9ae174801284d3) (w 0x4a040c0810025 0xbcc00941898312 0x9c6162801284df 0x4a139c9030025)))) (q (q (q (w 0xbf400942758c92 0x17e02f801284ef 0x4a123c2470025 0x28c0094279860a) (w 0x9ee37f80128147 0x4a056c0ad0025 0x98400942839582 0x346068801284c3)) (q (w 0x4a06ec0dd0025 0x1a415540938126 0xee01d8012850f 0xda009c1b70025) (w 0x79c0bc403780d2 0x9cc017c02f00d3 0x21540888059036f 0x72416842898b62))) (q (q (w 0xa3653186588517 0x396072800103d1 0x320f4cae50215 0xcfc16085210f16) (w 0x8c424b827304aa 0x1144073895d0126 0x634176400d826a 0x340a14291810e)) (q (w 0x50e1ac8376801b 0x6040bc429381ce 0x46c00482c70252 0x204149816904e6) (w 0xa561be8181801a 0x18bc5508a9d0cb1 0x23c42a58a9f14d2 0xa560738181052a))))))) (q (q (q (q (q (q (w 0xa5433483170d01 0x97a14ac18101ce 0x19bc085835909e6 0x9cc0bc81230302) (w 0x3414a811b0252 0x24043802e8303 0xa4c017c16904e6 0x195a006c00d0102)) (q (w 0x60433386610172 0x3433780b7001a 0x39c09a400d8302 0xb1c043818c8173) (w 0x3ae08c816d01d6 0x32c0bc84f30499 0xcc4e881210232 0x44433d805901ba))) (q (q (w 0x606065806882d3 0x19620b4c1690c1d 0x19940b486950572 0x3402783930526) (w 0x2f2027c04f06b2 0xe4c31981db0612 0x2f633281db077a 0x31407a81810231)) (q (w 0x60635089630242 0x21c062820102c9 0x12dc238845882cb 0x68c32e866102f6) (w 0x6040c4844502ca 0x37c028829082cb 0x3ac350896302be 0x199402780bd02ca)))) (q (q (q (w 0x14600680810526 0x40205ec7710341 0x18bc15740eb8076 0x59608588f10a96) (w 0x195c1de82c307b9 0x18cc0ed86650cba 0x1962027c051009e 0x3ac4de40518076)) (q (w 0x185431c810b0726 0x6363f081888303 0x60602785c50301 0x39c13781af0209) (w 0x6bc4de83a6835f 0x9c1458179017e 0x258c10080c503f2 0x60434385390d42))) (q (q (w 0x13c33f8683001a 0x2f422880ea804f 0x171402940bf8c72 0x32c0bc40bf817e) (w 0x3d4019811908a2 0x1cc02980e7017a 0x1a844b182010242 0x171401380bf016e)) (q (w 0x36006804f0c2a 0x9e05e81830341 0x802006c3530019 0x24a027c1cd04de) (w 0x52c0a7811100b2 0x1a402184f480a7 0x1284121823302f2 0x13e401e406981ce))))) (q (q (q (q (w 0x114424884990cce 0x39c332805f00d2 0x2de00680eb007b 0x2dc32183ff0661) (w 0x3402f8069007a 0x1504333403d8cca 0x3402f8069007a 0xffc05d403d8c1e)) (q (w 0x19644238643070a 0x2de07387830a22 0x29d431083850175 0x144432c80b70076) (w 0x39c01e88470f06 0x196c006805f00d2 0xec05489628077 0x9a01ec0e7001a))) (q (q (w 0x804135402788a2 0x258c025822b00e6 0xf4013803b0d42 0x544006c00d01ce) (w 0x362006c00d06b2 0xc06c403b802e 0xca01dc03b0342 0x6240ef835500b2)) (q (w 0xe1433a403d88a2 0x1a240d2851f0176 0x1a842fe803d0482 0x83414182010232) (w 0x39c006801704fa 0x24a01ec61508a2 0xf40d080bd0eee 0xaa400684510076)))) (q (q (q (w 0x4074403d801a 0x3940f4404b802e 0x1ce006803d002e 0xc6a01cc3bd0071) (w 0x3401e8ae500e6 0x5e409481c2807b 0x34289803c80e7 0xf613c8520801b)) (q (w 0x207c07740a9801a 0x9e4044808103ee 0x9ac0418092816f 0x9bc4bb40bb8602) (w 0x2240fa81e7047e 0x15a205fc0e7001a 0x5e425481d3061e 0x77c08c80cb09e2))) (q (q (w 0x64c24286b0818b 0x1a2456186a881cb 0xcc06281a501ca 0x2fc05e80090106) (w 0x2ec084810d040a 0x9e432c80e70602 0xc42019c0a9001a 0x9e40c883890b7e)) (q (w 0x18b2054c089136e 0xa444db80a90b4a 0x2a613c808901de 0xd2c11b87eb0321) (w 0x69413c80310546 0x2a408481110cb2 0x3bc0108227027e 0xb940fb82790112)))))) (q (q (q (q (w 0x196c00680330102 0xcc1ac80330636 0xce0af81868063 0x154235815505e2) (w 0x1540aa40a984ea 0x28202ac00d0062 0x372050c0b704de 0xacc19340b784de)) (q (w 0x9e40cd82f1003e 0x1dc0ab8109034a 0x55c05080b71506 0x3cc08682fb00ee) (w 0xc405480550212 0x2840ab401f801a 0x165c00440318112 0x17940a282f1030e))) (q (q (w 0xc433482c3088e 0x18cc00f867f0d0e 0x7e00682790cb2 0xaa4228803b0095) (w 0x32407181c68077 0xec33a8187044e 0xee13c80170552 0x364078808302b1)) (q (w 0x43402380088097 0x12e025804781e6 0x8c4041807d0505 0x87c0f440558126) (w 0x3401d804b1586 0x84077401f803e 0x204113809303ee 0x2ea010c2790112)))) (q (w 0x1002010c021004e 0xc4006403b8756 0x7c0138846801b 0x11ec006831b001a) (w 0x3600f8513003e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035928528602734689),(3,1761313),(5,128656685817903),(6,15436873774),(7,74961665475422068790640672),(9,1058445979601313907),(11,13893034119),(13,8486322025807008301102),(14,1053968767246032926),(16,8671005642624014172206),(17,1058469619772219438),(18,1040361752640086042),(19,8671005655819696889902),(20,1035914783901474846),(21,132503030833198),(22,11611234350),(23,7637717743124064649262),(24,1035941725963804718),(25,1008893738108370977),(26,9335174030111171854543),(27,34458186136019935823126550),(28,36876702128279316840316959),(29,136904903016654),(30,9150620988540462194734),(31,69520835506117905887191065),(33,14027415695),(34,76171219020335036124225678),(35,100615985520686),(36,1053956125547126926),(38,126457662562351),(39,8670681368606899519534),(40,8670933515203403579423),(41,1058371203347243030),(42,1058446528417579054),(43,132506251829294),(46,614091104866986619638005358607),(47,1085493966248714286),(50,355814609279770631),(52,1139543212647874606),(54,1823983689756041238),(55,5111781300646101505057661249052719),(57,1139509673046728750),(58,9335137991967364071457),(61,1085481321864765486),(63,508960090381549645),(64,1035941725963640878),(65,87420772081710),(67,113809051148334),(68,113810124955694),(69,7600707155339020124207),(70,13825425455),(71,16108044399),(72,131957100691639),(73,129202952192046),(74,132503030603822),(75,12282405043),(76,9150512870810706599967),(77,12148170899),(78,97318255845422),(79,9298276034513888067704),(81,1040426082593824814),(82,131957099806767),(86,8523359626942741372974),(87,134702389682331),(90,123155772473377),(92,1080990365882671150),(93,71032878224375924099268654),(94,1058470171071701038),(96,1139534414675681425),(97,65289853400927223210492040),(99,64681995979415787858747423),(101,12148170866),(102,16980091061),(103,8892344040315849670689),(104,12147990675),(105,15704383535),(106,1116996623853338792),(108,1117019163707097185),(110,8671005642622873157678),(111,12685058205),(115,15771983918),(119,70730646913613842355404934),(121,10671579275),(123,10537361547),(124,76169927342866524551766038),(125,16107815027),(127,5132063720829809807805934358913071),(128,933974),(129,517961790601486367),(131,8302025738897377697825),(132,10671595675),(133,999534),(134,10671579283),(135,1499246),(138,10537361555),(139,17594266599443),(140,12617924778),(141,12617859226),(142,12617924762),(143,69520872489714884996612142),(144,16980091037),(145,11946770586),(146,11476754478),(147,12282388627),(148,16980091053),(150,1053963822799904966),(151,128658297176179),(154,131957100691571),(155,8892366527523834789912),(156,8892344067253883641887),(157,12684992669),(158,15705358383),(159,12684976283),(160,76473413581746696365514897),(161,16108044518),(162,10671562899),(164,914297802283778135),(166,123709555335325),(167,17594266599438),(173,86871888822305),(174,86871888756769),(176,86871620321313),(177,117661637206151),(178,8633895968497052418074),(179,16443154602),(180,42041602302462253091804556988638412832),(181,8188207151),(182,12617859219),(184,20106885903320517882488529357302497318),(191,100616656707630),(194,623996742093032377857737351310),(196,1135039063265132590),(197,127004801294382),(198,1135039063265042478),(199,57128497300358411217584175),(202,4746653364357694273700359213137934),(205,10671579270),(207,76171219011297048127651886),(208,1058470171071561774),(209,129203757498414),(210,138553498763357),(212,74962403881174953736159346),(213,14429708435),(214,100065759387671),(216,1085462628623540270),(217,96768433111086),(218,96768164479022),(219,93468824289326),(220,100617327837352),(221,132503030800430),(222,139100369076378),(223,94019452526638),(224,128658498511049),(226,68726658031647),(228,97318121644078),(229,139104932995297),(230,711654513434615946),(232,101716369686574),(234,563008782595235866),(236,463918595677175822),(237,704545),(238,103915459821614),(240,131957100494963),(241,1134992876125446204),(242,463901001343385614),(243,93469830922286),(244,15704973422),(245,132506251927705),(246,1049465718582886446),(247,8892380109248801128494),(248,15704416366),(249,942190),(254,4169428061659701960721),(255,1040428282355720238),(256,10537361542),(257,132503232192558),(258,792727003308638254),(259,101716235460654),(260,72846303838283764163731502),(261,12684951709),(262,8670793958046955520046),(263,76473192207307015183794383),(264,1040424983082360878),(267,846777345595490438),(268,72846304045474638944608302),(269,1135006074090520730),(270,579424250590500499239677583406),(272,129207784521867),(273,100616723710066),(274,846776797584769139),(276,8670987631523972481070),(278,819754100241612915),(279,129205233991726),(280,129204562903086),(282,1139537164663234671),(284,123708950945945),(285,129758144512046),(286,1139543210299138205),(290,9298167898636351176720),(291,8671010126431492587566),(292,8670789457197181001843),(293,30239925518358),(295,1085468126920122414),(296,8634008583782410600586),(297,129204428587054),(298,819748601005752435),(299,1139510772894089331),(302,139103321907373),(303,1058470171071815726),(304,139103321694361),(305,16107126831),(306,1040428280677720110),(307,114363102060679),(308,139104597278877),(310,8597218666330316947502),(311,129202750808110),(312,1139534412393635886),(313,12148097178),(314,16979845277),(315,94018043166766),(316,14429708334),(317,13892837515),(318,1058470171138678830),(319,74962293200720958181728424),(320,1053959974374236186),(321,100617327558790),(322,9335169526510873321587),(323,282276625122956323349707538438),(324,6272284828468485816351),(326,963870386418876442),(329,131956831772718),(336,1085494515199189038),(337,53332488683552),(338,1040445324785672238),(340,1499250),(344,391843957598109727),(358,1085494517682487497),(359,131956831371311),(361,8892371099300633321518),(362,8560329705973458714759),(363,1085496718316118062),(366,716157012946329734),(367,139103321661585),(368,626472622171607629907098492975),(379,614090803521191651587400187934),(380,1085496714423746606),(383,126997284249623),(384,8671005642624014049326),(393,131953677164591),(394,8670983143871089336523),(396,131949046652975),(397,128658297176186),(399,8892398120348642025670),(401,87349096820260003757482022),(402,9003029042994028437618),(410,1121525514932789455),(411,684613671532027926),(412,1035945026109628550),(420,76171477306276167078764700),(422,15436038191),(423,579418203894988751729802330138),(428,1917051),(433,8892344074404871397580),(434,9187491972433573027873),(438,4888645093211510583189242364878991),(441,2039910),(443,131957100691578),(445,8892384605152250298575),(447,963870386419859479),(451,123709622419609),(452,70730646945142892467445960),(454,9335065932723656450247),(457,1007731),(459,118211325321263),(461,4464575984431777832985),(463,68727597850734),(469,128658297176175),(470,74962293200719307437891782),(472,131953543487632),(474,581901340000755290431814746247),(483,508933149326360590),(485,15705358542),(495,179771359182854),(496,16913400042),(498,1121520016166166673),(500,128656686366774),(506,1085454381278830623),(515,8187928623),(520,72541157532074942533394454),(523,15436726387),(526,1022385843010953303),(529,31133086873888624629334022),(531,1917038),(532,16913350766),(533,544983389170819097),(537,1499259),(548,222108463186019),(552,15436898419),(553,15705333875),(565,123155772538913),(574,4888640140846853638393573965955241),(576,1117015867252736089),(578,544988887400505376),(579,129207784169611),(597,9335137989766931775669),(620,932332544376094855),(627,1892466),(633,15235178610),(644,138548934877277),(646,136904298438801),(651,139104395993241),(652,8486511163792654278743),(656,1117019165787865203),(658,968387730009702535),(661,66527433523256),(670,716158662683476102),(673,136351656902713),(677,128653464657950),(694,247715023680618510),(695,1135037413930401981),(714,139104395993295),(716,15705358447),(728,391843406298734618),(731,8892344070006086434985),(734,132505983885488),(748,1139531664017686696),(756,1053955572703813656),(769,614090803521155596398076026910),(829,17594266632206),(842,1761394),(848,123155906789409),(850,131951059410991),(852,1024110),(865,8301967165164052750369),(867,63227824889926),(869,10604478497),(874,4612235524110098907223),(877,123155504037921),(878,132506252411087),(885,139103322103961),(886,139103322218696),(890,544999332425162777),(892,9150593984536427307062),(897,563016481593065532),(913,15704481907),(915,549502382632525850),(924,1085491219147604166),(932,1040445877024571527),(938,87421510361227),(941,57128534085760717537067144),(943,623996742093032377854448730280),(947,9298244509318174343337),(955,129207784038539),(956,463901001410535438),(961,2040035),(980,1085491220020134095),(982,113810125037703),(994,123709622509772),(996,136904298930380),(999,123709488234700),(1010,9298244509318241820880),(1027,623996742093032377856596476104),(1028,1135035762783256687),(1042,130307229155533),(1057,74959156740737793943404575),(1059,2039922),(1060,1053956675907190982),(1066,391843406298734606),(1073,100615985488010),(1081,68724979916829),(1101,1085496717980852429),(1109,100615985537171),(1124,1139543212648243404),(1133,100615985512595),(1135,74962034905761082764812440),(1145,1053955574717079606),(1152,123709890822301),(1154,549492486356312090),(1160,119311374639250),(1184,98416425255046),(1190,1040445877024710791),(1191,123708950847630),(1192,113810125045895),(1194,1049465171377447046),(1198,129207784546474),(1200,396364601467789343),(1201,123155906691105),(1204,113260301246479),(1218,9298244509318241452204),(1224,1116976278189826070),(1237,100615985512601),(1240,8892344068353730928655),(1241,127004197142558),(1248,63227824889878),(1249,87421443252359),(1256,86871888846983),(1270,1053929179525505054),(1275,1040418383730794526),(1279,128658296397871),(1284,63227757641750),(1292,9150598488137800417432),(1295,123705595469969),(1301,136905372737756),(1310,132506252443793),(1313,1085495068646301872),(1326,126457662529583),(1336,113259361722383),(1341,563016480385064992),(1345,16913350779),(1349,9298244509318241558704),(1354,10469777501),(1371,4612231017210728382493),(1373,4169428079254035619857),(1394,15704973435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x157c21d83150a41 0x12e1368a42803f 0x10c00f81890406 0x8bc24b823b04e6) (w 0x114407380270126 0x1f6006813500ef 0xa141b1838d1091 0x148403e80a186ce)) (q (w 0x16da054c00d00ee 0xc6a05bc3b70672 0x3403b83930152 0x12c41bd88248153) (w 0x2740cf84db12aa 0x6141d68087037e 0x3403b807d06ce 0x6d2054c0a9005a))) (q (q (w 0x2fe4c2875f0332 0x1dc1c980a90635 0x28405b40a9801a 0x2cc05580730406) (w 0x48c29087c5000a 0x1dc142825504e6 0xe7c3334005801a 0x1f400280738b32)) (q (w 0x3403b80a90cca 0x1f606581bc800b 0x35c14380650cad 0x1640bd81b480cb) (w 0x290a032c85500ca 0x19431940a988fa 0x6ec34a80658cb2 0x2cc2a5810a8167)))) (q (q (q (w 0x5e40dd80a90756 0x1a5401680e700fa 0x1f6002800d0526 0x2ce32c88550c65) (w 0x185c30889ed03b1 0x2fc05480590166 0x2a632c800d0ebe 0x274059c1850635)) (q (w 0x1a5403e8a830152 0x34073802d0526 0x1ddc017407d800a 0x4a40bc84f304be) (w 0x24c08d812304e6 0x2dc2798188816f 0x2de002807d0246 0x50a017c081005d))) (q (q (w 0x1940ca40b7816e 0x97c10e84dd0696 0x1a54279826d00b2 0x17c10181b70036) (w 0x9cc091802f016e 0x201a002c00500fa 0xb2c3d4809d0b7a 0x2841d6837b030a)) (q (w 0x3405c83670a42 0x39c391831b01ce 0x274406082128037 0x19606e81e704a6) (w 0x7c21d840f0451 0x148418a80650086 0x8ec24b818904e2 0x1f3c290401f88a2))))) (q (q (q (q (w 0x344ae801f06ce 0x284290401f88a2 0x7c09a8073001a 0x6e00d80050cca) (w 0xe4c00d80270635 0x6740cb81b28037 0x2bc20782688087 0x1ce0b681190256)) (q (w 0x39c00d81690009 0xc1c1c380c280fb 0x541da817901aa 0x47c0d181dd06fe) (w 0x1640c680dd03ce 0x44400680530cf6 0x1403e804f01ce 0x13cc08c40538102))) (q (q (w 0x624073801b00a6 0xd22029c60f00fa 0x80c065811901be 0x14c02f80690096) (w 0x14e00d800d01ce 0x1654006405f8286 0x61404e80a880d3 0xb402f869500d2)) (q (w 0x1a6029801b001a 0xc9405889110f51 0x80c06581670352 0x1a402f804b0d2a) (w 0x140068053089e 0x6c34a404b8036 0x18cc028860e8037 0x540d1401b8036)))) (q (q (q (w 0xeac0b240118022 0x14088804b0036 0x9c00f8076800b 0x68200ac0e7001a) (w 0x8c401784f30eee 0x6e00a80e70126 0x21c1da8409020d 0x1c00686cb0402)) (q (w 0x58200fc01b000a 0x1d6c08c402f8392 0xac410a825b0a86 0x1640d1817b0496) (w 0x35c08880e70ada 0x5e4082802e8097 0x37c099813b03a2 0x18cc02581da805f))) (q (q (w 0x9bc22281db0c06 0x80c05e82010022 0x81401781190196 0x80408a826f0022) (w 0x5400d801f0d96 0x237a00ac00501ce 0x41c0a682390872 0x1400a86cb000e)) (q (w 0x33c0b0401b801a 0x5040b0401f80ae 0x7c21482610242 0xeac002800d0d96) (w 0x10ea002c0150036 0x8bc00ac33b0abe 0x54039401b8126 0x1f24254801b00ca)))))) (q (q (q (q (q (w 0x8ec0138189061a 0x14073849712ba 0xe4c1bb8451001a 0x340e58004802b) (w 0x1444002401b802a 0xe240e087e48097 0x1400d83671456 0x6e0258015001a)) (q (w 0xd9c00d83350881 0x5600a800d000a 0x211c00a8027025d 0x5601e8005800a) (w 0x55a00dc0310009 0x434004808304de 0x5400283010176 0x1200ac01b0796))) (q (q (w 0xc405e40218042 0x5400287830042 0x1400d803a800b 0x7543334005802a) (w 0x5632f86570bee 0x5e40bf820704b1 0x46409080cd039a 0x82c1a4401b81ce)) (q (w 0x75c00d8189049e 0x9f4141820d0232 0xaa422885130476 0x39c002800d0046) (w 0xa0c22887768037 0x8c04982310446 0x860738005001a 0x1405e84510551)))) (q (q (q (w 0x24400dc0210036 0x147c0024021800a 0x255404e84dc804f 0x5c092802701de) (w 0x341b383ad000a 0xac0dc8122802f 0x5c127827f09ba 0x9e0068367000a)) (q (w 0x8401385130009 0x7a4002402b8036 0xae00d802b0756 0x6c57280170635) (w 0x5e200bc0050042 0xc612e8119019a 0xc433d80590165 0x44400e8ae5049e))) (q (q (w 0x8400f82a90056 0x34002801b002e 0x49c10182048037 0x5c010801b012e) (w 0x14289802b000a 0x1402a8090802f 0x8c004401b802e 0xe4c1bb810d01e6)) (q (w 0x14006801b0552 0x9c18d400d802e 0x1402a8ae5001a 0x5c0028047002e) (w 0x109a002c0050a26 0x40c37c400d8462 0x3200bc6590d8e 0x7c2006c231011e))))) (q (q (q (q (w 0x6e073808f01ce 0x139a00ec10502c1 0x18ca010c0050036 0x146c32c860f0512) (w 0x73c23381b28047 0x840118004804f 0x95c13981788047 0x5e400981e28057)) (q (w 0x19941178273051e 0x8401583e10056 0x29c055801c8063 0x81c021822d0392) (w 0x8c018817503fe 0x139c010800d000a 0x7bc1a3400d800a 0x62c16d808708da))) (q (q (w 0x196c2848702803b 0x2adc31c40218cce 0x8e32086430be6 0x8c30780211085) (w 0xb4169817901a2 0x114c28d8659051e 0xc7c2b7402381ce 0xd9c52184db08c2)) (q (w 0x12423080448063 0x8c1b38031013a 0x6f400e8277023a 0x114c00282d302f2) (w 0x26c016800d01ce 0xb4c0bc801d04ee 0x114c016800d000a 0x6ec3b3402381ce)))) (q (q (q (w 0x146c10c81788063 0x1a6201dc02d037a 0x37c0f186a30132 0x5e408e828f0c1e) (w 0x114c011803b0062 0xb4002800d01ce 0x17dc08980148077 0xe434440158c1e)) (q (w 0x195a01ec7230c42 0x10e307865f038a 0x28f402180f90c41 0x1160f5890106fe) (w 0xa02023c47505a9 0x1852024c5f70226 0x2152024c049090a 0xfa4024861f00ba))) (q (q (w 0x62c02386ed047a 0x176404d83f904ee 0x146c32c821902f2 0x114c016800d000a) (w 0x12601d802301ce 0x11c02280430079 0x146c32c809f0316 0xc40bc809b04ee)) (q (w 0xb4002800d08a6 0x39c01180490076 0x39c0118049002a 0x9dc0688178802b) (w 0x25403d82650432 0x1c00f86a112c6 0x39c0168453002a 0x8200ac00d000a))))))) (q (q (q (q (q (q (w 0x4c17c84a506da 0x9cc14781790406 0xac3328093045e 0x54002800d0542) (w 0x80c0f68a8a8027 0xa84015811b04e6 0x340098005002a 0x196401c8638801b)) (q (w 0x1400684e68027 0x1c0888280801b 0x861c28904802b 0x19642d885f30c72) (w 0x83c16684aa8047 0xae14283670622 0x8c2f880210c29 0x4fc09281110056))) (q (q (w 0xb4169817906b2 0x9dc08a851b0cb2 0x6c0738453003a 0x190200ec00d000a) (w 0x4e32c85b10026 0x10fc09684610fc9 0x4c307402186ce 0x1428d801d0042)) (q (w 0x39c00683590222 0x16c447940138036 0x146c088865903e6 0x3407380050026) (w 0x1428d8659069e 0x39c00683590222 0x99413b40138026 0x1a844b18115012a)))) (q (q (q (w 0x1400d8013003e 0x4e00284e7001a 0x14088851b0519 0x694393401b801a) (w 0x1b0c0ad401d8726 0x1415282010d42 0x8600d8013001a 0x441d8802f0449)) (q (w 0x8041028247009e 0x46002811501ee 0x624333841d0cc9 0x1a840ad815d05be) (w 0x76c009800d0022 0x3401080150036 0x7c4b140118036 0x25408a8204802b))) (q (q (w 0x4400f80150d42 0x139c009800d0036 0x36002851d000a 0x32008c50f0009) (w 0x139a006c0050a1e 0x1401680138146 0x77408d4015801a 0x9c112401b8112)) (q (w 0x9e405682570312 0x784002800d002a 0x5413c80ad0036 0x142738005001a) (w 0x540bb8012802b 0x2200ac00d000a 0x3cc002802d0422 0x4c00fc00d021a))))) (q (q (q (q (w 0x4e0068005002a 0x5613c82d70159 0x13e437a81450bd1 0x540f888f31012) (w 0x199400d82570cb2 0x2413c80ad005a 0x6c400f80110412 0x14056817702e6)) (q (w 0x139c009800d04f2 0x16002851d000a 0x196433280c70c65 0x461a68004801b) (w 0xd2c4d8836b0489 0x4e02c8005068e 0x53a008c3930021 0x234002401585fe))) (q (q (w 0x143c008401b8726 0x8628d8010803f 0x172c00782df066d 0x1154002885500b6) (w 0x3e33280d70652 0x196c1b382df05c1 0x141e083bd0bbe 0x3c00840238cca)) (q (w 0x8432c801f0036 0x42a007c6330c1e 0x54008402793ee 0x3c01386208057) (w 0xac30884c70022 0x19c32b4027800a 0x101a013c005004e 0x9c310861113ee)))) (q (q (q (w 0x9e0078011000a 0xe4c002816b0d3d 0x45c1ef82c8805b 0x19644e0801705ce) (w 0x1b540368448802f 0x196400b894f0ba2 0x115401281470a36 0x16401683930652)) (q (w 0x5402d806300c2 0x120c002800f004e 0xe4c05280110a1e 0x282432c4015800a) (w 0x51c0098021057e 0x3c0138015004a 0x14015805b0022 0x196c53d8664801f))) (q (q (w 0x3c30740138cce 0x5628e800f8c66 0x3a00bc51f001d 0x5420b40258a26) (w 0xae087800e804f 0x3a016c30d0441 0xbe002802b0626 0xc611a88c90f51)) (q (w 0x1a4c439842b026d 0x433f83850062 0x114434886771136 0xac2628025002a) (w 0x5c0b1802f000a 0x27fa000c027001e 0x1401580010a3a 0x540144001801e)))))) (q (q (q (q (q (w 0x3c0008433000a 0x1c006865a8003 0x3450f8336801b 0x44c2fb850f0cca) (w 0x141fa89690ada 0x18cc07d81db01ae 0x13428e84170002 0x98c002400f800a)) (q (w 0xf940ae40158726 0x3fa00bc36502b6 0x143c00640258242 0x36008851d0002) (w 0xfe417781490e71 0x5c21f8a190726 0xdac00681390dba 0x40ed800707ea))) (q (q (w 0x6307800f002a 0x5540a980190115 0x1d540a28008801b 0x6413a80b508d6) (w 0x3e000815302aa 0x2d423589c30335 0x92400440118212 0x120403740278002)) (q (w 0xd7412840298cb2 0x9a015c74905b6 0x27fa017c0010356 0x7cc002802f0a36) (w 0x2a5401182a2805f 0x8e00d80150cb6 0x143c32c8005004a 0x19642878013002a)))) (q (q (q (w 0xc601a8520804b 0xffc15181450a31 0x9433f80310d26 0x131400a8001004e) (w 0x196400d800503e6 0x7cc260865f005e 0x36433f4025800a 0x7cc26285130a3a)) (q (w 0x44a88025000a 0x66c00040258036 0x143c0848022805f 0x4012851b0cb2) (w 0x44428d8659003a 0x197400080250212 0x760f98005098a 0x21400e802b13fd))) (q (q (w 0x6c01280f3005e 0x54000800503e6 0x9c0a28028803b 0x640038005001e) (w 0x143c00e815302aa 0x1ac36d40238002 0x8e28e8022804b 0x177c01f81e50a31)) (q (w 0x218c0048633028a 0x121c4a08123034e 0x76c002802308a2 0x54c0aa801900b2) (w 0x952011c001003a 0xa406d80090082 0x54c00c800f0a1e 0x400e800702aa))))) (q (q (q (q (w 0x94004400f800a 0x6400788db1356 0x400e815302aa 0x400880230796) (w 0x14f436d400f803a 0x55400c8079016a 0x4400cc27b02a6 0x3e000801d001e)) (q (w 0x42a008c07102a9 0x6b44c8401d8626 0x19640f984c506e6 0x1142010c0050042) (w 0x72011c02d0a3a 0x3b40c7821b0b2a 0xa0c10b80091156 0x6c01084330046))) (q (q (w 0x760078001000a 0x7400280d303e2 0x14941cb81f2803b 0x8600e8001000a) (w 0x44001800d0009 0xb3a001c001003a 0x13641c9826706ce 0x74002850f0006)) (q (w 0x1a72008c00f0002 0xe4c1b3816b0822 0xc26c80c904ce 0x740078001000a) (w 0xe00880210cb2 0x54c07080270015 0x1400089ab028a 0x9ec004400b8006)))) (q (q (q (w 0x54c070800b0013 0x66c0008003028a 0x2aec33040038002 0x2e32b865d0b96) (w 0xd1c16c81630a41 0x40018085129a 0x3c00a8367003e 0xe42380018036)) (q (w 0x1a52007c0010551 0x427340118002 0x1a945388778802b 0x19741cd86648037) (w 0x196400185df0c66 0x415480050022 0x854125401d802a 0x196406b8036803f))) (q (q (w 0x4319865d0022 0x463078015000a 0x42010c6a90ccd 0x29740104011801e) (w 0x5c40fd83c68047 0x11c429584c50002 0x961de800502fa 0x258421183ed00fd)) (q (w 0x18c030810b01ae 0x1426283bd004a 0x128403a8566804b 0x54012865c804f) (w 0x19940ed84830cb6 0x48401386610006 0x183c31980110d96 0x197400284c50042)))))))) (q (q (q (q (w 0x14340054003802a 0x76c0028017002a 0x74007800303d6 0x5ba005c0110d96) (w 0x7f40be84710646 0x14330865d0cca 0xc6400e80fd0002 0x4c4241800509ce)) (q (w 0xc0f5842f0c66 0x400886cb001e 0xbda00bc00b003a 0x26cc30b817d0472) (w 0xc0f5800b002e 0x1c365800f0c66 0x7400080050022 0xc09e80048007))) (q (q (w 0x66c16e4003802a 0x643d68032800f 0x270c0a280068017 0x1972003c003003a) (w 0x1212007c6330036 0x9d432d8665152a 0xc42386950cb2 0x4c08040118002)) (q (w 0x4600088470022 0x324020801f0245 0x5f40a9800d02aa 0x2d4319800b0212) (w 0x5400380110cba 0x1e001801d000a 0xb7c0028517001d 0x139c003801d0dd6)))) (q (w 0x5401140078002 0x22002c007000a 0xc0a280050f5a 0x82a9003a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h80 h95 h96 h109 h123 h128 h184
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1212,(R u45 Z2333 45),Z3956⟩,⟨Z342,Z1478,(R Z2699 u114 114),Z4136⟩,⟨(R Z590 u140 140),Z1850,Z2998,(R Z590 u140 140)⟩,⟨Z949,(R u45 Z2065 45),(R u63 Z3266 63),Z949⟩⟩,⟨⟨(R u65 Z129 65),Z1267,(R u63 Z2392 63),Z3980⟩,⟨(R u1 Z423 1),Z1546,Z2781,Z4166⟩,⟨Z647,(R u98 Z1942 98),(R u123 Z3068 123),Z647⟩,⟨(R u82 Z1010 82),(R u98 Z2158 98),Z3560,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4048⟩,⟨Z498,Z1754,(R u63 Z2821 63),Z498⟩,⟨(R Z723 u80 80),(R (R Z2005 u111 111) u119 119),(R u63 (R u45 Z3127 45) 63),(R Z723 u80 80)⟩,⟨(R Z1070 u81 81),Z2233,Z3868,(R Z1070 u81 81)⟩⟩,⟨⟨Z314,Z1404,(R u123 Z2628 123),(R (R Z4075 u32 32) u96 96)⟩,⟨Z543,(R Z1795 u97 97),Z2912,Z543⟩,⟨Z782,Z2042,(R (R Z3224 u125 125) u128 128),Z782⟩,⟨(R Z1153 u151 151),Z2266,Z3928,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1224,Z2368,Z3960⟩,⟨Z346,(R (R Z1496 u95 95) u125 125),(R Z2726 u181 181),Z4140⟩,⟨(R Z614 u80 80),Z1882,(R Z3013 u114 114),(R Z614 u80 80)⟩,⟨Z961,(R u45 Z2083 45),(R u63 Z3272 63),Z961⟩⟩,⟨⟨Z176,Z1280,(R u63 Z2399 63),Z4028⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),Z2788,(R u65 Z443 65)⟩,⟨Z658,Z1958,(R (R Z3094 u59 59) u188 188),Z658⟩,⟨Z1032,Z2170,Z3639,Z1032⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u59 59) u155 155),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4054⟩,⟨Z512,(R Z1769 u33 33),Z2859,Z512⟩,⟨Z736,(R (R Z2010 u111 111) u119 119),(R u63 Z3137 63),Z736⟩,⟨(R u82 Z1103 82),Z2250,Z3902,(R u82 Z1103 82)⟩⟩,⟨⟨Z323,Z1430,Z2636,Z4105⟩,⟨Z547,(R u34 Z1810 34),(R (R Z2934 u59 59) u185 185),Z547⟩,⟨Z790,Z2046,(R Z3228 u125 125),Z790⟩,⟨Z1158,Z2270,Z3935,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1233 u96 96),Z2374,Z3969⟩,⟨(R Z400 u80 80),Z1509,(R (R Z2748 u119 119) u125 125),Z4156⟩,⟨Z618,(R (R Z1903 u97 97) u109 109),(R u127 (R u123 Z3050 123) 127),Z618⟩,⟨(R Z967 u81 81),(R (R Z2115 u97 97) u109 109),Z3321,(R Z967 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1290 18),(R Z2456 u176 176),Z4034⟩,⟨(R u65 Z450 65),(R u63 Z1572 63),(R Z2804 u114 114),(R u65 Z450 65)⟩,⟨Z671,(R Z1979 u167 167),(R u123 Z3101 123),Z671⟩,⟨Z1052,(R (R Z2196 u59 59) u171 171),Z3756,Z1052⟩⟩,⟨⟨Z282,(R u123 Z1376 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4062⟩,⟨Z525,Z1780,Z2901,Z525⟩,⟨(R Z750 u143 143),Z2020,Z3177,(R Z750 u143 143)⟩,⟨(R u82 Z1114 82),Z2255,Z3916,(R u82 Z1114 82)⟩⟩,⟨⟨Z331,(R Z1442 u96 96),Z2652,Z4112⟩,⟨Z555,(R u98 Z1828 98),Z2947,Z555⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2053,(R u63 Z3236 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1178 u119 119),(R (R u45 Z2297 45) u173 173),Z3940,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1254,(R Z2380 u109 109),Z3976⟩,⟨(R Z405 u80 80),Z1534,Z2753,Z4160⟩,⟨(R u45 Z633 45),(R u34 Z1917 34),(R u127 (R u123 Z3057 123) 127),(R u45 Z633 45)⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3385,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),Z2472,Z4041⟩,⟨Z488,(R u98 Z1736 98),(R u63 Z2814 63),Z488⟩,⟨(R Z719 u80 80),Z1985,Z3112,(R Z719 u80 80)⟩,⟨Z1063,Z2223,Z3810,Z1063⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R (R Z2616 u59 59) u179 179),(R (R Z4068 u32 32) u96 96)⟩,⟨Z536,Z1790,(R Z2908 u119 119),Z536⟩,⟨(R (R Z776 u95 95) u111 111),Z2031,Z3220,(R (R Z776 u95 95) u111 111)⟩,⟨Z1126,Z2259,Z3922,Z1126⟩⟩,⟨⟨Z335,Z1464,Z2690,Z4119⟩,⟨Z562,(R u98 Z1838 98),Z2966,Z562⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2057,(R u63 Z3245 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,Z2329,Z3949,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,(R u45 Z2339 45),Z3957⟩,⟨Z343,Z1481,Z2700,Z4137⟩,⟨Z593,Z1852,Z3003,Z593⟩,⟨Z950,(R u45 Z2070 45),(R u63 Z3267 63),Z950⟩⟩,⟨⟨(R u65 Z130 65),Z1268,(R u63 (R u45 Z2394 45) 63),Z4017⟩,⟨(R u65 Z434 65),(R Z1547 u96 96),Z2782,Z4167⟩,⟨Z650,(R u98 Z1943 98),Z3071,Z650⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3561,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R (R Z2487 u80 80) u128 128),Z4049⟩,⟨Z501,Z1763,(R u63 Z2823 63),Z501⟩,⟨Z724,(R Z2006 u111 111),(R u63 Z3128 63),Z724⟩,⟨(R Z1071 u81 81),Z2235,Z3895,(R Z1071 u81 81)⟩⟩,⟨⟨Z317,Z1423,(R u123 Z2629 123),(R (R Z4076 u32 32) u96 96)⟩,⟨Z544,(R Z1796 u97 97),Z2920,Z544⟩,⟨Z784,Z2043,(R (R Z3225 u125 125) u128 128),Z784⟩,⟨(R Z1154 u151 151),Z2267,Z3929,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1227,Z2369,Z3964⟩,⟨Z349,(R (R Z1497 u95 95) u125 125),Z2736,Z4153⟩,⟨Z615,Z1888,(R Z3015 u114 114),Z615⟩,⟨Z962,Z2094,Z3317,Z962⟩⟩,⟨⟨Z184,(R Z1282 u81 81),(R u63 Z2401 63),Z4029⟩,⟨(R u65 Z446 65),(R u63 Z1568 63),Z2793,(R u65 Z446 65)⟩,⟨(R Z666 u109 109),Z1959,(R (R Z3096 u59 59) u188 188),(R Z666 u109 109)⟩,⟨Z1038,(R (R Z2191 u59 59) u171 171),Z3641,Z1038⟩⟩,⟨⟨Z244,(R (R Z1367 u59 59) u155 155),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4056⟩,⟨Z518,Z1777,Z2862,Z518⟩,⟨(R Z747 u143 143),Z2011,(R u63 (R u45 Z3138 45) 63),(R Z747 u143 143)⟩,⟨(R u82 Z1107 82),Z2252,(R (R Z3903 u32 32) u96 96),(R u82 Z1107 82)⟩⟩,⟨⟨Z328,Z1436,(R u123 Z2640 123),Z4108⟩,⟨Z548,(R u34 Z1812 34),(R (R Z2935 u59 59) u185 185),Z548⟩,⟨Z792,Z2047,(R Z3229 u128 128),Z792⟩,⟨Z1161,Z2273,Z3936,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1234 u96 96),Z2375,Z3970⟩,⟨(R Z401 u80 80),Z1510,(R Z2749 u119 119),Z4157⟩,⟨(R u45 Z622 45),Z1905,(R u127 (R u123 Z3051 123) 127),(R u45 Z622 45)⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),Z3325,(R u82 Z997 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1316 82),(R Z2458 u176 176),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u65 Z452 65),(R u63 Z1573 63),(R Z2805 u114 114),(R u65 Z452 65)⟩,⟨Z703,(R Z1982 u167 167),(R u123 Z3105 123),Z703⟩,⟨Z1053,(R u123 Z2204 123),Z3765,Z1053⟩⟩,⟨⟨Z287,(R u123 Z1382 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4063⟩,⟨Z529,Z1781,Z2904,Z529⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2021,(R Z3198 u190 190),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2256,Z3917,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,(R Z1443 u96 96),Z2678,Z4113⟩,⟨Z556,(R u98 Z1829 98),(R u123 Z2953 123),Z556⟩,⟨(R u82 Z906 82),Z2054,(R u63 Z3238 63),(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R u45 Z2299 45) u173 173),Z3944,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1256 u17 17),(R u63 (R u45 Z2385 45) 63),Z3977⟩,⟨Z406,Z1535,Z2755,Z4161⟩,⟨(R u45 Z634 45),(R u98 Z1932 98),(R u127 (R u123 Z3061 123) 127),(R u45 Z634 45)⟩,⟨(R u82 Z1007 82),(R u98 Z2152 98),Z3422,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1328 82),(R (R Z2482 u111 111) u128 128),Z4044⟩,⟨Z489,(R u98 Z1739 98),(R u63 Z2815 63),Z489⟩,⟨(R Z720 u80 80),Z1988,(R Z3123 u128 128),(R Z720 u80 80)⟩,⟨Z1064,Z2228,Z3816,Z1064⟩⟩,⟨⟨Z308,Z1394,(R (R Z2619 u59 59) u179 179),(R (R Z4070 u32 32) u96 96)⟩,⟨Z539,Z1791,(R (R Z2909 u119 119) u128 128),Z539⟩,⟨Z778,Z2039,Z3221,Z778⟩,⟨Z1129,Z2261,Z3923,Z1129⟩⟩,⟨⟨Z336,(R Z1470 u157 157),Z2691,Z4122⟩,⟨Z564,(R u98 Z1839 98),Z2969,Z564⟩,⟨Z917,Z2059,(R u63 Z3246 63),Z917⟩,⟨Z1186,(R u45 Z2330 45),Z3950,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,Z2345,Z3958⟩,⟨Z344,(R Z1494 u95 95),(R Z2721 u181 181),Z4138⟩,⟨(R Z612 u80 80),(R u45 Z1866 45),Z3004,(R Z612 u80 80)⟩,⟨Z951,(R u45 Z2076 45),(R u63 Z3269 63),Z951⟩⟩,⟨⟨Z139,Z1273,(R u63 (R u45 Z2396 45) 63),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u65 Z437 65),(R Z1548 u96 96),Z2783,(R u65 Z437 65)⟩,⟨Z652,(R u98 Z1944 98),(R (R Z3092 u59 59) u188 188),Z652⟩,⟨Z1021,(R u98 Z2161 98),Z3613,Z1021⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u59 59) u155 155),Z2488,(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z509 u66 66),Z1765,(R u63 Z2824 63),(R Z509 u66 66)⟩,⟨Z725,(R (R Z2008 u111 111) u119 119),(R u63 Z3135 63),Z725⟩,⟨(R Z1072 u81 81),Z2240,Z3896,(R Z1072 u81 81)⟩⟩,⟨⟨Z318,Z1424,Z2630,(R (R Z4077 u32 32) u96 96)⟩,⟨Z545,(R u34 Z1800 34),Z2929,Z545⟩,⟨Z786,Z2044,(R (R Z3226 u125 125) u128 128),Z786⟩,⟨(R Z1155 u151 151),Z2268,Z3931,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1229 u96 96),Z2370,Z3965⟩,⟨Z362,(R (R Z1499 u95 95) u125 125),Z2745,Z4154⟩,⟨(R Z616 u80 80),Z1894,(R u127 (R u123 Z3045 123) 127),(R Z616 u80 80)⟩,⟨Z963,(R (R Z2111 u97 97) u109 109),Z3318,Z963⟩⟩,⟨⟨Z185,(R Z1285 u81 81),(R u63 Z2402 63),Z4030⟩,⟨(R u65 Z447 65),(R u63 Z1569 63),Z2794,(R u65 Z447 65)⟩,⟨(R Z669 u109 109),Z1961,(R u123 Z3099 123),(R Z669 u109 109)⟩,⟨Z1043,(R (R Z2193 u59 59) u171 171),Z3642,Z1043⟩⟩,⟨⟨Z275,Z1369,Z2525,Z4059⟩,⟨Z519,Z1778,Z2897,Z519⟩,⟨(R Z748 u143 143),Z2016,(R u63 Z3139 63),(R Z748 u143 143)⟩,⟨(R u82 Z1109 82),Z2253,Z3906,(R u82 Z1109 82)⟩⟩,⟨⟨Z329,Z1440,(R Z2643 u119 119),Z4109⟩,⟨Z550,(R u98 Z1826 98),(R (R Z2938 u59 59) u185 185),Z550⟩,⟨Z795,Z2051,(R u63 Z3232 63),Z795⟩,⟨Z1167,(R u45 Z2282 45),Z3938,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R Z2376 u109 109),Z3972⟩,⟨(R Z403 u80 80),Z1532,(R (R Z2750 u119 119) u125 125),Z4158⟩,⟨(R u45 Z628 45),(R u34 Z1906 34),(R u127 (R u123 Z3055 123) 127),(R u45 Z628 45)⟩,⟨(R u82 Z998 82),(R u34 Z2135 34),Z3327,(R u82 Z998 82)⟩⟩,⟨⟨Z194,(R u82 Z1319 82),(R Z2459 u176 176),Z4038⟩,⟨Z455,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2808 63),Z455⟩,⟨Z715,(R Z1983 u167 167),(R u123 Z3106 123),Z715⟩,⟨Z1057,(R u123 Z2216 123),Z3773,Z1057⟩⟩,⟨⟨Z288,(R u123 Z1383 123),Z2594,Z4064⟩,⟨Z530,Z1782,(R (R Z2906 u119 119) u128 128),Z530⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2025,(R Z3199 u190 190),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2257,Z3918,(R u82 Z1119 82)⟩⟩,⟨⟨Z333,(R Z1445 u96 96),Z2679,Z4115⟩,⟨Z557,(R u98 Z1836 98),(R Z2963 u125 125),Z557⟩,⟨(R u82 Z907 82),Z2055,(R u63 Z3240 63),(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R u45 Z2300 45) u173 173),Z3945,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1260 u17 17),(R u63 Z2388 63),Z3978⟩,⟨(R u1 Z411 1),Z1536,(R Z2776 u50 50),Z4163⟩,⟨Z645,(R u98 Z1936 98),(R u127 (R u123 Z3062 123) 127),Z645⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3469,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1329 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4045⟩,⟨Z491,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2817 63),Z491⟩,⟨(R Z721 u80 80),Z1991,(R u63 Z3125 63),(R Z721 u80 80)⟩,⟨Z1065,Z2229,Z3854,Z1065⟩⟩,⟨⟨Z309,Z1398,(R (R Z2620 u59 59) u179 179),(R (R Z4073 u32 32) u96 96)⟩,⟨Z541,(R Z1793 u97 97),(R (R Z2910 u119 119) u128 128),Z541⟩,⟨Z779,Z2040,Z3222,Z779⟩,⟨Z1146,Z2262,Z3924,Z1146⟩⟩,⟨⟨Z340,(R Z1471 u157 157),Z2692,Z4123⟩,⟨Z565,(R u98 Z1840 98),Z2992,Z565⟩,⟨Z935,Z2060,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z935⟩,⟨Z1192,(R u45 Z2331 45),Z3952,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1218,Z2367,Z3959⟩,⟨Z345,(R (R Z1495 u95 95) u125 125),(R Z2722 u181 181),Z4139⟩,⟨(R Z613 u80 80),Z1881,Z3010,(R Z613 u80 80)⟩,⟨Z960,(R u45 Z2077 45),(R u63 Z3270 63),Z960⟩⟩,⟨⟨Z172,Z1274,(R u63 (R u45 Z2398 45) 63),Z4023⟩,⟨(R u65 Z440 65),(R Z1552 u96 96),Z2787,(R u65 Z440 65)⟩,⟨Z656,(R u98 Z1948 98),(R (R Z3093 u59 59) u188 188),Z656⟩,⟨Z1023,(R u98 Z2163 98),Z3632,Z1023⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u59 59) u155 155),Z2499,Z4053⟩,⟨(R Z510 u66 66),Z1766,(R u63 Z2826 63),(R Z510 u66 66)⟩,⟨Z735,(R (R Z2009 u111 111) u119 119),(R u63 (R u45 Z3136 45) 63),Z735⟩,⟨(R Z1074 u81 81),Z2242,Z3897,(R Z1074 u81 81)⟩⟩,⟨⟨Z320,Z1428,(R u123 Z2635 123),(R (R Z4078 u32 32) u96 96)⟩,⟨Z546,(R u34 Z1801 34),(R (R Z2933 u59 59) u185 185),Z546⟩,⟨Z788,Z2045,(R (R Z3227 u125 125) u128 128),Z788⟩,⟨Z1156,Z2269,Z3934,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1232 u96 96),Z2371,(R (R Z3966 u32 32) u96 96)⟩,⟨Z382,Z1500,(R (R Z2747 u119 119) u125 125),Z4155⟩,⟨(R Z617 u80 80),(R (R Z1900 u97 97) u109 109),(R u127 (R u123 Z3049 123) 127),(R Z617 u80 80)⟩,⟨(R Z966 u81 81),(R (R Z2112 u97 97) u109 109),Z3319,(R Z966 u81 81)⟩⟩,⟨⟨Z186,(R Z1286 u81 81),Z2435,Z4032⟩,⟨(R u65 Z449 65),(R u63 Z1571 63),(R Z2802 u114 114),(R u65 Z449 65)⟩,⟨(R Z670 u109 109),Z1974,(R u123 Z3100 123),(R Z670 u109 109)⟩,⟨Z1051,(R (R Z2195 u59 59) u171 171),Z3644,Z1051⟩⟩,⟨⟨Z277,(R u123 Z1371 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4060⟩,⟨Z522,Z1779,Z2898,Z522⟩,⟨(R Z749 u143 143),Z2019,(R u63 (R u45 Z3140 45) 63),(R Z749 u143 143)⟩,⟨(R u82 Z1113 82),Z2254,Z3909,(R u82 Z1113 82)⟩⟩,⟨⟨Z330,(R Z1441 u96 96),Z2647,Z4110⟩,⟨Z551,(R u98 Z1827 98),(R u123 Z2942 123),Z551⟩,⟨(R Z803 u32 32),Z2052,(R u63 Z3234 63),(R Z803 u32 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2283 45),Z3939,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1248,(R Z2377 u109 109),Z3975⟩,⟨(R Z404 u80 80),Z1533,(R (R Z2752 u119 119) u125 125),Z4159⟩,⟨(R u45 Z631 45),(R u34 Z1916 34),(R u127 (R u123 Z3056 123) 127),(R u45 Z631 45)⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3328,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R Z2460 u176 176),Z4039⟩,⟨Z486,(R u98 Z1735 98),(R u63 Z2811 63),Z486⟩,⟨(R Z718 u80 80),(R Z1984 u167 167),Z3111,(R Z718 u80 80)⟩,⟨Z1058,(R Z2218 u111 111),Z3774,Z1058⟩⟩,⟨⟨(R Z296 u66 66),(R u123 Z1387 123),(R (R Z2615 u59 59) u179 179),(R (R Z4067 u32 32) u96 96)⟩,⟨Z531,Z1789,(R (R Z2907 u119 119) u128 128),Z531⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2029,(R Z3200 u190 190),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2258,Z3919,(R u82 Z1120 82)⟩⟩,⟨⟨Z334,Z1447,Z2680,Z4118⟩,⟨Z558,(R u98 Z1837 98),Z2965,Z558⟩,⟨(R u82 Z910 82),Z2056,(R u63 Z3244 63),(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u45 Z2302 45) u173 173),(R (R Z3946 u32 32) u96 96),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1262,(R u63 Z2390 63),Z3979⟩,⟨(R u1 Z421 1),Z1545,(R Z2779 u50 50),Z4164⟩,⟨Z646,(R u98 Z1937 98),(R u127 (R u123 Z3063 123) 127),Z646⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3496,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4046⟩,⟨Z497,Z1746,(R u63 Z2820 63),Z497⟩,⟨Z722,Z1997,(R u63 Z3126 63),Z722⟩,⟨Z1069,Z2230,Z3866,Z1069⟩⟩,⟨⟨Z310,Z1403,Z2624,(R (R Z4074 u32 32) u96 96)⟩,⟨Z542,(R Z1794 u97 97),(R Z2911 u128 128),Z542⟩,⟨Z781,Z2041,Z3223,Z781⟩,⟨(R Z1151 u151 151),Z2265,(R (R Z3925 u32 32) u96 96),(R Z1151 u151 151)⟩⟩,⟨⟨Z341,(R Z1473 u157 157),(R Z2697 u114 114),Z4135⟩,⟨(R Z588 u140 140),(R u98 Z1841 98),Z2997,(R Z588 u140 140)⟩,⟨Z948,Z2064,(R u63 Z3265 63),Z948⟩,⟨Z1211,(R u45 Z2332 45),Z3955,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
