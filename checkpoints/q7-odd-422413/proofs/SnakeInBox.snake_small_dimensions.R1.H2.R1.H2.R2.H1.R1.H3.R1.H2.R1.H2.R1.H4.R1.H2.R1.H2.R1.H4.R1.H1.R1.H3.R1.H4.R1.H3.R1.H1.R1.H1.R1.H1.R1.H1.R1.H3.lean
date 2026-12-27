import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1948666 : Store4 := (node (node (node (node (node (lf 155655) (lf 3825639475) (lf 131407277777063) (lf 85771570872336)) (node (lf 100615985504407) (lf 35738222026781) (lf 64329148424243) (lf 123156980039726)) (node (lf 18144022470681) (lf 130856783577295) (lf 1139548161054703836) (lf 133055269191766)) (node (lf 15772016813) (lf 136904298930329) (lf 3522881) (lf 15772016813))) (node (node (lf 95118293082253) (lf 3825655859) (lf 1925227) (lf 138548129792016)) (node (lf 1269787) (lf 139100906021037) (lf 136355885498548) (lf 138550679928886)) (node (lf 53330676293649) (lf 53331750363153) (lf 3350935) (lf 128658296356966)) (node (lf 12685025453) (lf 53332555817045) (lf 3162451) (lf 12685025453))) (node (node (lf 113261375897743) (lf 66524816023577) (lf 131957302050988) (lf 86871887822876)) (node (lf 119859250970779) (lf 106115557171361) (lf 8121131097) (lf 119859653066816)) (node (lf 8265006124671624741008) (lf 6241853525) (lf 3408159) (lf 8265006124671624741008)) (node (lf 35737416622121) (lf 138553297944732) (lf 3514795) (lf 35737416622121))) (node (node (lf 1220629) (lf 136902151184537) (lf 1657386792527921200) (lf 102265185058846)) (node (lf 17044242358287) (lf 7047159881) (lf 16980598971) (lf 2031736)) (node (lf 1384489) (lf 14899929238) (lf 3522863) (lf 1384489)) (node (lf 132504104607913) (lf 12986944727638820388896) (lf 3309941) (lf 132504104607913)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 130857454854310) (lf 102264245534736)) (node (lf 117658348617879) (lf 68723839311925) (lf 137455330025650) (lf 102266795671606)) (node (lf 18144022437905) (lf 1071978771065200782) (lf 1139544861982818492) (lf 126458467762266)) (node (lf 128655344124076) (lf 1794139) (lf 3227973) (lf 128655344124076))) (node (node (lf 25840603766799) (lf 3691307031) (lf 16040960235) (lf 105563317338136)) (node (lf 50029859676187) (lf 106115557073053) (lf 991335) (lf 117660227125306)) (node (lf 106113677910169) (lf 123709085573265) (lf 3547567) (lf 138553901154406)) (node (lf 15906218125) (lf 51133398294557) (lf 3277145) (lf 15906218125))) (node (node (lf 97316511015049) (lf 136901614297269) (lf 16175194343) (lf 1277980)) (node (lf 85837127663781805736280084) (lf 106115490054304) (lf 8120901689) (lf 131954281152576)) (node (lf 1482925) (lf 5973401683) (lf 3178789) (lf 1482925)) (node (lf 62125695688721) (lf 15101321423) (lf 3359083) (lf 62125695688721))) (node (node (lf 12080840853) (lf 172627352576050) (lf 132507057856721) (lf 117658348077086)) (node (lf 1288047087694561294) (lf 58829174300683) (lf 16846250203) (lf 123159127523406)) (node (lf 7046897705) (lf 66526963769431) (lf 3309881) (lf 7046897705)) (node (lf 1466419) (lf 12986944727638820388896) (lf 3309943) (lf 1466419)))) (node (node (node (lf 11275468937) (lf 12148170901) (lf 136905372803303) (lf 117657408552976)) (node (lf 101715631349911) (lf 95509714816837451367415836) (lf 68727597867123) (lf 117659958689846)) (node (lf 53330676293663) (lf 53331750412361) (lf 16779165918) (lf 136354072559706)) (node (lf 1417261) (lf 1558295504352788506) (lf 3293511) (lf 1417261))) (node (node (lf 25840603750407) (lf 100617327796375) (lf 68727060930667) (lf 119856968712216)) (node (lf 50029859659795) (lf 9298010295745849426076) (lf 942167) (lf 128655343566906)) (node (lf 106113677893785) (lf 131956429430928) (lf 3490065) (lf 138554169589866)) (node (lf 166029477404686) (lf 68725987057741) (lf 3539291) (lf 166029477404686))) (node (node (lf 114910844690577) (lf 101717107875993) (lf 16040943823) (lf 123155772080156)) (node (lf 121506840682651) (lf 696397) (lf 136904835801273) (lf 1687630)) (node (lf 56628540203047) (lf 5839151127) (lf 3309861) (lf 56628540203047)) (node (lf 106114751783081) (lf 14967070879) (lf 3309933) (lf 106114751783081))) (node (node (lf 17044108140551) (lf 12685107379) (lf 1085498367919587536) (lf 128653464518686)) (node (lf 88521357582479) (lf 6241755211) (lf 1711436585663037532) (lf 133054732320846)) (node (lf 15637749927) (lf 53332287332377) (lf 3506491) (lf 15637749927)) (node (lf 102816619602099) (lf 123709890961569) (lf 3219847) (lf 102816619602099)))) (node (node (node (lf 15944059559947) (lf 12685058197) (lf 136355549880550) (lf 128652524994576)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 139104933028083) (lf 128655075131446)) (node (lf 53328528777233) (lf 62127843434513) (lf 3227907) (lf 131956428636256)) (node (lf 1450157) (lf 1126021967399051418) (lf 3457359) (lf 1450157))) (node (node (lf 113811198828687) (lf 100617260679318) (lf 139104396091627) (lf 131951596797976)) (node (lf 120409073885339) (lf 1441187618913452064) (lf 712759) (lf 138550948364346)) (node (lf 123708011454617) (lf 12470512451469814947858) (lf 3391773) (lf 136355683172466)) (node (lf 131403519221927) (lf 139103053766813) (lf 3408225) (lf 131403519221927))) (node (node (lf 3422724115) (lf 136902151184565) (lf 16040714415) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 12027736546106405347334) (lf 136904768684216) (lf 1884262)) (node (lf 127005875314855) (lf 14899937495) (lf 3359023) (lf 127005875314855)) (node (lf 106114751766673) (lf 8265145767599913156766) (lf 3457393) (lf 106114751766673))) (node (node (lf 30238650327047) (lf 1126003273486450842) (lf 1085497268139327664) (lf 138549069316126)) (node (lf 999887088878043286) (lf 1504246261309063238) (lf 139105067245757) (lf 123159664394326)) (node (lf 15637881001) (lf 103972048106303450790821912) (lf 3375425) (lf 15637881001)) (node (lf 102266796671155) (lf 1892455) (lf 3506557) (lf 102266796671155))))) (node (node (node (node (lf 155659) (lf 4094074931) (lf 15973810407) (lf 86871082516496)) (node (lf 118209782161559) (lf 68723839311931) (lf 138005152948403) (lf 131953073193006)) (node (lf 18144022470673) (lf 122059751022734) (lf 1139548161054703804) (lf 136353804124246)) (node (lf 15772115117) (lf 136354476007638) (lf 3547567) (lf 15772115117))) (node (node (lf 11543904397) (lf 31339772698647) (lf 199018853261410) (lf 85772107743256)) (node (lf 17044376608787) (lf 139100906021021) (lf 138554908754100) (lf 105565599039546)) (node (lf 88521357631641) (lf 62128917192721) (lf 3416479) (lf 131956831289446)) (node (lf 15906250925) (lf 53332555817037) (lf 3277139) (lf 15906250925))) (node (node (lf 1187857) (lf 94300641405253634983526424) (lf 138554371817644) (lf 100066027552796)) (node (lf 1286173) (lf 106115557105825) (lf 8121131065) (lf 123158187999296)) (node (lf 160532187676712) (lf 7852466261) (lf 3473695) (lf 160532187676712)) (node (lf 26941189333009) (lf 138553499295900) (lf 3539297) (lf 26941189333009))) (node (node (lf 15944596496403) (lf 136901614182553) (lf 1657386792527724592) (lf 105563719991326)) (node (lf 10551681742394114621454) (lf 50033081294923) (lf 16846315755) (lf 2064508)) (node (lf 3288670247) (lf 1777753) (lf 3162419) (lf 3288670247)) (node (lf 132503030800529) (lf 1585320401323098144) (lf 3342709) (lf 132503030800529)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 15973802150) (lf 105562780467216)) (node (lf 1253401) (lf 35738221912093) (lf 16376553650) (lf 105565330604086)) (node (lf 35736342749209) (lf 130856783569038) (lf 2056431) (lf 128657491050586)) (node (lf 15704899756) (lf 1558296054712647754) (lf 3260741) (lf 15704899756))) (node (node (lf 43432789811215) (lf 101717107957927) (lf 16846266603) (lf 1245208)) (node (lf 50029725442067) (lf 139101174472877) (lf 991319) (lf 119859250413626)) (node (lf 106113677910161) (lf 132505178595473) (lf 3383707) (lf 131957099724906)) (node (lf 1433647) (lf 51133398229021) (lf 3359067) (lf 1433647))) (node (node (lf 97317584773263) (lf 106115288719529) (lf 16175194319) (lf 113260167282716)) (node (lf 85837127663781805736280076) (lf 106115489988768) (lf 13872496542763149099064) (lf 133053792796736)) (node (lf 12081004712) (lf 5973401671) (lf 3195173) (lf 12081004712)) (node (lf 62126769446929) (lf 15101321375) (lf 3391851) (lf 62126769446929))) (node (node (lf 12080873621) (lf 1414163272303001626) (lf 132507057856689) (lf 119857371365406)) (node (lf 1288046537603203086) (lf 12175256455500821782538) (lf 16846250171) (lf 126457662455886)) (node (lf 11879653543) (lf 53332287348761) (lf 3359035) (lf 11879653543)) (node (lf 32439284441139) (lf 123710025212065) (lf 3424633) (lf 32439284441139)))) (node (node (node (lf 11275534473) (lf 16443154611) (lf 132506789404841) (lf 119856431841296)) (node (lf 119307817394327) (lf 106115557187765) (lf 68727597867093) (lf 119858981978166)) (node (lf 18143888220177) (lf 44535523123217) (lf 3162371) (lf 138553095848026)) (node (lf 4094042157) (lf 122610379350171) (lf 3342663) (lf 4094042157))) (node (node (lf 43433863667727) (lf 101167352135846) (lf 62129722712109) (lf 123155503644696)) (node (lf 32437673615371) (lf 9298023808193998979228) (lf 942135) (lf 131953878499386)) (node (lf 106113677893777) (lf 50033618231379) (lf 3522833) (lf 133057014022256)) (node (lf 1360113478899384334) (lf 68725987057693) (lf 3244381) (lf 1360113478899384334))) (node (node (lf 6493974569610265067656) (lf 136901614297257) (lf 16040943791) (lf 126454307012636)) (node (lf 121506572230805) (lf 178126521466952) (lf 136905574121688) (lf 1753174)) (node (lf 10847144912192706764806) (lf 5839052823) (lf 3326245) (lf 10847144912192706764806)) (node (lf 132503030849705) (lf 14967038159) (lf 3285391) (lf 132503030849705))) (node (node (lf 30238650343447) (lf 138001394393267) (lf 1085498367919587504) (lf 131951999451166)) (node (lf 122606352326807) (lf 7315529805) (lf 1711436585663037500) (lf 136353267253326)) (node (lf 12416589993) (lf 66526963769417) (lf 3522875) (lf 12416589993)) (node (lf 133602945179827) (lf 123709622460577) (lf 3375485) (lf 133602945179827)))) (node (node (node (lf 24740957921293) (lf 16443220149) (lf 131957033582760) (lf 131951059927056)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 136905641320629) (lf 131953610063926)) (node (lf 53330676293661) (lf 62128917192781) (lf 3260675) (lf 133055940280416)) (node (lf 1548461) (lf 137453719216282) (lf 3490127) (lf 1548461))) (node (node (lf 95668115996815) (lf 1515577) (lf 132507057873069) (lf 133051108442136)) (node (lf 120409073901723) (lf 1441187618913386528) (lf 13798705061769037660214) (lf 1572928)) (node (lf 123708011454609) (lf 5973385299) (lf 3490077) (lf 138554706460786)) (node (lf 1071953480082833550) (lf 139103322218653) (lf 3440993) (lf 1071953480082833550))) (node (node (lf 1812127763) (lf 136901614280857) (lf 8855513644349823500462) (lf 136349911810076)) (node (lf 8117414155484147122316) (lf 12027736550504451858438) (lf 16980599027) (lf 1917034)) (node (lf 127005875364007) (lf 122060287959190) (lf 3408175) (lf 127005875364007)) (node (lf 132504104607917) (lf 1843297) (lf 3482023) (lf 132504104607917))) (node (node (lf 47830836371463) (lf 1548349) (lf 1990771) (lf 105564793733166)) (node (lf 999887088878010510) (lf 1504246261309063182) (lf 139104664527069) (lf 126458199326806)) (node (lf 15637749897) (lf 136904298930391) (lf 3408193) (lf 15637749897)) (node (lf 133053122248883) (lf 7047274567) (lf 3539325) (lf 133053122248883))))) (node (node (node (node (lf 141838208024582) (lf 7852171315) (lf 130857454854310) (lf 95667175669776)) (node (lf 118209782210711) (lf 68723570860061) (lf 16779215091) (lf 136351119769646)) (node (lf 35736342749213) (lf 130855844044942) (lf 1139548161054572732) (lf 138552827412566)) (node (lf 15772115119) (lf 123159866687640) (lf 3178821) (lf 15772115119))) (node (node (lf 1171471) (lf 3825655847) (lf 199018853261386) (lf 86871619387416)) (node (lf 17044376608779) (lf 106115557138589) (lf 138555110105268) (lf 1523770)) (node (lf 106113677910173) (lf 101553901283135817486237712) (lf 3482023) (lf 133056342933606)) (node (lf 12684992653) (lf 68725987057755) (lf 3359063) (lf 12684992653))) (node (node (lf 82209907356971112272592904) (lf 106115288719541) (lf 138554573168812) (lf 102265050841116)) (node (lf 33537051025421) (lf 869298094524989600) (lf 8121032793) (lf 126456722931776)) (node (lf 1417385) (lf 7852433429) (lf 3490079) (lf 1417385)) (node (lf 35737416622097) (lf 15101321435) (lf 3309923) (lf 35737416622097))) (node (node (lf 29139004497941) (lf 1531963) (lf 1657386792259289136) (lf 1294366)) (node (lf 1288047087694594070) (lf 58829174317131) (lf 16846315739) (lf 117661569302606)) (node (lf 3825541159) (lf 53332287348821) (lf 3326259) (lf 3825541159)) (node (lf 132504104607889) (lf 1585320401323032608) (lf 3162487) (lf 132504104607889)))) (node (node (node (lf 40133852274697) (lf 12416622771) (lf 1908841) (lf 1179664)) (node (lf 48929945346069) (lf 68723839311917) (lf 16779206834) (lf 1490998)) (node (lf 53328528793625) (lf 1712209) (lf 2056415) (lf 131956025983066)) (node (lf 15704998060) (lf 1558296054712647706) (lf 3293509) (lf 15704998060))) (node (node (lf 43433863553039) (lf 101717107957911) (lf 137454927315179) (lf 113259898847256)) (node (lf 50031738724379) (lf 139101174472861) (lf 991287) (lf 123157785346106)) (node (lf 123708011454623) (lf 132506252353681) (lf 3178765) (lf 133056611369066)) (node (lf 1360113478899384334) (lf 68725718605853) (lf 3391835) (lf 1360113478899384334))) (node (node (lf 114910844559503) (lf 106115288719513) (lf 16175194287) (lf 117658213859356)) (node (lf 88521223397525) (lf 106115221553312) (lf 136905641238745) (lf 136352327729216)) (node (lf 1368103) (lf 5973401623) (lf 3227941) (lf 1368103)) (node (lf 106114751783085) (lf 14967070935) (lf 3539307) (lf 106114751783085))) (node (node (lf 1237015) (lf 172627352576026) (lf 132507057660081) (lf 123155906297886)) (node (lf 88521357615255) (lf 12175328513094859710474) (lf 16846119099) (lf 128656685744206)) (node (lf 12416524455) (lf 66526426882073) (lf 3391803) (lf 12416524455)) (node (lf 63225878470707) (lf 123710025179297) (lf 3449251) (lf 63225878470707)))) (node (node (node (lf 1006739467) (lf 12685090997) (lf 136904835915945) (lf 123154966773776)) (node (lf 101715631349909) (lf 106115557187757) (lf 68727597867061) (lf 123157516910646)) (node (lf 35736342732825) (lf 62128917192783) (lf 3187075) (lf 126458870415456)) (node (lf 7315267629) (lf 137453853442267) (lf 3162443) (lf 7315267629))) (node (node (lf 113810124972175) (lf 101167352135830) (lf 68726792478765) (lf 126454038577176)) (node (lf 50029859659787) (lf 1581121) (lf 843863) (lf 133053390143546)) (node (lf 123708011454621) (lf 63228026216531) (lf 3178773) (lf 136355548954736)) (node (lf 166029410222094) (lf 105181121517887267174711324) (lf 3318163) (lf 166029410222094))) (node (node (lf 7674638256168252833928) (lf 136901614297241) (lf 16040911055) (lf 128653330300956)) (node (lf 121508719763613) (lf 56630687948871) (lf 136905574121656) (lf 1785946)) (node (lf 100617059377319) (lf 12617969311018801217558) (lf 3211559) (lf 100617059377319)) (node (lf 106114751783057) (lf 14967038111) (lf 3375473) (lf 106114751783057))) (node (node (lf 47830836387863) (lf 16845873339) (lf 1085498367919390896) (lf 133051511095326)) (node (lf 122606218043535) (lf 5436448781) (lf 1711436585662906428) (lf 138552290541646)) (node (lf 11879653513) (lf 53332287234073) (lf 3277117) (lf 11879653513)) (node (lf 133603213615283) (lf 1013431976714698912) (lf 3391869) (lf 133603213615283)))) (node (node (node (lf 9887797121270329483274) (lf 9002857885867424759956) (lf 136355080093864) (lf 133050571571216)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 139104664576181) (lf 133053121708086)) (node (lf 53328528744465) (lf 53331750395921) (lf 3293443) (lf 136354475212896)) (node (lf 1417357) (lf 137453853434010) (lf 3539279) (lf 1417357))) (node (node (lf 113260302041231) (lf 66524816023607) (lf 139104127639725) (lf 136349643374616)) (node (lf 119857371906203) (lf 1441187618644951072) (lf 2039929) (lf 113262583201856)) (node (lf 8264866511433774596240) (lf 7852433491) (lf 3522845) (lf 138555109113976)) (node (lf 1450033) (lf 138553499295962) (lf 3473761) (lf 1450033))) (node (node (lf 3422773267) (lf 106115288604825) (lf 1974385) (lf 138548935098396)) (node (lf 1302559) (lf 5973286983) (lf 16980599019) (lf 1966192)) (node (lf 100067236446375) (lf 14497276054) (lf 3457327) (lf 100067236446375)) (node (lf 132503030833297) (lf 53332555800657) (lf 3506545) (lf 132503030833297))) (node (node (lf 47832447049751) (lf 35738222026805) (lf 7852679251) (lf 1425454)) (node (lf 999886538786652302) (lf 1504246261309030414) (lf 139104664527037) (lf 128657222615126)) (node (lf 8560118009301034123400) (lf 123709622509721) (lf 3473729) (lf 8560118009301034123400)) (node (lf 133053390684339) (lf 7047274535) (lf 3383707) (lf 133053390684339))))) (node (node (node (node (lf 1543626759) (lf 4094107701) (lf 15571148966) (lf 100065222246416)) (node (lf 100066162573463) (lf 35738221977629) (lf 137455330025650) (lf 138550143057966)) (node (lf 53328528793629) (lf 1071978771065200782) (lf 1139548160517701820) (lf 123159932829786)) (node (lf 12483674284) (lf 136354476007576) (lf 3195205) (lf 12483674284))) (node (node (lf 43431850270727) (lf 3825655831) (lf 199018786078794) (lf 102264782405656)) (node (lf 32437673631771) (lf 139101174472885) (lf 991347) (lf 113262180548666)) (node (lf 88521357598865) (lf 132506252353743) (lf 3514795) (lf 136354877866086)) (node (lf 15906349229) (lf 53332555816989) (lf 3211609) (lf 15906349229))) (node (node (lf 82209907429036952849072140) (lf 101717107974297) (lf 16175194347) (lf 105563585773596)) (node (lf 85837127537679366701088780) (lf 106115490054320) (lf 8121032761) (lf 128655746220096)) (node (lf 1482921) (lf 1761367) (lf 3522847) (lf 1482921)) (node (lf 62126769446959) (lf 15101321431) (lf 3342691) (lf 62126769446959))) (node (node (lf 10182981059645284720658) (lf 1414163272303001626) (lf 132507192074417) (lf 113260301500446)) (node (lf 1288047087694594062) (lf 58829979639883) (lf 16846315707) (lf 119860592590926)) (node (lf 7046766631) (lf 53332287348809) (lf 3211577) (lf 7046766631)) (node (lf 8855234388183685070992) (lf 1585320401054597152) (lf 3252619) (lf 8855234388183685070992)))) (node (node (node (lf 10201727113) (lf 12685058227) (lf 66528037642343) (lf 113259361976336)) (node (lf 88520954929289) (lf 68723839311901) (lf 2007157) (lf 113261912113206)) (node (lf 53328528793617) (lf 53331750412365) (lf 1958111) (lf 133055537627226)) (node (lf 15704998062) (lf 1558296054712582170) (lf 3342661) (lf 15704998062))) (node (node (lf 25840603750411) (lf 101717107859607) (lf 1941613) (lf 117657945423896)) (node (lf 32437673615379) (lf 9298023808194401697964) (lf 942183) (lf 126456320278586)) (node (lf 88521223381137) (lf 123159329751184) (lf 3244301) (lf 136355146301546)) (node (lf 166029477404710) (lf 68725987057749) (lf 3490139) (lf 166029477404710))) (node (node (lf 114909770817673) (lf 136902151184567) (lf 16040943847) (lf 119857237147676)) (node (lf 103914654638235) (lf 630857) (lf 136905641107641) (lf 138551351017536)) (node (lf 30239724216359) (lf 5839151175) (lf 3260709) (lf 30239724216359)) (node (lf 132503030849709) (lf 14967070927) (lf 3244397) (lf 132503030849709))) (node (node (lf 17044108140563) (lf 172627285393434) (lf 132506789224625) (lf 126454441230366)) (node (lf 122606352326811) (lf 5436448843) (lf 2072701) (lf 131955220676686)) (node (lf 11342766217) (lf 66526963769429) (lf 3473723) (lf 11342766217)) (node (lf 11289920813158069854226) (lf 123710025113761) (lf 3187075) (lf 11289920813158069854226)))) (node (node (node (lf 1812062219) (lf 16443187381) (lf 136905372803241) (lf 126453501706256)) (node (lf 119309428072601) (lf 106115557187741) (lf 13724918087124272185396) (lf 126456051843126)) (node (lf 53328528777241) (lf 53331750412305) (lf 3195139) (lf 128657893703776)) (node (lf 7315365933) (lf 1126021967399051418) (lf 3359055) (lf 7315365933))) (node (node (lf 113811198713999) (lf 101167352037526) (lf 13429734148749316948012) (lf 128653061865496)) (node (lf 50031738740763) (lf 35738222010417) (lf 843831) (lf 136351925076026)) (node (lf 106113677861009) (lf 50033618214931) (lf 3211543) (lf 138554572243056)) (node (lf 11879702695) (lf 139103322218715) (lf 3375457) (lf 11879702695))) (node (node (lf 1543675923) (lf 106115288703129) (lf 16040911023) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 56630151012359) (lf 136905573990584) (lf 1835104)) (node (lf 127005338443943) (lf 122610110881943) (lf 3309863) (lf 127005338443943)) (node (lf 132504104607919) (lf 14966972575) (lf 3408241) (lf 132504104607919))) (node (node (lf 30238650327059) (lf 12550824091) (lf 1085498367650955440) (lf 136350046027806)) (node (lf 720663361889681550) (lf 1695823) (lf 1711436585126035516) (lf 119861129461846)) (node (lf 15637815465) (lf 66526963769369) (lf 3350935) (lf 15637815465)) (node (lf 133603213631667) (lf 194621209362531) (lf 3416479) (lf 133603213631667)))) (node (node (node (lf 9887797121271134789642) (lf 1499191) (lf 136355549880488) (lf 136349106503696)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 139104933028021) (lf 136351656640566)) (node (lf 53330676293657) (lf 62128917192777) (lf 3326211) (lf 138553498501216)) (node (lf 1941677) (lf 1810525) (lf 3211601) (lf 1941677))) (node (node (lf 113261375783055) (lf 66524816023593) (lf 139104396091565) (lf 138548666662936)) (node (lf 119859250954395) (lf 106115557171377) (lf 8121131113) (lf 117660629778496)) (node (lf 8265006124671624773776) (lf 5704933397) (lf 3359007) (lf 8265006124671624773776)) (node (lf 35737416622125) (lf 123160135155868) (lf 3490145) (lf 35737416622125))) (node (node (lf 5570453523) (lf 136902151184553) (lf 1657386792527921232) (lf 100066161770526)) (node (lf 18144022454287) (lf 5973352521) (lf 16980599003) (lf 1982578)) (node (lf 126455515512999) (lf 122060287959190) (lf 3506479) (lf 126455515512999)) (node (lf 106114751733905) (lf 1585320401323098192) (lf 3539313) (lf 106114751733905))) (node (node (lf 84023517546404981246148614) (lf 35738222026797) (lf 7852679219) (lf 117659421818926)) (node (lf 1318945) (lf 1504245711217672206) (lf 139104664395965) (lf 131955757547606)) (node (lf 12550791341) (lf 136903762043033) (lf 3506497) (lf 12550791341)) (node (lf 1482805) (lf 6912794663) (lf 83572547584016) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a0630a81c90d01 0x72e0e481cb0cf5 0x72c30281c70c15 0x18162fe853e8397) (w 0x103c38e467b8af2 0xddc31a473f8e2a 0x1d0e2fe85788e83 0x1cd438c83770c71)) (q (w 0x160629485808e8b 0x1d0639387410e29 0x151415e85270afd 0x1d2605082788e8f) (w 0x15622f5c5ed0bd5 0x4441f345ed8bfa 0x1d3630285b68e97 0x17f42b5474f81d2))) (q (q (w 0x1d4613685b70ad7 0x1d4e39183230c2d 0x107a3a1c7430ab1 0x17f42ea475582e2) (w 0x1d6629485468eaf 0x1752298c5c10a61 0x1d760d7875b8bda 0x195a3afc1c70579)) (q (w 0x150a3b0c70d074e 0x8d23b1c55d0bb6 0x4741f3476580da 0x12ac37d47678646) (w 0x12d438147698952 0x39a3b5c7690e4e 0x1dbe088876d816e 0x1dc625584b90d3d)))) (q (q (q (w 0x1dc438184ad0d21 0x12a425686968ee7 0x1a7c25b87268eeb 0x48c32647758eea) (w 0xddc37b862f074e 0x3fc1f383e506d2 0x15242f785628eef 0x12922b1c14303de)) (q (w 0x9ec3a44779842e 0x15e42a182b901ce 0x15642ae852b0a4a 0x156610681f88a57) (w 0x1d261e5812d01f5 0x13623bdc43908e1 0x1264244477d86fe 0x1e0621c842c8eff))) (q (q (w 0x1e0e15d867b01d1 0x1e1636782970d71 0x1a8a3c3c2570295 0x1a8e3c282ad0546) (w 0x1e162fa85f70b71 0x15fc3c4c5c10b7d 0x16623c6c3e50f17 0x78416645998bb6)) (q (w 0x166e2e0859a8bb7 0xa9c0a5478f8abe 0x1e4e3a683e48f23 0x17dc2bd40e381c6) (w 0x17f42d547958bea 0x1b523cbc5b70b57 0x149c2b847998172 0x1e762fb856c8f37))))) (q (q (q (q (w 0x1e6c2d7479f8a82 0x1e663cc86a48b5f 0xac23cdc78d0575 0x14842c747a18342) (w 0xb2a3d1c55305a6 0x1e9615585070346 0x15723d3c25d0f0d 0x7a4135455d8a4a)) (q (w 0x16962fe85a48f53 0x1eae38284ab0e79 0x177a29fc7570a7d 0x19a23abc4650a52) (w 0x15823d6c65f0972 0x8f438147af8a52 0x17d23d8c6bf0d22 0x149c2a245f58bee))) (q (q (w 0x15161bf84d68a4f 0x152a3d9c1710295 0x159e0a185670be2 0x52a3dac2950f4d) (w 0x161416947b7839a 0x1eee15582ca8f73 0x1ef635484ab0d6d 0x1efe33484ab0ced)) (q (w 0x1f0632f84ad0ced 0x14860a185210aa5 0x1eda2a9c49909ad 0x66416347b783a2) (w 0x126c3d947c3852a 0x16da3e2c4d709b2 0xf943e3c1b30bda 0x1f2e3c582ba8f93)))) (q (q (q (w 0x1f3636684a70d95 0x1f3e34584ad0d99 0xfa23e8c1d7058d 0x119431c47d38f0a) (w 0x1f5e26f85108fab 0x165a3ecc3c90a21 0x1f6e2db85978bfa 0x1cda3eec5f70b59)) (q (w 0x150a3efc7290822 0x1f8e17e87e18b32 0x1f9637f84110df5 0x1eee0a587b70f75) (w 0x136410d81770295 0xb2a3f3c1a109ae 0x1fae15587e983b6 0xb2416683810fcd))) (q (q (w 0x3a23f3c24d0272 0x83c11947ed8fc6 0x19723f7c15b0f6e 0x194a3f8c2830502) (w 0x1ad23f9c6af0502 0x3a23fac6590502 0x159c12147478e8e 0x1ae108806a8acf)) (q (w 0x1fde32880a90e0d 0x1fe60d9876301d1 0x7f23fdc41d08e5 0x6ea3fec2130906) (w 0x1c023ffc15503a2 0x194a400c4b5095e 0x200e357866f014e 0x1c1a402c5250bb1)))))) (q (q (q (q (q (w 0x201e328871f075a 0x9b22e4c5fd0b91 0x71415e45fd850a 0x202e2b682689013) (w 0xae2221c44308e5 0x854158480d8f2a 0x83410a8278901f 0x204e2f785129023)) (q (w 0x20560a180050a92 0x205e0d887430575 0x144e28a85130009 0x175a28ac7c30315) (w 0x123c27945d78bea 0x206e2ae81ae9033 0x156a40ec1990319 0x6ea40fc56d0bee))) (q (q (w 0xac4163481d903a 0x51c411c1e11043 0x14a42b94825828a 0x15ce14284f48a53) (w 0x209e0c3819f0859 0x11d2414c56b0be5 0x8f415e482b865e 0x1764292857c905b)) (q (w 0x140621c85008a4b 0x172a2ecc1ed04d5 0x92c16345cb8bee 0x11b62368440905f) (w 0x148c13d856d04d9 0x20c621785068adb 0x6c2419c52904d1 0x17bc2d0475b8eb6)))) (q (q (q (w 0x165241ac5850b43 0xbac2c285958bde 0x71430d42eb85a6 0x6ac0e386838d06) (w 0x1a0e0e58682906f 0xe7241cc43109ed 0x10c4231483b89ca 0x20fe22a830a907b)) (q (w 0x202a420c4550601 0x85c25145238a46 0x134a405c4d309b2 0x106a421c40d091e) (w 0x211626984d702f2 0x118a423c17709b1 0x67c22248498eb6 0x15740d8484b885a))) (q (q (w 0x724427c56f109b 0xe4185485184da 0xc9c180403988b2 0x13ac21648538896) (w 0x100c0b8815c90ab 0x1d5c2b048578816 0xb3410a82ca8ac3 0x1440985848eaf)) (q (w 0x86c252458585a6 0x5cc0a5481389fe 0x216e414826890b3 0xd6242ec37b06bd) (w 0x7dc11c485f86f6 0x218e20684d490c3 0x914432c15f0465 0x1e8c0a14867828e))))) (q (q (q (q (w 0xb340d082c88f47 0x21ae1db839490d3 0x21b637b80ad0c99 0xf9a3e5c7cb07c5) (w 0x17042ee486f8646 0x21c61b583e28bbb 0x394439c74d07c5 0x21de03a80e490eb)) (q (w 0x139c43cc1f70919 0x21f62fb854090f7 0x9b243fc15b0815 0x29c43b88818f3e) (w 0x221614782b89107 0x214a443c1e108e5 0x104423b48538792 0x2dc07248898a1e))) (q (q (w 0x22361a683e29117 0x1a82447c1310591 0x21f42d648918506 0x2dc1c7888b0b5b) (w 0xcdc199858490fb 0xb9c054838e8667 0x22563a683e69127 0xac18b889781ce)) (q (w 0x226e05380e49133 0x188a44ec4e70a21 0x15244fc5ff0206 0xf4c1b048a18026) (w 0x22961d2838e9147 0x1e5e1c6879707c5 0x12222dfc5dd0b7d 0x225407245dd83d2)))) (q (q (q (w 0x22a618883e6914f 0xb32455c37707c5 0x5ac0af48ad83be 0x22c615682c8915f) (w 0xb4a459c297111d 0xab4447458f8b1e 0x1e563ca84f6916b 0x221245bc74d01c9)) (q (w 0xb3245cc5c30b02 0xc3418048bb826e 0x22fe142826a917b 0x39a460c1390591) (w 0xc5423148c38e9a 0x8cc0a3815e918b 0x23260b98236918f 0x232e20a81590809))) (q (q (w 0x233624d81f3090d 0x13c22c4c58905a5 0x102a467c45f0bae 0x134a3aac4030eaa) (w 0x2dc13744d38822 0x234e0b8841a91a3 0xe1a46ac0b7071d 0x235e1ac83610106)) (q (w 0x12922c6c58d05a5 0x2366242848d0426 0x160c036854701d1 0x20d641a82d28a8f) (w 0xb1a45cc8b907c5 0x104423848db84f6 0x237e227842c91bb 0x39a470c02b01cd))))))) (q (q (q (q (q (q (w 0x135a3f1c02b0fc6 0xf3441d48e3849e 0x21061e9884091cb 0xe2341c2b50d05) (w 0xafc3f7403987ae 0x1fbe1e48300857f 0x1228ec51d0009 0x145c002451f8a3e)) (q (w 0x146628c80048a2f 0x50a002c51b0009 0x152c0a1451b8a92 0x152e2a681428a93) (w 0x50a2a6c54f0285 0x161c16941438aa2 0xb4e2c582d28a9f 0x12ea2a8c5e90975))) (q (q (w 0x17dc29c44bb8bca 0x14ee2e0853a8a73 0x14f2299c5830a65 0x17bc25d453d8b06) (w 0x145e2f885168977 0x153a2a4c5f10a91 0x179c28c454f8be2 0x152e2f3854a8a33)) (q (w 0x122c1c5e70b11 0x174c2a640058ba6 0xb4e2e982d28a9b 0x14722c3c5b50b21) (w 0x16d42c6451d8b6a 0x15962bb85648b13 0x220a28fc5770a3d 0x43c44c45778202)))) (q (q (q (w 0x163605688be8b17 0x9e22c8c82909e5 0xac416445b5817a 0x174e3f080e68b83) (w 0x112428842ff85fe 0xa3614685208bcb 0x224a290c2a90595 0x1e5415d45e7875a)) (q (w 0x17be25284888bd3 0xbea2ebc5d709e5 0x174e01583190ba6 0x17a22f8c0a910ed) (w 0x11c423b842f037a 0xa6428344718822 0xd6e041835a8bd3 0x12122fbc16b0465))) (q (q (w 0x17d427a4795891e 0x9c16b82fc9107 0xb5e2f984f4804f 0xe32441c8830a81) (w 0x10bc23a48998b5a 0x12041c648bf89ee 0x11d2240c4f50b1a 0x10bc21648e78876)) (q (w 0x23ae036835e91d3 0x1742476c1e90ec9 0x17460cb84370b12 0x1192477c0250615) (w 0x6840f348f1837a 0xb2a479c2cd0592 0x117a47ac1db052a 0x114428848f78862))))) (q (q (q (q (w 0x2b424048f98792 0xeb41c64481875a 0x86c28348fb8152 0x23fe126888e91fb) (w 0xe2a41ac8350671 0x2416d490185ce 0x240e21884f08013 0x9e221bc5cf086d)) (q (w 0x79416545cf8426 0xbec00482f8920b 0xbe622784028013 0x121a483c1e508ed) (w 0x56411b449d893a 0x8fe11f81429213 0xed62c185b30769 0xf8a2c1c4470ef5))) (q (q (w 0xf8a2d9c4f50f0a 0x240a3bdc2b90f16 0x1ac04e49038922 0x243624784869217) (w 0x62a487c79301c9 0x60c22249118332 0x7dc119485590aa 0x119420682f89227)) (q (w 0x226644c80e485f3 0xae248ac3b307c9 0x79416649178476 0x246e24784d49233) (w 0x17d415c84f50476 0xf942e185b90b02 0x11c62088471061a 0x13da48ec24f058d)))) (q (q (q (w 0xecc14283e50f0a 0x247e0f284748f0b 0x8e411b820d03f9 0x248e1b184d69243) (w 0x1442492c44f0a21 0x9841664927888e 0x24ae0cd85069253 0xaea496c26109b1)) (q (w 0x92426a492f8506 0xa742824931893e 0x210c22f4933893e 0x17d42de880509e2) (w 0x92426b48438b72 0xa6c0f88278926b 0x24e610d84a2926f 0x128a49dc25309b1))) (q (q (w 0x144249ec41b028e 0xa0c3e5493f89d6 0x250618684768f97 0x24d207bc0a101ed) (w 0x203427a49358936 0x11c61418470901b 0x23da4a1c1f704f1 0x10fc28148f7862a)) (q (w 0x251e14a82c6928b 0x12024a4c1f710c9 0x5dc20d4481850a 0x253622a84029297) (w 0xbb63dc859505d9 0x165620b841102bd 0x253e109821b04f1 0x3a24a8c5bf08c5)))))) (q (q (q (q (q (w 0x124427a495380da 0x255e03e80e892ab 0x11824acc2010ac5 0x1354163840d037a) (w 0x257609982c892b7 0x125a4afc24f0591 0x10222f0c5890bc2 0xd0c2f04961881a)) (q (w 0x13dc278820b12c7 0x259627189248417 0x143c4b3c4110805 0x25ae2df83e692d3) (w 0x13624b6c36907cd 0x11924b7c41504c6 0xc8c43789718b7e 0x16be2d7826c92e7))) (q (q (w 0x8ca4bac07501d1 0x127c26b497783d2 0x25ee039887c92f3 0xb1a4bec25f09b1) (w 0x6640f3497f837a 0x260e25184d49303 0x11444c2c4e30a21 0xc8c4a8886e930f)) (q (w 0x26260fe823292a3 0x16ce1d981190b65 0x262e107821b090d 0x23ca4c6c20f0911) (w 0x27c07d81750092 0x5d6056838c8093 0x11924c7c3d306b1 0xa8c3214991881a)))) (q (q (q (w 0x264e1d283a70d42 0xd7a3e5c3a50f95 0xecc45c499586fa 0x265e2e183e49173) (w 0x26661d2878d125d 0x19e289853500cd 0x1e8a29ac7430361 0x2cc28f474386de)) (q (w 0x82427a47a3815e 0x146a104c2890572 0x147228dc1bf0382 0x50a4cdc0b1016a) (w 0xe724cec1bf0382 0x83c28240bb8176 0x1f6e3ed82fa933f 0xb324d0c32907e9))) (q (q (w 0x26960ef89a384ba 0xa944d3c2570591 0x14860ec85209353 0x22824d5c2a50591) (w 0xb3202ac05502f6 0x16dc1f1417b8256 0x3640d28022935b 0x7240d8402381ae)) (q (w 0x26be05685fc81af 0x19024d8c0a901cd 0x20a441c49b38232 0x6ca414c2850bfa) (w 0x1f4c41c49b5829a 0x24f442247d38646 0x10bc231480b9016 0x5140e787fa908b))))) (q (q (q (q (w 0x24f63d781b0839f 0x20f22b0c5610365 0xcbc23b475b8eb6 0x26de0a2818c865f) (w 0x7e24dcc4e90a21 0x26ee24684850426 0x184a4dec2130919 0x71c0e2870d0656)) (q (w 0x14d629a82bc937f 0x1b7a40fc81f04d1 0x106c26a49c19376 0x5b40fe82349387) (w 0x2486490815f028e 0xfa24e2c4dd0a21 0x14121f4c83d0b7e 0xecc41449c7877e))) (q (q (w 0x272e0e486089393 0x11824e6c451127d 0x135c206848f0bae 0x1ebc0d745d789b2) (w 0x11444dc49cf8b86 0x27460ed89469373 0x195a4e9c447104d 0x13fc49c49d5850a)) (q (w 0x275e40f81b49273 0x12124ecc93d0b85 0x68c22049db8932 0x5344bb49dd8a06) (w 0x14a40d7826912ef 0x112c28849df8f5e 0x278e0a681ae93c3 0x5ac41049e5837a)))) (q (q (q (w 0x57c0a389e7828a 0x5dc47949e98466 0x6400d881493d7 0x2ac03180c88033) (w 0x2ae26e88f88037 0x180a40ac40b0835 0x183a47cc02d0066 0x27b647c86670052)) (q (w 0xf9a4f7c31908c9 0x192a4f8c3150fb6 0x27ce3538667014e 0x1acc33980a70cad) (w 0x27de1d983e293eb 0x27e635e80330cc5 0x6322f4c4e10bd1 0x66c16549fb8336))) (q (q (w 0xcd619a879693fb 0x121a4ffc4a10a05 0x13744ff4a018ef2 0x73a4ffc2a1087a) (w 0x13b41cc41cf889a 0xc5c19186ee8733 0xe941d3865c9407 0x281e1ea8360940b)) (q (w 0x282632d83770c45 0x282e38883770c61 0xf54506c08506c1 0x1ab41d38644941f) (w 0x284e2cb82fa9423 0xbea50ac43908e5 0xc5c1f34a1785ce 0x286e22784089433)))))))) (q (q (q (q (q (q (q (w 0x281432783b30e25 0x287e248872c943b 0x52a510c4990a05 0x28960b98a238332) (w 0x52a513c2930591 0x61436d4a298526 0x201e50e88069457 0x19c2516c25f0599)) (q (w 0x11042814a2f8862 0xddc08e89509463 0x28d646984d49467 0xc541f24a378946) (w 0x28ee14c82c69473 0x14024cac3c71329 0x11ca280c43911fa 0x107247ec4110892))) (q (q (w 0x28f623a84790892 0xe3a51fc357046d 0x10443374a4185ce 0x19a43df84b51487) (w 0x13440bc841e948b 0x6c400b826c82f3 0x19aa00bc5ed0ad6 0xe7c28344d1874a)) (q (w 0x292622a8510948f 0xc0e181850f0609 0x1dfa182c24f128d 0x115420d477f89b6) (w 0x93c26c4a4b8896 0x293e0d0814a949b 0xdb61b4836d0c65 0xdb431e836b0e39)))) (q (q (q (w 0x1be41bb862e86db 0x294e12582cc94a3 0x29443814a5583a2 0xdac3724a5186da) (w 0x84c1194a578c5a 0x296e1b086d294b3 0x18da52ec12d0cc9 0xac252fc71706d6)) (q (w 0x66c0a54a618336 0x73415582c694c7 0x299e5068a5094cb 0x197c3e084b71485) (w 0xc9c19689ec9487 0x2624139823294d3 0x29b620b844294d7 0xb1a510c4db1441))) (q (q (w 0x13645284a6f836e 0x7c40a54a7186c6 0xe7c1cb880694e7 0x98414b82c8872f) (w 0x29de418846294eb 0x123c10e4a79873e 0x9ac27a806103d2 0x14e43ce85f50192)) (q (w 0xc5444b4061850a 0x11b253ec03314f7 0x138c46f446d8346 0x29fe1e6835891bf) (w 0x2372499c4e11265 0x21436948dd8892 0x20fe1e9883e9503 0x26924d4c1311351))))) (q (q (q (q (w 0x4c453a4a83826e 0x2a16270851094eb 0x276a4e2c4471389 0xf3c4dc4a8789b6) (w 0x28562238a149373 0x102a280c4dd0a01 0x4042f84a8988aa 0x2a2e28783608be3)) (q (w 0x27fa546c50d06c1 0x11244b349ff8292 0x212e271884a951f 0x212a536c14514d9) (w 0x67c220484b889e 0xc5c01682fc9523 0x41c32e4a9385aa 0x149c0734a958e3e))) (q (q (w 0x2a6621c869a952f 0xb1a54dc78907c5 0x188254ec245054e 0x192a54fc6f5062e) (w 0x632550c601062e 0x9141634aa3833e 0x2a9e122814a954b 0x5540a54aa98496)) (q (w 0x1be43c287049557 0x83c0fe4aad8c9a 0x2ac61078234955f 0x298a551caa30ff5) (w 0x56c51a4ab3841e 0x2ade155814a956b 0xe1255cc3c30729 0x27ec48e4abb810a)))) (q (q (q (w 0x2afe20f8404957b 0x1212560c4570815 0x4ec3014ac38ef2 0xc5418c8ac58cda) (w 0xde01b8306958f 0x2b26394840f0e79 0xa94565c2a90295 0x2b3e53182ca959b)) (q (w 0x1442568c3a70c25 0x2b561e88ad389ca 0x29aa458c1251161 0x5ac4c44ad782d6) (w 0x2b6e09289aa95b3 0x2b7630a83190dd1 0x2b7e26a82130469 0x8ca570c45710fd))) (q (q (w 0x106c5264ae383e6 0x2b9e0db823295cb 0x2542574c24f0dc1 0x2a045034aeb8862) (w 0xb9c2134a078da6 0x2bb626d849c884f 0x1f42577c17f1551 0xc9c09e4af18336)) (q (w 0xa545144af38656 0x2bde0ed830495eb 0x128a57cc3570709 0x62a57dc4d510f6) (w 0x7844174afd8292 0x2bfe0fb85ee905f 0x2802580c0830469 0x10fc2834b0383ee)))))) (q (q (q (q (q (w 0x2c1e1e6893e960b 0x17ba4a2c4a11289 0x244c4c14b0995fa 0x2c2e0a3816b02ee) (w 0x2c364a4816b1225 0x93c587c4e71605 0x2c4e0e689469623 0x2c5639b84910e65)) (q (w 0x2c5e32d83ad0e21 0xb1a537c29314dd 0x15342ba4b1984e2 0x15d605c839a8a9b) (w 0x1f6258dc1d1058d 0x19400c4b1d88b2 0x18e06580c900c6 0x29ca032c4570a21))) (q (q (w 0x77c5394b1f8306 0x2c0c33a4b2183b2 0x2c9627085029647 0xedc05e4b278942) (w 0x2c962208b24876f 0xe040444b298942 0x7c42514b2b86f6 0x68c5934b2d83ee)) (q (w 0x7243014b2f9652 0x8dc0ac8a729663 0x175441e4b33846a 0x2cde0ac840a966b) (w 0x260a486c90d09e9 0xf342884b39882e 0x50e24a81429677 0x260a59ec3d30a21)))) (q (q (q (w 0x1f6259fc25f082a 0x142c4b347d988aa 0x138414e82789683 0xd4e1a980e89687) (w 0x2d161288155046d 0x1f8c40283fb13dd 0xc643b680b70a86 0x93c2f74b478056)) (q (w 0xf341e986e69693 0x2d360f082c69697 0x63a5a7c43f0295 0x11ac26a4b51904e) (w 0xb9c3ed83e096a7 0x1b4418b83e1805a 0xd8c1f883010dae 0x135c36d86d508de))) (q (q (w 0x137426f839f09aa 0x2d4c28185090a1a 0x142607f867d0c1a 0x1db43edc0a70c9d) (w 0x14241644b5381ce 0x142616381e50fa2 0x14245aac49f0295 0x142616381db169a)) (q (w 0x14242338b5509a9 0x14265a682c703b6 0x2ada5a6c40d1235 0x2d5e2848b55854e) (w 0x1352291c5230a81 0xe9c1f04b598932 0x1ab435586090d4e 0x1c1a1f0c6b10c8a))))) (q (q (q (q (w 0x6225adc6e905ce 0x135427e8887089a 0x142450a82ab0532 0x14265ab841703c2) (w 0x2ada3edc0b70fb5 0x2d5e284825f04b2 0x1b7c5aec4b30d19 0x14241278b571442)) (q (w 0x142412f8259169e 0x2d7e173887c96af 0x1b625b0c4490805 0x2d963468b63896e) (w 0x1b525b3c4b70e49 0x2da632486d7074e 0x2dae32481190c19 0x2db608c81170bfd))) (q (q (w 0x2dbe05680b70c81 0x6d25b8c0a90c89 0x1aa25b9c5430aba 0x2dd6313866100ea) (w 0x285e34c8a170d1d 0x2dde084810d0c29 0x2de638784a70e21 0x2dee0d887630ed9)) (q (w 0xb225bec4a70e35 0x213c1364b7f854e 0x6c43c782fa909f 0x2dee0148b7a9703) (w 0x94534830713d9 0x21364268542860f 0x1962534c40310c9 0x2e1632d8b83894e)))) (q (q (q (w 0x2e1e34f81510e4d 0xf6c353831707c1 0x46632286090232 0x187433a810f16f5) (w 0x2e261e6836087c3 0x2e2e51c80330e9d 0x2d225c6c12b0595 0x71c15d4b49848a)) (q (w 0x2e460368360971f 0x6f40db81af0cf9 0x93c1194b93829a 0x25f620a897c972b) (w 0x3a25cbc0330ff1 0xa43a34b99909a 0x15942f14b9b838a 0x7be10281ef092e))) (q (q (w 0x13d41f1848f1245 0x20dc0e586c8892f 0x108e21884228397 0xbf22b2c1d90595) (w 0x10e448f45e385aa 0x16bc1c74837888e 0x16be01480e6871f 0xa43344923816e)) (q (w 0x231e46385ee973b 0x163a146c2890519 0x17725cfc3b1075e 0xdcc45445dd891e) (w 0x2e860c0814a9153 0xc7c22f82e107cd 0x117e1b7858885c3 0xec41d7831505d5))))))) (q (q (q (q (q (q (w 0x20e441e82e1074a 0x15fc2fa88050f12 0x10c415d857b0afa 0xbae03680e485c3) (w 0xf921d8ca730465 0xecc3264ba3874a 0x9ec14b8839174b 0x2ea601980e6974f)) (q (w 0x20342fc84c91535 0x13043bd4bab89ea 0x1352261cbab0986 0xe0426b477b8822) (w 0x10de2a584368703 0x24322a5c0a70c99 0x16dc51c490d8bea 0x86c1584bab8c0a))) (q (q (w 0x2ebe0cd880e975b 0x2ec6136879f01d5 0x144a5d1c3231745 0xb7c2c24bb380f2) (w 0x541a28057000e 0xf8c1f284f505ea 0x32c06480e701ca 0x14ec29387890be6)) (q (w 0xecc13585710ad6 0x243a003c285014e 0x1f4202bc0b7074a 0xaf2106c20f041a) (w 0x55c20542f58f1a 0xf942178a4682af 0x15fc402878908c6 0x4404c43458afa)))) (q (q (q (w 0x224a04cc2150432 0xe9c0ba42198b5a 0x15f60cf85068a77 0x1412487c0a10735) (w 0x9aa523c4db0932 0x52a110c2b90442 0x4a44d14bb584c6 0x2ede1c285529347)) (q (w 0x23725dcc41516b1 0x11e246ec42f061a 0x2dc135405580aa 0x237c2358b6088f3) (w 0x88e11180e89777 0x13d25d9c0771765 0x72441e4bbd874a 0x2f060de81b2977f))) (q (q (w 0x2f0e21c844708e9 0x2ec24d0c13b1341 0x137c1ca4bb18066 0x2f1e1d2890c978b) (w 0x2f1a5e4ca010469 0xde23d4c0b70f52 0x10922d3c54f0b4e 0x1724218801705c2)) (q (w 0xa0c0e382bb0af2 0xb8644080e6802f 0x17b44dac9b5046d 0xaec3c1857900da) (w 0x178410282689797 0x13dc27a82f30686 0x15ec16f856b0bea 0xaec4cc87cb0af2))))) (q (q (q (q (w 0x21921a1c3a50506 0x7740a547cb83e6 0x1744ac41e383c6 0x258a4acc26d04d2) (w 0x82427a8311061e 0x28da104c3e507c6 0x3da4b1ca350426 0x15ac0d9826b004a)) (q (w 0x23b413540f78bda 0x15e4302856b1116 0x140a476c0b70576 0x127210bc217042a) (w 0x8fc15e449d83e6 0x26662538700847f 0x24c24a5c94b16b1 0x103426c4bcd8836))) (q (q (w 0x7cc5764bcf86c6 0x2f4e18a846497a3 0x2f5610782150465 0x1db25ebc4bf08c1) (w 0x136c2884bd98066 0x1096173842497b7 0x26225eec1551311 0x1b411b4bdf893e)) (q (w 0x6d4074814d17c3 0x15c42ae852717c7 0x51c04c4be58ade 0xe9443989228133) (w 0x29c142875097cf 0x10440eb886497d3 0x124432e4beb849e 0x8f415c4bed8cb2)))) (q (q (q (w 0x1ce2367c6cf0d42 0x7dc5f7c4ab0962 0x2fce1b486e097e3 0xf9a416c1c51059) (w 0x1d3c1f34bf593b2 0x2fe61d286d497ef 0x1d64074806d1369 0x12ac3704bfb8f5e)) (q (w 0x2ffe5398ae697fb 0x36a600c4ab0c3d 0x301614f8c03833a 0xf941b483170de5) (w 0xf3c3474c0787c6 0x9e40cd82b29813 0x9dc11a42b38a1a 0x302e5b980e884ef))) (q (q (w 0x8cc11a814d00da 0x303e28688d8981b 0x19a608c67b01cd 0x32424a8493002a) (w 0x14e4147880d0196 0x302200ac8850af6 0x19e3038693062e 0x16dc2a085f5092d)) (q (w 0x28ac33e40cb8c0a 0x27b41e786128927 0x255c24984978052 0x255e20b84768927) (w 0x12324d6c3631359 0xc845cf4a2b8a1a 0x1b7a5cfc3e307ce 0xd4445b4c09891a)))))) (q (q (q (q (q (w 0x22621a8c79707c6 0xd461a88349069a 0x1d642cb835305f9 0x1fb21a9c5c30b6e) (w 0xd4c1f3834d0696 0x19c347802b0697 0x12e43038389079e 0x1fb625c868c80cf)) (q (w 0x1cda148c54d0521 0x12c436f454d8646 0x1fb63f6887b1133 0x304e25c84b10d39) (w 0x28e41b187df09b1 0x14341cd4c1587c6 0x1bbc20886ea982f 0x19041e8864e9833))) (q (q (w 0x135a60dca050766 0x5340da4b2d965a 0x1ca44b38736983b 0xf8c1b4861e983f) (w 0x2a844b64c21980e 0x2a7c4b64c238cb6 0x308461183b30e7a 0x183c18a861a92db)) (q (w 0x105c0a54a039406 0x255e0f089569843 0x29ca249c0ff0925 0x28a413c4c238f86) (w 0x24c4968171017a 0x143411a82330f86 0x309612681290262 0x1962613c171046d)))) (q (q (q (w 0x12c439d4c298962 0xda405483349857 0x187c30086130c3a 0x22de05088b6866b) (w 0x21d2537ca6f0295 0xda439a48758152 0x30b61f283e30646 0x29be119815514dd)) (q (w 0x1c42617c31d0b09 0xf8c6038369079e 0x30c601986d0980f 0x143406a80d104f1) (w 0x30d60fb88989867 0x1a5a61bc38509ad 0x1c2261cc4b9096a 0xc5c3734c3b9526))) (q (q (w 0x30f61f183e7074a 0x30fe386877b0e11 0x1dda620c36b0c55 0xcc07447778f16) (w 0x6ea621c0750f17 0x7ea464c1551192 0x96c26b4c45948e 0x154c0fd4c47893e)) (q (w 0x141a0fdcc4704c6 0x7ec0a54c49877e 0xefc52341fb988e 0x31361eb86649897) (w 0xd42627c3cf0da9 0x12c433a4c518152 0x31560c1814a98a7 0x1ebc40482250365))))) (q (q (q (q (w 0x7145d185c30b02 0xf4c3694c578052 0x316e150814a98b3 0x1fe03f85170a6d) (w 0x202228bc7ed18b1 0x7142c08bfb0476 0x1cd421c872e8a6f 0x944123814a98b3)) (q (w 0xe9c43a4c5d846a 0xdbc1b98c2e90eb 0x39c1f183e5016a 0x1e403b86050f12) (w 0x20b45cd85790afe 0x311413c4c2f8052 0x317e25786d8988b 0x318e42b8c618dbe))) (q (q (w 0x9e2632c50d13b5 0xe4e28685070726 0xe7c633c9d907c9 0x2c12634c50d0a0e) (w 0x1bca582c50d0542 0xee42ba4c6b895a 0xd143af45758a1a 0xd1628681c7062a)) (q (w 0x2312636c50d0909 0x288444c48c5838e 0x11945e783e698df 0x273e4e783e6979f) (w 0x52c0fb819f164d 0x1282638c50d04f2 0xcc6064c7383e2 0xcbe287832e981b)))) (q (q (q (w 0xdfc0a280110139 0xc5c0714c7587b2 0x199430686d1074a 0x1b437187990dae) (w 0x27b405c80cd18ea 0x28413280ff027e 0x3bc05e40cd81de 0x16fc51c40e3825e)) (q (w 0x25c451c45bf918a 0x89c0724971862a 0x192c147880d0196 0x1bd4333868f0d7a) (w 0x19f407180cc901b 0x32c07340e38a2e 0xa3c1d9803318eb 0x1b9438286690c9a))) (q (q (w 0x38c1e686f90d7e 0x28407780cd025e 0x19f43f6851701fe 0x315c25b8c18819b) (w 0x1cdc1d2870c81c7 0x17541f284651833 0x6c42af85ed0f12 0x31de33e8a030396)) (q (w 0x31e631083a50c25 0x27b4287882b18ed 0x1c6263dc40d0cfa 0x2e0438a8add0822) (w 0x1c5c0e28b5b096e 0x1b0c37486950c2a 0x27b41ec877d18f6 0xf343694c7b8cfa))))))))) (q (q (q (q (q (q (q (q (w 0x67c0c18c7b18fb 0x145c07f81230332 0x7143cd4c7b8fda 0x1934403828f062e) (w 0x1afc37287050c22 0x4fc1ea83d10df2 0x145c07f8c7b0f37 0x203263dc67d0fda)) (q (w 0x2d2c333864b0152 0x31fe0e38970901b 0x26c439b828f0195 0x1c3433986570066) (w 0x151c2e14c8198fe 0x13c1f2809d0a8f 0x26c2027c0ff061a 0x27e432386c91756))) (q (q (w 0x27664086630d82 0x11d43328033009d 0x143c406809d03ba 0x1034093867d01fe) (w 0x135c035848f0efa 0x26c2027c12f06fe 0x1944019828f1106 0x19b436187070dd2)) (q (w 0x135c247804f0e3e 0x3fc1ec880706fe 0x13e093812f0cfa 0x13a035c1e308e9) (w 0x4bc159819f18fa 0x1fb428b80cd18f6 0x23741f2404f8292 0x17d43c4848f09e2)))) (q (q (q (w 0x15ec2bf86eb09a6 0x315c40484b70dde 0x1a3c35e860f074a 0x3365a586f50cce) (w 0x77618b878d1011 0x19f450181cb18cd 0x67c0cc882b0567 0x15ee33e89ed0a1e)) (q (w 0xb4a268c4d10cf1 0xde417d85a905e2 0x150c16e83410b32 0xc5c07387e30b16) (w 0xb4c0508c0285a7 0x15ec1cf8c7909a2 0xa7c25e83d9019a 0x36a066c67d13da))) (q (q (w 0x2e42bd819d073e 0x6ca066c29f019a 0x6762bc85ed0452 0x18540e288091736) (w 0x33433686c30d2a 0x3fc045812313da 0x8ec33e87ed0a2e 0x3360278095012e)) (q (w 0x772169c3170f19 0x1afc3728611100e 0x4fc1ea83d10df2 0x1fb428b80ff019a) (w 0x336027823b0cfa 0xc3437f819f00d5 0x15fc3c483e51472 0x1c1432683b3110a))))) (q (q (q (q (w 0x52428786bf0dca 0x195c054870c80d7 0x3fc1ae806a83bb 0xcc608888480d7) (w 0x1ba432883cd0fee 0x1be438f866d0d86 0x334097812700d6 0x13c11d80970122)) (q (w 0x19f43f6851701fe 0x1af4071860e809f 0x2d2c37a86670d1e 0x181c25b861680d7) (w 0xf9450183170822 0x1a6a048c6050b6e 0xa6c2e74097844e 0x308404b40cd8a1a))) (q (q (w 0x244074840d18fe 0x72c17a40978cfa 0x25c610867d1406 0x24407380a1019a) (w 0x24452186728123 0x1ac20689ed18fe 0x284066406b8cfa 0x105c293814b01ce)) (q (w 0x7140d88c770abe 0x27b40358c7909a2 0x1df4206837f09ae 0x1aec33e80ff0246) (w 0x24612d8bb480d7 0x13c28b83d900d6 0x88c0d9406b8246 0x16043d787591012)))) (q (q (q (w 0xb742d34097838a 0xf941f382f1075e 0x16742e182fb05fa 0x19a43088317012e) (w 0x1afc37286910e0a 0x3fc045806b079a 0x48c4f684bd0fda 0x1e6c36b867d0a2e)) (q (w 0x19f43f6851701fe 0x2f44a7814a80d7 0x135c206809d082e 0x2441bf850d0efa) (w 0x31f41ec88070da2 0x1ac09781270dae 0x1fb428b80ff009e 0x8f4617404f8cfa))) (q (q (w 0x1af4379860f074a 0x2d2c37a86670d1e 0x12b430f406b87aa 0x24204ec3170123) (w 0x2741f285c3012e 0xc5c0e28c66813b 0x274071c607019b 0x48e4f687c1013b)) (q (w 0x1c44111c4ad0d25 0x1a821bcc3a505eb 0x48c1bc873d095a 0x1ae1ea806b0f9e) (w 0x48e38e84ad0d29 0x1ae07f877300d6 0x1ac1bcc3cd0ee5 0x1e4187858480d7)))))) (q (q (q (q (q (w 0x3a41f280a3014a 0xdcc302878901ce 0x1e62bc857f06de 0xcc44283b31172) (w 0x19a438187b10c9a 0x1afc37286910e0a 0xc403b80148147 0x15e430280e701ca)) (q (w 0x192c11e80a9110a 0x199c34786bd0de6 0x221200acb4b0dea 0x193c11e88b900f2) (w 0x16dc10440778e22 0x150430285f50af2 0x196c14789b10966 0xcc03b84ad0066))) (q (q (w 0x1e614784c280ef 0x1de03b86430d3e 0x704143830f0e85 0x22a41f283e3037e) (w 0x15e42db82bd0d9e 0x197411e89b10c0a 0x1dc39e87130d42 0x1e432040778066)) (q (w 0x1dc052c6790cee 0xf3440380150f9e 0x4bc09381230146 0x3fc045804f00d6) (w 0x5633e87ed0a2e 0x134a027c7ed0da5 0x1bac378806b8932 0xaca03bc4b70966)))) (q (q (q (w 0x1dc50186ef14f2 0x183c0e280970bbe 0x1434333868f0d7a 0x19f41ea89ed01fe) (w 0x25c4cb40778546 0x1ac30e40a3862e 0x28c25b84b30c2e 0x180a035c67d0566)) (q (w 0x27b4071806b019a 0x3112035c6bb0cfa 0x1992051c2a30a1a 0x157c29380cd81ce) (w 0x62c21c81cb0362 0x141c05180a1033e 0xa8c03b806b073e 0xf54623813f13da))) (q (q (w 0x3fc286804f06fe 0x1ae00a867d0a2e 0x1f3a03bcc6b0d1d 0x20b204ec67d013a) (w 0x197c33b860305a6 0x1dc4f6809d0cc6 0x12b462c409d8cfa 0xd0416e83b505ce)) (q (w 0xbf41f388c505e2 0x16742e185df05f6 0x10bc2778317012e 0x14341cf85070122) (w 0x285c4628a98812f 0x24f4217859d0bbe 0x181c3498317038a 0x14341cf8507012e))))) (q (q (q (q (w 0x1dc04e87c10f9e 0x27b406182a30aea 0x1de33e80ff027e 0x1c0c18b87771059) (w 0x1afc37286910c22 0x1ac03b83d507a2 0x19f43f6851701fe 0x16d2035c6d7002a)) (q (w 0xdfc1e6850d03f6 0x31fc1cf857c80ef 0xd1411d877d081a 0xe9c10c40978a1a) (w 0x1c34395803301ce 0x27632b867303ba 0x26c2051c3bf1609 0x72e1d380e38432))) (q (q (w 0x198c4fc86c10d8e 0x28c04e80970c8e 0x1de1e680770306 0x1e2404bcb6907c9) (w 0xc540e382bb0afe 0x1a6c25987328433 0x1a2c25986ca847b 0x1df420b823d0432)) (q (w 0x7ec3bf814b04c6 0x1b4403b827b0542 0x1b4c1e6837f188e 0x1b5c093812f01fe) (w 0x49e21c8c4880ef 0x49a0fdc36306b9 0x71c40b41278a1a 0x12b434642198066)))) (q (q (q (w 0x1ac03b86e10567 0x1fb428b867d002a 0x1ae1cf83e4802b 0xd7203bc14d0f91) (w 0xd061bf82d38106 0x13a1b7c42f18d1 0x14d21b9c0150682 0x170c61e83af8992)) (q (w 0x199c37a81c50a6e 0x27b41e686f30c1e 0xe944cb43b587aa 0x19dc38883170a6e) (w 0xf8a269c73d0c3e 0x8ec5fd85c30992 0xf544f685758a6a 0x21842958c1c8af7))) (q (q (w 0x1872295c50d03ee 0xadc295857d894e 0x15ec0e286210986 0x19f41ea89ed0106) (w 0x170c1d783e6856f 0x31e418b81c50a6e 0xf544f683cd056e 0xed426986650cfa)) (q (w 0x19f41ea89ed079a 0xe842d342b78dae 0xf941f382dd05e2 0x16742e182fd05f6) (w 0x19dc38883170a6e 0x2c0216ec71d0c3e 0x20c0fb852b0476 0x15d40e2857c85e3))))))) (q (q (q (q (q (q (w 0x19f41ea89ed05e2 0xed66398b00875f 0x14d40a5843f0d05 0xed411d8251048e) (w 0xebc1cf85070a0a 0xf544f6850d05e2 0xf54332867d0546 0xadc36882dd0dae)) (q (w 0xdcc00a80ff0116 0xf544f6813f079a 0x1fb433e8517009e 0x2540508c048547) (w 0x30cc5808c5d01ce 0x1f342e181f70eb2 0x20c07f83a507ca 0xf3436083d50cc6))) (q (q (w 0x1b2c0508942812b 0x170c3ac84a701ce 0x7ec1f342b78a1a 0xc5c04a86a3056e) (w 0x1af4366860b0cc6 0x4fc4f682a30d86 0x19f428b826501fe 0x13c04183d506e6)) (q (w 0x1e437a4095802a 0x201c37486f30c96 0x11f41044079879a 0x15e42db88fb09ea) (w 0x150430287dd0bea 0x1c4432d828f1362 0x4fe403871d0e7a 0x7ee261828f1705)))) (q (q (q (w 0x7ec104c4a70e75 0xcc09f82f116fa 0x19b209fc3cd100e 0x201c03c813f014a) (w 0x1cb203cc3cd07aa 0x224c51c8733024e 0x18143ee85b7094e 0xcc5c189b10a82)) (q (w 0x1ccc50a872c814b 0x15043ee84a71126 0x5c40b58b831362 0x31745398251046e) (w 0x29413d82a10432 0xbc45b4803316f2 0x2df41e680830066 0x19f401986e105e2))) (q (q (w 0xd14051809c814b 0x317411d82a10306 0x20c1ea81f71602 0x129c33a4127879a) (w 0x19b433b8127027f 0x3fc03c86d1014a 0xf541b9867d0a2e 0x2540978015009e)) (q (w 0x1b240de88e680f3 0x28e40d986c7061a 0x31740a6889307ca 0x21843ee855d0b6e) (w 0x15042a1860503ee 0x129c4d883a70d96 0x191c33189f90d82 0x1e436186bd0d9a))))) (q (q (q (q (w 0xf340418095025e 0x19f41b9804f07aa 0x3fc2878517002a 0x1e605b8350802b) (w 0x159a04acc510c89 0x6cc143828b02ca 0x157c2bf82bb057a 0x143c2868b50814b)) (q (w 0x4be24c877a824f 0x226a00ac015024d 0x49e06581e90eca 0x1e43278713000e) (w 0x8da0fdc8070fe2 0x17b444d806d13c6 0xa0415d85790c0a 0xa2e25a8708850f))) (q (q (w 0x71c4df870d1112 0xa1c1e7867d037a 0xa1e1e7867d0c9e 0x23b413d8a471851) (w 0x222425a8652851f 0x6f40e386570656 0x1e41cf83a7051e 0x223444d4287850e)) (q (w 0x192c30287890766 0xcc2bc857f0dea 0xa3e3f88bcb0576 0xecc25a84710dd5) (w 0x143c37a864b0dde 0x27d41d98c748543 0xa8e06e86570e6e 0x18142db80cb1829)))) (q (q (q (w 0xae410f8958856f 0x1504302879d0af2 0x1d2a1a2c7f105bb 0xd34444830d06a6) (w 0xd1407380e91006 0x37425a84b10546 0x7040df81bd0fe2 0xa3c0e382a10066)) (q (w 0x1f2c0a5428f84aa 0x12c44ed87f48543 0x143436880331796 0xa0417042a384aa) (w 0xd1606e865713ea 0xd4e3f9812f0fe9 0x29c401812f0cb1 0x12c41a982dd01ce))) (q (q (w 0x37412a8345096a 0xd8c2068972825f 0x10b216ec55316b2 0x26221a2c50f0a1a) (w 0x12ac388435382b2 0x24c2ca84d886e7 0xebe12a82350466 0x8da1dac34f0a75)) (q (w 0x6cc15e814d0476 0x190c256865a88e3 0xf8c171845e88fb 0x162222fc8a911aa) (w 0x22a422f83a30742 0x8ec0f48b008743 0x19921d1c2b904d6 0x15e4238445f87aa)))))) (q (q (q (q (q (w 0x11c62a186050aba 0x2132261c50d10f1 0x1a4a269c029038a 0x1a8228bc6f700fa) (w 0xd343c48c65173e 0x7140d8855f1826 0x1ec02d80b50a3e 0x3a403e80e70a2e)) (q (w 0x1f6014811109a6 0x1a4408882270a69 0x134c07481c500fa 0x52a03ec1110052) (w 0x12e4303429f853e 0x1f633e807d0c22 0x714269c1111795 0x226436945178052))) (q (q (w 0x244a29ac4c30a57 0x14d403e453782b2 0x130c5f7407d879e 0x130c38045758ee6) (w 0x15d42bdc703094e 0x1b4403e87730aeb 0x29429389b080fb 0x13d417985d0814b)) (q (w 0x67c0a542f389e2 0x15fe2878c1e8afb 0x2152230c80508c1 0x264426c45858a1e) (w 0x141a2cec36307ba 0x5ac20545a78afa 0x173e2ef859c8b53 0x39a2e8cc650d41)))) (q (q (q (w 0x126c0a5460b909a 0x25bc6238c548c87 0x81c0b282428d07 0x90e4b3869a82cb) (w 0x169416c833306a9 0xfa42db831f0636 0xf9216cc3a507c6 0xd943dc831b1086)) (q (w 0x164c16c836306ce 0x2c421885130a3e 0xe942c283510d32 0x19f4017803109de) (w 0x19f40e385d108ba 0x304c25c8c4f0222 0x291c35042d9896a 0xc6e1cf83a51326))) (q (q (w 0x3844b482d90d35 0x304c18d83511872 0x3860888c4f0972 0x1d7c3fc81650f05) (w 0x15a42cf8325038e 0xe2c17785890a9e 0xf941b383650692 0x1f742bc85b707c6)) (q (w 0x44407485410c0a 0x59415d42d98972 0x90c0e3875f0366 0x170c2b485810f5e) (w 0xb6403d888d1336 0x30e418d835101c2 0x143c62784b91826 0x10c088867d0116))))) (q (q (q (q (w 0x1dcc03e86d3097a 0x314432c407b8da2 0x386258807d8e1e 0x219203dc53500f5) (w 0x143449b416594e6 0xb662be8b268487 0x8fa18dcbef0da5 0x2664381423f933a)) (q (w 0xc960fb831a863f 0x1b84199c4a70dbd 0x1b4a1a8c4c30693 0x30321aac68d0972) (w 0x44433e8255186a 0xcc26943658da6 0x2e4121814a86cf 0xe2e20587fa8487))) (q (q (w 0xd94269cbfd0da5 0x196203dc07b06aa 0xa7462d43658766 0x147e109814a853b) (w 0xe6a2a7c1450315 0x259c36c43c38786 0x110428345698a1e 0x14344dd8c128883)) (q (w 0x13622cfc07b0da6 0x26ec63145a5882e 0x1e22e8c50f0a1a 0x1b54352868b874a) (w 0x1b4c1e781110dc6 0x262234cc6d100f6 0x1a7e26c855302e2 0x1a64350cc651131)))) (q (q (q (w 0x6f444446998da6 0xd9c36c830d0dba 0xa0c25a834b002e 0x209c35286e30db6) (w 0xcc088850f0a1a 0x1a8e12a83678cfa 0x1dfa360c16f046d 0x1e74137889903d2)) (q (w 0xe6c05080e70a82 0xf6435183b90d4a 0x167c34c82f70066 0x44433e80dd0a1a) (w 0x1aaa34cc07b0da6 0x7ec50e8111012a 0xa3c35341fb8222 0x7ec1e783670222))) (q (q (w 0x2920fdc2550cfa 0x1aac32281c50052 0x30a2052c1110c12 0x71613d82811896) (w 0x1804147c3a700f1 0x2940e285170c26 0x12f4088867d0116 0x2961e78255043e)) (q (w 0x1aac3228a1118a1 0xf3c05282870222 0x29612a81110cfa 0x6fc0e08c31025d) (w 0x29435282a3038e 0x19f434c859f03f6 0x1ee03d86d30222 0x1cf204dc3830135)))))))) (q (q (q (q (q (q (q (w 0x1ef425587110d16 0x1ee03d84d2814b 0x4be3d7875917c5 0x1ec0e2c3d30da1) (w 0x8941138b9683f7 0xaf40ce8746844b 0x6760198111044a 0x1c22112c67d0d1a)) (q (w 0xa1e38684b712d2 0xa8e03d83cd0d26 0x82c19d8901086d 0xf9418783110b1e) (w 0x1f742fa85b707c6 0x82e1d285410c0a 0x3a407380b51765 0x444146851b0416))) (q (q (w 0x7040df81c70066 0x82e34684b30512 0x181415b8579122d 0x15e42f681b48513) (w 0x3a411382290572 0xcc08884b70512 0xe94105868d09de 0xa7414f865c8417)) (q (w 0x28840cf8b24844f 0x1c8c39986830932 0x12dc25985690e6e 0x1c92114c68d06fe) (w 0x154c27e873311fa 0x1a3425b84b30fbe 0xa261bf877d09ae 0x15e430289b1044d)))) (q (q (q (w 0x8ec12d82630572 0x82c114827b0512 0x6f401981110546 0x1ec0fd8225038e) (w 0xf3436a41fb8cfa 0xdfc16981fa8417 0x29ca0fdc6e100f6 0x1fa112c475033e)) (q (w 0x129c378407f8016 0x8a615981fa844f 0x6cc05a80b100fd 0x15e430285ed01ce) (w 0xcca03fc2bb0f06 0x19f4019811105e2 0x1ec0fd81c50452 0x6740e382868163))) (q (q (w 0x1a4c1e68b4b0cfa 0x1c441bf82d3079a 0x25a435940b5879a 0xa0c2bf41fb8d5e) (w 0x67425b81c703f6 0x224434442298cfa 0x15a439942298452 0x12dc25981c7150e)) (q (w 0x1a34114867d033a 0x1b8403d80b1038a 0x1e742bc8220833b 0x2dc5ec85410c0a) (w 0x44433e84b703f6 0xae4100856683f7 0x18143ce857904d6 0x2f640df81c10a82))))) (q (q (q (q (w 0xcc344807f016e 0x19f410c81fa837f 0x6740df86e10222 0x7141a381110116) (w 0x19f403d80b1016a 0x6761bf835c816b 0x6fe12381f31601 0x1ec05a83410dc1)) (q (w 0x7061e68222816b 0x8fa0fdc4ad0d11 0x1f742bc85b70742 0x9fc13e85410c0a) (w 0x4440e281fb17b2 0x12b434741fb8382 0xe84100899c8433 0x15e42db826b0572))) (q (q (w 0x1504302879d0fba 0x1a2403f80b717b2 0x7ec10c8033095a 0xf4c1a381110382) (w 0x267203fc67d0116 0x16dc2a087dd0742 0x11c40888bd90c0a 0x9f40e2803317b2)) (q (w 0x82c04181110d4a 0x1ec05880b500fe 0x15e41d141c18cfa 0x2f642a086050f3a) (w 0x70435280b7038a 0x1fc088867d0416 0x1ee03d80b1016a 0x6d203fc2511211)))) (q (q (q (w 0x2cda058c26912ee 0x1ec36b40b58a1e 0xf3c1eb866a80f7 0x199c1e886e68383) (w 0x143c20541c58382 0x8061e886d483f7 0x1a9210cc4b10d69 0x233a110c3550a6a)) (q (w 0x123c3398431062a 0x1df426b840d1486 0xdfc1ea83d30cce 0x1ec22f82208447) (w 0x8a613185a48443 0x1cca11fc50f10ad 0x12dc34842478962 0x1352128cc390df6))) (q (q (w 0x12c4392425b882a 0x1932131c8010df6 0x12a4337427d9852 0x141a143c67704ff) (w 0xe9438542898772 0x9942e8428d8e62 0xa7e21c8344853b 0x1b82151c0ad0cb5)) (q (w 0x98a15bc4ab0d42 0x57c11b42bb92d2 0x259c2878a6d04aa 0x17444e980810a1e) (w 0x6f436e82bd8a1a 0x99436982b7038e 0x12ac370867d0442 0xade03d86650da6)))))) (q (q (q (q (q (w 0x48415e81e30c2d 0x12d439487090686 0x7cc1e884ab0962 0x95411a82650576) (w 0x48628789670102 0xe9424780f705ad 0x1ca451a87090506 0x1b4207bc14d07a2)) (q (w 0x10343ae86dd17a6 0x7a409080f70806 0x95411b8235029a 0x143c350829d0102) (w 0xadc5fe83d7096a 0x5433e82210da6 0x1ec22f807b0cca 0x1b0404f40158dae))) (q (q (w 0x3de24d84d480f7 0x191a00ac0150d75 0xe9c4494121820e 0x8860d3847283c7) (w 0x9b212ac19f11bd 0x176430e429d815a 0x19d4259865e856f 0x12cc25786968577)) (q (w 0xaf45b3869c857b 0x199c2f1866e857b 0xe7c4ec83e285a7 0xbc60f0814a85af) (w 0x62a188c2991652 0x76c0c543418346 0x25121b3ca3b0687 0x2bf425143a18556)))) (q (q (q (w 0x11c614a814a8747 0x199211fc23f0579 0x29c07342bd8066 0x288a28dc1070a2f) (w 0xb2429ac25d04ae 0x1ed416645678596 0xb9c05485d28aff 0x167e0a3841a8b1f)) (q (w 0x26ea2d2c1db0295 0x248c30745d38a1a 0xcc28d45d98cce 0x1ac437686710caa) (w 0xcc0838b528a37 0x1aac373866b0c9e 0x1abc54986088cbf 0x1a2e21f8c488d07))) (q (q (w 0x100a34bc2bd0da1 0x1e4c4d84699883e 0xf3417a869d874e 0x1a863e0877308fa) (w 0x119430d46a393da 0x9742d482cc8d83 0x43c30045a98a1e 0x2d5c37046c7820e)) (q (w 0x159e14c85668d97 0x28ec3d3843f1055 0x52367c50f0686 0xe4a3a1c5d10a2a) (w 0xb4c33447478afa 0x16dc3ac859701ce 0x2cc4339474b8b86 0x97434c87748ebb))))) (q (q (q (q (w 0x4dc367874304c2 0x542e8850f0ace 0x143424d898c8acf 0xb240ed81e10296) (w 0x262a2e8c2611252 0x26bc38846998a1a 0x1b3e35b873d0cb6 0x7843a1c6990295)) (q (w 0x8fc16482cd0342 0x15645004765802a 0x29c2fe45598a1a 0x1cf432d86770eef) (w 0x15643b2477f8d6e 0x159c11f80150ba2 0x174634c82b08ab3 0x15a634684b70ad1))) (q (q (w 0x1a223b2c9b10cbd 0xf8c25684c10ae6 0x1e742fa85b70d9e 0xf343b285410c0a) (w 0x2a843e087730766 0x27b42b486a3153e 0x3fc09881370252 0x159c33e80150ab2)) (q (w 0x19c0878606895b 0x622260c7ad0972 0x98416489290342 0x2a5433c4559802a) (w 0x1564607823e8ad3 0x10243ba45598ace 0x18843ad861a8ae7 0x19c3d646898c32)))) (q (q (q (w 0x19e2033c6d307b2 0x19123b9c6b90eda 0x1dcc111869d16a6 0x170c3ac851b0cbe) (w 0x19c1e6880707ca 0x1a8c4f68a0304c2 0x4c409b81291406 0x54256855901fe)) (q (w 0xb1a111c5670cfa 0x12b614982570686 0x98453689470295 0x143446c85598a1e) (w 0x8fc00a84ad0686 0x269a11fc2230ace 0x15fc16544ad8526 0x159e11180151222))) (q (q (w 0x27b435082610a29 0x4c409b81291406 0x88c11f856701fe 0x269a111c67d002a) (w 0xb43ad423f854e 0x1456374861515ba 0x8da111c2230dad 0x8fc0a545678102)) (q (w 0x15fe12682c90556 0x19541b480a70b15 0x1cbc33886190dfa 0x6c22c5c6b10dda) (w 0x27b4350c7bd103e 0x20c04081e916b2 0x5ac11b82331312 0x6f42bf89a502ee))))))) (q (q (q (q (q (q (w 0xb24166823f04f6 0xf34385423f849a 0x195418b869d0b16 0x15fe37686710c32) (w 0x162e041890b1601 0x1fc209808f02f9 0x5c4197478382b2 0x2d5c3b58083046e)) (q (w 0xa9c0a58783026e 0x19f411f82c70556 0xcbe1118015049a 0x52c286849d0635) (w 0xcbc0ed8188893b 0x24e4487432f802a 0x8dc51a874b0932 0x24c1f383d900fe))) (q (q (w 0x52c34f836306fe 0x3a23a5c0ff0a1a 0x1b40f485238a46 0x52c0ac807f0466) (w 0x9343de876b0f7e 0x1d2c13d80ff002a 0xcbc50182ab054e 0x8fc094813713da)) (q (w 0x88c00a824d0cfa 0x46441985c28e97 0xd8c2c5478d87ce 0x7a40a5816f0f1a) (w 0xf340418b01046e 0x4dc1978a030e96 0x93445a823f01fe 0xaac13d867d0446)))) (q (q (q (w 0x79a0b7c015054e 0x2b622c5c1470292 0x143451881e70932 0x1dc4c4474b8b16) (w 0x68c2838a21073e 0x6f433e850d0e96 0xd3432640778b16 0x39c07483e7014e)) (q (w 0x6c42af85270f12 0x22d433e87bd0f7e 0x5bc1638077037a 0x4a44f6832f1406) (w 0x93411f80ff026e 0x1de33e8223002a 0x1e24035c06b0a0d 0x79c1a6c55f0346))) (q (q (w 0x8dc0a6816b0366 0x3fc28680770106 0xcbc501812913da 0x6f433e823f026e) (w 0x88c126816f058e 0x4dc48c4077802a 0x15fc1d980ca82df 0x27b439886550a36)) (q (w 0x9a45f28a44847f 0x1aa41a58660865f 0xcbe33e832f0d4e 0x52c2bfc1a71055) (w 0x143c1d78a6d041e 0x9340b782cd058e 0x1d2e03b80150446 0xcba3c6c50d0bdd))))) (q (q (q (q (w 0x11cc186878d03d2 0x1d0c0a481a708ea 0x143c3b5831b0f06 0xac2197c27b01fe) (w 0xcbc580820f0afe 0x4c428780770e96 0xb3409489ed058e 0x54111824d02de)) (q (w 0x26cc301432f8cfa 0x1fe43df44738d8e 0x21944f6877b08e6 0x53403680830102) (w 0x2f5404c821b041e 0x26a40de867d0586 0x7840ed816f0296 0x54111824d065e))) (q (q (w 0x1954142823e8aff 0x98a11fc6b10e62 0x7cc2a286c78ef6 0x254a1d7c3af0426) (w 0x7cc2af82350a4e 0x1d0e18d87bf0362 0xf8625383e10d69 0x6cc2ad879d0efe)) (q (w 0x6fc11b8b79029a 0xebc3a183cd0106 0x4a433e89ed01fe 0x52c4d4857f0592) (w 0xcbc0de81db03c2 0x54111824d02de 0x26a40a5432f80ee 0xb240d089a5075f)))) (q (q (q (w 0x9342bfc137059a 0x19540838b968e87 0x19823a5c6ed0ce2 0x19e23c6c6a70066) (w 0x27d406f8315107a 0x156c3ce826d13e6 0x1e344ef81af0bbe 0x27d418a883c81bf)) (q (w 0x3ac330479393e6 0x17542b48793109e 0x6cc2af85ed0a4e 0xcc33c40df81be) (w 0x1e7413689f30f26 0x277c0d785df0ab6 0x1e4c42745698f1a 0x17b433086790baa))) (q (q (w 0x37c2b481b30ff2 0x2ac403680810e96 0x1d0c1588bd5029a 0xb3413d81a1037a) (w 0x93433e81370592 0xcbc03b80150446 0x1bf4087834a81bf 0x19ca2b4c6ed0ce2)) (q (w 0x2fda3a1c6790eb6 0x24b41b18743021e 0x27b434485690d42 0x1b4041808103d2) (w 0x5dc0b582370466 0xb34479827b037a 0x93433e8131111e 0x5ac11b45699406)))))) (q (q (q (q (q (w 0x20416688f30d43 0x2c23a5c24d0252 0x150c2ae85410f3a 0x1a9c1a586a88163) (w 0x1b404180e90162 0x1eb64e586b28f37 0x8dc0f4814d13ae 0x280c3ae879b046a)) (q (w 0x2cd435947b193da 0x6cc4eb85ed0d72 0x8d411b81e9029a 0x280c3d887430f36) (w 0x1b45cc479b93da 0xb1c0de87430f63 0x8fc4f6879b04f6 0x9342b4874b08e6))) (q (q (w 0x37c50180150446 0x1ed633e8077065e 0x39c3c980c50cb9 0x14c429385d5008e) (w 0x5340d9855f0bda 0x1a243a187b5046e 0x1e6c13d82c7037a 0x1d2c4f68473047e)) (q (w 0xcbc06f8a030ad2 0x88c126867d00ee 0x20c18d4077802a 0x52c57f8171046e) (w 0xb1c22182930ab2 0x934287850d128e 0x88c12683670686 0x1b42062c077002a)))) (q (q (q (w 0x20c36986650696 0x4a44f68a0301fe 0x93414c82c9026e 0x8dc0b58c2281bf) (w 0x19f451d80df046a 0x1dc00a8223049a 0x2c8411a40df818a 0x4a4040874b059a)) (q (w 0x11c4164423f849a 0x93409b89a5095a 0x1b941d98b8a865f 0x20c37f87050c9a) (w 0x12bc390434380da 0x2721b3c72d1666 0x1c22298c6ff079a 0x2ccc0e58559879a))) (q (q (w 0x18743008611095e 0xd9c23985310392 0x183a298c23503ee 0x14c42b4c6ef0392) (w 0x2e9c382453193da 0xf9440383cd0dfe 0x156c2af85f50f12 0x5341b385310366)) (q (w 0xd0c11a823703ee 0x251c16387ed0cca 0xcbc23989ed1406 0x19a21b3c24d1166) (w 0x79a298c0830686 0x8dc0b586898f86 0x11cc1b387ed0a62 0x31406f823f065e))))) (q (q (q (q (w 0x93433e80771166 0x6c203bc0150446 0x1574062c27b12fe 0x2382058c5430162) (w 0x4a4328866d014e 0x1b5a06fc0ff0262 0x5ac0a5407780ee 0xb240d087908447)) (q (w 0x1dec128423f859a 0x52c10d82518ee2 0xb240d083d50da6 0xcbe00a82cd03c2) (w 0x7841b3c1a1075d 0x86c1a382508e87 0xb2416681a10562 0x182415b860684a3))) (q (q (w 0x2a42a083170f3a 0x11f417a87650d3a 0xf342a284890576 0x9ec28682510da6) (w 0xac4107821b08e6 0x5bc19789ed0e86 0xa7c16681a10cfa 0x94600a82c900ee)) (q (w 0x12dc3788bbb0dd5 0x199c325800703da 0x944353868f0dea 0xb34164874308e6) (w 0x1dc14f816f065e 0x2e1a0f6c6d7002a 0xd8c1b48a1b125a 0x15742db81b307ce)))) (q (q (q (w 0x304a128c5430c0a 0xf5415bc6d30d32 0x7e42468c128577 0x14341ea86d30576) (w 0x130215dc0150592 0x1b4c15b814b134a 0xb3416481a107b2 0x1a7215bc2bb002a)) (q (w 0xcc11e832f862a 0x11f43e082f5020e 0x86c10785450912 0xf34164850d1352) (w 0x5ac3be8572847b 0xadc11e814b02ee 0xb3416481a10a1e 0xaec0f680150cfa))) (q (q (w 0x8f6083889a83db 0x52a0f6c1ed0da1 0x12cc38d86990b52 0x7b434a84b70e2a) (w 0x5416482cd0342 0x246048860683db 0xade03b850d13a5 0x19a15dc1c913dd)) (q (w 0x7b409b812901fe 0x16dc04b4067802a 0x191204bc3cd0c0a 0x13065a984898eca) (w 0x4c407f8665012e 0x280c33e812913da 0xf3400a81ed026e 0x1d82033c2b700ce)))))))))) (q (q (q (w 0x16dc1f2839f14ee 0x14342a18605100a 0x79c0bb8250812f 0x5341cf8507087a) (w 0x15742db81b307ca 0x3fc28685430c0a 0x280c33e812913da 0x7b616181bd026e)) (q (w 0x2b3a033c0670dad 0x19c12b825d0252 0x4dc5674251802a 0x54033825704ba) (w 0x48c50186a28ae7 0x298c16580ff0262 0x97433e82510ae6 0x19c13082b704ae))) (q (w 0x540338535002a 0x9460ec814a80cf 0x95e25688f50295 0x2b3a29ac137134a) (w 0x15ce09489a3095a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(3,37782510797047329315872797),(4,827042477460455760500823244872),(10,1008928924963815577),(11,309519165923789298674753200160),(12,15717511525130361974661126),(13,703177750965524787600633831443),(17,8117288054694580748432),(19,12322888955985366491143),(27,8781650092566125076625),(28,13892968607),(36,326707962702462331201356305528479584297110),(39,1753275),(42,596758433233548811791408177292),(43,309514329630138465305336471574),(48,69289822828910869351608530264234631194),(49,47189459980612944594928172468646584326),(50,137454457438383),(51,67708074074119898278510745),(53,871586261439433328551722090528),(59,8634085155421973495961),(60,29319845736439718850330655),(61,65288783485260751829147798),(62,4908882913093145927914181649235999),(63,1040432130579177622),(72,136351656837136),(74,3772914452891313473939676049178655),(75,390686198928934546047750660963774956437536),(76,6973684499365963677840),(77,614085967227482249434072531092),(78,39881586497184346132182600660891852832),(81,626470505924179968104833851548),(82,5111781304274059708634757842862111),(85,139103993340111),(88,86747548829325035882012686),(90,127008559784105),(93,1126021967331680415),(98,11142702716407815462926),(101,710652844971044110869247524896),(102,1288116356994252814),(107,1360149213027115022),(111,5801323802118588928713185678549009),(112,599228871227114101085806264351),(113,264946977058585738679398146062),(123,1121529913448792245),(140,38884340952089902338810253204984905775),(144,7084252339176946802719),(145,136354475720800),(147,2776693255447742336798888149223309763525468189),(151,130873009199287305756729358),(159,133051511152670),(161,14905532228039044595752),(171,130857387286697),(178,69520134538887693346373800),(183,1085473625417654417),(186,12765561280206010277917),(188,131957033476281),(189,869295894964723857),(206,136903627317398),(223,1094492919233421465),(224,122609438769182),(226,122601586933790),(229,264948488215860256965866528782),(231,9150670557827942441133),(238,8855419025868774957083),(241,104576031436796394391986205),(246,214782009267001819619905855747770604295682530753650775),(247,36272091640008663909163026),(253,15503974566),(256,14966579290),(260,138554706460793),(261,14967038042),(262,1085473625216540847),(267,1139548160517415093),(268,133053389922362),(272,8892402627795351896237),(273,98967926177959),(274,596759037696508171348092518568),(275,133054732378190),(276,1121528812863299737),(286,10551974491763392094230),(287,1139516820946223264),(289,67405694959693608449802397),(291,133057014005847),(296,869293696008650897),(298,133606435250349),(299,8892199941071699181721),(301,1121530463137497257),(305,16242229462),(315,842274297670230166),(318,133055269535772),(319,126454441386014),(323,136354878177310),(324,9335178530960946200733),(325,126458467663959),(326,9298212975316300472413),(327,29319808824921777947009053),(328,37478951172067865624117276),(334,1414180314800414749),(335,139104396075231),(336,73450729872625577185607848),(337,9150287688078612455451),(345,1491065),(347,72846045777542408740126873),(349,13577312602188029485073),(350,86866720579599),(351,8523265060698026549423),(361,827013467078032039753745154062),(363,66796730598401720197578766),(364,76473708765660331705270440),(366,5132066197312469189003489245921297),(368,2213875018817427685390),(373,1288112508703596570),(374,32039633624114613744893962),(376,1085473625149415596),(377,7707625169460437423097580949741640),(378,136354073067610),(380,13577862111163839021104),(383,23879015370781403396653070),(385,13960339598),(386,9187347846252058771629),(387,596759038323855082094930026511),(392,5132063721132004198084110181605548),(397,16644980950),(399,136355683942486),(402,1117010367882911923),(407,279803768687284820264656019470),(409,1982585),(410,337600321554395023874052730658103417364496),(416,130307832815790),(417,2810220600318435575461016565929954237193912351),(418,15839617247),(420,2031858),(421,29319661219454985995280398),(422,6146196583131135039793402617659424),(424,136354408652983),(425,73148535320217816925634729),(426,1753270),(429,999917878961954969),(434,8928926761944420720733),(435,7121294490099514581145),(438,1117015863091470423),(439,42041358809537980382003585186760228878),(441,136354072313943),(444,136354408915126),(448,1121530462734844057),(453,74962293218737002334453926),(455,3394610777814605455386),(457,76473265958251212253388978),(459,76171551016686865574215773),(460,999920078253678746),(464,626473226892803397596241887405),(465,1135041812514029742),(471,869289297358069913),(472,6899911046515666518182),(474,104575662474891122876833821),(475,9335065932719830827163),(481,9298285036216457068698),(496,4908803685536201486117465370263599),(500,2535581007247682056356713288040480),(529,1630371792169033826),(530,1630362445917413455),(531,1630361895557619791),(539,33853944816841031007174696),(544,76473782543654718270832812),(545,76171219038350535755694252),(559,14967037982),(560,1914091971288039472),(566,130307833077937),(568,869298644482162856),(569,711654512695975969),(572,11584965138844997795871),(574,136351656935452),(576,940939013525403965817992208413),(580,3189303323845227978463814813693004512841949198),(585,389320083781145367065453020752526772199455),(587,67403444263210696227151887),(590,76473708680106232167891112),(598,869297544567718041),(605,14352107383980324208694),(608,389319253399075680964821144243586019352590),(609,133605629583543),(616,9298140884736309698590),(617,2031830),(640,1139543212648267957),(644,1139547611097211064),(649,213856219643910),(650,4543769826040101452748108612370479),(651,10551803340134145040398),(652,218254266155014),(653,5801348564849305909820899254345775),(654,222652312666118),(655,134702188298408),(656,869289846577012881),(657,18136064235217710982807566),(658,3023169),(659,3514655),(660,3547451),(661,1982678),(664,2810220600318435580413683491466363033318973472),(665,3547409),(666,1085473625618981009),(667,8966158054153451397289),(668,3416349),(669,12765583798204147130397),(670,3547421),(671,3023135),(674,1121530462063755417),(675,1589853683737419790),(676,216057524879400),(677,7895909072372517560347),(678,9298239945236414078993),(679,15704899753),(680,14905509706191610757174),(681,1139547611231617208),(684,1035950524270952538),(686,3481903),(688,34155991687194967395319822),(689,34456378341592113233592338),(690,869298093786661009),(691,828762947891486873),(692,8855364976073895190575),(693,3383611),(694,229260858449946),(697,869297544232165529),(698,1117015317497209015),(699,3210003717240777842713),(701,9150589480937136250966),(702,15906275496),(703,869295893689606289),(704,3547457),(705,1139543212648366288),(706,1135039063265108155),(707,3318087),(708,222656742391880),(709,1080963428250927248),(710,11585118278274758623261),(711,279806791001833856837592784913),(712,1418702609883955260),(714,1121528814004191399),(715,3383631),(716,3481935),(717,3514703),(718,911199131335221672207444549680),(719,131957033582773),(720,3187027),(722,1085473625149415592),(723,9335178522162772738216),(725,3383643),(726,2842911),(727,10551749296938616569873),(729,37783211944479808718872593),(730,75565907353110007013163164),(735,279807093454708262015361998880),(736,623980117333645621125818089628),(740,3383659),(741,3416427),(743,1069655456363750347394532450352),(744,76171292757748094084677788),(745,133605629575350),(747,616559428347343398083389521968),(748,5801279225698446264863704062746656),(749,1085473625417785504),(750,137455261884467),(752,36272091640008665385730100),(753,12322888959833724805134),(754,137455128600798),(755,104576695564619044209549341),(756,1139540462862344379),(757,3449209),(758,3383599),(759,9298285049412207411378),(760,10551947485558790660121),(762,3416445),(763,828762948696940713),(766,1414199006430732314),(770,3383583),(773,1771099117852870000654),(801,1121531013698519208),(815,5801308950768048777652101878333487),(829,2629919),(832,8264925050529462878257),(833,6774894316258092907795318414196783),(836,594269556427689981026525053072),(837,626473226634467903126296174748),(843,113260301246479),(844,133605629599925),(846,29319808793381737081315342),(847,626472923480504640305651679401),(848,828762948629766294),(864,111230030490276790972842000),(867,9187577560073517056184),(869,139104395731064),(871,94909975115774106667286648),(927,9150621011627119288416),(928,9150621011629736509529),(930,9150666047626010296409),(931,626465065573366618506594238632),(932,1013416029701980302),(933,72542670444344602361274512),(934,2892063),(935,1589788262728384526),(936,194067829317658),(937,8855473062466563088465),(938,136355549921511),(939,106115020226720),(940,3547423),(941,37783101309046963883597838),(942,8855148803289835233310),(943,11806425149669892284448),(944,8855419025868775497821),(945,2482463),(946,3189303323845227978463814813643456670536540174),(947,12987016787981636935697),(948,15436791929),(949,16644882646),(950,10551947470165694996494),(951,86441775180659589822799886),(953,708177871660773671217211375630),(954,16644882614),(955,1414199006430748701),(956,138555110105273),(957,1121530463808970936),(958,1121523864993988761),(959,94909975115756512602194040),(960,1139548160853393643),(961,596756921190862111961506914457),(962,37782916796570231252451357),(963,869296444452176025),(964,3514721),(965,10551893420373096783894),(966,7600896314764337471503),(967,2744623),(968,1139516821281800360),(970,16779206773),(971,29319845736440270149648410),(972,86322065391674),(974,3416379),(975,2580767),(976,9298010295745849467036),(977,1842004685268148230),(978,9335178522163108225184),(979,106115288629401),(980,69292378575947752997978706248991203359),(981,138555109851260),(982,8855274904080005603375),(983,3547439),(984,5571132908883069362190),(985,128105185640615),(987,106114953126063),(988,213310893555784),(989,9334921794992907550880),(990,136353804664890),(991,136353804435486),(992,136351656951838),(993,106115422945453),(994,9187573042176412975271),(995,1589797059895279630),(1000,1085473625686343855),(1001,2535581007247682056356711945732113),(1002,111230030526305587991805976),(1003,139104194642139),(1004,137454457462991),(1005,981870484633411611),(1006,3416411),(1008,2744607),(1009,24181431293125797785845777),(1010,9187528005075795230806),(1011,1121520015226888345),(1012,1085473625686253728),(1013,1139543209829310624),(1014,1531991),(1015,130856984903887),(1016,1134992872366907451),(1019,8265123215508995563547),(1020,14508844000472858901004302),(1021,74962293218737005958398120),(1022,138005152481459),(1023,8781519474430888452238),(1024,16242098279),(1025,8486340030308973068315),(1026,3481969),(1027,1135030266030686301),(1029,9298280542513844240600),(1031,9298010295746184970396),(1032,1126002723596443802),(1033,136355885326525),(1034,1080994768090366118),(1036,1711502556964683836),(1037,233649442512934),(1038,8781704123664878059662),(1039,166580038623282),(1040,623980117333645621126086623388),(1041,5111763965556690314089785361506460),(1042,76171218835662161023672476),(1043,1126030764498436270),(1044,37783101309053561691414554),(1045,72846562344933164710232208),(1047,1085473625686335657),(1048,1139548159443697773),(1050,34457559077345613054541842),(1051,9335137998013805895825),(1052,14020088508102268911676),(1053,133605562736794),(1054,13577366650333239574576),(1055,127008023109774),(1056,127008023118031),(1058,1657454962584191024),(1059,1121515066820534441),(1060,4169450593401801400334),(1061,1135040712868192487),(1062,157783140196366),(1063,2213875027614594449422),(1064,34154368279140337614725134),(1065,16175079631),(1066,1135039063466533051),(1067,130857387344046),(1068,101716906614956),(1069,209460992106546),(1070,1121520017173307542),(1071,136904298971351),(1073,136905573728361),(1074,8486331036855090659496),(1075,8486371569251938353326),(1076,106115221528736),(1077,1139548159779520731),(1078,8043744272225300602907),(1079,12987016787981636993041),(1080,12986944727638752886809),(1081,1292586425544015904),(1082,29319808829410534100279318),(1083,10551929440923711389721),(1084,137455262458039),(1085,16308986039),(1086,27808651491856696322809878),(1087,130857387352239),(1088,157783945601050),(1091,8892402629997260972201),(1093,10551947470165694996502),(1095,869298094524833945),(1097,104576031414278396255133725),(1098,1292586425275514912),(1099,29319698112917294823981070),(1100,1982551),(1101,10551803340134145040406),(1102,133606636503227),(1103,5756068777307792465944),(1104,62870636630567371377090700),(1105,14430101654),(1106,12765709902292852490266),(1107,29319698112917294823981078),(1109,12987052816778924392473),(1110,869295894494970001),(1111,126455716888743),(1112,1139516820946149533),(1113,869297544769020057),(1114,1139516820946133145),(1115,1589855882760675350),(1117,869295894964674705),(1118,130856783568977),(1119,940907276419107814904762695740),(1120,1013416031648415897),(1121,1589788262728417294),(1122,111225344855148633803726895),(1123,5111786265102230606628070207406254),(1124,8781474434036165427342),(1125,1121527164602605737),(1126,1126036812349235381),(1127,37783212016548400826384464),(1128,1414180314733232159),(1129,131957033582759),(1131,1117015867790123191),(1132,138555244347635),(1133,106115221553213),(1135,133606502392039),(1136,10551893412126692425745),(1137,1121530462130938039),(1138,133605361377434),(1140,137454927306861),(1141,122060287959063),(1143,130856783568911),(1144,1657421977235554384),(1145,72542670448848202592682128),(1146,1085473625619144864),(1147,111225787599529900205940815),(1148,711647911263723535),(1149,12765709898993713274909),(1151,869298094457725081),(1153,114852565094406983399596124),(1154,1085473625686147217),(1155,8892402627796627103889),(1156,1040432681274646678),(1158,126039741161334520614191164),(1160,15704924334),(1161,1094477526137757862),(1162,12987070831176628568093),(1164,1085473625417711761),(1165,136904768422005),(1166,1121502422705299632),(1167,8892402629995650359441),(1168,8929260061856581927062),(1169,86441553675605619815735313),(1170,137454725947614),(1171,137455128633566),(1172,1121502421899804825),(1173,1139548160517701805),(1174,1121523865061171353),(1175,11806479192865622065184),(1176,1139547610493149365),(1177,1139547609687875765),(1178,1121529912375042229),(1180,134706416558269),(1181,1121523865061089449),(1183,130857656107195),(1184,1085498367650693201),(1185,9224466514930870706330),(1187,869297544769175725),(1188,73450729886136926427529384),(1189,76473745663680668939780273),(1190,15571149007),(1192,34156139337730741036646417),(1194,14020088512500852293692),(1195,9187564047073396924585),(1197,911199133549191299056666550380),(1198,869298094524833937),(1199,1121502422705299616),(1200,130857387212905),(1201,623997044361407791257462661287),(1202,133606435250398),(1205,1661881594719895584),(1206,7140032177226189398194071995605024),(1208,34155991763780352463994912),(1209,34155991763778151360233489),(1210,10551929440923711381518),(1212,1139547609419415733),(1213,227808473021290068920909422617),(1214,1121523315305357481),(1216,1080961229026295952),(1217,9298280542513306992820),(1218,133606636609758),(1219,133606435176655),(1220,8929061902373466046630),(1223,14497276111),(1226,123709487784086),(1229,1824007878944710662),(1231,9335178535359059763379),(1232,8302034753246746648721),(1233,869291496448450713),(1236,106115020071065),(1237,869295895300276381),(1238,1855602349998571552),(1239,1414199008578461725),(1240,10551947455322220896270),(1242,91280688606964826207805454),(1243,15704998057),(1244,15772377295),(1245,137455262449846),(1246,137455397134517),(1248,137451437211762),(1249,9187577558973266985128),(1250,139104396075230),(1251,76473782561663619087958172),(1252,37783101309056310470483994),(1254,129207516127419),(1255,29319698112926091990843424),(1256,1085473625619234989),(1257,1126032413765877934),(1258,8855139785649448001595),(1260,194067023912974),(1262,76473782561672416254722225),(1263,130873009199294454394388527),(1264,137455128527055),(1266,166038135431215),(1267,623980117333645621125616820380),(1268,5111736730875826035725387250909340),(1269,594281645907247056202786668688),(1270,927828394320977935),(1271,13577312602188029493265),(1272,34155733468823776722681870),(1273,7600896314770914394139),(1274,8855274911783164182555),(1275,12987070831177165439005),(1277,15705022650),(1278,106114684657824),(1279,9335169527061300076717),(1281,1080977169931051089),(1282,1134992874514653275),(1283,12282224726),(1284,9150287705671201398812),(1285,9150566928848098377817),(1286,122060220588191),(1287,14429905055),(1288,8264979100320718872634),(1289,1860030631871332366),(1290,1139543212648366256),(1292,12986944725439192760337),(1293,129208187412646),(1295,8929278042715825545322),(1296,1139547611231781052),(1297,12081045672),(1298,12416614577),(1299,869297544769216672),(1300,869298644482097320),(1301,16309280946),(1302,1121502421899878560),(1303,8633787863964255625246),(1304,76473782561672416254722220),(1305,36574175493945280184918033),(1306,9187577558973266985127),(1307,623997044361407791257462669479),(1308,12987016787981905813536),(1309,1139516821147680944),(1310,9150670557826466054312),(1311,8228225256203448934566),(1312,12765628834750780792858),(1316,137454457438415),(1317,131407277580456),(1318,1121523865061171383),(1319,103915929870504),(1320,1117015867252736089),(1321,869295345208991904),(1322,869295345141883040),(1323,7896134288640320413774),(1324,1103483076057931942),(1325,14899396694),(1326,123708011454494),(1327,8634085116382599127127),(1328,1135011022429913244),(1329,12685050024),(1330,1139516820946280621),(1331,74961665957351763972653145),(1332,71939646385083585823883432),(1333,75869024256231153060970662),(1334,76171514199768713148104873),(1335,58337570707452373748801708),(1336,8560298174177856389209),(1337,842273747646120104),(1338,1121502422637977753),(1341,279803768576604355822398685198),(1342,279803768576604364068803043354),(1343,14698610903),(1344,100615985487958),(1345,106114214731921),(1346,139104194642107),(1347,16980582643),(1348,15503843494),(1349,16040779926),(1350,16846086294),(1351,16712081639),(1352,16108069098),(1355,1932061834408574990),(1357,1932097572630626336),(1358,1139516820879220912),(1359,9298086833846011830353),(1360,7600761199081552486428),(1361,614091106047884545612613812392),(1362,869298094457921712),(1363,869296445190406312),(1364,106115288719532),(1365,824257699600760999),(1366,5111721881941108017167564483813408),(1367,133053592060083),(1368,851281496925184150),(1369,12685041832),(1370,75264635363083714307678375),(1371,1139516821281865896),(1372,9298285036216658911388),(1373,8265118726757004017815),(1374,9187532497135517229232),(1375,9150666055327893749926),(1376,15503581350),(1377,1135044561695826105),(1378,7121168378859754864656),(1379,58336611359628461123166238),(1380,9298276032309361516649),(1381,869298644012302493),(1382,106115557032093),(1384,8043428987816261165072),(1385,133606636503259),(1386,133606636478623),(1387,621519046707045605875471753385),(1389,869295895300268189),(1390,8265069165717538734161),(1391,9187523484988258820246),(1392,15503646895),(1393,1094475876803190950),(1394,75264487744112721214759080),(1395,828762948696940719),(1396,106115288719480),(1397,309519165923789311318398599185),(1398,139104529850546),(1399,869297544836341935),(1400,1085473625417834669),(1401,72845492303137862524829848),(1402,106115557187752),(1403,9187564022332975931565),(1404,1008928926641356951),(1405,76171514159208275599876276),(1406,15704957102),(1408,968375087236792473),(1409,76171551124784803583828151),(1410,9335137991417541386413),(1411,1071985918629044411),(1412,76171551124784806737887406),(1413,76171513956544643033604265),(1414,73450729886136926427553966),(1415,9298276039460415545527),(1416,9298253493974487998647),(1417,869297544769167533),(1418,9298249016208954138736),(1419,9150566931049000927325),(1420,869297544769200304),(1421,869298094524981417),(1422,137454054662319),(1423,1058448729051652264),(1424,7121285486199533084817),(1425,5111786265100164368629280071893022),(1427,76473708765686720051503284),(1429,1121520016837296279),(1430,76171514087150681561948339),(1431,5132063721132225743661129644015793),(1433,8523238036351483216022),(1435,130857387352233),(1436,76171514204273958687506601),(1437,137454927175895),(1438,137454927143119),(1439,76171514204268461733347497),(1440,138005421367527),(1441,1139513522210095258),(1442,824254950418882710),(1443,2292167328366708793777896890294289),(1444,76171551102239317522047154),(1445,122609975640142),(1446,136901546647657),(1447,1139543212782157992),(1449,86446239585456102966550542),(1450,139101174472872),(1451,139104932995265),(1452,1139547611231748280),(1453,8265123242997524987979),(1454,1491059),(1455,264946977058585753522872246294),(1456,16175136999),(1457,1884215),(1458,1884342),(1460,123159933321309),(1461,85771571437601),(1462,684626314707345437),(1463,711654509138894875),(1464,6862891406993494630427),(1465,157783073013774),(1466,7896044219949998620695),(1467,1008885483583037465),(1468,136355683975258),(1469,27505239328232134236430353),(1470,133055940337760),(1471,1139516820946329760),(1472,2951834876849242365966),(1473,133051376934940),(1474,136355683467292),(1476,14698602646),(1477,279803768724178316658479456278),(1478,869298093987979409),(1479,11806425149670160719904),(1480,14899929111),(1481,20268327079),(1482,1121502422369714342),(1483,23878056036510077672480790),(1484,1771099117852869967886),(1486,7895918079570966880271),(1488,129204697292968),(1489,106390084321065885076029457),(1490,7895909093815544946774),(1492,10551893420373096783898),(1494,9298262498974652268700),(1495,1135011022429954204),(1496,23878498812415989965340694),(1499,76473745663671871773016216),(1500,9335174031210414801065),(1502,14020088509750865256508),(1503,111225787599529898594918417),(1504,1360184397399375886),(1505,1139543212648169648),(1506,139103120883931),(1507,1032517559593652392871789813820),(1508,76171551124784803315335318),(1510,76473745650164369345388712),(1511,7464798319193892805515998273077280),(1512,139104529866933),(1514,103916131229862),(1515,13577348638134156230704),(1516,86441553765684210439553055),(1517,139104530317534),(1518,73146875104243433854066857),(1519,626472924550667999259517182118),(1520,101167352037399),(1521,747802228713698135722657308686),(1523,2535541388330389455694742132350993),(1524,1589839391898198045),(1525,616566985941803192001534238888),(1526,9298248970029465772060),(1528,1116995524207468631),(1529,136345952133207),(1530,29319698112926091990794254),(1531,29319698112917294823948302),(1532,119855156830301),(1533,1072111691360566120605158727694),(1534,2031703),(1535,56524071293059089365827752),(1536,136349106233360),(1539,7140022266146067064092308141244433),(1540,16778674290),(1541,1734165097308804530190),(1542,55617340012288087267999775),(1547,122610312241306),(1548,9298239996914467348573),(1549,76170554586208780323364894),(1554,5050872178460365669648960066953369),(1555,1049439880529387670),(1557,138554706460759),(1558,871584749912597875665628561425),(1562,102816619585623),(1563,9187577550176100221080),(1565,6774894325927765439244225722310673),(1566,871575681714698272472981307409),(1567,75264635264004517740200026),(1568,83569393999959),(1569,86441406191725022686732313),(1574,14966972446),(1575,14966972506),(1577,133051510874142),(1578,129205167095976),(1580,9335169524304802873450),(1583,1884275),(1584,1982694),(1587,29319845686878681667207182),(1588,42041622567542506888633104670166089742),(1590,16376553695),(1591,1139547610761625687),(1592,5132063715387909427436043535450266),(1596,9298140877039728304144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1948666,get4 s1948666 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1948666 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a614b81310595 0x1b4a303c1830f4d 0x1a72114c22906fe 0x11f417a84131282) (w 0xde44f6850f0eea 0x8a433280ff0a6a 0x16a416382930296 0x251c16687ed0ae6)) (q (w 0xa4c0a582290246 0x181c4a382c70fda 0x15ce256814a86f3 0x84c2da45a98252) (w 0xf640a585450526 0x28a22a2c8b30a1a 0x62347c1e103b6 0x11c0a7800b00b6))) (q (q (w 0x14cc0d980e701d2 0xf942e187af0eb2 0x1be40ff83b3062e 0x1c1434886e50c22) (w 0x1fb4334814b0c9a 0xf3434782c901fe 0x27b40de8b570a8a 0xde40f081db0b52)) (q (w 0xefa005c8b30a6a 0x140c0a582130726 0x143414c84390a0e 0x22cc1bc81e103b6) (w 0x5403b867d00ce 0x11e3a6896c8033 0xbd434e83170121 0x168419c405b88fa)))) (q (q (q (w 0xbcc3dc80030922 0xe341f1833b05da 0x1f742fa85b7114a 0xc7419085410c0a) (w 0x2d2c34e89b10152 0x1bcc37a864b0c1e 0x48c4f687c100b6 0x319a001c3d9100e)) (q (w 0x184437c83b3062e 0xf34382864d0dca 0x3fc3f689ed0006 0x2c00c8a290592) (w 0x6f422e84211166 0xde40f081db0b52 0x19f403b80670a6a 0x7840ed8787002a))) (q (q (w 0x5433e807706f2 0xa54164400380ce 0x79a005c1290b52 0xb2416381370306) (w 0x19c00a807715ea 0x1dc03386070006 0xa6442a4019802a 0x1dc28781290592)) (q (w 0x19c00c825d0006 0xd8c5fa405b802a 0xecc51c4091925a 0x1dc14c85848247) (w 0x53e00a80670006 0x774634842f1091 0x319a0ffc09701ce 0x280c33281ff100e))))) (q (q (q (q (w 0x1cfc4f741ff93da 0x26c42a188050812 0x1c6432886150e0e 0x1df40ff86e90cda) (w 0x27b4459850f07b2 0xb1c0de82c901fe 0xb2407f809083ff 0x20c2048c2c7037a)) (q (w 0x19a41b4895105ae 0x143433986770c06 0x7b424942d7879a 0x7b6210869b0dfe) (w 0xb5c0f6836f08c5 0xe2416480ff0122 0x17b42ea8a03079a 0x6f433e89ed0362))) (q (q (w 0x7fc2878855058e 0x53c163817702d6 0x6412e805b1506 0x1dc33e80670006) (w 0x21342494091802a 0x24434a866d0df2 0x5ac0ff8389079a 0xb2416381bd02ee)) (q (w 0x16c54189ed029e 0x19c001801904ba 0x1dc21080150cfa 0x66107814a8007) (w 0xb2411a805b8342 0x9340948081059a 0x11e02380e880cf 0x1942048c7f90cc9)))) (q (q (q (w 0x10bc46f414f8206 0x17b42ea846304fa 0x195c01983150366 0x19f433281070c96) (w 0x12ac37941ed837a 0x226c1d980cb03ff 0x19945cb86f50c96 0x7b429880910f1a)) (q (w 0x54001824d00ee 0x7b603681bd0cfa 0x29c0d9876301d5 0x1ab433686510066) (w 0x219403681ed0dd2 0x2f54107814d046a 0x9343c8814b1352 0x9ec00a800300ce))) (q (q (w 0x6840de867d056e 0x7b400c8b0083db 0x54001824d0342 0x238c023875c8033) (w 0x1b404985310122 0x86c107814d046a 0x4c407f824d17aa 0x19f4033813713da)) (q (w 0x18240538600808f 0x298a048c9f50392 0x6416682b7008e 0x54001824d16aa) (w 0x10340a68a1a808f 0x12d423281b30e2a 0x37c2a188050aba 0x185437c868115ba)))))) (q (q (q (q (q (w 0x11c37486ad0e32 0xb3409b89ed056e 0xc033824d0032 0x6633e801500ee) (w 0x93400c8ab31601 0x198200cc0150006 0xf9455087650b1a 0x149c3c4865f0ee6)) (q (w 0x27b42ad855f0f3a 0x1aa2023c9ed035a 0xadc4c040678a96 0x6416482c7026e) (w 0x6600a8003049a 0x1b4433e8b970cc9 0x8d4119806d029a 0x3fc0de8b1f01bf))) (q (q (w 0x2c57a82c9058e 0xc12680770032 0x7843a5400b802a 0x184a00cca831346) (w 0x1c320d6c6010d3a 0xf920f6c6570d3a 0x1e2432f8b531422 0x7240d9855f0a4e)) (q (w 0x280c14381ad03da 0x1a045a341ad93da 0x1c6430a87070e2a 0x6b437486ad0cda) (w 0x3fc09882b1142a 0x5ac0b882cd0efa 0x20c11b807f029a 0x51c126807707b2)))) (q (q (q (w 0x2c00c8a83028a 0x1fe00a80030cfa 0x19a40d6c4b50cdd 0x97625a861683db) (w 0x7b415bc10f0c22 0x1be425a871485af 0x7b416b8b9885db 0x8dc03680b505da)) (q (w 0x4c416681bd02d6 0xf3454189ed049a 0x1a7c20c817c85af 0x8dc049808f016a) (w 0x1e3c169408f828e 0x27b43ae86690366 0x2445b980e685a7 0xbb650182d313da))) (q (q (w 0x27cc03385e31005 0x157c293859b01ce 0x56416982ed0366 0x27b4501808f029a) (w 0x51c0a282b1079a 0x2d438a408f81fe 0x2b7405387e305aa 0x1c6430a86f90ca2)) (q (w 0x23c37486ad0cda 0x934166829f01fe 0xb5c15883cd1506 0xc00c867d00fe) (w 0x51c0a2801500ee 0x2d643b540778016 0x5dc0b58989016a 0xf3416b82b100ee))))) (q (q (q (q (w 0x5140a3824d00fe 0xc33e800b0032 0x24b43b54019802a 0x8dc0418093016a) (w 0xb24163817702d6 0xc005824d0032 0x5ac58c4019802a 0x9340418b01046e)) (q (w 0xc0058019009e 0x26a45654003802a 0xc1e983548017 0x13e2d282ca8033) (w 0xb2203bca230595 0x9842568929149e 0xc8c014869c80ff 0x193433486f70dfe))) (q (q (w 0x4dc3f6808f8c22 0x78451d426181fe 0x4c43f682b0853f 0x1272169c2cd058e) (w 0xf4c5aa82c703b6 0xc00c824d16ae 0x1e404a42d5802a 0xb544c082c6812b)) (q (w 0x9345aa82c9026e 0x19fa16ac0150032 0x1e0c3b5408f811e 0xf4c0f08b57059a) (w 0xb5400c824d0006 0x2ee432c42d7802a 0x12c425a83a70ca6 0x1d345a942ed812a)))) (q (q (q (w 0x125c17ac86f05e7 0xbb4355870d0c26 0x11cc0a3869f06c6 0x2934049823685db) (w 0x28ec164817702d6 0x93445a82ed0532 0xe9c32d42ed9506 0xbd218ec0950956)) (q (w 0x1c44309849706d2 0xf3c18e86ab0e1a 0xbb41a883d708e6 0x22d454183cf189a) (w 0x6416a83d7049a 0x19f400182d7002a 0x2a0c23982d7011e 0xf5c1e783d305aa))) (q (q (w 0x6412688b50006 0xa047c6d7002a 0x2b2c44742d5989a 0x934176c9a905af) (w 0x248c14280ca85eb 0x193438286110d52 0x5bc23983d3012a 0x2d4a190c24d07ae)) (q (w 0x1c4c24b82850196 0xf3c19086ab0c9e 0xf5c126816f08e6 0x2bdc5398c248643) (w 0xf3c17a832104ae 0x7a45e3854084af 0xc7c00382851246 0x193438286110d52))))))) (q (q (q (q (q (q (w 0x28aa190c50d012a 0xbcc603433b83d2 0x1aac37b8613092e 0x15d4179c4730642) (w 0xb54126816f04ae 0x641eb82f5100e 0xf3c047801507a6 0x31b413e42578006)) (q (w 0xb240ec814b0436 0x3fc0838473059a 0xf4c1eb82f505aa 0xc00a8019049a) (w 0x1c14281268643 0x1aac3278713024f 0x1c1409386a886a3 0xc841a880950c9a))) (q (q (w 0xbd440382d5049a 0x23c00a83d30032 0x1fa093c003079e 0xf5c17a812704c2) (w 0xc1e983cf0032 0x196a03fc257002a 0x41c093c64d0956 0xdcc17a80948643)) (q (w 0x1c19d831e86ab 0xd5432687050d52 0xbd440382d50642 0x23c00a83d30032) (w 0x1fe03f8003079e 0xb34256825111e5 0xbd412b807f04c2 0x6412683cf07a6)))) (q (q (q (w 0x1fe00183d7002a 0x7b61eb83d303d9 0x1ca412bc79d0f51 0x3a425a85410d5e) (w 0x143412e810f0052 0x43c5f3425d8516 0x1bdc354861105ab 0x232c0f6825d0e0a)) (q (w 0xf4c2878a4d06c6 0x11e435c41ed879e 0x1e742db8c2d074a 0xa407485410c0a) (w 0x9761b98c01021e 0x1844191810f00ad 0x1c1437b86ff0d52 0x7a40f6866504ba))) (q (q (w 0x8dc119898900da 0x9ec0f0817702d6 0x4c4459888f059a 0xf5c12683cf07a6) (w 0x17020f6ca83028e 0x8dc25180931226 0x5dc0b58a4d09aa 0x9760a28147049a)) (q (w 0xb4c158822904c1 0x93412e891d059a 0xbca114c145028e 0xb4c0b5823317e2) (w 0x201c0a28147049a 0xf5c1148c4d1506 0xbca12ec3d3079e 0x3134114825d0af6))))) (q (q (q (q (w 0x1fc54181ed100e 0x5400c83cf07a6 0xe00183d7011e 0x7ba00ac1db058d) (w 0x120427a8059067e 0x17d4064858d11f6 0x150429c879d0fba 0xa1401481031362)) (q (w 0x19f400186d68033 0x16624f8c368007 0x1fe088810d0c51 0x23e088811f0c49) (w 0x18c43138bd90c49 0x94c12d411f8c5a 0x1d9c014874e83db 0xdac25887330c3a))) (q (q (w 0x20142db8bce8453 0xc8c07485430c0a 0x8a430886ff0052 0x6cc1a6814a84b7) (w 0x5340ac80290646 0x1d411b86110dfe 0x1434131825b00da 0xf6c0d58003176e)) (q (w 0x18ea12dc3d3037a 0x4cc12d862f0962 0x24741648059176e 0x6ac001824f0a12) (w 0x96e15683d307b6 0x134a12ec4ab0c79 0x96e33283d304b6 0x1994130c10d0c55)))) (q (q (q (w 0x6ac001825b05a7 0xa3c384425b87b6 0x2622147c6af0ca6 0xbce0ac841516b2) (w 0xa6415383850d3d 0xbd612783db16aa 0x77c0ec80590295 0xbd448e82c9027a)) (q (w 0x196a02cc3db049e 0x1bda17ac71110ea 0xbd4255864d10ea 0xcee4848b548643) (w 0x1dac19d824b16a9 0x4f40ec849c869b 0x8dc16382c902b2 0x1d431e43558ed6))) (q (q (w 0x74063436f8956 0x168c19c82d1067e 0xbc28c80050a5e 0x1d6429e89b10052) (w 0x6441f187970b86 0x1bc03880a9074e 0x18bc32686f70296 0xd54122824b06de)) (q (w 0x11ec190806d069a 0xc02c8a510636 0x16d2002c3db0356 0xb1c164813d1642) (w 0xf4c002401d8a1a 0x1633283cf04b6 0xbe08681070c45 0xbc31281170c81)))))) (q (q (q (q (q (w 0xc12d8005018f 0x52a002c3db0356 0x79409e425b8496 0x1aea168c2c9058e) (w 0x15dc3de4005800a 0x310c18a88948643 0xc86190864a8673 0x1cd219fc33903fd)) (q (w 0xcfe19f83558956 0xcc18a80a7112d 0x188c31c862d0c4e 0xc528833f06df) (w 0x29f219fc3db0356 0xcfc37286ff00ce 0xf6c0d5800314a2 0x310c05887bc867f))) (q (q (w 0xc12e83210066 0x2622058c3db0356 0x11dc27e817118da 0xa9c14c850f08ea) (w 0x19c5d4432183c2 0x1d6405886e506f3 0xc8418683e70b86 0x6ac0018a51067e)) (q (w 0x2d5414c827b07b6 0x6f459080de8163 0x77c24e40df858e 0xb24163813d03b2) (w 0xf6c0d580030162 0xf6c0d5800300b2 0x2c61278bfc80b3 0xc943a3432180b2)))) (q (q (q (w 0x141c21f86fe864b 0xf8c1f3839f062a 0x19c07386050b6e 0x1b940a58033064a) (w 0x92c5288b550642 0xf6402c8245049e 0xf6c0d580030a1a 0x129c43c86f080b3)) (q (w 0x272190c50d0de6 0xf34190803314f6 0x18b41bb86f28643 0xc5434e8a0a864b) (w 0x28243a283250066 0x2840518321067f 0xc638814b0306 0xf6c02c83cd0356))) (q (q (w 0x146a051c24b048a 0x170c3ac865f05ce 0x27418a89f107ce 0x16dc5b483e2813b) (w 0x1b4401984c10c0a 0x17fa190c3db079a 0x1b841bb8637106e 0x28e418683170e8a)) (q (w 0x282c1d381e30d3a 0x150430287dd0b6e 0x282419280330982 0x6ac00180a30642) (w 0x2adc02c83cd07b6 0x8d2051c2450496 0x21d4378806d03e6 0x192c3798b4b094e))))) (q (q (q (q (w 0xc543b083e283c7 0x130430280970b6e 0x25e1e681e30066 0x25a0f1c033065d) (w 0x7640ef814b067e 0xb1c00e813d037a 0x6ac00182d10592 0x28c1ed8059079a)) (q (w 0x12a419d86ea812f 0x1bcc5a5887500da 0x12144c443218c96 0x11d423b84fd02e2) (w 0xc3418a876103c2 0x18142db83e307ce 0x143419080330982 0x2d5415382990a1e))) (q (q (w 0x1641e680a3012e 0x31641bb86368147 0x1d140f084751786 0x72c34e830d062a) (w 0x28241928a0b0066 0x143c04b8b550146 0x1641e681ab0006 0x127c4e3409787b6)) (q (w 0x4f40ec81df0296 0xf3428682c9058e 0x12bc37840a3849e 0xcc04e43218dd6) (w 0x2d6427e83450642 0xd5c11b8171146a 0x2d5434f82f306c6 0x14240518299054e)))) (q (q (q (w 0x1641e68097049e 0x19941ed81ab0006 0xf6c0d58003018e 0x1c0c19c873480b3) (w 0x25e1ed8a510c7a 0x1b4c31583390db9 0xf6c0d5800314a2 0xee42838b4f0da2)) (q (w 0xab428683db07b2 0x28e0998a02813b 0xf8c190c39f0b4d 0xcc07386050b6e) (w 0x31c4050850d0da2 0xc8451c432f855a 0x34447a43218a1a 0xc843a2814b160a))) (q (q (w 0xcc07386050b6e 0x31c4050832f064a 0xab41ed81ab0006 0xc86125824f048a) (w 0x1b52197c1330ac9 0xf9c2e1875917b2 0xf3435286dd062a 0x20aa04ec09d0da2)) (q (w 0x143c197843f03b6 0x2740a5833b855a 0xddc35b409d87b6 0xc9408f8bd9067f) (w 0xddc37043939416 0xc8404e84198c56 0xc122824f0496 0x27602c83db0356)))))))) (q (q (q (q (q (q (q (w 0x1ae0d18a0300d5 0xab428683db0676 0x11ac1098a688643 0x143c28685070a0a) (w 0x187c1bb85fe8677 0xf8c1f28325062e 0x10841cf833a8843 0xc0f38b570296)) (q (w 0x170c19083db0356 0xab416382c90266 0x141c42287448677 0xf941b1839f09b2) (w 0x7840bb8a0307ce 0x2fec2e185df0676 0xb1c09981bd13da 0xc286809d0592))) (q (q (w 0x16415683db0356 0xf6c0d5800304c2 0x103c4b940598cca 0x102433b866f06ee) (w 0x8dc287835709b2 0x1402c86ba813b 0x166053826c800b 0x2762130c24912f1)) (q (w 0x12ac308433b837a 0xcbc23bc61f08d7 0xcec016814b055a 0x49445882cb049e) (w 0x2e3219dc3d5055a 0x12ac36944798332 0xed4381447d87aa 0xf5423e865b0d6e)))) (q (q (q (w 0xed62cb82fd0b56 0x3bc2618b2f0595 0x16dc1da8c710306 0x1a2a1dac2ab0676) (w 0x1bda23ec2ab0a1a 0xf541da849186e6 0xf4419d824f08fa 0x11f450143b587b6)) (q (w 0xf5c1e883db076a 0xcee15584790676 0xb1c07981bd1369 0xaac19d83b58592) (w 0x187219dc5c30f5e 0x30041278bb70962 0xcec23c802d0c22 0x6ac001814b0556))) (q (q (w 0xb2a19dc3d507b6 0x11e41eb81250642 0x280c1f343218556 0x11f61ed8a5108fa) (w 0x93c284806b1239 0xaac23c832108fa 0xf5c1ea83d10a1a 0x6ac001833b0296)) (q (w 0x1ae1eb86d107b6 0x4ac2c58b570939 0x9141538aa50592 0xf540d5806b0292) (w 0xb1c07986a080d7 0x184a190c24b0592 0x21b4135433b9876 0x12ac151447d8d52))))) (q (q (q (q (w 0xa8e2e1852904d6 0xdca249c0b50d05 0x7a423e84930546 0x3cc166816b0466) (w 0x92c45883d1069a 0x1ac190829904f6 0x165c2e1852907aa 0x4ac45642a38b6e)) (q (w 0x1ac12582a3069b 0x7fe0ff86e48547 0x2a821b9c3d707aa 0x10841f3831715a2) (w 0x22c41e883730546 0xf5c035824b069a 0xa8e1ed81ab0006 0x1bec1d3802700c5))) (q (q (w 0x1934354886d0c22 0x103415d40278c5e 0x12d45ac87230c2e 0x6ac001802704c6) (w 0x1bda013c59707b6 0x9e2cb80270676 0x15a437582dd1001 0x2014013860f0dde)) (q (w 0x170c2db85bd0a7a 0x14241798a0307ce 0x5840a383d10546 0xc8414c827b1162) (w 0xf5c035824b069a 0x1a7c528402787aa 0xc8414c802706c6 0xf5403581470496)))) (q (q (q (w 0x9e1ed81ab0006 0x18e317811d0c21 0xc315811d0c19 0x91412883db0356) (w 0x9c07f82ad0596 0x188c08e860080d7 0x45c32442a396da 0xaac23c41178c56)) (q (w 0xc035811685bb 0x8fc01383db0356 0xa8a035c02701fe 0x1ac12588b1069a) (w 0xf6c0d58003004e 0x1a92002c0050d76 0x170c3ac866517b2 0x1ae197814a804f))) (q (q (w 0xf9c1f1831718f2 0x9e013823f8712 0x3134179c9230c21 0x1a9a19dc5d907a6) (w 0x124e3de837387a6 0xe9437a83d30e09 0xcec30285b707c6 0x9c249814b065e)) (q (w 0xdce1b986a8804f 0x1822052c3470149 0x3132249c0e90052 0x12761a383d9014a) (w 0x9e1c483db004e 0x12b631f83770e79 0x9c20cc24f0831 0x9141ed81ab0006)))))) (q (q (q (q (q (w 0x2f643324027849e 0x1222282c5c30eb2 0x1b42244c6610f1a 0x1d641c484890a0a) (w 0x193228cc3e30b86 0xdcc382852f97d2 0x14d617b83d3189a 0x146229ccbe90de9)) (q (w 0xf6c40383e30a6a 0x1d6424445198712 0x14161c485c30a0a 0x17ec3ac83930cc9) (w 0x28241c4828509ee 0xcfe19f86268727 0x10bc186891f0e89 0xe4c21083e51472))) (q (q (w 0xf4c192850f0a0a 0x6ac001833f14a2 0x6ac00184ad07b6 0xe4e1c483db100e) (w 0x21dc31185fd0c7d 0x17c4322453596de 0xf6462685350c4e 0x170c1a387590a52)) (q (w 0x201c1c983e30a32 0x6ac0018389004e 0x112013c24f07b6 0xb6c167800d003e) (w 0x144c17e85930a5a 0x2cc03883170f46 0x39c0748611015e 0xcc0c8832f0952)))) (q (q (q (w 0x19a4317814b0e06 0x6ac00186d5079a 0x14cc3ac80c307b6 0x362db85970b86) (w 0x184200fcb4b0dc9 0x1b541e6814b065e 0x1ef41e686aa808b 0x11418b83e7001a)) (q (w 0x310c31e400d803e 0x1d641a384ab0f7e 0x2ff400640af8b86 0x313c122824f004e) (w 0xf34505400d804e 0x19a2059c3db14a2 0x7c32f83cd06f2 0xf345d287048323))) (q (q (w 0x1bda167c3db100e 0x6460c883cf07a6 0xb3c1f185c30eb2 0x18b44f9887685b7) (w 0x193c03a823c86f3 0xde41e786310d56 0x170c3ac80af038a 0x6ac00180b305b6)) (q (w 0xecc32d40af87b6 0xd1c25587ab038b 0x192c1d986f48a27 0x14ce28983e28a5b) (w 0x2cc00682db015e 0xf6c0d58003004e 0x6ac00182d3049e 0x2fec332400d87b6))))) (q (q (q (q (w 0x14d62e188f9004f 0x1d6429a833b06e5 0xf4c54f433b8b86 0xf9c1f183a50e0a) (w 0x21dc2ff45358676 0x124a2a2c0b71246 0x124e1a3854516ea 0xe241ed849d0a69)) (q (w 0xcec1d28420893b 0x29441b684ad07a6 0xf6c0d58003093a 0x9e4f680268677) (w 0x12762e1836d837a 0xbce1b982f30cd1 0x14d617984930cc9 0x1d6424e82f707a6))) (q (q (w 0xf6c0d580030b86 0xf8c1d28a9e893b 0x147c5f5454587ce 0x147e4718a4d03b6) (w 0x134439b8bfb0b9d 0x147c50183e5074a 0x6f44f6854506c6 0x147c37f454b8712)) (q (w 0x184416a8ba306c6 0x15de1b986690e0a 0x76c2bdc8cd0295 0x21bc25887370e76) (w 0xe241f183a518f2 0x18fc5d185fe8b27 0xd8c1b5851f0c72 0xbdc1e985770b26)))) (q (q (q (w 0x143419d849d0a96 0x6f41ed81ab0006 0x19a41e6866a893b 0x125c4ba457797f6) (w 0xf4c62686310dee 0x170c3ac836d079e 0x125e1ed81ab0006 0xc5c30983cd0c21)) (q (w 0x4cc5fe8593803e 0xc05983e70592 0xb2407f83db0356 0x1bfc1e6870c8b37) (w 0xf942ce83630a3e 0x15dc2c985df07ce 0x185a2bbc9ed037a 0x187425a849b0ef6))) (q (q (w 0x2b8a2cec3170962 0x12c43fc86f1029a 0x52c2ce862d00ea 0x6f41f38a0303b6) (w 0x16761ed81ab0006 0x147c2068a030fa9 0x16741b1836b14e2 0x6ac0018bfb0bbe)) (q (w 0x16761a381bd07b6 0x180c333836b1431 0x166c2bb859d0c4a 0xf6c0d5800313da) (w 0x3fc099849d092e 0x15de00682c70592 0x1c3c25a849b187d 0x76c0a580a50962))))))) (q (q (q (q (q (q (w 0x1bdc1b5886f0e1a 0xf4c0e086310c26 0x127424b8577079e 0xf6c0d580030266) (w 0x3416382c901fe 0x1cdc1d98656892f 0xdbc2968339093b 0x306c51c436f87c6)) (q (w 0x15de33c86670ce6 0x6ac0018c4106dd 0x28e436e459b87b6 0x15dc2cd82cf003e) (w 0x201c43886f68b37 0x166c1e783d30c62 0x166e1ed81ab0006 0x1d645fd803306f1))) (q (q (w 0x19d446f866e86f3 0x12c425a842f0a36 0xdac18a846307d2 0x189433386731836) (w 0x6ac00183790cf2 0xde63ac81bd07b6 0x7041a8c80706a1 0x20140c88379079e)) (q (w 0x170c2de80af0eb2 0x222a0c8c3db0b36 0x192c37a82850196 0x15dc3fc8b970f1a) (w 0xdac3124379940a 0xc0c1bc451b812a 0x8cc11a814d00da 0xe4c471814b0426)))) (q (q (q (w 0xc0e50283e306c6 0x1d645ec85390c95 0x122433283798b86 0x14e62e187590712) (w 0x193403380610295 0x281404a83730e0a 0x14e417b83d30cca 0x1440c883030b72)) (q (w 0xb4409e81d90096 0xb1c07f81bd092e 0x6ac001800d0592 0xcec059400d87b6) (w 0x6ac0018363149a 0x21bc60c405187b6 0xf8c50183cf18f2 0xf4c044419187ce))) (q (q (w 0x1440c885c3004e 0x7840b58177046e 0xb1c07f81bd03be 0xc006824b0592) (w 0xf62006c3db0356 0xf6c2c983470486 0xd8c28f80b2804f 0x1a240ed802707ce)) (q (w 0xf6c0d58003027a 0xb2400681ab01be 0xe942564027858e 0x15142a580518842) (w 0x90e1ed81ab0006 0x90c00ec1330039 0x6ac00180270712 0xb1c164800d07b6))))) (q (q (q (q (w 0xd8c28f8a50804f 0xf6c37183a507c6 0xdac3824243858e 0x90c34443038c7e) (w 0xf3c1e986d5058e 0x6ac001800d004e 0x9c1e7801d07b6 0xf6c0d580030592)) (q (w 0x143c1124027801a 0xf6405c82790b4a 0x6442c9834712da 0x93c122850d07b6) (w 0x1b72112c3e7061a 0xb2c368833903ca 0x4cc3158665008a 0x10c1ed81ab0006))) (q (q (w 0x1160e2873c8087 0x8940218513059d 0x6ac00180b307c6 0x93c122800d07b6) (w 0x1442a24043804e 0xe9411f86f480a3 0x10c20c83e3140a 0x9141ed81ab0006)) (q (w 0xe943d54043804e 0x29441f186d5038b 0x93c02183cf07a6 0xf6c0d58003004e) (w 0xdb40d580de804f 0x22411a4043858e 0x17fa112c1f101bf 0x19a211fc8770052)))) (q (q (q (w 0x1a22121c6110b5e 0x6ac00182250b4a 0xf3c1e9801d07b6 0xc16482c70086) (w 0x19aa00ec3db0356 0x10e05080b901ce 0x7dc18d83cd16f1 0x143402180b984f2)) (q (w 0x170c00e824f0eb2 0x1bca021c00d004e 0x143c1c54225844e 0xb9c1ff8720844f) (w 0x280c55f82fb05fa 0x6640da8225044e 0x67c0c1822b03ee 0x165c287850d04f2))) (q (q (w 0x2840664227849e 0x1ebc021814b044e 0x7412285b70eb2 0x27b400680270b86) (w 0x10c09e80768087 0x9141ed81ab0006 0x3401385c3003a 0x74122806a8087)) (q (w 0x10c00680270b86 0x1ae28680b88087 0xcc3168075003d 0x1efa00fc0e701ca) (w 0x28400f866b079a 0xf6c0d5800300d6 0x170c00e824f0eb2 0x2e0a035c00d004e)))))) (q (q (q (q (q (w 0x28432d827903ee 0x2e628680e71362 0x2e40198b030449 0x129c59140b98a1a) (w 0x10c03580b90cee 0x7412787590a1a 0x10e00680270b86 0xc6c035c24f1605)) (q (w 0x74127804307a6 0x3428680270b86 0xc0598bf4803b 0x19ca013c3db0356) (w 0x2fec3128603013a 0xe2402883d90b86 0xc4f68a03004e 0xc6a013c3db0356))) (q (q (w 0x244c4c1802707a6 0x77c0f0816b02ee 0x51c12582c7037a 0xc169800d003a) (w 0x238a006c3db0356 0x83c10d823515f2 0x295c29683e2803b 0x188c0918638804f)) (q (w 0x1bfc1678a388087 0x10e181804306d6 0x3204ec3db06a1 0xc00e814b0336) (w 0x7600683db0356 0x2cc16d83470111 0x2e61ed81ab0006 0x2e4502839307c5)))) (q (q (q (w 0x222c28286668173 0x2bc3ac83890912 0x8d403680b90b86 0x2e600682a5041e) (w 0x2bc059853305b5 0x2be1ed81ab0006 0xe4c1ec83470a31 0x52c15480af0712)) (q (w 0x341ed801d0172 0xf3c04e81c0803b 0xc10780de813b 0xf4c00683db0356) (w 0x23406440af803a 0x1aa432680671116 0x6ac001851b0c5e 0xdac334408d87b6))) (q (q (w 0x17ec29e808d0c4a 0x238c065848f09ea 0xc1f183630606 0x3413d83db0356) (w 0x2e65798474811b 0x254382852f0d51 0x6c19e81ee8193 0x13d424081750b1a)) (q (w 0x19e431286610c82 0x14a42d585f50192 0x170c2db85b90a7a 0xaa4403809d011a) (w 0xc10f84bd0296 0x3413d83db0356 0x2bc00e83cf07a6 0x201c04a85188037))))) (q (q (q (q (w 0x313452886d5159a 0x741e783d30036 0x341ed81ab0006 0x2eba00dc00d15ea) (w 0x6c1228471159a 0x6ac00182d3001a 0x143c4ab401b87b6 0x77c0998a2c803b)) (q (w 0x6441868956811b 0x1b5204ec50f07ce 0x5ac51680d5182e 0x3a4050806d046e) (w 0xf6c0d58003003e 0x199404689ed0496 0x3404e85c30eb2 0x1c32057c01b011a))) (q (q (w 0x305c37386130576 0xf3433440c9900a 0x3a4312866b06d6 0x33c03680c90a86) (w 0x105c516823701aa 0x2934206817702e2 0x6ac00180af06c6 0x27b4006824b07b6)) (q (w 0x309a057c01b011a 0x92c47184d506ae 0x17d45de87728193 0x3362e185b90eb2) (w 0x1cdc39481c9168d 0x134463c86b90dea 0x105c50183e5074a 0x15141b1897d149a)))) (q (q (q (w 0xf64064848f019a 0x2344f680af0712 0xa5c00d827b07b6 0x33c1cd40af801a) (w 0x92c28681e1059a 0xf8c1cf800d0036 0x6ac00180af0166 0x4cc16640cf87b6)) (q (w 0x642091c1df01ab 0x6c1258123019e 0x6ac00180af0166 0x4bc2e140cf87b6) (w 0x92c09189ed019e 0x2bc1e687bf0036 0x3a40ac8be0819f 0x170c25487590e12))) (q (q (w 0x1c443898613187a 0xc05980cf0cd6 0x27b405783db0356 0x33e00d824b0246) (w 0x1c435b899b0285 0x4be07480e70eda 0x125417382e3086d 0x19dc0e4831705f6)) (q (w 0x65409786030cce 0x1dcc08f83a509ee 0x3343ac85970bea 0x1442e185b70b72) (w 0x27b406783890676 0xf6c0d58003015e 0x3414b816104f6 0x2be00d824b0246))))))))) (q (q (q (q (q (q (q (q (w 0x32a066c49305e5 0x16dc04e8303074a 0xc62785350c0a 0xf4c17b83db0356) (w 0x32e05286f6813b 0x18142db81c507c5 0x313452880cb019a 0xbdc1e783d3013a)) (q (w 0xc14b8123015e 0x3413d83db0356 0x2c2a04ec01b0496 0x7424e40af8496) (w 0xf8c1f38315061a 0x244c131401d804e 0x123c0f68a35004f 0x258c11b40cb89ea))) (q (q (w 0x7c05083c2819b 0xc00e85c30eb2 0x6c04e86650356 0x761e683db0a1a) (w 0x10c0198547046d 0x29c452b8171082e 0x6ac00183cd003a 0x6c04e86650496)) (q (w 0x8ca00ec6d507b6 0x29340b8801f84e2 0xac412583e306c6 0x28140068145028e) (w 0x33e00d801d013a 0x92c0a3841715f5 0x4be01989b0823f 0x13d40a1c65d0dea)))) (q (q (q (w 0x170c2dc87590bea 0xf64064848f019e 0x9ec00e8389140a 0xf6c00d809d0cca) (w 0x17d4065401d801a 0x1bdc1b583e30b72 0x6ac00187130c62 0x9a064c3db100e)) (q (w 0xd8c538897d02e2 0x1972013c24b07b6 0x32c31f87050be2 0x170c2dc87590bea) (w 0x201c064802707c6 0x47c00e83cf07a6 0x92c13d81ab0006 0x51c04e82b10cca))) (q (q (w 0x341ed801b028a 0xc6c29b876a803b 0xac412583cd004f 0x6c0a28147013a) (w 0x22fa064c01d001a 0xf8c1f284ad061a 0x150430285f50b6e 0x7dc60640cb8a1e)) (q (w 0x1b9c38989550e1e 0x21d45f640cf8e22 0x8dc489806d05ea 0x13dc217888702e2) (w 0x16e42fa824b09ea 0x50c1ed880707c6 0xf8c2dc85f5019e 0xac4332824b0a1e))))) (q (q (q (q (w 0x7840658145028e 0x27406488070036 0xc006827b003a 0x28220b0c3db0356) (w 0x5840598325025e 0x6ac00181e10196 0x3400d866504f6 0xf6c0648807003a)) (q (w 0xc543a240b3813a 0xf6c1f183e5064a 0x8940fb890c8197 0x7dc5f6412f8a1a) (w 0x26c4036865b046a 0x13d4097803301d2 0x1d642fa80cf0286 0x2cc06585c30b72))) (q (q (w 0x6ac00180c9100e 0xac4332824b04f6 0x6c0a28147013a 0x2ce00e800d07b6) (w 0x9a064c1f701bd 0xac400e80b307a6 0x5140a3800d013a 0x1892006c01b0496)) (q (w 0x17fa00ec10f023a 0x7600e8603021a 0x92c00680c70246 0xf6c0d580030036) (w 0xb2456d8aca801b 0x276092824f0037 0x13a00dc1250035 0x6c1228125159a)))) (q (q (q (w 0x92c2ed404f801a 0x34092804f0167 0x1cd43e9872e809f 0xfa439740cf8c3e) (w 0xfa437e41238e6a 0x237c09184ab0dfe 0xb2c50181bd0346 0x1dac0a582a9065e)) (q (w 0x8043d583a50636 0xc52883d7024a 0x9141ea83db0356 0x34027809d0036) (w 0x58614586f6825f 0x5d638284b50e51 0x123c2048161177a 0x9a43de419589aa))) (q (q (w 0x16e429485f5032a 0x29c40f481910b86 0xa5c0b581770466 0xc841a682cd04f6) (w 0x494027812f0496 0xf6c0d580030a1e 0x13e00683d507a2 0x13d4247877b02c1)) (q (w 0x1aac3278713050a 0x201c1f185b90bea 0x7cc363412f87b6 0x76c11a814b0426) (w 0xf54164891d01e6 0xe144714191849e 0x9ec27a848f0383 0x1ae414e865c838b)))))) (q (q (q (q (q (w 0x4bc0c8827b038a 0x170c2dc85290bea 0xf540d5800307c6 0x93c1ed804f100e) (w 0x18d2097c00d07a2 0x14a423e84b506d6 0x9ec0e281e90bf6 0x147c208891d13d2)) (q (w 0x4bc1b18a710606 0x201c1ea81ab0006 0x341e883db009e 0x3cc164412f849e) (w 0x29cc0a582350526 0x34127812f15ee 0x6460f9814a825f 0xb1c07981db046a))) (q (q (w 0x1a6453041c58592 0xf54097831b038a 0xc6c261800d009e 0x71600683d5025e) (w 0x49a0f6c4ab0c99 0x2f240f484910b1a 0xb2c07987bd0f56 0xf8c2e185290a1a)) (q (w 0x6ac0018a510636 0xf541ed804f100e 0x7be00683d103b6 0x7ba100c9af0c99) (w 0x714122814b0336 0x3bc13c41ef825e 0x7bc14a88f503ee 0xc6c0e282450296)))) (q (q (q (w 0x341ea850d025e 0x3cc5c9823681df 0x4be12782c9123a 0x4620e2c50d1199) (w 0x2e4c166411984d2 0x345ea8ab101e6 0x7a408c41ef849e 0xd14079812b046a)) (q (w 0x52c0d081a7059a 0x14a4097827b03de 0x201c1f185c30f5e 0x93c1eb83db009e) (w 0x1b0208cc00d07a2 0x4ac0de802d1406 0x9ec164891d076a 0x1ebc40285f509ea))) (q (q (w 0x123c2e185bd0b72 0xc0c471840d0086 0x4641b18a7114ae 0x201c1ea81ab0006) (w 0x3bc1e883db009e 0x10e127800d07ae 0x46607987c31665 0xb2448e812b0d11)) (q (w 0x6ac127804315ea 0x802021c0ef001a 0x1eac3de86cf0956 0x14a41ea812f8922) (w 0x201c02180cb0b86 0x341eb83d1009e 0xf6c0d5800301de 0xf54021831b0986))))) (q (q (q (q (w 0x7dc51b4043801a 0x3cc08c8237046a 0x51c08f80af145a 0xc8415885750496) (w 0x13c0218147028a 0x702021c00d07aa 0xb340d082b10436 0xc127809d0592)) (q (w 0x3fc1ea83db0356 0x52a027c00d0086 0x6842e8409d95b6 0x10c07f82c9059a) (w 0xb340d0809d0636 0x13c02180ff0592 0x18fa04ec00d07aa 0x31e408e8631074a))) (q (q (w 0x18f408e861e81df 0x11e4031c0630956 0xf6c0d580030296 0x1bfa08cca6307aa) (w 0x91408c411d86aa 0x10c006804f013a 0xb2c1228a22809f 0x45a04ec0ff0592)) (q (w 0xc027809d052e 0x13e02183db0356 0x18c2dc85f50329 0x5dc5018a7107be) (w 0x9ec07781e102d6 0x92c190834d059a 0xf5c02180ff009e 0x143c00683d107aa)))) (q (q (q (w 0x361ed81ab0006 0x1ac2021cbd51311 0x1504175404f9072 0x1860538061046a) (w 0x16002800d0d75 0x1044006c38509b1 0x2760b1815280c7 0x3be1d288731115)) (q (w 0x19dc3b585e5012d 0x194c154891c812f 0xdba08bc44903b6 0x21a408b86730146) (w 0x139404b857b0a22 0x12d436883150956 0x241a051c3e7068e 0x98c39984110892))) (q (q (w 0xc54051831b0c3a 0xd1c25886d1062e 0xecc04583e7061a 0xc6c27280968147) (w 0xb2a08bc3470956 0x1b4208cc2a90266 0x22c051824f022e 0x1b4462186648147)) (q (w 0x28c08fc5c30eb2 0x6561c28a4c8147 0xc6c13181c18822 0x1d4a0f7c9e109ca) (w 0x2b4c163845503b2 0x89e0ec82c48403 0xaa4100428b8266 0x1b7c06f81f30296))))))) (q (q (q (q (q (q (w 0x12d4258808b068e 0x80622a8ad281bf 0x7bc06f827d0ca6 0x22c1a383db096a) (w 0xa76099891881bf 0x37e05183b301bd 0x108a15dc4e50729 0x26e42e3872d07ee)) (q (w 0xb3e35a87330f46 0x3a401881ef0576 0x22c1a3807510ee 0x19ba169c4b50962) (w 0xb4c16dc6750402 0x1d642e484b1096a 0x37c1f385c30b6e 0x2c4051839f07b6))) (q (q (w 0x2c608686648147 0x47c1f140a38146 0x28441d40df8146 0x12c425a81ef059e) (w 0x21dc0748031068e 0x1d6404583db00ea 0xf8c2db85c90b86 0xb6a018c0df0146)) (q (w 0x37c01884b1096a 0xce437a40318162 0x2b4c22484550e6e 0x12c425a873b0e52) (w 0xc437140a3821a 0x170c3ac8c428063 0xe9403c83e30d4e 0x582058c6d5021a)))) (q (q (q (w 0x1d6424940df8382 0x2541f1829d0b86 0xd1c1ed80df074a 0x1aca06fc0a5049e) (w 0x1b5208fc70d00f2 0x2594027407980f2 0x4cc4af827b0d6a 0x1aac3578609012a)) (q (w 0x3a4014811f00f2 0x170c2dc87590bea 0x22c06f8bf907c6 0x29425a84b100ea) (w 0x2472027c10d0062 0x7a413d823313ca 0x1e742ae88d104da 0x222c05b85410a86))) (q (q (w 0x93c02786b90e26 0x1d40868031014a 0x1a9c07786e68063 0x1408b81fe809f) (w 0xd2a03cc347056a 0x27b43758617062e 0xac4272829d0bca 0x78420b82c71306)) (q (w 0x51c25a82b5000a 0x2fda077c24b028a 0x208208bc9ed1406 0x45c0b0c1df011a) (w 0x5140a3807901de 0x29b418d40ef8496 0x78422589b915a6 0x7be0e48aea8383))))) (q (q (q (q (w 0x115439186170e42 0xdac086822915a6 0x5844dc84b500ea 0x7041258145028e) (w 0x3bc370834709de 0x12ac03a810d0116 0x141b584ef0062 0x7bc38640ef856a)) (q (w 0x13bc1d28c79051a 0x124c01486128383 0xf8c2e1875901d2 0x22c11489870382) (w 0x58403a836b021a 0x3bc05280b101be 0xc40a381450496 0x22c15a800509de))) (q (q (w 0x2572052c36b021a 0xce439940b1855a 0x37e1b5810d0de2 0x1e41278509176e) (w 0xd1c086808b07b6 0x93c5db40798962 0x11543b5826301df 0x141ed87d700f2)) (q (w 0x1e61a3808b056a 0x93c2848a8701bd 0x141b580310962 0x136c04b4161856a) (w 0x584146c1ff0636 0x12ac1a3810d0116 0xad4002836b0062 0x2f6c5258b5882c3)))) (q (q (q (w 0x21d4058827c859f 0x1424167870f0452 0x43415a8005049e 0x12c403a836b068e) (w 0xc6c22a8bda859f 0x1e40b082cf0ed6 0xd1c15a80050062 0x1e74468403186d6)) (q (w 0x222c119854103d2 0x28c394871302b2 0x43415a80050d72 0x92c25a807506d6) (w 0x1bac19c87228147 0x142406f8b59082a 0x12d4258836b021a 0xad4002828d02c3))) (q (q (w 0x12ac1a3810d0116 0x29401880a30496 0x11545db8262851b 0xab414742d38fae) (w 0x12644c384551462 0xa3e25a84db17b6 0xb6e0a3835304c5 0x11543b582d3051d)) (q (w 0xb6c26d8bdb13c2 0x51412580a3051a 0x141ed80a50062 0xd1c086808b056a) (w 0x28e12780c88063 0x28c13185e501bd 0xd1c04582b5000a 0x1872052c0310962)))))) (q (q (q (q (q (w 0xc5c208830d120e 0x1bc406f80330696 0x29428584e704c6 0xc42588347021a) (w 0xc6c2738096814b 0xad400280a503fe 0x12ac1a3810d0116 0x4cc11440978062)) (q (w 0x1f414b895f00c6 0x1444276870f074a 0x28c131873b08aa 0xad400283db049e) (w 0x1d41a3810d0116 0x2ff404b80310962 0x1154167876a80fb 0x25c03e8a8500f2))) (q (q (w 0xc41a382b5000a 0x2a1422a816080f3 0x9c0648263167e 0xc403c81470496) (w 0xd1c04582b5000a 0x68c144813c804f 0xc616482c703b2 0x1e0203cc1490741)) (q (w 0x24fa03ec4dd088e 0x2c844324097889e 0x2965488b268147 0x140416480d105a1) (w 0x9e40a5824515fa 0x13845ab807914e6 0xee422040c98532 0xb2416381df027a)))) (q (q (q (w 0xaa432640d1828a 0x1aa40ed8007058e 0x32a06fc14b0e0a 0x2841cf80e50e9a) (w 0x2b3416340cb872a 0xc543ad8aad037a 0x1bf437f80330862 0xf6c38286a90dca)) (q (w 0x1334118840682c3 0x1394246848514fe 0x32e065839c8453 0x5841b0822911b1) (w 0x140d58ad308b6 0x27ca114c4e5056a 0xa2607480e50066 0x1b4a146c4e511b1))) (q (q (w 0x26b453f428f804e 0x2841cf80e50c0a 0xd8403688e5072a 0xa3c15a800509ca) (w 0x7243ad428f821a 0xb4e0148323059f 0xb2416381df0279 0xb6e0a281470562)) (q (w 0x1bfc171c4e3124d 0x16dc5208a390dfa 0x2f642a086050fba 0x1aa437280b7074a) (w 0x270a175c6f70e0a 0x222c32f42f3849e 0xf8c2e187590912 0xd8c08b8133100e))))) (q (q (q (q (w 0xd8420d806d149a 0x21940f9814b10d2 0x111c1ed81ab049e 0xc8615a800512ca) (w 0x2362197c3a51715 0x9c14782eb0642 0xad40028511021a 0x1b8c5f486488643)) (q (w 0x201c1b183e30d4a 0x76c16382a906b2 0x93c08683db0af6 0xd6426684068673) (w 0xd842468231090a 0xce6288833908b6 0x151454f8c3d0c25 0xcee30285b707ce))) (q (q (w 0x31e43898a0b1879 0x1b3a028c42100a2 0x18143ce85b71156 0xcf61ed88070a82) (w 0x23621a6c7730e25 0xbac0d583210672 0x140868027051e 0x1d3c0284321856a)) (q (w 0xc94027433993da 0xa940a543518dea 0x6f456682c486ab 0xce40998351172e) (w 0x8d4119806d029a 0xa2e154828a86db 0x122c1ac84cd0805 0x8c4205436f8a16)))) (q (q (q (w 0xdbe285836f06c2 0xcf41a880330981 0x22c11a836d00da 0xcf4074436d821a) (w 0xd4455f829d0066 0x22c03682310672 0x8841634373821a 0xd82110c50b03b6)) (q (w 0xbac1b7836d06e6 0x140868027051e 0xdb6190850b056a 0xcc07481190679) (w 0xce41a8814b03b2 0xbaa08cc10d0116 0x14086802706c2 0x93c08c806d056a))) (q (q (w 0xd46147836d048a 0xf8c36a83790d49 0xd8c16382a9100e 0x52c47182f303b6) (w 0x93c43281f30906 0x43414783db0356 0x462190c3510642 0x21940f981199722)) (q (w 0x9c14782eb0356 0xd4415a8005021a 0x91408c43518642 0xa3c175832106a2) (w 0xad4002810d004e 0x78420b817c8233 0x3c1ac8363022e 0x14036848d0462)))))))) (q (q (q (q (w 0x29b2007c24b056a 0xd641b1811703c2 0x1b4007850b09c6 0xf6c16d808d06c2) (w 0x3e12582b5000a 0x3560ef80d505b5 0x3c06a8b910671 0xf6c17581190496)) (q (w 0x43404582b5000a 0x20d2007c28f004e 0xf8c02f837106ea 0x1f742db88d1071a) (w 0x150430282ef0f3a 0x434445887d00ae 0x184202fc0b7074a 0x1bfc14587891746))) (q (q (w 0x234406f864d0ae2 0x7a40f9814b000e 0x1aa402f806d046a 0x11ec08686f70e0a) (w 0x31e40e0854c80bf 0x182208cc3e707c6 0x3a4014861311a2 0x4642e187590a52)) (q (w 0x1ae405b871282fb 0x17d407284f50383 0xf8c2e185b90eb2 0xa2c48e880704f6) (w 0x29341b1817d03b2 0x7cc0a5848f1496 0x144443282f303d2 0xf6c0d589e11492)))) (q (q (q (w 0xad4002898700da 0xaa40d380b885b7 0xbcc0ed891d059a 0x21940f9814b0906) (w 0x6ac16d850b06de 0x187a16dc2b5000a 0xddc3a2872f05a6 0x22c1ed817d095a)) (q (w 0x8f450442eb821a 0x12a417a423d867e 0xcf40728803047a 0x7cc175814b0516) (w 0x2784524886503d2 0xa3c086808b0356 0x3c15a8005130e 0xbbe237894c847b))) (q (w 0xb1a190c2a5058e 0xbbe19082ef1596 0xcf4190c8ef01d1 0x253219ec10d0673) (w 0xc0419e82ef083e 0x1414781ab10ca 0x8f4285800f056a 0x5df))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,1004403328727646255),(3,37782510797047329315872797),(4,827042477460455760500823244872),(5,869298643206906009),(6,9187523506980571775128),(7,343045005335332217419932153583228112068633),(10,1085473625686343853),(11,309519165923789298674753200160),(12,170161123746613011926532778396934891323409),(13,869295894427852957),(14,711652313672720417),(15,851283146259751078),(17,8117288054694580748432),(19,477900169350012179683788185625),(23,702645111263338527),(24,42041906523762210807953139544823677080),(27,8781650092566125076625),(28,13892968607),(33,8929075414271926919334),(34,9298275991627162722397),(35,188588702512021003455633448063536502652555398702481440),(36,326707962702462331201356305528479584297110),(39,36225641522068786905825204900550926358),(40,7140032177226632345236223594078240),(42,596758433233548811791408177292),(43,309514329630138465305336471574),(44,1414163272302845981),(45,103915862761640),(47,23021360625265127151330942161440939400939482374169),(48,255922915880577923153822560825965732421661),(49,75264524642108867717038232),(50,137454457438383),(51,7896044218846057586715),(53,76171551102239317656281271),(59,869298094256488608),(60,76473782579687914745634989),(61,65288783485260751829147798),(62,16980517099),(63,864774697848676383),(70,1121502421430018193),(71,711652310518341665),(72,4868238866329340970683740094455835),(74,460560846300209164299276648479),(75,129208120230075),(76,6973684499365963677840),(77,614085967227482249434072531092),(78,10847144912193310744582),(81,4665432110219119647353068156420241),(82,626472622208523650349258989748),(85,139103993340111),(87,76171513983567890065268905),(88,1139516820946133137),(89,1085473625350676640),(90,127008559784105),(92,4888650045273013515213832312815768),(93,1126021967331680415),(98,11142702716407815462926),(99,711654513232846881),(100,344405969359477588685313568362790925877400),(101,340323577857135812305567603099819894366230),(102,5111783787408652625981134389797014),(103,337599989571884915001019311941549522649120),(104,2821384589862631277925795823855119414297084056),(106,5111721875595354611154390537666705),(107,1360149213027115022),(111,23021338319071921384502029610943924352942359183391),(112,599228871227114101085806264351),(113,264946977058585738679398146062),(119,626472924476799973565153075352),(123,1121529913448792245),(139,39881018441158405753972531368120541206),(140,58491143576038367689573320933884944416),(142,136355549724784),(143,4868318102952712447199711118753823),(144,7084252339176946802719),(145,337599989571837871767520620225228551094304),(147,136353804419100),(151,94909975115774108546580636),(159,133051511152670),(161,5801393130689613225708247631265823),(167,8264843959342521901073),(171,130857387286697),(176,188590712389020885827788375097680031208695807848218655),(178,69520134538887693346373800),(183,1085473625417654417),(186,138553901891708),(188,131957033476281),(189,869295894964723857),(190,23021327195926065310253303490952302852401434714134),(200,1094475326778867880),(202,75264192569184844586082456),(206,136903627317398),(214,126454441107486),(223,1094492919233421465),(224,9298140900131283918875),(226,1121529912844804277),(229,264948488215860256965866528782),(231,9150670557827942441133),(238,8855419025868774957083),(241,279803768687284828511060353053),(246,117658214146076),(247,309519165923789311318331490321),(253,15503974566),(255,136353804828750),(256,1094501717944000719),(260,138554706460793),(261,14967038042),(262,1085473625216540847),(267,1139548160517415093),(268,133053389922362),(272,9261351020068693541037),(273,98967926177959),(274,136355683876942),(275,7121289990348513476753),(276,12656126863815968162742614815389036136922786929884254886428703),(286,1544942600058379506698256124177907832956768030222411046934),(287,5801145523940859948134735706013711),(289,708166385832406592823859871770),(291,133057014005847),(296,869293696008650897),(298,133606435250349),(299,8458383848189244921429798760701983),(301,869296445190471852),(302,136349643104280),(304,1139547609419407541),(305,16242229462),(315,842274297670230166),(318,133055269535772),(319,126454441386014),(323,136354878177310),(324,5801279234161443803717103689916438),(325,869295894763380881),(326,138555110088923),(327,4929167809761985925938493847232537),(328,37478951172067865624117276),(334,1085473625417687185),(335,9335137974922652352681),(336,73450729872625577185607848),(337,702645114417979425),(345,1491065),(347,8486466123397998059551),(349,133605562745051),(350,86866720579599),(351,8523265060698026549423),(359,37783101309046963816243214),(360,596754805902741702082668232856),(361,37783101309056309665194001),(362,309514329630174494103362068497),(363,7121271973750645170329),(364,76473708765660331705270440),(365,849340764877960669212488149147869786128081746218734709832091047297055),(366,1139516820207952017),(368,2213875018817427685390),(369,133606837936350),(373,23021416407076295343981071074056039012953531555862),(374,869295894427836569),(375,1544941103023426090029558855007437018315062063316536074262),(376,1085473625149415596),(377,75264635363109003746271400),(378,5030577370715277311384546957320214),(380,13577862111163839021104),(383,23879015370781403396653070),(385,9298122867041077305433),(386,9187347846252058771629),(387,596759038323855082094930026511),(392,5132063721132004198084110181605548),(397,16644980950),(398,614074480291981746801442291743),(399,136355683942486),(400,86446977752537990615523350),(402,9150512885652569923662),(407,2535581004225146087821917471105046),(409,1982585),(410,337600321554395023874052730658103417364496),(412,23021416404352042566671892170087705829694939275286),(413,710653752920152236262054101024),(415,9150422813660022513722),(416,130307832815790),(417,2810220600318435575461016565929954237193912351),(418,15839617247),(420,2031858),(421,29319661219454985995280398),(422,708177872841491411418101317646),(425,73148535320217816925634729),(426,869298643475431581),(429,999917878961954969),(434,8928926761944420720733),(435,7121294490099514581145),(439,75869282753868406013485239),(448,1121530462734844057),(455,3394610777814605455386),(459,76171551016686865574215773),(460,999920078253678746),(465,1135041812514029742),(471,869289297358069913),(472,6899911046515666518182),(475,9335065932719830827163),(496,4908803685536201486117465370263599),(500,2535581007247682056356713288040480),(530,1630362445917413455),(531,1630361895557619791),(545,76171219038350535755694252),(559,14967037982),(560,1914091971288039472),(565,117657408839696),(566,130307833077937),(569,711654512695975969),(571,136353804320784),(574,777492239024432028772729323570),(576,940939013525403965817992208413),(580,47524322924691855586526018585160441888),(584,136354073329754),(598,9298275989428407902297),(605,14352107383980324208694),(616,9298140884736309698590),(617,2031830),(640,1139543212648267957),(650,4543769826040101452748108612370479),(651,10551803340134145040398),(654,222652312666118),(656,869289846577012881),(657,18136064235217710982807566),(658,3023169),(659,3514655),(660,3547451),(661,1982678),(662,9298086840441269624910),(664,2810220600318435580413683491466363033318973472),(669,12765583798204147130397),(671,3023135),(676,216057524879400),(679,15704899753),(680,14905509706191610757174),(681,1139547611231617208),(684,1035950524270952538),(686,3481903),(688,34155991687194967395319822),(689,34456378341592113233592338),(690,869298093786661009),(691,828762947891486873),(692,8855364976073895190575),(693,3383611),(694,229260858449946),(697,7121285480151480795289),(702,15906275496),(703,869295893689606289),(704,3547457),(705,1139543212648366288),(706,1135039063265108155),(707,3318087),(708,222656742391880),(709,1080963428250927248),(710,11585118278274758623261),(711,279806791001833856837592784913),(712,1418702609883955260),(714,1121528814004191399),(715,3383631),(716,3481935),(719,131957033582773),(722,1085473625149415592),(723,9335178522162772738216),(725,3383643),(726,2842911),(727,10551749296938616569873),(729,37783211944479808718872593),(735,279807093454708262015361998880),(741,3416427),(745,133605629575350),(747,616559428347343398083389521968),(748,5801279225698446264863704062746656),(750,137455261884467),(752,36272091640008665385730100),(754,137455128600798),(755,104576695564619044209549341),(756,1139540462862344379),(757,3449209),(758,3383599),(759,9298285049412207411378),(762,3416445),(763,828762948696940713),(766,1414199006430732314),(770,3383583),(773,1771099117852870000654),(801,1121531013698519208),(829,2629919),(832,8264925050529462878257),(833,6774894316258092907795318414196783),(836,594269556427689981026525053072),(843,113260301246479),(869,139104395731064),(928,9150621011629736509529),(930,9150666047626010296409),(932,1013416029701980302),(936,194067829317658),(937,8855473062466563088465),(938,136355549921511),(939,106115020226720),(940,3547423),(941,37783101309046963883597838),(942,8855148803289835233310),(943,11806425149669892284448),(944,8855419025868775497821),(948,15436791929),(949,16644882646),(950,10551947470165694996494),(951,86441775180659589822799886),(954,16644882614),(955,1414199006430748701),(956,138555110105273),(957,1121530463808970936),(958,1121523864993988761),(959,94909975115756512602194040),(962,37782916796570231252451357),(964,3514721),(965,10551893420373096783894),(966,7600896314764337471503),(968,1139516821281800360),(970,16779206773),(972,86322065391674),(974,3416379),(975,2580767),(976,9298010295745849467036),(978,9335178522163108225184),(981,138555109851260),(982,8855274904080005603375),(983,3547439),(984,5571132908883069362190),(985,128105185640615),(987,106114953126063),(988,213310893555784),(989,9334921794992907550880),(990,136353804664890),(991,136353804435486),(993,106115422945453),(994,9187573042176412975271),(995,1589797059895279630),(1000,1085473625686343855),(1001,2535581007247682056356711945732113),(1003,139104194642139),(1004,137454457462991),(1005,981870484633411611),(1006,3416411),(1008,2744607),(1010,9187528005075795230806),(1011,1121520015226888345),(1012,1085473625686253728),(1013,1139543209829310624),(1015,130856984903887),(1016,1134992872366907451),(1019,8265123215508995563547),(1020,14508844000472858901004302),(1021,74962293218737005958398120),(1022,138005152481459),(1023,8781519474430888452238),(1025,8486340030308973068315),(1026,3481969),(1027,1135030266030686301),(1029,9298280542513844240600),(1031,9298010295746184970396),(1032,1126002723596443802),(1033,136355885326525),(1034,1080994768090366118),(1036,1711502556964683836),(1037,233649442512934),(1038,8781704123664878059662),(1039,166580038623282),(1041,5111763965556690314089785361506460),(1042,76171218835662161023672476),(1043,1126030764498436270),(1044,37783101309053561691414554),(1047,1085473625686335657),(1052,14020088508102268911676),(1054,13577366650333239574576),(1055,127008023109774),(1056,127008023118031),(1059,1121515066820534441),(1061,1135040712868192487),(1063,2213875027614594449422),(1064,34154368279140337614725134),(1065,16175079631),(1066,1135039063466533051),(1067,130857387344046),(1068,101716906614956),(1069,209460992106546),(1070,1121520017173307542),(1071,136904298971351),(1073,136905573728361),(1074,8486331036855090659496),(1075,8486371569251938353326),(1076,106115221528736),(1077,1139548159779520731),(1079,12987016787981636993041),(1082,29319808829410534100279318),(1083,10551929440923711389721),(1085,16308986039),(1087,130857387352239),(1088,157783945601050),(1093,10551947470165694996502),(1095,869298094524833945),(1097,104576031414278396255133725),(1100,1982551),(1101,10551803340134145040406),(1102,133606636503227),(1103,5756068777307792465944),(1104,62870636630567371377090700),(1105,14430101654),(1107,29319698112917294823981078),(1111,126455716888743),(1112,1139516820946149533),(1113,869297544769020057),(1115,1589855882760675350),(1117,869295894964674705),(1118,130856783568977),(1120,1013416031648415897),(1121,1589788262728417294),(1122,111225344855148633803726895),(1123,5111786265102230606628070207406254),(1124,8781474434036165427342),(1125,1121527164602605737),(1127,37783212016548400826384464),(1128,1414180314733232159),(1129,131957033582759),(1131,1117015867790123191),(1132,138555244347635),(1133,106115221553213),(1136,10551893412126692425745),(1137,1121530462130938039),(1140,137454927306861),(1141,122060287959063),(1143,130856783568911),(1144,1657421977235554384),(1145,72542670448848202592682128),(1146,1085473625619144864),(1147,111225787599529900205940815),(1151,869298094457725081),(1153,114852565094406983399596124),(1154,1085473625686147217),(1160,15704924334),(1161,1094477526137757862),(1162,12987070831176628568093),(1165,136904768422005),(1166,1121502422705299632),(1168,8929260061856581927062),(1169,86441553675605619815735313),(1170,137454725947614),(1171,137455128633566),(1172,1121502421899804825),(1173,1139548160517701805),(1175,11806479192865622065184),(1176,1139547610493149365),(1177,1139547609687875765),(1178,1121529912375042229),(1180,134706416558269),(1181,1121523865061089449),(1183,130857656107195),(1185,9224466514930870706330),(1187,869297544769175725),(1188,73450729886136926427529384),(1189,76473745663680668939780273),(1190,15571149007),(1192,34156139337730741036646417),(1197,911199133549191299056666550380),(1199,1121502422705299616),(1200,130857387212905),(1201,623997044361407791257462661287),(1202,133606435250398),(1205,1661881594719895584),(1208,34155991763780352463994912),(1209,34155991763778151360233489),(1210,10551929440923711381518),(1213,227808473021290068920909422617),(1214,1121523315305357481),(1216,1080961229026295952),(1217,9298280542513306992820),(1218,133606636609758),(1219,133606435176655),(1220,8929061902373466046630),(1223,14497276111),(1226,123709487784086),(1231,9335178535359059763379),(1232,8302034753246746648721),(1236,106115020071065),(1237,869295895300276381),(1239,1414199008578461725),(1240,10551947455322220896270),(1243,15704998057),(1244,15772377295),(1245,137455262449846),(1246,137455397134517),(1248,137451437211762),(1249,9187577558973266985128),(1250,139104396075230),(1252,37783101309056310470483994),(1254,129207516127419),(1255,29319698112926091990843424),(1256,1085473625619234989),(1257,1126032413765877934),(1258,8855139785649448001595),(1260,194067023912974),(1262,76473782561672416254722225),(1263,130873009199294454394388527),(1264,137455128527055),(1267,623980117333645621125616820380),(1268,5111736730875826035725387250909340),(1269,594281645907247056202786668688),(1270,927828394320977935),(1271,13577312602188029493265),(1272,34155733468823776722681870),(1273,7600896314770914394139),(1274,8855274911783164182555),(1275,12987070831177165439005),(1277,15705022650),(1278,106114684657824),(1279,9335169527061300076717),(1281,1080977169931051089),(1283,12282224726),(1284,9150287705671201398812),(1285,9150566928848098377817),(1286,122060220588191),(1287,14429905055),(1288,8264979100320718872634),(1289,1860030631871332366),(1295,8929278042715825545322),(1296,1139547611231781052),(1297,12081045672),(1298,12416614577),(1299,869297544769216672),(1300,869298644482097320),(1301,16309280946),(1302,1121502421899878560),(1303,8633787863964255625246),(1305,36574175493945280184918033),(1306,9187577558973266985127),(1307,623997044361407791257462669479),(1309,1139516821147680944),(1310,9150670557826466054312),(1311,8228225256203448934566),(1312,12765628834750780792858),(1316,137454457438415),(1318,1121523865061171383),(1319,103915929870504),(1320,1117015867252736089),(1321,869295345208991904),(1322,869295345141883040),(1323,7896134288640320413774),(1324,1103483076057931942),(1325,14899396694),(1326,123708011454494),(1327,8634085116382599127127),(1329,12685050024),(1330,1139516820946280621),(1331,74961665957351763972653145),(1333,75869024256231153060970662),(1334,76171514199768713148104873),(1335,58337570707452373748801708),(1336,8560298174177856389209),(1337,842273747646120104),(1338,1121502422637977753),(1344,100615985487958),(1346,139104194642107),(1347,16980582643),(1348,15503843494),(1349,16040779926),(1350,16846086294),(1351,16712081639),(1355,1932061834408574990),(1357,1932097572630626336),(1358,1139516820879220912),(1361,614091106047884545612613812392),(1362,869298094457921712),(1363,869296445190406312),(1364,106115288719532),(1365,824257699600760999),(1367,133053592060083),(1368,851281496925184150),(1370,75264635363083714307678375),(1371,1139516821281865896),(1372,9298285036216658911388),(1373,8265118726757004017815),(1374,9187532497135517229232),(1375,9150666055327893749926),(1376,15503581350),(1377,1135044561695826105),(1378,7121168378859754864656),(1379,58336611359628461123166238),(1380,9298276032309361516649),(1382,106115557032093),(1384,8043428987816261165072),(1385,133606636503259),(1386,133606636478623),(1387,621519046707045605875471753385),(1389,869295895300268189),(1391,9187523484988258820246),(1392,15503646895),(1394,75264487744112721214759080),(1395,828762948696940719),(1396,106115288719480),(1398,139104529850546),(1399,869297544836341935),(1400,1085473625417834669),(1401,72845492303137862524829848),(1402,106115557187752),(1403,9187564022332975931565),(1406,15704957102),(1408,968375087236792473),(1410,9335137991417541386413),(1411,1071985918629044411),(1412,76171551124784806737887406),(1414,73450729886136926427553966),(1415,9298276039460415545527),(1416,9298253493974487998647),(1417,869297544769167533),(1418,9298249016208954138736),(1419,9150566931049000927325),(1421,869298094524981417),(1422,137454054662319),(1423,1058448729051652264),(1424,7121285486199533084817),(1427,76473708765686720051503284),(1429,1121520016837296279),(1430,76171514087150681561948339),(1431,5132063721132225743661129644015793),(1433,8523238036351483216022),(1435,130857387352233),(1436,76171514204273958687506601),(1437,137454927175895),(1438,137454927143119),(1439,76171514204268461733347497),(1440,138005421367527),(1441,1139513522210095258),(1442,824254950418882710),(1444,76171551102239317522047154),(1446,136901546647657),(1449,86446239585456102966550542),(1450,139101174472872),(1451,139104932995265),(1452,1139547611231748280),(1453,8265123242997524987979),(1454,1491059),(1455,264946977058585753522872246294),(1456,16175136999),(1457,1884215),(1458,1884342),(1460,123159933321309),(1461,85771571437601),(1463,711654509138894875),(1464,6862891406993494630427),(1466,7896044219949998620695),(1467,1008885483583037465),(1468,136355683975258),(1469,27505239328232134236430353),(1470,133055940337760),(1471,1139516820946329760),(1472,2951834876849242365966),(1474,136355683467292),(1476,14698602646),(1477,279803768724178316658479456278),(1479,11806425149670160719904),(1480,14899929111),(1482,1121502422369714342),(1483,23878056036510077672480790),(1484,1771099117852869967886),(1486,7895918079570966880271),(1488,129204697292968),(1494,9298262498974652268700),(1495,1135011022429954204),(1496,23878498812415989965340694),(1499,76473745663671871773016216),(1503,111225787599529898594918417),(1504,1360184397399375886),(1505,1139543212648169648),(1506,139103120883931),(1510,76473745650164369345388712),(1512,139104529866933),(1514,103916131229862),(1515,13577348638134156230704),(1516,86441553765684210439553055),(1517,139104530317534),(1518,73146875104243433854066857),(1519,626472924550667999259517182118),(1521,747802228713698135722657308686),(1524,1589839391898198045),(1525,616566985941803192001534238888),(1529,136345952133207),(1531,29319698112917294823948302),(1535,56524071293059089365827752),(1540,16778674290),(1541,1734165097308804530190),(1557,138554706460759),(1562,102816619585623),(1563,9187577550176100221080),(1577,133051510874142),(1578,129205167095976),(1583,1884275),(1584,1982694),(1590,16376553695),(1591,1139547610761625687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1948666 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a24175841d0441 0x7a40f982310296 0xad4002898705de 0x9c02f82db047a) (w 0x22c086828f001e 0xcac42042eb80da 0xcae1aa82c885df 0xce419ec28b0266)) (q (w 0x1b408682b5000a 0xb6c11e850b05d6 0x3c02f810d0116 0x8f60368027051e) (w 0x1cd216dc1c907d1 0xf9c43787530952 0x17c11e836085d7 0xa3c01382b5000a))) (q (q (w 0x8f63bc848a80bf 0x52c19cc1330a41 0x93c116823c86a3 0xce4326423d80be) (w 0xb541f1861117d2 0x1aa40a58a51074a 0x22c1ed86f70e0a 0x141b04355821a)) (q (w 0x93c1aa823d056a 0x9c147805f048a 0x1abc25486b680bf 0x184c05b8608847b) (w 0xa3e07480e50052 0x140d589870311 0x17c0a2800f056a 0x17e0a385ee801f)))) (q (q (q (w 0x7dc273806b0469 0x3e43d800e80d7 0x1bfc18a83010dc9 0x1bdc02b830d00c6) (w 0x18e1ed87050d52 0x6f45cb804f0de9 0x293410d8363123a 0x93c208877b1306)) (q (w 0x1b4419786dc809f 0x2a920c4c6e30daa 0x79c09e832f854a 0x6221aac14911e6) (w 0x534007810d009e 0x15c1868840809f 0x13c35286e30daa 0x249422784e900c6))) (q (q (w 0x43404582b5000a 0x6ac4328b95004e 0x184325404f849e 0x2e5c35386f50a5a) (w 0x86c19e891d037a 0x10044c184d506aa 0xf6c2888a490bca 0x6ac43282b5000a)) (q (w 0x1865ca814d049e 0x53436880331815 0xc02031c06d172a 0x29c41441898662) (w 0x1b6c32483318766 0xdb635286e30dba 0x18c5a08189067a 0x219402780610a16))))) (q (q (q (q (w 0xad400283db0356 0x1b4007810d0116 0x249c179404f849e 0x142c2054061924a) (w 0x27b419d80e880c7 0xbcc0f2846f0602 0x18428584e900c6 0x135403682b5000a)) (q (w 0x1864718363049e 0x1dec1aa813306d9 0x257c12783db0356 0xc044f68b9880c7) (w 0xbcc0f2846f08ce 0x13540de806100c6 0x7f41078213123a 0x14127804f0462))) (q (q (w 0x3c086808b056a 0x12bc39c404f80da 0x129c254872480c3 0x13c007834880c7) (w 0xcee1b2873a809f 0xb1c1668acd0171 0x2534180846f08d2 0x112404582b5000a)) (q (w 0xd963ce877e86ab 0x187a1b9c4550ea9 0xa41bcc61d094e 0x12a430f438981d2) (w 0xf9c175838b8ea6 0xe22175c6050b6e 0x260a1c4c5c30eb2 0x16521c6c24f15be)))) (q (q (q (w 0x1452d43938356 0x13c013839b856a 0xe862538732809f 0xf8c1f383150a59) (w 0xed41d08044876b 0xcc4f843b987c6 0x1cbc16987348787 0xd7a1e7c73d0c3e)) (q (w 0x51c1a943d186c6 0x13c0a2818686a7 0x2e44074404f8356 0xcc1f185c30eb2) (w 0x1c0c39e86f3074a 0x8bc20543d78e22 0x2d0419983d687b3 0x13c2f284ed001e))) (q (q (w 0xad4002810d004e 0x2a24117835487af 0xd541b0831e86ab 0x3c5a0802707ae) (w 0xc7e15a80050bca 0xf5e1278af702c9 0x18603180610e4d 0x6ac18f83e987ae)) (q (w 0x2fda18fc04f001e 0x1b9420cc033062a 0x2c84182441d8dfe 0x10044c1442194e6) (w 0x25c127851115fa 0x192c05486e68847 0x1d6407480e50066 0x13b440383e30b86)))))) (q (q (q (q (q (w 0x10845ca833d0846 0xf6c0d5806d022e 0x10de12782b5000a 0x6f430889730dfd) (w 0x10841828423151a 0x8d45998237081a 0x622210c24f071a 0x1d64190418987b6)) (q (w 0xcf440383e30b86 0x115452484ed0312 0x93c210806d086e 0xad400283db0356) (w 0x29cc59089468313 0xcf63e1814a8643 0xee221bc1ab15fa 0xce42858279116e))) (q (q (w 0x8b40a58abf052a 0x45c21b8245045e 0x434013818900da 0x140278097063e) (w 0xb1a1dcc00f056a 0x170c14b87af1782 0x280c47983e7027a 0x10de1ed81ab13da)) (q (w 0xe6e01383b90735 0x1cd21dcc22f157d 0xdcc1cd43a18742 0x3c013810d0312) (w 0x21920c4c31f009e 0x260a066c24f019a 0x21940f8839b8836 0x6ac0308441849e)))) (q (q (q (w 0x13c007831f0312 0x56453585e48313 0x92c0f082c7028e 0x92c0a38b38863f) (w 0x1418f806108cf 0x1d643c54469856a 0xe841da85c3044a 0x45c0ef82c7052e)) (q (w 0x2cfc599806d1512 0x92c0a2814702b2 0x24741388b9488e3 0x92c0a380af146e) (w 0x11c4030846908e2 0x3c027818908d2 0xe240284189821a 0x2744599829d00da))) (q (q (w 0xad400285e509da 0x16dc18b8a128713 0x52c19c80510c3e 0x72c5048389048a) (w 0x434192803305ce 0x22c2f284ed1416 0xad400280970e5e 0xd541af405186ee)) (q (w 0x17945a08a5100a2 0xd8c027808b07b6 0xad4002800f0312 0x13c00781ab07d2) (w 0x135c0d583a280a3 0xad40028097049e 0x1e641cc41cb86c6 0xe7c1d280451416))))) (q (q (q (q (w 0x23ac25682651716 0x72c5288735064a 0x22c15a800507b6 0xd8c027800f021a) (w 0x72e028818906ee 0x10c41d288bd119d 0x1c1437e86f70dfe 0x103424784ed131e)) (q (w 0x293426b80971492 0x115415a8005049e 0x13c0e58373062f 0x144013818906c6) (w 0x72c22086e08397 0x13c00781ab00a2 0x135a027c18906ee 0x92c0a383630946))) (q (q (w 0x6241bb804f0dc2 0xaac00a400f801e 0x1232027c14b002b 0x136c5e8804f045a) (w 0xd845ab876a809f 0x145ed8449009e 0x16432d404f856a 0x200c5d840518d6e)) (q (w 0x14425486af0dd6 0x1b414485410f3a 0x1661b0876a80a3 0xab402882b5000a) (w 0x92c0f082c704f6 0x112c2248b57009e 0x21ec15a800517b6 0x6f41f08b78809f)))) (q (q (q (w 0xf6c16882c70162 0x1b843c884df16ae 0x179418f8b57002a 0x11241ec82b5000a) (w 0xad40028a5b009e 0x3c0278b5700c2 0x56045810d004e 0x146064824b053d)) (q (w 0xf6c0d5804f002a 0x56007810d0116 0xc5437388750c95 0xe7c1ca804f8ec2) (w 0x18142db83e307ce 0x1b408b80b10512 0xad400284db1492 0x2d54018814a8193))) (q (q (w 0x56411a81f309b6 0xb9c1e14189846e 0x1bfc37e86e50dee 0x3240c483610397) (w 0x136c524896507b6 0x1b9a064c2b5000a 0x394019878d016e 0x136c246418981d2)) (q (w 0xb461568b68853f 0x32414fc22d053d 0x6d404e81b08193 0x170c28e87af0aae) (w 0xc541e183e705d2 0x1b9403780710066 0x43437f841d0dfa 0x2924064836100df))))))) (q (q (q (q (q (q (w 0x22c10f83f912ca 0x136c00a8027021a 0x1c600782b5000a 0x13c04ec4db0729) (w 0x16dc1f183e7073e 0x45c05882890c0a 0x32603682b5000a 0xc2174cbb70ed5)) (q (w 0x204c1ca40318556 0x1264018814b01a2 0x3464c384db090a 0x1c22175c2eb051d) (w 0x12a41aac65310ea 0x2a1c17580b105ea 0xf6c0648bd101a2 0xa7c03682b5000a))) (q (q (w 0x3c00a810d0116 0x78c32d40c980e2 0x78e37987350e22 0x28d214fc36105d1) (w 0xf6c14f42e98932 0x3c15a80050116 0x16214fc0c900e2 0x1c4064829f049e)) (q (w 0x2202cc2b5000a 0x1ee42c3859905ca 0x3a425d85510a86 0xc94019831511d6) (w 0x2a1c3a28a510e5e 0xd8c23d83db043e 0x136c524896507f2 0x43404582b5000a)))) (q (q (q (w 0x261bb837506e2 0xab41fd88f1058d 0x20142cc81e305fa 0x3a41cf8543013a) (w 0xc9401983151716 0xf6c2a987450e4e 0x1b41b182b5000a 0x5ac163407195d2)) (q (w 0x9ec04ec23310ca 0x1e74468826d03d2 0x282c05b888b0a82 0x6ac2a9833f01a2) (w 0x2f44036836307b6 0xad4002807115d2 0x154c1b08a5080e3 0x2942064c36307b6))) (q (q (w 0xf6c064824f06be 0xddc004807106c6 0x22c15a800500b2 0x540078027021a) (w 0x135c2008bde8013 0xc541124059949a 0xe7c5e2804e80e3 0x18142db83e307ce)) (q (w 0xad400280b10512 0x32a027c06d022e 0x434036808b09be 0x16dc03883e68193) (w 0x3240c483a10c0a 0xad4002804f049e 0x2400a800f021a 0x2c4308404f80da))))) (q (q (q (q (w 0x21d40de864d16f6 0x1aa45aa86f7123a 0x247416883e280e3 0x1fe430281bd0b6e) (w 0x53441f802501d2 0x1b41ed80711512 0xad400284550fae 0x1c622a875506a6)) (q (w 0x1c4127824b0771 0x9c086804f08aa 0x13e0048015001e 0xd82038c4dd1249) (w 0x3c038806f009e 0x541fc82b5000a 0x206a037c21f004e 0x234448e856f037a))) (q (q (w 0xd843548b550dee 0x8d40f483530fae 0x1d54058c237029a 0x93c3aa40c988aa) (w 0x1bc22a80c90197 0x3c0048027009e 0x13e00a82b5000a 0xd640de8b9714ad)) (q (w 0x13e4036814d123a 0x127c28880b11312 0x1b841b184d700b2 0x2ba41bb810d0116) (w 0x2dec308405986ee 0x52c48e81bd03b2 0x263c27c86a90dee 0x1f5c52484d7093e)))) (q (q (q (w 0xd8c3aa835308aa 0x16422a80cb08aa 0x43415a8005009e 0x2400a800f004e) (w 0x1661278060809f 0x127c4c4817102bd 0x7f2037ca4d09ae 0x2c643282f3093e)) (q (w 0x12bc38788750cb1 0x13e449c839506aa 0x28d40b5891d055a 0x1b405881471312) (w 0x32654d85708163 0x1436980b106c1 0x2c60d5810d056a 0x182065ca110d55))) (q (q (w 0x1bc03040b18162 0x1640d580b106c6 0x3c0138009009e 0x13e43d8009802a) (w 0x72c03680311665 0x25c27083db083a 0xcf2018c2b5000a 0x2bf4036811703be)) (q (w 0x6ac15a8005012e 0x93c48e803106c2 0x29415a80050532 0x1404b8afd0532) (w 0x29ca018c1ab056a 0x10045ca80598332 0xa6448e897d149a 0x2bf40188363014a)))))) (q (q (q (q (q (w 0x140d58097150a 0x10da018c299056a 0x8dc590814d02d6 0x77c05140b1846a) (w 0x28e058806d022e 0xa640d5824f123a 0x6ac0518a3a8163 0x2a1422d89ff1552)) (q (w 0x2c415a80050356 0x2c7c43240a38062 0x93c48e8a4d02ee 0x5ac53940b18532) (w 0x34651d8235046e 0x2a1422d80b10dc1 0xc4051836306ee 0x22c15a80050356))) (q (q (w 0x2400a8027021a 0x2192013c04f001e 0xa6448e824f00b2 0x13844e68a490a9e) (w 0xa644e68afd014a 0x13c0d582b5000a 0x3c0138009002a 0x3e1b785e48013)) (q (w 0x5140f084130885 0x9e23383d6802b 0x190a004c0090cc9 0x10443bd80150442) (w 0x13e4b285e50892 0x213a02cc0090c55 0x195c30d82850052 0x22e39b86b313ea)))) (q (q (q (w 0x29c01488c310dd 0x28e35886550c32 0x254430483310c01 0x276443740a58862) (w 0x28c05286210052 0x257c0de81370116 0x122a051c88f123a 0x1802058c1f30936)) (q (w 0x72404886091392 0xa442840a5814a 0x1ae432e8621014e 0x6844948137014a) (w 0x1b6c00580b10562 0x164051827b0dba 0xad4002804f12ca 0x56420a8406809f))) (q (q (w 0x2c05882b08147 0x257c16681a10c56 0x13c052c0a301fe 0x18c2027c0090146) (w 0x13942ff81cb85aa 0x188a0f1c5e503ca 0xb4c19885ff0266 0xb2416381e30c72)) (q (w 0xf8a0f1c9650c6e 0xa7e1d280b70ea2 0xb4601983150695 0x292431c862d0452) (w 0xa7c31884e50bca 0x189c31f81e304f6 0xad400289650012 0x228c0a680468453))))) (q (q (q (q (w 0x1b4580823703d2 0x1d64294828f025e 0x139440383e30b86 0x4dc447804f07b6) (w 0x11e16381bd0592 0x22c1da89ed13b1 0x6f402385e51492 0x223c16482c7026e)) (q (w 0x1222023c2b5000a 0x2c040f488a304d2 0x1d64294812f0106 0x2c40383e30b86) (w 0x11c13d804f07b6 0xd840b0429f8452 0xa243bf84ab00da 0xed42e187590a52))) (q (q (w 0x179452486dd0016 0x8a4023829f09ca 0xad40028965009e 0x9ec014852282c3) (w 0x18fc06a81e30bfe 0x8dc03683db0c4e 0x3560ac823303d2 0x77c0be8201022d)) (q (w 0xac409882cd03c2 0x1b40f480d5008e 0x5140ac82370466 0x25940048161028e) (w 0x1832023c2b5000a 0xd9c16640d5821e 0x7b20b0c0ff0592 0x5f6158865b037e)))) (q (q (q (w 0x8dc1e7808308d5 0x5840ac81e103be 0xb340d0862b02fa 0x3fc083810f0592) (w 0x25940278009008e 0x1f1a023c2b5000a 0x13e014886f0392 0x195a0b0c1a303cd)) (q (w 0x5f639b86b3000e 0x1cd439783310cb5 0x78e15882c48347 0x17fc31381cb0c7d) (w 0x24744af81e50126 0x29344c1838d0436 0x90a0e5c4110ef6 0x1c30041ed80ce))) (q (q (w 0x5f402786210c12 0x8d411b81e9029a 0x170c3ac828f00da 0x23cc098880707c6) (w 0xa220bec3db0356 0x1d6403680e911de 0xf8c10785c3046a 0x2c0d088070562)) (q (w 0x5f409b895f059a 0x240e5805907b6 0x14227851109d2 0x72e0238353056a) (w 0x41c4af800b0c91 0xd4c02c81cb01fe 0x2a435541cb808e 0x8060738b530c8a)))))))) (q (q (q (q (q (q (q (w 0xd840f683350052 0x170c3ac828f00da 0xf6c176880707c6 0x13a431581cb06a6) (w 0xad4002844f0a22 0x5bc06a8009008e 0x18ea06ac0090c56 0xc6a0f6c63d094e)) (q (w 0xac410782299602 0xb2416681a105da 0x240f6817d026e 0x6841d78b8482fb) (w 0x3fc08382c9059a 0x72c06a81ed02fa 0x14227851109d2 0x11c1a98009056a))) (q (q (w 0x86c049895e81ab 0x1dec5268983071a 0x129c370417d8822 0x18ac0be83488397) (w 0xdb20f6c0470012 0x3540f6862b05da 0x11e02383530012 0x35639a804f0c3d)) (q (w 0x129c1d0804f0c39 0x20c1b041ed81aa 0xa3e222842c8487 0x293214fc1070c91) (w 0x15b416342d58822 0x2dec49181bd0a82 0x1c42172c0b7021e 0x1aa2175c369063a)))) (q (q (q (w 0xbac30886f705ca 0x5bc176847306b6 0xb8c27280150c56 0x142f284490012) (w 0x11c1b182d5056a 0x1c44053801885d7 0x1cf435b861f0cb6 0x192c00386a68033)) (q (w 0x2f8a179c1e90dea 0x17f217ac10f0052 0xd2218ec5410f3a 0x11c1b182d505d6) (w 0xc965f986d285d7 0x144b2835305d9 0x144b24335856a 0x86c48e433f856a))) (q (q (w 0xd9e25183558b16 0x135c19f836d8356 0xdd602382eb06c6 0x24a44af81a11759) (w 0x135c1ba8389826e 0x11c02c833506c6 0xcd41ad831a866b 0xad40028059067e)) (q (w 0xbca19ac04706c6 0x27b45018b950696 0x142888a490802 0xb4c30942f3856a) (w 0x25408f87130e16 0xbca04ac3db100e 0xbb4526809509ca 0x11c1b1897d0c56))))) (q (q (q (q (w 0x24052833505d6 0x2961698704812b 0x2543f286fd0c22 0x18ac1ad8a4d07f2) (w 0x11c1b18009066a 0xac204ac2b5000a 0x4dc494895f03b2 0x18ac1768935012a)) (q (w 0x24023836312fa 0xd8c1b684d6812b 0xe2404a82eb008e 0x25f426b862b05da) (w 0x25602383630012 0x18e431b82d30bfd 0x29437f411f8c7e 0xd6c052c6fd0c22))) (q (q (w 0xd8c1e78369023e 0xbce0ef814a823f 0x68e39e81a30d6d 0x193438283310d51) (w 0x68c1b486fd0dfe 0x47c02c857f06b6 0xd8c00482b5000a 0x25419a82eb008e)) (q (w 0x256257863a808f 0xff44b9411f85c6 0x13e0e4810f009e 0x165c0d983ff05f9) (w 0x27bc2ef85d50f5e 0x261c04a410f8392 0x2934206810f0c5a 0x18e4191804f06c6)))) (q (q (q (w 0x17fc31a8029023e 0x13e00482b5000a 0x84c47180931241 0x24744af81db0296) (w 0xb8c2338865155e 0x1b415b8116812b 0x5ac0bb82370efa 0x43e09882ed1252)) (q (w 0x39c0a68091035d 0x1b43d78759046e 0x11cc1f381170b86 0x280c4f68047021e) (w 0xbb40bb8928821f 0xd8c57241178262 0x1404a8987021e 0x11c02781ab056a))) (q (q (w 0x5dc158891c823f 0x45c08f81a3828a 0x43c1b18a4d126a 0x11c0278095130e) (w 0x43e0d582b5000a 0x45e4d481171305 0x238a08fca371311 0xd5406688f30126)) (q (w 0x254087811f028e 0xad400281ab009e 0x83c432404f808e 0x77c0ec800b0562) (w 0x18ac09b892912be 0x11c00481ab009e 0x2c27188d88017 0x2e023800b00c2)))))) (q (q (q (q (q (w 0x13e16682a905e1 0x78a04ac2a9030d 0x3360a3814503be 0x61a087c1fd10c9) (w 0x78e066810f0292 0xade16681d9030d 0x185a175c0a70639 0x1c8c394872105a6)) (q (w 0x21940f982d685a7 0x12d405242d78356 0x5ac16982370106 0x4c416682d383c2) (w 0x6ac15042d785ae 0x11c2bf82d68543 0x194a16bc0590016 0xbc63578729000e))) (q (q (w 0x90c25a80df0149 0x16400582b5000a 0x21940f482f103e6 0x11c16b84730356) (w 0xac416982c6814b 0x29406fc147028a 0xb5c02c80470016 0xb340d082a0814b)) (q (w 0x4dc06681370592 0x16402382d7014a 0x3362188a1e814b 0x29402c81170691) (w 0x79c1c982368543 0x135455282c90126 0x84c0a4820f11c6 0x6ac06f8865021e)))) (q (q (q (w 0x29402c800b008e 0x29402380610542 0x2c09b81e28017 0x6ac02c80a50542) (w 0x5640a5400b808e 0x20c0df8237008f 0x2e0058664814b 0x18aa06fc37f06b5)) (q (w 0x2400581e3849a 0xab447f862a8017 0x1c0a150c0090016 0xcc18a834b0486) (w 0xad40028a490de6 0x6f445d42d38e6a 0x149c17a81af0c3e 0x9bc2b785710aba))) (q (q (w 0x2c0411b81e9029a 0x136c169876b0106 0x2a1c35b865b014e 0x196c083824d0d96) (w 0x2c02c82a1150e 0x1574062826c85a7 0x39c2a085430f3a 0x1ef40ff80670066)) (q (w 0x136c1268a490486 0x6f445d861680cf 0x157429381af05ea 0x9bc0a6856f0ae2) (w 0x20c580823703d2 0x19c3b486af1006 0x1402c824d0542 0x12a425e800b056a))))) (q (q (q (q (w 0x1932033c2d30956 0x41c4348653014a 0x12a4255806701fe 0xb4c02c824d0542) (w 0x2960e4897280cf 0x1c4426f85e500c1 0x5bc35b861f05ca 0x93415a800516ae)) (q (w 0x12c41d3870e818b 0x9f436980e181c2 0x5bc06f875482df 0x31415a80050fae) (w 0x1ccc16886f082df 0x90c36942d18962 0x140b7845505a2 0x193a062c0c5056a))) (q (q (w 0x3120b7c89b1116 0x2c150805900ce 0x98c1bf806e818b 0x6ac062824d00c2) (w 0x2e03380590016 0x94019883f0449 0x9bc2b7855d036a 0x29c11b81e9029a)) (q (w 0x1ad432c80831602 0xa8425e84a70636 0x2c0338059049a 0xa7c033800b00c6) (w 0x8a2005c6650542 0x27440be831f14e6 0x25c2031c24d10f6 0xe344a3840d037a)))) (q (q (q (w 0xd0c37283b31666 0x9f416887050dfe 0x93406f800b14ea 0x21d2033c2b5000a) (w 0xc5a062c42100da 0x38437b80c506c6 0x292422a84ed1196 0x29d40d5827d00ce)) (q (w 0xad400280df0016 0xc841e880d480cf 0x2ccc11b8145029a 0x93418d80831602) (w 0x19c15a80050016 0x2c02c887b00c6 0x17a031c2b5000a 0x5c41668093149a))) (q (q (w 0x244c4a48b0d046a 0x18c0d584e703ee 0x19e0058059049a 0x2e5411b80931659) (w 0x51c0578a37059a 0x9340d580270882 0x16403386e10016 0xa5c4af406380c6)) (q (w 0xbe07f802f0c7a 0xbc3708a750c91 0x2c0048063020e 0x7dc02f8948805f) (w 0x139c0fb8b0880bf 0xd8c0f64063812e 0x5140a6835f0642 0x14c45808b33046e))))))) (q (q (q (q (q (q (w 0x18c45984ab0636 0x17940d584bd049a 0x2c01780591492 0x1d52033c2b5000a) (w 0xc6c0418b3313a2 0x12f402c824d00c6 0x1400581ab005e 0x19e033850b056a)) (q (w 0x3160ac81770809 0x192436d83b31205 0x35637186dd0dbe 0x12f40d584e700bd) (w 0x1641268067005e 0x12f403380610016 0xa54113402f805e 0x192412688b280bf))) (q (q (w 0x2c02c802f020e 0x7dc576833c805f 0x164028898080b3 0x12c401840519476) (w 0x138415a80051492 0xbc14c82c901fe 0xc6004863b0016 0x2431d84af0c69)) (q (w 0x5ac0f089130062 0x28ec1ed81ab00a2 0x2602018c00b005e 0xad400281ab0bca) (w 0x2c0178a3b09c2 0x1a244e8816480a3 0xbc51d81ab00a2 0x10a459740518016)))) (q (q (q (w 0x3440498a4d164e 0x51c14c82c9150a 0x5ac4898177028a 0x78415a80050062) (w 0xbc0058a3b00a2 0xc409b862a8063 0x2c14c80090592 0x724305400b805e)) (q (w 0x240f1800a805f 0x5400d80098cca 0xad400282e30892 0xb5400783848017) (w 0x4bc52880c8801f 0xa8c00dc3db100e 0x28342f284e50016 0xad4002800f0012))) (q (q (w 0x13c164400b87b6 0x1bf2007c12515b6 0x2472018c721096a 0x52c0ed804f8336) (w 0x6ac00789e903e6 0x1daa028c0090016 0x140058051141a 0x208a028c009056a)) (q (w 0x7cc0288059828a 0x6ac005800f13d2 0x120437b400b8012 0x1aa4380864d0e0a) (w 0x17945a0831a801f 0x14600582b5000a 0x11602284a70675 0x140048a0d00a1))))) (q (q (q (q (w 0x28341314051856a 0x2c00482b5000a 0x12ac37e400b80a2 0x236428580c480a3) (w 0x23cc05182cd00cf 0x2409281ab0016 0x37e2188a328193 0x7242328b4d0b65)) (q (w 0x1cac30c8655050a 0xb3a070c6b10e62 0x14b43008657005a 0x2752097ca030766) (w 0x158a0b2c9df107a 0x17430d84350386 0x9b441c84f7040a 0xb1c13d84f504d2))) (q (q (w 0x87c0978165037a 0x1762948a0308f6 0x191435983b305b5 0x176501805d0c12) (w 0x1bd439b802d01ad 0x38402e812f8c42 0x16e43d788050bea 0x280c1f385c30b7a)) (q (w 0x18e41b586fe82fb 0xb1c0de84650387 0x20142fa84f504f6 0xe5c1f285bd0b72) (w 0x1034200823701da 0x141ed830314e2 0xd642478009056a 0x280c0be836309ae)))) (q (q (q (w 0xa8c4b285111492 0x1405188f30192 0x5f60d5800b056a 0x1cac30c832301c1) (w 0x1804191865681c3 0xa1441c870c83c7 0xc8c35941ed935e 0x8160f181ed0c12)) (q (w 0x7b430081c90cad 0x1aca0f6c52902ca 0x8140f68609177e 0x80c2b141ed8a52) (w 0x9b40d7843302ce 0x118c232833704de 0x14ec05681c90646 0x1c4c32e87050e6e))) (q (q (w 0x3840f686b90c42 0x14a42d588050bea 0x16dc2de85b90f5e 0x11ec10f81190b86) (w 0x280a0b3c3db100e 0x1bf2102c30d0612 0x20142fa81ed14be 0xf942e185bd0b72)) (q (w 0x120c11a80f1040a 0x59c1b1830309ae 0x142c272836f100e 0xf6c05188f302fa) (w 0xad400289650012 0x32415181ab0016 0xa1425f84f482cf 0x195439780a50766)))))) (q (q (q (q (q (w 0x174358872b0c32 0x17d42de88050b86 0x4bc50183e70b72 0x280c1f385c30f5e) (w 0x6c04288a280bb 0x140048a4909ca 0x299c02e401b856a 0x241ed81670036)) (q (w 0xad400289650016 0x65200dc0c90546 0x2143b58237010a 0x23cc0bb816b046e) (w 0x241ed8125059a 0x1760d5800b0036 0x32639184b50dfd 0x4be32984b50c99))) (q (q (w 0x7a40b3c28504d1 0x1a9a0bec5c30a52 0x5d20cac6a90d06 0x6541f3812f02fa) (w 0x165c00d81ab13d2 0x261c50183e70b6e 0xa8c00582b5000a 0x5f448a419580ba)) (q (w 0xdac354417d825e 0xc0c0be81ed8c4e 0x280c4f482a3032a 0x1744c38a0d0016) (w 0xad400280090036 0x1f4c308417d8356 0xa1401880c9096a 0x6563a981e30766)))) (q (q (q (w 0x32409784310f09 0x6560ca812f8062 0x182435881ef0d65 0x13d20cac175032a) (w 0xf740f1828510b6 0x188c1b5864c83df 0x123c0f7812e844f 0xd8c18181ed09ae)) (q (w 0x57a097c2a3032a 0x4bc042823713ce 0x27a40f981e90016 0x2400d81ab00ba) (w 0x29440ca412f82fa 0x33a0cac2a307b6 0x78c1d982850952 0x7240b241ef8ea6))) (q (q (w 0x59630086550cae 0x16f4294880502ce 0x59e0f783e70b86 0x7be39e84a90e51) (w 0x1acc35b81c901bd 0x37e31386090d62 0x7bc06f83d102cd 0x140978195010a)) (q (w 0x7a4151800b056a 0x6c0d5805d13d2 0xb2200dc17d0012 0x240d58125012a) (w 0x123c43180a480bb 0x12c427a87330c3a 0x14a413e800f050a 0x17d42db85ab0b86))))) (q (q (q (q (w 0xf6c40383e30b72 0x16e42fa800f1856 0x16dc2d585c30a52 0x8641ed880707c6) (w 0x14a42d585f5001e 0xf8c2e185b70b72 0x18c2007c3db100e 0x7a42c6847d06d6)) (q (w 0xf9410280f1046a 0x17ec2fc85290f12 0x7b4151828509ea 0xc0c26b848f044e) (w 0x14506800f06c6 0x23cc1518009056a 0x6ac005801b06a6 0x3e02e83db100e))) (q (q (w 0xad40028a0d0011 0x13a4007831b012b 0xad4002844f0a22 0x83c163400f8036) (w 0x18408f89e90b16 0x6c00581ab001e 0xd5426a400f80ba 0x29432b412f9306)) (q (w 0x11fc39941678c02 0x38427a82691072 0x16e429488050bea 0xa141f185c30b7a) (w 0x29439b40e18766 0x294359417d8c42 0x59c0be80e10c12 0xd8c1b384d681c3)))) (q (q (q (w 0x6ac097840d01c2 0x2c02e800f0546 0x78c0b240e18036 0x33c06684f682cb) (w 0x17d40b2828509ea 0x170c2de85b9100a 0x37c1d0804507c6 0x82439e40458546)) (q (w 0xf6c0708a67008a 0x3c00482b5000a 0x2e005801b00ba 0x3e39b8ac902f9) (w 0xa2c1668adb05e5 0x1394243401b8256 0x4ac0d582b6808b 0x24a2005c0090016))) (q (q (w 0x4202ec2ed02d6 0x1e82008c09f00f6 0xe0c4af892900ba 0x8dc0f983610022) (w 0x460948081046a 0x28340fe82110135 0x4a408b8081046a 0xb3404c87a080bb)) (q (w 0x4a4008805d0592 0x139455c40118102 0x296a00dc01b017e 0x3e4008801b1132) (w 0xf6c00581290102 0x2e00482b5000a 0x4637084ab1501 0x1b8400884ab14b5))))))))) (q (q (q (q (q (q (q (q (w 0x14005824f0023 0x192a005c009056a 0x6e3278655084a 0x1fa2009c01300a5) (w 0xe143e240538552 0x93c57b8b9500bb 0x1ac2f780850102 0x139c0fb82e315fa)) (q (w 0x9c5a085e480d7 0x1b7c2588a80804f 0x187c01686f280f7 0xfe01f80fc8137) (w 0x6ac03580270635 0xf6c00582b5000a 0x9e0048a0f0012 0x1b42035c447127d))) (q (q (w 0x6a4222409f8792 0x37e2728484817f 0x2682070c4e51675 0x143c46440f98792) (w 0x1e65ab807881fb 0x199208bc147167d 0x105c5f54165810a 0x6565ab846682cf)) (q (w 0x163a0f1c2151561 0x2443ae41ed8206 0x1e08380068123 0x2e2083c24f1305) (w 0x28a416440b98896 0xa5402e891283df 0x17bc0fb84e704f2 0x8d407682790526)))) (q (q (q (w 0x2d240fb84e70252 0xec202ec4e703ee 0x186208bc1170846 0x1bfa052c839014a) (w 0x17d40528205848e 0x2960be81190b72 0x2bc0b8801f1239 0x4bc3e181170882)) (q (w 0x2c013805d0256 0xf6c15a80050012 0x141ce401f8356 0x236c0524117856a) (w 0x201c203840d02ee 0x29440a58159022e 0x2bf407f812b0252 0x17400f80970f86))) (q (q (w 0xf6c15a80050016 0x9c00481250356 0xf6c02e807a814b 0x273401f80090016) (w 0x2415a80050256 0x2c5201fc00b0356 0x33c27a84f7019a 0x1cd4254872280f7)) (q (w 0x187c1918122819b 0x45e191838a819f 0x20f4232840f0e41 0x6f406680cf022e) (w 0x17d403d827b058e 0x4642de85b9100a 0xe7400783db100e 0x4ac09280ff007e))))) (q (q (q (q (w 0x14005802700ba 0x4a400f8a51056a 0x3e05283db0012 0x2c00780ed04ed) (w 0x174131400f8012 0x7e00583db0012 0xa54149804714d5 0xb1c0628980807f)) (q (w 0x174285812b007e 0x9c005801f07b6 0x3e0d58009001e 0x17400fc24f0635) (w 0x3c1ed80090016 0x17d406a86e0801f 0xc9401381190b72 0xa5c48882c4807f))) (q (q (w 0x2ec5b5803e808f 0xad400281ab008e 0xfe007800b0012 0xb34479829315ad) (w 0x27ac16640478592 0x6ac023803f025e 0xfe00780270016 0x11e14980af0295)) (q (w 0x17c18d895f059a 0xfe007800b007e 0x110202ec4a90db1 0xc6c49282cd015e) (w 0x140d5803f09d6 0x3c013800b056a 0x7c007c00b10f6 0x254005800f1622)))) (q (q (q (w 0x1b8451986dc8017 0x784217862b0c1a 0x6640f88a73164e 0x2c270829904f2) (w 0x2409481bd0256 0x2bf41a08b26801f 0x60c068401f8532 0x6ac00780ed003e)) (q (w 0x3e0058a3b0012 0x1f0c0a581770019 0x2d5c2c58a3b0252 0xf6c0d58a3b001e) (w 0x36004812b0016 0xb62007c32315a1 0x341258245049e 0x3152006c00b0532))) (q (q (w 0x257c00f824b048a 0xa6400682c90596 0x122006c00b0356 0xb341b18a510102) (w 0xd4c1c2806e803f 0x9e094824f07b6 0x1d8201fca03139d 0x1e241f183e7001e)) (q (w 0xc2c01281b30abe 0x9f401f84550fae 0x5345ab812b1162 0xaac16381bd1312) (w 0x34013810f0296 0x240d582b5000a 0x3e005831b049e 0xc8c30e84b10c21)))))) (q (q (q (q (q (w 0x6bc2f685d508ca 0x3c0e18a71081a 0x52c15582c7037a 0x93c1ed8989029a) (w 0x9c5ab81290256 0x24005800d0636 0x162c552400f8356 0x4ac0078027854e)) (q (w 0xc6c5ab80090356 0x88c4c4400f8016 0x257c16682a70556 0x3fc007403f849e) (w 0x2c006831b007e 0x26c016846a801b 0x5dc203400f83fe 0xfe028872e805b))) (q (q (w 0x1bfa024c27b04d1 0x35c39a405f81ae 0x3c23b805f0956 0xf9c007c5c30f5e) (w 0x136c3b58a491406 0x1409580ff00bf 0x2944005800d056a 0x1be1ed80090252)) (q (w 0x1426d85e50ed5 0x1bc005800d056a 0x241ed812901de 0x32037c00b001a) (w 0xad4002800b00be 0x2944126801e80bf 0x1ee0ef8a52803f 0x159a040c24516fd)))) (q (q (q (w 0xb3447982a302d6 0x3c1ef40959162 0xe7c3b58a491406 0xab416581e70f4a) (w 0x254125824d0546 0x136c1ed801f00be 0x24005800d00de 0x3e0d582b5000a)) (q (w 0x1fac00fc0b30295 0x2c0378081001e 0xb7403d814a801f 0x1bc0408009001e) (w 0x2c0068a870016 0x342004c009141e 0x10c438b400d8f86 0x17e00486d6801f))) (q (q (w 0x1bc2037c24b1475 0x26bc335409590a6 0x26e27384e50cc2 0x15f40cf831100dd) (w 0x1be57e8299164e 0x62c0cf83b70bd1 0x136c14c81f704f2 0x2be6298668814b)) (q (w 0x220205dc029005d 0x91451340cf84f6 0x23cc0ac802c81ab 0xeb4322402d859a) (w 0x2a9c0f740ed8d56 0x42430040ef91ea 0xa408189b0822f 0x19d430e870f0cb2))))) (q (q (q (q (w 0x48e44f86248233 0x4be33c81010cb9 0x45a0bec1011135 0x11a08bc1230202) (w 0x5dc08340478342 0x12c43694107828e 0x86c0b384d48333 0x1d6a0e1c24f041e)) (q (w 0x29c30541ef8632 0x846056882883ff 0x1de040829900ed 0x8560ad8457157d) (w 0x20f210cc0a710ed 0x15f43fd42238a7e 0x8a655382c8844f 0x19b2121c1d10429))) (q (q (w 0x53e2398615029e 0x52a02ec05d0dc1 0x19f40eb82478eae 0x76c4fe42778166) (w 0xa5e22985108517 0x231a14fc4531309 0x7dc2738b0f089a 0x67c0e742a1913a)) (q (w 0x40432841cf831a 0x2c4c0f88aaa8547 0xb3409d8620856b 0x37a15bc1bd0392) (w 0x2143a440df891e 0xb1601280290cee 0x19cc4fa88e10c35 0x1d640368288859f)))) (q (q (q (w 0x4b409d82ce85a3 0x51c5ee42cf81fe 0xb56012876c85a7 0x3a216bc00916f9) (w 0x19d40e483190446 0x129c1bc82250e5a 0x4b409d8b9113da 0x25c1b980ff05ae)) (q (w 0x82433e84d300ba 0x88e02e8ae10742 0x201427a84bf13dd 0x15042a183ad0bea) (w 0x46438781c9050a 0xde411286b50cb2 0x7240f742d9894e 0x129c1bc82250e5a))) (q (q (w 0x7be1b9820913da 0x13a41b982d90411 0x4ec0f7844f0a22 0x19f40048b7d025a) (w 0xd4a0f7c22300ba 0x2b840f742098496 0x18a0f7c3a100ba 0x201a031c89d08ae)) (q (w 0x29c414839f0576 0x1944356866d0e2e 0x177c1688a8a8447 0x18243538319107a) (w 0x2d4a15dc6b10f5a 0x10c400d42d185d6 0x15042e582d10caa 0x29c13542d196a6))))))) (q (q (q (q (q (q (w 0x35c30042d9850a 0x150c3ce855d05b2 0x1b40f482890a82 0x199415d8a8b091a) (w 0x25942888a4913da 0x19ac1d6821081af 0x84633086710c82 0x17d44028bd709e1)) (q (w 0xa44d885410a86 0x182407686ab0862 0x3b632286b10f5a 0x142c18083f3131d) (w 0xaec4f682d08577 0x35c272821101da 0x283c07f82230276 0x2594031867d0012))) (q (q (w 0x35e269805d03de 0x15c430d85270b5d 0x19cc38c85fd0276 0x35c359865713ea) (w 0x19f40048a0f01fe 0x134c02e81ef00c6 0xaee014860a81af 0x29c09d80bb0c41)) (q (w 0x1ae432e871f0cf2 0x3fc50780d70e6e 0x7bc031867d0012 0x17457084d300ba) (w 0x52c0ef802c8177 0xb340d0805d0526 0x892016c0bb0592 0x40432c40d7972e)))) (q (q (q (w 0x4fc06b84a70c76 0x2c04036867d06e6 0xac40a6820f03c6 0x6f40d0802d0086) (w 0x134c50682c9059a 0x213a016c0bb00ba 0xa1405380d78066 0x6f432486d10d4a)) (q (w 0xd84117840683c7 0xb402e824b083e 0x844339402d89a6 0x3e61e080f883df) (w 0x84638f82230e31 0x189c3538101172d 0x29c18e82888447 0x40406b862c844b))) (q (q (w 0x35e11180a7044a 0x173400d84310cad 0x35c322865513be 0x29c5d840d783de) (w 0x1ae432e86790dea 0x1b410880f901ae 0x162c11a8045029a 0x7cc0df8bd50436)) (q (w 0x9ec0de81a10562 0x259450682c9059a 0x228a022c67d0012 0x35e22a8409045e) (w 0x27b404582d101d9 0x33c5a9408b83de 0x6f43d680910596 0x27b40f781170116))))) (q (q (q (q (w 0x18840f687128117 0x1cc432e86790dea 0x2b0a045c08b0e6e 0x10400940ed89ca) (w 0x78c165880f034a 0x19f4125824d03de 0x50c06782ca8027 0x1c4c05381d9025e)) (q (w 0x19740a586790c7e 0x3b404580130d72 0x92c506841f01ae 0x19f40228245049a) (w 0x134c016896500c6 0x2eba009c0bb00ba 0x90c16682cb04ea 0x17405d801300ca))) (q (q (w 0xb616b867c8027 0x259438b83730a29 0x1c6434084a70e36 0x17409a81330e3e) (w 0x11633e80090026 0x196166806711e5 0x23641b0850b0771 0x17426980650496)) (q (w 0x2a9c19c832a80cb 0xccc032807b0672 0x1745708013008a 0x1161be835a8027) (w 0x1c7a009c0130dc1 0x1852032c6870012 0x9144d540679246 0x19643bb86b48117)))) (q (q (q (w 0x240968b7c8177 0x35e2248306819f 0xeb43ee88930129 0x19d408c870f0a82) (w 0x129c39d86590e5a 0x13b40678b7d0276 0x184004806b0bca 0x4d45be40958026)) (q (w 0x25633e8009012a 0x39c2a0879d0175 0x196435a8675014e 0x35c05dc4a70e76) (w 0x184008802d0276 0x25433e80ff0026 0x4409a86d68023 0x1bca008c67d0012))) (q (q (w 0x15043ee85e710a6 0x13b439787111362 0x150204ac65b00d6 0x1adc05380e706ca) (w 0x196c33b80d7012a 0x1c7409a812d0276 0x4439e86850012 0x4c03085e501fe)) (q (w 0x25618f80ee8023 0x11406b81170175 0x203a05dc0950cca 0xb3445084750352) (w 0x112448281e5065a 0xb402280bb019f 0x44506831f012a 0xb600984d300c2)))))) (q (q (q (q (q (w 0x14e029808b0295 0x184008831f005a 0x4633e86e10026 0x24016c4a90e29) (w 0x92c02c40958cfa 0xa44d84059828e 0x2ee35586450c12 0x1c242fe879f1245)) (q (w 0x1abc32988030c2e 0x9fc076c4a90e52 0xa3409d812d01fe 0x4c150867d012a) (w 0x4d401640ef8022 0xb633e800901de 0x29c2b882c5152d 0x196c3bf86770c3e))) (q (q (w 0x1c7409a812d0276 0x134c07f802d0d6e 0x4c150867d0012 0x45c076402d8022) (w 0x69c40740ed84fe 0x79419682cd147a 0x11407680ef920a 0x283c146867d012a)) (q (w 0x4c150802d0166 0x6204ac4d30022 0x1c7433b8b1701de 0x283c14680950e7a) (w 0x19f400484d3043e 0xb405980110542 0xb405980530026 0x228c5ad40198026)))) (q (q (q (w 0x201c14280ad071e 0x19432887170e0e 0x21409681250d5a 0x19a016c67d0012) (w 0x15c45ad852705de 0x1fdc14289af071e 0x194438b8707100e 0x2435680650cda)) (q (w 0x19e01680ff0cfa 0x149c17388530bb1 0x2dbc1d68571071e 0x19c433582850136) (w 0x25633086410cf2 0x1f742f388530d4d 0x191435880bb0a82 0x54a04dc6b90d56))) (q (q (w 0x15242b185550002 0x6d40c9820302c6 0x60d888d104da 0x438985fd0c9d) (w 0x150c3ce855d0fb6 0x26e04d8b530a82 0x19c09d80d7012a 0x19f41fc847b043e)) (q (w 0x19e171802d01fe 0x150c3ce855d0001 0xa449180018a82 0x19b43838615016e) (w 0x19c09a81330d5a 0x11ec10f80ff005a 0x19f400483f905c6 0x18540a78922805b))))) (q (q (q (q (w 0x15c45ad852705de 0x1fdc14289af071e 0x194438b8707100e 0x2435680650cda) (w 0x44c04a40658cfa 0x19e32086250c06 0x35c03381170135 0x87c0328045019e)) (q (w 0xb8c00a83f908f6 0x1124569802d0cfa 0x2dc00040658bca 0x283402980648003) (w 0x18c00a8ad3005a 0xb8c00c84490bca 0x4600984d30022 0x2bd413981550465))) (q (q (w 0x2a9411340158582 0x14440eb8015105e 0x560098011089a 0x4c00a88f504ed) (w 0x2a8a00ac0110356 0x10ac0eb844d00b2 0x113402c87fb0a22 0x4c008801503ae)) (q (w 0xb612582d28033 0x73c21d832f0295 0x5401687fb0032 0x4c00881d7089a) (w 0xa7c44e81ce802b 0x4c008844d002a 0x4c008844d10fe 0x1c54254871c8023)))) (q (q (q (w 0x562fb88648027 0x187c05382c50c15 0x21aa00cc67d0cb6 0x72400c405389b6) (w 0x6633e87350c3e 0x48c32081130c05 0x2040a54059822e 0x19652a814a80c7)) (q (w 0xb3a033ca650295 0x17c33e4095826a 0xcc0008bd88137 0xb2412580768177) (w 0x29403740778532 0x4b4008805d00e2 0x19da037c09b026a 0x15a430540a5827e))) (q (q (w 0x7fa067c9ed13e6 0x129c1bc86590392 0x27b405280190742 0x1741b986a50cfa) (w 0x4b409d813501fe 0x6603784d30136 0x1a9c0f6886b0d55 0x1ac433086450c12)) (q (w 0x19aa052c4db0d66 0x1d745c082e710d6 0x136c3398667158e 0x35e096813b13da) (w 0x1c343ed802f0c25 0x3fc06b80cf0176 0x4ec4f6847b026a 0x7245bd402f825a)))))))) (q (q (q (q (q (q (w 0x1c2c39586710c32 0x1f640528053005e 0x1bc33e801909b6 0x3fc09681350276) (w 0x17403883f9043e 0x159200cc09b0022 0x11b4283402f8556 0xeec15683f50596)) (q (w 0x4040008b5280df 0x18ac33286d50066 0x11402986d10c92 0x1f6450686a500de) (w 0x134c1a4847b09b6 0x26c00c80770cfa 0x17403883f9043e 0xb410a40018022))) (q (q (w 0x422b8bdb150a 0xd22000c01100ba 0x174000844917b6 0x90431540018022) (w 0x23c33140118d76 0x20c369401980fe 0x14e2c0875e808b 0x14a02ec96b08c9)) (q (w 0xf9c02e85c3098e 0x14943af4053838e 0x71c26284c908ca 0x1c6090866280df) (w 0x1c408d81110c81 0x1af4088866680e3 0x1fe18086d080ef 0x3ea047c213133d)))) (q (q (q (w 0xb643534035806a 0x1b82052c6670c96 0x20a432d40bb86f6 0x33e397873d0e6a) (w 0x1cc437a8a410e25 0x1b445af86d481af 0x3b603686650db6 0x3be37984a90dd5)) (q (w 0x18cc5ad897b0cd9 0x19b207cc6950e2e 0x7600e863316ee 0xe3a03bc0770dd1) (w 0x198a07dc2e716de 0x40632386290202 0xe3a089c10b0c45 0x45e17380ad050a))) (q (q (w 0x1994076810b0d75 0x18ac15980850002 0xef405d837b06fa 0x139c1ac83610d4a) (w 0xe7c28684db09c6 0x4660f08a2c81db 0x24ea08dc5ad1481 0x177427a4121882e)) (q (w 0x12a4362412384d6 0x95c2a0412f8d9a 0x50e5178672827f 0x53e12f88471459) (w 0x1c62089c1050225 0x10c4212400f801e 0x1944082866c82a7 0x9ba038c0710d86))))) (q (q (q (q (w 0xa0413541638f3e 0xb242a086bb0f3a 0x1b4116862b02fa 0xd641b0837d07e2) (w 0xefc32484ff078e 0x199405b81e90782 0x5f636a8347140e 0xef40c9c3c710bd)) (q (w 0x14a413741a991b2 0x10b436d8a410b62 0x12641dd88d70a1e 0x2dc0be81a909f6) (w 0x121450381e90cca 0x1b5436889bb091a 0x3b41cf834704ca 0x189408a864082fb))) (q (q (w 0x39a080c1010226 0x50c2df41158236 0x3e007871e8237 0xd720b9c1731295) (w 0x21ec15941b1870e 0x6a424284990dc2 0x3b6076817d0d4a 0x51c20b825f1305)) (q (w 0x69c23a417d96ae 0x76c166891d07e6 0x122a0d4c24f0a16 0x135420b81a90322) (w 0x3ec33041a9849e 0x6fe333866b0ce2 0x1a9c35880e30c89 0xfb426b40e38d56)))) (q (q (q (w 0x16343cf89b0839f 0x1bdc32686690d52 0x222c5b841e38e0a 0x2e7430841ed81ca) (w 0x80e01580e883ff 0x296426b421f80da 0x87c11b42238492 0x15842ef814d0eb2)) (q (w 0x2e6210fc03313de 0x29643bd42258052 0x13b428842278492 0x14e0378052845f) (w 0x2302037ca4d0001 0x1f741c84241849a 0x1600286c28487 0x1b4a12fc281071d))) (q (q (w 0x1f84470427386b2 0xac306427585f6 0x2072144c66504ff 0x7b4355428d804a) (w 0x84c4e1416f82de 0xeec09a87a483db 0x92c58d42a18a1a 0xacc5ff82c68567)) (q (w 0xf43ff42c19626 0xb1614982c0807b 0x80a045c1350115 0x4e4300862300ea) (w 0x250a09cc0ff0276 0xe941f1420389ce 0x32e06580e2859f 0xf9a07bc25901ed)))))) (q (w 0xa140914259862a 0xac13a42d189c6 0xb2c51282c884eb 0x257c02382cc85af) (w 0x1e7c16c4047849e 0xb1612282c485b7 0x16ec4af0dbd 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354341593271),(1,123160269013145),(2,8265145753304180457519),(3,4612122900030191558685),(4,106115153797167),(5,1135013221251162159),(6,9334921798841802350742),(7,9298240005718076661856),(8,105563317805113),(9,136354878718048),(10,8486331036855090684078),(11,309519165923789298674753200160),(12,864778000075071521),(13,109416420733248415315361820),(14,1008893188151312417),(15,8892199938873481330848),(17,8117288054694580748432),(19,76473413397076021429518480),(22,8929093428670369226921),(23,1139516820207960209),(24,128658297241706),(26,8191286701821508370577),(27,8781650092566125076625),(28,13892968607),(30,589321725500818631656786346128),(31,136355147071594),(33,8929075414271926919334),(34,100615582834774),(35,9298280515572252205216),(36,172636009619506),(39,1121502422369697965),(40,128657222738026),(41,36574175444396339576037408),(42,596758433233548811791408177292),(43,309514329630138465305336471574),(44,711654513233231905),(45,103915862761640),(46,34155991763778153507848224),(47,123158255820847),(48,16644980966),(49,9334921796641973665952),(50,7121267470151487684768),(51,9334921797192266408104),(53,132506923548859),(55,1044957173837734071),(56,1008911880251736097),(59,8265069192108837552161),(60,9335178534260957520045),(61,869295344739156113),(62,16980517099),(63,130856783577166),(64,1139516820879220896),(69,1013416031312847005),(70,1121502421430018193),(71,1139548159443640499),(72,594267439737468380210417491995),(74,708174246322318525155548987471),(75,129208120230075),(76,6973684499365963677840),(77,123158255820974),(78,69520355917831526730317998),(79,15101321294),(81,136904701305001),(82,777488611213829415970521333810),(85,139103993340111),(87,133055269552158),(88,136905506611381),(89,1085473625350676640),(90,127008559784105),(92,596758433196655324194147631256),(93,123709622509688),(95,138554573168781),(98,1071983717189558441),(99,711654513232846881),(100,131956832125040),(101,38884462676264130927638662805811617806),(102,136355549855856),(103,5111781310923889451182822584180762),(104,76471679376112044857458838),(106,869297544702107808),(107,856730678146176996341057290266),(111,16309248117),(112,133606636478679),(113,38884340952089902338576044580126580750),(118,1094496220117393614),(119,136354878570574),(123,1121529913448865973),(124,2609492117454485580598184480279985158177120288),(125,391236204469162750378580082747),(126,8228072111824878878862),(128,864778000343957537),(131,76171514204247570341306537),(135,599232499111769452597506064552),(137,702645109115854879),(138,264946977058585738679398121486),(139,37782879880570134352846877),(140,1121528811319795872),(141,2676407954373901273142401584181868917801877534),(142,136355549724784),(143,5111783787408652625982233968566452),(144,1121528812863414441),(145,7708093151299135386447273383125018),(147,136353804419100),(151,136354878455872),(156,5801326277998667512979586556354588),(159,5821670599714527766316656093519903),(161,8855491084563197567006),(167,1121515067424448672),(169,13356005721448725045327),(171,130857387286697),(176,8855504605810728960144),(177,157783878418458),(178,118209782145054),(179,75264524651099022461124785),(183,86446239720617418101612566),(185,76473745663680668939722921),(186,138553901891708),(188,131957033476281),(189,869295894964723857),(190,1121529364297031849),(196,5801308950768048777592174132060182),(200,1094475326778867880),(201,16711950551),(202,9187568552321285021865),(204,1753203),(206,136903627317398),(209,5111783784686835339746356487331996),(212,5091501378409574595391082154434743),(214,126454441107486),(216,1117015867319845014),(223,4746623651378161915606844475670558),(224,9298140900131283918875),(225,75264524470952838343073969),(226,1121529912844804277),(229,2031731),(231,9187577550726460014753),(238,8855419025868774957083),(241,41875103962413003755250916929504018446),(246,75264487744095128223375528),(247,594281949061048160298243956766),(253,15503974566),(255,7895918111459421577231),(256,86446239720617418101612558),(257,1094478076094898330),(258,133057014841456),(260,8929264569304701395113),(261,14967038042),(262,1085473625216540847),(264,41875611087040486634954175743534530656),(266,9150666051476381884584),(267,1139548160517415093),(268,86441406101644783734988825),(271,250478230436384089981877696714356117725201),(272,9261351020068693541037),(273,1121515066753458342),(274,1771099117852869967889),(275,9187564043223428407462),(276,7121289989798690619552),(279,130856783667387),(286,136354878406714),(287,5801145523940859948134735706013711),(288,1013416031648407705),(289,1878051077896093722),(291,869291496649851040),(296,869293696008650897),(298,133606435250349),(299,8458383848189244921429798760701983),(300,12987016787981637378080),(301,869296445190471852),(302,136349643104280),(303,27808651491859996669616154),(304,1139547609419407541),(305,16242229462),(313,14899937366),(314,24181431311140196295327761),(315,8892199938872944361518),(318,133055269535772),(319,79170139054095),(323,136354878177310),(324,86871082917903),(325,132504104575136),(326,8781704123664878059535),(327,9298285045013825806508),(328,37478951172067865624117276),(331,137454725873839),(334,1085473625417687185),(335,133606435176623),(336,9335065933821691404445),(337,8264843959342521901081),(345,869298094457872553),(346,58337570707452373815910567),(347,623989788998456924400863551535),(349,1771099117852870000657),(350,86866720579599),(351,8523265060698026549423),(352,7121289991998519304367),(354,869297544702107823),(359,12987070831177367224352),(360,7708093149183220054216492907208730),(361,8929061902373466005673),(362,10552181674940316254239),(363,106115490021536),(364,11585118260681968443421),(365,10588994080701652656157),(366,1982567),(368,2213875018817427685390),(369,133606837936350),(372,76473745663680668939780263),(380,13577862111163839021104),(383,23879015370781403396653070),(386,9187347846252058771629),(397,16644980950),(398,1292601816491728922),(409,1982585),(414,869297544769208488),(418,15839617247),(422,708177872841491411418101317646),(424,869293695404581009),(426,616568195125877223662843969680),(435,5111783788315420822709345185022096),(448,1121530462734844057),(454,76171514204269011489185942),(461,623997044361407791257462669480),(524,279803768576604364068803043350),(531,1630361895557619791),(559,14967037982),(560,1914091971288039472),(571,136353804320784),(584,136354073329754),(616,9298140884736309698590),(640,1139543212648267957),(651,10551803340134145040398),(659,3514655),(661,1982678),(684,1035950524270952538),(686,3481903),(688,34155991687194967395319822),(692,8855364976073895190575),(693,3383611),(697,7121285480151480795289),(704,3547457),(705,1139543212648366288),(706,1135039063265108155),(708,222656742391880),(709,1080963428250927248),(712,1418702609883955260),(714,1121528814004191399),(719,131957033582773),(722,1085473625149415592),(723,9335178522162772738216),(741,3416427),(745,133605629575350),(747,616559428347343398083389521968),(752,36272091640008665385730100),(755,104576695564619044209549341),(757,3449209),(758,3383599),(762,3416445),(770,3383583),(829,2629919),(832,8264925050529462878257),(843,113260301246479),(928,9150621011629736509529),(937,8855473062466563088465),(938,136355549921511),(939,106115020226720),(940,3547423),(942,8855148803289835233310),(943,11806425149669892284448),(948,15436791929),(949,16644882646),(951,86441775180659589822799886),(954,16644882614),(957,1121530463808970936),(964,3514721),(966,7600896314764337471503),(970,16779206773),(972,86322065391674),(974,3416379),(981,138555109851260),(982,8855274904080005603375),(984,5571132908883069362190),(985,128105185640615),(987,106114953126063),(989,9334921794992907550880),(990,136353804664890),(991,136353804435486),(993,106115422945453),(994,9187573042176412975271),(1000,1085473625686343855),(1003,139104194642139),(1005,981870484633411611),(1006,3416411),(1011,1121520015226888345),(1015,130856984903887),(1016,1134992872366907451),(1020,14508844000472858901004302),(1022,138005152481459),(1023,8781519474430888452238),(1026,3481969),(1027,1135030266030686301),(1029,9298280542513844240600),(1031,9298010295746184970396),(1032,1126002723596443802),(1034,1080994768090366118),(1036,1711502556964683836),(1039,166580038623282),(1042,76171218835662161023672476),(1043,1126030764498436270),(1044,37783101309053561691414554),(1052,14020088508102268911676),(1055,127008023109774),(1061,1135040712868192487),(1066,1135039063466533051),(1067,130857387344046),(1068,101716906614956),(1070,1121520017173307542),(1071,136904298971351),(1074,8486331036855090659496),(1075,8486371569251938353326),(1085,16308986039),(1087,130857387352239),(1088,157783945601050),(1100,1982551),(1101,10551803340134145040406),(1105,14430101654),(1107,29319698112917294823981078),(1111,126455716888743),(1122,111225344855148633803726895),(1127,37783212016548400826384464),(1129,131957033582759),(1132,138555244347635),(1137,1121530462130938039),(1140,137454927306861),(1145,72542670448848202592682128),(1147,111225787599529900205940815),(1154,1085473625686147217),(1161,1094477526137757862),(1165,136904768422005),(1166,1121502422705299632),(1168,8929260061856581927062),(1169,86441553675605619815735313),(1173,1139548160517701805),(1175,11806479192865622065184),(1176,1139547610493149365),(1177,1139547609687875765),(1181,1121523865061089449),(1189,76473745663680668939780273),(1192,34156139337730741036646417),(1197,911199133549191299056666550380),(1199,1121502422705299616),(1200,130857387212905),(1201,623997044361407791257462661287),(1210,10551929440923711381518),(1218,133606636609758),(1219,133606435176655),(1220,8929061902373466046630),(1226,123709487784086),(1240,10551947455322220896270),(1243,15704998057),(1244,15772377295),(1245,137455262449846),(1246,137455397134517),(1248,137451437211762),(1250,139104396075230),(1254,129207516127419),(1257,1126032413765877934),(1262,76473782561672416254722225),(1263,130873009199294454394388527),(1264,137455128527055),(1270,927828394320977935),(1271,13577312602188029493265),(1274,8855274911783164182555),(1275,12987070831177165439005),(1277,15705022650),(1278,106114684657824),(1283,12282224726),(1296,1139547611231781052),(1297,12081045672),(1300,869298644482097320),(1301,16309280946),(1306,9187577558973266985127),(1307,623997044361407791257462669479),(1309,1139516821147680944),(1311,8228225256203448934566),(1316,137454457438415),(1318,1121523865061171383),(1319,103915929870504),(1320,1117015867252736089),(1322,869295345141883040),(1325,14899396694),(1326,123708011454494),(1329,12685050024),(1330,1139516820946280621),(1334,76171514199768713148104873),(1335,58337570707452373748801708),(1337,842273747646120104),(1344,100615985487958),(1346,139104194642107),(1347,16980582643),(1348,15503843494),(1351,16712081639),(1358,1139516820879220912),(1362,869298094457921712),(1365,824257699600760999),(1370,75264635363083714307678375),(1371,1139516821281865896),(1373,8265118726757004017815),(1374,9187532497135517229232),(1375,9150666055327893749926),(1376,15503581350),(1378,7121168378859754864656),(1386,133606636478623),(1392,15503646895),(1395,828762948696940719),(1399,869297544836341935),(1400,1085473625417834669),(1401,72845492303137862524829848),(1403,9187564022332975931565),(1406,15704957102),(1408,968375087236792473),(1410,9335137991417541386413),(1411,1071985918629044411),(1414,73450729886136926427553966),(1415,9298276039460415545527),(1417,869297544769167533),(1422,137454054662319),(1429,1121520016837296279),(1433,8523238036351483216022),(1435,130857387352233),(1436,76171514204273958687506601),(1438,137454927143119),(1441,1139513522210095258),(1442,824254950418882710),(1449,86446239585456102966550542),(1451,139104932995265),(1452,1139547611231748280),(1454,1491059),(1456,16175136999),(1457,1884215),(1458,1884342),(1463,711654509138894875),(1466,7896044219949998620695),(1476,14698602646),(1479,11806425149670160719904),(1482,1121502422369714342),(1488,129204697292968),(1505,1139543212648169648),(1510,76473745650164369345388712),(1512,139104529866933),(1514,103916131229862),(1517,139104530317534),(1540,16778674290),(1541,1734165097308804530190),(1562,102816619585623),(1563,9187577550176100221080),(1583,1884275),(1584,1982694),(1590,16376553695),(1591,1139547610761625687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1948666 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb9608f859f09a9 0xbae5e181770b05 0x52a176c0290ff1 0xe0404442ef9022) (w 0xb7438a42f186f6 0x7c40fb839a85e7 0x115422b804085eb 0x7dc16e86d90816)) (q (w 0x30d454040418462 0x3182020c04105f7 0x8c428782fd8816 0x217c044430383ee) (w 0x1062183c05f0fce 0x115c36b867d021a 0xd8c05d86dd0da2 0x2a3c41f840b0c56))) (q (q (w 0x1b64369804504e6 0x199418182dd0962 0x1b7c118806d097a 0x10617d804103ee) (w 0x19b2178c2f109ad 0x198c33c811b09a2 0x46e33986670cda 0x9f437b81ff1361)) (q (w 0x2ce2057c899015e 0x2ccc4b1427d84a6 0x1afc1e3800485f7 0x9f417d82368607) (w 0x7c40fb814b04a6 0x2c36b427d8082 0x18217dc67d0017 0x143c115824f157e)))) (q (q (q (w 0x14340fb8079028a 0x5fc17d40798f86 0x314030407980f2 0x92c16380d10082) (w 0x7dc28782990296 0x2e005807903e2 0x9c400582c10cf9 0x2e03c81f104b6)) (q (w 0x2152030c2c51555 0x52c0af8afd151e 0x26a03cc0610a1e 0x2c11987c300c2) (w 0x2c577809a8017 0x2a741098ae68017 0x1862868503042e 0x14340708b3d01d9))) (q (q (w 0x258426540c58a1e 0x1da42dd815b0bd6 0x8ec247850f07c6 0x3fc3dd40d180ce) (w 0x9340628a5101a2 0xe7c03084a100ce 0x143415985030a0e 0x1434216818c80c3)) (q (w 0x18415580678a1e 0x121416940618016 0x13f4153814b0496 0xbf2068c50d0556) (w 0x914287823303e6 0xacc0a58a9d036e 0x67c005806101a2 0x27f2030c6e100c2))))) (q (q (q (q (w 0x236436f40e1839a 0x184370850d094e 0x1da2076c67d00c3 0x1cda0afc4a90ab2) (w 0x67e1f286f5062a 0x3b410bc1cd009d 0x2a92115c6d70356 0x8dc11a820f036e)) (q (w 0x18436b423b848a 0x1840e282dc80c3 0xd5c0498c3684b7 0x98a130c261093e) (w 0x15c38483cd038a 0x1abc39487530cde 0x754030826104b6 0x91436b800b03ae))) (q (q (w 0x3fc11d80f300da 0x238c049838480af 0xb1c10d823b0ed6 0x3b2079c24500ae) (w 0x86c079835711c6 0x1b5c0d58057058e 0x143c43f823b048a 0xafc51a806080af)) (q (w 0xb341648bd50436 0x6ac122805704ee 0x8ac0a540578456 0x15c03240f380ae) (w 0x23401e40658456 0xacc03380d10562 0xf4c1ea850f0296 0x8ac0d5800b01da)))) (q (q (q (w 0x222076c0570dae 0xac411b80f50262 0x5543ff806701a2 0x18412780f30566) (w 0x8ac02b806501da 0x262202bc00b0a1e 0xbb2030c16b02e6 0x37430a8681003a)) (q (w 0x19602b809a803b 0xbba033c9ed0ff1 0x2a3c36e408982da 0x257c14c804681a3) (w 0x2c7402b8510808f 0x2a1458e805681db 0x3b2079c45909c2 0xad411a40ed88b2))) (q (q (w 0x59433440f5846e 0xb1c14f89fa82cb 0x47a0b6c001049e 0x10c55a84f90436) (w 0x93c57082c702da 0xb92076c0ed0002 0x2e544c482130816 0x1164000824f036e)) (q (w 0x262440a893082db 0x5ce22c8001049e 0x5cc55a849f0f6d 0x744000824f02da) (w 0x2ad424d87b682db 0x7340b68191172a 0x93c36880ed03a2 0xba417940ed8002)))))) (q (q (q (q (q (w 0x23409d82b102db 0x1be2046c2cd028a 0x19b40b9c085096a 0x19f438a8719003a) (w 0x4b4595401d80da 0x24c046801d036f 0x2194166817100de 0x1154433809d115e)) (q (w 0x19f40048001049e 0x72037c231029a 0x5141588131026a 0x219451a84f9059a) (w 0x24127809d115e 0x76118814d0cfa 0x56447980f10075 0x86c00e403b849e))) (q (q (w 0x93c01d809d146a 0x12c4af401d8462 0x4ec36b403b923a 0x134180404b8012) (w 0x7433e804b0eae 0x4037830b0a22 0x1ec52782cc809b 0xec026804b011b)) (q (w 0x1bc288830b003a 0x7633e8001049e 0x7644af81910085 0x93c0bd812b03be) (w 0x124356403b972a 0x401d83068093 0x136c24c89dc8077 0x17ec40c895a8097)))) (q (q (q (w 0x3c14289df0bbe 0x19b409286510e3e 0x1ab430a8719044a 0x6f407f8009049e) (w 0xfc42eb404d923a 0x50c3208395050a 0x226a037c67303de 0x894300414385b6)) (q (w 0x1be07f806f0286 0x1fe42a183fd08c1 0x1984218802901d2 0x1acc35786b10c12) (w 0x19e2037c0ff00de 0x1ba0bdc621044a 0x1b4000824f1492 0x1be096813503d2))) (q (q (w 0x1bc0e2c7fd05e1 0x12c026812d02f6 0x6f42c58989130e 0x2e54036824f123a) (w 0x19f400e803b0002 0x93c0e2404d81fe 0x58c07241c58002 0x58e3ae87ad0122)) (q (w 0x1b40b1806f02f5 0x71409a80ff03d2 0x261c0008a87025a 0x1c7c403883880df) (w 0x1c5422a8bdb15aa 0x21409286f9096a 0x15ac11285f30cda 0x1c6434087170092))))) (q (q (q (q (w 0x10c4c3806f0c2a 0x93c07f804d04f6 0x2e540f4806d0012 0x19f400e803b0002) (w 0x1c7c0078590809b 0x2e540f480090092 0x93c021898704f6 0x10c4018400f8002)) (q (w 0x15ac2f984f30192 0xc413486a48063 0x3c1bd817506f6 0x2d6424784831492) (w 0x10c0bb898709aa 0xb34479814f04f6 0x7a401d804d12be 0x4127801d172a))) (q (q (w 0xadc0d7400f8cfa 0x1cdc134856f0aba 0x37c309401d8d72 0x20a421883ad09e6) (w 0xa430d86190c02 0x15ac2ae85f3036a 0x1eb404882690ade 0x207c0d740318eba)) (q (w 0x1fe41bd8b748077 0x198421880290bae 0xec35986b10c12 0x4ec09a812d0062) (w 0x5ac527403181fe 0x9ec00e8031059a 0x200ec1e9029a 0x2dd4176403190ba)))) (q (q (q (w 0x25d2021c6090cc2 0x1804311864d0052 0x86438240498c82 0xec142863f0cf2) (w 0x6bc2af85270092 0x4ec09a812d0086 0x24744af81bd01fe 0x740fe404d8fce)) (q (w 0x53433e804d041e 0x93c11a81e9046e 0x3c01880010fce 0x18440e4803a803b) (w 0x8fc0da404d8dfe 0x15bc2b8855d0a4e 0xec3ae809104ce 0x257a01dc059009a))) (q (q (w 0x2ba026c135055a 0x157c22a85270fae 0x5ac02581af021e 0xec13d891d037a) (w 0x53433e802700b2 0xc43f3823503d2 0x134127800f046e 0x18a01dc001003a)) (q (w 0x12e09d807b005e 0x1be166816b11e5 0xec042c7ad0085 0x12c03780ff025a) (w 0x8dc0a6867d003a 0xc400087e7049e 0x22640ff401d801e 0x1034180830d0ac2))))))) (q (q (q (q (q (q (w 0xee102814d0cfa 0x9ac2b88527015d 0x6f404882c704f6 0x3fc09a80850076) (w 0x7a40a6867d00de 0x26e422880310fce 0x2ac11a8987071a 0x93c0078237003a)) (q (w 0xca43f7403b8002 0x1bc096803a8123 0x8dc00e84510122 0x76000824f001e) (w 0x2b438387d70e3d 0x1e74134826f050a 0x194422a81af0ab6 0xa1438f403b8012))) (q (q (w 0xb743ce82e904d2 0x1c540a681af0ab6 0x1a0409286510076 0x7a411b814d00de) (w 0x4127800f046a 0x2400e87190d5a 0x4ac01a40918cfa 0x16a01ac00f0122)) (q (w 0x93c4af82cd00f6 0x2460b5825080b7 0x20fc08789870421 0x149c37c80e7004a) (w 0xb640a1857100ea 0x7a40a582ab0e3e 0x19b432880a7046a 0x2d6416e40ab8d5a)))) (q (q (q (w 0x5640b882b10e2a 0x24416380ab028a 0x4cc07f8035046e 0x8d402d81370c66) (w 0x74000824f001e 0xea048c67d0012 0x84c48e8a35037a 0x16c0998091041e)) (q (w 0x8d40f48237029a 0x1ab4000824f001e 0xee33e8009003a 0x18cc03a8b890df1) (w 0x248c32887070262 0x6cc2af85270a2e 0x1a0407f80290ff2 0x19b401d806f0c2a))) (q (q (w 0x743568719006a 0x93c0078237029a 0x3e33e80090002 0x7609680670ccd) (w 0x3e076800f0da1 0x93c040808d12bd 0xaac0ec891c8053 0x1ba42b4801c806b)) (q (w 0x2a1c4c4401d81fe 0x7a403681428077 0x16e1278b95046e 0x7cc07b88d31729) (w 0x23605382ba80cf 0xb22048c0f10611 0x1fa055c24517aa 0x1694166407f864e))))) (q (q (q (q (w 0x5cc05c40ad8156 0x6a40d382a90e2a 0x52c0fe81db123a 0x24c127877b0012) (w 0x44f087fd11c6 0x2440e282f2815f 0x2f540f9891d08de 0x1dec26a80ad015e)) (q (w 0x93c5ca82370ffa 0x278422580010012 0x1dec4904091801e 0x93c11881f30426) (w 0x2b40688014815b 0x2192056c24f08ba 0x2474107821b0ef6 0x882056c24f015a))) (q (q (w 0x93c4f0814b0b2a 0x145c02440ad815a 0x1260d9855f0a4e 0x19f404880ad0001) (w 0x261c5364091801e 0x2440f0800102fa 0x2048c00f0896 0x1b44007809116ae)) (q (w 0xf601e814a8123 0x4f2056c24f0001 0x238c0498af3006e 0x86c15282350072) (w 0xb343e8844d041a 0x298c00081d7015a 0x201bc0ad0fa2 0x5140c6829f032a)))) (q (q (q (w 0x1134368807f006e 0x1402007c00f0122 0xde032808107d6 0x3e007809f00c9) (w 0x2c57e80970029 0xe654e81f1048a 0x1fe00780f30da1 0x1ba45248b0d05e5)) (q (w 0x4004824f123a 0x3c270800b0532 0xbd203fc07f0cfa 0x247404e8b0d020e) (w 0x1fc17d4081849e 0x2c4c13e8a6e8123 0x1fc000824f0122 0x29ba03fc00f0016))) (q (q (w 0x93c58980f50082 0x27c00780010123 0x27c000409780fe 0x4ec1b3409d80fe) (w 0x1d437240ad808e 0xc0400e86670c5a 0x53405688e307e6 0x4ec3f3867d07b6)) (q (w 0x25c5428047025a 0x1fc04f809d10be 0x10411b40ad801e 0x2e61278b95015f) (w 0x93c4b184010719 0x93c020800d0193 0x3c04e80b9015a 0x744e6818a801b)))))) (q (q (q (q (q (w 0x343e1823500da 0x25c33e809f07b6 0x1fc023813b049e 0x3c04e80b9029a) (w 0x8d40db87c4801b 0x2e400681f70f86 0x1fc04e824f008e 0x21ec007400d801e)) (q (w 0x1ac3e88afc803b 0x6540a580790526 0x2d5c05c8af7003a 0x4006800f049e) (w 0x3404f800a801b 0x66c044400d801e 0x8d411c820309ce 0x2bc119400f83ee))) (q (q (w 0x1061d68116803b 0x622035ca8102c9 0x3e4383407981ba 0x12602c804880ff) (w 0x204bc0650001 0x25a04ec097078a 0x4e4326409f94ba 0x3fc4d883c7026a)) (q (w 0xb4443d87bc815b 0x2a42f3803f0636 0x17d43d58127075a 0x2b42a0879d0fba) (w 0x3424884770056 0x27c09d8135013a 0xfe04b8001078e 0x2be1d583a90b11)))) (q (q (q (w 0xdc28382eb156d 0x10e44e283eb07de 0x2ba01bc4dd0dfe 0xb9c08a82750626) (w 0xd1400040af8152 0x41e3876a81bb 0x40a580b5012e 0x2d601f80dd087a)) (q (w 0x9c54e808f15cd 0x4ec22e80b5048a 0x41f5850d007e 0x12ac01b4027812e) (w 0x25c1e386e1004e 0x109a013c001007e 0x17142e584a907ee 0x1bf405680af0a82))) (q (q (w 0x12ac37b86110c9a 0x4d407f809d001a 0x41e3809f0276 0xde23d8027012e) (w 0x150417f834f0485 0x1cbc05489b105ce 0xdc32d87110e06 0x27c00083c7004e)) (q (w 0x27407f8097026a 0x41e3831b001a 0x27c006827f012e 0xa22013c0970276) (w 0x25c000800d0796 0x7540708246806f 0xde013803700f6 0x3401b82bd0cf9))))) (q (q (q (q (w 0xde04b80010796 0x9c0f28757003d 0x6940d38054803f 0x2414166824d003e) (w 0x9c04b832d03ca 0xfe013828a803f 0x53402180490f7d 0xac416680ab037a)) (q (w 0xfc13b8037101e 0xf2c02c83c7004e 0x8a400f80970002 0x10e013803f0166) (w 0xfc01380b30451 0x9c05980431452 0x1f6c0754043807e 0x157c29387bf0f7a))) (q (q (w 0x2640a6806d0366 0x6f42b982b10156 0x10c120824d059a 0x25c00083c70796) (w 0x7c0598037013a 0x18c013803f04ee 0x7e013803f0166 0x25c00f808b0295)) (q (w 0x7e01f80270166 0x9c06a829505ad 0xfe1e3831a806f 0x295403789130002) (w 0xdc0a5824b00f6 0x7c013809701aa 0xfe01f8096806f 0x7240a982f90e5d)))) (q (q (q (w 0x12ac2e588050632 0x150c3b5811d08ee 0xbdc03c84910a82 0x10c08484768087) (w 0x1022021c25d00ea 0x1bc0bb876b0a1e 0x10c12682cd11e6 0x25c1e380270da6)) (q (w 0x6ac04e8037003e 0x25c1e58665001a 0x295400f82148087 0xf1c02ac76b004e) (w 0x10e04b80430cfa 0x1ec04b808b06a1 0x33a021c0270086 0xeb407d884b00a2))) (q (q (w 0x1ef409387db050a 0x343df876b0922 0x7c04b83cb078e 0x10c01b809d09de) (w 0x10e04b83c70636 0x9c03d802f0295 0x724081808c805f 0x49c5e8802f08ee)) (q (w 0x1eac3df811d0f7a 0xf2c1e38037003e 0x7e01f8043012e 0xf1c00f80550cf9) (w 0x2164164401f812e 0x1eac15682a10596 0x22c02183c7004e 0x60008097003e)))))))) (q (q (q (q (q (q (q (w 0x51c000824f00c1 0x10545ac8208803f 0x7c013c001049e 0xbe0c98000803f) (w 0x2a7401bc24f0075 0x324117403b8002 0x77411a800f078a 0x39c00e806d0142)) (q (w 0x4127809501d2 0x4ec30d802b01fe 0x3e0968673001a 0x262416381611441) (w 0x5141558a65006a 0x405c824f0292 0x405c8036806b 0x51c5608bcc806f))) (q (q (w 0xdec295403f8002 0x52c10d88e30162 0x257c12782cd0342 0x12d436c40438002) (w 0x53c1bd80a30da6 0x19ba021c0010086 0x14632987290286 0x193438281430cd1)) (q (w 0x8d2028c051096a 0x1440f48055836e 0x4d409680ff049e 0x146021800106f6) (w 0x1844334802b03c5 0x1d425a863480b3 0x120c1ca8059035a 0x8dc0f48963146a)))) (q (q (q (w 0xfb4028806d046a 0x1f9c127837b07e2 0x4ec09680ff0002 0x1460068043026a) (w 0x202c20d80670345 0x144000824f09b2 0x1463528043026a 0x25439b89f50639)) (q (w 0x4b400686570d66 0x10a02cc043026a 0x534203406194ba 0x72410f8049081a) (w 0x1840158ae10cfa 0x43f3824f005e 0x4d409d812d01fe 0x16418c80510086))) (q (q (w 0x145a015c6a5001a 0x56c33e89ed1102 0x2b14053828500b6 0xac30086090c42) (w 0xf6c00682f700a2 0x4ec09680ff0002 0x1832015c043026a 0xcf2028c0430276)) (q (w 0x56c0ac84d506aa 0x166000824f003a 0x149c2ea89ef001d 0x4d40d9855f0bda) (w 0x1642068051029a 0x740ad867d13da 0x4ec000824f0056 0x3417b8043025a))))) (q (q (q (q (w 0xc14514891c801f 0x6f400740518002 0xac00e815900a2 0x202007c001049e) (w 0x3c01580010122 0x5c402a893a801f 0xb0c14a805104fa 0x10c015801d001e)) (q (w 0x24ea007c001049e 0xaac0a58171036e 0xb3401d8a9d123a 0x4127800f1476) (w 0x52c17481551242 0x2a7451d82ab0076 0x4007824f123a 0x52c532810e8057))) (q (q (w 0x93c4a5801f179a 0x127c511403b8002 0xec00e8a3502d6 0x4007824f0056) (w 0x2a1420084d88057 0x58428383eb07e2 0x13840b5815b0276 0x93c00e80470532)) (q (w 0x10e015800f0002 0x1240b08c6f0cd1 0x4ec161808513da 0x1f9c17b80ff025a) (w 0x7c0de8001009a 0x10c33e800f005e 0xa4479402f801a 0x4127814d005e)))) (q (q (q (w 0xa60078043003e 0xa401a804b03cd 0xa60078043003e 0x29940ad803f0295) (w 0x10c00f8029005f 0xac0078001049e 0xaac013814a8053 0xa448e8a9d1476)) (q (w 0x4127800f0056 0xdc004816c801f 0x52c013800f0cfa 0x28ec54e891d0556) (w 0xb4a004c001049e 0xaac0a58009150e 0x93c48e8a9d1476 0x93c01740098002))) (q (q (w 0x2401d801f0002 0x288a00fc00f0136 0x5ac28881b90072 0x7c00e84e10016) (w 0x3c000824f0012 0x2e007809a8013 0x93c08f802d03d9 0x2e540058ae10012)) (q (w 0x2af200fc0010172 0xa7c3db80010172 0x2b84000801f00ce 0x7e005800f00ae) (w 0x403382170295 0x2c570801f02aa 0x25441b1880a804f 0x1b7436d860d0862)))))) (q (q (q (q (q (w 0x6f40ea86d70dc6 0x86c4af82c701fe 0x28d40048027146e 0x40078ae1049e) (w 0x3182004c00b003e 0x2b840048453130a 0x26005800f00ae 0x2005c4e9052d)) (q (w 0x2d82007c09b0122 0x4127801502ce 0x7840c840158012 0x19f200fc00903b6) (w 0x4127805f15e2 0x27dc32440278012 0x3a430285b70dc6 0xb3407f8b5700d6))) (q (q (w 0x2402f867d03ae 0x8d403680250dae 0xe12014c001049e 0xd8c0498029068e) (w 0x83410d823511c6 0xb343e88b570562 0x3c02f867d03ae 0x9c0048001049e)) (q (w 0xa74152803c8053 0x113400682f70052 0x2402f867d0fa2 0x360138001049e) (w 0x5bc33784af0ce9 0x201c1f185c30eb2 0xd8c0c682e30016 0x86c11a88e300da)))) (q (q (q (w 0x1ffc0a5820d054a 0x1945ab8027001a 0x3fc57087d1089a 0x17c33e81d7059a) (w 0x41278009001e 0x2aec471400b8dae 0x52c106821b046a 0x209409487d10336)) (q (w 0x75c166800b024a 0x2d5c007805f0cfa 0x2e0048001049e 0xb340d081c30295) (w 0x4127895f0232 0x75c00a400d8012 0xdec131400f8012 0x411882270446))) (q (q (w 0x2c0f081db0296 0x56007801f0012 0x543bd803104c5 0x3c00f8213039e) (w 0x93c0ed81e10296 0x24005800d0002 0x56000804f001f 0x3409a8b570562)) (q (w 0x247410780090016 0x9f200fc001001e 0x40048b5715ee 0x6dc526401f803e) (w 0x7c11a800b001a 0xbc2013c001049e 0x9c20b814b0436 0x2c006812d0012))))) (q (q (q (q (w 0x7c11a800f123a 0x600a8001049e 0xb82004c0e30cc1 0x243f881bf0fb6) (w 0xf341e38071100e 0x433e83470606 0x6a005c3d307aa 0x9ec1408507085e)) (q (w 0x15043ce85cb04da 0x143406587db16a6 0x1c406283cd07a6 0xd1c18183c707aa) (w 0xe9c12f400d8002 0x19043308b6f05ce 0x199c335866d0ce2 0x3c006800a801f))) (q (q (w 0x433e83470606 0xf4c1e683d5078e 0x17d409180d68017 0x2d4c2a0879d0fba) (w 0x44c00487f10fb6 0x7ac2f084f4801b 0xddc1b88007050a 0x18c43278693061e)) (q (w 0x192a003c2df0dce 0x95c1428655022a 0x35c1f283e3000e 0x1fc3ee85f50b6e) (w 0x2d4c00085410c0a 0x1f6c403847b0d76 0x31c1518632800f 0x3c0038008801f)))) (q (q (q (w 0x6fa003c807001a 0x19e43208661050a 0x1dba003c807000e 0x402004c283027e) (w 0x35a006c0ff01b2 0x2a007c6790382 0x2e22f867d0066 0x7dc04383c70361)) (q (w 0x13341ae401587aa 0x143400dc403090a 0xf5404380150a1e 0x143c201401583ee) (w 0xc541d288ce803f 0x1b4437186dd0862 0x7c20686db0daa 0xf4c2428a87091e))) (q (q (w 0xc5478185079a 0x7e28683c7002a 0x52c46c8b050ea9 0x7c062850f0a1a) (w 0x143c00a800302ae 0x12341e386d7078e 0x10fc3aa40158a1a 0x143424c892b0a1e)) (q (w 0x8c400d401f818a 0x6e286850f03f6 0x129400f8b370295 0x1214515850f0036) (w 0x143400a89bb0a1a 0x6e05f842c802b 0x1c3435980090d91 0x6144dd401f8e6e))))))) (q (q (q (q (q (q (w 0x14340a2828e804f 0x60c4dd40298a1e 0xa6014814b0a1a 0x14342c2850f104d) (w 0x13c40cf871e8057 0x150430285f50b6e 0xf1c287850d11d2 0x3f45d0402d87a6)) (q (w 0x5bc100806d004a 0x614014845f005a 0xf3440383cd0056 0x604157402d878e) (w 0x6e00d80da805f 0x1a400d800d0059 0x143c1ea80c1018a 0xf340c2802f0a1a))) (q (q (w 0x6e01480010056 0x6c0418b451741 0x14343ca80290056 0x4340398c0a8037) (w 0x199431581510066 0x1a3436b86d90da2 0x10ec00a818710f6 0xf4c287850d085a)) (q (w 0x6c33e83c70006 0x1434013802987aa 0x1b8c00486ba804f 0x1a9436a86650dae) (w 0x40aa81bb004a 0xa40e98185004e 0x6c216843b0296 0xf541e6850f0a1a)))) (q (q (q (w 0x5ac51f4009878e 0x143c53682530242 0x63200dc50d11b2 0x9e00481451226) (w 0x5141298b0f0319 0x1dc00b86ee8053 0x1e3437486ed0dea 0x24bc35240178066)) (q (w 0x17b42938579069a 0x1c62015c1b30abe 0x304006401f803e 0x7c0e3802a801b) (w 0xabc006811b002e 0x3141e683d30a1a 0xf5433e80050006 0x1a443d8001078e))) (q (q (w 0xf1c0a681550006 0x16004801b028a 0x1434246822d004d 0xa411b400d800a) (w 0x160048005001a 0x121446c84cf06b9 0x36a006c2370a1a 0x30401140178182)) (q (w 0x5a00dc0210282 0xf1c00bc01b0336 0xf5400083cd018a 0x140a5806910f6) (w 0x1a00dc00d0106 0xf541e683d30a1a 0x294005828d078e 0x15043ce87dd001e))))) (q (q (q (q (w 0x201c22f807102de 0x20c24681e90036 0x143443d800d00da 0x241e383d30a1e) (w 0x1e1ea8001079a 0x2e28682310919 0x1b4436d80410d49 0xf4c32486e30daa)) (q (w 0x1292004c3cd0012 0x1c0058c6d033a 0x52c0008016800f 0xf541e380c5079a) (w 0x1c0348009000a 0x545b2400590f6 0x12dc3464005800a 0x2600886e0800f))) (q (q (w 0xf1c00180831689 0x14340cd85a68007 0x144db80c50296 0x3f43ac82d48017) (w 0x229c33e85c300da 0x2dc3a0805307ce 0xa1c0af84a9062a 0x334097823d01de)) (q (w 0x1b8400080130032 0x10b421e814b0006 0x143428783d300fa 0x542e983d5078e) (w 0x1454380050016 0x1654380048007 0x14001887b0ee9 0x26f46364003802a)))) (q (q (q (w 0x1922001c0030a1a 0x1aea002c6bb020a 0x71c02e400b8002 0x3e27386de801b) (w 0x392008ca870dbd 0x139436f40139102 0x5e0fa86de802b 0x1b7a00cc4850dbd)) (q (w 0x138c36f401b8916 0x8626d86de803f 0x1b7a011c87b0dbd 0xc36f402784aa) (w 0xa623d83328007 0x1b5a015c0211381 0xb633286bb0222 0x65c0b482070521))) (q (q (w 0x23143af8b8f001a 0x20142e18581062a 0x13ca006c2590b7a 0x23dc218840d1236) (w 0x16e42fa85bd100a 0x39433d82b8805f 0x1aec08586648063 0x2dc00940338c56)) (q (w 0x133425c82728027 0x7e400d84a5006b 0x7c201818d0292 0x2704015850d0a16) (w 0xcc009401b8d1a 0x296c332806d008a 0x12c4009c001140e 0x137436a86e30506)))))) (q (q (q (q (q (w 0x113c413850d09d2 0x457086bb031e 0x7e35284b30d1a 0x2b840c78027030d) (w 0x281a00dc01f0036 0xcc605401f8962 0x534012806d008a 0x4544883f1146)) (q (w 0x32012cae10cfa 0xd8c06886d7059e 0xa41ae86e10176 0x302c2af806d0f12) (w 0x5e400e400d836a 0x143c2248273083e 0x265200ec40b080e 0x340168033008a))) (q (q (w 0x1b4434b801d029a 0x99425886d3004a 0x2b8433e80010d76 0x662006c0c30cca) (w 0x1e64276839d079a 0x36132800d0daa 0x149c1b089b10415 0x6d4605855f00da)) (q (w 0x74012814d0d2e 0x192400284b10da6 0x51400f8665001a 0x19f400d80230002) (w 0x113c583400d95c2 0x2a3c0048030803b 0x2c0413d885500da 0x22413c8b43046a)))) (q (q (q (w 0x7436a80bd0152 0x1b4c5038665000a 0x29cc27580010d76 0x102c0ac814b0036) (w 0x34570818b089e 0x6c01184b10c92 0x2654781ca800b 0x127c12480d30439)) (q (w 0x2442a87551266 0x52c002829b04f2 0x13ac205815914e6 0x2b84006818b089e) (w 0x101a002c01b0046 0x62c0a2815d083e 0x1eca004c4570892 0x215c201840b02fe))) (q (q (w 0x3c00b8c08801b 0x1a3400d84b3001a 0xd400c400d800a 0x5140ae840716ba) (w 0x113c22b80090316 0x1a34006850f0a16 0x8c0034005800a 0x1b6425780050db2)) (q (w 0x1462f4007800a 0x1b8c141802e8013 0xd8c00886d704b2 0x1b840c9802d045a) (w 0x1b4c5038a5b04e6 0x400584b50952 0x1b7400489c11812 0x114c22686d10db6))))) (q (q (q (w 0x143c00286d908b2 0x2600386a50a16 0x199434b802d0f61 0x281c52d86e10326) (w 0x1b6425a84a90da6 0x435d81c70002 0x114425786dd1382 0x2433e818f13a6)) (q (w 0x1b64287850b000e 0x12d43694001800a 0xe00286d90006 0x2a003c0010a22) (w 0x2d8c34680130506 0x5437186d5096a 0x1b6435280070042 0x1442003c003000a))) (q (w 0x40018007001e 0x286d9095e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h67 h69 h73 h85 h95 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1948666 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1290 18),Z2627,Z3896⟩,⟨Z544,Z1503,Z2922,Z4025⟩,⟨Z778,(R (R Z2005 u99 99) u101 101),(R Z3224 u128 128),Z4121⟩,⟨(R u85 Z1053 85),Z2268,Z3619,(R u85 Z1053 85)⟩⟩,⟨⟨Z287,(R u59 Z1345 59),Z2700,Z3917⟩,⟨Z618,Z1535,(R (R Z3015 u106 106) u114 114),Z4049⟩,⟨Z797,Z2029,Z3328,Z4153⟩,⟨(R u82 Z1113 82),Z2330,Z3697,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1413,(R (R Z2802 u102 102) u114 114),Z3940⟩,⟨(R (R Z670 u69 69) u73 73),Z1644,(R u59 Z3074 59),Z4069⟩,⟨Z828,(R u34 Z2128 34),Z3462,Z828⟩,⟨Z1187,(R (R Z2380 u102 102) u106 106),Z3763,Z1187⟩⟩,⟨⟨Z459,Z1439,(R (R Z2881 u55 55) u64 64),Z3965⟩,⟨Z735,(R u34 Z1813 34),(R u127 Z3154 127),(R u97 Z4100 97)⟩,⟨Z970,(R (R (R Z2222 u99 99) u105 105) u123 123),Z3543,Z970⟩,⟨Z1226,(R Z2457 u47 47),Z3848,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),(R (R Z2645 u99 99) u123 123),Z3902⟩,⟨(R (R Z560 u67 67) u73 73),Z1513,(R (R Z2961 u105 105) u123 123),Z4034⟩,⟨Z782,(R Z2009 u99 99),(R Z3229 u128 128),Z4127⟩,⟨(R u85 (R Z1071 u81 81) 85),Z2276,Z3635,(R u85 (R Z1071 u81 81) 85)⟩⟩,⟨⟨Z308,(R u59 Z1361 59),(R u85 Z2730 85),Z3925⟩,⟨Z622,Z1540,(R u63 (R u59 Z3023 59) 63),Z4054⟩,⟨Z809,Z2046,Z3339,Z4157⟩,⟨(R u82 Z1121 82),Z2336,Z3729,(R u82 Z1121 82)⟩⟩,⟨⟨Z385,Z1424,(R u127 Z2837 127),(R u97 Z3948 97)⟩,⟨Z694,(R (R Z1655 u95 95) u128 128),(R u59 Z3081 59),Z4075⟩,⟨(R u82 Z910 82),(R u59 Z2173 59),Z3488,(R u82 Z910 82)⟩,⟨Z1192,(R u127 Z2416 127),Z3801,Z1192⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z1469 u21 21) u31 31) u61 61),Z2897,Z3970⟩,⟨(R (R Z749 u31 31) u47 47),Z1868,(R u127 Z3164 127),Z4105⟩,⟨(R u18 Z985 18),Z2229,Z3586,(R u18 Z985 18)⟩,⟨Z1235,(R Z2461 u64 64),Z3856,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u82 Z1322 82),Z2678,Z3907⟩,⟨Z597,Z1525,Z2966,Z4039⟩,⟨Z787,Z2016,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4131⟩,⟨Z1076,(R (R Z2302 u47 47) u61 61),Z3649,Z1076⟩⟩,⟨⟨Z317,Z1381,Z2755,Z3930⟩,⟨Z631,Z1551,(R u63 (R u59 Z3030 59) 63),Z4060⟩,⟨Z815,(R (R Z2063 u100 100) u102 102),Z3397,Z4161⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),Z2343,Z3741,(R (R (R Z1153 u21 21) u31 31) u55 55)⟩⟩,⟨⟨Z399,Z1428,(R u127 Z2846 127),Z3952⟩,⟨Z701,(R u34 Z1723 34),Z3117,(R u97 Z4080 97)⟩,⟨Z935,(R u59 Z2186 59),Z3495,Z935⟩,⟨Z1213,(R u127 Z2424 127),Z3816,Z1213⟩⟩,⟨⟨Z517,(R u85 Z1478 85),(R Z2906 u128 128),Z3976⟩,⟨Z755,(R u34 Z1910 34),(R (R Z3198 u61 61) u64 64),Z4111⟩,⟨(R u82 Z1000 82),Z2236,Z3595,(R u82 Z1000 82)⟩,⟨Z1262,Z2474,Z3868,Z1262⟩⟩⟩,⟨⟨⟨Z249,(R u82 Z1331 82),(R (R Z2694 u100 100) u114 114),Z3913⟩,⟨Z612,Z1530,Z2992,Z4045⟩,⟨Z792,Z2021,Z3321,Z4137⟩,⟨(R u85 (R u82 Z1103 82) 85),(R Z2326 u101 101),Z3684,(R u85 (R u82 Z1103 82) 85)⟩⟩,⟨⟨Z346,(R (R Z1393 u95 95) u123 123),Z2781,Z3936⟩,⟨Z654,(R (R Z1629 u31 31) u64 64),(R u63 (R u59 Z3037 59) 63),Z4064⟩,⟨Z822,(R Z2088 u33 33),Z3452,Z4165⟩,⟨Z1162,Z2365,Z3759,Z1162⟩⟩,⟨⟨(R u1 Z414 1),Z1433,(R u127 Z2852 127),Z3958⟩,⟨Z720,(R Z1769 u33 33),(R (R Z3122 u123 123) u128 128),(R u97 Z4092 97)⟩,⟨Z952,(R (R (R Z2217 u99 99) u105 105) u123 123),Z3536,Z952⟩,⟨Z1222,Z2430,Z3829,Z1222⟩⟩,⟨⟨Z529,(R Z1496 u95 95),(R Z2911 u128 128),Z3980⟩,⟨(R Z773 u95 95),(R (R Z1979 u47 47) u55 55),Z3210,Z4115⟩,⟨(R u82 Z1011 82),Z2247,Z3614,(R u82 Z1011 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2594,Z3878,(R (R Z1282 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1293 18),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3897⟩,⟨Z548,Z1504,Z2945,Z4030⟩,⟨Z779,(R (R Z2006 u99 99) u101 101),(R Z3225 u128 128),Z4122⟩,⟨(R u85 Z1058 85),(R (R Z2270 u100 100) u106 106),Z3620,(R u85 Z1058 85)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1349,(R (R (R Z2722 u21 21) u55 55) u61 61),Z3918⟩,⟨Z619,Z1536,(R (R Z3016 u106 106) u114 114),Z4050⟩,⟨Z804,Z2031,Z3331,Z4154⟩,⟨(R u82 Z1115 82),Z2331,Z3703,(R u82 Z1115 82)⟩⟩,⟨⟨Z353,Z1418,(R (R Z2804 u102 102) u114 114),Z3944⟩,⟨Z671,Z1646,(R u59 Z3075 59),Z4070⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2131 34),Z3464,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1188,(R (R Z2381 u102 102) u106 106),Z3764,Z1188⟩⟩,⟨⟨Z460,Z1440,(R (R Z2883 u55 55) u64 64),Z3966⟩,⟨(R Z746 u47 47),Z1854,(R u127 Z3161 127),(R u97 Z4102 97)⟩,⟨(R u18 Z971 18),Z2223,Z3553,(R u18 Z971 18)⟩,⟨Z1227,(R (R Z2458 u47 47) u64 64),Z3849,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3903⟩,⟨Z565,Z1514,(R (R (R Z2962 u105 105) u113 113) u123 123),Z4035⟩,⟨Z783,(R (R Z2010 u99 99) u101 101),(R u127 Z3254 127),Z4128⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R (R Z2297 u47 47) u61 61),Z3637,(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩⟩,⟨⟨Z309,Z1369,(R u85 Z2735 85),(R u97 Z3927 97)⟩,⟨Z625,Z1541,(R u63 (R u59 Z3024 59) 63),Z4055⟩,⟨Z811,Z2047,Z3341,Z4158⟩,⟨Z1129,Z2338,Z3733,Z1129⟩⟩,⟨⟨Z387,Z1425,(R u127 Z2840 127),Z3949⟩,⟨Z695,(R (R Z1656 u95 95) u128 128),(R Z3097 u64 64),Z4076⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u59 Z2178 59),Z3489,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1202,(R u127 Z2418 127),Z3803,Z1202⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R Z1470 u31 31) u61 61),Z2898,Z3971⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1874 u33 33),(R u127 Z3165 127),Z4108⟩,⟨(R u82 Z997 82),Z2230,Z3589,(R u82 Z997 82)⟩,⟨Z1236,Z2465,Z3860,Z1236⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u82 Z1323 82),Z2680,Z3908⟩,⟨Z598,Z1527,Z2977,Z4040⟩,⟨Z788,Z2018,Z3317,Z4132⟩,⟨(R u18 Z1087 18),Z2306,Z3651,(R u18 Z1087 18)⟩⟩,⟨⟨Z320,(R (R Z1389 u95 95) u123 123),Z2757,Z3931⟩,⟨Z632,Z1552,(R u63 (R u59 Z3031 59) 63),Z4061⟩,⟨Z817,Z2065,Z3399,Z4162⟩,⟨(R (R Z1154 u31 31) u55 55),Z2345,Z3745,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z400,Z1429,(R u127 Z2847 127),Z3955⟩,⟨Z704,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3118 u123 123) u128 128),(R u97 Z4082 97)⟩,⟨(R Z941 u17 17),(R u59 Z2190 59),Z3496,(R Z941 u17 17)⟩,⟨Z1215,(R u127 Z2425 127),Z3823,Z1215⟩⟩,⟨⟨Z518,Z1480,(R Z2907 u128 128),Z3977⟩,⟨Z757,(R u34 Z1917 34),(R (R Z3199 u61 61) u64 64),Z4112⟩,⟨(R u82 Z1007 82),Z2240,Z3596,(R u82 Z1007 82)⟩,⟨Z1265,Z2479,Z3873,Z1265⟩⟩⟩,⟨⟨⟨Z261,(R u82 Z1332 82),(R (R Z2696 u100 100) u114 114),Z3914⟩,⟨Z614,Z1532,Z2995,Z4046⟩,⟨Z793,Z2025,Z3323,Z4138⟩,⟨(R u85 (R u82 Z1107 82) 85),(R (R Z2327 u101 101) u105 105),Z3686,(R u85 (R u82 Z1107 82) 85)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1394,Z2783,Z3937⟩,⟨Z660,(R (R Z1630 u31 31) u64 64),(R u59 Z3042 59),(R u97 Z4066 97)⟩,⟨Z823,(R u34 Z2119 34),Z3456,Z4166⟩,⟨(R Z1180 u95 95),Z2371,Z3760,(R Z1180 u95 95)⟩⟩,⟨⟨(R u1 Z417 1),Z1436,Z2855,Z3959⟩,⟨Z722,(R Z1770 u33 33),(R u127 Z3151 127),(R u97 Z4094 97)⟩,⟨Z961,(R (R Z2219 u105 105) u123 123),Z3538,Z961⟩,⟨Z1223,Z2435,Z3830,Z1223⟩⟩,⟨⟨Z530,Z1500,Z2912,Z4019⟩,⟨(R Z775 u95 95),(R (R Z1982 u47 47) u55 55),Z3220,Z4118⟩,⟨(R u82 Z1012 82),Z2255,Z3615,(R u82 Z1012 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u59 Z2602 59),Z3879,(R (R Z1285 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1297 18),(R (R Z2642 u113 113) u123 123),Z3900⟩,⟨Z557,Z1510,(R (R (R Z2959 u105 105) u113 113) u123 123),Z4032⟩,⟨Z780,(R (R Z2007 u99 99) u101 101),(R Z3226 u128 128),Z4123⟩,⟨(R u85 Z1064 85),(R (R Z2271 u100 100) u106 106),Z3632,(R u85 Z1064 85)⟩⟩,⟨⟨Z300,(R u59 Z1350 59),(R (R (R Z2724 u21 21) u55 55) u61 61),Z3919⟩,⟨Z620,Z1538,(R (R Z3017 u106 106) u114 114),(R u97 Z4052 97)⟩,⟨Z806,Z2034,Z3335,Z4155⟩,⟨(R u82 Z1119 82),Z2332,Z3716,(R u82 Z1119 82)⟩⟩,⟨⟨Z375,Z1421,(R (R Z2805 u102 102) u114 114),Z3945⟩,⟨Z679,(R Z1653 u95 95),(R u59 Z3079 59),Z4073⟩,⟨(R u82 Z906 82),(R u34 Z2137 34),Z3465,(R u82 Z906 82)⟩,⟨Z1190,(R u127 Z2411 127),Z3773,Z1190⟩⟩,⟨⟨Z471,Z1447,(R (R Z2884 u55 55) u64 64),(R u97 Z3968 97)⟩,⟨(R (R Z747 u31 31) u47 47),Z1855,(R u127 Z3162 127),Z4103⟩,⟨(R u18 Z972 18),Z2224,Z3561,(R u18 Z972 18)⟩,⟨Z1228,(R (R Z2459 u47 47) u64 64),Z3850,Z1228⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1316 82),Z2647,(R u97 Z3905 97)⟩,⟨Z569,Z1515,(R (R (R Z2964 u105 105) u113 113) u123 123),(R u97 Z4037 97)⟩,⟨Z784,Z2011,(R u127 Z3255 127),Z4129⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),(R (R Z2299 u47 47) u61 61),Z3639,(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩⟩,⟨⟨Z310,Z1370,(R (R Z2747 u101 101) u113 113),Z3928⟩,⟨Z628,Z1542,(R u63 (R u59 Z3025 59) 63),Z4056⟩,⟨Z813,Z2057,Z3372,Z4159⟩,⟨(R (R Z1150 u21 21) u31 31),Z2339,Z3735,(R (R Z1150 u21 21) u31 31)⟩⟩,⟨⟨Z389,Z1426,(R u127 Z2841 127),Z3950⟩,⟨Z698,(R (R Z1657 u95 95) u128 128),Z3111,Z4077⟩,⟨Z917,(R u59 Z2180 59),Z3491,Z917⟩,⟨Z1210,(R u127 Z2420 127),Z3809,Z1210⟩⟩,⟨⟨Z512,(R (R (R Z1471 u21 21) u31 31) u61 61),Z2901,Z3972⟩,⟨Z751,(R Z1875 u33 33),(R u127 Z3166 127),Z4109⟩,⟨(R u82 Z998 82),Z2233,Z3591,(R u82 Z998 82)⟩,⟨Z1248,Z2468,Z3861,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u82 Z1325 82),Z2682,Z3909⟩,⟨Z603,Z1528,Z2978,Z4041⟩,⟨Z789,Z2019,Z3318,Z4135⟩,⟨(R u18 Z1089 18),(R (R Z2323 u101 101) u105 105),Z3661,(R u18 Z1089 18)⟩⟩,⟨⟨Z335,(R (R Z1390 u95 95) u123 123),Z2762,Z3934⟩,⟨Z633,Z1606,(R u63 (R u59 Z3035 59) 63),Z4062⟩,⟨Z819,Z2076,Z3412,Z4163⟩,⟨(R (R (R Z1155 u21 21) u31 31) u55 55),Z2354,Z3756,(R (R (R Z1155 u21 21) u31 31) u55 55)⟩⟩,⟨⟨Z405,Z1430,(R u127 Z2849 127),Z3956⟩,⟨Z713,Z1763,(R (R Z3119 u123 123) u128 128),(R u97 Z4084 97)⟩,⟨Z948,(R Z2192 u47 47),Z3500,Z948⟩,⟨Z1216,(R u127 Z2427 127),Z3826,Z1216⟩⟩,⟨⟨Z519,(R u85 Z1482 85),(R Z2909 u128 128),Z3978⟩,⟨Z768,(R u34 Z1918 34),(R (R Z3200 u61 61) u64 64),Z4113⟩,⟨(R u82 Z1008 82),Z2241,Z3602,(R u82 Z1008 82)⟩,⟨Z1268,(R Z2485 u128 128),Z3874,Z1268⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z1337,(R (R Z2697 u100 100) u114 114),Z3915⟩,⟨Z615,Z1533,Z2998,Z4047⟩,⟨Z795,Z2026,Z3325,Z4139⟩,⟨(R u85 (R u82 Z1108 82) 85),(R (R Z2328 u101 101) u105 105),Z3688,(R u85 (R u82 Z1108 82) 85)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1401,Z2788,Z3938⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1631 u31 31) u64 64),Z3071,Z4067⟩,⟨Z825,(R u34 Z2125 34),Z3458,Z4167⟩,⟨Z1182,(R (R Z2376 u102 102) u106 106),Z3761,Z1182⟩⟩,⟨⟨(R u1 Z423 1),Z1437,Z2859,Z3960⟩,⟨Z724,(R u34 Z1801 34),(R u127 Z3152 127),(R u97 Z4096 97)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R (R Z2220 u99 99) u105 105) u123 123),Z3540,(R (R Z964 u67 67) u81 81)⟩,⟨Z1224,Z2446,Z3831,Z1224⟩⟩,⟨⟨Z531,Z1501,(R u59 Z2915 59),(R u97 Z4021 97)⟩,⟨(R Z776 u95 95),(R (R Z1983 u47 47) u55 55),Z3221,Z4119⟩,⟨Z1021,Z2256,Z3617,Z1021⟩,⟨(R (R Z1286 u73 73) u81 81),(R u59 Z2603 59),Z3881,(R (R Z1286 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1299 18),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3901⟩,⟨(R (R Z559 u67 67) u73 73),Z1512,(R (R Z2960 u113 113) u123 123),Z4033⟩,⟨Z781,(R Z2008 u101 101),(R Z3227 u128 128),Z4124⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R (R Z2275 u100 100) u106 106),Z3633,(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩⟩,⟨⟨Z307,(R u59 Z1351 59),(R (R (R Z2726 u21 21) u55 55) u61 61),Z3924⟩,⟨Z621,Z1539,(R u63 (R u59 Z3019 59) 63),Z4053⟩,⟨Z808,Z2045,Z3337,Z4156⟩,⟨(R u82 Z1120 82),Z2333,Z3726,(R u82 Z1120 82)⟩⟩,⟨⟨Z377,Z1423,(R u127 Z2834 127),Z3946⟩,⟨Z693,(R (R Z1654 u95 95) u128 128),(R u59 Z3080 59),Z4074⟩,⟨(R u82 Z907 82),Z2170,Z3467,(R u82 Z907 82)⟩,⟨Z1191,(R u127 Z2414 127),Z3774,Z1191⟩⟩,⟨⟨(R Z483 u2 2),(R (R Z1468 u21 21) u31 31),Z2892,Z3969⟩,⟨(R (R Z748 u31 31) u47 47),Z1866,(R u127 Z3163 127),Z4104⟩,⟨(R u18 Z974 18),Z2228,Z3582,(R u18 Z974 18)⟩,⟨Z1231,(R (R Z2460 u47 47) u64 64),Z3854,Z1231⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u82 Z1319 82),Z2652,Z3906⟩,⟨Z596,Z1516,Z2965,Z4038⟩,⟨Z786,Z2013,(R u127 Z3260 127),Z4130⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2300 u47 47) u61 61),Z3641,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z314,Z1375,Z2753,Z3929⟩,⟨Z630,Z1548,(R u63 (R u59 Z3029 59) 63),Z4059⟩,⟨Z814,(R (R Z2059 u100 100) u102 102),Z3375,Z4160⟩,⟨(R (R (R Z1151 u21 21) u31 31) u55 55),Z2341,Z3739,(R (R (R Z1151 u21 21) u31 31) u55 55)⟩⟩,⟨⟨Z397,Z1427,(R u127 Z2843 127),Z3951⟩,⟨Z700,(R u34 Z1719 34),Z3113,Z4078⟩,⟨Z922,(R u59 Z2184 59),Z3493,Z922⟩,⟨Z1212,(R u127 Z2422 127),Z3813,Z1212⟩⟩,⟨⟨Z513,(R (R (R Z1473 u21 21) u31 31) u61 61),Z2904,Z3975⟩,⟨Z754,(R u34 Z1906 34),Z3177,Z4110⟩,⟨(R u82 Z999 82),Z2235,Z3594,(R u82 Z999 82)⟩,⟨(R Z1259 u17 17),Z2470,Z3866,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1329 82),Z2691,Z3912⟩,⟨Z610,Z1529,(R Z2989 u50 50),Z4044⟩,⟨Z790,Z2020,Z3319,Z4136⟩,⟨(R u18 Z1094 18),(R Z2325 u105 105),Z3680,(R u18 Z1094 18)⟩⟩,⟨⟨Z336,(R (R Z1392 u95 95) u123 123),(R Z2776 u50 50),Z3935⟩,⟨Z634,Z1617,(R u63 (R u59 Z3036 59) 63),Z4063⟩,⟨Z820,Z2077,Z3424,Z4164⟩,⟨(R u85 Z1156 85),Z2358,Z3758,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1432,(R u127 Z2850 127),Z3957⟩,⟨Z719,Z1765,(R (R Z3120 u123 123) u128 128),(R u97 Z4086 97)⟩,⟨Z950,Z2203,Z3505,Z950⟩,⟨Z1217,(R u127 Z2428 127),Z3827,Z1217⟩⟩,⟨⟨Z524,(R u85 Z1490 85),(R Z2910 u128 128),Z3979⟩,⟨(R Z771 u95 95),Z1958,(R (R Z3201 u61 61) u64 64),Z4114⟩,⟨(R u82 Z1009 82),Z2242,Z3613,(R u82 Z1009 82)⟩,⟨Z1274,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3875,Z1274⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z1341,(R (R Z2699 u100 100) u114 114),Z3916⟩,⟨Z616,Z1534,Z3004,Z4048⟩,⟨Z796,Z2028,Z3327,Z4140⟩,⟨(R u85 (R u82 Z1109 82) 85),Z2329,Z3690,(R u85 (R u82 Z1109 82) 85)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1412,Z2794,Z3939⟩,⟨(R (R Z669 u69 69) u73 73),Z1643,(R u59 Z3073 59),Z4068⟩,⟨Z827,(R u34 Z2126 34),Z3460,Z827⟩,⟨Z1184,(R (R Z2377 u102 102) u106 106),Z3762,Z1184⟩⟩,⟨⟨(R u1 Z426 1),Z1438,(R (R Z2880 u55 55) u64 64),Z3964⟩,⟨Z726,(R u34 Z1810 34),(R u127 Z3153 127),(R u97 Z4098 97)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2221 u99 99) u123 123),Z3542,(R (R Z966 u67 67) u81 81)⟩,⟨Z1225,(R (R Z2456 u47 47) u64 64),Z3832,Z1225⟩⟩,⟨⟨Z536,Z1502,(R u59 Z2916 59),Z4023⟩,⟨Z777,(R (R Z1984 u47 47) u55 55),Z3222,Z4120⟩,⟨(R u85 Z1051 85),Z2259,Z3618,(R u85 Z1051 85)⟩,⟨Z1288,(R u59 Z2614 59),Z3895,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
