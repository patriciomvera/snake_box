import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136354877866086) (lf 141838208024582) (lf 141838208024582)) (lf 1417385) (lf 7315496973) (lf 139104933028021)) (node (lf 96217938911371) (lf 1360113478899384334) (lf 1522279351851835410) (lf 3244315)) (node (lf 10671546515) (lf 7852171285) (lf 139103053766861) (lf 3260781)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 1639371844329504812) (lf 102265185058846))) (node (node (lf 13356032135) (lf 819750800968704134) (lf 1504246261309030414) (lf 8121032793)) (node (lf 114908697059465) (lf 35737416622097) (lf 16443416787) (lf 3244331)) (node (lf 87971199107208) (lf 12282380454) (lf 1843297) (lf 3391869)) (node (lf 18144022470681) (lf 12953551024) (lf 1080995317645164718) (lf 105565330604086))) (node (node (lf 13624254603) (lf 32438747488267) (lf 62127843434573) (lf 2072701)) (node (lf 10403094675) (lf 132503030849681) (lf 66526963769369) (lf 3506497)) (node (lf 120407194837147) (lf 103916399648923) (lf 128108608643271) (lf 1179664)) (node (lf 35736342700049) (lf 15503843527) (lf 1085498367650955440) (lf 136351925076026))) (node (node (lf 918828891648401546) (lf 7315365933) (lf 132505178595473) (lf 2056431)) (node (lf 954862087250813074) (lf 63225878437907) (lf 1126020317460381850) (lf 3359067)) (node (lf 8043618172539944263818) (lf 35738222026781) (lf 66528037642281) (lf 136349643374616)) (node (lf 123705863938201) (lf 1663051) (lf 1126034063570518226) (lf 136353267253326)))) (node (node (node (node (lf 9799024774) (lf 2031736) (lf 9799024774) (lf 9799024774)) (lf 1368103) (lf 13758980237) (lf 1135041812513849524)) (node (lf 113810124955783) (lf 131403519221927) (lf 133605361361107) (lf 3408159)) (node (lf 12282224791) (lf 12685058197) (lf 123709890928797) (lf 3457393)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 132507057627309) (lf 123155906297886))) (node (node (lf 92919001391241) (lf 3825541159) (lf 131405666967751) (lf 16712106216)) (node (lf 114910844690577) (lf 62125695672337) (lf 16443416725) (lf 3522863)) (node (lf 50029859676187) (lf 100617260679318) (lf 123709890896033) (lf 3383707)) (node (lf 18144022437905) (lf 178126521466952) (lf 1657386792527724592) (lf 126456051843126))) (node (node (lf 11476885643) (lf 96218878664843) (lf 62127843434513) (lf 139105067245789)) (node (lf 14161207443) (lf 106114751733905) (lf 1558296054712647706) (lf 3195205)) (node (lf 120407060603019) (lf 138001260109995) (lf 128108608413863) (lf 138548129792016)) (node (lf 88521357631641) (lf 1646665) (lf 7852679219) (lf 123158187999296))) (node (node (lf 43433863553039) (lf 15906218155) (lf 132506252353737) (lf 3195139)) (node (lf 17044108140551) (lf 133602945179827) (lf 68725987057755) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 132506789404841) (lf 102265050841116)) (node (lf 106113677861009) (lf 1486237360156401674) (lf 1126033512673722546) (lf 1785946)))) (node (node (node (node (lf 9597689991) (lf 138554572243056) (lf 9597689991) (lf 9597689991)) (lf 10847144912192706764806) (lf 15906611405) (lf 991287)) (node (lf 7600770206283894702214) (lf 792729753094504590) (lf 16309182611) (lf 3522847)) (node (lf 48929945346057) (lf 1499191) (lf 139103053717661) (lf 3309941)) (node (lf 88521357615247) (lf 9298023808193998979228) (lf 131957301805228) (lf 133051511095326))) (node (node (lf 1138699) (lf 11879653543) (lf 131405532684431) (lf 2040040)) (node (lf 7674638256168252850316) (lf 106114751783085) (lf 14094483606) (lf 3506491)) (node (lf 50029859659795) (lf 35737953542169) (lf 15101198496) (lf 95667175669776)) (node (lf 53328528793617) (lf 14228750536) (lf 132507192074417) (lf 138550679928886))) (node (node (lf 1155085) (lf 95669055742090) (lf 123709085573325) (lf 139104664527037)) (node (lf 15944596496403) (lf 8855234388183685070992) (lf 121510733439131) (lf 3211591)) (node (lf 102815008776331) (lf 1126003273486450858) (lf 131407143297191) (lf 102264782405656)) (node (lf 88521357598865) (lf 7047094345) (lf 138005152948435) (lf 136352327729216))) (node (node (lf 81605370723237347941498886) (lf 12684992653) (lf 8265082710607389065360) (lf 3350935)) (node (lf 10268893331) (lf 133602945163411) (lf 68725987057741) (lf 3490145)) (node (lf 103914654638221) (lf 106115557187765) (lf 136905372803241) (lf 123155772080156)) (node (lf 7084274890716363292816) (lf 120410416439435) (lf 68727597867061) (lf 126458870415456)))) (node (node (node (lf 11208351879) (lf 127005875314855) (lf 1695823) (lf 1684412238985478198)) (node (lf 1187857) (lf 1071952929991475342) (lf 7852466261) (lf 3326245)) (node (lf 720660063086346376) (lf 3691405351) (lf 9298167940976811344028) (lf 3449251)) (node (lf 87971601793166) (lf 1441187618913386528) (lf 16175194287) (lf 123156980039726))) (node (node (lf 5033517067) (lf 15637815465) (lf 1071971074416623758) (lf 16846315739)) (node (lf 1812127763) (lf 97318524493969) (lf 14094483606) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 1892455) (lf 113259361976336)) (node (lf 53328528777241) (lf 13893181639) (lf 132506789224625) (lf 123157785346106))) (node (node (lf 95118293049483) (lf 4094009387) (lf 132505178595529) (lf 1139548161054703804)) (node (lf 117108525670547) (lf 1466419) (lf 990912328639266970) (lf 3457359)) (node (lf 120409073868939) (lf 1126002723126591642) (lf 1071984270166769830) (lf 123155503644696)) (node (lf 123705863954577) (lf 13490512009) (lf 138005018599635) (lf 126457662455886))) (node (node (lf 87420906365063) (lf 1433647) (lf 8855446076609772716176) (lf 3162383)) (node (lf 100615582834823) (lf 1089973376486105234) (lf 139103322218715) (lf 3309929)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 1117024664621220008) (lf 133051376877596)) (node (lf 8265006124671490523280) (lf 7315497035) (lf 136905641320629) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 138553901154406) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 14027432139) (lf 136905641074869)) (node (lf 113810124955787) (lf 1360112928808026126) (lf 14698586323) (lf 3391773)) (node (lf 12282159251) (lf 12685058227) (lf 121510733389981) (lf 3309933)) (node (lf 1302559) (lf 106115557138589) (lf 1639378441399271468) (lf 105563719991326))) (node (node (lf 84122371432583) (lf 1035923583082487942) (lf 1504245711217672206) (lf 8121032761)) (node (lf 97317584773263) (lf 62126769446959) (lf 14295916693) (lf 3359023)) (node (lf 87971199090824) (lf 12282380438) (lf 1585320401323098144) (lf 3416479)) (node (lf 18144022470673) (lf 12953551008) (lf 1974385) (lf 113261912113206))) (node (node (lf 10403045515) (lf 1342097980676988938) (lf 53331750412361) (lf 1711436585663037532)) (node (lf 12013707411) (lf 106114751766673) (lf 1794139) (lf 3522881)) (node (lf 102814874558611) (lf 138001394393267) (lf 128108608643239) (lf 131951059927056)) (node (lf 53328528744465) (lf 13893165191) (lf 1085497268139327664) (lf 138550948364346))) (node (node (lf 1171471) (lf 11879686315) (lf 132506252353741) (lf 2048238)) (node (lf 954862087519248530) (lf 11289920813158069854226) (lf 1810525) (lf 3391835)) (node (lf 8043618171440365453450) (lf 68723839311931) (lf 13282196222757367775272) (lf 138548666662936)) (node (lf 106113677893777) (lf 50033081294923) (lf 1126034063570518194) (lf 138552290541646)))) (node (node (node (node (lf 1543626759) (lf 2064508) (lf 1543626759) (lf 1543626759)) (lf 30239724216359) (lf 14832771277) (lf 1135043461982617780)) (node (lf 113811198697607) (lf 96218744414351) (lf 133604958691475) (lf 3440927)) (node (lf 12282159239) (lf 16443220149) (lf 139103322218701) (lf 3482023)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 139104127393965) (lf 126454441230366))) (node (node (lf 110511187435657) (lf 7046766631) (lf 114912858267791) (lf 16712106216)) (node (lf 6493974569610265067656) (lf 62126769446953) (lf 1098999269653364884) (lf 3277107)) (node (lf 50029725442067) (lf 35737953558553) (lf 15101296848) (lf 83572547584016)) (node (lf 35736342749209) (lf 1679561) (lf 1657386792259289136) (lf 1490998))) (node (node (lf 13624369291) (lf 102815948431499) (lf 62128917192781) (lf 139105067245757)) (node (lf 12013756563) (lf 132504104607913) (lf 1558296054712582170) (lf 3227973)) (node (lf 120409073885339) (lf 138001260109979) (lf 131407143526599) (lf 85772107743256)) (node (lf 88521357631633) (lf 5973286983) (lf 64329148424243) (lf 126456722931776))) (node (node (lf 43432789794827) (lf 12685025453) (lf 123709085524113) (lf 3227907)) (node (lf 30238650343447) (lf 133603213615283) (lf 53332555816989) (lf 3375457)) (node (lf 103914654638235) (lf 68723839311917) (lf 136904835915977) (lf 105563585773596)) (node (lf 123705863905425) (lf 120410416455883) (lf 2007157) (lf 131956025983066)))) (node (node (node (node (lf 10134560903) (lf 136355683172466) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 14832738445) (lf 942183)) (node (lf 7600842263877932630150) (lf 1071953480082866342) (lf 133605361344659) (lf 3178789)) (node (lf 48932092846103) (lf 3825655859) (lf 139103053652125) (lf 3211639)) (node (lf 88521357582479) (lf 1581121) (lf 138554371571884) (lf 136350046027806))) (node (node (lf 1006739467) (lf 11342766217) (lf 1071971074416656582) (lf 16980599027)) (node (lf 7674638256168252850312) (lf 97318524526737) (lf 1720470) (lf 3522875)) (node (lf 32437673615371) (lf 35737953443865) (lf 123709823778976) (lf 100065222246416)) (node (lf 53330676293663) (lf 1630279) (lf 132507057856721) (lf 105565599039546))) (node (node (lf 86321394720907) (lf 102266125508746) (lf 132505178595533) (lf 139104664395965)) (node (lf 29138736029715) (lf 8855301943827497320592) (lf 138003407855819) (lf 3162443)) (node (lf 120407194820747) (lf 1126003273486450842) (lf 1071984270166999238) (lf 105563317338136)) (node (lf 106113677910169) (lf 7047159881) (lf 138005152948403) (lf 138551351017536))) (node (node (lf 87420906365067) (lf 15906349229) (lf 8855378520966094717072) (lf 3482023)) (node (lf 87421443301511) (lf 133603213598867) (lf 68725987057693) (lf 3514795)) (node (lf 121508719763613) (lf 106115557187757) (lf 136904835670185) (lf 126454307012636)) (node (lf 8264866511433774596240) (lf 119860593524939) (lf 13724918087124272185396) (lf 1835104)))) (node (node (node (lf 13355835527) (lf 100617059360903) (lf 44535523139599) (lf 2039929)) (node (lf 82209907429036952849072140) (lf 1450033) (lf 5973385237) (lf 3162407)) (node (lf 720660063086346376) (lf 3691405335) (lf 9298167940976811278492) (lf 3187075)) (node (lf 87971601760398) (lf 1441187618644951072) (lf 16040911055) (lf 1425454))) (node (node (lf 9597722763) (lf 15637749897) (lf 1071970524325265550) (lf 16846315707)) (node (lf 5570453523) (lf 132503030849705) (lf 53332287332377) (lf 3375425)) (node (lf 87421711769747) (lf 1414163272303001626) (lf 7047274535) (lf 119856431841296)) (node (lf 35736342732817) (lf 127007486189767) (lf 1085498367919587536) (lf 126456320278586))) (node (node (lf 112710479093899) (lf 7315234859) (lf 114912858284177) (lf 1139548161054572732)) (node (lf 117108525703317) (lf 32439284441139) (lf 1126020867820241050) (lf 3490127)) (node (lf 6862900449933387776138) (lf 1548349) (lf 1071983720075411622) (lf 126454038577176)) (node (lf 123708011454623) (lf 15638077641) (lf 138005018599603) (lf 1687630))) (node (node (lf 113809185431687) (lf 26941189349391) (lf 1728595) (lf 3457297)) (node (lf 10268893319) (lf 4094107701) (lf 123709890977949) (lf 3342697)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 1941613) (lf 136349911810076)) (node (lf 368681) (lf 7315529805) (lf 139104664576213) (lf 1884262))))) (node (node (node (node (node (lf 1204359) (lf 1966192) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 14832738507) (lf 1135043461982863540)) (node (lf 113811198697611) (lf 97318524510375) (lf 16309199059) (lf 3490077)) (node (lf 100615985488007) (lf 12148170901) (lf 139103053766813) (lf 3285391)) (node (lf 10551681742394114621454) (lf 139101174472885) (lf 139104396091597) (lf 113260301500446))) (node (node (lf 92919001325703) (lf 1035927981128999046) (lf 114912858300615) (lf 8120901689)) (node (lf 114909770817679) (lf 62125695688721) (lf 16443482325) (lf 3457327)) (node (lf 1269787) (lf 100617260679318) (lf 1585320401323032608) (lf 3506557)) (node (lf 35736342749213) (lf 106115489988768) (lf 1657386792527921232) (lf 119858981978166))) (node (node (lf 11476787339) (lf 1342104577746755594) (lf 62128917192783) (lf 1711436585662906428)) (node (lf 10403111059) (lf 132504104607917) (lf 51133398212635) (lf 3547567)) (node (lf 120407060603027) (lf 138001394393259) (lf 131407277777095) (lf 133050571571216)) (node (lf 53330676293657) (lf 15503777927) (lf 1990771) (lf 113262583201856))) (node (node (lf 25840603766799) (lf 12684992683) (lf 123709085556881) (lf 3162371)) (node (lf 1237015) (lf 102816619602099) (lf 53332555817045) (lf 3490139)) (node (lf 8043618172539877081226) (lf 68723570860077) (lf 136905372803303) (lf 86871887822876)) (node (lf 123705863938193) (lf 50033081278475) (lf 1126034063570387122) (lf 123159932829786)))) (node (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 30239724199943) (lf 15906513101) (lf 991347)) (node (lf 113811198828687) (lf 131403384971431) (lf 16309248211) (lf 3473695)) (node (lf 6715326495144419672198) (lf 16443154581) (lf 123709890863261) (lf 3506545)) (node (lf 1288046537603203086) (lf 9298023808194401697964) (lf 138554573168844) (lf 1294366))) (node (node (lf 900812294115631238) (lf 3825606697) (lf 131405666967695) (lf 2040052)) (node (lf 7674566190327676371080) (lf 62125695639569) (lf 14161600663) (lf 3359035)) (node (lf 50031738724379) (lf 66524816023607) (lf 15101296800) (lf 85771570872336)) (node (lf 53328528793625) (lf 1745097) (lf 132507192107185) (lf 131953610063926))) (node (node (lf 13624500363) (lf 102816082649227) (lf 62128917192777) (lf 139105067180253)) (node (lf 14161240211) (lf 132503030800529) (lf 1558295504352788506) (lf 3293509)) (node (lf 102815008776339) (lf 138001260044443) (lf 131407143526567) (lf 86871619387416)) (node (lf 106113677910173) (lf 7047028807) (lf 7718199347) (lf 1572928))) (node (node (lf 43432789794823) (lf 11879686285) (lf 132505178546321) (lf 3285391)) (node (lf 87421443301523) (lf 102816619585683) (lf 68725718605853) (lf 3408225)) (node (lf 121506840682651) (lf 68723839311901) (lf 136904835915945) (lf 113260167282716)) (node (lf 123708011454617) (lf 113813212455051) (lf 68727597867123) (lf 136354072559706)))) (node (node (node (node (lf 11208302727) (lf 138554706460786) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 15906480269) (lf 942135)) (node (lf 7600842271574581174410) (lf 1071953480082866318) (lf 1089990970819895442) (lf 3227941)) (node (lf 88520954929301) (lf 3825655847) (lf 9298167940976811344076) (lf 3252619)) (node (lf 720663361889681550) (lf 1441187618913452080) (lf 16175194343) (lf 138549069316126))) (node (node (lf 5033287691) (lf 15637749927) (lf 936862535504150670) (lf 16980599003)) (node (lf 7674638256168252833928) (lf 132503030849709) (lf 14094483606) (lf 3277117)) (node (lf 50029859659787) (lf 66524816023593) (lf 1884387) (lf 102264245534736)) (node (lf 18143888220177) (lf 56630151012359) (lf 132507057856689) (lf 113262180548666))) (node (node (lf 95117487743115) (lf 1417261) (lf 114912858316945) (lf 139104127525053)) (node (lf 86321931657363) (lf 8855301943827497287824) (lf 138003407855771) (lf 3195211)) (node (lf 120409073901723) (lf 1126003273486385306) (lf 1071984270166999206) (lf 113259898847256)) (node (lf 123705863954585) (lf 14027399367) (lf 134706483716307) (lf 119860592590926))) (node (node (lf 96216999387275) (lf 15906218125) (lf 8855446076609906966672) (lf 3514795)) (node (lf 100615985504407) (lf 837769598330101906) (lf 123709890978005) (lf 3539297)) (node (lf 121506572181645) (lf 106115557187741) (lf 1080992019110232232) (lf 1277980)) (node (lf 8265006124671624773784) (lf 113263389532298) (lf 139104933028083) (lf 131956428636256)))) (node (node (node (lf 11208417415) (lf 127005875364007) (lf 1504246261309063238) (lf 8121131097)) (node (lf 82209907429036952849072136) (lf 35737416622125) (lf 7852433429) (lf 3211559)) (node (lf 87971199107220) (lf 3691307031) (lf 9298154428528259072156) (lf 3219847)) (node (lf 87421510402190) (lf 106115557105825) (lf 16040911023) (lf 131953073193006))) (node (node (lf 10403029131) (lf 1400875) (lf 1712209) (lf 16846119099)) (node (lf 82814444134824463330082835) (lf 106114751783057) (lf 66526963769417) (lf 3408193)) (node (lf 87421711769739) (lf 1414163272302936090) (lf 6912794663) (lf 123154966773776)) (node (lf 53328528777233) (lf 15503794375) (lf 1085498367919587504) (lf 1523770))) (node (node (lf 95118293082253) (lf 3288702989) (lf 132506252353743) (lf 1139548160517701820)) (node (lf 117110136348821) (lf 32439150206995) (lf 1126020867820175514) (lf 3539279)) (node (lf 8043492070650799079562) (lf 35738222026805) (lf 1908841) (lf 1245208)) (node (lf 88521223381137) (lf 14027399305) (lf 138005018468531) (lf 131955220676686))) (node (node (lf 96217938927759) (lf 1360113478899417126) (lf 63228026200147) (lf 3522833)) (node (lf 12282175639) (lf 3825639445) (lf 139103053766869) (lf 3178861)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 68727060930637) (lf 138548935098396)) (node (lf 434221) (lf 5436448781) (lf 139104664576181) (lf 131956831289446))))) (node (node (node (node (node (lf 1204363) (lf 1982578) (lf 1204363) (lf 1204363)) (lf 12081004712) (lf 15906480331) (lf 1117027414004367540)) (node (lf 96217938911367) (lf 97318524477583) (lf 14295916691) (lf 3359007)) (node (lf 10671546503) (lf 16443154611) (lf 139103322218709) (lf 3375473)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 139104396091565) (lf 119857371365406))) (node (node (lf 110511187370119) (lf 1035927981531652230) (lf 114912858300559) (lf 66527500640313)) (node (lf 97317584773261) (lf 62126769446957) (lf 14832803989) (lf 3506479)) (node (lf 32437673631771) (lf 12282282134) (lf 1585320401054597152) (lf 3539325)) (node (lf 53328528793629) (lf 12953452704) (lf 1657386792527921200) (lf 123157516910646))) (node (node (lf 13624270987) (lf 102816082665643) (lf 53331750412305) (lf 1711436585126035516)) (node (lf 12013723795) (lf 132503030833297) (lf 1558296054712647754) (lf 3178821)) (node (lf 102814874558603) (lf 102816351084699) (lf 131407277777063) (lf 136349106503696)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 7852679251) (lf 119859653066816))) (node (node (lf 43432789811215) (lf 11611234445) (lf 132505178579089) (lf 3187075)) (node (lf 17044108140563) (lf 100617462112403) (lf 53332555817037) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 132506789404873) (lf 100066027552796)) (node (lf 123708011454621) (lf 1486230763086635018) (lf 1099011914909499570) (lf 126458467762266)))) (node (node (node (node (lf 4765048839) (lf 136355548954736) (lf 4765048839) (lf 4765048839)) (lf 56628540203047) (lf 14027432077) (lf 991335)) (node (lf 6420178585566483398790) (lf 131403384938639) (lf 14698569875) (lf 3490079)) (node (lf 1253401) (lf 1098981675319574676) (lf 139103322218653) (lf 3539313)) (node (lf 88521357615255) (lf 9298010295745849426076) (lf 138554573168812) (lf 131951999451166))) (node (node (lf 900812294652502150) (lf 7046897705) (lf 131405532717255) (lf 16712106216)) (node (lf 7674638247921714299016) (lf 62126769446929) (lf 1720518) (lf 3391803)) (node (lf 32437673615379) (lf 66524279136281) (lf 123709823778976) (lf 86871082516496)) (node (lf 35736342749201) (lf 1745101) (lf 132507192074449) (lf 136351656640566))) (node (node (lf 7453250302387237781643) (lf 102266259734699) (lf 62128917192721) (lf 139104664527069)) (node (lf 14161436819) (lf 132504104607889) (lf 121510733439179) (lf 3342661)) (node (lf 120407194820755) (lf 846779546229620890) (lf 127008828350631) (lf 100065759117336)) (node (lf 123705863954589) (lf 5973352521) (lf 138005152948451) (lf 131954281152576))) (node (node (lf 43433863667727) (lf 15906250925) (lf 132506252353681) (lf 3326211)) (node (lf 100615582834835) (lf 133603213631667) (lf 68725987057749) (lf 3473761)) (node (lf 121508719730843) (lf 95509714816837451367415836) (lf 136905372803273) (lf 119857237147676)) (node (lf 123708011454609) (lf 120410282221707) (lf 68727597867093) (lf 138553095848026)))) (node (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 8707854109071898132620) (lf 843831)) (node (lf 7600842271574581174406) (lf 1071953480082833550) (lf 7852433491) (lf 3260709)) (node (lf 84122774184073) (lf 3825655831) (lf 8265136760400524181660) (lf 3342711)) (node (lf 87971601793174) (lf 1441187618913452064) (lf 16175194319) (lf 105564793733166))) (node (node (lf 2885902347) (lf 11879653513) (lf 1071971074416656526) (lf 16980598971)) (node (lf 1543675923) (lf 106114751783081) (lf 1622166) (lf 3326269)) (node (lf 50031738740763) (lf 66524816023577) (lf 1982691) (lf 105562780467216)) (node (lf 35736342732825) (lf 1468229558448218118) (lf 132507057660081) (lf 119859250413626))) (node (node (lf 112709673787531) (lf 3288703019) (lf 123709085573321) (lf 1139548161054703836)) (node (lf 117108257235091) (lf 8855301943827363070096) (lf 1126020867820241098) (lf 3359055)) (node (lf 120409073868947) (lf 9224218816401005428890) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 106113677910161) (lf 15638012103) (lf 134706483585203) (lf 123159127523406))) (node (node (lf 113809185431691) (lf 8707709976289488486540) (lf 8855446076609906933904) (lf 3547567)) (node (lf 10671562903) (lf 1089971177462849682) (lf 123709890977997) (lf 3211625)) (node (lf 121508719730837) (lf 139101174472891) (lf 1117020816129196200) (lf 131951865233436)) (node (lf 8265006124671624741008) (lf 119860459298954) (lf 136905641320661) (lf 136354475212896)))) (node (node (node (lf 13355901063) (lf 127005875298439) (lf 1504246261309063182) (lf 8121131065)) (node (lf 97316511015049) (lf 35737416622121) (lf 14832804051) (lf 3162411)) (node (lf 84122707067016) (lf 100617327796375) (lf 9298167940976408625308) (lf 3375485)) (node (lf 1318945) (lf 106115489988768) (lf 16040714415) (lf 102266795671606))) (node (node (lf 11476770955) (lf 32438747504683) (lf 53331750412365) (lf 1135045111048782010)) (node (lf 10134659219) (lf 132504104607919) (lf 53332287234073) (lf 3473729)) (node (lf 102815008792731) (lf 103916399648939) (lf 131407277777123) (lf 126453501706256)) (node (lf 53330676293661) (lf 13490512007) (lf 1085498367919390896) (lf 131953878499386))) (node (node (lf 918820095555379338) (lf 4094009357) (lf 123709085573265) (lf 1139544861982818492)) (node (lf 810733705035423890) (lf 32439284424723) (lf 9224362949183415074970) (lf 3277139)) (node (lf 8043618172539944263826) (lf 35738222026797) (lf 66528037642343) (lf 131951596797976)) (node (lf 106113677893785) (lf 15638012041) (lf 133605898215603) (lf 133054732320846))) (node (node (lf 113811198713999) (lf 1360113478899417102) (lf 63228026183699) (lf 3424531)) (node (lf 100615985488019) (lf 7852204085) (lf 121510733455517) (lf 3244397)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 68727060930605) (lf 100066161770526)) (node (lf 160532187676712) (lf 7315628109) (lf 139104933028053) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6639e82a50f31 0x1e5e15282af0f2d 0x1e5c39882a30e6d 0x10ec1ea84368e63) (w 0x206639486868f2f 0x20760c3881b8d76 0x1aea40fc4c10eb5 0x206c1cc48218e52)) (q (w 0x1fd4260875e9047 0x19dc3614825901e 0x200440f87f08d87 0xe6c33a86c0903f) (w 0x4dc3dc48278d1e 0x20ae39486a29053 0x1baa416c1b30a4d 0x20c60c5882f9032))) (q (q (w 0x1cfa356c7290d59 0x1cba419c7fd089e 0x1a8a41ac78f089e 0xf6c2bc46a39042) (w 0x20e611a8578906f 0x2241dc0170871 0x1ca4383483d808e 0x115422d83b0907f)) (q (w 0x210e1f683b09083 0x1a42422c04b0011 0x1c5437f48478cee 0x1b2e1d485830d96) (w 0xe6a424c21b064d 0x13ac3bb484b8546 0x1c2c346484d8fd6 0x70c293484f8d4a)))) (q (q (q (w 0x4dc0c44851889e 0x1ea242ac1b310a7 0x200242bc60f0c22 0x200642b87af0c2e) (w 0x21660d981af0e79 0xe6c29386270b55 0x189e35d86eb0e0e 0x66a42dc2f30011)) (q (w 0x4240ce485d83b2 0xf5c2a4857690bf 0x218e1b1839490c3 0x12da432c3d5096d) (w 0x21a633188678aa2 0x1aea435c84f0311 0x76c0cd486d8d5a 0x19b434b81fe90df))) (q (q (w 0x1a5e10e85548cdb 0x21c6333869f0485 0x21ce1cc881b0315 0xbb443ac24d0011) (w 0x1bb243bc35306aa 0x66a43cc7210e46 0x1bcc378487b81ee 0x149443fc6c110fb)) (q (w 0x1b6638586d89103 0x14c2441c2cb074d 0x1bcc36d488588d2 0x22261c28206910f) (w 0x1af2445c82f0a49 0x22446c7210e46 0x22447c1450292 0x1b82448c143028e))))) (q (q (q (q (w 0x225637588938e52 0x1aba44bc6750d61 0x226634486af8e46 0x1eda44bc8970dc9) (w 0x1c7a447c891111e 0x22041cc489b9126 0x7fc4388692913b 0x227e135838e90e3)) (q (w 0x1b3a450c3a3074e 0x228e34c83a90ce2 0x142c28384570761 0x10ca452c52d0a62) (w 0x123c00448a78782 0x142c28383b09153 0xafc10e82929157 0x199c36983e6915b))) (q (q (w 0x12ba1f3c3a90d8e 0x19cc35248af891a 0x1afc459c2811163 0x22de0418008916b) (w 0x57e0b0800702bd 0x220b0c4510761 0x22ee0a788b982a6 0x1a1a45ec2d90675)) (q (w 0x19dc3874687907e 0x18443d1483f8b56 0x19dc35448bf8fc2 0xe2415883a49183) (w 0x140628083b09187 0x1a3a390c7230e41 0x8d4103468f8cea 0x231e0418198918b)))) (q (q (q (w 0xac410348c982a2 0x233604682949197 0x1e4a467c6c70751 0x1a62468c77f0c22) (w 0x1b3c338c1ff0ce2 0x2217ec3a905fa 0x66234cc151029a 0x3b40cb48d38102)) (q (w 0x18b246ac14d01db 0xadc46548d78bea 0xe8413183509197 0x17e446248d986e6) (w 0x81a462c62d0c62 0x1141ac48db86e2 0xd3c31d82f691bb 0x21fc1cc48df86aa))) (q (q (w 0x238e20283f491c3 0x544472c0810339 0x23a6046819c91cf 0x23ae3d086110fa1) (w 0x23b63d386110fed 0x23be33a86f10a4a 0xe82478c59f0cc5 0xfc400448f3857e)) (q (w 0x23de2fa85e291eb 0x198a47cc2ed0011 0x22d41cc48fb8c6a 0x23fe0a7819691fb) (w 0x1b5a480c0c911e9 0x1ca637586d78e52 0x10e2481c7230dc5 0x17d431449058782)))))) (q (q (q (q (q (w 0x24262108784920f 0x1084485c6d90d19 0x243e1098206921b 0x244610a85690ab1) (w 0xe24489c2c50749 0x218611a8860922b 0xc24253817701c5 0x1b6c0c5890882ef)) (q (w 0x1a9c33986750d1a 0x11c04746758d4a 0xc82352c4390866 0x2fc0bb46db8606) (w 0x13dc0af804e9213 0x1b6c4654917880a 0xfc426b4919843a 0x247610e82989237))) (q (q (w 0x247e1b183610ef9 0x24863dd83610ee5 0x38a491c8270315 0x4a43f24925860a) (w 0x93414a49278ee2 0x213c0c54929810a 0x121c259492b8502 0x16f41ed8576890f)) (q (w 0x174c17c492d8b7e 0xadc14b492f860e 0x49c3b949318426 0xd42499c7bb0f16) (w 0xc8a49ac37105ca 0x19cc384493785da 0x1fe427687e49273 0xebc23c493b8ee2)))) (q (q (q (w 0x22d41cd493d875a 0x24fe20183f6916b 0x17042de840d0b25 0x250e2bb85c09283) (w 0x24b42c983ab081a 0x251e0e48196928b 0x238c270494981ee 0x22341cb48e389b6)) (q (w 0x253624183b09297 0x41c4a7c1010011 0x31408388b892a3 0x254e35d83969173) (w 0xd4c1ac826504a1 0x255e38d866492ab 0x25660ff80010d26 0xe624adc08d0f35))) (q (q (w 0x24aec27f0d46 0x22332c6670cca 0x10e2333c10501fe 0x98c129495f803e) (w 0x1d824b0c299052e 0xe823b0c32b065a 0x25961658963871e 0xec24b3c2010406)) (q (w 0x19dc359496988b2 0x1ace356871e8cef 0x1afa4b5c0890335 0x8f414c46738ce6) (w 0x19ce339870892db 0x135c280c4fd0a01 0x99413582948e13 0x25c6118829492df))))) (q (q (q (q (w 0x197432b830b0c0d 0x25d614a879a92e7 0x19722dbc5b70b21 0x1c6c3694977894a) (w 0x25e60ed81968da7 0x224bdc45d0a55 0xa843a1497d810e 0x9e4151879d8f3a)) (q (w 0x1e76398879c92ff 0x89a197c32f0fa1 0x12da4c0c59f0b36 0x123427049838772) (w 0xbe419149858c72 0x166c1e0843a930f 0x229e2cd88a69313 0xec24c5c3b90761))) (q (q (w 0xee4219498d89ee 0x26464b88224931f 0xb5a4c9c3eb0761 0x8e42bb4995840a) (w 0x12e24cbc5bb0b7e 0xb6419449998786 0x135626a819c9337 0x224cec49f0761)) (q (w 0x13d44c6499f808a 0x196c1398590931b 0x80416949a18cae 0x8e431842d385aa) (w 0x58622b816085ab 0x268e2cf808d0875 0x26962cb845d0865 0x2672354c83f0d51)))) (q (q (q (w 0x12ba41fc45708a2 0x1b1a4d3c5310852 0x1b1e1d4800112ae 0xbd44abc3030745) (w 0x26ae2ce85349353 0xb6e16d82df12b1 0x194c16fc30b0c15 0x26be4d585e2935b)) (q (w 0x12cc4d8c49f0a59 0x26d623483b09367 0xca24dbc0730331 0x102c29649b985de) (w 0x31443749bb8a62 0x5c004486f8332 0x26fe1778358937b 0x19844e0c37306a9))) (q (q (w 0x228e45181fe9387 0x27161d3826b0745 0x18a24e3c5950a69 0x7640cc49c98ae6) (w 0x238429149cb80e6 0x14641d7851a91c3 0x146e22785268a33 0x1c324e6c04b0875)) (q (w 0x1234259470d8de6 0x274625285e0939f 0x23524e9c48909b6 0x104c05748d583aa) (w 0xaf414a49d58816 0x2766417852293af 0x101426d49db830e 0xbbc2f449dd89c2))))))) (q (q (q (q (q (q (w 0xb9c19149df8c76 0x278e391868893c3 0xf961f183e50d8d 0x27961ed83d50ab1) (w 0x136c26b804b07e9 0x279e1b6839687eb 0x14ac29681e508e5 0x164a4f4c3af075a)) (q (w 0xb2c2de49eb8822 0x27be2b285c093db 0xe8a4f8c137030d 0x278c37149f383be) (w 0x4dc26589f10dc7 0x26d623189b493c7 0x17042dd826f13d5 0x27de124820693eb))) (q (q (w 0x27e6183830b06a1 0x61a4fdc82f0a4d 0x18ec33149fd824e 0x1cac0d1874a93ff) (w 0x280e31986569403 0x2d40588011005d 0x281e1e084b8940b 0xa62504c4e90995)) (q (w 0x282e2cf897192e2 0x283621c80190d49 0x283e0258043086d 0x284626488950a45) (w 0x178a378c70d0de1 0x27ec0c3470d85de 0x169622285a493f7 0x284e10c85690aa9)))) (q (q (q (w 0x148a50ac4430a4d 0xb241d34a178982 0x286e11882229433 0x27ca50ec38b0745) (w 0x1b3c1d44a1f86ea 0x288644686468d9f 0x288e257801f0965 0x12ba512c3670675)) (q (w 0x28a65118a27878e 0x88a515c4450b51 0xc841918a2d803a 0xc8c1018a2c945f) (w 0x22542924a2d8642 0x28ce206852a9463 0xc8a51ac3b10822 0x15b43184a378192))) (q (q (w 0x17e417485e29473 0x154c41c855a9477 0x28f62b286289073 0x15d2501c5f51405) (w 0xba42f24a3f846a 0x4dc2654a418bf2 0x1b3636683a89487 0x17842f483070c15)) (q (w 0x291e0ed89ba948b 0x62a524c0790011 0x1a4636280e50d22 0x1ca620f87290a49) (w 0x1382372c6f30dc9 0x20843704a4b82b2 0x208609284c88dc3 0x12ba526c37506a5))))) (q (q (q (q (w 0x15942dd4a4f8782 0x294e033818894a3 0x62252ac3b30841 0x2492486c067121a) (w 0xe4c3ce40c38186 0x1e7625289ac8727 0x274a492c59f1251 0x14244f449298c72)) (q (w 0x245e2868916935b 0x2337c66f0001 0x19ac00046698cd2 0x2f633f80bc8003) (w 0x7fa335c69303fd 0x1b241d441ff8d2a 0x19fe38986188753 0x1a0a30cc7170c31))) (q (q (w 0x1c6405e46838e46 0x19ee385867a817b 0x19f2342c6f30d09 0x1c6c33c467d8d8a) (w 0x1a4e38d869a8cf3 0x1b5234ac71b0d3d 0x1c74334469b8e3a 0xea638e83a88cd3)) (q (w 0x7fa000c7150001 0x1c1438041ff8e2a 0x1b1637486cc8d3f 0x19ba35bc6b90d6d) (w 0x10342db466f8d72 0x1ae620989168b6f 0x164c13782011285 0x1b360968a248d93)))) (q (q (q (w 0xe5a00ac0150445 0x10442df46d586c2 0x1bce02482508dd3 0x1c0600380cd12a9) (w 0x17a2382c49f13a1 0x622385c5e30942 0x165433147139216 0x10cc02383f68e2b)) (q (w 0x9bc2c947178872 0x19c238cc5bb0b82 0x17dc51e471b86d6 0xd8c33983988e3b) (w 0x245e51083988e47 0x81a4a1c04504a1 0x11ec2f249d1858a 0x1c4e389841e93a7))) (q (q (w 0x1c4a4f4c00502c5 0x6a4512c0670892 0x296607f832294af 0x15944fa4a5b85e2) (w 0x297e16c832294bb 0x17042bd829b122d 0x197248bc5650b76 0x42c0044a6186ee)) (q (w 0x12e4532c10314c7 0x29a6118832094cf 0x14ac246840309ad 0x12e2535c4f70c72) (w 0x1c843224a6d878a 0xf9623f83e494df 0x1a22538c89b0991 0x1b8c2644a7394de)))))) (q (q (q (q (q (w 0x191c2bd85be94eb 0x29c43224a778536 0x1322538c367025a 0x29e632286cd0b96) (w 0x2253dc0e5096d 0xb2c1034a7d8032 0x1be636286f894ff 0x1c0e2c086c50e05)) (q (w 0x21ea540c0790335 0x13b45384a8383aa 0x2a161c1820694e3 0x228a543c2c904d6) (w 0xb422bec57f0afa 0x15fe1d383a304d6 0x171c36686b30c89 0x26822e3c4ed0b9a))) (q (q (w 0x11ec25945cd8bfe 0x13b40968a788d67 0xe6c33985aa94f3 0x4a427684c89513) (w 0x2a360678a369517 0x6040be80c101c1 0x2a461358206951f 0xec2549c0f70965)) (q (w 0x81a54ac5110a26 0x125254bc2cd058e 0x2a6625b84af0192 0xef42ca85670aa5) (w 0x2a7616783a49537 0x16f254fc3bd0aa5 0x1782550c5bf07b6 0x2a8e31985fb090a)))) (q (q (q (w 0x178a552c0fd096d 0x159c38c45fd8bfa 0x81a553c5950756 0x3240044aa985d2) (w 0x2ab616482069557 0xd41f44aaf870a 0x2b201ac421083a 0x42c53643e98812)) (q (w 0x1bee33886fa883b 0x148a536c3bd095d 0x47a558c39710fe 0xf8420f4ab38186) (w 0x156c1eb8554956b 0x2ae61bb8354956f 0x12da516ca2d0c15 0xc0c17b43c5878a))) (q (q (w 0x61a55dc35906aa 0x51c1aa4abd9116 0x2b060658322957f 0x2b0e2ae83b30aa5) (w 0xe52380c0cf0e01 0x17bc2be83350556 0xcd632386450be2 0xe8c09089090245)) (q (w 0xeb41ea8a988afb 0xeb41de8a988bdf 0x242617783208be3 0x48409180bf01c5) (w 0x2b1e1bf8206958b 0xec253aca75030d 0xe9a564c50309fe 0x17ac3154acb859e))))) (q (q (q (q (w 0x149437687210c8a 0xf1248bc917087a 0x159448b4acd820e 0xd436988ce922f) (w 0xefe1df84b68da7 0x15542a980210441 0x41410f8326959f 0x29762ca8a5c95a3)) (q (w 0x2952569c3bd096d 0x29560ce84b700c6 0x154a56ac56f0761 0x15ac54f4ad78ad6) (w 0x2b6608583c4953f 0x27cc543ca87074d 0x2b762b2863095b7 0x18b256fc56f0c61))) (q (q (w 0x4440c54ae18c12 0xd8c1cb409d813a 0x12dc2a483268223 0x2b960a284da95c7) (w 0xca2573c3630731 0xc2c3044ae985da 0x2bb6014812095d7 0x14aa577c601040d)) (q (w 0x16aa578c403080a 0x80c30447238e46 0x11f41f24af38aea 0x11f61b188e087cb) (w 0x1912470c5f90c59 0xb1c2e1494b9296 0x2bde1b1891695eb 0x61a57cc2730cb5)))) (q (q (q (w 0x101c26b4afb81d6 0x102c1d84afd8822 0x2c06177835295ff 0xe82581c5870cb1) (w 0xbbc5174b0586e6 0x2c26001810c960f 0x66253cc36714f1 0xf042a94b0b8396)) (q (w 0x14dc2ad4b0d8b36 0xf0c41d84b6961f 0x2c462ff862c9077 0x22589c4a10761) (w 0x88a58ac07b00ee 0xec258bc5710aca 0x17341d84b198bfe 0x2c6e06383528b9b))) (q (q (w 0x2c761d683b91531 0xe9a58fc045086d 0xea43684b2183e6 0xe8c1618aae8da3) (w 0xe244444aaf874e 0xa9c15586709113 0x2c960f183a29647 0x17ce36287110be5)) (q (w 0x12ca362c3d70865 0x1782388c4910206 0x2ca62428b278bee 0x1c624b4c45312d1) (w 0x165c1d884590ade 0x263e22c898e9657 0x662596c4910965 0x1c5a597c43b0096)))))))) (q (q (q (q (q (q (q (w 0x101c3644b318772 0x15a44f646c9932e 0x1c5c1eb871893db 0x11641d585970c72) (w 0x2cd6202899c9667 0x149a59bc2d90bc5 0x124c5724b398de2 0x3245274ae58c72)) (q (w 0x281a59dc3c1096e 0x25ca59ec0cd018a 0x81a2c2c3af0b0a 0xeec56b49738b0e) (w 0x8c411043bb8b36 0x2cfe2b6862a95af 0x16aa5a0c3af0b21 0x113c28d8b438de2))) (q (q (w 0x2d1e1c38206968b 0x65a5a4c85b06a5 0xee42574b4b81fe 0x18dc3314b4d891a) (w 0x2d46300862c969f 0x29fa5a9c4a50761 0x16843314b55858a 0x2d66137865896af)) (q (w 0x66a5adc29b0741 0x10240304b5d81ea 0x2d7e13182508813 0x2aaa5b0c12d0991) (w 0xf0c25b4aab803a 0x19ac34a824496c7 0x2d9e039800896cb 0xbf223ec4e908f9)))) (q (q (q (w 0x8b412e83fd0936 0x1eba12ec16902ce 0x220457342fd866e 0xaf414b449b89d2) (w 0x28865108ae696d3 0x2dae26083371561 0xdf45b6c379040d 0x4bc099866e96df)) (q (w 0xe5c17f8644825f 0x14241d842ff86d2 0x2dce2958b718a1a 0x2b5a5bac63b0e29) (w 0x284256bc019050e 0xa8424d4b7789d6 0xad414a4b79838e 0x2df6042843a96f7))) (q (q (w 0x2dfe50582250531 0x238a5c0c08d0871 0x5c4cf4b838192 0x6641a98355018e) (w 0x117c297499f832e 0x2a161c38a84970b 0x28125c3c3830745 0x2d605a823b07be)) (q (w 0x178a502c2350449 0x12da5c4c2eb0bf2 0x2e360cd8b8b8036 0xa4a5c7c1d7074d) (w 0xdcc46d4b91842a 0xd5406583509727 0x2e5e13585be972b 0x1825ccc65513d5))))) (q (q (q (q (w 0x1860bc817b04e2 0x220bdc1290311 0x2e760628b9b8086 0x1c225cfc1bd0ec9) (w 0x1ec21a47098c6a 0x1ec21c4ba18786 0x140426d407b8786 0x8241404ba38c6a)) (q (w 0x2e9e31c85e8974b 0x2bce3188af30c59 0x2ea6042808b0011 0x16a25d2c8c11749) (w 0x2aac25b4bab8af6 0x246c0044bad895e 0x18f45254baf818e 0x1aa635482809497))) (q (q (w 0xe425d8c40308e1 0xd625d9c26b0606 0x41c0044bb5863e 0x2ee60638008976f) (w 0x138426e849f15fd 0x24fe49f84389777 0x25825dec269040d 0x40447f4bbf8092)) (q (w 0x2f0624784b291ff 0x17a25e1c48d0bd1 0x2f1624685e1060e 0x17a24acc25912b1) (w 0x2f1e2468bc505ea 0x25825e4c5990529 0x8741934bcb8436 0xf040268b7e979b)))) (q (q (q (w 0x2f3e2cf8439086e 0x882597c083165d 0x2f462a9855b046a 0x2f4e1b081bb0731) (w 0xa843fa84610e79 0x4040cb4bd58546 0x2f661e0855a97af 0xec25edc1530331)) (q (w 0xf045e84bdd877a 0x2f1e31c8bc697bf 0xc9c1118203130d 0x2f863198662930f) (w 0x196c32c84110a2d 0x2f96151879a97c7 0x11e234ac6950cd5 0xc1c32c4be78816))) (q (q (w 0x2fae1e084b697d3 0x2c1213ec6a304f9 0xf042ac46a3858a 0x2fbe4c183b097db) (w 0x2baa5f8c3d7096d 0x641934aeb8ca6 0x18f41aa4bf3930e 0xeac4328b3097eb)) (q (w 0x2fde1508ae69663 0x16425fcc6670339 0xe8432c8bfb84de 0xc840828bb897fb) (w 0x165c3314bff864e 0x300e10787f09803 0x116438c83d70871 0x15942aa44598b2e)))))) (q (q (q (q (q (w 0x8041188962980b 0x4141118203180f 0x582604c3230642 0x14b4605c5310a12) (w 0x303e2c5865c981b 0xfda608c3f70875 0x171429b4c13880a 0x305e13b8206982b)) (q (w 0x19a6334869d0421 0x59a34ec4a50c59 0x1c32068c12b01a2 0x1cba095c6370bea) (w 0x1ce260cc06900de 0x306660c878500ca 0x1e9a60dc4490b55 0xa8c4914c039806))) (q (q (w 0x1e0c0d88736983b 0x49c3b64c1f8f92 0x1dda610c7b50f0a 0x308e3df878f024e) (w 0x1e0a612c2a30f89 0x2982613c7c500de 0x9941294a618c6e 0x3cc043819a9853)) (q (w 0xa442ce82249857 0x10c53e4225852a 0x25f253ec2950526 0x91c103497d8102) (w 0x92c0a88354985b 0x134424f8494985f 0x86c07c83289863 0x30ce2cc829281f3)))) (q (q (q (w 0xa6261ac1d11501 0x25dc3034bbf977e 0x9e013811a92ef 0x30de123896f06a9) (w 0x137261cc5370aad 0x30f62718c3b8c7a 0x1f72302c9770c09 0x1df24bbc447089e)) (q (w 0x1e6a61fc4e909d6 0x19844d74c41848e 0x1dec260874a935f 0x1fb426087569887) (w 0x311e5f88576988b 0x1552624c9b50b81 0x136431f4c4b8a6e 0x1ee42758768989b))) (q (q (w 0x314609d8bd6989f 0x12da5ebc14d17ad 0x21c0ce4c538042 0x86c1944c55820e) (w 0x29260398a4898af 0x2e2e0a88b8b0011 0x225fac15517e9 0x6c0ce4c598036)) (q (w 0x2ee4049819c98b7 0x316e0838c5a98bb 0x317e1d784950965 0x30fc3b784f30fdd) (w 0x14b44dd851c987f 0x318e131820698c3 0x237a632c5f50cb1 0x1cca46fc34f018e))))) (q (q (q (q (w 0x940904c6780d2 0xd3414c402581e6 0x10442c84c698cc6 0x462635c65b0cb2) (w 0x17ac4e94119846e 0xeac1d6851c93a7 0x24ee61f893a98db 0x43261fc63718d5)) (q (w 0x312a637c4b31446 0x11ac1d84c4b8c76 0x7414b4c7188ca 0xad41034c73802e) (w 0x145a63bc2bb18eb 0x2a5420588ab0a02 0x28fc3184c79894a 0x31ee3168609075a))) (q (q (w 0x11d623a83ab08ed 0xc8223bc3af08e1 0x1241a94c7d850a 0x3206222852498ff) (w 0x320e14b804504a5 0x2a9a642c3770741 0x170a553c3ad136a 0x31e432e4c878ade)) (q (w 0x16542de4c798cb2 0x12c0ad4c898aca 0x322e4da852a82b7 0x1e2a646c46d0761) (w 0x12840b04c8f8aca 0x2a6400283c69923 0x15b42aa4c93892a 0x5960258164992b)))) (q (q (q (w 0x170264bc59b0cc5 0x18cc47b4c998b2e 0x165c2cd857491ef 0xc0108bac9937) (w 0x327e0828008993b 0x2d4a650c4c10e99 0x14c44dd852d07b6 0xbe25a9c62d0c62)) (q (w 0x328e18385d7019e 0xf6c2ba85b91791 0xeb41d784729793 0xc82653c52b194b) (w 0x328c1914ca9860e 0x2472655c62d0966 0x76c3c6491d8b3a 0x32be0818008995b))) (q (q (w 0x32c625783d71451 0xe82659c389040d 0xa4a65ac2b10712 0x31c17c4cb7808a) (w 0xb265cc3270642 0x2145e74cbb87ba 0x32de65b8296979f 0x1dfc4688617191d)) (q (w 0x11742378c18991f 0x32e41a18320997b 0x330634c885e997f 0x250222cc3ab08b1) (w 0x68457d4cc38ae2 0x33161eb863095f7 0x18cc6324cc7895e 0x3326223874098cb))))))) (q (q (q (q (q (q (w 0xd4c1aa824d1771 0x33362ce86629997 0x333e27184db1275 0xb2668c3750745) (w 0x12dc090802107b2 0x1cbc0e3878899a7 0x11143d1485990b2 0x180c1d84cd58f5a)) (q (w 0x33661618aac99af 0x149a66dc4fb0a59 0x6fc44e4cdd888a 0x9bc2db489d86c2) (w 0x2bae2528aea8b6f 0x1022618c0cd1861 0x165452844098082 0x216642c8c1e94a3))) (q (q (w 0x27b260fc1df170d 0x18e45e149ed8b2a 0x24462ca89109787 0x2e425c4c63b1711) (w 0x3cc61a4b918b3a 0x312e3308c4a986b 0x315a5ecc59b17b1 0x167c5bf4c578216)) (q (w 0x2f3e0018bce96ff 0x330a5efc59b17bd 0x165448b4cc38402 0x2540018096922f) (w 0x25e2cb898e812b 0x2ae24c7c6391789 0xd9c2e34ab98c6e 0x2dae0e28b6a8b8f)))) (q (q (q (w 0x178a5e2c2690b21 0x252a66fc70b0c16 0x30a41484ce186da 0x27a600189e89853) (w 0x281601085491409 0xe82671c87d0a45 0x339e1038ce5870a 0x33a63f184470e91)) (q (w 0xa4c65b826904a5 0x33b607f89e099d7 0x88a677c3030645 0x1e6a678c2f9000a) (w 0xf1c25b4cf38b32 0x33de00b832699eb 0x2d2a67ccc830525 0x6e43b54cfb8276))) (q (q (w 0x33fe0248a7c99fb 0x15e62aa8ab70af1 0x2ade3c481ef0e5d 0x3fe07f8ac11695) (w 0x22560c13d0331 0x18e43314b4b81fe 0x340e45d885e9a03 0xebc24f84730a55)) (q (w 0x3d40cb4d05875a 0x1bee37d85629a0f 0x2e1a684c54d0bc5 0x86c0044d0b839a) (w 0x11243eb4d0d97fe 0x1f442e4d0f8e7a 0x167c045895e80fb 0x18ac183832290bb))))) (q (q (q (q (w 0x19642088bfc9a23 0x18cc2fe4bfd8cb6 0x344e25084b28bfb 0x22675cceb0b7d) (w 0x226c3224d15996e 0x345e1ef802e9137 0x3466230845d03e5 0xd4a0a1c1430011)) (q (w 0xdc410289350de6 0x34765aa83a09a37 0xc8a68fc2cb0741 0x18ec1a84d2181fa) (w 0x34962c3865c9a47 0x349e66f82190a69 0x2c0a694c2ef1212 0x2422581c5870c0a))) (q (q (w 0x2022695cb070462 0x81a2f6c8070bda 0xac45824d2d85ca 0x34c625086089a5f) (w 0xe825c9c2131725 0x24d61b88935050a 0xe8235ac66d0d69 0x12c0ae4d33856e)) (q (w 0x2bca69acb9506aa 0xf6c3624d37894a 0x8421c46c58aea 0x34ee24685e09a73) (w 0x19ba69ec48d1445 0x34b468d4d3f81d2 0xb0414a4d41840e 0xdf46964d438b32)))) (q (q (q (w 0xd3a6a2c35906aa 0x34b26a3c37905ca 0x348a6a4c2c30592 0x741914d2385de) (w 0xc8a6a5c2ef1212 0x353600e82171a5a 0xb426a7c8d9040d 0x18dc32c4d5183c6)) (q (w 0x2e7600b8b9c9aa7 0x35560638c730011 0x306a6a9c6051aa5 0x315c6574d578aba) (w 0x354c5a086069ab3 0x16425a0cc3f0c6e 0x6467b4afd95fa 0x33de1ed8630987f))) (q (q (w 0x356e17782e50c11 0x2b1a6aec1471a8d 0x3141914ac786f6 0x3586176834f1abf) (w 0x354a6b1cc3f0011 0x358a6b2cb4104de 0x40c1914d678086 0x35ae10e83209ad3)) (q (w 0xc8c19382191a59 0x13244e986449adb 0x35be2b8863093a7 0xe9c29682370af9) (w 0x4245e6423783da 0x18dc1bd83529ae3 0x2cee59d80089ae7 0x170a6bac2471729)))))) (q (q (q (q (q (w 0x49c3b74d778806 0x35ee0c488531af3 0x2b3a6bec63706a1 0x2bbc3164d7f8aca) (w 0xe841628d1f15df 0x1dd26c0c8891a3f 0x1a24357833b024e 0x184c3fd4d839af6)) (q (w 0x27b46c3c8071b0b 0x241c68f862b0ca2 0x35e24f6cd810ae2 0xddc6be4d1f826e) (w 0x26764ce8a229af3 0x1eac30a86170ffd 0x360630a87aa9afb 0x1dd40de81b90e55))) (q (q (w 0x362e26088089b13 0x363640986150f5d 0x36346c7c60d100d 0x4b409b87649b1b) (w 0x364e09487689b23 0x1cf26cacd81100d 0x214a6cbc1a9035a 0xe8a6ccc27f109e)) (q (w 0x1946cc4d9b870a 0x367630688089b33 0x36864f68d9f900e 0x118464c4da38c66) (w 0x36961eb88ae9933 0x32c26d3c3d5115d 0x1504063800907e2 0x1c1469e88af0bca)))) (q (q (q (w 0x26146d283b1094a 0x18e426d89dd139e 0x1bc4184da9891a 0x1bc2114dab9902) (w 0x36be0eb83a49b5b 0xe5a6d8c2a30731 0x158a6d9c32b0356 0x22115c53b0456)) (q (w 0x1bc3eb4db581f6 0x36e6037892a9b6f 0x25026ddc6e31515 0x1944914dbd8aca) (w 0x2840164dbf8542 0xec60b40a187ba 0x1cc43e74c17808a 0x83c3fd473192fe))) (q (q (w 0x348a6e0c2810f56 0x17926e1c3730496 0x26ac1284dc585de 0x372616183a49b8f) (w 0x9d613a826f0161 0x372e09b80650311 0x1c6a6e6c1db0331 0xae4103471b86d2)) (q (w 0x13bc36742b38566 0x17ac59b42b989e2 0x12f625e8a14966f 0xec250ac5c51971) (w 0x8bc37d49299252 0x3b609d80ec8df7 0x1b2a6e7c0e5030d 0x28dc2f443ff87fe))))) (q (q (q (q (w 0x13a429246cb85e2 0x37460428294946f 0x26da6e9cc350011 0x375600489b7827a) (w 0x338a6ebc3f11555 0x19144a587250c4a 0x187c30e8ab099c7 0xfc421b461d99c6)) (q (w 0x85464a461f80ee 0x2ac622f8530842b 0x14c4296850918e1 0x338e1578c1a992b) (w 0x274a6ecc71d1369 0xa5a4e9c7211206 0x16643314ddb80c6 0x377e3758c809bbb))) (q (q (w 0x14c251bc44f146d 0xf3c3634de198e2 0xcc24e80b70016 0x148c292864507fa) (w 0x5a40b38189030e 0x1a14347887d0e3e 0x13cc19d86b10d5a 0x2af2019c367024e)) (q (w 0x23ca05bc13709d2 0xf742e043fd8606 0xc2408e449d87be 0x1a160b0852a8613) (w 0x3122363c4eb16c1 0x31c42994c498ade 0x17d432d4de38bfe 0xc4c19d4de58c66)))) (q (q (q (w 0x2f9c21b4313872e 0x74c1d34be78f2e 0x320e6418c329bcf 0xe8a64cc2cf1931) (w 0x13a43224de9950a 0x37b60b085309bd7 0xbd26f7c29b0501 0x22ac2964df1819e)) (q (w 0x213e427827e9be7 0x22f4274813713a5 0x162456a4df5826e 0x323256ac5bf0b82) (w 0x323656a846788ce 0x12642f981fd0e05 0x1c84323864507f6 0x126c23e86bd079e))) (q (q (w 0x7f627483630732 0xa521fdc2e9145d 0x32dc6aa449993ee 0x17ce10e8bcd0642) (w 0x1c0e316830718f5 0x17f24fbc55d0c61 0x1bc4294d5585d2 0x37e61098cb89bef)) (q (w 0x14b26fdc6011971 0x22246e44dfd83d6 0x20c42934dc9840e 0x2afe1268abe9bff) (w 0xe42700c1570011 0x380e1a9835904ca 0x4e600086810271 0x201a340c87506b1))))))))) (q (q (q (q (q (q (q (q (w 0x352c0044e0585de 0x38264e986889c0f 0xa84705c0651255 0x3e607c879a9c1b) (w 0x204235ac6b506dd 0x2145054e0f889e 0x384603288729417 0x1e6a709c36d0ed9)) (q (w 0x9ac644487590ea 0xb1c6464e1584e6 0x38461508e10991b 0x81a70bc9031515) (w 0x25dc3a04e198bf2 0xf7e1ef802c92ef 0x276a70dc571040d 0x12946ad49db8252))) (q (q (w 0x13a422387d49c3b 0x307270fc5230a4e 0xbf43a74e2180de 0xcbc3a942fd8ec2) (w 0xcac3ae432f8ec2 0x388e48e879a8ec3 0x201a712c06f0315 0x13ac4ed4e278bea)) (q (w 0x38a622287da93b7 0x3492715c55d0c55 0xcb43994d2586fe 0xa8c5154e2d8e8e) (w 0x1e8c30b87d89457 0x38c630b87fa9c5f 0x185c3f84e338f56 0x1bc46404e358f4e)))) (q (q (q (w 0x12a407146f19456 0x2d0c6404e378182 0x13a439d4e39888a 0x12a40614e3b8e92) (w 0x20ac18e82809c7b 0xdb44084e3f8d76 0x6243c64e418eee 0x1ddc09487ea9c87)) (q (w 0x320443f884a9c8b 0x1ccc30b873e9c8f 0x392e30887469c93 0x39363f686110f49) (w 0x393e40b86110f61 0x1eac728c6111011 0x39564fb85aa9ca7 0xc9a72bc4e30a49))) (q (q (w 0x18343a24ba5974a 0x396e1778d209cb3 0x202a72ec60d1029 0x1943a04e5f86c6) (w 0x398e1b087749cc3 0x201a5bcc44716f1 0xa843a04e6591ae 0xfee1fd82069ccf)) (q (w 0x1d02734c2191971 0x9ec19e4dcb9b96 0x9ee36086b10732 0x39ae3b386110ef5) (w 0x39b610382191211 0x81a737c55d0b55 0x28ba738cd2d1ae6 0x140ae4e739a5a))))) (q (q (q (q (w 0x5647004e758006 0x39de30687469c03 0x13cc3bc47458e8a 0x38f671e81228ef3) (w 0x228a66bccd70c59 0xc5c6dc48a389ce 0x38fc4914e79862a 0x39ee73c839b1c7f)) (q (w 0x1f7a73ec003078d 0x18443d54e7f8c1a 0x3a0e17783229d03 0x206435786bb0625) (w 0x28e410343138d12 0x3a1e1748d209d0b 0x18b2744c0530159 0x71c3964e8b9ab6))) (q (q (w 0xf942644e8d837e 0xa8c40243e58996 0x3a4622288049d1f 0xcb43f04e938fb6) (w 0x32044074e958f46 0x1e4c307878a9d2f 0x3a6e282865c9d33 0x1fa200ac2330029)) (q (w 0x3a7e4058e9d89d2 0x1daa750c5f91479 0x9cc2de4ea3834e 0x1e4430a877e9d4b) (w 0x185430987a88f23 0x3a9e09381888f53 0x202256dc1df15b5 0x372c3c64ea993da)))) (q (q (q (w 0x69c6bd4dcb8f7a 0x1f543c3876f00de 0x222c0bd4eab8f6e 0x6c43964ead89d6) (w 0xe146354eaf834e 0xddc1d14eb1840a 0x201415287409d67 0x3ade18585e29d6b)) (q (w 0xc9a75cc17b1d55 0x3af61188ebb81fa 0x2ace07e8ab31a41 0x3afe101820505a1) (w 0x2e7e7578b9f0e5d 0x3b063da806f0f01 0x36aa761c231064d 0xa9439c4ec589e6))) (q (q (w 0x11147564ec78fba 0x3b2e0d389fc9d93 0x35ec75cceb90ed1 0x1e7c30887c09d9b) (w 0x1f8c019876c9d9f 0x372e6e587e89da3 0x3b5637a8ed3908e 0x2a461d38a910745)) (q (w 0x29fa76bca8513e5 0x1d4a53fc3a7070e 0x1d3276cc1b3035a 0x1d3276dc1b3038a) (w 0x1d543ab87511bee 0x1eb4308880e9dbb 0x1d3c30b875a9dbf 0x15b44838cb88e9f)))))) (q (q (q (q (q (w 0x276c3bd475b8432 0xb3c0f94ee18fda 0x1f82771c3a30742 0x3b22772c7550982) (w 0x184c3ef4ec980de 0x158433447df8fb2 0x183c15285ab0502 0x3b9e26087c08cd3)) (q (w 0x31147728edd1bee 0x1d1c260872a9dbb 0x148c2928ee5088e 0x157e2af8b449dd3) (w 0x276423867d0139 0x1d0233ec2c31b5d 0xe2433e4daf80d2 0x1d8c26088168cfb))) (q (q (w 0x1e047608eb89dd7 0x3b9e77387509d73 0x1f8a776c4f30ef5 0x33a2777c76d09e6) (w 0x33a6293852309d2 0x3bc640884f30eed 0x3bce77484e91dd5 0x33a2776ceed102d)) (q (w 0x39fc3f04ce99de6 0x346668c85be9cff 0xb24779c1e3074d 0x3b9422288249deb) (w 0x3bde29085230a4a 0x3be60d881c30e99 0x3be439781ad0e55 0xe8c6858b469df3)))) (q (q (q (w 0x2aa41914b47839a 0x3bf615282809df7 0x1f6277fc6db1971 0x27c23ecc7e10c1e) (w 0x37a24ecc4e913b2 0x78c1d24f0183c6 0x166c6804f03870e 0x3c1e0f18aca9e0b)) (q (w 0x2712784c1ad0f19 0x3c361038f0b83c6 0x27663da89d90fa9 0x37fa54ec1e31539) (w 0x258a6ffcc1912ee 0xe2c5924f0f9dea 0x9bc74d81f2964b 0x3a6e1d183a10586))) (q (q (w 0x1972788c0171371 0x328c0f9850515fa 0xe8c1d08c6b0592 0x331c51445058402) (w 0x1e741d783f495fb 0xb141d08afd0c16 0xba469d848d040e 0x18e438a8535145e)) (q (w 0x61c4178ef69e27 0x20be26b812509c6 0x3c56190854d0bd1 0x3c5e3188545115d) (w 0xc9c2a8c5510971 0x20be41784e09e33 0x22bc1de854b1251 0x2ee441783ef0096))))) (q (q (q (q (w 0x3c640728f171e2a 0x34042d0848d083a 0x3082494c63904f2 0x3c6e0c5818700de) (w 0x43c0d68f131251 0x123426d492984f2 0xe841c7816b02e6 0x80c31c82cb074e)) (q (w 0x3bd46104f138402 0x62c0c3806f1832 0x138c77b86f5108e 0x20bc5dc804b09b6) (w 0x3c6478a80e51e2e 0x9e468085a1083a 0x24a4789848d0c72 0x18c2494c1ad021e))) (q (q (w 0x1234610ccc71936 0x10bc26b4c9b9a02 0x123431c8705115e 0x3c4c64d8a449e27) (w 0x18e46808c970a6a 0xb240f94c9b891a 0x80c1c783a30742 0x5bc1d14f178402)) (q (w 0x18e44c284d702da 0x331c78b8993091a 0x325c29a8f13148a 0x326c31c848d1a02) (w 0x24a608785211252 0x211c75c89f11d55 0x9b40bf49938dea 0x326e0f983870742)))) (q (q (q (w 0x42c789cc53064d 0x24ec4c98ef69e3b 0x33a462249938a42 0x62440c86eb0a4e) (w 0x4940f18c1912ee 0x18b20c0c17f0302 0x1c545178f1f9946 0x3c8e2a386309e43)) (q (w 0x3c842d08f1f0642 0x1c5457e4f218cc6 0x3c9e2a284ae9e4b 0x3c942d08f298c62) (w 0x1eda790c6631e42 0x1a243e187691c2e 0x278a70bcecd1b06 0x13c3ea8f2587c2))) (q (q (w 0x385c031806f1d82 0x9c4132893b02be 0xb141d0835b070e 0x2419380e5040e) (w 0xb641748f1d0446 0x11ec2908279145e 0x311470f42718922 0x3ba46748e3b0fde)) (q (w 0x1bac50b880899d3 0x148449d8a179032 0x3aac09b8a109c2f 0x24ec70b8edd1d72) (w 0x387e0d6810f0a42 0xc2c1d08d510745 0x153466f85e3040a 0x13a6a8c5950642))))))) (q (q (q (q (q (q (w 0x98c28a816d080a 0x78c1d08181012a 0x81c4e2838700b2 0xba40708f1d0012) (w 0x124408785211aa2 0x3c8423d8e1f090a 0x16544948279035a 0x9c42d041818cc6)) (q (w 0x24a40d686630302 0x2743a0418184f2 0x33a46ff829b0dea 0x78c1d08c1912ee) (w 0x81c4c989c5070e 0x3c6478a80e505d2 0x24a40d68f21021e 0x198c2ca818104f2))) (q (q (w 0x29141d68a28813b 0x3c840c0809d0a6a 0x20c4674409d84f2 0x3b944ec41819832) (w 0x2a141cf42718fc6 0x78c1388db90536 0xc8407282090302 0x153c25c48318646)) (q (w 0x35462e8862c93b3 0x7cc495838716b5 0x2d6e13c857f1832 0xc8425785490c61) (w 0x152425c4e1f9aa2 0x3ae62e9862c9d57 0x1bc7664e1f9c3e 0x20c40728e1704e2)))) (q (q (q (w 0x20c60d6810f0646 0x3c1c0378e170315 0xc7c0c082710af2 0x3b760d6810f01ca) (w 0x19841628ea50741 0x177476e84b29d4b 0x24a470f88310bb6 0x156a418c09d0cc2)) (q (w 0x3c0c70b4edd895a 0x81c161806f0316 0x6b4087818104e2 0x3c8675c8a2e9e07) (w 0x3cae418809d04f2 0x3c0c796c0e50965 0x9e451782e90bba 0x3cac418809d1252))) (q (q (w 0x60477a8992813b 0xc9c07287151472 0x3bd40c048318432 0x20c470f89939e2e) (w 0x148410c832701ca 0x80446283209063 0x3c7c6638a269deb 0x18aa513c10b1dea)) (q (w 0x12cc11a8f039946 0x20c45138323064e 0xb247798f169063 0x14840728992944f) (w 0x101c6bb49939062 0x107c7634d7787e6 0x13c1f08d7712ee 0x1b5c1408283047a))))) (q (q (q (q (w 0x33a437a86eb1182 0x5c40b58c19012a 0x3c5c1d383a1144e 0x8c4004852104f2) (w 0xbc41048235042e 0x20c44c98323064e 0x24a40d6810f013a 0x38ec74e8e0e813b)) (q (w 0x62a418c5270a46 0x20c437a88471cc2 0x28bc78f8c209327 0x308613c8c970cc6) (w 0x9e46108e1f1e41 0x6b46c589929843 0x3b9c7658c429327 0x35dc3078ee09aef))) (q (q (w 0x35de70b81871266 0x264c1038e0f9e16 0x300464b8a2f05d2 0x24a40d6810f04f2) (w 0x3741874e3b813a 0x16e458685cf12d2 0xe8206ec3830742 0x3744e88e61950a)) (q (w 0x1cec792873481bb 0x62c03180650876 0x6b4290893b1c2e 0x2c342ec8a4e9d3b) (w 0x283474e80dd106e 0x9e451783210782 0x38ec330809d1252 0x2ccc2bb8ea481bb)))) (q (q (q (w 0x176c1038bd91326 0x38ec06e82e9063e 0x394494809d1842 0x264e20385be81bb) (w 0x1ef43f480b71015 0x62c0318439087a 0x28bc1e08f011c2e 0x385e07281ad04f2)) (q (w 0x176c1038bd91c1d 0x37470b82e9063e 0x43c6108e3b0cc2 0x394494809d035a) (w 0x20cc307880e81bb 0x1d1a610c5270a36 0x13046228825146e 0x383e08785211dd6))) (q (q (w 0x385e64b85dd140d 0xc9c70b8f1d0445 0x27413c80dd0646 0x385e092817e81bb) (w 0x35da71dc40b0a29 0x5fa6bbc1ad021e 0x20e274ec38700b2 0xf045988ef38bb2)) (q (w 0x3c762cd8c97140e 0x1f02418ce0f1061 0x20c2707c7bb0c1e 0x3b5649481ad1daa) (w 0x2024790c60f0ff5 0x10a621484b69e4b 0x10c40b8816b009d 0xe841d38009085e)))))) (q (q (q (q (q (w 0x12bc2e982390cc6 0x3bd478f862d0c62 0x42c13c8201049e 0x1094257442f8206) (w 0x3baa212c5970d92 0x15ec74f85230c8e 0x1bac257842b0b7e 0x62c34488190e42)) (q (w 0x1774212804f00c6 0x5ac11a85690642 0xe844a0835b02e2 0x165c6008b33074e) (w 0x93c2908f170596 0x1cd20b8c2790402 0x61c032873b026e 0x1bd442384258316))) (q (q (w 0x10bc00481711062 0x6b4072810b0206 0x289c78b809d1252 0x5c6290810f01ba) (w 0x2502215c2011189 0x10ac76a842f8b2e 0x5c419382350462 0x2740878521144e)) (q (w 0xc8204ec0dd0402 0x298a06ec2031a4e 0xdcc6e18353018a 0xbbc31d8d1b040e) (w 0x10ae2a6853482e3 0x34a20b8c1711d05 0x5c419082350c62 0x27431d82ef1a36)))) (q (q (q (w 0xe0c1d0409d84f2 0x8142bf82d103e6 0x20c6791866282e3 0x24a61908279145e) (w 0x9e40b88b5b040d 0x201476287749667 0x2d6e780880b0fb6 0x28bc2908add1666)) (q (w 0x394190820904f2 0x5c449e8ae09a4f 0x2622762c01d0d4a 0x3b1400483f100ee) (w 0x349c6b48add0782 0x7449486610c7e 0x148413c8321145e 0x24a604e81ad021e))) (q (q (w 0x18b2664ccc90a4d 0x31c693c2f9060e 0x204a494c09d1252 0x13046228c4314f2) (w 0x1bac2918ee71dd6 0x206435789030e42 0x1bc49d818b0d12 0x14840c082711e0e)) (q (w 0x204a0c0c1ad021e 0x204e260881f0c26 0x1ffa40fc10f0a42 0x7ca3ffc60d0c1e) (w 0xa6c1d083a7150a 0x205253ccc191256 0x183429187798ef2 0x206437588090982))))) (q (q (q (q (w 0x148453c8f071e36 0x27407281ad021e 0xe9c5428d18902b 0x1a942dc85b30742) (w 0x43c13c83c1161a 0x165400e809d0a6e 0x164c1f5843294f3 0x16fc1d0854904e6)) (q (w 0x29e423082cf1932 0x1c542ca863f102a 0x20561048929013a 0x6b408785211665) (w 0x3bbc222880c94f3 0x202477b85270c1a 0x2cce78d88190dd6 0x3940d68b5b14f1))) (q (q (w 0x134c4534a798412 0xf0458684af106e 0x205453c8c970c7e 0x24a413c8321145e) (w 0x2f62269c09d0a6e 0x1943a248158a6e 0x1ffc4044a798316 0x20cc30787468fff)) (q (w 0x206437585271842 0x149c2228ef09067 0xf8426c4b5b9dde 0xecc25681490846) (w 0x31c2ca855b0012 0x108c40f8cc88847 0x1bac3ed8ee909c6 0x62c34688190db2)))) (q (q (q (w 0x43c0c08c190216 0x14dc18f80e5035a 0x52426c4423813a 0xee425680090d92) (w 0x149c271843d0d4a 0x207e2cb80c70a46 0x29e637a884714f1 0x42c53c8813103d)) (q (w 0x108c60088150c7e 0x148413c8ee3059e 0xe8407281ad021e 0x31c17c831f0db6) (w 0x362c5994423813a 0x285a409c1ad021e 0x49426b818709c6 0x10d40278661095a))) (q (q (w 0x2f646bb83f1086e 0x78c08580091026 0x5c405380a90146 0xe8c29b824f0846) (w 0xbe436d82050742 0x24a426980c7063e 0x43c290827901ca 0x349a051c09d035a)) (q (w 0x29e13c8b17000a 0x1c0c211c549096d 0xc8c1938631014e 0xa0414d8e60814f) (w 0x1bd446088471d9a 0x6b40878c1919d2 0x2402d83b089a7 0x88a409c21f1536)))))))) (q (q (q (q (q (q (q (w 0x13642418813193a 0x494271817f0812 0x1a3c43e81891dd2 0x3b8c14d82810d4e) (w 0xc0c17383050742 0xc8c2908279040a 0x306429b83270412 0x152475282068813)) (q (w 0x32c11188e30972 0xbe40028007091e 0x29c13c84d30812 0x824191810f035a) (w 0x102604e80a3064e 0xfc445385b91619 0x88a269c21f0012 0xb9c1d084d316c6))) (q (q (w 0x134e29b82790606 0x142478a070445 0x300431f84d305f2 0x204e191832704f2) (w 0x12e478c85490b79 0x1406782730446 0xe8418182f9071e 0x204c20482cf1e0e)) (q (w 0x28c13c8323064e 0xcc3bd4409813a 0x12ca2dec7c1102e 0x204e19182f9019e) (w 0x3bba406c60d1019 0x207e2918527088a 0xa040378ed11d81 0x21f45ad85229253)))) (q (q (q (w 0x78c14d89290d4e 0xb6418183a30742 0x148413c81710646 0x20243348e589253) (w 0x8241418805006e 0x211c49c8189064e 0x3a437a86ef1182 0x25dc6ff852701ce)) (q (w 0x10241888d8b1832 0x6b404e80a3014e 0x130478085bc8cd3 0xb6410488131252) (w 0x29c2048323064e 0x43c0d6809d0146 0x10260518beb0cd2 0x27405180a70ffd))) (q (q (w 0x375c45340a38812 0x20e441b8a4f0be2 0x29e2bc83c1161a 0xc9c5f98d39130d) (w 0xc9c01089868813 0x80c7344669951a 0x164c20384dc9073 0x10f42e085c30cc2)) (q (w 0x60440c86eb0a4e 0x12ca0c0c1ad0316 0x3944c38929951a 0x80413c8c190302) (w 0x5cc0b58a271072 0x3c5c16583a1074e 0x18c410b8521021e 0x28c1018cb9046a))))) (q (q (q (q (w 0x32e411a842f013a 0xb2c04e82010406 0x31ec3ff41818146 0x80c65c88390302) (w 0x20220c0c0a3013a 0x130465c82350c62 0x27405182030302 0x27456e8d9e8147)) (q (w 0x85e3518e728303 0x60605182790302 0x2c12217c2e51a35 0x1f5250bcd2d1a92) (w 0x61c037876d0252 0x148c37a88470316 0x3c04418863d1276 0x3946ff8a170642))) (q (q (w 0x2b8c3184a278a42 0x102c2078e1694f3 0x11e41ba89fb01c2 0x28340f9843d127a) (w 0x5c6290857f02e2 0x293c506c4a10c59 0x18c21c84550762 0x148c37a88470316)) (q (w 0x40c0b88f011276 0x325c31e83c117b2 0x39451383bb0b36 0x148413c853714f2) (w 0xeee50b8d4e82e3 0x367a22acdef0741 0x6b404e80a302e2 0x203a0b8c181021e)))) (q (q (q (w 0x14dc053480d901a 0x285c1904a278b36 0x15d41d68ae095c7 0x2b8651782e50c62) (w 0x6040b882790ffe 0x1c520b8c0a3013a 0xe841018219197e 0x35bc3ff4b338596)) (q (w 0x11144064b5b9666 0x211c7124c999cfe 0x203440f86f51cfe 0x37fc16483a106ea) (w 0x35b4072853717b2 0x207e10082191472 0x168265fc6130ff9 0x207c6c34cc984f2))) (q (q (w 0x274051817116b6 0x12847944171835a 0x9e4331842f0c12 0x152454c481f8c5a) (w 0x81c19086031a37 0x349e31686311a5a 0x12a40f9814702fd 0xe8c161826d094a)) (q (w 0x8141b98b050c12 0x2b6408180091a4e 0x18b4290881f0c7a 0x15fc2548c9a903f) (w 0x285c1a58e1d1ab6 0xc9c1918d6d1062 0x148413c862d103e 0x18f455a84dc8697)))))) (q (q (q (q (q (w 0x1a34622888f0db2 0x62c27184e91dda 0x1bc77583391b56 0xc4454481f888a) (w 0x13cc2748139188a 0x211c37581891dee 0xecc21086dd0dae 0x39c07484b3096e)) (q (w 0x1bc222881f01ca 0x3bac4078ee515b2 0x2740d6810f0696 0x5c426080a30672) (w 0x128454c41398302 0x325c31e83c1149e 0x289c5f5434b8c5a 0x28c04e81390696))) (q (q (w 0x2b8440441398302 0x27413c81810272 0x4e60b884c10146 0x60609c809d16b5) (w 0x42c40f88150fc1 0x28e46b6880f01ca 0x6046c382010432 0x28c0b884c10272)) (q (w 0x2760d6810f013a 0xb142e1886518f1 0x18cc10383890b0e 0x27b462389c71aaa) (w 0x3c92051cbe10b2a 0x4e65f0859513da 0x5c60b684d11ce9 0x36820c0cda30e29)))) (q (q (q (w 0x2ee209cc09d0272 0x3c5441784db0096 0xd2e08580e5091a 0x11143ea89db0ed9) (w 0x138c1a5881f909a 0x206437585230a4e 0x3946ff8b251e36 0x2f8446b8633192e)) (q (w 0xd2c43383268697 0x4dc3ea434b97c2 0x62c0c3806f1d82 0x6b4087834a905f) (w 0x2f821a5c09d0272 0x3a6a418c2790b42 0x1e745d7484d8712 0x17d442682070a0a))) (q (q (w 0x18cc2468bc31a76 0x21365ac8c6a8a0b 0x1f9a419c8330849 0x3b84307877313b6) (w 0x141446b8833164a 0x20c429a8d550216 0x6b408780e50a42 0x14161a5809d0272)) (q (w 0x203c3f68ec90ef5 0x4e466448318fc2 0x20ce1a5809d17c2 0x219e00183c31759) (w 0x1041d883b90869 0x10a403b80af00ae 0xe841c581f28853 0x8cc11883a70852))))) (q (q (q (q (w 0x2a8c43380090446 0xc9c17888330a6a 0x43c29082790646 0x14141a5809d17c2) (w 0xd2e6598be28467 0xc8451782310741 0x141646b88088853 0x8ce04e82330982)) (q (w 0x18c431685471bf5 0x207c64c88fb1067 0x206437585230a4e 0x3946ff8b251e36) (w 0x8cc09c809d035a 0x293c5888494903f 0x29c2cd88fb0206 0x207c29b859b1072))) (q (q (w 0x207e1198139013a 0xe142c8849f0cbd 0xbe462f8495040a 0x3ac22c8c0cf1946) (w 0x328c2c882f90c6a 0x8cc19184b3019e 0x164609c809d103e 0x17fc47d8d1b1971)) (q (w 0x18c431688330c02 0x2742c884c11012 0x1417c44c18466 0x32e411a8223145e) (w 0x1646318862d0c02 0x181a40fcc4f0f6d 0x13046c348339a26 0x2b6400442338466)))) (q (q (q (w 0x2f8413c85a10e22 0x18dc17783530092 0x22260c3771a46 0x5c653083a502e2) (w 0x277c1348263151a 0x13042cd853504a2 0xbbc69183530092 0x18dc09c827917c2)) (q (w 0x130604e823306ee 0x2982447cd651909 0x98c1378d4502da 0x2b8c4edcd2d03e6) (w 0x28e431885470642 0xddc31b83a10746 0x9e45a7842f111e 0x285e1bb86370a42))) (q (q (w 0x285c13c85a1169d 0xc9c1188d2c942f 0x285a513cc850646 0x2741198139021e) (w 0xeec4ed4a178982 0xe8c1d08637145e 0x325c29082d506ee 0xddc1d08637085e)) (q (w 0x18dc1bb842f111e 0x43c09c84c104f2 0x1e3404e8a170466 0xb2c2b48940813b) (w 0x35bc10b410f8402 0x9a406681708273 0x348c4ef835304c6 0xddc31b82ef1b86))))))) (q (q (q (q (q (q (w 0x8ce04e875c82e3 0xeee7578c1f040d 0x81a260c26f05a1 0xe3c1cf45699d0e) (w 0x1da409487b6911f 0x278607789e093b7 0x1c1c2108ac30b55 0xa04353882b110e)) (q (w 0x2fac73f806f088a 0x12ca443c80d01fa 0x285e07e8d210bba 0xe8255ac0fd19a5) (w 0x47a561cebf0616 0xc1617c802d060a 0x12cc08e84a30185 0x2aca061c0fd1a42))) (q (q (w 0x2ad41de81df005a 0xc9c25b84850432 0x1d7407e8ad90966 0x15a67858568956b) (w 0x7a42b480fd15d9 0x2ad411981e90186 0x33c1824569813a 0x2b6425b84b3077a)) (q (w 0x20e43ae80fd1a42 0x30c41c8ed6860b 0x15a4182875d03d2 0x14f4210409d813a) (w 0x1c1c46086d70502 0xc161528c1b0e1e 0x12ca29ecc7b1971 0x84111456981fa)))) (q (q (q (w 0x804164888e956b 0x33c465c488f8406 0x3af41d34ae3945e 0xfea576ced703be) (w 0x2bb411943fb84f2 0x200c019877295db 0x3c7c2b440338f76 0x27413c8233145e)) (q (w 0x2c9430785bc964b 0x9e451782d90066 0xce04e8aed173e 0x8041c78ebd0741) (w 0x2bb411980330406 0xe9c13583fa8067 0x7a444781e90746 0x27457682330066))) (q (q (w 0x28bc4ab8ae287f7 0x2bb401981e9111e 0x27413c823307f6 0x3f453c40338f1a) (w 0xe2c4f98232813b 0x141401943fb8066 0x328c246834a8a0b 0xc9c78c8219090a)) (q (w 0x148407e8d211d0e 0xfec3fd863317c2 0x141430780330466 0x16f61528b448a0b) (w 0x223e0cf8aaf1d5d 0x3f404e8beb1061 0x2ff2418cea911f6 0x348478c88891946))))) (q (q (q (q (w 0x20e4418866101fa 0x27c43b748319d52 0x1414418488993fa 0x20c601983fb0466) (w 0x141441885910ffd 0x14146c782790066 0x1e341fd8033111e 0xfee6e182068067)) (q (w 0x1416119809d1011 0x2c1c11a863101b9 0x9e431d82ef1212 0x3aea2c8c0330a0a) (w 0x4e4570820318f6 0x1644404803304f2 0x2c1a282c5050466 0x81a2c8c2ef01ba))) (q (q (w 0xdc41b9883185aa 0x337a447c3a3074e 0x24244ff842f0a9a 0xc9a4abc63b05de) (w 0x29e611980fd10d2 0x2c14104829b110d 0x3f46b683270d46 0x186c11989570a6e)) (q (w 0x198401982790a0a 0xfec004488794f2 0x86411c855487f7 0x9e431d859092af) (w 0xcc44385050c36 0x141430d88870ffe 0x1646435827e8a0b 0x353a435c6a31a81)))) (q (q (q (w 0x2424695854d0bfa 0x321431b8be105de 0x17f631b886a8a9b 0x298455c8c310ad1) (w 0x17f416884c104c6 0x8cc64282790a9a 0x3592119c0330a0a 0x80c1bb86370c62)) (q (w 0xb2c11889090472 0x14140198c850466 0xb0c1648d408467 0x18dc13c8c850466) (w 0xce3c685050066 0x3aaa119c1091df5 0xc8c1938ea50bba 0x43c38a81090466))) (q (q (w 0xe8a119c0330b2a 0xb460e68d0b14fe 0xc61f816317f1 0x12cc193848d0446) (w 0xb4413c8a5b0212 0x2592260c0330466 0xc0b145058402 0xba428284c08a9b)) (q (w 0x9e411982d11812 0x18343bc42338066 0xc0c22a44c19dda 0x1c37a82f91182) (w 0x18c13c80931dd2 0x134c24782f888ab 0x1152269cb33140e 0x22ec0ce84d30982)))))) (q (q (q (q (q (w 0x42419183270412 0x18fc5a38d8915a2 0x1c5456e80331666 0xb2c57144d38466) (w 0x14160e68d0b074e 0x4242598bf309a9 0x18ac2d886630c7e 0xc0c1d0830719da)) (q (w 0x1414604896715c6 0x8cc3ff803304f2 0x424193423389a6 0x19842ed895689a7) (w 0x14160e1875c89ab 0xc9c25985dd10d1 0x15a601981090646 0x134a2d8c13d118d))) (q (q (w 0x7341d3857f0462 0x134e13c82330066 0x30242d08eb90cc5 0x88a2fec03304f2) (w 0x18b46518999180e 0x8cc2fe8109064e 0x9e42698c0905d2 0x15a479280330ad2)) (q (w 0x3afc18183a08ad3 0x12ba2fec53d1812 0x32e430485490942 0x9e4318862d1586) (w 0x1912315c5690466 0x1c843ba83670bda 0x1ef426085230dda 0x397440b44c19b12)))) (q (q (q (w 0x115468144c18982 0x82443483c10c7e 0x4241918327096e 0x13047758c4309e6) (w 0x36240198ad10c56 0x1ffa22ac56909a6 0x15a426984550bfa 0x8ce01982790466)) (q (w 0x65c0cd813d1ac5 0xc8a22aca5b193e 0x1cc5ed44c18212 0x2410f8bfe89a7) (w 0x163420682748ad3 0x41454042758b1e 0x17b667d8dd50b1b 0x17f6019823303ae))) (q (q (w 0xb0c1c7810919dd 0x17f40eb83a3074e 0x66a119c0330466 0x66a2feca490212) (w 0x33ec07a81971ace 0x3fc6b1462b83a6 0xe9c184889e8ef3 0x3d40e9862b0746)) (q (w 0x21ae0218b4a8c57 0x8ce019862b0465 0x18ae3f3860f0fd9 0x10c0498b3d0011) (w 0x2c41ee802e910f 0xe1c48940ab8156 0x65c443819a913f 0x42474148878212))))) (q (q (q (q (w 0x244e56e8138918f 0x35b24abc0830339 0x8cc01981090d46 0x296e11d8d1692cb) (w 0x38da050c0110141 0x18e469d430d861a 0x29fe31d8dc494f3 0x284a398c2790e61)) (q (w 0x18ec3864a138b2a 0x1a5e2ce86968e1b 0x17ca4dbc1cb136d 0x81458145f38b3a) (w 0x2bb631b8d52955f 0x3252581c3ad1891 0x6bc7084b2583ba 0x2cf60d78dbe9667))) (q (q (w 0x34a25a2c5971a31 0x18dc6b24b478406 0x2d660e9887a9697 0x21ba5adc59f1701) (w 0x16546bf486f83b6 0x1d6e101875a9703 0x2d1a5cfc1a71d59 0x165457b4b478c76)) (q (w 0x11de1d6847695ef 0x231c48989650ffd 0x259613c80330466 0x2f5c0cb8b8b0335) (w 0x2c1413189c29717 0x168417688b69387 0x2ebe3318323187e 0xecc5edc4210fb5)))) (q (q (q (w 0x2ff62d5855d0aa6 0x236e58288db0741 0x27041038219175d 0x2ff43ee49c1864e) (w 0xa6c11884210446 0xd0c25b83a10766 0x1b5c49c89c10cc2 0x14dc17286eb0dde)) (q (w 0x20c4bb804500c6 0xc8c1768c3f0012 0x75c42f8109064e 0x3bdc61e8ce89383) (w 0x2404180471382 0x75c0cf885f187e 0x42419182ed03a6 0x6446298cc09383))) (q (q (w 0xc9c4e08baf8212 0x108c63d49c18212 0xc9c17289c10c62 0xcc13c81090646) (w 0x8cc5c589650466 0x42474180330212 0x1cb2119c0330466 0x2fea211c73b09d6)) (q (w 0x21343038605075e 0x4b45bb46059d7e 0x1cd4152855e92cb 0x157e3df87bb0f82) (w 0xe823e0c9b70011 0xe824e0c3851d7e 0x181631b83770c0a 0x2410f88670b41)))))))))) (q (q (q (q (q (q (w 0x348c1a98049029a 0x2d3c30282ef1372 0x75c08483770c6e 0x33c5038c5c8c0b) (w 0x281e17c80070196 0x2c3414080691cfd 0x16f437a855d1182 0x20343a282a50a36)) (q (w 0x2b4450383290412 0x27040cf81090ffe 0x8cc302853703ae 0x3bda28dc2790066) (w 0x311427586c7112a 0x281c19488690c6a 0x11ec3348ad10782 0x310c77384b70966))) (q (q (w 0x7340cf81090a36 0x18140eb89c103a6 0x146e13c80330466 0x21f461084230a45) (w 0x674092833b0d62 0xc9c43380090106 0xb642eb8be306b6 0x12cc24684910646)) (q (w 0x14d42af85a11546 0x75c0e6819f0212 0x9e429080330c0a 0x8cc28d8be10c66) (w 0x175c10c834a8abf 0x9e44e08323064e 0x12cc242848d0c66 0x75c0e681090abe)))) (q (q (q (w 0x8cc28d85210066 0x1d1c307873e8697 0x3ba42278f1d0abf 0x13ac44986eb0a4a) (w 0x11ec2468c450d8e 0x310c77388250966 0x9e4302851b0696 0x67c08482330a42)) (q (w 0xcc0e981d7039a 0x8040518aae8697 0x28e1bb8637144e 0xe8419185ad17d1) (w 0x368c3318813070a 0x4b43ba43858146 0x1dec30787728a37 0x16b63de87e912ca))) (q (q (w 0x4b437386770675 0x310c7738c450d8e 0x175c5f1835b0b5a 0x18cc290832305b2) (w 0x123423d85351546 0x7340cf83850966 0x4241a580a303a6 0xd2c0c082330066)) (q (w 0x2ebc4e140a38466 0x4241938b4f144e 0x198c32583a08303 0x18b457184310462) (w 0x281c42f8c5d0972 0x1400380cb019e 0xc9c191818105f2 0x75c4f689c10212))))) (q (q (q (q (w 0x8cc13c80a311ae 0x10c3bc40a38066 0x33e08481970336 0x1fcc019c0330146) (w 0x1fca0c0c1db0147 0x10ac194434b83b6 0x13e40ae80c502e2 0x124128826914c2)) (q (w 0xddc1778d2306a6 0xbc40ad41718c66 0xe162f484db09ae 0x1d5a07fc0ff0ad1) (w 0x10ae3c3873b0352 0x1d32218c1a90e59 0x68421845ad9402 0x16742bc44318b5a))) (q (q (w 0x17cc3cd45bd843a 0x24b413989448c0b 0x81c1098cf88cd3 0xb624e802c8e8b) (w 0xe8a24ec9670cd1 0x32ec09146699232 0x14dc2de47798a62 0x1e6c15f83a6901b)) (q (w 0x209654383a29027 0x18ec2cc80dd145d 0x23ca433c9ff05de 0x12762cc82bf093a) (w 0x25044a282351905 0x23cc24e83870b32 0x1276433879b057e 0x22433c2e5121d)))) (q (q (q (w 0xecc53d48699ad2 0x308c5298742921f 0x67c0ed81ef0f1e 0x24b61018df89233) (w 0xe1e1c382b10741 0x2f645f58235014d 0xfea053c59b161a 0x374217810b0206)) (q (w 0xbbc31d859d1d06 0x18e426b40dd93fe 0x13b44e943fb891a 0x360c16c87e91283) (w 0x35ec3448367024e 0x49c19d49658eea 0x1dd4500c3671383 0xb6478d86890d5e))) (q (q (w 0x123478c8f1501ca 0x30643c687bd12ca 0x293a4b2c663192e 0x42c35284571de6) (w 0x18e433083c11e3a 0x82477e8740940f 0xd9c6c182d90642 0x1dd46bd868d1162)) (q (w 0x1e343de8a071832 0x1fcc0f789650c72 0x1e6c019834b033e 0x20147928d8f01ba) (w 0xadc2bc434b9016 0x87419085f30bb6 0xd2c66685798b3a 0x31c21a5cf251b1e)))))) (q (q (w 0x198468445db9366 0x26ce6dc87da92cb 0x26cc503c1a10eb9 0x1fcc558878d0eea) (w 0x3afc191820901ca 0xe3c1748e870db6 0xe8c1d3829b04d6 0x26ce3cd8033019e)) (w 0x29ee34686d917b5 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(10,126455515504777),(18,761196308627398791),(19,7416311777694326096007),(22,72846562074686396581355654),(25,106115153797167),(26,100957481194278136622710854),(48,544755278406032920444406988938),(61,1071971074416189575),(62,1013406134097330321),(74,927837191354318991),(75,132505044336841),(78,136904701304985),(80,114910240563337),(81,123158255820847),(83,9150675063626660593871),(85,435805674616520401644369838214),(90,70427603630808318149271692),(91,309514329630138465305336471574),(94,127242468005662085500534803),(97,100616052637849),(103,12282232991),(104,703177750965524787600633831443),(110,76171477315283913941672119),(118,720663362091032723),(124,824256598612434990),(127,1040432129975246986),(135,9298244511517197738153),(136,11806479192865622130720),(140,6530908598401405993108),(149,9335174031210079281335),(151,1842004685268148230),(156,75264524637588223847489710),(161,842259452384067718),(173,7490215850328657715346),(175,981886983952629915),(176,123709286916303),(178,8043694749126906568850),(184,42041764584034999813546497955484385436),(187,121508719665298),(189,10551947455322220896270),(192,869295344202276911),(254,20771621605575931173666984884758249504),(255,218256548134952),(266,9187550532427431927977),(267,72846267003352858871840936),(274,55012618834602977764950150),(277,1621361843598065703),(281,1135013221251162159),(283,123708011520153),(302,386576056749472643801173466243810168381466),(312,343045836346250684676050210574561551048726),(314,9298240007363049431182),(317,1059696320886729280101571313679),(318,1445681871819456550),(345,98967926202513),(348,1837537373954220104),(360,132504104460445),(361,1080969475564880016),(362,16711557289),(365,17833685210871661313736710),(367,1135043461982617789),(382,1116992773347090489),(383,114859759342597481028821024),(386,279805884750195533073965260814),(388,851279846114009238),(390,134700644655253),(393,86742825904327642453377050),(407,1116998270905163831),(410,7708107968796173888456230609363004),(421,623996742055954216282777419897),(450,41543304053427705141847441148231270556),(451,106114617548957),(457,1080959577744744497),(468,216059672625224),(477,477896845173195353846318374943),(479,13490110599),(482,15503376519),(495,1049431081818857606),(498,856689267197407851383156326406),(499,3099404326940615180298),(500,62871706699349633019265160),(506,9224362949183415107788),(509,133605428519114),(510,1085473625216540847),(511,4575283473772280610860),(516,40213974655494664104585766853405753490),(526,127007687368839),(529,8043483056850581823504),(530,708167595791243854139286085654),(532,8486371572000851640494),(533,8043492068451037167649),(535,9224241334399477915822),(536,5829873772406635765791),(554,8965941866526252703882),(556,1135039611141693582),(563,132505379938449),(570,1080987069898670224),(571,1008923428546789520),(574,309514329630174497402702397472),(579,14295416979),(588,71937727887666724293689483),(589,309514329630138468605683433504),(590,623996742166850879347819470894),(606,12987052816778052313120),(608,12282380447),(617,986376289995858059),(618,75869061338869934805360809),(640,139103053766856),(642,83569393541137),(652,1135030266232520860),(653,85768014356507),(670,623997044361407791257596911796),(678,8043618171440365453447),(680,1076487318628786326),(687,136354878062608),(692,1040432129908031626),(700,621520862088275615748149665967),(702,995401631259631752),(703,8855306445777454497936),(706,76473782579687914745856205),(710,824246703410520199),(712,14508844018487257410519054),(722,13577312604388730871887),(726,5829873772406635765784),(728,932333094467510411),(731,15906513073),(734,74962256293718160435437736),(739,4612203982417885093917),(742,76473782584190413452181704),(749,1013424825862111377),(758,824246703410618513),(759,133055538405577),(760,133056410894537),(761,127005875372207),(766,824246703410528401),(770,127005875372078),(780,1837534626316075062),(782,37783396411922745173442592),(783,8781636581767242719371),(787,1020099166546597742856454406176),(789,136354878668890),(818,213856219643910),(819,100615985488010),(820,8523265057399088996512),(821,213308745809960),(822,220455571390504),(823,224851335921670),(824,224853617901608),(825,3023169),(826,750253929316182053738829234190),(827,3547451),(828,3186959),(829,3481873),(830,1139516820207952017),(831,1765477032278147126),(832,75564763609934842066780294),(833,3416349),(834,123709823811791),(835,3023135),(839,3514655),(840,1950141653927059470),(841,3186983),(842,164380478373928),(843,1044962122311065775),(844,102815008776326),(845,3219787),(846,16711917781),(847,3285357),(849,132504104689837),(850,589322330480304826479157575814),(852,34155991687194967395319822),(854,3383611),(855,3416379),(857,1228883),(858,37478951172067865624117276),(859,3350845),(860,557139818393957665187208216715),(865,3547457),(866,72544330876522007136649384),(867,12765583798204147130397),(868,623996742093050392255105949896),(869,1126033512673501331),(870,11585118278274758623261),(871,224306009833544),(872,179775788908616),(873,826971150172988688578250342470),(874,11806208973589243494429),(875,3383631),(876,3481935),(877,103916131229862),(880,2842945),(881,2842911),(882,3514715),(884,8892402621749313249456),(888,279807093454708262015361998880),(889,95669055742107),(892,198467486580808),(893,36271648864101102483046444),(896,1126015917870137491),(897,76171514204273412018692263),(898,1126033512673812693),(900,1139531116342493384),(901,1126033512673747122),(902,1099011914909311159),(904,16308953235),(905,24181431311140196295327758),(906,16779190503),(907,8781632078167615832262),(908,9298244511517264969932),(909,1842040971433844776),(910,1121529914053157077),(912,3416445),(913,309519165813032273038830600224),(916,29319845686895725909377038),(920,1080969473349263407),(930,71937949280123555516113068),(935,126456052252696),(941,9335174024610325127337),(944,83567246254135),(956,68008276179991720438661254),(968,133053122068510),(971,1071970524325290126),(972,8264925050529462878257),(974,136355885326525),(980,15436529779),(992,716158662213771398),(1004,136354878570574),(1007,133056343687246),(1023,16644980966),(1024,16644882614),(1030,74962330121229600699048104),(1033,132504104468526),(1034,133056410804390),(1036,3383583),(1037,2629919),(1038,1445673074652561430),(1039,8265123232005697019962),(1040,1558330689396105298),(1041,1292568831210160160),(1042,106113610784913),(1043,1292568830941724704),(1044,8264979067335235330075),(1045,3383599),(1046,12986944725439260139551),(1047,5801308950768048777592174132060182),(1048,136901278703788),(1049,1117027414004105366),(1050,8855148803293056737310),(1051,1117024664621293736),(1052,1089998115900416169),(1053,130855844044935),(1054,111610229284998),(1055,1013431426354913487),(1056,116562259992721),(1057,954876934080757899),(1058,111610833289350),(1059,3547423),(1060,100617059221639),(1061,11806425149669892284448),(1062,9335178535360401998001),(1063,1292559484488859662),(1064,12987016787981636935697),(1065,10551947470165694996494),(1066,86441775180659589822799886),(1067,15436529785),(1068,1008911880251637793),(1069,1094477525801844870),(1070,936862533691826311),(1071,100615985512590),(1072,136355079839911),(1073,11806479192865622130736),(1074,14027399318),(1075,6899906540717217251495),(1076,100617260449926),(1077,6752228994339652624518),(1078,2629947),(1079,1013416029701955726),(1080,1918668573440794230794),(1081,19647258394216945615552526),(1082,842267148361449518),(1083,75564800543959785588080774),(1084,3121505),(1085,87971601784974),(1086,3514721),(1087,2892097),(1088,1445708812874547232),(1089,132504104542368),(1090,132506252288160),(1091,69822218374790119299350662),(1092,86446239585456102966550550),(1093,1292586425543950368),(1094,3121473),(1095,136902151200928),(1096,102814874558598),(1097,3383643),(1098,2892123),(1099,2842939),(1100,2580767),(1101,1562817797959680060),(1102,29319845686888028321480733),(1103,1085473624679514269),(1104,9298028310144358809756),(1105,240188478504355576828488155176),(1106,139103322103968),(1107,127007553347786),(1108,120410684342406),(1109,139103322218696),(1110,72846562322398122599637162),(1111,16309248198),(1112,3481903),(1113,1914056233065955342),(1114,19647110820272602746191886),(1115,932332543839166598),(1116,120407194820759),(1117,120407194820742),(1118,1414228693312036890),(1119,136353267761230),(1120,3547439),(1121,1139516820342284448),(1122,136905506521255),(1123,133603213631647),(1124,932347937941610635),(1125,106114953126063),(1126,8781582520977380950175),(1127,213310893555784),(1128,136351656951838),(1129,788217906391629963),(1130,1013412731167121555),(1131,16980582643),(1132,1126006022265520301),(1133,106115422879912),(1134,9224214307851964899467),(1135,56826413423925238221193367),(1136,16712097973),(1137,9224358440635716550794),(1138,788217356300238987),(1139,842269348257251467),(1140,932341340804694166),(1141,136352328237120),(1142,136354475720800),(1143,129666444747635917188628512),(1144,16778911919),(1145,132504104698031),(1146,986402131471908998),(1147,1139547611231699122),(1148,842273747645841542),(1149,16980492507),(1150,19647258394225192422604814),(1151,120407261962387),(1152,8080624277619236593798),(1153,3416411),(1154,1071983718867525774),(1155,139104933011688),(1156,133603213631654),(1157,2744607),(1158,24181431293125797785845777),(1159,581655),(1160,1085494517078286505),(1161,9187564022332975931566),(1162,1139543209829310624),(1163,5050916748228279694518374927663136),(1164,5801363425872433358074260258422863),(1165,9224362949183415115915),(1166,1040432130981970062),(1167,1134992872366907451),(1168,8486340029205837258813),(1169,19647110820264355939139598),(1170,932347939015483531),(1171,8265123215508995563547),(1172,12282151059),(1173,14508844000472858901004302),(1174,1089973376687399081),(1175,1130538209128112274),(1176,8781519474430888452238),(1177,8486340030308973068315),(1178,75564985011400523086422183),(1179,102816619348115),(1180,3481969),(1181,1135030266030686301),(1182,1080987070167130256),(1183,71939129979843309844152458),(1184,8458383848191200402402401539301402),(1185,95669055742095),(1186,623996742093050392252958212264),(1187,716158662750707862),(1188,87421711761561),(1189,37783211921949166198521888),(1190,120410684883144),(1191,87421308977286),(1192,10671546506),(1193,1855518784631537696),(1194,9224214307853307166858),(1195,932332544376094859),(1196,18438037404183536125165574),(1197,113810124955694),(1198,19647258394225192691040270),(1199,8781587041617827709063),(1200,8781487944834846146698),(1201,76169447916702588443394204),(1202,9003105614086855344295),(1203,9298244486775166017692),(1204,132505379938511),(1205,932333094467453063),(1206,1071952929722843179),(1207,1071960626908471438),(1208,1071952929991499918),(1209,1139543212782157992),(1210,1071953479747092526),(1211,1080977169931051089),(1212,1013416029702013078),(1213,132506252443855),(1214,96217938935951),(1215,1080943079768596527),(1216,1076474122610204806),(1217,13893181590),(1218,133605361270938),(1219,599232499111764944048062873734),(1220,127007486197902),(1221,116562125750471),(1222,123709890977992),(1223,133605831172277),(1224,589328978649871918264292065414),(1225,8892402614602286325936),(1226,8855301946026721869968),(1227,74962293218737005958660296),(1228,115462613680263),(1229,100616455241779),(1230,121509726716039),(1231,9224218816399797379226),(1232,9335178535360402260172),(1233,932356186829086879),(1234,1085491219147604166),(1235,1076484020094230688),(1236,7121280982050149761170),(1237,16040878255),(1238,1080987619922919581),(1239,1099011915781652655),(1240,123709354041504),(1241,5111768931521984099508658350850204),(1242,132506252378321),(1243,87421711687819),(1244,1094477526070509718),(1245,15101173920),(1246,83022926962826),(1247,9224466514380846350490),(1248,11584825526706189361181),(1249,1076466426364403866),(1250,12953428128),(1251,16175194339),(1252,136905573867689),(1253,1013397337668722827),(1254,8781582533070666449035),(1255,16309248150),(1256,1085473625149415592),(1257,8458383848191200402402953375744026),(1258,8154384215269987958920),(1259,8781519470032506200206),(1260,1040456322586566806),(1261,8043618171433854951451),(1262,1126020317460406426),(1263,1094498968359362743),(1264,100617461899411),(1265,27808651491856696322809878),(1266,1071983718934585510),(1267,11806479192865420607517),(1268,981886983818403975),(1269,138554371711148),(1270,139104932995265),(1271,9187564047074940551344),(1272,10551947470165694996502),(1273,106115489833113),(1274,9298244511517265076432),(1275,2039913),(1276,1126034609567867050),(1277,29319698112917294823981078),(1278,10551803340134145040406),(1279,16309403835),(1280,11585118260681968443421),(1281,1139547611231781084),(1282,128106460790951),(1283,83565098557469),(1284,12765709902292852490266),(1285,932341341543014539),(1286,16711852243),(1287,1071971074416271499),(1288,29319845736440270149648410),(1289,1085494518957400233),(1290,837770148085809267),(1291,138005018239129),(1292,106114214789265),(1293,1035925232752582790),(1294,139101174235293),(1295,106115422724249),(1296,309517654212968340240143351840),(1297,1720455),(1298,34155069322960886986653713),(1299,9334921798841735151766),(1300,126457931743432),(1301,111225344855148633803726895),(1302,623996742240588306150480822446),(1303,1035928531555958952),(1304,1562802403186180128),(1305,130307229188301),(1306,130307229122760),(1307,106390084321065885076029457),(1308,16711999657),(1309,9224493566767821938869),(1310,136905574195431),(1311,1080992019110232231),(1312,9224493566766748197045),(1313,12765561280205473407007),(1314,76171551124784806201295058),(1315,123708817023135),(1316,87420973490319),(1317,986403780672577675),(1318,9224241334399142174874),(1319,15503868111),(1320,1121528814205984976),(1321,10551893412126692425745),(1322,12323141198251194712143),(1323,34155069322960336895287313),(1324,100617260621971),(1325,128103306305670),(1326,9298280541963484373200),(1327,12282150963),(1328,1139540462862344379),(1329,100615448576138),(1330,12282159242),(1331,115462009970826),(1332,100617260769449),(1333,133605764063437),(1334,15503868105),(1335,1878069771875614780),(1336,4612208486017445355549),(1337,1292601820317450300),(1338,27808651527870649867649046),(1339,940907276419107786865001332785),(1340,134156727894235),(1341,1292646348122275854),(1342,8781442908838840983698),(1343,1099011913835569335),(1344,720663361621205127),(1345,123705729687694),(1346,106115557032093),(1348,34155991687204313848217632),(1349,12765709898993713274909),(1350,14161469587),(1351,544757697290793403921059741836),(1352,106114953052320),(1353,14094164121),(1354,139103053611165),(1355,132503232192657),(1356,133055538430150),(1357,132506655146185),(1358,1085473625686122641),(1359,1121527164602958025),(1360,1085498367919333552),(1361,139104530219221),(1362,13289054361),(1363,1135039612752502985),(1364,1094475326778867880),(1365,116009685147786),(1366,869293696008683665),(1367,76473782579687914745594029),(1368,123708950970513),(1369,954863736786722952),(1370,1035937327380496551),(1371,7121168378859754864656),(1372,1139516821147566234),(1373,75566792792319196128297106),(1374,29319845686869884500394006),(1375,9224218816400803995787),(1376,720663362090942603),(1377,9039985566143269421200),(1378,7822230223157177032840),(1379,139100906021032),(1380,121510733349021),(1381,132504104468625),(1382,15503450247),(1383,71939646596776408078729384),(1384,127005875232903),(1385,15503794326),(1386,75264524673627467636146349),(1387,100067437764751),(1388,15503646855),(1389,106113409425553),(1390,16712081639),(1391,16712081609),(1392,5111783787408652625982783657197736),(1393,73148498426729119549341864),(1394,1094495670428213395),(1395,11806479192865622065184),(1396,842273746773524627),(1397,134706416558269),(1398,76473708765686720051503284),(1399,139104932429992),(1400,15101173963),(1401,76171514204273412018962632),(1402,8892393620597372199057),(1403,5050916748228279694518374927654944),(1404,9335178535360200933549),(1405,10551785325185745502233),(1406,136904634417358),(1407,121510263660744),(1408,9224466514930870706330),(1409,9187564047074537840816),(1410,106115422879917),(1411,8966153550553756844200),(1412,6715326495144419672203),(1413,716158662750642318),(1414,127558852821199),(1415,1090001967211135142),(1416,16980582613),(1417,134704336044232),(1418,113809252556943),(1419,9187564044322335940742),(1420,1139547611365736648),(1421,9224218816399394660499),(1422,133055538389193),(1423,8781587041621250498699),(1424,67706967134352091976499344),(1425,1842034374364004401),(1426,123705595469969),(1427,9224493566767822184658),(1428,1126036812349587669),(1429,9298280541962209190092),(1430,16308682899),(1431,8781582533071002132619),(1432,1071976571974787222),(1433,2398346971400487747601),(1434,121510196502728),(1435,1126033512672960563),(1436,1661881594719895584),(1437,127007485673606),(1438,2398328957001978265617),(1439,136905574113449),(1440,626472622208523625060424384684),(1441,1589832797848731696),(1442,596758433196655324194147631256),(1443,9298276039460415529129),(1444,75566829690313690879967366),(1445,626472622208523625060424384689),(1446,133605361311945),(1447,16980492475),(1448,16980582581),(1449,16711950496),(1450,132504104632497),(1451,1126031863674683566),(1452,106113543643278),(1453,936862535235526815),(1454,824246703410585742),(1455,97318457401482),(1456,12765561280206010277917),(1457,13892763783),(1458,2140056523923073073162),(1459,716152614832693382),(1460,8781519470032237764750),(1461,4464548965583463874585),(1462,851283145454321821),(1463,103916399558813),(1464,123709890822301),(1465,123709018407069),(1466,133606837903547),(1468,309514329630133965006056054801),(1469,8892402596458196713614),(1470,8781582535272575656075),(1471,69520872399639044158505094),(1472,75264524642109965081100456),(1473,75565944327644803971047562),(1474,1013430876330262673),(1475,106115020095645),(1476,1121529913046163637),(1478,87971601760391),(1479,106114684543121),(1480,1040428282691272873),(1481,7121294495598079500455),(1482,1126003273486385299),(1483,8892402629995650326701),(1484,130306960498860),(1485,85221950218374),(1486,10403111055),(1487,3579078221848289452046),(1488,936862535503716487),(1489,1139531116342476954),(1490,15975704609030874193934),(1491,1094498968963530930),(1492,113811198722191),(1493,1657454962584191024),(1494,13288923274),(1495,6899906534119207854235),(1496,8265082710607321956496),(1497,9298023808193931911324),(1498,75564763632450092297044119),(1499,87421309042826),(1500,98416425255046),(1501,9224358440085692678298),(1502,130304208887976),(1503,8781487944834846253198),(1504,14698070163),(1505,133605831172274),(1506,131957301805227),(1507,8966135553747634798738),(1508,70428415436174596618125454),(1509,71937949280120804455039111),(1510,127005875363990),(1511,936862534161784971),(1512,71939609680754869359984774),(1513,11806208973588706598929),(1514,67707557569739948162424879),(1515,102815075917971),(1516,127008761307302),(1517,1504315530608689166),(1518,127007821758663),(1519,8523413689381267292294),(1520,16980533486),(1522,95665095450673),(1523,594283158208386356740013293710),(1525,15503843478),(1526,1071984270166843558),(1527,116562125750422),(1528,15638012054),(1529,599232499111764944048062873743),(1530,986391685037899935),(1531,96718677547955175890878481),(1532,824246153319137418),(1534,61151262720243032316276603809379516430),(1536,16779190479),(1537,8486511180284925698087),(1538,9187564047074940698790),(1541,1013431426086076573),(1542,123708950970525),(1543,9335178522163913654445),(1544,71939129979843859599966346),(1545,121510666264714),(1546,1859699),(1547,71333560143779537324466315),(1548,927828394320977935),(1549,13577312602188029493265),(1550,279794095989311702883513843726),(1551,106115020071065),(1554,7600923311624432263215),(1555,7600923336362504347663),(1556,57128607958316401283940490),(1557,788217906391621767),(1558,842272098110234792),(1559,9224218816400669794443),(1560,133055739748507),(1561,1085464278964977830),(1562,87421443252359),(1563,75566645218362758362513550),(1564,1089998668676251814),(1565,990912328102273178),(1567,12282093703),(1568,102815948431406),(1570,9150566928848098377817),(1573,1130531065322496166),(1574,623997648824227515585594343578),(1576,87971601817747),(1577,11208409223),(1578,96217939001479),(1579,100617260753031),(1580,109411206029450),(1581,109412078534791),(1584,9298172442926768193692),(1585,98967926169768),(1586,1139547611231781052),(1587,6715263404610951700495),(1588,8781492448434473623694),(1589,9335178535360401997996),(1590,1135028616763613340),(1591,945855987910377618),(1592,123709286916241),(1593,1071953480082710663),(1594,1085466478122492072),(1595,132503232192687),(1597,76171514204273412018700455),(1598,824256600223375531),(1599,9224218816401005437067),(1600,12987016787981905813536),(1602,139101174456496),(1603,9187564045973885362352),(1604,1121528814205984944),(1605,132506252443860),(1606,9187564047073665196177),(1607,1085495615516033054),(1608,1103505617925578959),(1609,73148498570860252624437448),(1610,123705796829329),(1611,16779108559),(1614,1368199),(1615,824246153117843594),(1616,5829855740962542395422),(1617,134704335896755),(1618,1080981022584717456),(1619,8855450586257318068368),(1620,134702456807590),(1621,136901681406102),(1622,123708011454494),(1623,100615448510598),(1624,128108541395150),(1626,139101174358189),(1627,1071953480082833547),(1628,1089973376687440038),(1630,8892344068353730928655),(1631,131956831314032),(1632,842273746303697030),(1633,9298280541963953766569),(1634,16711753927),(1635,16711827657),(1636,1080995317645164591),(1637,75564800543955386132258950),(1638,16779108527),(1639,76171551016680268504449117),(1640,106115422748829),(1642,8855364996965891448886),(1643,136902889504949),(1644,106114953126033),(1645,123709756276893),(1646,12987016787981637378080),(1647,76171551124784806201032882),(1648,37783211921949165929889821),(1649,13577312602188029632529),(1650,139101174407344),(1651,1139516820409385128),(1653,72846562218811482409656486),(1657,16175194158),(1658,1035941177415876742),(1659,16711819465),(1661,824246703410618515),(1662,7084252339176946802713),(1663,8781442908837834277003),(1664,16309403867),(1666,8855450582408893153424),(1667,824246703410593945),(1669,106115020087453),(1670,824254949747736714),(1671,8265069165717538734161),(1672,1121523862846480534),(1674,8781442908838572474502),(1678,132504104698036),(1679,981870484633411611),(1680,12282380441),(1681,1094478076094898346),(1682,9335178533709792370861),(1686,842273747646120104),(1687,106115422871725),(1688,1135041812513841332),(1689,106115489980585),(1690,619035913590084008211354206364),(1691,623997044472097268399620202696),(1694,16309248135),(1695,15089576277628300705802),(1697,1085463728873414798),(1698,75564763632450092364177562),(1699,6899906541816393212058),(1700,7121285486199533084817),(1701,133603213631623),(1702,842273747176317063),(1704,138005421383891),(1707,13577853039091116277777),(1708,824256600088961162),(1709,9298262511619103187123),(1710,6899906541816393212043),(1711,100617260589203),(1712,846779546565165203),(1716,12282380435),(1717,127005875388591),(1718,1040434330542112918),(1719,16712081577),(1720,127005875363999),(1721,1139513522210095258),(1722,9224218816400804126867),(1724,1139516821147631786),(1725,86446239585456102966550542),(1726,16242229430),(1728,1491059),(1729,539789007449265799106931187726),(1730,1884275),(1731,1982694),(1734,16644980918),(1735,1982585),(1736,711654509138894875),(1737,6862891406993494630427),(1738,1982646),(1739,1008885483583037465),(1740,225322920576877649162462814225),(1741,139101174407328),(1742,2031731),(1743,2031858),(1746,133606300934345),(1747,133605361328329),(1748,133606300934298),(1749,279803768724178316658479456278),(1750,12322780866295170981919),(1751,79170139185167),(1752,11806425149670160719904),(1753,11806208974138932191257),(1754,84122774159498),(1755,8265069139324829949967),(1756,23878056036510077672480790),(1757,10588994098295986184221),(1758,76171514199768712946778284),(1760,11142869348493644128270),(1763,1076485117055426698),(1764,9334921794992437723281),(1765,86446239720618525129564192),(1766,1013416029702013070),(1767,1288112508703596570),(1768,8781582520977380950155),(1769,716156463190515850),(1772,9187573055923462873297),(1773,1071953480082833423),(1774,16779190447),(1775,15200626076827052007456),(1776,123709286514833),(1777,76473745672679621186027665),(1778,1139547611231649980),(1779,106114684543129),(1780,106114147680413),(1781,14020088509750865256508),(1782,123709286899872),(1784,950361788171845811),(1785,139103322046624),(1786,69292378575947752997978706248991203359),(1787,86441553765684210439553055),(1790,123709823328401),(1792,120409073868934),(1793,623997344747949569275357003930),(1794,102816619585650),(1795,1094477526070345866),(1796,5821670599716483247289810708561946),(1797,14508844000472858901004305),(1798,19646778733835032893505553),(1799,136354878406714),(1801,7600761188634916823101),(1802,1121528813870096557),(1804,1121531013698519208),(1805,1121528814004240556),(1806,9298262516566905512115),(1807,1130540411976999095),(1808,279798327561762288055447969814),(1809,1040432130646196270),(1810,10551893420373096783894),(1811,139104933027954),(1812,113257281757265),(1813,16712106089),(1814,9150404794861318774800),(1815,126457663111246),(1816,1884215),(1817,1884342),(1818,126458871070816),(1820,34155991763780352463994912),(1821,9298167940976811344081),(1822,9039710828422380069000),(1823,6510814431904284138174343830298638),(1824,9298239962829606625341),(1825,1288116356994252814),(1826,8855419025868774957083),(1827,279803768724178326555694850080),(1828,126456052187152),(1829,136349105971216),(1830,136354073067610),(1831,138555109589116),(1832,2031671),(1833,2031798),(1834,1657461559653957680),(1835,1585388571379499040),(1837,133603213631641),(1839,138542827675707),(1841,85766269542459),(1842,16980582514),(1843,79169199677487),(1845,136351656935452),(1846,8966158054153384263852),(1847,1657452763560935472),(1848,9334894775044209442970),(1850,981871590655615111),(1851,136349106462736),(1852,23878388113937700028153887),(1853,195614173281016867888986054670),(1854,1035941177416278155),(1855,136355683876942),(1856,1491065),(1857,133603213631638),(1858,136904701280428),(1859,133602945179801),(1860,62870046285209169762017416),(1861,9298280526017612669107),(1862,702640713217089569),(1863,131945757810735),(1864,131947905556559),(1865,131955220553809),(1866,9150512902143969075257),(1867,871584749912701461206173081632),(1868,136354878177310),(1870,66498041301226114029617291),(1871,138553095626845),(1872,1121529914053157045),(1873,7084252339176946802719),(1874,1130536013191979181),(1875,10551803340134145040398),(1881,139101174456480),(1882,131951059410991),(1883,9224466535821725835442),(1887,1080963428250927248),(1889,100617193595030),(1891,8855364976073895190575),(1893,10551974491763392094230),(1895,136351925583930),(1897,130874263591456147300016160),(1900,864774697848676383),(1901,711652310518341665),(1902,8781690634858644422807),(1903,136355549462640),(1908,871584748658467005220858331168),(1915,871584749913088801011032358944),(1916,711652313672720417),(1919,1089975026156232870),(1921,1121523864725569715),(1922,133606166716623),(1923,132504104444049),(1924,86867928424473),(1925,106114483200145),(1926,869293695404581009),(1927,623980117333627604528285425809),(1928,8965959893569615552647),(1929,12282151047),(1933,5801279234161443803717103689916438),(1936,1884281),(1937,136905238569127),(1938,2031846),(1939,131407277777106),(1942,1720343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c946c780dd1365 0x19a41d349b38696 0xd2e792834b1366 0x1fca334c0a30f35) (w 0xcc1a589b383ce 0x26b45224a878f36 0x12ba2abc557095a 0x1fcc2ab854b0bbe)) (q (w 0xc9c26a8663192e 0x15fc10c83210472 0x2b4c1d844d5874e 0x2dde26487e88aaf) (w 0x29b41d84b8b9206 0x12dc4dd8bdc94db 0x3c9401984d497c7 0x2a1c6c788250f36))) (q (q (w 0xadc2f9434b8696 0x15e41a58f25101a 0x2024792834b199a 0x6060c0879a8697) (w 0x18c65e89051831 0x2a9c1d844d58b2a 0x1cd4032817a8af3 0x1aaa406c7b70ed2)) (q (w 0xc0417185810d3e 0x191c322823f0802 0xcf40b4816701a2 0x1d741b38a0109da) (w 0x3463f4880b0eea 0x1a0c35787211a3e 0x59e3de8d7b0d12 0x7b40f784d50f1a)))) (q (q (q (w 0x17142d183110cd2 0x26cc0c0819f0f36 0x59a0c0c79b0066 0x2b2c26a878d0862) (w 0x168c18886690186 0x34040c0879b0b8a 0x6040678de90b2a 0x165406e810f1a02)) (q (w 0x3761a58d9f1e4a 0x37413c849d0ffd 0x37415f85f30696 0x2d2c58240dd8696) (w 0xddc31b842f1682 0x6060f787f282cf 0x28ba171c4f90709 0x1234171430194d2))) (q (q (w 0x6d439742e38c66 0xd2e21885ad0eca 0xe163f8860f0fed 0x1e1a200c8cb0931) (w 0x2462218cd911a3e 0x20343c0449983ce 0x2d3c0b88166893b 0x19a40f381db01ba)) (q (w 0x152c0258a6682cf 0x13e417184db09ae 0x1bf20b8c633091a 0x160c2b082110d26) (w 0x306c2d48281001e 0x22c4486823f07c6 0x3664007ca571272 0x4dc34682a50892))))) (q (q (q (q (w 0x1f6c3c6875d0e82 0x1fa46e588051012 0x325c60c87bd02e2 0x1e6c6cf8be10c66) (w 0x79c0f681ef02ce 0x1904188819f03b6 0x19a406e8f250a72 0x84650c8dc882cf)) (q (w 0x11246cc800f0d19 0x1fa46e58eb51a3e 0x1f6c3c6875d0e82 0x5c41a588051012) (w 0x14e432083110186 0x2f840678c190f7a 0x325c0b38eb30f36 0x367c31986691e4a))) (q (q (w 0x16dc32e400f81ba 0x143c1c5852f074a 0x30c108800e8187 0x59c6cd8d9f0c66) (w 0x16f2007c0dd0cd2 0x2f845a78537125a 0x374792800f0b3a 0x16545f08d9e801f)) (q (w 0x374792800f0187 0x3761768d68801f 0x1e0a0b3c213196d 0x7d20b8ced91db6) (w 0x84605980af00a6 0x1f2a171c1c30e6d 0xa344fc438b8c1e 0x26ac4d78cdf1212)))) (q (q (q (w 0x135a1d2c63b05de 0x39c226ac4db108a 0x158631b835506fe 0x24222c0c1a70f19) (w 0xdec1bf82070426 0x39c22d6c24d1a46 0x267a2b0c5610496 0xd6c4ae45b7827e)) (q (w 0x1a4e1ac8353047a 0x212a13ec27d0731 0x2ce42d5469f8d86 0x1bd4311869e8d57) (w 0x1a7e15185270d56 0x18942d586731095 0x1d4a37ec2a30c42 0x3a8c3c142e385c6))) (q (q (w 0x132424b83e6901b 0x1acc50843e78996 0x19e433544cb826e 0xa9c1ae800b00e2) (w 0x214c64082af0556 0x1bac1cd839713e2 0x1b9c44986c3108e 0x10ea005c1370992)) (q (w 0x188c2d540718b3e 0x12142f2435d8736 0x6fc0d987648c47 0x6cc3e6466b901a) (w 0x1f140d987848cf3 0x209601580ac901b 0x26fa422c36116d5 0x20442f49198c76)))))) (q (q (q (q (q (w 0xbc42498ba692bb 0x267e254817e8927 0x33d24d5c1c91a0d 0x2c7a4dfc495075a) (w 0x1d46a149f9809a 0x299e2cb843a94af 0x18724dfc9bf0965 0x59a534c4e906c6)) (q (w 0x101c4cb41678576 0x101e38b84330756 0x166415d82130525 0x261e5468986950f) (w 0x17a2565c9690865 0x1e32065c0cb019a 0x7143954b1f830e 0x6f439b4b39838e))) (q (q (w 0x217a0dece8d0ed6 0x187a5a5cbf5008a 0x37d230fc59708c2 0xcea5d3c6af06c6) (w 0x258252fc6b114be 0x2fa610d808b0b3e 0x2fee3c681af0e81 0x101a5ffc63d0cc5)) (q (w 0x54c4ab44078b2e 0x30261268358980f 0x18c41908c6d147d 0x17ec3114c2183ce) (w 0x188e02384388bf7 0x12ca611c5f70c59 0x310e0b08c3d890a 0x20f2623c3ef09ad)))) (q (q (q (w 0x674624c4dd091e 0x313e08488bb0966 0x2f0262eccf708e5 0x56426e4bc18206) (w 0xf5c1e343ef87de 0x1044326871898bf 0x311e62383f48c9b 0x3304177815111b9)) (q (w 0x2e6e0668b9a98f3 0x12dc2ee85490651 0x12426c4c838966 0x17f44434c9992c2) (w 0x221e075875c8bfb 0xec2459c2a51165 0x133c21a4b4d969a 0x326e1dc88aa899f))) (q (q (w 0x31b2659cd370c59 0x1caa65dc1e111ae 0x41c5404cc18376 0x334e4c6852a9503) (w 0x337e0db81c10e59 0x2cb2674cbd70011 0x33043a54b2d8202 0x1d0c0e0875e9983)) (q (w 0x24079896a99db 0x25ae5ee88ae81e7 0x1eb2677c32b0f55 0x338e3d1873319c6) (w 0x28a2678c1d50a59 0x340e38e8cf9890a 0x342624f84a50bcd 0x14b2689c1db0a59))))) (q (q (q (q (w 0x9345bf4d1796e2 0x346e0838b8c9a33 0x28a2693c3d5095d 0x1c8c3cf4d29893e) (w 0x2dda695c7b10f5a 0x1eaa69bc6bb1126 0x12cc2ee8e510646 0x12cc2e8862d1a73)) (q (w 0x121a69dc531031e 0x31840b18d418202 0x2edc43283b09a87 0x14a46a185090276) (w 0x399c3cd4bb78816 0x33026a1c29b052a 0x4247294cc199be 0x2edc021819b19bf))) (q (q (w 0x34ec294863b0c66 0xcbe19787a0976f 0xf5431485d1095d 0x308c1d84d4f87b6) (w 0x34ec2058bb71a9e 0x6742488c58976f 0x2edc4a884b3096e 0xfce20283f298b3)) (q (w 0x1eea69cccdf1a71 0x28a269dc79f0c2e 0x31b46a9ca5d1aa2 0x355669c85290c66) (w 0xa544b8826d05ad 0x1ab44a94295809e 0x146c3f44953867a 0xa5411e895312e3)))) (q (q (q (w 0x1440b44295923e 0x254c11e804f0eea 0x1af43418971123e 0x247c14a8393072a) (w 0x1eac3b087bd1396 0x18ec33084e31aaa 0x7540cf863307e6 0x1f345db8c5903b6)) (q (w 0x3544259416983b6 0x5a669c81690326 0x17441e38c830c51 0x5a408484b3096e) (w 0x31b462c80031a72 0x340c72941698c66 0x65c63084730212 0x31b40b485311376))) (q (q (w 0x2edc62c89cb0c66 0x154c6a7880082d3 0xf6c1ea84af0bb2 0x4244da8473052b) (w 0x14242868531032e 0x31644e58169039e 0x2eb20b4c661176e 0x354c7294393940a)) (q (w 0xe56294863318da 0x95c36f822d0cd9 0x125c2408ae705fe 0x202c116c3970c8a) (w 0x1aec19d833d0176 0x206435787211716 0x1e3468f8d7b0d12 0x1ef42e28257923e))))))) (q (q (q (q (q (q (w 0x12da17fc6330c76 0x1f6a00dc01b002e 0x1aec40c87e91bee 0x1e3474783f38732) (w 0x18c41c989610f36 0x120648f819f0cc2 0xcf424bc3670ee9 0x347c44486890d5e)) (q (w 0x25841c986308cdb 0x1b321c9c63b0cc2 0x9043f4877505b6 0x1644106820b047e) (w 0x1a243578d1f0502 0x3ad46bd868d1162 0xe4c3cd8c190f56 0x7bc405819f0f1a))) (q (q (w 0x18ec31984810f9a 0xcec05d822c8417 0x247c05dc33d1716 0x206435d87210d5e) (w 0x347c6bd820d8d12 0x95c3e6422d8f1a 0x18c00d809103de 0x67c31985c50416)) (q (w 0x138c1ca8e530f7a 0x350a105c63b02d2 0x1aec19e8ae7047a 0x8fe34488190d5e) (w 0x90611e86b90a39 0xe5c74a80671c59 0x12cc23d8b8b0d7a 0x347c11f888901ca)))) (q (q (q (w 0x11ec69b4257923e 0x7ac17e8c6f072e 0x198448f82ff04ae 0x1e3468f819f0c66) (w 0x1ac43728b7684af 0x19c39642db867a 0x35ec16d83670eda 0x1ae411e8b8b0d12)) (q (w 0x31bc23d849f0a3a 0x95c3e681ed03de 0x67c31d863309c6 0x95e3c68d1f000e) (w 0x7b45c5847b18dd 0xbfc6bd87cd0d12 0x1e3468f825700c6 0x202c003819f09c6))) (q (q (w 0x25b416d42578c66 0x12cc25b847b140a 0x3064444879b01ca 0x247c3c68d1f047e) (w 0x127c12082da847f 0x7ac637824188f6 0x247c1168631047e 0x18cc33085c509c6)) (q (w 0x95c003863b033e 0x31ba11fc78d1a3e 0xb6e00381ed1aa2 0x1f341168063047d) (w 0x18cc2e284e305b6 0x18cc4058257033e 0x5a431d820b0f7a 0x177443083288417))))) (q (q (q (q (w 0xca211fc4b3096e 0x12cc00485dd193a 0x1e6a12bc71114c6 0x7c2068cd1f01a2) (w 0x59c52b8577115a 0x1a0c357872101a2 0x22243368689047a 0x8fc07280fd0f1a)) (q (w 0xc4431986610b8a 0x3462d1819f04ae 0xb6e29486331aa5 0x27d416d80d11015) (w 0x14a43198c6d0cc2 0x12ca068c1690416 0x83444480e50482 0x138c48f822d00c6))) (q (q (w 0x347c31d86330b8a 0x174c610422d8f1a 0x1f340078e1f0c5a 0x67c12b8633045a) (w 0x18cc0b480d11016 0x34631d87bd0416 0x32f43c68a7b0849 0x82e237843d0c76)) (q (w 0x2444b0854f1a11 0x8b631d86611772 0xa6c5c8802d0245 0x153c65b424195ce) (w 0x1f344d482bf1a12 0x206411e86bb0482 0x1c63788890cda 0x1984105879b045a)))) (q (q (q (w 0x28a44dd899d094e 0x11bc31d84b301ca 0x12bc1d98c6d0f1a 0x14c43198c61093e) (w 0x1cb2116c16901a2 0x1de2120c1af034a 0xd2c12087cd046e 0x129c0b4878d045a)) (q (w 0x14c423789bb133a 0x18cc0688c6118da 0x1e6a116c6331016 0x1084031806f13ae) (w 0x8f436c87cd0fb6 0x2224336868d041a 0x836405878d1a3e 0x1e6a11bca070f19))) (q (q (w 0x95e031806f16d2 0x1f6c12b8a7b0319 0x3c44d48d090a9e 0x1dd40d287cd046e) (w 0x18ec1d980e5041a 0x138c2e286610c66 0x8b4239878d1a3e 0x14c421e89bb02d2)) (q (w 0x127c51484af0966 0x18cc0688c6118da 0xafc57387cc845b 0x87414986bb0536) (w 0x19b43cd8819047a 0x19843c6820b1112 0xd2c405863b0f7a 0x1dd2105c63308de)))))) (q (q (q (q (q (w 0x11cc1068237846e 0x1ef411680fd0416 0x12bc25983b301ca 0x318421e849f1452) (w 0x31b406885311376 0x18cc33085c509c6 0x2002068c1690c76 0x27d45b8856f154e)) (q (w 0x34431986610a52 0x82c4da85308417 0x3702105c0d10a12 0x1094398868d1162) (w 0x5c4b0879b1832 0x43454f8003193a 0x331425784910bb2 0x19840728b711ca6))) (q (q (w 0x7943c681e10c76 0x82c0cf80d103ce 0xef4400420b82d2 0xf5c5b8420d96e2) (w 0x12dc2e8820d0c52 0x82e068820b0966 0xa52106c1370991 0x82c2988b710cc2)) (q (w 0x1b8c106420b81a2 0x18ac12bc9f1045b 0x12bc072847b0f1a 0xf5c5f8856f0ace) (w 0x67c29489f516e2 0x14244da853109c6 0x20141b183348527 0x1c8435d87cd1012)))) (q (q (q (w 0xa564f886891032 0x1b9c4238a530e81 0x394259847b041a 0x1f6c3f48137052a) (w 0x18a40728bf0852b 0x331c23d85d104ae 0x2dcc1e482950fd2 0x14a40f381e50f1a)) (q (w 0x34414984e3033e 0xb6e330863302d2 0x211c0c680670abd 0x10ac09b820d0dce) (w 0x11ec2ec82950aa6 0x39407e800f0fb6 0xf544328d4f095e 0x198423983c907b6))) (q (q (w 0xb6c298878d18e2 0x82c286850909c6 0x18cc0b480d10526 0x1ef4319880b0cc2) (w 0xa6c0fe40d18c76 0x145420584110b7e 0x18c457b8cb1093e 0x1d541b18b6b0fc2)) (q (w 0x138c3eb87d50f8a 0x34431986610b8a 0xd8c5b541698b46 0x1fcc3e688090eba) (w 0x8fe084823e8417 0x1f343a084470935 0x6c1e342958fe6 0xb6e084885f096e))))) (q (q (q (q (w 0xbfe3d286170fcd 0xa6c16d8335852a 0x127c28a84110b7e 0x82c52e856f1452) (w 0x5b433084e313ea 0x7340e481690396 0x67c31980d10a32 0xe4e23b8e3a82d3)) (q (w 0x34428c81cb02d2 0x29dc43141698c66 0xd8c33086bb0e3e 0x29746a88cb0872b) (w 0x10ac11f8e528857 0x8fe319866113ea 0x127c4db894f0965 0x8fc205851508ee))) (q (q (w 0x34428c81691a36 0x5a6319880b0c66 0xcb452988190729 0x1f344048741026e) (w 0x8fe3f4878d0f56 0x10442df829b0669 0x2974658849f0a2a 0x285c11fc7db047e)) (q (w 0x67c33084e313ea 0x3440b481f70c66 0x297423d8cb0865b 0x1f54271827104ae) (w 0xcd6316800e84e3 0x3ac25987a30ba2 0x1e143aa827101ca 0x5a4068863b0fae)))) (q (q (q (w 0x9c6319866113ea 0x1e343a0813714a5 0x1fcc77486f5108e 0x10ac4fa43958fd2) (w 0x9c41ca86330cc2 0x138c0cf832d03be 0x3441c981690a32 0x138c11f42718c66)) (q (w 0x2164330839313ea 0xcb650b820a847f 0x5a4271823f0856 0x1984068839313ea) (w 0x2e1c5aa423f8c66 0x1d646cb8788872b 0xe542df44739df2 0x9c411f889f13d6))) (q (q (w 0x198406883930a32 0x8fe319880b0c66 0x19844fa842b1ca5 0x2dc3f942718c66) (w 0x3943c687e90727 0x102c28a849f0966 0x18cc0b48271087a 0x20343eb427181a2)) (q (w 0x10ae33c87f2872b 0x1e32240c1b30f8d 0x5a413884a78856 0x127c646416981a2) (w 0x15c44708cb1040e 0x27d4271832d14ba 0x8fc0b486330cc2 0x28f4105427181a2)))))))) (q (q (q (q (q (q (q (w 0x12942598a2901fa 0x102c2368515093e 0x18cc271816904e2 0x3c1c405823f01a2) (w 0x18cc0688519047e 0x1d04157829482d3 0x82e3f487cd100a 0x72c4db8d1b0011)) (q (w 0x1d02105c7db0416 0x1fcc3e6823f838e 0x82c0cf8d1b0f82 0x18cc0b48519165a) (w 0x1acc5c5420b81a2 0x320455e86ed01ca 0x1fa44028137088a 0x9c63f987db0f1a))) (q (q (w 0x9c2196c4810f0d 0x5a4271820b094e 0x82e319880b01a2 0x18a2138c7c112ed) (w 0x2ff4729855d0b9e 0x42415285ab1b82 0x65c3a0879b00c6 0x4f44db88d31582)) (q (w 0x1b5c49c88050012 0x1bd437586ef1182 0x346c3f982710a4a 0x9c63308b2d039a) (w 0x12cc449847b0419 0x2dc29280e50dd6 0x1e343f48805088a 0x138c13887db0fe6)))) (q (q (q (w 0x15f2138c6330a32 0x307c78582070052 0x1d0407b85048053 0x2409e89b7032e) (w 0x67c5968d1b0fe6 0x1d7401487408903 0x1fcc3c681ad0362 0x1464138819f0902)) (q (w 0x5a4105880b0c66 0x18ec3de863301a2 0x1d4c0d087828053 0x6943ba40d18ed6) (w 0x34606881698f1a 0x686404800f1d01 0x240e38c350e81 0x65c09e813b0f9a))) (q (q (w 0x22120e3c19f01ee 0x1472105cb71039e 0xa452387151a52 0x1c54792427198da) (w 0x2d843708bf68903 0x1f34282c7750e82 0x764514847b0fd2 0x26d46308a5d033e)) (q (w 0x1e6c27184811a06 0x202c63680291bba 0x82c13845298416 0xb64704420b8a52) (w 0x6946c18df70a53 0x36443c6877500de 0x37743cd454f86c6 0xa43ed854f0abf))))) (q (q (q (q (w 0x1fa43e6820b09c6 0x132476986e68acf 0x67c0f78a2908f6 0x340c4da8c6114ba) (w 0x31b419c8d910342 0x159c6ee879b09c6 0x202c3f4820b0052 0xd8c15083f28acf)) (q (w 0xfce3c687cd0e82 0x67c0f381e51016 0x26d42cc85310f36 0x2072149c5090526) (w 0x274a2becdb301d6 0x1a2435785dd917a 0x82c14985668c57 0x7f653481fc8417))) (q (q (w 0x1452149c01b0011 0xa4a2b3c3ab075a 0x399c14a4293827a 0x14640e587e9052b) (w 0x37743cd87db0416 0x7f43f9466d8052 0xa433141fd8b8a 0xa5614a879a8cf3)) (q (w 0x2d400d80f719e9 0xa6c2e182950162 0x16546ee85a303fa 0x102c20884130fd2) (w 0x19e44e387050a2a 0x1f6c10585670cda 0x8fc3f940b58052 0x26dc6e9875c83fb)))) (q (q (q (w 0x1fcc0fec1fd038a 0x2d41058b2d0a32 0x70439e40b58f9a 0x2d211fcb390eb2) (w 0x202c105851905a2 0xa5642c83f2816b 0x1e6c168c0291bb9 0xa5610580b5052a)) (q (w 0xfce3eb861d0fc1 0x1af46478ba70fe5 0x238410345a395ce 0x23b430e88088cdb) (w 0x1ace1b184e314ba 0x4dc19d88ef0d61 0x1c742f2878d05b2 0x102c28a849f094a))) (q (q (w 0xd8c27186b3087a 0x16fc14d85a28d67 0x1454205841113ea 0x168e35985350e0a) (w 0x1ace3c48a690f25 0x37dc3f98ba70d11 0xfce1b186b307e6 0x1e6c160821d19d5)) (q (w 0xce42718a5d07e6 0x1e6c16085f28d67 0x102c28a871d07e6 0x82c01484e30d66) (w 0xb1c33643f3816a 0x10442df8997059a 0x14d438285150816 0x159c01485a307e6)))))) (q (q (q (q (q (w 0xa5614a820b016a 0x1b94423827b10a5 0x9ee09b820d0dce 0x28a43cd847b0f1a) (w 0x138c14a85950b32 0xd8c10580b50ace 0x1e3214ac7cd0fd2 0xa5421582cd816a)) (q (w 0x1ab42ee42958416 0x37da1f9c6bb0d7a 0x294a2d1c6bb1032 0x1ba22eec4471116) (w 0x2b6468a466d8816 0x225c19e46b3843a 0x38ea36fc137041a 0x2d52374ca5d0e3a))) (q (q (w 0xafc2f947c191c2 0x1e8c406c2330f36 0x21863f987e10c22 0x218e5428a9d0e65) (w 0x218a456cf070e8d 0x17744568611101a 0x146427187f310c2 0x20362ca810f026e)) (q (w 0x184443182331025 0x67c3f981b1115a 0x14642ca810f101a 0x20360078800821f) (w 0xb3c3a0410f821e 0x11ec1168df69027 0x19b42cc8a290f36 0x1fcc3ed85dd1026)))) (q (q (q (w 0x8b609b856709c6 0xb1416783bb08e5 0x1c1428a866d0596 0x38642f142cf8a6a) (w 0x1e6c24880331352 0x16645148883113e 0x8b40cf87f3059e 0x1ba429a87050a2a)) (q (w 0xce401482cd021e 0x2d410585670a32 0x2d640587e9052a 0x1e6a087c3630f99) (w 0x11ec3e68ccd0a0a 0x42406784b3039e 0x82e01484e31ca6 0x82c0cf80cf1ca5))) (q (q (w 0x8b60ec80ce8417 0x82e3c68e530416 0x153c14acccd0f35 0x1bc71142cd89c6) (w 0x12dc072818d00c6 0x8f43448b71077a 0x29b423d86df1716 0xd8c16685090a1a)) (q (w 0x4dc0c1802909c6 0x82c3ed8e530f9a 0xb6c2a683c6831b 0x82e08484b718da) (w 0x73c0cd8293032d 0x1912105c1090416 0x1f42149c33b166e 0xa4c1b182cd8716))))) (q (q (q (q (w 0x1b9c44986770e3e 0x82c74c8137041a 0x291423d84911002 0x138c0c685350e0a) (w 0x6363f483390052 0x67c4048a690fe5 0x5b45c642cf819e 0xb3c729438b878e)) (q (w 0x18743768e96859f 0x1fcc3c68ba70366 0xa41b187db059e 0x6343f487cd09c6) (w 0x8343c6418d816a 0x6360d0818c859f 0x32021ddc5dd0e81 0x2d9c0ca45058dda))) (q (q (w 0x2b9c0cf8b52832b 0xd8c1f988050546 0x146e27187cd0a36 0x2dc42a6c56b0c61) (w 0x33343cd851b0a9f 0x146e0c680b50052 0x1bd437686770175 0x2ee64088791902)) (q (w 0xfcc40287f303fa 0x25f458541fd8b8a 0xa8c157879b0e82 0x7140e3875c8bbb) (w 0x1fcc22285dd0936 0x2cb40fe8125100a 0x71e08787db0f9a 0x4dc0d983f30175)))) (q (q (q (w 0x171440287cd0f1a 0x71c3f987db0177 0x138c28d8519021e 0x38ca0e3c0b50052) (w 0x71c19c8b2d0416 0x17ac44d820c83fb 0x1e34514862d08f6 0xa4a105c4e318da)) (q (w 0x1b9c44986770e3e 0x11ec3c68137041a 0x14d41058b71198e 0x6340e3802909c6) (w 0x12da0fec10f03fa 0x38cc08482db0716 0x7f428c85670527 0x5d405841c7838e))) (q (q (w 0x10f43aa81dd023a 0x18c07281130e72 0x148c51b85250536 0x444573885513e2) (w 0x2e9c1f986890dda 0x1e141ca8363026e 0x138c3eb87dd0f8a 0x138c05d87f28163)) (q (w 0x7f428c81c70162 0x2c60878029016a 0x1294382853f0c51 0x43e34e8c608177) (w 0x14c40878cf716e1 0x43e0c680b103b6 0x342c0e68a391521 0x14642b382930a32))))))) (q (q (q (q (q (q (w 0x43e0c680b1021e 0x1bc6bd85291b05 0x1e6c63087db033e 0x138c3318ccd0176) (w 0x125c3c68d910052 0x14c205dc18d021e 0x4760f38b7119ee 0x2ee0c680b10176)) (q (w 0x306409b862b10a5 0x71e0cf81e30f1a 0x71c31685f91521 0x1e6c28c8a3909c6) (w 0x17820e3c029199a 0x1fca0fec6290a82 0x1f6c1c98805088a 0x83423d84b301ca))) (q (q (w 0x306442986891206 0x1e6c0cf81e30f1a 0x3ac6d54293999a 0x6c471c41ad835a) (w 0x3c2c2ae829b0e82 0x1fcc1038631073e 0x17e43ed878d100a 0x71c1ad82930c5a)) (q (w 0x146451c802909c6 0x1e3409b83ba838f 0xa4e0cf81e30fe6 0x2c405a80bb038d) (w 0x82a05dc10f031a 0x1bc3cd41c7892e 0x2c408e81c68417 0x47605d810f031a)))) (q (q (q (w 0x1eb20e3c0eb0ecd 0xe9a1c5c7fd0c2e 0x15d4318439385aa 0x1f6c1498393073f) (w 0x2ec08e85190ace 0x2c405a84e3021e 0x7f425740b1831a 0x2ee24f84a5016b)) (q (w 0x2c640580b10fd1 0x43e0d98a311485 0x1ff208ecc570f35 0x6b43c6418d8c1e) (w 0xa4e402875d0f56 0xeee3ea84450fd5 0x1e221f9cbcd0f35 0x1ec224bc7e51bee))) (q (q (w 0xa4240451b8c2e 0xef466f84b68903 0x14a605888ab1e4a 0x14fe3ea82570f09) (w 0x1e3c36183611b61 0x95c37387650f06 0x38822b3cd910992 0x1f1c3c387eb066e)) (q (w 0x1e6c2b387ed0eae 0x12dc072853f199a 0x3c9453683bd08f6 0xd2c23585308a7f) (w 0x394a29fc53f033e 0x159e1de84b701fa 0x177623581eb0a61 0x120429f85671e49))))) (q (q (q (q (w 0x141c28584e30a52 0x2c4014850f1156 0x23ac0df8e6a8a53 0x39f425b453f91da) (w 0x200416d810902c6 0x14d455185170756 0x1dc41b08a5e8acf 0x1b943758ef70f92)) (q (w 0x217c09284c91126 0x2423d81f900e6 0x4242598ccd0bfa 0x18ae5668b2d1ca6) (w 0x1ddc33bc6fd0d3d 0x1fcc4bb889d0ef6 0x17f40e887310f9a 0x18ac7298ccd0f36))) (q (q (w 0xa52315cb2d159a 0x1fac222889d0546 0x18ac3e3876f0fca 0x33342fe42958fb6) (w 0x67c29f8acd165a 0x1b1c3b64295852a 0xa542b3453f8faa 0xce4058802909c6)) (q (w 0xa562408b2d0a52 0x42425b83bd1529 0x3c9405882951ca6 0x159e33587f2852b) (w 0x132c13d86250015 0x24259803108f6 0x1d5456c871101fa 0xd845b587d9117e)))) (q (q (q (w 0x1db43c283950fba 0x2e3eb87c50fc2 0x1dd440488450eb9 0xd84312839684f7) (w 0x1bac6408777101e 0x284437388930d86 0x3f4259847b0992 0x394c3f987cd04f6)) (q (w 0x2e2b3800b1b22 0x21f40728a5f1c99 0x347c2228c81157a 0x1f943c387eb06c2) (w 0x2c3ea87c70ede 0x14a427184810ace 0x3f42ab400b852a 0xb3c44986eb1dee))) (q (q (w 0x29b423d87f31ca6 0x138c05885130a22 0x2a943ac427b9e4a 0x1e2454a81ab077a) (w 0x23aa167c8ed0f92 0x12dc07e88d10366 0xb3c0b88a95077a 0xb340d98384859f)) (q (w 0x2c413d82cf1d32 0x120400582950a52 0x1e6c2ce86b28017 0x1f9c1ae829b0546) (w 0x183c36189390e22 0x320437a86ef1c9a 0x1f943f5832d088a 0x2c3ea87ed0f8e)))))) (q (q (q (q (q (w 0x138c29482950902 0x6360c6880e8017 0x35606a80f10235 0x2a08dc10b077d) (w 0x1f22005c0b111ae 0x2a0d9c23f05c6 0x2e05888d70342 0x28b2058c1c70e95)) (q (w 0x20040e3c70d05de 0x14d44cb8599047f 0x1ef4208840b0e2a 0xa40058c6d0a3a) (w 0x127c38a8a2884f7 0x9ee636802904f6 0xcdc4f389d30d79 0x1ddc3af878f1c8a))) (q (q (w 0x1bc3494295901e 0x274c3ed81250f1a 0xa5415183990d7a 0x348a14ac80b0f9a) (w 0x31e414a835b18fe 0x1c4456c82ef0012 0x1e6c630819f1ca6 0x138c00587bd199a)) (q (w 0x9ee13d85190052 0x20044ff83a5038d 0x2c3de827b0a6a 0x9ee70987e2838f) (w 0x1ef40e38e5b1ca5 0x5a43e641c78016 0x28a42a5867882d3 0x71c24f8705095e)))) (q (q (q (w 0x71e3f48c6d0052 0x71a14ac00b0f79 0x296c2e141c78342 0x5740218a9713aa) (w 0x3a0c085818f03e2 0x38cc1778d211c06 0x1ef45c4851d0822 0x297429a8a290922)) (q (w 0x2c6818c61136a 0x31b428c8029038e 0x1e046dd849c859b 0xb3e3db87c30ed2) (w 0xb8e3ba8a8b0f19 0x81c11e837304ed 0x170c10785710506 0xcb63e0878b0efe))) (q (q (w 0xcb40bd80b10315 0xb8c37388c1108e 0xbfc29a8b891016 0x1e6c60c82cf0272) (w 0x377413881ef03da 0x67c514847b059a 0x318452e84110826 0xa468189b50a3a)) (q (w 0x71c28c8c6d0016 0x20146ab86288163 0x24e432285eb0e82 0xe6435e86bf0e42) (w 0x1dd439887cd06da 0x202c0cf81398fb6 0x4e4405417b83b2 0x9ec094857c8273))))) (q (q (q (q (w 0x1db43aa87850f46 0xcac3d642718f8a 0xdb46d889e70ebe 0x11ec2f580b484f7) (w 0x224c39082e30c8a 0xdb413d86bb0d7a 0x3ac1958c1c816b 0x1d9c3bb874b00de)) (q (w 0x9c43e680b50eca 0x9ac69140b59016 0x81c021804913aa 0x2b64701802f02ba) (w 0x28e447082ef0e22 0x1ef409c81eb016a 0x138c666879b02f6 0x67c0588c6d0016))) (q (q (w 0x14640e380bb0a3a 0x38ca017c7e90052 0x63c25b83c718ae 0xe7a05ac7bd1c06) (w 0x1241a883910402 0x2d43de8e0302ba 0x18b42eb85f916ae 0xa40178a290922)) (q (w 0x2c40e38c6d0016 0x12bc23d82e2805f 0x243434483b31206 0x1e3422481290312) (w 0x30640cf88050e82 0x1fa440587db0eea 0x2d60f78ccd0f36 0x28a42eb8c211c65)))) (q (q (q (w 0xbc52380b50c5a 0x2c4611851d18c2 0x14640e38c6d0052 0x14242868578805f) (w 0x2d61758c2c8163 0xf1205dcabf1691 0x2d41a9413981f6 0x216c4aa40b586aa)) (q (w 0x87c08589b882f7 0x2c040248142838f 0x2d1c10342719a46 0x71c138837906fa) (w 0xa5401780291ca6 0xbc05886e904f7 0xb4411f87bc8163 0x2c429a87050016))) (q (q (w 0x2c4719423f8052 0xb346b78b06859b 0x2c411f82d1052a 0x4fe09f89488163) (w 0x8fe1ba81cd0b6d 0x2ee55f81430175 0x33320a1c59d0429 0x152c33142158052)) (q (w 0x1082166c029095e 0xa4c3f942cf9d22 0xb4644883528527 0x216460c88471c85) (w 0x5b426480ad0dce 0xd4c171c4e3024a 0x2b341e2801b0026 0x102c20982d10f36))))))))) (q (q (q (q (q (q (q (q (w 0x11ec24f85df0a2a 0x153c10a87bd059a 0x2c014802f04f6 0xdf41bc8e84859b) (w 0x2c01787bd059a 0x71c13842cd84f6 0xcb62eb862c85a3 0xd5442d824b1d09)) (q (w 0x1ef45c4889106a6 0xb8c196835286f3 0xf1400d847b0026 0x1e6c1bc8acd1446) (w 0x153c3de84130816 0xdf45c48e8485c7 0x3892171c7bd05c6 0xb8c28a432d81d6))) (q (q (w 0x153c10a82cd0e0a 0xbc005802904f6 0x5b41d142158fd2 0xb361ba8d33016a) (w 0x287c27182930fb5 0xb34168823f0f36 0x9ec2a787bd06ea 0xbc0058029042a)) (q (w 0x8fe71982158162 0x1a0213dc51b1005 0xbbc62b827102de 0x9c62d089fe82df) (w 0x8fc29a86cb02de 0x2c01780b10f7a 0x14c2005c029042a 0x1f32017c46b03b2)))) (q (q (q (w 0x1cba058c775037e 0x394a0b7c7650376 0x381a0dfc00b11ae 0x1e745808d230092) (w 0x27fc4e386cb0e1a 0x2c040248d22842b 0x194c4b28908847f 0x2c0e38009047e)) (q (w 0x6fc14a89ff05de 0x8fc00442938052 0x16843868c570f3a 0x27fc17782930a6a) (w 0xa40df8295042a 0x39b210ac1bf0e22 0x2411f837b06fe 0x17d453f8491038e))) (q (q (w 0x85414a812b0a6a 0x2e014800b037e 0x324a014c24102dd 0x5be0058a291a52) (w 0xca20dfc5f116e1 0x26340b741c79ab2 0x856750820682df 0xa4e3b983670f75)) (q (w 0x85c517830315c5 0xa5644b8b60842f 0xb360c389f11b25 0x62a168c0670315) (w 0x6c59d42e380ca 0xa8c71f884a8653 0xde603782a31cf2 0x4842bf809f074d))))) (q (q (q (q (w 0x27e07b81d316b2 0x2f8a1c2c90f0841 0x14c0bc4395893e 0x19c1578872874b) (w 0x104e31b8ccc877f 0x1b3a0dfc4fb037d 0x442240c4bb097e 0x181224ec8531036)) (q (w 0x132e1cc8db10536 0x12ca286cca90c59 0xe5607e852d072a 0xe52288c0770871) (w 0xb9c6b4439583d6 0x121e08184868a27 0x176057805d03e9 0x2c4a28dc10b16c5))) (q (q (w 0x14a6318862d0ade 0x14922a5c06f0841 0x34c22a7c43f09ce 0x155e19184b3060e) (w 0x9340ac8bb50521 0x16de0ac85608af3 0x19ba302cbf10ae9 0x16645bd460f81ce)) (q (w 0x19ae0a58d448c57 0x19433cc84f0315 0x3411489588d03 0xa0413f80b9006e) (w 0x211c460818b0312 0x16544f7469385f6 0x3401b866e8d3f 0x624140827f0172)))) (q (q (q (w 0x1bc40c882b1c4a 0xde2c38b96801b 0x28f202ec05d0165 0x9bc34f40b38bfe) (w 0x18dc38a40b994a2 0x160e573858284ff 0x1b0c1cd86930731 0x1ace59780088d27)) (q (w 0x18aa363c631001d 0x1dc74446df8102 0x1ba6139858e8dcf 0x94237ec00719fd) (w 0x74c0cb426784ce 0x1d7e0aa8c3a8e97 0x1d9617680c506b1 0x1cdc3b7c1a90ea5))) (q (q (w 0x1e7649f80708eff 0x1eb631e81571705 0x6723d8c21d0ab5 0x2a423c47c198d2) (w 0x41c5d783268fa3 0x1f861d9854a8fb3 0x13a266c6e30999 0xfc450789f9010a)) (q (w 0x203e31985e08dc7 0xcf2409c63507e9 0xcba422c26104b6 0x142c2c242fd85fa) (w 0x7640178df2865f 0x143c0e7852c8b0b 0x21866588628909f 0x31dc3cd4863947a)))))) (q (q (q (q (q (w 0x220e2ff862890f3 0x225e09b84cd10a5 0x1f6c4b480b9040d 0x28f40598a390c02) (w 0x18c42b889728167 0x227e70d86309137 0x10dc1f68b110761 0x31946be48ad8106)) (q (w 0x165c44d889f006e 0x1e2c4908872917b 0xc9407288070c26 0x13c031835505f2) (w 0x22ac3248859141e 0xec41f68417152a 0x22f43168c650bfe 0x286c13682c70536))) (q (q (w 0x22b42df8263056a 0x226c44f80370012 0x1f342cb86310ade 0xbe631b8b94858f) (w 0x286c17c8c651971 0xb1c6be85970b7e 0x98c01b8c65056a 0x165c44d85bf113e)) (q (w 0x2cc5a885971076 0xdc5888968806f 0x222416687b6806f 0x840018c108167) (w 0x1f6a010c597162e 0x3f45e642c7806e 0xbe60d5857c859b 0x2b122bec2a31511)))) (q (q (q (w 0x381a324c8ab0056 0x242444c2ef1abe 0x226e4988213196e 0x16fa44fc12915f5) (w 0x2c02456c4610b2e 0x221468b48bd8c76 0x230631b865c910b 0x18a2468c37506a9)) (q (w 0xc7445a48ef8a82 0x1bc73d431d862e 0x243e2278524916b 0x24866fe85dd1155) (w 0x18b42ff86491bc5 0x31aa324c1eb16a2 0x22124a9c2050c02 0x2b5c21c495983c2))) (q (q (w 0xd4c379835092db 0x18ec4e38eb706a7 0x1e82175c2eb040a 0x263429646f399c6) (w 0x25ce75a828092e3 0xa624bec04d0875 0x56c26d49919322 0x5bc295415b89ae)) (q (w 0x1b560d286d4932f 0x32dc14c807505ad 0x20741cb42d7849a 0x202c2768774903b) (w 0x26e676c87c8933b 0x8924e9c48d1af9 0xf0448885b9009a 0x4245e78b0d1312))))) (q (q (q (q (w 0x2e62112c0810006 0x36ec44f491184e6 0x275644c8a00913f 0x201a4ebc63507ed) (w 0x19cc51549e78c26 0xfa620183e893d7 0x1c0ab870111c5 0x27be0628b1a8e03)) (q (w 0x14ba4f5c9eb1b61 0xb8a297c50f03c2 0x2f2405742e3835e 0xefc39f4a0194b6) (w 0x1e344f387df0f96 0x249c4bb8524877f 0x1c94423887d030a 0x1e3466786450e4e))) (q (q (w 0x1d44928ca50a56 0x137c1ba835b00c6 0x279c3f84185808e 0x8ce3cd823306eb) (w 0x254331842d0a55 0x202a119c23303de 0xd0c5dc8233030a 0x32cc5798d310682)) (q (w 0x15cc0cf8c850742 0x35bc51c83930472 0x5c07282e505de 0x61631685eb0c62) (w 0x2ae46988a4f15c1 0x352404780950086 0x2c1469786a304c6 0xbbc3168185040e)))) (q (q (q (w 0xefa04ac01705ca 0x394330887706b6 0x1d442c8043002e 0x2a1c4028081012a) (w 0x6161778085049a 0xc7c0c282d5196d 0x61429b8142830b 0x25dc687418585de)) (q (w 0x62c34689390b56 0x332c625855d0f1a 0xb5c14d826b100a 0x3942ce85f315ba) (w 0x214021801700c6 0x8ce03a808110b2 0x18c42ba83ad1d15 0xefe63a8c3285af))) (q (q (w 0xb940c2823305ae 0x20404a824d063e 0xb9454383be812b 0x38746538d5a830b) (w 0xc7c12681850c5a 0x25603a8085012a 0x2304056816d03e9 0x318c137826d06aa)) (q (w 0x321202ec37f00ba 0x176172805d1a92 0x26e20b6cd49074d 0x5c43ac87890356) (w 0x67c239816d02e3 0xe644468dea82db 0x9b608588f88467 0x2ba1dfc2a30f99))))))) (q (q (q (q (q (q (w 0x2c440b0426784ce 0x18dc1bf8c0e885b 0xbbc6c344df8a16 0x1c962ca8c048a17) (w 0xc7c17785370a16 0x1d662cb87da8e4f 0x223670e899f1ab5 0x158428086531391)) (q (w 0x21dc023809509ba 0x9b40ac80030c7a 0x15e4135883089bb 0x18f40ac887709ba) (w 0x1376136800305ca 0x2522bcc4a10929 0x15e4658891d0826 0x93426e862d0c62))) (q (q (w 0x1e6c176826d05de 0xa4411c82d68827 0xc7c3188095123a 0x256136824d0e4e) (w 0x1924316830d0ef1 0xc2b0814701a2 0x67c1d1810904da 0x18c411d8ac4861b)) (q (w 0x67c068862d0bfe 0xd5420a8bc489bb 0x143c0a388c102fa 0xb9431b830d09ba) (w 0xe8c084872704da 0x3174299430d833e 0x2dc40be805b00a6 0x38f4316405b828e)))) (q (q (q (w 0x15cc11d805b01a2 0x3f40684415833e 0x105416b856b00b6 0x424136830d0c62) (w 0x16e0cf83a30e4e 0x42402d80fd02d9 0x158451c8b5680b7 0x361a0b6c637028e)) (q (w 0x162c103830d9472 0x361a20ac2e505de 0x17fc20a83b10ad6 0x230417786310c5a) (w 0x137671c87f2882b 0x296c02e458b900a 0x3f417282070c6e 0x162c3eb803305a6))) (q (q (w 0xc3410382770536 0x56401e85170816 0x16c00183550086 0x138c318855d0bfe) (w 0x5b420a862d0c9e 0xb94393841304f2 0xbbc13681090c6e 0xd1c186856080bb)) (q (w 0x17613682ef00ba 0x18b20b6c24b04ed 0xbbc1864415911a 0xa8c1d087cc861b) (w 0x1f6c2c588050536 0x15742a28bff1276 0x7d413a87308c93 0x162c14d83a102da))))) (q (q (q (q (w 0x56401e893b0fb6 0x156c33083550086 0x92c2ae80fd0c92 0x10520fac5370c62) (w 0xb5c0fa814700b2 0xb94177830d040e 0x424393826d063e 0x16602e805b0826)) (q (w 0x1763e78e410731 0x14aa0face250fb5 0x1aec02e85ab087a 0x7d434688191272) (w 0x10f43f0405d81ca 0x1a3436c852b095e 0x1f720fac0e51c4a 0x157402e81f5184a))) (q (q (w 0x1763168d310c62 0xe846a48c5d0a55 0x356c1d78e1d0e4e 0x1e320fac0590c5a) (w 0x16c393841300ba 0x42402c862d1c3a 0x26b40fa82ef05ca 0x164393862d1ab6)) (q (w 0x1c9c5198bc480b7 0x17602c805b1182 0x5642bc8cc71469 0x23042ff805d06aa) (w 0x9b417682ef0cb6 0x17602d863700b2 0x22ac318856b16ad 0x16402d863700ba)))) (q (q (q (w 0x16620982790e4e 0x34c202dcaeb0c59 0x168451c862d0ac2 0x18b202ec66309b6) (w 0x3c9c2d041f58af2 0x174331863103ea 0x1641a0834300b6 0x9b4393841304f2)) (q (w 0x16617782ed05ca 0x36b202dc19f0a59 0x1fd202ece251216 0x142a125c9771a1e) (w 0xbbc02c831f102a 0xc02a80aa80b3 0x9b602c83268157 0x35bc1368d6d0e05))) (q (q (w 0x16417282ef040e 0xc36743880684eb 0x32e2209cc3f12c1 0x142e118841591ae) (w 0x1cf43cc84731c15 0x306449545618306 0xefe1df85aa8b17 0x1bea2ffcdd90171)) (q (w 0x2a450743d187a2 0x2bca324c59f0dfa 0x193e007821d163a 0x219a329c21d0f35) (w 0x1bf619383231a5e 0x1c0c2e988f10fb5 0x84c1838207196a 0xc9c191862d179a)))))) (q (q (q (q (q (w 0x2146574727801e 0x31cc470874512de 0x1de600783a10b3e 0x18b4325830b0a79) (w 0x3c2f983a10ef2 0x23d4362477991e2 0x180c6b486c70c9e 0xc7c10e862d0a7a)) (q (w 0xadc2cf800f003a 0x1b142868cb88d8b 0x180446546c5801e 0x1b1600786c50c5a) (w 0x1b1431685f91195 0x3c39387db0ef2 0x10ec20184388d8b 0xec42508a4e8807))) (q (q (w 0x1b1c2b585490806 0x3c1808727866a 0x1c9c0074779863e 0x1f864d9838e8e4f) (w 0x28bc31682010c96 0x1de41d383a10e4e 0xc7c3cd8033001e 0x2b0c19a47278cc6)) (q (w 0x180c4208904866b 0x88c19a800f0c5a 0xcd600e87270406 0x166c51782350d8d) (w 0x8043f04727863e 0x28bc316864b074e 0x1e6c01984291436 0x1e223bcc31f003a)))) (q (q (q (w 0x1e663fa87991256 0x18b44538c91149d 0x64c04780470f32 0x39410c857f033e) (w 0x1f86031801d0412 0x10a4316830b0ef1 0xc7c3cd80330fc2 0x1dc00e8cae8ef3)) (q (w 0x1c9c19a86630ef2 0x2aa477f4335801e 0x75c16482c30746 0x2aa2164c321171e) (w 0xe8c1d38eff04d6 0x604393c3211432 0x17d442641818066 0x27544fe47798c66))) (q (q (w 0x1e34418c7750fc3 0xb6407287bd033e 0x18b2426c1db03ce 0x21344054867925e) (w 0x32e43bc80a3109b 0x3c19083a11d7e 0x1de63cd83350302 0x1fcc00788d71099)) (q (w 0xc8401987791dfe 0x15fa3bcc79b066a 0xcd40c087790726 0x3a0c0c79b001e) (w 0x79c50e43359956 0x1f6c0c083348aff 0x162c3c241818d8a 0x67c3eb8ec703b6))))) (q (q (q (q (w 0xb6407287e08b17 0x2bba362c321064e 0x1b6c1d14779996a 0x30040638866909b) (w 0x6041908327001e 0x28f42dc840890cf 0xb9c17483071a22 0xc02173c597063e)) (q (w 0xb9e173830195ba 0xc0c1858a3d145d 0x82173c2e70742 0x16fc61f863908a6) (w 0x38541398b17042e 0x165c1d082071d4a 0x3c17389d11802 0x3a010c18110ce))) (q (q (w 0x165c01082cb1986 0x35ec3c640218302 0x27b40074217908e 0x863ed81810042) (w 0x83610685cb1bd5 0x1abc48187210676 0x13a442981370d12 0xc1e65a8ce685cf)) (q (w 0x23cc204c30b0c59 0x17dc4b445cb801e 0x31408f48678c7e 0x2bac26c84a914fa) (w 0x219c31c8d310c12 0x2d1401684270c5a 0x233403f808b0b7e 0xe1c132896f04e6)))) (q (q (q (w 0x3c60085cb040e 0xe9c4798599060e 0x8043a2402d857e 0xafc2cc802d0406) (w 0x860c080210fb6 0x1de2016c637085d 0x841bb800f1a66 0xb5416b408b8cd2)) (q (w 0x18c20c0c3a10852 0x81c19082d5846a 0x3c1b9834306e2 0x18f432787da85af) (w 0x81c49a88e10c06 0x9d419082130c5a 0x22c00786691a5e 0x331c579408b8042))) (q (q (w 0xa1431e8d6103ea 0x24d447086010c06 0x87410383710742 0x16419082130c5a) (w 0x3c183cd2f0dfa 0x152451f44278042 0x331c02c83210853 0x18c43168557095e)) (q (w 0x2ffc5a780dd03ea 0xc8206ec021001e 0x3c8c381426d84da 0x197461884b28953) (w 0x289c642826f1386 0x198402c84a906ee 0x84007826d01ba 0xd4c1bb8c7a89b3)))))))) (q (q (q (q (q (q (w 0x3942c5859b085e 0x198426c88d90646 0x109c3cd852101ba 0x824045888f03de) (w 0x22e010800f04da 0x18ec17788d91189 0x84007826d0116 0xe8447983008117)) (q (w 0x9d46b7820706e2 0x22c01089ed0d46 0x1d644ff4021801e 0x124408184b88117) (w 0x6478840dd8782 0x1d9413289ee8033 0xdc64f7800884cb 0x9063c682410f99))) (q (q (w 0x277a1b8c63b06e1 0x1d9406482651b8e 0x109e74180070c76 0x25043ea8d4b1c01) (w 0x1e140d281870d12 0xd6c3e2876d0fc6 0xbbc1be8e03024a 0x18ec010820506fe)) (q (w 0x167c2cd8a2e834b 0xbbc10080e5034a 0x6940a88c9e834b 0x8141bf837d1c06) (w 0x109c177863b0042 0x26bc4b28222834b 0x10be101830b0db6 0xe4429a812b1e49)))) (q (q (q (w 0x10bc0d28021028e 0x2474182ef13fe 0x242225cc9ff084e 0x1cda13ec27d0412) (w 0x11cc13e87830d02 0x10d442081610e62 0x1c2c07e80e5095a 0x14d43cd85a113be)) (q (w 0x24022804d049a 0x8425c8919047a 0x22c741835b084e 0x18ec17789ff118e) (w 0x694177842f1cda 0x22e6a589ff1d06 0x22c11f8d4b06e1 0x28ba045c63b1d06))) (q (q (w 0x16642e041a58ae6 0xbbe044819c84fb 0x1e6a13ec57104f9 0x165c56543718436) (w 0x12344ec8534885f 0x144435244b99786 0x69e0d387f289b3 0x8fa0b3c59902cd)) (q (w 0x17d4407423f8c76 0xb1e4f682c68a23 0xbaa2abc59f1199 0x18cc2fd42eb8b32) (w 0x162e2cf8b7c8ae7 0x1b7a1f7c63d07dd 0x72407645cb8492 0x17ee48d8c4681db))))) (q (q (q (q (w 0x2d205dc63b0175 0x1c3d640b58c76 0x1a962cf86e28c9f 0x2ac2335c63d0cd5) (w 0x80405546df83d6 0x1b8e44787268157 0x20ba37ec1831e35 0x167c3ce47278306)) (q (w 0x1c0631e87008eb3 0x13620d2c56b0349 0x5445a544d98006 0x5ee31d817a8ecb) (w 0x160a182c4490609 0x764558458384b6 0x1de63ec80ce8edb 0xc12081c1031251))) (q (q (w 0xadc44d430580d2 0xa844118188856f 0xa84340479d80ca 0x5060a089468f5b) (w 0x30223ecc4f91ce9 0x1044632480f82b2 0x15ac56383b10cb6 0x376a2fac5f50ada)) (q (w 0x210403d48238536 0xf040018bac80f7 0x12ba417cbdf17b2 0x79c29648678baa) (w 0x18ae315879a90ef 0x142e101850b001d 0x3a446c2130f35 0xf5c214475b8eb6)))) (q (q (q (w 0x2b8c2a388fa8853 0x81c2148cb51532 0x2d4446b82391972 0x226e0078b110c62) (w 0x10560078ce50829 0x24b2462c0690e85 0x3c65a820711ae 0x3a0c2548bfe918f)) (q (w 0x9b40728e450646 0x3c24c818b0312 0x7bc3a18067033e 0x12660ed878f0042) (w 0x81a254cb51001d 0xe8c13587438812 0x3c1c9800f074e 0x80411c8962919b))) (q (q (w 0xf6c579857511c2 0x18c40108419194a 0x138c53948d9801e 0x1e2c295829314a6) (w 0xa4e401873f1266 0x21c435082dd0001 0xcf419d80390486 0xab415483a106b6)) (q (w 0x1abc49c8c1b0536 0x2434344868d076a 0xc142248a53144a 0x36a44f340018042) (w 0x40f381251a3e 0x3c318855d033e 0x31b46d289e68003 0x1b142958a3f0073)))))) (q (q (q (q (q (w 0x18c4000872d0e92 0x18b42f588d90526 0x67c0ed81ef03ce 0x1e34010800f119a) (w 0x265a000c8cd03b6 0x1b1c46c852b0072 0x106446681e703de 0x43dd80398042)) (q (w 0x401c87fc8003 0xe665688cc8003 0x87434688b30f35 0x19c3628ea70412) (w 0x79c0cf87750042 0x446680391016 0x25ca01cc7bd100a 0x3064753868d1162))) (q (q (w 0x1b14104821d0f36 0x1cb439a8749156e 0x8420c80010072 0x7bc0ed819f0a42) (w 0x1d02000c8cd03ce 0x126201cc8cd03de 0x20ac34787071836 0x8240f382810d4e)) (q (w 0x3064363855d0072 0x4136821d0f36 0x23340ed81ef001e 0x236c14d80210832) (w 0x3c000826d0432 0x3c18381808073 0x236a01cc0390002 0x9b401c839d05aa)))) (q (q (q (w 0x600788cd0002 0x84c316864b16ad 0x33941d08389040e 0x3c0008c85082a) (w 0x2b8a01cc0210832 0x142c5a88207196a 0x1972121c00f11ae 0x9bc55c8a1b0fb2)) (q (w 0x18041038c63196a 0x18dc316823103b6 0x90c136888f06ee 0x3c000857f0072) (w 0x9b47918b4e8073 0x90e01c8001001e 0x90e121889b0001 0xa4e65a84a9040d))) (q (q (w 0x32141c4875b040d 0xe412183a119ca 0x235c1ba40018002 0x1d6c000879b0066) (w 0x33941d08389040e 0x3214463800f190a 0x142c149403999ca 0x90e00086690072)) (q (w 0x9bc5308c310aa1 0xddc6918ab9040e 0xb46318d7900b2 0x8c431b86630512) (w 0x90c007803904da 0x18dc33182890b42 0x106401c824304da 0x19a2016c00f0042))))) (q (q (q (w 0x104c5dc40398002 0x16746b58bcd04da 0x14f2121c00f043a 0xe4121802d0a1a) (w 0xe82149c00f04da 0x9b461f88cb1852 0x3c01c829311c2 0xc8419380c70012)) (q (w 0x31ec2e988688527 0xa1c33183a10616 0x18b410d802d051e 0x3c01c82430526) (w 0x19843658008851f 0x81c15883a112de 0x86c109800f11c2 0xe412185350526))) (q (q (w 0x1c0c434428f851e 0x3c121802d051e 0x86e01c82930436 0x90e00781091955) (w 0x2c82147c0010fe5 0x232c07e83b10a06 0x2ca42598cc70bf6 0x3c4708639091a)) (w 0x279c29a821b0002 0xcc3cd82430ff6 0x293851e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131956496408759),(5,133605495619790),(6,124836680667673518697349151),(7,16644579511),(10,126455515504777),(12,1094477526070321287),(13,1171591),(16,12953509966),(18,761196308627398791),(19,7416311777694326096007),(20,711654512695713825),(22,139104328622263),(23,123708548309137),(25,106115153797167),(26,100957481194278136622710854),(27,9335174030109292625998),(28,131954348843182),(44,1121499123834839191),(45,15101296673),(46,23879015370789649801011222),(48,544755278406032920444406988938),(56,932356186829086862),(61,1071973273439445127),(62,1013406134097330321),(69,133603213631566),(74,76171513956544093009338519),(75,132505044336841),(78,136904701304985),(79,8855306445777454489753),(80,114910240563337),(81,123158255820847),(83,9150675063626660593871),(85,53199119357152700186869899),(88,105563586043937),(89,86446239720617418101612566),(90,8965964399368870363290),(91,309514329630138465305336471574),(92,1121528813870252205),(93,8965964399368870273158),(94,127242468005662085500534803),(97,139104865886439),(101,1126033512673271955),(103,12282232991),(104,864778000343957537),(106,720662262310920328),(110,1094501716937072787),(118,87421711753363),(121,7637672709877576908938),(124,824256598612434990),(127,1040432129975246986),(129,1499283),(135,240188176272882659873069162527),(136,11806479192865622130720),(140,6530908598401405993108),(141,13490380935),(142,100617260425262),(149,9335174031210079281335),(151,1842004685268148230),(156,15503401095),(159,102815008792729),(160,986375740105891990),(161,1121523315976298665),(173,619036518643388704525888225426),(175,981886983952629915),(176,123709286916303),(178,8043694749126906568850),(179,1085468127255666827),(180,105563720744993),(182,71333560175304735051579531),(183,1035951624186085576),(184,1008911880251703329),(187,121508719665298),(189,8965959888621007880326),(192,5111783786803820614661358690427054),(194,72844680538322124993282214),(198,136355549855856),(202,48362899542837422411882630),(208,2031809),(210,9187527997933735002286),(211,123147517157405),(214,279803768724178321057532600345),(217,1008911879848984609),(222,864776900026572833),(223,1089998118517973149),(227,824256600089084042),(250,1121529362753675410),(254,75567051303474946020884679),(255,218256548134952),(261,95662813470735),(262,517286689366230118061172669833153459150879),(264,37222603098597377640259602120770150536),(266,9187573055923462439080),(267,130874263465354252517638158),(269,131954348843146),(274,596756922740496699993739157643),(277,1621361843598065703),(278,123707340349585),(281,309520072249192106574746091552),(283,86871888822305),(287,1094478076094898315),(288,864778000343892001),(289,106115355828383),(293,1080987069696835665),(299,27808651527885493341773846),(302,386576056749472643801173466243810168381466),(306,9224214310602019102867),(307,515036255499018370953050669192),(310,136901748514982),(312,8966198610191074156718),(314,9298280512273448853676),(317,138553901629564),(318,9187564030578574876841),(319,139104396042427),(327,131954348843104),(329,72544035665546090626080912),(330,11621863147636018077725),(345,98967926202513),(347,4827723575302706230532393747480710),(348,1837537373954220104),(355,139104932995150),(356,7121280982599033151633),(358,127005875363993),(359,12323505958480165519374),(360,10551893412126692392977),(361,1080969475564880016),(363,1130509622027182263),(365,8486430125393077067930),(367,1135043461982617789),(369,10551830369978246414353),(371,2535585955985303143781221217329166),(373,1094507216642728117),(375,932332544376094855),(380,2398346975798534291481),(382,1116998272919207993),(383,126458468417626),(384,9187564016834813763758),(388,851279846114009238),(390,100617461899378),(393,86742825904327642453377050),(398,19647073926784454924361742),(404,127007485714570),(406,86441110935733452277014553),(407,76473782579687914745897165),(410,106115355828374),(421,711654513233231905),(425,9224218816401005461676),(430,911220587444230069240163860512),(440,100616522227758),(444,34155069282441135797829663),(450,1504246261308645390),(451,106114617548957),(453,131956831862896),(457,136902151053472),(458,1040455221262885009),(463,1121528264047263912),(466,66496823744058005491163275),(468,216059672625224),(477,8855419053355559501905),(479,13577668391508072071215),(482,15503376519),(488,36271648864106050285371436),(495,1049431081818857606),(498,856689267197407851383156326406),(499,7018003428641322255550518705471498),(500,7564079388915934544008),(503,990912328303599755),(505,127005875159086),(506,9224362949183415107788),(509,133605428519114),(510,1085473625216540847),(511,4575283473772280610860),(512,71938207521027039251513483),(513,1071970524526592142),(515,74962293182698311858643142),(516,16711655605),(526,127007687368839),(529,8043483056850581823504),(530,708167595791243854139286085654),(531,1094506113641406611),(532,131957033328807),(533,123158187483167),(534,1139547610023600335),(535,1085484072322023622),(536,981871590654828571),(554,8965941866526252703882),(556,1135039611141693582),(563,132505379938449),(569,1008893188151312417),(570,1080987069898670224),(571,1008923428546789520),(574,309514329630174497402702397472),(576,1837521980254421017),(579,14295687315),(585,1094498968963309715),(587,5801323809674264364125649811922976),(589,309514329630138468605683433504),(590,309512515282083774287235506190),(595,123158188507169),(604,1094495117921018006),(606,12987052816778052313120),(608,12282380447),(613,96722588789153246367678496),(614,1292583126337929242),(615,66801232157986431163744398),(617,986376289995858059),(618,9224362949183414616198),(620,71938761044959085263569035),(622,67704015331004836225613856),(623,1139534414541709485),(640,139103053766856),(642,15348200029416728420384),(646,136901480063142),(648,1139547611231699154),(649,12282405011),(652,1135030266232520860),(653,13893034119),(660,136905372623052),(663,1139534414742790297),(671,856720401243413320762238025787),(677,12322785372643577421855),(678,16711999689),(679,12986944727088460570656),(683,932341891634380959),(687,16779190318),(688,37221913397625977273618626792856477718),(691,1008911880251736097),(692,1040432129908031626),(697,139104530112690),(700,1103514964244193426),(702,34155991687204313848209440),(704,86867928424477),(705,7383589410300383460056998363881504),(706,139103321710737),(709,932356186829086859),(710,824246703410520199),(712,14508844018487257410519054),(721,97019654687312215718232095),(722,13577312604388730871887),(726,9335146978823103701131),(728,932333094467510411),(731,9335038892432046751883),(734,74962256293718160435437736),(739,4612203982417885093917),(741,1085463729074856075),(742,76473782584190413452181704),(749,1013424825862111377),(750,123708548259985),(758,824246703410618513),(759,133055538405577),(760,133056410894537),(761,127005875372207),(762,626473226929701384947792249019),(765,1126020867820241035),(766,69822218374790119299367046),(767,9187573055923462873261),(770,1080992019109970070),(775,15089576277628300640262),(780,1837534626316075062),(782,37783396411922745173442592),(783,1085487920612253835),(785,8781587041621317828747),(787,1020099166546597742856454406176),(789,1085462629361762350),(804,7637740264971633303691),(806,75868987583448527729828048),(807,986401580642394259),(809,127005875298350),(818,213856219643910),(819,100615985488010),(820,123158255820974),(821,8080516178031825715357),(822,1085498366912733360),(823,224851335921670),(824,224853617901608),(825,3023169),(826,750253929316182053738829234190),(827,36574175444396339576037408),(828,14508844018487257410486286),(829,3481873),(830,1139516820207952017),(831,1765477032278147126),(832,14508844018487257410486289),(833,3416349),(834,123709823811791),(835,3023135),(840,1950141653927059470),(841,130868618266211813188427790),(842,164380478373928),(843,1044962122311065775),(844,102815008776326),(845,3219787),(846,16711917781),(847,1121528813870252208),(849,132504104689837),(850,8080610766818475344011),(852,34155991687194967395319822),(853,34155991763778153507848224),(854,3383611),(855,3416379),(857,71938724110917649470472326),(858,37478951172067865624117276),(859,3350845),(860,557139818393957665187208216715),(865,3547457),(867,15570837687),(868,623996742093050392255105949896),(869,1126033512673501331),(870,11585118278274758623261),(871,224306009833544),(872,179775788908616),(873,826971150172988688578250342470),(874,11806208973589243486237),(875,3383631),(876,3481935),(877,103916131229862),(879,123708950913169),(880,2842945),(881,9187347844051894534289),(882,3514715),(883,62871780292669494613074056),(884,138554573168829),(888,279807093454708262015361998880),(889,911196412064140109638250856502),(892,198467486580808),(893,36271648864101102483046444),(894,708163969013839053447290413078),(896,986401580642582675),(897,76171514204273412018692263),(898,1126033512673812693),(900,1139531116342493384),(901,1126033512673747122),(902,1099011914909311159),(904,16308953235),(905,24181431311140196295327758),(906,16779190503),(907,8781632078167615832262),(908,9298244511517264969932),(909,1842040971433844776),(910,1121529914053157077),(912,3416445),(913,309519165813032273038830600224),(914,1121528813870399654),(915,708167596529302768272017711126),(916,29319845686895725909377038),(920,1080969473349263407),(929,136901882642600),(930,71937949280123555516113068),(933,869282149592932502),(935,126456052252696),(940,8043712770123626561674),(943,990912328102273183),(944,83567246254135),(946,8080520683831348682891),(950,123708950962321),(951,7084234306634415071249),(956,842273746303803527),(959,7084234350616960573471),(968,133053122068510),(971,1071970524325290126),(972,326708294157513406181957256344753058005006),(974,19647258389713345988214801),(980,15436529779),(982,19646778751849431402987537),(984,8781690634857772146863),(992,71937986137575208193802382),(1000,72543814259587258091184289),(1007,133056343687246),(1008,37781108803955435071840278),(1023,16644980966),(1024,16644882614),(1030,16644882625),(1031,9224358427989453955211),(1033,9335043413625672417484),(1034,133056410804390),(1036,3383583),(1037,2629919),(1038,19647258430245742634549270),(1039,8265123232005697019962),(1040,1558330689396105298),(1041,1071952929722081295),(1042,62871558931738411075223692),(1043,1292568830941724704),(1044,8264979067335235330075),(1045,3383599),(1046,12986944725439260139551),(1047,1040455772629549230),(1048,47152718916728833154736150),(1049,1117027414004105366),(1050,8855148803293056737310),(1051,1117024664621293736),(1052,1089998115900416169),(1053,130855844044935),(1054,111610229284998),(1055,1013431426354913487),(1056,116562259992721),(1057,954876934080757899),(1058,1414190210337841178),(1059,3547423),(1060,100617059221639),(1061,11806425149669892284448),(1062,869295345544511648),(1063,139103321710749),(1064,12987016787981636935697),(1065,10551947470165694996494),(1066,86441775180659589822799886),(1067,15436529785),(1068,1008911880251637793),(1069,1094477525801844870),(1070,936862533691826311),(1071,100615985512590),(1072,1121530463070601422),(1073,1121530463808798926),(1074,14027399318),(1075,134706483716294),(1077,6752228994339652624518),(1078,2629947),(1079,1013416029701955726),(1081,19647258394216945615552526),(1082,842267148361449518),(1083,123709823656093),(1084,132503232192558),(1085,87971601784974),(1086,3514721),(1087,2892097),(1088,1445708812874547232),(1089,139104932921557),(1090,132506251952285),(1091,83566574952471),(1092,1094477526070419594),(1093,1292586425543950368),(1094,100616656707630),(1095,136902151200928),(1096,102814874558598),(1097,3383643),(1098,2892123),(1099,27506087995559712257204238),(1100,2580767),(1102,29319845686888028321480733),(1103,37782289539703984942719001),(1104,9298028310144358809756),(1105,240188478504355576828488155176),(1106,139103322103968),(1107,127007553347786),(1108,120410684342406),(1109,139103322218696),(1110,1085497266461343889),(1111,16309248198),(1112,3481903),(1114,23878683261842879380979743),(1115,932332543839166598),(1116,120407194820759),(1117,120407194820742),(1118,1094478076094898330),(1119,136353267761230),(1120,1139540462862303419),(1121,1139516820342284448),(1122,8855085735304879267855),(1124,932347937941610635),(1125,106114953126063),(1126,12953510048),(1127,213310893555784),(1128,9224241334398605303962),(1129,788217906391629963),(1130,1013412731167121555),(1133,106115422879912),(1134,9224214307851964899467),(1135,56826413423925238221193367),(1136,16712097973),(1137,9224358440635716550794),(1138,788217356300238987),(1139,842269348257251467),(1140,932341340804694166),(1141,136352328237120),(1142,136354475720800),(1143,1121530463137849543),(1144,16778911919),(1145,132504104698031),(1147,1139547611231699122),(1148,842273747645841542),(1150,19647258394225192422604814),(1151,120407261962387),(1152,8080624277619236593798),(1153,3416411),(1155,139104933011688),(1156,133603213631654),(1158,24181431293125797785845777),(1159,12987016787981905428497),(1160,15906611389),(1161,9187564022332975931566),(1162,1139543209829310624),(1163,5050916748228279694518374927663136),(1164,1094477526070542490),(1166,1040432130981970062),(1167,1134992872366907451),(1168,139103321661585),(1169,19647110820264355939139598),(1170,932347939015483531),(1173,14508844000472858901004302),(1174,1089973376687399081),(1175,1130538209128112274),(1176,8781519474430888452238),(1178,75564985011400523086422183),(1179,102816619348115),(1180,3481969),(1181,1135030266030686301),(1182,1080987070167130256),(1183,71939129979843309844152458),(1184,8458383848191200402402401539301402),(1185,95669055742095),(1186,623996742093050392252958212264),(1188,87421711761561),(1189,37783211921949166198521888),(1190,120410684883144),(1191,87421308977286),(1192,10671546506),(1193,9335178538109181067445),(1194,9224214307853307166858),(1195,932332544376094859),(1196,132506251927705),(1197,113810124955694),(1198,824254949747802251),(1199,8781587041617827709063),(1200,8781487944834846146698),(1203,9298244486775166017692),(1204,132505379938511),(1205,1094501717742616780),(1206,71938761044959085800595623),(1207,1071960626908471438),(1208,123709756604576),(1209,11142914363599129722894),(1210,1071953479747092526),(1211,1080977169931051089),(1212,1013416029702013078),(1213,132506252443855),(1214,8781582533071740190859),(1215,1080943079768596527),(1216,1076474122610204806),(1217,13893181590),(1218,133605361270938),(1219,599232500034115663481835536518),(1220,127007486197902),(1221,116562125750471),(1222,123709890977992),(1223,133605831172277),(1224,71939572589095693147291782),(1225,8892402614602286325936),(1226,8855301946026721869968),(1227,1035951623313670344),(1228,115462613680263),(1229,100616455241779),(1230,138548934844507),(1232,9335178535360402260172),(1233,932356186829086879),(1234,1085491219147604166),(1235,1076484020094230688),(1236,7121280982050149761170),(1237,824246153520562329),(1240,123709354041504),(1242,132506252378321),(1243,87421711687819),(1245,15101173920),(1246,83022926962826),(1247,73148498570856949995421830),(1248,11584825526706189361181),(1250,12953428128),(1251,16175194339),(1253,1013397337668722827),(1254,8781582533070666449035),(1255,16309248150),(1257,126458535764150),(1259,1139548708125892746),(1261,8043618171433854951451),(1262,1126020317460406426),(1263,1094498968359362743),(1264,100617461899411),(1265,27808651491856696322809878),(1266,1071983718934585510),(1268,981886983818403975),(1269,279807093454649707523289243680),(1270,139104932995265),(1272,10551947470165694996502),(1273,106115489833113),(1274,9298244511517265076432),(1275,2039913),(1276,1071971074416402571),(1277,29319698112917294823981078),(1278,10551803340134145040406),(1279,16309403835),(1280,317181384845330884921201120547695771091078),(1281,1139547611231781084),(1282,128106460790951),(1284,12765709902292852490266),(1285,932341341543014539),(1286,16711852243),(1287,1071971074416271499),(1289,1085494518957400233),(1290,837770148085809267),(1292,106114214789265),(1293,1035925232752582790),(1296,309517654212968340240143351840),(1297,1720455),(1298,34155069322960886986653713),(1300,126457931743432),(1301,111225344855148633803726895),(1303,1035928531555958952),(1307,106390084321065885076029457),(1308,16711999657),(1309,9224493566767821938869),(1310,136905574195431),(1311,1080992019110232231),(1312,9224493566766748197045),(1315,123708817023135),(1316,87420973490319),(1317,986403780672577675),(1318,9224241334399142174874),(1319,15503868111),(1320,1121528814205984976),(1322,12323141198251194712143),(1324,100617260621971),(1327,15791237168294584082458),(1330,12282159242),(1331,1085481323207377038),(1333,133605764063437),(1335,1878069771875614780),(1336,4612208486017445355549),(1338,27808651527870649867649046),(1340,134156727894235),(1344,87971601719431),(1345,123705729687694),(1346,106115557032093),(1347,1085468127255675049),(1348,34155991687204313848217632),(1349,12765709898993713274909),(1350,14161469587),(1351,544757697290793403921059741836),(1353,14094164121),(1355,132503232192657),(1356,133055538430150),(1357,132506655146185),(1360,1085498367919333552),(1365,116009685147786),(1366,869293696008683665),(1367,76473782579687914745594029),(1368,123708950970513),(1369,954863736786722952),(1370,1035937327380496551),(1371,7121168378859754864656),(1373,75566792792319196128297106),(1374,29319845686869884500394006),(1377,9039985566143269421200),(1380,121510733349021),(1382,15503450247),(1383,71939646596776408078729384),(1384,127005875232903),(1385,15503794326),(1386,75264524673627467636146349),(1388,15503646855),(1389,106113409425553),(1390,16712081639),(1391,16712081609),(1393,73148498426729119549341864),(1394,1094495670428213395),(1395,11806479192865622065184),(1396,842273746773524627),(1398,76473708765686720051503284),(1399,139104932429992),(1400,15101173963),(1401,76171514204273412018962632),(1402,8892393620597372199057),(1404,9335178535360200933549),(1406,136904634417358),(1407,121510263660744),(1409,9187564047074537840816),(1411,8966153550553756844200),(1412,6715326495144419672203),(1414,127558852821199),(1415,1090001967211135142),(1416,16980582613),(1418,113809252556943),(1420,1139547611365736648),(1422,133055538389193),(1423,1288116356994252822),(1425,1842034374364004401),(1426,123705595469969),(1427,9224493566767822184658),(1428,1126036812349587669),(1429,9298280541962209190092),(1430,16308756627),(1431,8781582533071002132619),(1432,1071976571974787222),(1433,2398346971400487747601),(1434,121510196502728),(1437,127007485673606),(1438,2398328957001978265617),(1439,136905574113449),(1440,626472622208523625060424384684),(1441,1589832797848731696),(1446,1094495120203047116),(1447,16980492475),(1448,16980582581),(1451,1126031863674683566),(1453,936862535235526815),(1454,824246703410585742),(1455,97318457401482),(1457,13892763783),(1458,2140056523923073073162),(1462,851283145454321821),(1463,103916399558813),(1464,123709890822301),(1465,123709018407069),(1466,133606837903547),(1468,309514329630133965006056054801),(1471,69520872399639044158505094),(1472,75264524642109965081100456),(1474,1013430876330262673),(1476,1121529913046163637),(1477,1878120897555611674),(1481,7121294495598079500455),(1482,1126003273486385299),(1485,116008879775878),(1486,10403111055),(1487,3579078221848289452046),(1488,936862535503716487),(1489,1139531116342476954),(1490,15975704609030874193934),(1492,113811198722191),(1493,1657454962584191024),(1494,13288923274),(1496,8265082710607321956496),(1497,9298023808193931911324),(1501,9224358440085692678298),(1502,130304208887976),(1503,8781487944834846253198),(1504,14698340499),(1505,133605831172274),(1507,8966135553747634798738),(1508,70428415436174596618125454),(1509,71937949280120804455039111),(1510,127005875363990),(1512,71939609680754869359984774),(1513,11806208973588706598929),(1514,67707557569739948162424879),(1515,102815075917971),(1516,127008761307302),(1517,1504315530608689166),(1518,127007821758663),(1519,8523413689381267292294),(1520,16980533486),(1522,95665095450673),(1523,594283158208386356740013293710),(1524,7637789816663504404615),(1525,15503843478),(1526,1071984270166843558),(1527,116562125750422),(1528,15638012054),(1529,599232499111764944048062873743),(1530,986391685037899935),(1532,824246153319137418),(1533,86871082803233),(1535,15973703867),(1537,8486511180284925698087),(1539,986402128519151755),(1541,1013431426086076573),(1542,123708950970525),(1545,121510666264714),(1546,1859699),(1547,71333560143779537324466315),(1548,927828394320977935),(1553,16712098005),(1555,7600923336362504347663),(1557,788217906391621767),(1559,9224218816400669794443),(1563,75566645218362758362513550),(1564,1089998668676251814),(1566,16309198998),(1567,12282093703),(1568,102815948431406),(1569,1094498418536603798),(1570,9150566928848098377817),(1572,75565981279711082828652678),(1574,623997648824227515585594343578),(1575,9224362949181602783366),(1576,87971601817747),(1577,11208409223),(1578,96217939001479),(1581,109412078534791),(1582,9187559527530716823696),(1583,1049465170840576134),(1584,9298172442926768193692),(1586,1139547611231781052),(1587,6715263404610951700495),(1591,945855987910377618),(1592,123709286916241),(1595,132503232192687),(1597,76171514204273412018700455),(1598,824256600223375531),(1600,12987016787981905813536),(1603,9187564045973885362352),(1604,1121528814205984944),(1605,132506252443860),(1609,73148498570860252624437448),(1610,123705796829329),(1611,16779108559),(1612,39548995546995263852230228404205830286),(1613,1139534415615615175),(1614,1368199),(1616,5829855740962542395422),(1617,134704335896755),(1625,76171514204273412019036360),(1628,1089973376687440038),(1629,616567590109691214169331998873),(1631,131956831314032),(1632,702645114417717281),(1635,16711827657),(1636,1080995317645164591),(1638,16779108527),(1640,106115422748829),(1641,123709756670152),(1642,8855364996965891448886),(1643,136902889504949),(1644,106114953126033),(1645,123709756276893),(1646,12987016787981637378080),(1648,37783211921949165929889821),(1652,842261101919944838),(1654,8855121781696299016225),(1655,100059920670745),(1656,123709823377561),(1657,16175194158),(1659,16711819465),(1660,1094501167584100552),(1661,824246703410618515),(1662,7084252339176946802713),(1664,16309403867),(1666,8855450582408893153424),(1667,824246703410593945),(1668,1094498969097773234),(1669,106115020087453),(1670,824254949747736714),(1673,123709823656095),(1675,123708481208477),(1676,569514986882342018429739950214),(1678,132504104698036),(1679,981870484633411611),(1680,12282380441),(1681,1094478076094898346),(1682,9335178533709792370861),(1683,14094573769),(1685,41875550106098430973608688668591390752),(1686,842273747646120104),(1687,106115422871725),(1690,619035913590084008211354206364),(1693,126456320933946),(1694,16309248135),(1695,15089576277628300705802),(1696,14295490707),(1699,6899906541816393212058),(1701,133603213631623),(1702,842273747176317063),(1704,138005421383891),(1710,6899906541816393212043),(1717,127005875388591),(1719,16712081577),(1720,127005875363999),(1721,1139513522210095258),(1722,9224218816400804126867),(1725,86446239585456102966550542),(1728,1491059),(1730,1884275),(1731,1982694),(1734,16644980918),(1736,711654509138894875),(1738,1982646),(1741,139101174407328),(1742,2031731),(1743,2031858),(1747,133605361328329),(1748,133606300934298),(1751,79170139185167),(1752,11806425149670160719904),(1753,11806208974138932191257),(1754,84122774159498),(1755,8265069139324829949967),(1756,23878056036510077672480790),(1758,76171514199768712946778284),(1766,1013416029702013070),(1767,1288112508703596570),(1768,8781582520977380950155),(1774,16779190447),(1775,15200626076827052007456),(1776,123709286514833),(1778,1139547611231649980),(1779,106114684543129),(1782,123709286899872),(1784,950361788171845811),(1787,86441553765684210439553055),(1790,123709823328401),(1794,102816619585650),(1795,1094477526070345866),(1797,14508844000472858901004305),(1798,19646778733835032893505553),(1799,136354878406714),(1802,1121528813870096557),(1810,10551893420373096783894),(1811,139104933027954),(1812,113257281757265),(1813,16712106089),(1815,126457663111246),(1816,1884215),(1817,1884342),(1818,126458871070816),(1827,279803768724178326555694850080),(1828,126456052187152),(1829,136349105971216),(1830,136354073067610),(1831,138555109589116),(1832,2031671),(1833,2031798),(1834,1657461559653957680),(1835,1585388571379499040),(1839,138542827675707),(1841,85766269542459),(1842,16980582514),(1843,79169199677487),(1845,136351656935452),(1847,1657452763560935472),(1850,981871590655615111),(1851,136349106462736),(1855,136355683876942),(1856,1491065),(1857,133603213631638),(1863,131945757810735),(1864,131947905556559),(1865,131955220553809),(1868,136354878177310),(1870,66498041301226114029617291),(1871,138553095626845),(1882,131951059410991),(1889,100617193595030),(1893,10551974491763392094230),(1895,136351925583930),(1902,8781690634858644422807),(1903,136355549462640),(1921,1121523864725569715),(1922,133606166716623),(1923,132504104444049),(1924,86867928424473),(1926,869293695404581009),(1927,623980117333627604528285425809),(1929,12282151047),(1936,1884281),(1938,2031846),(1942,1720343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20643758e9f121d 0xa4c19a80e50316 0x84033802d051e 0x90c3c68741100a) (w 0x1e640728e828487 0x2b0c0198c1918f6 0x401084190f36 0x9b43168209005a)) (q (w 0x1372147c00f0486 0x18f449d86310aba 0x236c49a8d5d0536 0x20146978213040e) (w 0x86c016828f049a 0x90c13680010042 0xe7446d428f801e 0x93404a8213069e))) (q (q (w 0x223c136802d11ce 0x25610d8151001e 0x254561827118f5 0x90c136862d051e) (w 0xb400780210832 0x60416b8b56812b 0x3c01680210832 0x84c15e88da8303)) (q (w 0x254007826d0302 0x15450086308303 0xc2c2008207051a 0x1d4001862d0426) (w 0xe9c0f483a10436 0x15604a800f057a 0x1b6c1488249071d 0xe841d381e300aa)))) (q (q (q (w 0x86c01682bd00ea 0x1dc202ac181012a 0x3940f18ab70fc2 0xc9c37182c905b2) (w 0x1ee404c800f0642 0x80c1008f0e80eb 0x1fe403a82231436 0x60402a879b0066)) (q (w 0xc0168001012a 0xc2c200402d8436 0x286c14482870462 0x81a019c0030c5a) (w 0x9ac019884d0726 0xb40cf83a3074e 0x232a016c21b001e 0x3c01c85f30a1a))) (q (q (w 0x8743344033805a 0x6000802d0066 0x3c00082791225 0x45c988f2805b) (w 0x1e6a019c00f04da 0x36f2016c033005a 0xc0400740339c2a 0xbc462640398002)) (q (w 0x7ca02ac009151a 0x29405084771566 0xe1c4b782730b7e 0x166401084190402) (w 0x1e6c15f83a711e6 0xe3a03ac0010146 0x1e6c47989ed0812 0x4007802d0146))))) (q (q (q (q (w 0xadc103409580ea 0x30fc04a8f070706 0x23cc2cc80210832 0x1d400080a30f36) (w 0x2544988742812b 0x1e6c479859900ea 0x1d600780010146 0x25bc10383fd0981)) (q (w 0x7344b388f30b32 0x1e6c15f83a700ea 0x3c4f6802d0146 0x19b402a40958002) (w 0x16fc5508bb108e2 0xc8c1fe820704e6 0x30fc0c981910102 0x75c0e68967012a))) (q (q (w 0x377447983a700ea 0x28c3cd8599057e 0x27b40108419005a 0x14a2016c00f0002) (w 0x17cc4cb8a2908c6 0x10642cc82bf1606 0x3c01680010042 0x415f803880ab)) (q (w 0x3c18f850c8073 0x416582c5040e 0x9d419a40758072 0x27b4162803900ea) (w 0x9d201cc001001e 0x3c00089ed0d46 0x170c2b7899680eb 0xe3c13980210832)))) (q (q (q (w 0x27b418181e700ea 0xb446680390742 0x198a010c00f0002 0x18b4318892f0b5e) (w 0x259c57182f10042 0xc0c0f3807500aa 0xe400783a113da 0x3854000802d119a)) (q (w 0x27b41818075071e 0xb446681e70002 0x8600780390742 0x1d0a016c5950065) (w 0xe8400086c70ae2 0x28ba019c00f0072 0xb4019820100aa 0x27b401c83a10042))) (q (q (w 0x3742000c00f0002 0x17dc0fe400f8b3e 0xb61c080ba8043 0x1cdc3a4849b0e75) (w 0x126c3c140338e6a 0xe63c387810f2a 0x1e143ea81370f69 0x1d657c865680ab)) (q (w 0x2563de891f0f99 0x2666bd89db0311 0x28624882f30bd1 0x24600280070121) (w 0x28e6f282731405 0xce39e89770065 0x2961b18e9f0c39 0x1e0c3c782af0e5d)))))) (q (q (q (q (q (w 0x36dc3c440398072 0x60627487e28177 0x1f520c8c47b113d 0x326c25741818302) (w 0x78e2cf879a839b 0x16aa0f9c1cb0b19 0xd8c51041fd9c52 0x46e08d80088427)) (q (w 0x1dc43e481bb0e79 0x11143e241bb837a 0x11143df41bd8f9e 0x88e15d827c8437) (w 0x148c29384430571 0x1d3419b87928487 0x9c61918d210212 0x25a12ec3cf04b9))) (q (q (w 0x165c1dc89690c46 0x8fc1288d22812f 0x9d669081f084e7 0x9f6330864d0b75) (w 0xa60cf8ab10051 0xa1e1ed85b90ae9 0x2f6a11cc23915dd 0x1ef460c82170dba)) (q (w 0x21dc52382b10f36 0x14b4054819f087a 0xb3414342178a56 0x8040f88d950c62) (w 0x28a2146c0a905a6 0x87465c428f9926 0xebc22883ab051e 0x31ba149c2d3040a)))) (q (q (q (w 0x24614c80910af2 0x18c40488a051531 0x98c14681e10526 0x114410283af0c0e) (w 0x2f4a048c0a905a6 0x1ccc3cf86f30ce6 0x201c30a87a10ece 0xa1a131c6310aba)) (q (w 0xa3a143c2011ae2 0x213c13182870d2e 0x230414d82d30122 0x2a429b86350cc2) (w 0xebc30383ab0a5a 0x114410286330cbe 0x9ac137865d0a56 0x85c1d98a988123))) (q (q (w 0x23041d784510122 0x197429586330c6a 0x20da048c26b04de 0x85e10083db1632) (w 0x9bc32e86331b29 0x17bc1d8426384d6 0xa1c44187fe850f 0x98c00082d30d2e)) (q (w 0x18d432f8091042e 0x14b405486330a6e 0x9ac137865d0a56 0x306433a82808123) (w 0x82441980e50212 0x154c2aa8acf0766 0x1174441879b0ffe 0x24464585b9056a))))) (q (q (q (q (w 0x197c10082050536 0x10f431985370cc2 0x14ac29680a9033e 0x246135826f0cba) (w 0x201a10bcd0d0f35 0xef46c3426398ca 0x9bc6328a991156 0x24427c850704d6)) (q (w 0x4a46c887688123 0x1dd2094cd1f0f6e 0x1fa20d1c7410346 0x6ac3e64287826e) (w 0x1d42bc84b2851b 0x9a41a88059172a 0x1d631b837f0cba 0x1d40ac811b0b99))) (q (q (w 0xd545ca858709be 0xdfc31b865d04d2 0x12540e640759b3e 0x9a41bf8b950a0e) (w 0x46e03a84f90c6e 0x24dc0e6c5790399 0x46c32c807509f2 0x732147c63706fe)) (q (w 0x46c32c828f04ca 0x18dc03a84f906fe 0xf4048816c8237 0xa2413641cd86fe) (w 0x57403e805f04ee 0xd441aa8059039a 0x198c2d08d75048e 0x137c31b820515da)))) (q (q (q (w 0x1d427c850f06fe 0x34342d0405f8236 0xd545ca815d0cc6 0xa4418f84b282bb) (w 0x10c1a886630b42 0x2e5424a815d06aa 0x17c13782690a0e 0x1d428784f90236)) (q (w 0x22aa02fc63706fe 0x1d427c805f0be2 0x22ac4da8c8680bf 0x2abc2c380910a0e) (w 0xdfc31b807500be 0x8fc2138e0680bf 0x17e1bf805f13fe 0x229c21c80471675))) (q (q (w 0x198458740759076 0x149412e85228237 0x1aec3758399072e 0xd8434488190d06) (w 0x7364c2800a82bb 0x91e644840d0d3d 0x1dc212ec53b0df5 0x283c4ab4265836e)) (q (w 0x8ee11d83de84df 0x9de39b89590edd 0x6ac0d789590e55 0x43e6427784ee) (w 0xa3e08282ee8513 0x1dca133cb5f04cd 0x14aa149c80306da 0xc5f442a99826))))))) (q (q (q (q (q (q (w 0xac600b895e855b 0x1aaa15bc969080d 0x42c4cc42bb8546 0xc0428d18857f) (w 0xb2655a84b6858b 0x902165c5db0a61 0x406885670dbe 0x15c4fc804e85ab)) (q (w 0x15e03b8a0f07da 0x1e6a16bc5dd12e1 0x80c4ca42dd9796 0x212c43f8cdc85e7) (w 0xc1607b874a8603 0xc1e21e852b0495 0xa942d5822b0501 0x8ac1e985aa8457))) (q (q (w 0x219c54d422b854a 0x165438c83b107aa 0xc7e56e8e508617 0x1c7451e89070615) (w 0x25b2123c565048e 0xf045868bd90b72 0xd8c189430b8b2a 0xcd620183b08627)) (q (w 0xc7e188831f1c65 0xcf64da846919f1 0x28a21bac3ad19f1 0x3ac4f843779a4e) (w 0xe1e6d787da8707 0x27721c4c8e50011 0x18e424689cf1172 0x20441578748871f)))) (q (q (q (w 0xcd21c9c1110736 0x293c24283358782 0x9242a48298873b 0x18b42fc82070c62) (w 0x2040a1859d095e 0x2b3459680091aa2 0x38c46668615100e 0x23bc25741439ca2)) (q (w 0x33342ec85cf0533 0x201c7188e510286 0x75c05541438c2a 0x8425740ab80e6) (w 0x16743d840218762 0xe9e2f388068743 0x32521dacb430a49 0x314400443bd83ca))) (q (q (w 0x1ca21efca81136e 0x138426d83e109c6 0x1bac72b84d687fb 0x624389881907c2) (w 0x14b21fec3fd024a 0x1343ac440183da 0x183c240440780e2 0x105610e8ae88827)) (q (w 0x110e57386e11411 0x2c3405380910471 0x6a416842398a6e 0x17cc1748c7688c7) (w 0x166c5f644699ad6 0x322c242837688e3 0x25a23bc97b0a56 0x14d46844097875a))))) (q (q (q (q (w 0x12a61e080748933 0x263226bc2d91ad5 0xb4226ec00b1b4e 0x3172168c067070a) (w 0x166c25444df8816 0x139427388ce8953 0x140c27f896a89f3 0x140e5e1880689ff)) (q (w 0x1fda283c6dd0841 0x142e3c987470362 0x201a287cadd02dd 0x2dd440345218c76) (w 0x14de65184b28a4f 0x14ee2cb845d086d 0xada29ec5e9100d 0xade2bb83ad07ae))) (q (q (w 0x16542a4cbe1100d 0xa940d486808aa3 0x21bc0b18dcc8aa7 0x15c60058a028aab) (w 0x43d18cd918cd 0xb5c0058dfc8aef 0x2e410a42d79562 0x1cbc0d5872a8173)) (q (w 0x7040d7874c842b 0xd8c19d41af842a 0x23143ee4215826e 0x1f6c1618dae8aff) (w 0x44708e528587 0x161c55683868b0f 0x10241d142c38586 0x1bc399879103ae)))) (q (q (q (w 0x18543d1857700d2 0x416188071b1a 0xb0e650879283af 0x201a1c3c48d100d) (w 0xba440344098c72 0x12362f1880685d3 0x201a2bbc5e1100d 0x171430445878bca)) (q (w 0x16be42d88068b43 0x201a2dcc5df100d 0x173c40345bb8bb2 0x174e2ea88068b9f) (w 0x125217bc5c505ed 0x18cc40344958b8a 0x121624288068bab 0x201a244c489100d))) (q (q (w 0x1244403448b8916 0x175e2eb88068923 0x18fa2e8c5d1100d 0x17dc40345d98b8a) (w 0xbc617888068bb7 0x201a2eec985100d 0x27fc40345df93be 0x178e50188068bc3)) (q (w 0x201a2f2ca41100d 0x171454c45e794d6 0x17c638e88068bd3 0x201a2f9c705100d) (w 0x2ca440345f78e16 0x180645788068bf3 0x201a2f7c5c50bdd 0x238440346078e22)))))) (q (q (q (q (q (w 0x183e58388068c13 0x201a30ec5c51639 0x2f1c403462395ca 0x18e64c788068c67) (w 0x2bca095c12b100d 0x2e24403463b8b8a 0x192e2e28bf28c7f 0x201a326c8f7100d)) (q (w 0x34f440346579a02 0x197653c88068cb3 0x201a32fcd4b100d 0x348c40346698e1a) (w 0x19ce48488068cdb 0x201a33ac5c51681 0x36a44034681920e 0x1a3e4e788068d07))) (q (q (w 0x201a34fcde5100d 0x171438146a19476 0x1a9e2e287fe8d47 0x1f7a053c5c5014d) (w 0x171473f46ab8b8a 0x115622a88068d8b 0x201a363c5c51259 0x1b2c40346db9d06)) (q (w 0x1b7e61188068d97 0x201a249c493100d 0x2d3440345738ae6 0x1c0e2e289868dc7) (w 0x26fa382cc43100d 0x16b4403470b8b8a 0x1c362e288388b5b 0x201a388ccbb100d)))) (q (q (q (w 0x17146c640cb8196 0x2e00588068e27 0x201a1fdc3fb100d 0x2d4403423f847e) (w 0x1c664b58806816b 0x32ca38ecb2d100d 0x5ec40347298b8a 0xcbe2e2832e82f7)) (q (w 0x201a396c5c51871 0x1714649472f9232 0x144628888068e7b 0x201a3a1c889100d) (w 0xbac403474b917a 0x22e045880685d7 0x201a0fac5c503e9 0x17d440345ff8bfe))) (q (q (w 0x1d364a088068beb 0x201a3adc5c51575 0x109c40344b98972 0x1da62e28814884f) (w 0x15e200cc019100d 0x37440345798b8a 0x1dbe593880681bb 0x201a051c0a3100d)) (q (w 0x734403402d805a 0x9ce1398806839b 0x201a050c0a1100d 0xcf440340218042) (w 0xe761ce8806867b 0x201a3b8cc3d100d 0xdd44034247848e 0xe3e1c7880686eb))))) (q (q (q (q (w 0x6fa11cc5c50471 0x11a440341bf8b8a 0x1e06782880688d3 0x201a23bc477100d) (w 0x137440344998932 0x13fe27f880689bb 0x201a08dc5c50235 0xb5c40345718ae2)) (q (w 0x2e605c880685af 0x18b469080fd0a6d 0x41c62987c08a6f 0x1e1673288008b8b) (w 0x12523c3c1071e25 0x1e1c71947919a0a 0x21c2e247878b3a 0x46c045c58f0e))) (q (q (w 0x1e4e2e286988f0f 0x223cac38711c5 0x1e662e286150e3a 0x1eac20a8d850db5) (w 0x17143cc80090202 0x25746668e32882b 0x14822e2c793082a 0x25743d585c50c2a)) (q (w 0x1b3220ac4150f26 0x4f44724295852a 0xe2662a83888b8b 0x2624004804d0aad) (w 0x8e423c4557811a 0x2cbc1f885ef0152 0x2d6c2018557044a 0x16741e0898917d6)))) (q (q (q (w 0x20604080070006 0x2ef42da850d0b79 0x87434b870d052e 0x93c0228c150cc2) (w 0x18dc6c28d8104d2 0x8961448d808153 0x8e63068add1011 0x361413480a90b1e)) (q (w 0x360410e81c68153 0x2a412982510692 0x31f2054cd8504d2 0x11a45de894505d2) (w 0x93c129866102ce 0x9a42ea858f0a42 0x1eaa129c0a91ca6 0x18245de4297863e))) (q (q (w 0x1034290824f0446 0x17542c782530b26 0x1fa2054c0a904d2 0x7b4443424f8c6a) (w 0x16a41e885a684a7 0xba62c0877484d3 0xe32043c0870f35 0x302c43b438d84d6)) (q (w 0x12140b043d183ce 0x166c2578075081b 0x206436b82d08b03 0x15742b286f28b1f) (w 0x164e27d800a8acb 0x2bd22dac4a91001 0x18dc692446d88da 0x1a5e66087cc8b7b)))))))) (q (q (q (q (q (q (q (w 0x11b2366c13d032d 0xad43cd446d8ade 0x926124800e8de7 0x1c360018bdd17a1) (w 0x1e4e6288a810011 0x1f220e2c1c504c9 0x7163ae81c519fa 0xa8c35f89390b4d)) (q (w 0x31c34742659b62 0x29a063c6330a06 0xbec35a4633982a 0x36c415d8261045e) (w 0x1b0c2228a2b1096 0x337437789390dea 0x1ad641787a8845f 0x2122122c25b0489))) (q (q (w 0x138c64046ef8216 0x16061e085808f33 0x25e04b8843085d 0x1ec603b88410869) (w 0x12843e0c62d1e49 0x2c5421a89891082 0x2b9c5b247d98192 0x202c7328f248fbf)) (q (w 0xc411482590fbe 0x23c495867905f6 0x9e44bf884b1b62 0x18c0c588190d76) (w 0x1ffe0428a648fc3 0x3943e681af0fc1 0x1e6c07e851b0002 0x399440847e1885e)))) (q (q (q (w 0x1efc439818d06c6 0x3943f087cf19da 0x1e6c398806301fa 0x1064045842f0002) (w 0x1f867378470831b 0x1a3410488051272 0x5c421e818b1256 0x3940c685810952)) (q (w 0x1e6c398806301fa 0x1e343ec80010ffe 0x27945dd418d885e 0x36142cd84a90236) (w 0x216208dc92b0412 0x17a408d819f1bda 0x23c398818d0086 0x39421787ff0f36))) (q (q (w 0x1e343ec851b0002 0x2a2c40b408f80c6 0x7c43bd87ed114a 0x21cc1ad817f0c5a) (w 0x240c07e800108f6 0x3943c6818b0d12 0x1f3c3f087ca8237 0x24e400089a50236)) (q (w 0x24ac104818b0d1a 0xec30686130f36 0x128424f858b0086 0x1e343ec84830946) (w 0x23c24280e500c6 0x1f245cf876a8237 0x2f64353418d8f8e 0x46c23c8c150a52))))) (q (q (q (q (w 0x24ac1048485087a 0x1f6404783ad075e 0x1e342c5879b01ca 0x18b4353411b80c6) (w 0x1284242811b0952 0x5e4120411b811e 0x108c292442f833e 0x5e40c68bd50542)) (q (w 0x269421981f7087a 0x206439886eb0b2e 0x1e6c217818b0236 0x3942c580430076) (w 0x1e343ec80fd0002 0x127c251848300c6 0x146c0648009011e 0x1254045815e811f))) (q (q (w 0x57e6c283868237 0x7c408d852d1279 0x196c405411b8002 0x46c0a387df1946) (w 0x4398841902be 0x1f9208dc1af0062 0x134429284c902c2 0x49408d84e3093e)) (q (w 0xc8404d8051009e 0x240c33d86bb0dd6 0x96411e82090452 0x1a3440c835b05f6) (w 0x2ccc3d68e0b0d12 0x262423d82e300ca 0x240008731087a 0x328a027c1af0a36)))) (q (q (q (w 0x18c451f832104da 0xcdc3a3862d19ee 0x13e4c4804f0e56 0x22c1c388190849) (w 0xe6c39f86130d76 0x10640d7804f167a 0x3f43c680c901ca 0x13e00087311312)) (q (w 0x1ecc028c6130115 0x1e6c02787cc8237 0x10d421d80710cc2 0x43ec808f14ce) (w 0xd5465187c0809f 0x382c1ad82090642 0x4dc26640719666 0x1cec39a8425011f))) (q (q (w 0x6bc038873f00a2 0xfc4026804b0512 0x165c3cd87310012 0x1064330859f0b36) (w 0x1461f0800108f6 0x1c6045826d0d4d 0x20142d5835d04b9 0x12141d889690792)) (q (w 0xbec705843d1b0a 0x206435d8939167a 0x1a3433d809b04be 0xa8421e806505c6) (w 0x46a04dc7411666 0xfc403287c7112e 0x26c00487370f96 0xf84000847b0832)))))) (q (q (q (q (q (w 0x46e0d7877e8137 0x57e3b489e50739 0x57c1048e0d0e81 0x408d809b0512) (w 0x13c02884030872 0x3243c6851b01fa 0x23c4f8409b81ca 0x23c3188e0e811f)) (q (w 0x46e000811b08f6 0x3c920c6c609040d 0x22c2bc82598c5e 0x282c5e487e90236) (w 0xfc4026891d0872 0x32428d80510012 0xf8407e809b0f36 0x1064072878d009e))) (q (q (w 0x13c28d80c9107a 0x26e298817080a3 0x1c43f3808f0f75 0x39420c815f0c26) (w 0x962038c48508f6 0x18b4053411b947e 0x1284038811b04b3 0x116c0b88485182a)) (q (w 0x10e422f884108c2 0xf8407e878d0002 0x13c1f8805100ee 0x1c60fa8f2480a3) (w 0x18b431885d70349 0x1c424283b11e4a 0xfc4028859f0b36 0x2402780c907da)))) (q (q (q (w 0x14aa027c0c90a36 0xec2174051899e 0x12c0bc40718086 0x23c3dc411b8082) (w 0x78408d41798fca 0x69604787e88237 0x7741d2425d8f7a 0x13e256804e84bf)) (q (w 0x1e343a081b10fe5 0x83c1528e0a8363 0x20143d587410ff6 0x300c2b0420f8f36) (w 0x4a455e42e38fea 0x95c3dc417982f2 0x2f643d443218a4a 0x13c1e4caab074b))) (q (q (w 0x1ad2211c387182a 0x12b402784230b16 0xf22211c387182a 0x13c60a842307e2) (w 0x279419a43c9870e 0x12b403a8aab0652 0x23c3cf43298b36 0x101c00743358f4a)) (q (w 0x30545ef830b010a 0x2142038b7e8617 0xc2e5d6830b044e 0x5e60bc81a5103d) (w 0xb120d2cbdf044d 0x89e00e81a504b2 0x5e42b382bd001d 0x12c12f81a5044e))))) (q (q (q (q (w 0x1dc21d83e1009a 0x1c5c21e830b127a 0x2eb400e810d1302 0x1e34027847b01ca) (w 0xebc60a80c90af2 0x12b42f4849f0946 0x13c60a83a50792 0x8c41798206801f)) (q (w 0x249461b815f11a2 0x1d40a38085080e 0x18bc725401d8b36 0x8242a18e0b0e66) (w 0x5e446e815e82f3 0x16e42e98a4d0e62 0x1d400e879b17be 0x121404b85210b36))) (q (q (w 0xc086814704be 0xf243c6800f0192 0x38cc072804f095a 0x1bac487415f809e) (w 0x24ac49d88191806 0x19473282a50316 0x1e6c72488010716 0x26845d94179858a)) (q (w 0x12c1ac41a58bae 0x2b405781e9034a 0x1041d88d350056 0x1dc3d883ed009a) (w 0xd62015c5211082 0xf6c58681a58b72 0x148421d839d009a 0x2f7a113c59b00ea)))) (q (q (q (w 0xc0428045034a 0x27320d2c2270a42 0x5e42cd81a50086 0xf24072815f0056) (w 0x3c24280970f1a 0x13c001810d095a 0x20dc2ac415f8192 0x1d466686090442)) (q (w 0xac10181790b36 0x121404b800301c6 0xfc1ab402b8a42 0x25f201fc14702fa) (w 0xfc1be83591286 0x166c00e8bdf0b72 0x25c29081470006 0xb14107401d890a))) (q (q (w 0x121404b801d007f 0x7442086e6803b 0x57c08a81170056 0x1e341e484ad01ca) (w 0xc086800f090a 0x2cd200ec0c9009e 0x1ec402981dd104a 0xfa015c84100ee)) (q (w 0x16e41ab403f8952 0x166c4c4870d009a 0xe0401686811002 0x102c1d8851507b6) (w 0x121404b8003007e 0x2bfa016c1470a42 0xfe2cd807513ca 0x39241c5890f1805))))))) (q (q (q (q (q (q (w 0x1bac4958209007e 0x1e6c46888190e62 0x18c04280450316 0x25c0a3802b005a) (w 0xae2718521090a 0x102c016c4a90f09 0x7401585190a2e 0x12143c683c901ca)) (q (w 0xc08684ad001e 0xbfa00ec0c9009e 0x95c17f402b94ea 0xf842c5403f9a76) (w 0x224c21284c70f36 0xc8437a86eb108e 0x1d421e88410fd2 0x121423d803f0b36))) (q (q (w 0x14e1e487e8807f 0x15744028eb50b55 0x18c4b9820908e2 0x1e1413d40759312) (w 0x1e6c3f984e900ea 0xf8449c88b10b16 0x1d64f8808f0d1a 0x3b3c2748e650f85)) (q (w 0xf843d840e38f72 0x14c071808f00ea 0xfc242809708f6 0xf243c6800f003a) (w 0x14e072804f095a 0x39943d384e904f5 0x12a42da82ff1c62 0x7401f8053087a)))) (q (q (q (w 0x12b41e4878d001e 0xec200ec0e5009e 0x1ec41f68041104a 0x2f7a01fc84100ee) (w 0x17442e98e31199a 0xfc308850b0c5a 0x43400e819f0f56 0x12b402780c90006)) (q (w 0x11ca00ec00f090a 0xac201fc00901f6 0x1be2029c59712d2 0x12fc25d822b09ce) (w 0xb8c428844f121e 0x22c437580530716 0x62c34688191272 0x215c17f8e4900ca))) (q (q (w 0x3ec3ac879b0e9e 0x39401f8009002e 0xf24256804f0192 0x121400e83290f1a) (w 0x5ac73a403f801e 0xcd42eb835906a2 0x11ec40086170c5a 0x1d6316880080a7)) (q (w 0x61a03bc3590bae 0x1eec03b8125099a 0xfa402987e7011e 0x99c33083e107ee) (w 0x5c03d8ba110ba 0x13c23d80e50026 0x74194878d0792 0x3c242803f1082))))) (q (q (q (q (w 0x14e00e80c90012 0xfdc1f480130011 0xf2425680c9086a 0x121401f8841003a) (w 0x26f4029819f001e 0x142007c01d0192 0x10d2009c48302c2 0x26243d4401d8552)) (q (w 0x584228848507ee 0x3244de8013003a 0x7600784ad009e 0x7b4200883f0a61) (w 0x5843898484807f 0x146007804f0b6a 0x14d402786b5070d 0xe441a940538952))) (q (q (w 0x15d401582010252 0x182473285d70f1a 0x18c402984950e22 0x784271849f0c5a) (w 0x14ac3308597033e 0x39425484d90a62 0x43401f84ad08f6 0x324027801d0006)) (q (w 0x1212015c051001e 0xac0b0848303ea 0xae064800f00a2 0x1c4120811b0875) (w 0x1e34162825c80a3 0x3054028862d014e 0x121425184a10802 0x117c0b0845d166a)))) (q (q (q (w 0x4c21c83e108ae 0xac2cf80850b16 0x3c00e8003021a 0x11ec072804f095a) (w 0x2042ec400f8192 0x13460a89910cc6 0x12b424180091346 0x5840648107082a)) (q (w 0x1214007808d0b3e 0x2f7c03a401d82c2 0x5842508107182a 0x76206801d001e) (w 0x1254202802d0a39 0x64c24f84350026 0x12b4298852b039e 0x42400e800f0192))) (q (q (w 0x4240074013801e 0x155c3e888d2803b 0xae5868bdf07b6 0xb600781071201) (w 0xac1ed86291001 0x10e41fb83b112d2 0x3240c9818f0806 0x1984083801d0026)) (q (w 0x12b42f485bb0ba2 0x32433086b3001e 0xb400784ad020e 0x13c64b8e32809f) (w 0x28f4015404f803a 0x12c3d487130952 0x128424283f7182a 0x324016804f075e)))))) (q (q (q (q (q (w 0x3c083801d0026 0x10ec00b88b68027 0x4c25680c90b36 0x74719400f801e) (w 0x14d41d3400f801e 0x5e148879a8027 0x237a00ec4950015 0x27cc086402b8002)) (q (w 0x394a016c0010006 0x1eac71880011472 0x36d40168a850002 0x12e6a6826c805b) (w 0x13e527800f17d5 0x1732028c5d51999 0xd844e0405389fa 0xe6c411818a80e3))) (q (q (w 0xfd203ac6c3108e 0x4d40c440778a3e 0x39c69f407b80d6 0x2365b680b48103) (w 0x2242047cc710a55 0x6ac3ae40978cbe 0x209c0c440a78f9a 0xcb440d8db28193)) (q (w 0x1e40ce40e38356 0x39e0e585ec80f3 0x1d4c39b81a90f05 0x20d401c4115835e) (w 0x45e20a879a8073 0x2b5208dce651d3d 0x1d0c3a54135856a 0x124c0044147847e)))) (q (q (q (w 0x1eac365800882bf 0x5ae30986170812 0x1c6765889900e1 0x4420bcc87d14bd) (w 0x1c720c7c4e91102 0x78460641938c2a 0x18606c8060834b 0x1cba06cc0f10965)) (q (w 0x60c0944097812e 0x28629080a08253 0x33320d4c0011351 0x60c16a41af8a42) (w 0x83e2ea85f483bb 0x1382110c45d0679 0xfc40a98c07001e 0x8ae1f885dc844f))) (q (q (w 0x8c61d683ab0dc5 0x19143e98db11021 0xcec35686bb0e3e 0x14f42f582d90f7a) (w 0x14d42cb879b0aee 0x4942058a0f0d4a 0x56c2718169007a 0x2542048227000e)) (q (w 0xe1c1f882310e12 0x52420c808b0002 0x14d42f942578456 0x56c11882570762) (w 0x8ac1c380070292 0x102411384190116 0x149426587c884af 0x1ac4356887d0d76))))) (q (q (q (q (w 0x49440287bd0676 0x2544c684e302d2 0xb6421e80010e12 0x102c1d884a50b0e) (w 0x10c12b859b086e 0x5240ad823107e2 0x89c20c808b000e 0x966204822b070e)) (q (w 0x1e343a0879d0f99 0x1e6c12c861f04bb 0x1c2404a8257123a 0x10c1c381690462) (w 0x8ac09280490292 0x1064204808b044e 0x902113c00107e2 0x3612115c85904ee))) (q (q (w 0x89e1138231809e 0x2624113804916fd 0x126042800307e2 0x262402487a90bb9) (w 0x126113808507e2 0x1ad212bc04f0f51 0x17740248227182a 0x1ea4063404987e2)) (q (w 0x1240ac82270a6a 0x12402183f11312 0x10241c384da8093 0x96605080c6844f) (w 0x97e0a8813d0129 0x99e1b288450c8d 0x214a13bc44507f9 0x1bea148c4e91116)))) (q (q (q (w 0xe6c66e82fb07a6 0xa9635d86eb0732 0xfca154c21d1429 0x139c20942b181ca) (w 0xf8c36842b581d2 0x1b5c210841f076e 0x3a415a85250dd6 0x12ec423807b0316)) (q (w 0x1692074c445097e 0xa9c2b182b587fe 0x98415242ab8556 0xaac1cc85ab0b52) (w 0x1bdc0c488190d76 0x14941d484e9098a 0x1bd4387841f0a9e 0x12fc25d80e90dba))) (q (q (w 0xffc2d440e9888a 0x27c41b742618e1e 0xe641cd83310226 0x44e13086c3108e) (w 0x4c42d58687030d 0x7ec040866f0ac6 0xea435b86f70226 0x13a427584e70902)) (q (w 0x1ac22284bf0976 0xf92089c0e900da 0x1a2a098c525112a 0x61a05ec0d3017a) (w 0xffa03dc07b0102 0x149451584bb097e 0x1a4c37a870f19ba 0x34e222806f0546))))))))) (q (q (q (q (q (q (q (q (w 0xa8c349870f0b55 0x986011812083f7 0x67c50c8d0b1e19 0x70c3a081b90eea) (w 0x6e63f9875d1e12 0x58c5ce80cd0965 0x6e445d83bd0aaa 0x25e20e1c19f1502)) (q (w 0x2a040dc81c3129e 0x2a0467441c3833e 0x2a0e1c19f0386 0x1db4155cd130c2a) (w 0x1eac0cf81c309a6 0x37b20e1c1b90002 0x344c005804f0932 0x43d581530c2a))) (q (q (w 0x6e40cf80070352 0x6e40e68d1282a7 0x54c0cc80470106 0x43d58615033e) (w 0x1dd40da87408107 0x12c20a9c75d0386 0x13ec00e83d512a2 0x21dc298850916e2)) (q (w 0x20c0a98c5107a2 0x54a041c1b9033e 0x20e041819f19a2 0x54e67b850f09bd) (w 0x6e20dac083046d 0x164a0dac1b5077a 0xf4400087ab0c2a 0x20c0da84730696)))) (q (q (q (w 0x20c0da84730a5a 0xb425a4083833e 0xf541ee80d50f22 0xf444ac8b710b26) (w 0xb629684fb0a62 0x20c01681a30f19 0x14840d4402d833e 0x269c07884990cc6)) (q (w 0x1c140b0804f007e 0xfe298852d09ba 0x20c016861505ad 0xb600087ab033e) (w 0x69a06acadb0105 0x3543ba40f1805a 0xba43c440f181e2 0x6c401680d501e2))) (q (q (w 0x3ec013402d805a 0x3560658008804f 0x30410381191bcd 0x21ec02180f28183) (w 0x9410340f1860a 0x3dc06080f10126 0x96182887b0086 0x941008915013d)) (q (w 0x67c041802d1b36 0x27e0608008804b 0x3dc01288c31856 0x366c182887b0086) (w 0x960cf8083005a 0x94540867d013d 0x21ec02180f71b36 0x20c0168305033e))))) (q (q (q (q (w 0x27e00d887a804b 0x245eb80ed1141 0x67c43d8043013e 0x20c0168025060a) (w 0x67c18483a2804b 0x94041802d01ee 0x41c0cf8120804b 0x41c0cf819b0022)) (q (w 0x1f340e087408023 0x940cf8a810eba 0x6c05640118022 0x216200dc19f0046) (w 0x940cf801b0a62 0x940cf809b0022 0x67c04d401b8022 0x9a016c011004a))) (q (q (w 0x9e2998b7102ea 0x3ec013826110b1 0x940cf801b005a 0x14c42b3401b8022) (w 0x44012819f0036 0x9e01284a68037 0x67c42c8d170481 0x6c1ee8011004a)) (q (w 0x5c41de80d08037 0x44012801b0046 0x94146878c8037 0x482008c75d0022) (w 0x6c0cf801101f6 0x16a00dc0090023 0x5a2011c02709f6 0x8e011802d804a)))) (q (q (q (w 0x14c427a8c710d2d 0x336c012819f0a5a 0x22ec0cf819701ee 0x23fc00d405b8022) (w 0x50200dc023033e 0x134c0d9408381ee 0x9400d8083033e 0x65200dc02300b6)) (q (w 0x6c0e281bb01ee 0x67c47f8011004a 0x8c45d802300b6 0x94058401b8022) (w 0x67c1ef40238fe6 0x67c628405b8046 0x1b34041c0110012 0x940d980f7033e))) (q (q (w 0x2dc202dc02300b6 0x3034296800b0bde 0x16c4306800a8137 0x440e087470012) (w 0x14c204fc19f18a2 0x9434b40ad833e 0x54c04f87cc8163 0x16c44a4875d0a5a)) (q (w 0x940cf8083027a 0x3345494083815a 0x2a0c0cb804302c6 0x67c04180b101ee) (w 0x1f32021c05b0036 0x22041c775036e 0x2b40088c711a82 0x20a04fc04300b6)))))) (q (q (q (q (q (w 0x27c4db875d004a 0x26c454940838086 0x16c0cf8c710106 0x10e02d80ad0086) (w 0x10c01283bd02d1 0x6c0cf809a80b7 0x94021805b0482 0x6e0128043094e)) (q (w 0x12ba009c5db0025 0x260c1dc800f801e 0x129c00d80ac80b7 0x1e6a00dc0250086) (w 0xacc3cd404380fe 0x20e160879a80ff 0x14c40168cdb0135 0x14b2013c027033e))) (q (q (w 0x3dc05886150b26 0x65c08487ab1396 0x9c0cf801b02a2 0x67c5eb80110012) (w 0x14c2016c01b004e 0x2324004409b8136 0x6c0138bd7005a 0x8c008c011033e)) (q (w 0x4fc1ef81b28047 0x6c01380110046 0x1e4a008c19f004a 0x2e6a00dc9b70396) (w 0x3dc5498305078a 0x471981d310f6 0x163c2798dde8047 0x7a40ef87410eea)))) (q (q (q (w 0x1f6c4028445138a 0x13c56e82071016 0x394c51c86091cca 0x1eac00886151c66) (w 0x8e011878d0002 0x12ca012c06f07f9 0x17ea013c48f0202 0x167432b402d89c6)) (q (w 0x1eac30a8e33013f 0x229c3ed40ad8002 0x278c21e844507c2 0x1e3440280eb016e) (w 0x202c74f8143063e 0x16742f085490f7a 0x2b43f486151c66 0x1d7400087ab0022))) (q (q (w 0x13c71940ad8046 0xeb438c40b18002 0x2774068c0210183 0x18541c7871881db) (w 0x3c4012878c81e3 0xe1c40286df088a 0x1854719831f0812 0x1f6c00087ab0022)) (q (w 0x96056879b0162 0x2b43cd811b0359 0x1eac01280b10fb6 0x3c6011875d0002) (w 0x30ba07dc001052d 0x1824103800906e6 0x64c2908a39159a 0x2014078878d1c66))))) (q (q (q (q (w 0x43d5861501f6 0x4b41b3874c8233 0x1b7c0708e9d0eea 0x38600082f50f7a) (w 0x75c03480ab0e81 0x16ec5e840ab8fb6 0x208407041218cc2 0xecc257812108f6)) (q (w 0x1b5c44980ab059e 0x2440586eb0dda 0x18247328525040e 0x46c51c8acd0e3a) (w 0x1114078878d0232 0x38cc00580fb100a 0x43d580110c2a 0x1f6c056879b0046))) (q (q (w 0x8e01287e90162 0xe62012c0011ca6 0x21fc26540ab86be 0x2341be80b4815b) (w 0x2c6244876e811b 0x1f92011c0230fe5 0x29440440b59052 0x202c3de87f30f9a)) (q (w 0x60c25380c3014b 0x3860728bcc8187 0x1d72078c4691ca5 0x127412e8337072a) (w 0x20242a8880b06c6 0x1e6c0378e530f9a 0x60c3de813701e2 0x14c2078c0c31b3a)))) (q (q (q (w 0x3c40cf822b08de 0x30e3f480c30306 0x1a2435784d70429 0x1f6a078c0e113e2) (w 0x3c43cd40c38186 0x214203891c81f7 0x30a08cc2ad0012 0x25440e40c3809e)) (q (w 0x37408c411b8252 0x19dc40440dd8782 0x48606188048233 0x16aa03ac0750de9) (w 0xad209fc445054a 0x189c2728621054e 0x320466e84bd016e 0x1bac3468939088a))) (q (q (w 0x20243f989f11032 0x19dc1f941418f7a 0x50407287f3088a 0x50672987db1012) (w 0x311419b807519b9 0x167416687ed0eae 0x19dc3cd80e1043a 0x1fb43f28e4d0776)) (q (w 0x48406181410faa 0x3c4028880a80eb 0x1dd2061c7bd1b3a 0x202c21e875d0a5e) (w 0x2b9c1ae833706c2 0xa8c4258db11012 0x24e435d80c30f36 0x1d4090868d1032))))))) (q (q (q (q (q (q (w 0xac44f840758f7a 0x1f6c3de80751bee 0x1b543bd40758fd2 0x393c49083bd05fa) (w 0x1ebc40c83130d76 0x13c03a8e528187 0x2c943ae40758f9a 0x6ac0c1816917f6)) (q (w 0x1d63e680750856 0x48621f84f10a49 0x19c40a0c4810485 0x4fa0a9c1210662) (w 0x2ae35d80ab0e0e 0x258209fc4ad064d 0x27f20b1c91d009a 0x13cc5e6815d01ca))) (q (q (w 0x264c1fa4175824e 0x189429184e307f6 0xa6c35d86eb072e 0xff44398819087a) (w 0x11a43cd806f1c4a 0x16544048551012a 0x1d46ce8409070e 0x39434741938fb6)) (q (w 0x367403a8193032b 0x102431184d48327 0xe1c20e84ff0347 0x1fcc6ce80750326) (w 0x1bc74883fc8327 0xe1c0d4c7db034f 0x1d404f879b0812 0x129c3f981931b3a)))) (q (q (q (w 0x64e4048e810306 0x36740c9878100e9 0x12e419241938f9a 0x13d427b87188357) (w 0x299417881aa835b 0x6b42fd81a302b6 0x64c2048387083a 0x56e0c180751b3a)) (q (w 0x36740d1c4090e29 0x56c38941ab80ea 0x30c0ca81868363 0xf840928a250e8e) (w 0x3b7c0d683fb044e 0x64c45f8ecf1d02 0x6ac03a81b102b6 0x1d6008804f0f9a))) (q (q (w 0x67c0d28b850229 0x1c8410682148187 0x1aec35e86ad1126 0x16c5b8411586c6) (w 0x61e233874682b7 0x2203ac0751e49 0x124c0248387057e 0x69620484d48327)) (q (w 0x240d5c2ad0f35 0x165c364853a835b 0x22b20d8c45d08b2 0x5740c441b58582) (w 0x6de56e807482bb 0x1fca05ccd6f0171 0x6e649d8095122e 0x160a0e0c1b71d25))))) (q (q (q (q (w 0x1aec2d381ff0dfe 0x206438783330662 0xa8c2c886930192 0xaa43cd80bb092e) (w 0x274103875d04aa 0x15b42ae818316a2 0x1fd405a87d70f72 0x2d430a87a6816b)) (q (w 0x7043eb87f50882 0x1d431881b700ea 0x1d44074822e816b 0x17a205dc06f0f7e) (w 0x1b6421083b31622 0x2e7c05d8df70d1a 0x27432085390c36 0x95406940bb80de))) (q (q (w 0x2ec10387570fd6 0x2745a88a390c82 0xcc445183b48177 0x95425f84bb0666) (w 0x81c15d857d0546 0x2ec3ea87dd0eaa 0x27dc04e8b511472 0x2d44154879b0fe6)) (q (w 0x11fc17080bc8177 0x104c332807b1646 0x44c27384f90d9e 0x12ec035806d0262) (w 0x3602035c4bf01d2 0x6dc03a80b50176 0x3c410582e680f7 0x111440887bf06c6)))) (q (q (q (w 0xd8c08a84ca816b 0x1f743da87e30302 0x2d61dd80b50177 0x3c426585a30f35) (w 0x1f943fc87f506c6 0x82a05ec7b90fae 0x2044064c29101e2 0x3844fd40d38fd6)) (q (w 0x1ac04e876281c3 0x14e430d80f101c2 0x2064055406b826e 0x1ac3cd82a31bee) (w 0x62a035c5390c36 0x4cc097808100da 0x2046e78bcc8103 0x20604e87570902))) (q (q (w 0x152c39183cd0571 0x2043cd82a3001a 0x21f441685250242 0x1aec36088190dae) (w 0x1ac3f783630996 0x1f52035c7bd01a6 0x2f405a806b0176 0x6dc03a807b1b02)) (q (w 0x1ee10d87b480d7 0x1e6c1ad8e2b04c9 0x15c4666869f0af6 0x20142ea8e270016) (w 0x2ae064880a8103 0x2d60788be50935 0x201405a80ab0fc5 0xf2c01a40ab8f7a)))))) (q (q (q (q (q (w 0x13bc33f869b0752 0x21f441685250242 0x132c35d86c10dae 0x1f543f787eb06c6) (w 0x2f474980ab0f6e 0x20429c861b0622 0xd603a81b700d6 0xc5c50486e10221)) (q (w 0xc4c42a89f10836 0x1f6c09b84451022 0x2ae66a83bb00f6 0x202c0c78317016d) (w 0x20405587bd0f56 0x1d40db806b0fd2 0x1eea01ac7f3006a 0x35bc0c6406b8c26))) (q (q (w 0x2ae732880a8103 0x88c2cc8135040d 0x54a05dc609016b 0x1c84375833304ce) (w 0x206429b875d0d5e 0x1bc6fb849d0d12 0x13a409b80bb0f36 0x3940bc40bb8fb6)) (q (w 0x10f405b8525017b 0xd8c27483750176 0x36143de81370156 0x2ae3f48075006a) (w 0x111464080bd016d 0x2ee01a8d84816f 0x1bd442383850315 0x201205ec6eb0dae)))) (q (q (q (w 0x202c1b184e9016e 0x1f6c3de81371cca 0x1fa405d80ab00ea 0xd471940ab8fe6) (w 0x3b7419340358156 0x201415186a90412 0xd431a8ccd0f36 0x2de2868a148157)) (q (w 0x3a441fe80ab0a8e 0x33343cd806f0aba 0x6dc60a80350c6a 0x2ae03a863100ea) (w 0x2b2464080950159 0x1bc0fd40ad89c6 0x1b7434884b28177 0x3262064c4450842))) (q (q (w 0x324031891d02c6 0xecc09f8805015a 0x30542ce821d0742 0x2012064c0750ad6) (w 0x111405d40d3836e 0x1574064879b01a6 0x18c405581b7006a 0x1e6a055c7db00ea)) (q (w 0x1ddc0d4881102ea 0xe1c20484ff015a 0x302056c0751cca 0x8740b140bb8756) (w 0x18c037879b0b3a 0x2b41fd880504ee 0x2ec1c384090346 0x1f6c01a87bd0156))))) (q (q (q (q (w 0x1442056cd850157 0xf6410840bb8a6a 0xec430083770566 0x1a3c4ee80fd0f2a) (w 0x10241c385e506ea 0x138c32c81a48183 0x3cb4064c387157a 0x1cd4060812501a7)) (q (w 0x181c13b806300ce 0x60c3df807b070e 0x19e03a84091bba 0x9dc036812f01a5) (w 0x186c3fe8619088a 0xe1c3038ddd0622 0x331c564406d8812 0x102426d89dd0a3e))) (q (q (w 0x1ee1c380bb06ea 0x1c406484450eed 0x12cc0b580e50292 0x140c16c8125070e) (w 0x42c25940718a6a 0x1b403d80710177 0x10246ee83870c0e 0x2ac056806700ea)) (q (w 0x1a0c3184067806a 0x2042368a2880db 0x692038c6430af6 0x1c8403884e30176) (w 0x1b409281890d12 0x197428885eb0f86 0x1efc22387350a6a 0xe1c303827707fa)))) (q (q (q (w 0x218a036c06f0812 0x1802038c3871c4e 0x39402e807b8766 0x1024270868f07c2) (w 0x397c19d4081870e 0x1c429a853d05b2 0x1abc0d383870812 0x20409281890d12)) (q (w 0x1b40378409070e 0x2ac03a80670f36 0x2182033c035015a 0x1f6a036c3871c4e) (w 0x3604033c7f300ce 0x2af4016800880e3 0x1c644ee8125018a 0x3942a0862f0bb6))) (q (q (w 0xe1c204868f0c02 0x1f6c40284450cb2 0x19c01a80c70346 0x1472016c07500e2) (w 0x14b44dd809b093e 0xd607282530966 0xd405981e70135 0x13b42e4829480e3)) (q (w 0x3994038408194e2 0x12bc248810c80e3 0x24343a0409b896e 0x16ec64e855a8157) (w 0x20c2056c4af0cc2 0x1bc4b9880b0632 0x26c0568ccd0f36 0x399401a80ab0766)))))))) (q (q (q (q (q (q (q (w 0x14ac21e81830002 0x7bc0f688770252 0x1a34458800b0a5a 0xc7c0d0878700e2) (w 0x43d587bd0fb6 0xe1c2f380d0806b 0xd40d080718812 0xd600087ab0c2a)) (q (w 0xd4012c0250fe5 0x12dc2418bdc806b 0x13c01a40ab8966 0xecc39640358022) (w 0xee40078bee815b 0x471940b38762 0x28dc3df4035806a 0x2ee3db87350f86))) (q (q (w 0x36201ac0350f19 0x37c428840c1891e 0x2c68940c58c9a 0x14ac2b789f4818f) (w 0x3262cb845d19a6 0x942049c2790125 0x9343cd40d184f2 0x366145879a81a7)) (q (w 0xb4a042c0850f35 0xa143cd40e184f2 0x3c613c860e81d3 0x2f7a085c2790c95) (w 0x2ea43cd411184f2 0x456474879a8227 0x1e6a03ec07d0f35 0x9e45c041299ae2)))) (q (q (q (w 0x4c6478879a825f 0x1e6a099c2790e05 0x9e42fe4135950e 0x5264ae879a827f) (w 0x520b1c1670f35 0x9e44aa401584f2 0x5ae13c817a82cf 0x1e6a0bac1c70f35)) (q (w 0x9e41a941798b96 0x60613c870082f7 0x1e6a0c1c80f0f35 0x6bc3cd41898c92) (w 0x6363a2879a8317 0x9ca0c2c1850f35 0x50c3cd418f84f2 0x69e13c82c88287))) (q (q (w 0x1e6a0d4cc550f35 0x11a43cd41af8b5a 0x7061c4879a836f 0x1e6a0e1c2490f35) (w 0x2efc3cd41c78b8a 0x146028879a8397 0x1e6a046c08d0f35 0x1b1c3cd409f813e)) (q (w 0x37606e879a839b 0x1e6a0e9c6ef0f35 0x2d43cd41b5836a 0x75e0278e30816b) (w 0x1c20efc00b0a59 0x947288e310c2a 0xd40eb82aa83cf 0x43d581e7004a))))) (q (q (q (q (w 0x1e942e38080806b 0x67c60580c28103 0x75e455852a8187 0x1e220a7c14f0229) (w 0x1f3201cc0350072 0x82405641e7806a 0xd403a878c815b 0x14e1d6805280eb)) (q (w 0x3e5b183c3001d 0x93c029898b095d 0xfac38440538986 0x254a029c0530756) (w 0xc4432680c50606 0x178a062c6150baa 0x1b042bd887d0f32 0x1bc20f4cdb113d6))) (q (q (w 0x1a7c13184e30af6 0x1420f4c1e906b6 0x394406285350c2a 0x394430a8e64818b) (w 0xb20ffc80b03f7 0x38c40f38035009e 0xb63f981430f1a 0x13bc74f807b0da5)) (q (w 0x3204090849b07a6 0x1f6c0fe844519ba 0x1b5c49c887d009e 0x2b9c35d86bf0d82) (w 0x1ef430a82a303fe 0x38c401681e703f6 0xb600887f3100a 0xc5c19d886d0725)))) (q (q (q (w 0x202c1898b1f0636 0x37f40f080950862 0x50c06281e7006a 0x1c4027800b0a5a) (w 0x185401687bd1c62 0x118c39d407b9ca2 0x221c17c838300aa 0xcac1c986bb1032)) (q (w 0x202c1b1807b0eba 0xb47188071009e 0x3140a18e510c2a 0x50c3c681e70f7a) (w 0x12cc05f8c6e80ab 0x31c42ed84850956 0x2c295807b00aa 0x50c7188071009e))) (q (q (w 0xb430a83111ca2 0x10c4189809880ab 0x3064405878d0f9a 0x15401a8dfd03c2) (w 0x13c005852d1cca 0x18543de8e3100e2 0xe4a03dc02d00ea 0x46c40c81e50d76)) (q (w 0x399401a88870e4e 0x79c195800b0a5a 0x1ef47188071009e 0x1d7402a80750c2a) (w 0x1ee3c6802d00f6 0x202c4a5899d0fd1 0xefc2ae86290bd6 0x20141cc86bf1272)))))) (q (q (q (q (q (w 0x1cc404a87cd0656 0x10f43ae81d9039e 0x2c2958cf10a5a 0x39447328071009e) (w 0xd402a807b1c62 0xb6008802d0c2a 0xb202aca39025d 0x1bcc56a402d863e)) (q (w 0x1024058407b99e6 0x2c61f584368133 0x78c09d82dd0011 0x1eaa062c11512b6) (w 0x71c0624115805a 0x46e0948114818b 0x22097cf2500ea 0x4ee0248667029e))) (q (q (w 0x6320a1c04902bd 0x1df20a7c1e30386 0x2ca0afc93b113a 0x5f40bf81f701b6) (w 0x1041f6810f09c6 0x10601a83e102ca 0xc9c2598a3f1e05 0x2a3a06dcd2101fa)) (q (w 0x11e420780db03ee 0x1e5c21b8be7127a 0x1d24227815f0082 0x10601a87d30fde) (w 0x84c1fc83cf07cd 0x110c23e849b0466 0x224c3f484e9026e 0x1f3457383630d76)))) (q (q (q (w 0xc420c80350082 0x1ef43f988050072 0x53c14d838d00fe 0x152401a86070012) (w 0x146c0a1860903c6 0x4540978d850a6a 0x10630381128073 0xe66c281150072)) (q (w 0x2cc40c480db03f1 0x217c004819b018a 0x78c01a86070212 0x45428d813b12b6) (w 0xe60978d850072 0x45403fc6530ed1 0x27c06e40c58072 0x440628039022a))) (q (q (w 0x275c048814e8073 0x81c21b8af10262 0x78c01c8b51085a 0x1245e080088123) (w 0x6ac04885d9018b 0x75a048c131039a 0x18d406dc61d085a 0x37603a80390262)) (q (w 0x3742ec8bc10225 0x45403a81310122 0x256c04886a681bb 0x1ae2048c11501ba) (w 0x1a140b083b113f2 0x181c36f805b0012 0x1d408a80910356 0x2202dc1e30072))))) (q (q (q (q (w 0x10402d40dd8c0e 0x9ba020c1150122 0x181c08480090e0a 0x6ac048804103c6) (w 0xe60278039022a 0xec2020cadf19ad 0x47a02dcadf090e 0x18c42d0823b01ae)) (q (w 0x24631689e101de 0xe401bc035006d 0x2206bc41900ea 0x35c2ec804900b6) (w 0x6ac01c80750abe 0x114c058405b822a 0x35c2ec81e300b6 0x18202dc0390abe))) (q (q (w 0x1861d681451592 0x35c2ec80490359 0x2c608a80390abe 0x1dd409384f302b9) (w 0xd440587cd0fe6 0x7dc03087bd0f1a 0x12401a8b2b0122 0x246289820680c3)) (q (w 0x1841d7845300f6 0x16c03180430162 0x35c2ec81cd0356 0x45401c80750abe) (w 0x157c06b85d90192 0x176202dc03900ea 0x146c2af813b058e 0xe420c805b1e4a)))) (q (q (q (w 0x1bcc0a7405b822a 0x18601c8163040e 0x2d2009c48b0025 0x1824178801312d2) (w 0x182403080dc8027 0x45402d80750a36 0x71c0c481f880f7 0x42442f830d0336)) (q (w 0x6c406e806112b6 0xe42a480350356 0x182058c95b03c6 0x146c00980090c12) (w 0xe402d807b0162 0x45403f8013822a 0xe408a8013036e 0x7cc4f440138022))) (q (q (w 0x2faa01cc10500f2 0x3c9403a81150212 0xd430987ca80b7 0x146c454805280c3) (w 0x14e08a805b0092 0x361429a81930229 0x3614732805a80f3 0x112c44983e680f7)) (q (w 0x4dc35d8233089a 0x2b9c1b1849b0062 0x202c0048e9f0fd2 0xa8c03d86070fe6) (w 0x1ef428d80130832 0x4546c2807903ce 0x1e6027878d100a 0x1e402d805301b5))))))) (w 0xa7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(5,121510666289266),(6,124836680667673518697349151),(7,1695879),(8,33),(9,13893058606),(10,126455045496879),(11,792727004046802990),(12,842273745229897842),(13,10671595665),(14,8154442781860782784658),(16,75567051244910007111188594),(17,16711942337),(18,1835201),(19,14698143891),(20,8301967165164052029473),(21,58337607614449670245531799),(22,1523767),(23,123708548309137),(25,343044507239979073989135416893476788502544),(26,1581242),(27,9335174030109292576846),(28,8043618186284040855687),(31,1013416029769113714),(32,136905372565685),(33,113809185431598),(36,14698537099),(37,1121499123834781831),(39,1892559),(40,139103723995182),(41,76473413460128063936159776),(42,9187564043226314096687),(43,8781587041621451612299),(44,1121499123834839191),(45,16644694202),(46,23879015370789649801011222),(47,1139534413333717165),(48,126456320385088),(51,554659404363948011002140033055),(53,126456320385082),(54,9335174024062784094322),(56,1121523315909550194),(58,16644522142),(59,5111786257847790164174259002900636),(60,8855446075509052784672),(62,1013397337400287278),(64,65893172346853299598049309),(65,132503030603822),(66,113809051181102),(67,87420772081710),(69,102816619053134),(70,6899838974626769027118),(71,123709823811729),(72,100616858042515),(73,7600707155339020124207),(74,1135012671697158205),(75,842273747042017394),(76,1121520566727778418),(77,7305730395192784109682),(78,136904701304985),(79,127008290783278),(80,124257364500594),(81,1139547609687761010),(82,76171477229708374128934944),(83,105563317084191),(84,16846266539),(85,127008291520662),(86,1044962114861064231),(89,14228775116),(91,1121498574078918771),(92,1121528813870252146),(93,7140032174808780615930571496308768),(94,13023761647441990115342),(96,14698094739),(97,8301967183855884673057),(98,120410416275590),(99,8302016731150715969650),(101,1126024162059640946),(103,12282232991),(104,94569476735023),(105,102815813951534),(106,9224389935591974813810),(108,94019452526638),(112,1080969475564634159),(113,23878683284364725808521241),(115,100615985537169),(116,97318256042030),(118,75567051244914955315789938),(120,8486344547653301190703),(121,7637672709877576908938),(124,824256598612434990),(125,4685689742280203780257419433869343),(127,1040432129975246986),(129,1499283),(133,569508639874070957905968783407),(136,8523413689381266964527),(138,1523894),(139,12550660142),(140,74957570217160815872958496),(141,127006076559406),(142,100617260425262),(144,12987070831176561827872),(148,127005875232814),(149,9335174021861613166706),(151,16644522030),(152,16778911790),(153,569516195771272634766690508847),(154,1085468126920122414),(156,15503401095),(159,69822218311739173887852591),(160,1010265462141119302712112185369),(163,103366643867762),(164,824246153319112750),(169,58488567355921001171205125268318715929),(173,123709890879645),(176,123709286916303),(177,1085468126852767790),(179,9224214307851964858415),(180,105563720744993),(181,6899775913785283199023),(182,71333560175304735051579531),(183,1035951624186085576),(184,1008911880251703329),(186,824256599484874798),(187,121508719665298),(188,1085462628623540270),(189,9224218816401005445167),(192,986401580642361391),(193,9224358427989453660206),(194,72844680538322124657705006),(195,9150670544632393170960),(197,127006143299630),(199,6936818045461967290415),(200,63775449080547921094746137),(201,1017933926202007666),(202,14697775127),(208,2031809),(209,132506655088754),(210,8117553796209116758130),(211,1035920284480356399),(212,87421510279214),(215,9334894775041994407982),(216,76171477306276167078764686),(217,1008911879848984609),(218,1085497266461089838),(220,2810232856299990934845175371964655147168571424),(221,1008911880117420065),(222,8855365002463449587776),(223,1040455223813054579),(224,716157013214773294),(226,1008911880117485601),(227,716158662482157614),(229,8781487939886305624110),(233,12282028078),(238,932345738648887327),(239,1013429776751526002),(241,16040714286),(243,1523776),(244,5132066158321991996705743103713312),(250,1121516168143847539),(263,76473745618639723655815282),(267,824246152782233646),(272,1085493969134690418),(274,942144),(275,120960977158258),(278,123707340349585),(280,1695859),(284,16175128691),(287,846779546564911218),(290,1342132616232787978),(291,1121528813869990002),(293,1080987069696835665),(299,13893025907),(300,1017933924523991154),(302,58034269161180827448770586),(303,9298023791699646570557),(305,1139547610761625714),(308,7464223873909382567510261274902572),(310,136901748514982),(312,9150409317152643817502),(314,58035191651562433044250768),(315,5071144682122899533368505380626446),(317,138553901629564),(318,1130536013192208592),(319,139104396042427),(323,119850727104539),(324,1499200),(327,932345738851205255),(329,9298194926832661831741),(331,1974454),(332,1121530463137849554),(347,74962293196215708481609896),(353,9150296712870456139806),(357,123705796771985),(360,100955857835763100998164497),(363,1013397887357427826),(365,8486430125393077067930),(367,1135043461982617789),(373,1085498914386649202),(375,932332544376094855),(379,819754100241612915),(384,279803768576604373966018437152),(387,1080984870673580113),(398,19647073926784454924361742),(407,76473782579687363916177523),(440,100616522227758),(442,126458133069938),(443,126457931768014),(444,34155069282441135797829663),(451,14698569842),(463,1121528264047263912),(478,15100780689),(482,15503376519),(488,123708951240861),(503,990912328303599755),(505,127005875159086),(530,708167595791243854139286085654),(531,1076463127560872050),(532,131957033328807),(554,6752228994339786801266),(563,132505379938449),(570,1080987069898670224),(571,1085493969134780530),(578,14295916658),(582,1126034062429274226),(585,1017933924591100018),(589,309514329630138468605683433504),(595,123158188507169),(608,12282380447),(613,96722588789153246367678496),(622,1013431426220671090),(623,9187559534127987933328),(640,139103053766856),(641,124259512238194),(642,15348200029416728420384),(643,1945599024791339022),(648,1139547610090717298),(652,1135030266232520860),(653,13893034119),(656,16845856882),(659,132506654826610),(667,136901681406105),(671,856720401243413320762238025787),(676,16980492402),(677,12322785372643577421855),(678,16711999689),(680,139104396042354),(681,34153888587224431340994577),(687,16779190318),(690,7464543298711831151550780046180406),(691,1008911880251736097),(692,1040432129908031626),(697,139102516559986),(703,8855364976076176875535),(706,139103321710737),(710,824246703410520199),(711,15237370936287136309265),(727,842271545871089778),(731,9335038892432046751883),(734,1139543211641364653),(743,138005152817266),(745,134705409843314),(747,134704335839346),(749,136905641074802),(750,120410080493682),(751,1017928977057505394),(752,15973441650),(756,119860996128883),(759,119860794826867),(760,1121528813870293106),(761,1126024166489366642),(763,1126024165952209010),(764,1126036811208630386),(765,1126020867820241035),(767,9187564043226246914162),(768,14698463346),(770,1080992019109970070),(771,12282126450),(772,16711590002),(780,1837534626316075062),(782,119860660609139),(789,1085462629361762350),(793,1117024664487059571),(796,124259512262770),(797,76171514195260713998024819),(799,1121520564580032626),(806,1139547610090455154),(807,986401580642394259),(809,127005875298350),(811,15973703794),(812,14697947250),(814,134155586986098),(815,102816619225202),(820,1099002566443196530),(821,8080516178031825715357),(822,846779546565165170),(825,102816619479154),(826,626472622134502461034737270899),(827,36574175444396339576037408),(828,14508844018487257410486286),(832,139104932921458),(834,123709823811791),(839,14698070130),(841,130868618266211813188427790),(842,164380478373928),(844,102815008776326),(846,16711917781),(848,9224493557419087405170),(849,76171514195260711783161971),(851,16644882547),(852,34155991687194967395319822),(853,126457662562382),(854,3383611),(866,136353267212366),(875,3383631),(876,3481935),(877,102816619348082),(879,16711852146),(882,3514715),(884,138554573168829),(889,132503030833198),(894,708163969013839053447290413078),(901,69521278336081311319507059),(905,16644489331),(906,16779190503),(907,8781632078167615832262),(909,1842040971433844776),(914,1121528813870399654),(916,76171514195260714602004595),(919,842273747041992818),(920,1080969473349263407),(926,69521278363136448215449715),(933,846779546565034098),(935,126456052252696),(941,75564763627946491797192819),(943,990912328102273183),(944,83567246254135),(946,8080520683831348682891),(952,14295416946),(956,842273746303803527),(968,594279228978066643760893263987),(970,9224358438433203503218),(980,15436529779),(1024,16644882614),(1030,16644882625),(1033,9335043413625672417484),(1036,3383583),(1040,1558330689396105298),(1045,3383599),(1071,100615985512590),(1074,14027399318),(1077,6752228994339652624518),(1081,19647258394216945615552526),(1082,842267148361449518),(1083,123709823656093),(1084,132503232192558),(1086,3514721),(1090,132506251952285),(1091,83566574952471),(1094,100616656707630),(1096,102814874558598),(1097,3383643),(1112,3481903),(1114,23878683261842879380979743),(1117,120407194820742),(1119,136353267761230),(1124,932347937941610635),(1130,1013412731167121555),(1141,136352328237120),(1142,136354475720800),(1148,842273747645841542),(1150,19647258394225192422604814),(1160,15906611389),(1169,19647110820264355939139598),(1173,14508844000472858901004302),(1180,3481969),(1181,1135030266030686301),(1183,71939129979843309844152458),(1190,120410684883144),(1193,9335178538109181067445),(1195,932332544376094859),(1208,123709756604576),(1210,1071953479747092526),(1213,132506252443855),(1222,123709890977992),(1227,1035951623313670344),(1229,100616455241779),(1230,138548934844507),(1237,824246153520562329),(1242,132506252378321),(1251,16175194339),(1257,126458535764150),(1262,1126020317460406426),(1268,981886983818403975),(1275,2039913),(1286,16711852243),(1289,1085494518957400233),(1297,1720455),(1308,16711999657),(1310,136905574195431),(1316,87420973490319),(1317,986403780672577675),(1320,1121528814205984976),(1322,12323141198251194712143),(1324,100617260621971),(1327,15791237168294584082458),(1335,1878069771875614780),(1348,34155991687204313848217632),(1355,132503232192657),(1382,15503450247),(1384,127005875232903),(1385,15503794326),(1388,15503646855),(1390,16712081639),(1391,16712081609),(1395,11806479192865622065184),(1406,136904634417358),(1409,9187564047074537840816),(1412,6715326495144419672203),(1429,9298280541962209190092),(1438,2398328957001978265617),(1439,136905574113449),(1447,16980492475),(1454,824246703410585742),(1463,103916399558813),(1465,123709018407069),(1468,309514329630133965006056054801),(1477,1878120897555611674),(1489,1139531116342476954),(1490,15975704609030874193934),(1493,1657454962584191024),(1504,14698340499),(1513,11806208973588706598929),(1515,102815075917971),(1528,15638012054),(1530,986391685037899935),(1532,824246153319137418),(1535,15973703867),(1546,1859699),(1547,71333560143779537324466315),(1548,927828394320977935),(1555,7600923336362504347663),(1567,12282093703),(1568,102815948431406),(1572,75565981279711082828652678),(1575,9224362949181602783366),(1581,109412078534791),(1583,1049465170840576134),(1584,9298172442926768193692),(1591,945855987910377618),(1592,123709286916241),(1600,12987016787981905813536),(1611,16779108559),(1613,1139534415615615175),(1631,131956831314032),(1636,1080995317645164591),(1641,123709756670152),(1642,8855364996965891448886),(1648,37783211921949165929889821),(1655,100059920670745),(1656,123709823377561),(1657,16175194158),(1661,824246703410618515),(1667,824246703410593945),(1673,123709823656095),(1678,132504104698036),(1680,12282380441),(1685,41875550106098430973608688668591390752),(1686,842273747646120104),(1699,6899906541816393212058),(1719,16712081577),(1721,1139513522210095258),(1728,1491059),(1730,1884275),(1742,2031731),(1752,11806425149670160719904),(1756,23878056036510077672480790),(1776,123709286514833),(1787,86441553765684210439553055),(1794,102816619585650),(1810,10551893420373096783894),(1811,139104933027954),(1815,126457663111246),(1817,1884342),(1818,126458871070816),(1827,279803768724178326555694850080),(1828,126456052187152),(1831,138555109589116),(1832,2031671),(1833,2031798),(1834,1657461559653957680),(1841,85766269542459),(1842,16980582514),(1843,79169199677487),(1845,136351656935452),(1850,981871590655615111),(1851,136349106462736),(1863,131945757810735),(1868,136354878177310),(1871,138553095626845),(1889,100617193595030),(1936,1884281),(1938,2031846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ee08a851b0189 0x1aec3098ae71005 0x394212407f9032 0x14ac250845f0966) (w 0x1874394863b0c5a 0xa8c03f805b0026 0x4c035807b00c2 0x13c402805300f2)) (q (w 0x1af4537880a80a7 0x56c2f580951b62 0x1b7c342862d09c6 0x3994009805b006a) (w 0x79c02d807900a6 0x129a029c78d100a 0x30c0298061806a 0x14c08a803503ba))) (q (q (w 0x30c01440538f1a 0x16c20c80368053 0x14d40c9403780a6 0x1e636f8b2a80d7) (w 0x165c004805704b9 0x79c143836308a6 0x1ef430380791016 0x146c01a803700d6)) (q (w 0x14c009805b022a 0xde3c6804f0462 0x14e22e8adf19a5 0x79a02bc061006d) (w 0xd401b80570052 0xde1f684368053 0x146c08481330965 0x4e0148013022a)))) (q (q (q (w 0x12cc19185d70c59 0x16c00981150212 0x1082009c04f0052 0x1f32014c281015a) (w 0x454009803500ce 0x313a02dc78d00af 0x22ec0e040618c6a 0x1f6a033c1091782)) (q (w 0x19c385406b8026 0x74c08483270ca6 0x31245d140678026 0x18c203cc6350a02) (w 0x42419384b70852 0x1fe36e8a5480f7 0x1ed2056cba50a0d 0x12cc640847b0a7e))) (q (q (w 0x1aec360889310fa 0xd449d80951b62 0x1ec6ce40b18026 0x2e9205ac05b022a) (w 0x4240318a490e62 0x92c2bf80ac8187 0xfcc79240c58fba 0x20840a440c98212)) (q (w 0x424259800908f6 0x35c64087d481af 0x24ec52f86e510fa 0x5240e3825f024a) (w 0x42400980350012 0x35c001821681af 0x181c3478e650f7a 0x2d408a80c90212))))) (q (q (q (q (w 0x42434740c980b6 0x36e222811881af 0x37606481e700d6 0x202c05d849b0fd1) (w 0xcc0348ba50dea 0x11140f480b101ce 0x45408480d700d6 0xd406e81e70546)) (q (w 0x2d400980c900b6 0x2bf2019c7f3100a 0x361403a805b870e 0x2c04740b18026) (w 0x163c35d408f8dbe 0x1d041578ae70f1a 0x202c0f387bd0fb6 0x2c0478e65060e))) (q (q (w 0x2c46c280330026 0x22058c80500ea 0x21941e340b58352 0x2c084852b096e) (w 0x3262c680088177 0x316c29681cf13d1 0x1a3c25b800b0176 0x1fec00986130212)) (q (w 0xcc08a80b10177 0x37603a811b0163 0xcc03a822d0229 0x8244cd833a81df) (w 0x1a435d88fd0d5a 0x1fa41b08bd3025a 0x1ac07ec7750e82 0x73c067410f8546)))) (q (q (q (w 0xcc06b8109021e 0x36743de80ef019f 0x1d406e811503ce 0x119429540dd900a) (w 0x2ae56980ab131a 0x45432980b701b9 0x176c25540b78162 0x14ac06f8c71090a)) (q (w 0x2c30385370c12 0x37404f83bd0026 0xcc08a80b1016e 0xb4407d873a81bf) (w 0x206436b878d0512 0xd8c3ed84cb0d76 0x2c183880b0f7a 0x14404f82890026))) (q (q (w 0x37c08a80b1016e 0x206437e878c80a3 0x204c04a8db10d76 0x14ac63884650906) (w 0xd4055898d01ca 0xcc1de80b10026 0x37dc3f4409580a2 0x36c435d88190f1a)) (q (w 0x25403587bd1cc6 0x2c41de81e70a9a 0x25601980dd00a2 0x27e29884df0a59) (w 0x1f6a055c7071ca9 0x2ac3c687410b1e 0x27c0f881bf060e 0xd404e80950e62)))))) (q (q (q (q (q (w 0x45406e80b10026 0x1f6a04ac03300a2 0x10f4055878d001a 0x2c0f3852b0546) (w 0x4c01680710c32 0x37430d80b10a72 0x201404a803300a2 0x9c03387aa801b)) (q (w 0x1e7a013c00d005a 0x42440587670102 0xb403e83bd0b0a 0x24e42b2863080a3) (w 0x1d9c1578bd30d7e 0xd43d0879f0e66 0x73c0948013005a 0x4c0138051013e))) (q (q (w 0xcc06e800d0162 0x7640178970804f 0x24e42b28028805f 0x1aec35f882b0dae) (w 0x1d9c224806917a6 0x1e843cf87a30e66 0xa6009802d006a 0x1cc404f81cf00f6)) (q (w 0x3740098035005e 0x9c058800d0066 0x1e841518d2a805f 0x10f431881090aba) (w 0x7642c285310596 0x374006802d006a 0x2fe2028c0270066 0x1e4400380cd0126)))) (q (q (q (w 0x73c01481090966 0xbc0288731013e 0x4c01a8acd004e 0x3401980dd0162) (w 0x76436f8de0804f 0xcc01380dd001a 0x79c06787bc8053 0x2c4013811b022a)) (q (w 0x44402800d0052 0x341c4358b5c801b 0x9c07381c4804f 0x42a013c19f0b1a) (w 0x2d7410b845501fe 0x33ec4d5813d01ea 0xd401381bb0366 0x9e01687ab033e))) (q (q (w 0xc9a014c00b08ed 0xa2016cd6f034e 0x340098d8500b6 0xbe3c6805700ea) (w 0x32019c1210281 0xbe03a802f15ba 0x67c0b48885094d 0xbe017800d006a)) (q (w 0x1a415084470159 0x361411c800c80a3 0x21c1b881ca80af 0x32033c009016a) (w 0x29402b8f250346 0x165402b80350a92 0x77a034c00d1e4a 0xbc32b8013039e))))) (q (q (q (q (w 0x1a400680570b2a 0x399c07e40759e4a 0x8b408487bd00d6 0x1d40f380690cae) (w 0x34792859500ae 0x44097802f022a 0x26d42f8822080d3 0x15c06b811480eb)) (q (w 0x19c017407b805e 0x181c0068cf3022a 0x15c08481c700cf 0x399203ec02f022a) (w 0x1d02040c06900ae 0x1ac043c7e916f2 0x2043de81e71016 0x1f4017801b00f6))) (q (q (w 0x58c103401b8fe6 0x15c033406b82f2 0x15c304806b022a 0x34017811500d2) (w 0x2bc00a832680cf 0x2442f803d152e 0x21c01c8a4908ce 0x181c3de87db1016)) (q (w 0x18240f3810906ea 0x20400980670fe6 0x454034802f00f6 0x202a009c00d00ae) (w 0x6c04080130372 0xd401381e700f6 0x4e0068069005e 0xbc00980bb0229)))) (q (q (q (w 0x2cfc2e78a12802b 0x5438a85ff040e 0x1a408a80130c12 0xce4006c00d00ae) (w 0x565a7800c8027 0x3200dc2e50019 0x16bc006402786f6 0xd60ac800c805f)) (q (w 0x3201cc1570019 0x554006403d8296 0x19e0a8800c80af 0x32034c3470019) (w 0xd34006406b8682 0x1f60a6800c80f7 0x32040c3510019 0x18dc006408786aa))) (q (q (w 0x27e1ac800c812b 0x32052c34f0019 0x148400640ab8c7a 0x2be1a2800c815b) (w 0x32058ce050019 0x34c00640b59882 0x2ee1b9800c816f 0x32066c3490019)) (q (w 0xcfc00640cf85da 0x35e1a1800c81a7 0x3206ec37f0019 0x1a6400640df86fa) (w 0x3be2ef800c81cf 0x3207dc8d50019 0x3c400640fd8bc2 0x3fe293800c81e3))))))) (q (q (q (q (q (q (w 0x32085c12b0019 0x18fc006410f9496 0x4565fa800c8227 0x3208ccbd70019) (w 0x351c006411b9a5a 0x486334800c823f 0x32093c66d0019 0x19d400641298ce6)) (q (w 0x4b66b9800c8257 0x32097c8910019 0x1b6c006413396de 0x4ee32f800c826f) (w 0x3209ec3ef0019 0x59c0064141847e 0x5160b5800c8287 0x320a4c27f0019))) (q (q (w 0x2ffc006414b8e5e 0x53e327800c829b 0x320a8c66b0019 0x1de400641558ebe) (w 0x5660bd800c82af 0x320adc74b0019 0xbac006415d8302 0x22e045800c82bf)) (q (w 0x320b1c1830019 0x9b400641658316 0x16602c800c82cf 0x320b4c1850019) (w 0x5b4006416b841e 0x5e63ad800c82db 0x320bdc4270019 0x17c00640198032)))) (q (q (q (w 0x5f60c7800c80bf 0x32050c0a10019 0x6bc006417f8b7a 0x60e3b2800c8303) (w 0x320c2c8750019 0x4c122402b8056 0x45e08b800c8027 0x320c4c8c90019)) (q (w 0x12c006418b91f2 0x236046800c8097 0x3204bc0970019 0x16dc0064147828e) (w 0x6360558130801b 0x2ac28180690f29 0x1ea429a80b7031a 0x964511800880d3))) (q (q (w 0x3c017418f870e 0x1ea429a80490a06 0x1ea40368800801f 0x17cc2fd406d801e) (w 0xe1c055818f0c16 0x48a0c7c6390cba 0xec40b9860107b2 0xc086817700ee)) (q (w 0x1e54347822713ba 0x4361c380ab010e 0x43401a8659005d 0x964281818f0132) (w 0x3c03487a90a6a 0x2c4281400f80da 0x1a600785350d4e 0x612036c88d02cd))))) (q (q (q (q (w 0x2d402580918122 0x3c034810d80da 0x5de08e80088247 0x5a0c7c6a302cd) (w 0x2413583710032 0x1a840b18391002f 0x2c40858493024e 0x1b409181511b0a)) (q (w 0x429a80ab00d2 0x9c103400f801e 0x1a6056855e8033 0x240a0818105bd) (w 0x4842fb811d0c0e 0x14d435380ad0162 0x2a44ba41239c66 0x78c0418043036a))) (q (q (w 0x10422980368087 0x78c036862b040e 0x12c0c24037810a 0x2e2c2824041816a) (w 0x52c04b81251276 0x3bc303847b0082 0x2c400785350c9a 0x361403488050116)) (q (w 0x3e3f98e330246 0x159c07c812f0119 0x3614058800f02e2 0x38cc000812300da) (w 0x34c095400f822e 0x25ec64d87168097 0x20e04a845d065e 0x34c042c2df0919)))) (q (q (q (w 0x214040408d815a 0x1cf41bb4081815a 0x2161bb8a0d0bde 0xeb431883d70bd1) (w 0x612042c085132e 0x1240c5809f0206 0x12671980ab0a36 0x38cc20c86a70115)) (q (w 0x22c30e839e81a7 0x12407cc06d0832 0x6c2024ce3301a6 0x3c0ba808301b2) (w 0x62c20c808b03c6 0x20e719851b016e 0x46c04f827d12f5 0x4d415b85c10de6))) (q (q (w 0x78c719818d0106 0x242041c00f08ba 0x38cc036851b016a 0x2dcc0c582748123) (w 0x430e80370a62 0x157c021845d0a36 0x22c00780530122 0x1240418e330832)) (q (w 0x6c02580b0806f 0x81c44681748087 0x2d47198043025a 0x17dc0464043816e) (w 0x1a9c05680b102b6 0x10e02185351c66 0x38cc02186a70295 0x1260868e328087)))))) (q (q (q (q (q (w 0x27c02c86050c61 0x52c042806d0156 0x38cc00780430092 0x1a9c07e4043806e) (w 0x26d2025c04319e6 0x2fc2df830f0c06 0x2bc0b3832301d2 0x10410380a9019a)) (q (w 0x1b4679800f016a 0x7c2020ce330abe 0x265c296846f0266 0x456f8d2102de) (w 0x38cc007806d006e 0x10c0258041014a 0xec434e852a806f 0x2460b85890b66))) (q (q (w 0xdc458189750c62 0x5a443c811b01ae 0x10401b801b019e 0x33cc025806d0abe) (w 0x6e719800f0086 0x38cc353813b01a9 0x6c03d80b70a6a 0x32c0c08176806f)) (q (w 0x14d404a86a70162 0x202020ce330036 0x1a9c05680b10bee 0xdc29a8e330082) (w 0x22020c049006f 0x21201ac039006a 0x3c08e803501f2 0xd601b801b1c66)))) (q (q (q (w 0x318200bc017024d 0x58c690808f03e2 0x32c0988391002e 0x44c32685f7012e) (w 0x401a80ad024e 0xdc007801b0a6a 0x63a00bc0411c66 0x2c4036811b00be)) (q (w 0x5c719800f006e 0x3c6c28068801f 0x36740b2400f822e 0x36040b24017801e) (w 0x194c0b3401b801e 0x3e00780170036 0x9a412d86950025 0x5e10c81668027))) (q (q (w 0xda41b582290025 0x21cc6dc86791246 0x1bc15186930e1e 0x8244fb86a88027) (w 0xa8c037844502ce 0x36043ed82890fe6 0x6e4028d9d001e 0x17c08d801902b1)) (q (w 0x4f44a64019812a 0x24055898d0bf6 0x3940fa84b2806b 0x186c00480310026) (w 0x2b64007880b006a 0x89429c854d0206 0x360400d80170032 0x212009c7db001e))))) (q (q (q (q (w 0x3c0098cc9029a 0x4e4028d9d0036 0x1e3200cc02712a5 0xe5a009cadd0026) (w 0xa7414f81530e36 0x6e35d86eb0066 0x13c6ce80131b09 0x39a009c0111b0a)) (q (w 0x8140684027959a 0xc60a1817905ee 0x2e92013c0270f51 0xce03181091d1e) (w 0xecc0b68bab0189 0x47c10384b701be 0x92c387809d03f2 0xec01980e10e62))) (q (q (w 0x4fc0048073008a 0x5c084885f0512 0x5c0678a58802f 0x3604009800f15a2) (w 0x217c061807e802f 0x1fc422281030212 0x184c00b86ab197e 0x5e6c08013001e)) (q (w 0x19c03e81570011 0x5e0098d81002e 0x2ac330893f0875 0x255c0818008806b) (w 0x146c01cc109006f 0x39c6c080170026 0x4c00b8d810a36 0xa24020c713002f)))) (q (q (q (w 0x1fdc2228a548087 0xcc30686c50dba 0x4c007810910be 0x20140208043002e) (w 0xcc31986a68067 0xf143534033802e 0x19c03e8009020a 0x4c01980410087)) (q (w 0x1540074017802e 0x5c60a87a90067 0x316c25b40418e26 0x2fc42e14049820e) (w 0x1e4761865510ca 0x34084885f00c2 0x3c0ae80090306 0x30fc0ce400d8026))) (q (q (w 0x5c006804b820a 0xb2006c0130082 0x147c2058d9d14a2 0x554241891102e6) (w 0x65c023818309c2 0x2ac084885f0012 0x3c006804b02ba 0x2602080170026)) (q (w 0x40c0848add0e15 0x39da006c013002e 0xecc3f986c500a2 0xa2408484b71492) (w 0x3c42f800d0206 0x12c02080090026 0x1ea2004c0130082 0x3054004800f0222)))))))) (q (q (q (q (q (q (w 0xc400f8034801b 0xc002808905de 0x24009800f001a 0xc08480128007) (w 0x240018013006e 0x4c0048003051e 0x1f403385688007 0x361402080130006)) (q (w 0x1240094003804a 0x764049819c800b 0x1e00381190202 0x1e4462f85450299) (w 0x2b7c16d40098c62 0x12cc25b800915ba 0x367442f8a490212 0x4c0018d81000e))) (q (q (w 0x2612b8007801e 0x1c00480390025 0x4c0738005800a 0x7640648026800f) (w 0x1403e80670006 0x41425940098026 0x15c03e879101ce 0xe0018013000a)) (q (w 0x1c6c2821f0e49 0x30540048d810006 0xc02187128007 0xe1188013000a) (w 0x163c482c30601 0x3c71280e5026d 0x1e8a003c0030116 0x1d3a004c7550656)))) (q (q (q (w 0x206413d8e350036 0x3603789231c4a 0xe44141823d012d 0x51c10182010412) (w 0x3c00180f10252 0x5e0018e648027 0x23b43d78cd50ced 0x20141bc87aa8037)) (q (w 0x22d43d5401f801e 0x3c00182470536 0x2c2200fc01f1ca6 0x2b43478795029e) (w 0x5c400f87da804f 0x5c400401f8f9a 0x1d84006402d803e 0x1f6c3d5800f110e))) (q (q (w 0x7c3e68171005a 0x3994475400d8f1a 0x1544400401f8006 0x3c1bc88051cca) (w 0x22fa016c7ab0006 0xc00f802d1cca 0xdb41de8e6a803f 0xa4a016ce4f0e8e)) (q (w 0xb41238e49077a 0x38c59e88050536 0x18441bc8617116a 0xc00788870656) (w 0x1214010402d8f56 0x14ac638846b08ca 0x1c459e800b0e72 0x38bc45f8009110e))))) (q (q (q (q (w 0x7c3e6802d0f46 0x3c00180ad0eba 0x263c680a7001a 0x389c29a816b0c51) (w 0xc05885730216 0xa041048128801b 0x7e001800f0546 0x8d479081870b85)) (q (w 0x81c14d82a10252 0x5f41ad86510732 0x484281801d02fe 0x5ec4e3815f01de) (w 0x3440285490292 0xc058800f0ae6 0x22c435d87cd003e 0x1c037868d1032))) (q (q (w 0xc004808b001e 0x5243c7400d82e2 0x5c1388e99000a 0x2404580b1001e) (w 0x343c181710006 0x7c07f8804800b 0x1bc003868d1162 0x5c4001808b001e)) (q (w 0x1bc00287cd0026 0x22c4001808b001e 0x240b880070d1a 0x7423b40058f1a) (w 0x271c07785030bee 0x2b407e86070e2a 0x7a006c0030162 0x1c037868d1162)))) (q (q (q (w 0x1e001808b001e 0x3440287cd0f1a 0x1600280090022 0x2b402b838701d9) (w 0x3a7c72340098006 0x33bc3ae40138022 0x201400780090026 0x143e687f3002e)) (q (w 0x5cc0cc401d8fb6 0x1340238077022a 0x1774113879513ba 0x7e0568057070e) (w 0x38bc009832b0e9d 0x543d5801f1c6a 0x201400e8cc906ea 0xc00787cd000a))) (q (q (w 0x22fc00880da8027 0x4c00787cd11da 0x3322009c297100a 0x2b4331800f00e2) (w 0x16a00ac0130006 0x3944001801501fe 0x267467040158f56 0x18a42f587750fd2)) (q (w 0x73c544855d1016 0x14ac29682a3087a 0x1d7400588050656 0x4c00b8003001e) (w 0x4400a80050f9a 0xc014401d8f56 0xc00e80ff003f 0x4e72980150026)))))) (q (q (q (q (q (w 0x4c05884c10009 0x4e02780058006 0x31ba00ac00301fd 0x106404583870142) (w 0x22c719401d8006 0x4c00180050832 0x4e0378276800b 0x1d02010c0250009)) (q (w 0x39d4015823d0aa6 0x2ec1d984b70136 0x10f410381ef0a96 0x2c29588770a5a) (w 0x1c440286091472 0x1433185950002 0x840078003015a 0x3c712868d0db2))) (q (q (w 0x1eac3ae87db01d6 0xa600280010f1a 0x9c281806b1a39 0x2b4331815f0002) (w 0x143318cc9003e 0x14d40078003015a 0x1200fc0290042 0x13c00fc01f0342)) (q (w 0x9c00b880c804f 0x8c0024029800a 0x1dcc0c887e68047 0x28400e8c6f0f16) (w 0xf4413d874f0c2e 0x14d401480010046 0x9c002801f0006 0x200400280010f56)))) (q (q (q (w 0x760028001004e 0x2b464b8009018d 0x1372004c0050006 0x14c42fc8d1302c2) (w 0x14d40ed8003015a 0x8472880050012 0x1400087ab003a 0xc5449140018022)) (q (w 0x4c00740059256 0x20143ed8003015a 0x1fcc001804f070e 0x274c2884009802a) (w 0x147a009c5350006 0xbc0d2810f080a 0x19641c380c10a06 0x14d400180990002))) (q (q (w 0x1f6a009c0090026 0xecc1f080b300ba 0xe1c30085dd13ba 0x14d404c800f015a) (w 0x4c01e81950006 0xa62004c0090006 0x15ac1d885f3093e 0x37413184110d02)) (q (w 0x389c59f82070146 0x4e00180ad0032 0x309c3e280bd0a49 0x13a4007804f037a) (w 0x243e487c70fa6 0xa8c45a87da8013 0x24007804f100a 0x39400240098026))))) (q (q (q (q (w 0x174c23384b31832 0x17c451e80b90536 0xc007804f048e 0x38cc00480330f9a) (w 0x1618e80048013 0x394c3c680090f55 0x2c469080008013 0x2625380090006)) (q (w 0x4e004800300e1 0x400181eb05ad 0x143d540158012 0x14ac03a8731000b) (w 0x3c0278c190016 0x1f3400a80090006 0x12005ce530026 0x1f3472480650542))) (q (q (w 0x1e34007800b002a 0x1c3e640058022 0x10640068005100a 0x2400280030116) (w 0x1a3a002c78d0022 0x14000800301ee 0x4e40738196800f 0x26002800101ee)) (q (w 0x21a005c18901e5 0xec02284170dd2 0xec40a2819d008e 0x4e4569877101ce) (w 0xc056800f01ee 0x11d400280170002 0x240e4851903a2 0x1c00280170002)))) (q (q (w 0x394400d4007809e 0x1c0078805009e 0x4400180ff0f9a 0x137429840079c66) (w 0x140008cf103aa 0x3ec00580070006 0x4002800703aa 0x1c07a8136800f)) (q (w 0x160008003000a 0xc01f4007804a 0x14000800703da 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h92 h95 h107 h108 h111 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4156,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z906 82),(R u34 Z1924 34),Z3004⟩,⟨Z340,(R (R Z1154 u31 31) u55 55),(R (R Z2088 u33 33) u43 43),Z3445⟩,⟨(R u107 Z551 107),(R u18 Z1308 18),Z2363,Z3814⟩,⟨Z723,Z1536,(R (R Z2776 u50 50) u53 53),Z3965⟩⟩,⟨⟨(R u65 Z130 65),(R Z964 u81 81),(R (R Z1983 u47 47) u55 55),(R u59 Z3079 59)⟩,⟨Z386,Z1190,(R u98 Z2151 98),Z3521⟩,⟨(R (R Z616 u92 92) u108 108),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2435,Z3874⟩,⟨Z778,(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2855 u117 117),Z4035⟩⟩,⟨⟨(R u65 Z227 65),Z1037,Z2014,Z3177⟩,⟨(R u65 Z437 65),Z1218,Z2242,Z3618⟩,⟨Z648,Z1479,Z2623,(R (R Z3913 u53 53) u117 117)⟩,⟨Z794,(R u107 Z1789 107),(R Z2910 u128 128),Z4063⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1094 18),Z2047,(R u127 Z3254 127)⟩,⟨(R Z509 u66 66),Z1254,(R Z2328 u111 111),Z3733⟩,⟨Z668,Z1503,Z2665,Z3938⟩,⟨Z816,Z1852,(R Z2959 u123 123),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4160 u53 53) u117 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z917,(R u98 Z1938 98),(R Z3016 u114 114)⟩,⟨Z344,Z1162,Z2096,Z3462⟩,⟨(R u107 Z557 107),(R u82 Z1331 82),Z2368,Z3829⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,Z2795,Z3972⟩⟩,⟨⟨Z184,(R u18 Z972 18),Z1990,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z399,Z1198,(R u98 Z2163 98),Z3543⟩,⟨Z622,(R (R Z1393 u95 95) u123 123),Z2476,Z3881⟩,⟨Z782,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2883 u55 55) u64 64),Z4044⟩⟩,⟨⟨(R u65 Z237 65),Z1052,Z2021,Z3209⟩,⟨(R u65 Z447 65),Z1225,(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨Z653,Z1491,Z2630,Z3917⟩,⟨Z804,Z1799,(R u59 Z2916 59),Z4070⟩⟩,⟨⟨Z310,(R u82 Z1109 82),Z2054,Z3319⟩,⟨Z517,Z1265,Z2332,Z3756⟩,⟨Z695,Z1513,Z2680,Z3945⟩,⟨Z820,(R (R Z1877 u33 33) u53 53),(R Z2964 u123 123),(R (R Z4128 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z941 u17 17),(R u98 Z1948 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨Z348,(R Z1176 u95 95),(R u107 Z2106 107),Z3467⟩,⟨Z574,Z1341,Z2374,Z3848⟩,⟨Z752,Z1552,(R (R Z2802 u114 114) u117 117),Z3978⟩⟩,⟨⟨Z194,(R u82 Z997 82),Z2003,(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z403,Z1210,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3595⟩,⟨Z631,Z1406,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3900⟩,⟨Z786,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2892,Z4049⟩⟩,⟨⟨Z247,(R (R Z1072 u81 81) u117 117),Z2039,Z3221⟩,⟨Z460,Z1231,Z2309,Z3644⟩,⟨Z658,(R Z1495 u95 95),Z2639,Z3924⟩,⟨Z808,(R u34 Z1811 34),Z2944,Z4077⟩⟩,⟨⟨Z323,(R u82 Z1119 82),Z2059,Z3328⟩,⟨(R u107 Z542 107),Z1277,Z2343,Z3762⟩,⟨Z711,Z1527,Z2691,Z3952⟩,⟨Z824,Z1893,Z2978,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z952,Z1958,(R u59 (R Z3042 u43 43) 59)⟩,⟨Z353,(R Z1181 u95 95),(R u34 Z2131 34),Z3496⟩,⟨(R Z612 u92 92),(R u59 Z1356 59),Z2378,Z3861⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R u127 Z2841 127),Z4025⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1009 82),(R Z2009 u111 111),(R u127 Z3162 127)⟩,⟨(R u1 Z417 1),Z1214,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3613⟩,⟨Z643,Z1447,Z2594,Z3906⟩,⟨Z790,(R u107 Z1777 107),Z2904,Z4056⟩⟩,⟨⟨Z281,(R u18 Z1081 18),Z2043,(R Z3225 u128 128)⟩,⟨Z492,Z1235,(R Z2324 u111 111),Z3684⟩,⟨Z664,(R Z1499 u95 95),(R Z2645 u123 123),Z3931⟩,⟨Z812,(R u98 Z1829 98),Z2955,Z4108⟩⟩,⟨⟨Z331,Z1129,Z2063,Z3382⟩,⟨Z546,(R Z1286 u81 81),Z2358,Z3799⟩,⟨Z719,Z1532,(R Z2699 u114 114),Z3958⟩,⟨Z829,(R u34 Z1911 34),Z2995,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4157,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),(R u98 Z1932 98),Z3007⟩,⟨Z341,(R (R Z1155 u31 31) u55 55),(R u107 Z2091 107),Z3452⟩,⟨(R u107 Z554 107),(R u82 Z1319 82),Z2364,Z3816⟩,⟨Z724,Z1538,(R (R Z2778 u50 50) u53 53),Z3966⟩⟩,⟨⟨Z172,(R Z966 u81 81),(R (R Z1984 u47 47) u55 55),(R u59 Z3080 59)⟩,⟨Z387,Z1191,(R u98 Z2152 98),Z3536⟩,⟨(R (R Z617 u92 92) u108 108),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z779,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2859,Z4038⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1046 u17 17) u53 53),Z2016,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z440 65),Z1222,Z2276,Z3619⟩,⟨Z650,Z1480,Z2624,Z3914⟩,⟨Z795,(R u107 Z1790 107),(R Z2911 u128 128),Z4064⟩⟩,⟨⟨Z300,(R u82 Z1103 82),Z2051,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨(R Z510 u66 66),(R Z1259 u17 17),Z2329,Z3735⟩,⟨Z669,Z1504,(R Z2671 u50 50),Z3939⟩,⟨Z817,Z1854,(R Z2960 u123 123),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4161 u53 53) u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,Z922,(R u98 Z1942 98),(R Z3017 u114 114)⟩,⟨Z345,Z1167,Z2100,Z3463⟩,⟨(R u107 Z558 107),(R u82 Z1332 82),Z2369,Z3830⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,Z2799,Z3975⟩⟩,⟨⟨Z185,(R u18 Z974 18),Z1991,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z400,Z1200,(R Z2166 u108 108),Z3559⟩,⟨Z625,Z1400,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3895⟩,⟨Z783,(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1057,Z2025,Z3210⟩,⟨(R u65 Z449 65),Z1226,(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z654,Z1492,Z2632,Z3918⟩,⟨Z805,(R u34 Z1801 34),Z2922,Z4073⟩⟩,⟨⟨Z315,(R u82 Z1113 82),Z2055,Z3321⟩,⟨Z518,Z1268,Z2333,Z3758⟩,⟨Z700,Z1515,Z2681,Z3946⟩,⟨Z821,Z1880,Z2965,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,Z948,(R u98 Z1949 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨Z349,(R Z1177 u95 95),Z2109,Z3488⟩,⟨Z575,(R u59 Z1345 59),Z2375,Z3852⟩,⟨Z755,Z1606,(R (R Z2804 u114 114) u117 117),Z3979⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z999 82),(R Z2005 u111 111),(R u127 Z3151 127)⟩,⟨Z404,Z1211,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3596⟩,⟨Z632,Z1411,(R (R Z2487 u108 108) u128 128),Z3901⟩,⟨Z787,Z1746,Z2897,Z4050⟩⟩,⟨⟨Z275,(R (R Z1074 u81 81) u117 117),Z2040,Z3222⟩,⟨Z462,Z1232,Z2319,Z3661⟩,⟨Z659,(R Z1496 u95 95),(R Z2641 u123 123),Z3925⟩,⟨Z809,(R u34 Z1813 34),Z2945,Z4078⟩⟩,⟨⟨Z328,(R u82 Z1120 82),Z2060,Z3335⟩,⟨Z543,Z1280,Z2345,Z3763⟩,⟨Z713,Z1528,Z2693,Z3955⟩,⟨Z825,(R (R Z1899 u97 97) u117 117),(R Z2989 u50 50),(R (R Z4136 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z960,Z1962,Z3071⟩,⟨Z377,Z1182,(R u34 Z2132 34),Z3498⟩,⟨(R Z613 u108 108),(R u59 Z1357 59),Z2379,Z3866⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R u127 Z2849 127),(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1012 82),(R Z2010 u111 111),(R u127 Z3163 127)⟩,⟨(R u1 Z426 1),Z1215,Z2236,Z3614⟩,⟨Z645,(R (R Z1470 u31 31) u61 61),(R u59 Z2603 59),Z3908⟩,⟨Z791,Z1778,(R Z2906 u128 128),Z4059⟩⟩,⟨⟨Z282,(R u18 Z1083 18),Z2044,(R Z3226 u128 128)⟩,⟨Z498,Z1236,(R Z2325 u111 111),Z3686⟩,⟨Z665,Z1500,(R Z2646 u123 123),Z3934⟩,⟨Z813,(R u98 Z1837 98),Z2956,(R (R Z4109 u53 53) u117 117)⟩⟩,⟨⟨Z333,Z1132,Z2064,Z3395⟩,⟨(R u107 Z547 107),(R u18 Z1299 18),Z2359,Z3800⟩,⟨Z720,Z1533,Z2753,Z3959⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),Z2997,(R (R Z4153 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4158 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R u98 Z1936 98),(R Z3013 u114 114)⟩,⟨Z342,Z1156,(R u107 Z2093 107),Z3456⟩,⟨Z555,(R u82 Z1322 82),Z2365,Z3823⟩,⟨(R Z746 u47 47),Z1539,Z2793,Z3969⟩⟩,⟨⟨Z175,(R Z967 u81 81),Z1985,(R u59 Z3081 59)⟩,⟨Z388,Z1192,(R u98 Z2160 98),Z3540⟩,⟨Z618,(R (R Z1391 u92 92) u123 123),(R (R Z2459 u47 47) u64 64),Z3878⟩,⟨Z780,(R (R Z1656 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1048 u17 17) u53 53),Z2019,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z443 65),Z1223,Z2285,Z3620⟩,⟨Z651,Z1482,Z2626,Z3915⟩,⟨Z796,(R u107 Z1792 107),Z2912,Z4067⟩⟩,⟨⟨Z308,(R u82 Z1107 82),Z2052,Z3317⟩,⟨Z512,Z1262,Z2330,Z3739⟩,⟨Z670,Z1509,Z2678,Z3940⟩,⟨Z818,Z1867,(R Z2961 u123 123),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,Z934,(R u98 Z1943 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z346,Z1168,(R u107 Z2102 107),Z3464⟩,⟨Z559,(R u82 Z1334 82),Z2370,Z3831⟩,⟨(R (R Z750 u31 31) u47 47),Z1548,(R (R Z2800 u114 114) u117 117),(R (R Z3976 u53 53) u117 117)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z981 18),Z1994,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z401,Z1201,(R u107 Z2211 107),Z3589⟩,⟨Z628,Z1401,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3896⟩,⟨Z784,(R u98 Z1736 98),Z2889,Z4046⟩⟩,⟨⟨(R u65 Z239 65),Z1063,Z2028,Z3211⟩,⟨(R u65 Z450 65),Z1227,(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z656,Z1493,Z2633,Z3919⟩,⟨Z806,(R u34 Z1802 34),(R u59 Z2928 59),(R (R Z4074 u53 53) u117 117)⟩⟩,⟨⟨Z318,(R u82 Z1114 82),Z2056,Z3324⟩,⟨Z539,Z1273,Z2339,Z3759⟩,⟨Z701,Z1516,Z2682,Z3949⟩,⟨Z822,Z1882,Z2966,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,Z950,(R u98 Z1950 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨Z350,(R Z1179 u95 95),(R Z2115 u97 97),Z3491⟩,⟨Z592,(R u59 Z1350 59),Z2376,Z3854⟩,⟨(R Z772 u111 111),(R (R Z1628 u31 31) u64 64),(R u127 Z2837 127),Z3980⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1000 82),(R Z2006 u111 111),(R u127 Z3153 127)⟩,⟨Z405,Z1212,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3602⟩,⟨Z633,Z1412,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3902⟩,⟨Z788,Z1765,Z2898,Z4053⟩⟩,⟨⟨Z276,Z1076,Z2041,Z3223⟩,⟨Z486,Z1233,Z2321,Z3663⟩,⟨Z660,(R Z1497 u95 95),(R Z2642 u123 123),Z3928⟩,⟨Z810,(R u98 Z1826 98),Z2946,Z4104⟩⟩,⟨⟨Z329,(R u82 Z1121 82),Z2061,Z3337⟩,⟨Z544,(R Z1282 u81 81),Z2356,Z3764⟩,⟨Z715,Z1529,(R Z2696 u114 114),(R (R Z3956 u53 53) u117 117)⟩,⟨Z826,(R (R Z1901 u97 97) u117 117),Z2992,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z961,(R (R Z1979 u47 47) u55 55),(R u59 Z3074 59)⟩,⟨Z378,Z1184,(R u34 Z2137 34),Z3500⟩,⟨(R (R Z614 u92 92) u108 108),(R u59 Z1361 59),Z2380,Z3868⟩,⟨(R (R Z776 u95 95) u111 111),Z1646,(R u127 Z2850 127),Z4030⟩⟩,⟨⟨(R u65 Z225 65),Z1023,Z2011,(R u127 Z3166 127)⟩,⟨Z429,Z1216,Z2240,Z3615⟩,⟨Z646,(R (R Z1471 u31 31) u61 61),(R u59 Z2614 59),Z3909⟩,⟨Z792,(R u107 Z1780 107),(R Z2907 u128 128),(R (R Z4060 u53 53) u117 117)⟩⟩,⟨⟨Z287,(R u18 Z1088 18),Z2045,(R Z3227 u128 128)⟩,⟨Z504,Z1241,(R Z2326 u111 111),Z3688⟩,⟨Z666,Z1501,Z2647,(R (R Z3935 u53 53) u117 117)⟩,⟨Z814,(R u98 Z1838 98),Z2957,Z4110⟩⟩,⟨⟨Z334,(R (R Z1151 u31 31) u55 55),Z2070,Z3399⟩,⟨(R u107 Z548 107),(R u18 Z1302 18),Z2361,Z3810⟩,⟨Z721,Z1534,Z2767,Z3960⟩,⟨(R u18 Z894 18),(R u34 Z1918 34),Z2998,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4159 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),(R Z3015 u114 114)⟩,⟨Z343,Z1161,(R u107 Z2094 107),Z3460⟩,⟨(R u107 Z556 107),(R u82 Z1323 82),Z2367,Z3826⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,Z2794,Z3971⟩⟩,⟨⟨Z176,(R Z969 u81 81),Z1988,Z3091⟩,⟨Z393,Z1197,(R u98 Z2161 98),Z3542⟩,⟨Z621,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨Z781,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z4041⟩⟩,⟨⟨(R u65 Z233 65),Z1051,Z2020,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z446 65),Z1224,(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z652,Z1490,Z2627,Z3916⟩,⟨Z797,(R Z1795 u97 97),(R u59 Z2915 59),Z4069⟩⟩,⟨⟨Z309,(R u82 Z1108 82),Z2053,Z3318⟩,⟨Z513,Z1264,Z2331,Z3741⟩,⟨Z694,Z1510,Z2679,Z3944⟩,⟨Z819,(R (R Z1875 u33 33) u53 53),(R Z2962 u123 123),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,Z935,(R u98 Z1944 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨Z347,Z1174,(R u107 Z2103 107),Z3465⟩,⟨Z565,(R Z1337 u92 92),Z2371,Z3832⟩,⟨Z751,Z1551,(R (R Z2801 u114 114) u117 117),Z3977⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z985 18),Z1996,(R (R (R Z3121 u92 92) u108 108) u123 123)⟩,⟨Z402,Z1202,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3591⟩,⟨Z630,Z1404,(R (R Z2485 u111 111) u128 128),Z3897⟩,⟨Z785,(R u98 Z1739 98),Z2891,Z4048⟩⟩,⟨⟨Z244,(R (R Z1071 u81 81) u117 117),Z2031,Z3220⟩,⟨(R u65 Z452 65),Z1228,Z2307,Z3641⟩,⟨Z657,(R Z1494 u95 95),Z2636,Z3923⟩,⟨Z807,(R u34 Z1810 34),Z2943,Z4075⟩⟩,⟨⟨Z320,(R u82 Z1115 82),Z2057,Z3327⟩,⟨Z541,Z1274,Z2341,Z3761⟩,⟨Z707,Z1525,Z2690,Z3951⟩,⟨Z823,Z1887,Z2977,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,Z951,Z1955,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z351,(R Z1180 u95 95),(R u34 Z2125 34),Z3493⟩,⟨Z593,(R u59 Z1351 59),Z2377,Z3857⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R u127 Z2840 127),Z4019⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1008 82),(R Z2008 u111 111),(R u127 Z3154 127)⟩,⟨(R u1 Z408 1),Z1213,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3604⟩,⟨Z634,Z1413,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3903⟩,⟨Z789,(R (R Z1770 u33 33) u43 43),Z2901,Z4055⟩⟩,⟨⟨Z277,(R u18 Z1077 18),Z2042,(R Z3224 u128 128)⟩,⟨Z489,Z1234,(R Z2323 u111 111),Z3680⟩,⟨Z663,Z1498,(R Z2644 u123 123),Z3930⟩,⟨Z811,(R u98 Z1828 98),Z2948,Z4105⟩⟩,⟨⟨Z330,Z1126,Z2062,Z3339⟩,⟨(R u107 Z545 107),(R Z1285 u81 81),Z2357,Z3794⟩,⟨Z716,Z1530,(R Z2697 u114 114),Z3957⟩,⟨Z828,(R (R Z1903 u97 97) u117 117),Z2994,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z963,(R (R Z1982 u47 47) u55 55),(R u59 Z3075 59)⟩,⟨Z385,Z1187,(R u98 Z2148 98),Z3517⟩,⟨(R (R Z615 u92 92) u108 108),Z1381,Z2381,Z3873⟩,⟨Z777,(R (R Z1653 u92 92) u95 95),(R u127 Z2852 127),Z4034⟩⟩,⟨⟨(R u65 Z226 65),Z1025,Z2013,(R Z3175 u117 117)⟩,⟨(R u65 Z434 65),Z1217,Z2241,Z3617⟩,⟨Z647,Z1478,Z2621,Z3912⟩,⟨Z793,(R u107 Z1781 107),(R Z2909 u128 128),Z4061⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1093 18),Z2046,(R Z3229 u128 128)⟩,⟨(R Z506 u66 66),Z1247,Z2327,Z3703⟩,⟨Z667,Z1502,Z2652,Z3936⟩,⟨Z815,(R u98 Z1841 98),Z2958,Z4111⟩⟩,⟨⟨Z336,(R (R Z1153 u31 31) u55 55),Z2083,Z3405⟩,⟨Z550,(R u18 Z1303 18),Z2362,Z3813⟩,⟨Z722,Z1535,Z2768,Z3964⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),Z3003,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
