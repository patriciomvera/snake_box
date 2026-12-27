import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (lf 123705863954589) (lf 1581121) (lf 127558852591782)) (node (node (lf 918828892453707914) (lf 10940022812) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637881001) (lf 1679437) (lf 132506990739664)) (node (node (lf 117108525703317) (lf 12886327360) (lf 117108525703317) (lf 117108525703317)) (lf 63225610018867) (lf 1089990970819895442) (lf 139104127525053)) (node (node (lf 102814874558603) (lf 15033172046) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023577) (lf 68725987057749) (lf 3440955))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 7084274890716363292816) (lf 811075) (lf 136904835670185)) (node (node (lf 783713206245908618) (lf 10603487262) (lf 783713206245908618) (lf 783713206245908618)) (lf 7315234859) (lf 15906611405) (lf 134156727894226)) (node (node (lf 100615582834835) (lf 12214452278) (lf 100615582834835) (lf 100615582834835)) (lf 8929061900174174208146) (lf 1098999269653364884) (lf 3514795)) (node (node (lf 86322065875085) (lf 138552827412566) (lf 86322065875085) (lf 86322065875085)) (lf 1414163272303001642) (lf 139103322218709) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 102264245534736) (lf 110511187370119) (lf 110511187370119)) (lf 1482915) (lf 127007083520135) (lf 129758144315562)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524510375) (lf 62128917192721) (lf 139104664576213)) (node (node (lf 84628054252200188107210772) (lf 123157785346106) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622741) (lf 66526963769431) (lf 3490077)) (node (node (lf 17044242358287) (lf 15435874405) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311931) (lf 53332287299617) (lf 3408215))) (node (node (node (lf 13624254603) (lf 11678187544) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 15638077641) (lf 925803)) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 63227757748243) (lf 1693419987324829752)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957911) (lf 121510733439179) (lf 3424553)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 133056343859362) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 123705863954577) (lf 1441187618913452080) (lf 66527500755017)) (node (node (lf 17043571204103) (lf 105563585773596) (lf 17043571204103) (lf 17043571204103)) (lf 10994736873683535806474) (lf 6241787981) (lf 132506722107568)) (node (node (lf 17044108140551) (lf 14631157850) (lf 17044108140551) (lf 17044108140551)) (lf 63225610002451) (lf 7852433491) (lf 139104060407996)) (node (node (lf 120407194820747) (lf 16107044942) (lf 120407194820747) (lf 120407194820747)) (lf 101717107875993) (lf 68725718491165) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 11953940565911115726914) (lf 1925227)) (node (node (lf 9346855575561) (lf 102265185058846) (lf 9346855575561) (lf 9346855575561)) (lf 7315365933) (lf 5436465227) (lf 2007157)) (node (node (lf 118208171548823) (lf 12214640694) (lf 118208171548823) (lf 118208171548823)) (lf 4094074931) (lf 1540279456911376406) (lf 3211535)) (node (node (lf 103914386137229) (lf 128657491050586) (lf 103914386137229) (lf 103914386137229)) (lf 12685107379) (lf 139103322218653) (lf 3457353))) (node (node (node (lf 900812294115631238) (lf 117657408552976) (lf 900812294115631238) (lf 900812294115631238)) (lf 98967590600866) (lf 1646665) (lf 110016382146554406048989228)) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 132505178579089) (lf 139104933028021)) (node (node (lf 88520954929289) (lf 131953878499386) (lf 88520954929289) (lf 88520954929289)) (lf 16443154581) (lf 66526963769429) (lf 3473695)) (node (node (lf 1288046537603203086) (lf 16912449637) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 35738221912093) (lf 1585320401054597152) (lf 3293529))) (node (node (node (lf 11476885643) (lf 10201096216) (lf 11476885643) (lf 11476885643)) (lf 3825606697) (lf 1663051) (lf 876623)) (node (node (lf 14161207443) (lf 15704342563) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 102158438020455122562727954) (lf 16712106168)) (node (node (lf 32437539397643) (lf 639043) (lf 32437539397643) (lf 32437539397643)) (lf 100617327796375) (lf 990912328639266970) (lf 3211569)) (node (lf 18143888220177) (lf 9298023808194401697964) (lf 893029) (lf 3342691)))) (node (node (node (node (lf 89070240874630) (lf 3252619) (lf 89070240874630) (lf 89070240874630)) (lf 123705863938201) (lf 12953559201) (lf 136905372803303)) (node (node (lf 43432789794823) (lf 119857237147676) (lf 43432789794823) (lf 43432789794823)) (lf 129205167055019) (lf 6241755149) (lf 1666395641519816786)) (node (node (lf 30238650327059) (lf 15704899690) (lf 30238650327059) (lf 30238650327059)) (lf 133602945179827) (lf 6241820693) (lf 3195139)) (node (node (lf 8043618172539944263826) (lf 119861129461846) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 136901614280857) (lf 123709890977997) (lf 3473729))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 1466531) (lf 14228750536) (lf 7181459499)) (node (node (lf 114910844559503) (lf 117658348077086) (lf 114910844559503) (lf 114910844559503)) (lf 15906218155) (lf 5302214671) (lf 68727597867093)) (node (node (lf 118209782145171) (lf 133053121708086) (lf 118209782145171) (lf 118209782145171)) (lf 7852204085) (lf 118211594469526) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 138553095848026) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399583387) (lf 8265136760400524181660) (lf 3457359))) (node (node (node (lf 1812062219) (lf 128652524994576) (lf 1812062219) (lf 1812062219)) (lf 10847144904496058220550) (lf 7047094345) (lf 139104127639757)) (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 132506252353681) (lf 1117027414004367540)) (node (node (lf 6789122479188201341064) (lf 12885450816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30239992635415) (lf 66526963769369) (lf 3195173)) (node (node (lf 720663361889681550) (lf 136354877866086) (lf 720663361889681550) (lf 720663361889681550)) (lf 139100906021045) (lf 15101296800) (lf 3490139))) (node (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (lf 89464347826477860678582280) (lf 99740291179273090748661770) (lf 7584194665)) (node (node (lf 7748434236364146507923) (lf 16241279011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 50029859659787) (lf 827459) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558581) (lf 120410617757850) (lf 3309875)) (node (lf 53328528777233) (lf 1581215) (lf 6913024039) (lf 3309929)))) (node (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 106113677861009) (lf 869298094524989600) (lf 136904835915945)) (node (node (lf 87420906365063) (lf 131951865233436) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 13758980237) (lf 134706483716307)) (node (node (lf 47832447049751) (lf 16912859260) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 14295916693) (lf 3293443)) (node (node (lf 85837127663781805736280084) (lf 128657222615126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 121510733455517) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 9663963152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 434221) (lf 56630687948871) (lf 130307900137643)) (node (node (lf 114910844559497) (lf 126454441230366) (lf 114910844559497) (lf 114910844559497)) (lf 12684992653) (lf 53331750412365) (lf 112434676557187076642734132)) (node (node (lf 6715326495144419672198) (lf 12482797626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685058227) (lf 118211594469526) (lf 3490073)) (node (node (lf 8117414157133615890572) (lf 131956428636256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 9298167940976408625308) (lf 3277139))) (node (node (node (lf 5033517067) (lf 138548129792016) (lf 5033517067) (lf 5033517067)) (lf 127005875364007) (lf 99135754527527676485877768) (lf 139104396091565)) (node (node (lf 5570256915) (lf 14362001443) (lf 5570256915) (lf 5570256915)) (lf 62126769446929) (lf 1728595) (lf 66528305946681)) (node (node (lf 828750302635278472) (lf 123158187999296) (lf 828750302635278472) (lf 828750302635278472)) (lf 1396146674501730326) (lf 1558296054712647754) (lf 3326245)) (node (node (lf 35736342749213) (lf 136355146301546) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138589) (lf 1859683) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 133051108442136) (lf 95118293082253) (lf 95118293082253)) (lf 12416589993) (lf 129207314768011) (lf 7584161841)) (node (node (lf 10182981059645553156114) (lf 16912449571) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607889) (lf 133605092909203) (lf 1711436585126035516)) (node (node (lf 87421711769739) (lf 16643981379) (lf 87421711769739) (lf 87421711769739)) (lf 66524279136281) (lf 68725987057755) (lf 3506487)) (node (lf 53330676293657) (lf 1499311) (lf 128108608413863) (lf 3342701))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3391859) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357598865) (lf 35738222010417) (lf 127008761233574)) (node (node (lf 1171471) (lf 11678220316) (lf 1171471) (lf 1171471)) (lf 15637749897) (lf 5436448843) (lf 132506990739632)) (node (node (lf 954862087519248530) (lf 1425475) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878454323) (lf 1744981) (lf 139104597410012)) (node (node (lf 120407060603019) (lf 827470) (lf 120407060603019) (lf 120407060603019)) (lf 101717107974297) (lf 68725987057741) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 8265006124671624773784) (lf 630857) (lf 1080992019110232232)) (node (node (lf 783713206245908614) (lf 10940039198) (lf 783713206245908614) (lf 783713206245908614)) (lf 4094042157) (lf 14832738445) (lf 134156727894194)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 8929061901273685835922) (lf 1761367) (lf 3547567)) (node (node (lf 103914386186389) (lf 123159932829786) (lf 103914386186389) (lf 103914386186389)) (lf 1414163272303001626) (lf 123709890928797) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 105562780467216) (lf 92919001391241) (lf 92919001391241)) (lf 1417385) (lf 127008023044231) (lf 129207784521898)) (node (node (lf 7674638256168252850316) (lf 138549069316126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702699) (lf 101553901283135817486237712) (lf 139104664576181)) (node (node (lf 84628054252200188107210760) (lf 12483076154) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443187381) (lf 53332287348761) (lf 3359007)) (node (node (lf 1288047087694594070) (lf 15704342629) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723570860077) (lf 1585320401323098192) (lf 3424599))) (node (node (node (lf 10403045515) (lf 100065759117336) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 14027399305) (lf 925799)) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 50029859676187) (lf 133053792796736) (lf 50029859676187) (lf 50029859676187)) (lf 12416639143) (lf 121510733439131) (lf 3244331)) (node (node (lf 35736342749201) (lf 136355683172466) (lf 35736342749201) (lf 35736342749201)) (lf 139100905971869) (lf 133056612294818) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (lf 123708011454623) (lf 1441187618913452064) (lf 66527500754985)) (node (node (lf 43431850270727) (lf 10469531676) (lf 43431850270727) (lf 43431850270727)) (lf 129204361732267) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 30238650343447) (lf 15033811040) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 6241853525) (lf 1139544861982818492)) (node (node (lf 120409073868947) (lf 16241279054) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 811043) (lf 1679561) (lf 7315742795)) (node (node (lf 44533509398543) (lf 105563719991326) (lf 44533509398543) (lf 44533509398543)) (lf 7315234829) (lf 5436465223) (lf 68727597867123)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 7852171315) (lf 1540278906820018198) (lf 3244303)) (node (node (lf 121506572181645) (lf 131956025983066) (lf 121506572181645) (lf 121506572181645)) (lf 12685107371) (lf 139103053717661) (lf 3342667))) (node (node (node (lf 900812294652502150) (lf 123154966773776) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 5436416071) (lf 139104396091627)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (lf 11745452175) (lf 132506252353737) (lf 136905641074869)) (node (node (lf 101715631349911) (lf 133053390143546) (lf 101715631349911) (lf 101715631349911)) (lf 9002857885867424759956) (lf 53332287332377) (lf 3490079)) (node (node (lf 10805829787) (lf 128658296356966) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 123709890896033) (lf 3359067))) (node (node (node (lf 13624369291) (lf 10201186328) (lf 13624369291) (lf 13624369291)) (lf 3288670217) (lf 50033081294923) (lf 843855)) (node (node (lf 12013756563) (lf 15704809578) (lf 12013756563) (lf 12013756563)) (lf 132503030849681) (lf 120410953392339) (lf 16712007864)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 12282290327) (lf 120960977617050) (lf 3244337)) (node (lf 35736342732825) (lf 1581243) (lf 958565) (lf 3178857)))) (node (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 12953526433) (lf 132506789404873)) (node (node (lf 9961593089371192508422) (lf 123155772080156) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 129204361715851) (lf 14027432139) (lf 1666395641519816754)) (node (node (lf 47830836371475) (lf 16107552880) (lf 47830836371475) (lf 47830836371475)) (lf 133603213615283) (lf 7852433429) (lf 3227907)) (node (node (lf 8043618172539944263818) (lf 123159664394326) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115288604825) (lf 139103322218715) (lf 3506497))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 1859747) (lf 1630279) (lf 7181262891)) (node (node (lf 114908697043081) (lf 119857371365406) (lf 114908697043081) (lf 114908697043081)) (lf 12685025453) (lf 5302181903) (lf 68727597867061)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 4094074901) (lf 14430126230) (lf 3277077)) (node (node (lf 8117414157133615939732) (lf 15033213024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550824107) (lf 9298167940976811344028) (lf 3490127))) (node (node (node (lf 2885804043) (lf 131951059927056) (lf 2885804043) (lf 2885804043)) (lf 127005338443943) (lf 5436416009) (lf 139104127639725)) (node (node (lf 3422740499) (lf 12886237248) (lf 3422740499) (lf 3422740499)) (lf 62126769446957) (lf 1080987069898653896) (lf 1135041812513849524)) (node (node (lf 720660063086346376) (lf 12885540928) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437233557518980268054) (lf 66526426767385) (lf 3227941)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 103916399599773) (lf 123709823778976) (lf 3539291))) (node (node (node (lf 24740957921293) (lf 126454038577176) (lf 24740957921293) (lf 24740957921293)) (lf 11879653543) (lf 129207314784459) (lf 7584194641)) (node (node (lf 15944596496403) (lf 16241680498) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 120410819158163) (lf 1711436585663037532)) (node (node (lf 50031738740763) (lf 15435874371) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 1810525) (lf 3359031)) (node (lf 53330676293661) (lf 1532087) (lf 6912794663) (lf 3342697)))) (node (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (lf 123705863905425) (lf 581699) (lf 136905372803273)) (node (node (lf 96216999387271) (lf 133051376877596) (lf 96216999387271) (lf 96216999387271)) (lf 3288703019) (lf 14832771277) (lf 134706483716275)) (node (node (lf 47832446984199) (lf 102266795671606) (lf 47832446984199) (lf 47832446984199)) (lf 133603213598867) (lf 16443482325) (lf 3326211)) (node (node (lf 85837127663781805736280076) (lf 131955757547606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7084382990303170461848) (lf 139103053766861) (lf 3195205))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (lf 10773348927599370633250) (lf 98531217785703672605851654) (lf 129207851638955)) (node (node (lf 114910844690577) (lf 128653464518686) (lf 114910844690577) (lf 114910844690577)) (lf 15906349229) (lf 53331750412361) (lf 139104933028083)) (node (node (lf 7896026205551422750854) (lf 12482887738) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170901) (lf 53332287348821) (lf 3522841)) (node (node (lf 1302559) (lf 133055940280416) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 1843297) (lf 3293523))) (node (node (node (lf 9597722763) (lf 85772107743256) (lf 9597722763) (lf 9597722763)) (lf 127005338427527) (lf 14027399367) (lf 132507057627309)) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (lf 11216124826914660876304) (lf 63227757764691) (lf 1693419988130267224)) (node (node (lf 828750302635262088) (lf 12885729344) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396146124410372118) (lf 1558296054712647706) (lf 3162407)) (node (node (lf 53328528793629) (lf 138554169589866) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472885) (lf 106993846205060452603936802) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 136349643374616) (lf 112710479126669) (lf 112710479126669)) (lf 11879653513) (lf 128657491853515) (lf 7583965233)) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 133605361344659) (lf 139104664527069)) (node (node (lf 120407194837147) (lf 16912449603) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 53332555816989) (lf 3522871)) (node (lf 53330676293649) (lf 1499295) (lf 127008828350631) (lf 3285391))))) (node (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (lf 106113677910169) (lf 35738222010401) (lf 1908841)) (node (node (lf 17043571204107) (lf 100066027552796) (lf 17043571204107) (lf 17043571204107)) (lf 8560118009301034123400) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 1425486) (lf 1237015) (lf 1237015)) (lf 32439284424723) (lf 5973385299) (lf 139104597409980)) (node (node (lf 120409073885339) (lf 15435874382) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 53332555702301) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 696393) (lf 1117020816129196200)) (node (node (lf 783713206178758790) (lf 11678236702) (lf 783713206178758790) (lf 783713206178758790)) (lf 3288702989) (lf 15906480269) (lf 134156727763122)) (node (node (lf 87421443301511) (lf 119858981978166) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 1540279456911474758) (lf 3383707)) (node (node (lf 103914654638229) (lf 14630559834) (lf 103914654638229) (lf 103914654638229)) (lf 1414163272302936090) (lf 139103322218701) (lf 3162439))) (node (node (node (lf 110511187435657) (lf 9664225296) (lf 110511187435657) (lf 110511187435657)) (lf 1482921) (lf 117661167575174) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 1425443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 132506252353741) (lf 134706483601589)) (node (node (lf 84122774184073) (lf 126456320278586) (lf 84122774184073) (lf 84122774184073)) (lf 12685058197) (lf 66526426882121) (lf 3408159)) (node (node (lf 1288047087694594062) (lf 16107044965) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 68723570860061) (lf 1585320401323098144) (lf 3490135))) (node (node (node (lf 11476787339) (lf 102264782405656) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 15638012041) (lf 925775)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 16712106216)) (node (node (lf 32437539397651) (lf 136352327729216) (lf 32437539397651) (lf 32437539397651)) (lf 12416639127) (lf 121510733373595) (lf 3309867)) (node (node (lf 53328528793617) (lf 138554706460786) (lf 53328528793617) (lf 53328528793617)) (lf 139100905906333) (lf 827491) (lf 3162467)))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (lf 88521223381137) (lf 1441187618913386528) (lf 108807751488355205487820872)) (node (node (lf 43432789811215) (lf 10469621788) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 5436448781) (lf 1990771)) (node (node (lf 47830836387863) (lf 1425509) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 7852466261) (lf 3162371)) (node (node (lf 120409073868939) (lf 16643981390) (lf 120409073868939) (lf 120409073868939)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3408193))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 1745097) (lf 7315742763)) (node (node (lf 82209907429036952849072140) (lf 10603749406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686315) (lf 5436465167) (lf 66528306159701)) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 4094107701) (lf 118211661586583) (lf 3457297)) (node (node (lf 121508719730837) (lf 133055537627226) (lf 121508719730837) (lf 121508719730837)) (lf 12685107355) (lf 139103053652125) (lf 3359055))) (node (node (node (lf 1138699) (lf 9664503824) (lf 1138699) (lf 1138699)) (lf 56628540137479) (lf 7047028807) (lf 132507057873101)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 792729753094504590) (lf 123709085524113) (lf 139104664330421)) (node (node (lf 101715094462601) (lf 136351925076026) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 66526963769417) (lf 3522847)) (node (node (lf 10805829783) (lf 131956831289446) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 15101296848) (lf 3391835))) (node (node (node (lf 13624500363) (lf 117657945423896) (lf 13624500363) (lf 13624500363)) (lf 7046832169) (lf 58829979639883) (lf 1648379043383132238)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 32437673615379) (lf 14630469699) (lf 32437673615379) (lf 32437673615379)) (lf 828762948696850582) (lf 120960977551514) (lf 3162419)) (node (lf 53328528777241) (lf 1581239) (lf 1892455) (lf 3211625)))) (node (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (lf 123705863938193) (lf 12953460897) (lf 132506789404841)) (node (node (lf 87420906365067) (lf 126454307012636) (lf 87420906365067) (lf 87420906365067)) (lf 129205167022219) (lf 14832738507) (lf 1666395641519685682)) (node (node (lf 30238650327047) (lf 16241770610) (lf 30238650327047) (lf 30238650327047)) (lf 133602810945683) (lf 14832804051) (lf 3260675)) (node (node (lf 8043618172539877081226) (lf 14362124374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136902151184553) (lf 123709890977949) (lf 3522881))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 368675) (lf 47834058006599) (lf 130307900334283)) (node (node (lf 97317584773261) (lf 123155906297886) (lf 97317584773261) (lf 97317584773261)) (lf 11879686285) (lf 12322785372643846045710) (lf 112434528969722038816768052)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 7852236853) (lf 118211594469526) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 126458870415456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550824091) (lf 9298167940976811278492) (lf 3211601))) (node (node (node (lf 5033287691) (lf 133050571571216) (lf 5033287691) (lf 5033287691)) (lf 127005875314855) (lf 7047159881) (lf 130307900154029)) (node (node (lf 5570224147) (lf 639011) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 1008921229187940496) (lf 1135043461982617780)) (node (node (lf 828750302635278484) (lf 117660629778496) (lf 828750302635278484) (lf 828750302635278484)) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3260709)) (node (node (lf 18144022470681) (lf 131957099724906) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021037) (lf 15101198496) (lf 3244381))) (node (node (node (lf 9887797121271134789642) (lf 128653061865496) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12416524455) (lf 120410282221707) (lf 7584194609)) (node (node (lf 46731190542357) (lf 16643981347) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 133605361377491) (lf 1711436585663037500)) (node (node (lf 85232590957988797898440714) (lf 15704342595) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558553) (lf 53332555817045) (lf 3408183)) (node (lf 35736342700049) (lf 1532079) (lf 128108608643271) (lf 3244397)))) (node (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 123708011454617) (lf 614467) (lf 136905372803241)) (node (node (lf 96217938927759) (lf 136349911810076) (lf 96217938927759) (lf 96217938927759)) (lf 4094009387) (lf 15906513101) (lf 134706483585203)) (node (node (lf 84023517546404981246148614) (lf 105565330604086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 6863008549520194945170) (lf 14832803989) (lf 3350935)) (node (node (lf 88521223397517) (lf 133055269191766) (lf 88521223397517) (lf 88521223397517)) (lf 9150449853405433594024) (lf 121510733389981) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 11678122000) (lf 40133852274697) (lf 40133852274697)) (lf 1384611) (lf 127008023060679) (lf 129758144512202)) (node (node (lf 6493974569610265067656) (lf 131951999451166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 62128917192783) (lf 136905641320661)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 66526426882133) (lf 3244315)) (node (node (lf 18144022454287) (lf 136354475212896) (lf 18144022454287) (lf 18144022454287)) (lf 35738222026797) (lf 53332555800609) (lf 3342675))) (node (node (node (lf 10403029131) (lf 86871619387416) (lf 10403029131) (lf 10403029131)) (lf 6715398561535624495238) (lf 15638012103) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 14630469667) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 63228026200147) (lf 1693419988130267192)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 12416639155) (lf 1558296054712582170) (lf 3227943)) (node (node (lf 18144022437905) (lf 133057014022256) (lf 18144022437905) (lf 18144022437905)) (lf 106115557073053) (lf 133606435250403) (lf 3440993))) (node (node (node (lf 774704907479523466) (lf 138548666662936) (lf 774704907479523466) (lf 774704907479523466)) (lf 15637815465) (lf 119860459298954) (lf 132507057856721)) (node (node (lf 117108257235091) (lf 12215238710) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 981902380739747986) (lf 139104664527037)) (node (node (lf 102814874558611) (lf 14362001486) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 68725718605901) (lf 3359035)) (node (lf 88521357631641) (lf 1433759) (lf 127558852821190) (lf 3309935))))) (node (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 11806208974138999439392) (lf 66528037642343)) (node (node (lf 43431850270731) (lf 102265050841116) (lf 43431850270731) (lf 43431850270731)) (lf 1400875) (lf 7315497035) (lf 132506990543024)) (node (node (lf 17044108140563) (lf 14362722390) (lf 17044108140563) (lf 17044108140563)) (lf 63225878470707) (lf 6241820755) (lf 139104597278908)) (node (node (lf 120407194820755) (lf 15704342606) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 68725987057693) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 696397) (lf 1117024664621220008)) (node (node (lf 1187857) (lf 100066161770526) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 8707854109071898132620) (lf 133605831098546)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 3825639475) (lf 1540279456911474710) (lf 3178765)) (node (node (lf 121508719763613) (lf 126458467762266) (lf 121508719763613) (lf 121508719763613)) (lf 1414162721943142426) (lf 123709890863261) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 9664315408) (lf 110512261243017) (lf 110512261243017)) (lf 1482925) (lf 126457260597382) (lf 68726792233005)) (node (node (lf 7674638256168252833928) (lf 1425571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702671) (lf 123709085556881) (lf 139104933028053)) (node (node (lf 101715094462613) (lf 128655343566906) (lf 101715094462613) (lf 101715094462613)) (lf 16443220149) (lf 66526426882073) (lf 3440927)) (node (node (lf 1288047087694561294) (lf 16643981413) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 68723839311925) (lf 1585320401323032608) (lf 3539287))) (node (node (node (lf 13624270987) (lf 105563317338136) (lf 13624270987) (lf 13624270987)) (lf 7046766631) (lf 1044949476249747592) (lf 876647)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 102158438002440724053245970) (lf 136905574121656)) (node (node (lf 50029725442067) (lf 138551351017536) (lf 50029725442067) (lf 50029725442067)) (lf 12282388631) (lf 120960977617098) (lf 3326251)) (node (node (lf 53330676293663) (lf 138555109113976) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 860261) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3342709) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 1441187618644951072) (lf 108807456308923179341512744)) (node (node (lf 43432789794827) (lf 117658213859356) (lf 43432789794827) (lf 43432789794827)) (lf 129204227498123) (lf 7315628109) (lf 64329148424243)) (node (node (lf 47832447000599) (lf 15436464230) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 5973385237) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 16912449614) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136902151184565) (lf 123709890978005) (lf 3440961))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 1400995) (lf 1745101) (lf 59930564976683)) (node (node (lf 114908697059465) (lf 10603839518) (lf 114908697059465) (lf 114908697059465)) (lf 12684992683) (lf 5302214727) (lf 66528306159669)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 3825639445) (lf 14430126278) (lf 3522833)) (node (node (lf 6936696433977169445004) (lf 136354072559706) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399648939) (lf 9298167940976811344076) (lf 3440975))) (node (node (node (lf 1006739467) (lf 126453501706256) (lf 1006739467) (lf 1006739467)) (lf 10847144912192706764834) (lf 5973352521) (lf 132507057873069)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 132505178546321) (lf 1135043461982863540)) (node (node (lf 101715094446217) (lf 138550948364346) (lf 101715094446217) (lf 101715094446217)) (lf 31339772796951) (lf 53332287234073) (lf 3178789)) (node (node (lf 10671579287) (lf 133056342933606) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 123709823778976) (lf 3440987))) (node (node (node (lf 7453250302387237781643) (lf 119856968712216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046897705) (lf 50033081278475) (lf 1974385)) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 118211795902611) (lf 2072701)) (node (node (lf 32437673615371) (lf 15033172035) (lf 32437673615371) (lf 32437673615371)) (lf 1515577) (lf 990912328639266970) (lf 3277107)) (node (lf 35736342732817) (lf 1581231) (lf 7047274535) (lf 3228009)))) (node (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (lf 123708011454621) (lf 106115557171361) (lf 136904835915977)) (node (node (lf 96216999387275) (lf 128653330300956) (lf 96216999387275) (lf 96216999387275)) (lf 6862972516324592599178) (lf 15906480331) (lf 1666395090623021106)) (node (node (lf 47830836371463) (lf 16644423800) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 16443416787) (lf 3285391)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 139103053766869) (lf 3547567))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 368681) (lf 43435608825863) (lf 130307900334251)) (node (node (lf 114909770817677) (lf 10604027934) (lf 114909770817677) (lf 114909770817677)) (lf 15906250925) (lf 1712209) (lf 112434676543674628493180980)) (node (node (lf 118209782145159) (lf 105565599039546) (lf 118209782145159) (lf 118209782145159)) (lf 12416622771) (lf 14430027926) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 128657893703776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 102816351084699) (lf 9298154428528259072156) (lf 3162451))) (node (node (node (lf 2885902347) (lf 136349106503696) (lf 2885902347) (lf 2885902347)) (lf 127004935774343) (lf 7047028745) (lf 139104396091597)) (node (node (lf 3422773267) (lf 1335374) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 1080978823225868432) (lf 2039929)) (node (node (lf 828746454143238280) (lf 119859653066816) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396146674501828630) (lf 1794139) (lf 3309861)) (node (node (lf 18144022470673) (lf 133056611369066) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021021) (lf 123709823778976) (lf 3318163))) (node (node (node (lf 86321394720907) (lf 131951596797976) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 129206375243915) (lf 7584161873)) (node (node (lf 10182981059645284720658) (lf 16644333688) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132503030800529) (lf 120410953375891) (lf 1711436585662906428)) (node (node (lf 87421711769747) (lf 16107044931) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 53332555817037) (lf 3424567)) (node (lf 53328528744465) (lf 1532063) (lf 128108608643239) (lf 3309933)))) (node (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 123708011454609) (lf 680003) (lf 132506789159081)) (node (node (lf 711647915559436422) (lf 138548935098396) (lf 711647915559436422) (lf 711647915559436422)) (lf 3020251149) (lf 14027432077) (lf 133605898215603)) (node (node (lf 87421443301523) (lf 12214362166) (lf 87421443301523) (lf 87421443301523)) (lf 8929061901273753084066) (lf 16443416725) (lf 3449251)) (node (node (lf 103914654638235) (lf 136353804124246) (lf 103914654638235) (lf 103914654638235)) (lf 1531963) (lf 139103053766813) (lf 3260741))) (node (node (node (lf 84122371432583) (lf 100065222246416) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 118210990497927) (lf 129758144512170)) (node (node (lf 7674566190327676371080) (lf 133051511095326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488486540) (lf 53331750412305) (lf 136905641320629)) (node (node (lf 31338296188951) (lf 119859250413626) (lf 31338296188951) (lf 31338296188951)) (lf 12685090997) (lf 53332287348809) (lf 3391773)) (node (node (lf 18144022421519) (lf 138553498501216) (lf 18144022421519) (lf 18144022421519)) (lf 35738222026781) (lf 53332555735073) (lf 3359063))) (node (node (node (lf 11476770955) (lf 10939990040) (lf 11476770955) (lf 11476770955)) (lf 8486322021408760414342) (lf 13490512009) (lf 1135039063399170220)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 63228026216531) (lf 1693419988130136120)) (node (node (lf 17044376608779) (lf 128655746220096) (lf 17044376608779) (lf 17044376608779)) (lf 101717107957927) (lf 1558295504352788506) (lf 3309863)) (node (node (lf 35736342749209) (lf 136355548954736) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 128658297348258) (lf 3490145))) (node (node (node (lf 918828891648401546) (lf 86871887822876) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416524425) (lf 128656552321162) (lf 132507057856689)) (node (node (lf 99516339658901) (lf 12483674170) (lf 99516339658901) (lf 99516339658901)) (lf 32439284441139) (lf 1089988771796639890) (lf 139104664395965)) (node (node (lf 120407060603027) (lf 14630469710) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023593) (lf 68725718605853) (lf 3391803)) (node (lf 88521357631633) (lf 864793395251757214) (lf 127558852821158) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24024f4c4f50a5d 0x26124f5c83d05b2 0x244a4f6c6630cca 0x1d0a4f7c90f0cc6) (w 0x27c63c587439062 0x20c43c549f38386 0x26e42a8887693eb 0x5cc0e149f793be)) (q (w 0x1e56391879493f3 0x1d2c20787210f25 0x27f640c881693f7 0x280636e89ff8f1e) (w 0x1f72501c5dd0bf9 0x1724502c8171032 0x79c2e44a078dbe 0x282e3a187d89413))) (q (q (w 0x1df2506c8311025 0x28343b94a0f9062 0x284613b8626941b 0x18f23a6c7230e99) (w 0x4644fc4a138d32 0x226250bc1e7142b 0xa444544a19877e 0x4ac29b4291914a)) (q (w 0x198433389cc9437 0x287e0b981c4943b 0x28860f381e31095 0x288e118831b0021) (w 0x1d3c3b6c8210ed9 0xd52512c23b061a 0xf042044a2786ee 0x28ae1a186d49453)))) (q (q (q (w 0x71a516c45b0a6d 0xc72517c1e10216 0xac43824a31866e 0x283c3c54a33855e) (w 0xf0420583a1146b 0x164c4b34a3783ce 0x1a0251cc95712b2 0x192c3204a3b8c96)) (q (w 0x1f54408879c947b 0x17fa51fc58b0852 0x1aec3524a4184b2 0x2916325863c9487) (w 0x291e20689f1038d 0x292641388290fb5 0x2292525c61b0dc9 0x22d2526c3f107de))) (q (q (w 0x1c944124a4f8422 0x294e3f087de94a3 0x295e2e38a558f26 0x1ffc3d84a59881a) (w 0x296e26585d48f63 0x1dda3d9c7e10f65 0x282c2e3471f8e3e 0x209c414878c8eef)) (q (w 0x4252fc40d14bb 0x1f2a530c17f0306 0x29963ec8a639062 0x1dfa533c7210f09) (w 0x29a63a2877f9052 0x24fa533ca670fa1 0x42530c8cf14c2 0x6140be818111be))))) (q (q (q (q (w 0x298c41248df94c2 0x29ae47d801094c3 0x42469c8d30021 0x233c00848e391c6) (w 0x10a438e87a2919f 0x16842184a6d8eb2 0x2c0c84a6f8b4a 0x20c43b941918326)) (q (w 0x1dce50683588327 0x1e2a506c9ff0dbd 0xbf41d14a718326 0x29d6390877894e7) (w 0x1f0a53bc74b06b2 0x29e63a387c39032 0x20c43df4a7b8a52 0x1d1a53ec8130f7f))) (q (q (w 0x39409d4a7f8e3e 0x232e46580109503 0x25544918377133d 0x2a162cd84309507) (w 0x249c49185411265 0x2a263df87d8950f 0x56a545c829104d 0x1c843a54a8d872e)) (q (w 0x25641bb89bc8e97 0x1f7c2e34a8f924e 0x1c5c3b747218e42 0x92238bc755061e) (w 0x1e6421447df91b6 0x23ee47d824891b7 0x2a4645e8665115d 0x2584549c66512a5)))) (q (q (q (w 0x8ec38e8758952b 0x10a419787a30e3b 0x1d66074856a865f 0x103254bc6bb0dd1) (w 0x3ac0084a9994aa 0x2a763bf87749537 0x18fa54fc6bb0d45 0x20c43d64aa18bba)) (q (w 0x2a8e41487cc8f5b 0x13142e64aa58f82 0x2aa635d86e4954f 0x2aae4cd8611132d) (w 0x1802556c6570d0d 0x244a557c2530c2a 0x1ba2558c90f0c22 0x6b40814ab386de))) (q (q (w 0x71a55ac3450a3a 0x19ac4574ab794f6 0x19a445d4ab99172 0xefc44f4abb915e) (w 0xf3448c4abd8782 0xf344ed4abf9106 0x27ec0e34ac1912e 0x2b1646380109587)) (q (w 0x2b1e4be866b132d 0x14ca46bc8d70021 0x9dc34444ef89de 0x11843124ac984e6) (w 0x2252565c6870d06 0x2b364a288b902c2 0x2b3e03586410bc5 0x2b464838541122d)))))) (q (q (q (q (q (w 0x1902569c61308cd 0x201256ac2af0576 0x2b5e3c088059032 0x1e2c56cc8311001) (w 0x19143414adb8d26 0x90c123839c95bb 0x2b8613c82fa95bf 0x1bda571ca5d0815)) (q (w 0x13ac2184ae594ba 0x2ba6414877495cf 0x29444004aeb9006 0x2bb6140846694a3) (w 0xe8a577c1931049 0x20843864af1946a 0x8ec001874f15e7 0x2bde30286dc95eb))) (q (q (w 0x1b7a356c6ad0dbd 0x1aac4604af98aa2 0x200e414880295f7 0x200639288010d25) (w 0x2bf64ec837712bd 0xa57dcafb1185 0x1a52386c70f0e1a 0xddc43d470f8d56)) (q (w 0x28d41d24aff86ea 0x23f41bb89009603 0x1c8e39187869607 0x2be23c3c6450df1) (w 0x8cc2f04af986f2 0x2c1650788248bc3 0x1ac3214b078746 0x2c1c37b4b0980d2)))) (q (q (q (w 0x1a1c23084d4960f 0xddc2074b0b8d06 0x2c3e325863e961b 0x2c4635483b90e0d) (w 0x1c0a54eca9d06a9 0xddc4554b138c96 0x2c5e1838696962b 0xd5a542c5971509)) (q (w 0x48c2984b1994e2 0x2c7635487069637 0x2c7e38483470e05 0x1a02590c3070745) (w 0x146c3844b238c26 0x1ede41087b6964b 0x1aac4c74b278f32 0x27ae4f589129653))) (q (q (w 0x2402595c37912c9 0x13d42b84b2d87fa 0x2cc62c8856c965f 0x159a599c5910861) (w 0xf144444b358b22 0x1dce3b986dc966f 0x2ce601980370a61 0x259259dc0e50a65)) (q (w 0x2cf635486ab0dca 0x173259fc4950ad5 0x9f43124b4188c2 0xf9a5a1c6810d0e) (w 0x116c2184b458566 0x173429b8493168f 0x2ba657487cc9693 0x1b4a5a5c5150861))))) (q (q (q (q (w 0x2d3637286eb0686 0x1b7a599c58f1665 0x13ac2994b4f8a8e 0x2d4e0e685d096a3) (w 0x188a5aac3370735 0x188e37286e90502 0x1be242fc85f0021 0x1e62392c725104a)) (q (w 0x1e66214800315e6 0x2bce37f83470da9 0x2d5e29985150ba1 0x10c211ec23d0021) (w 0x126c2e84b598996 0x29b411d4b5b8baa 0x23f41ba886094db 0x2a6654c85c496bb))) (q (q (w 0x16ce2d9842f0b69 0x1a822dac4f50a65 0x13c42b58b5f8a36 0x2d8e2c9870696c3) (w 0x1ba2310c6210dc9 0x8ea5b2c6e50502 0xeac38247178e2e 0x2d9e50585c48757)) (q (w 0x2cfc2b84b698386 0x2dae08681c2967f 0x1d125b6c3170d4d 0x29a40e24b6f9052) (w 0x2dc61e081e30746 0xc1c2ad8ae906ad 0x11bc3cc4ae989be 0x116c300446f88d6)))) (q (q (q (w 0x17743504b7388c2 0x2dde53483a496eb 0x11fa5bcc2bb0e05 0x2dee2b5856700d6) (w 0x2df61ab8a7f038d 0x102a5bfc3cd0815 0x85426b4a0d941a 0x10bc21685cd0ba2)) (q (w 0x2e0e250865c9703 0x1c962ac87250f95 0x1a0a5c2c52d0a41 0x18443444b8785ea) (w 0x14a454485c89713 0x1f365b787cc9717 0x2dbe0b9855d13f2 0x2e3616786050d11))) (q (q (w 0xe042078b8f8dc2 0x2d662628b589723 0x2e4e23681630ab9 0x1a2434082b71705) (w 0x2e5650585c89707 0x23425f8b97838a 0x2e6e0b081c29733 0x2e7621884eb08f9)) (q (w 0x2e7e41981d710b5 0x31c06180250095 0x2e862bc855c8097 0x2e8e2ad8a650b89) (w 0x1f4434887e1100d 0x1c6c3c487aa974b 0x18f25d3c00308e2 0x193c3134ba98ca2))))))) (q (q (q (q (q (q (w 0x2eae36286bd0492 0x1f125d6c1d30815 0xd5a53ac35714ea 0x2ebe0e18a7f94fe) (w 0x2ec62938a79038d 0x70a05cc0b902a1 0x29ec0e14b95972a 0x18542ff4a7b8232)) (q (w 0x17225dac2551767 0x6dc4414bb78976 0x1bcc37a857f0772 0x2eee1eb88829773) (w 0x2ef62bc857b1232 0x21823d1c7a30851 0x95c5d94bbf82aa 0x17fa5d9c2490cbe))) (q (q (w 0x90c5d585fd006e 0x1a8436286c11766 0x21825e0c42f0bba 0x297437c4bc3825a) (w 0xf040fc840b178b 0x2f265268900978f 0x1f645e5c4b70b8d 0x2f3e33e86e4979b)) (q (w 0x24045e8c3c111fd 0x2f4e4528a4d07ee 0x1f125eac3eb11fd 0xa5451147c58fc2) (w 0x2f6610d85d497af 0x2f6e487866b1209 0x2f7618e800b052d 0x2f7e1d18b050df1)))) (q (q (q (w 0x22925f0c4470a5d 0x1e5c3bd4be387ee 0x14bc01a85328ef7 0x2f9e1b786dc97cb) (w 0xe8a5f4c3c11201 0x2ed418e4beb878a 0xac45eb865f0492 0xd6c47e4bb58bba)) (q (w 0x17fc1b4825c97db 0x2fb25f7c5dd1756 0x18542ff83670496 0x1dd45f782430cbe) (w 0x1ac5dc88271052 0x445da864300c2 0x1914299810501ce 0x1aa44638bc1085e))) (q (q (w 0xbf428d851f0d8a 0x1a8436089190d4e 0x17f2413cbdb0bba 0x90c5d58bb5888a) (w 0x1dec1ad4bab8bba 0x92430a8bb497db 0x24244138bab0cbe 0x1b144638bc1085e)) (q (w 0x2f6c2ee86a10d82 0x159c0358a9a904f 0x1a9c28d882716c2 0x2f6c2ee8bc10d42) (w 0x2f945f04827918e 0x171c50581c49537 0x10c432689ee9757 0x12842e64bb5904e))))) (q (q (q (q (w 0x2f862188bc1893a 0xdc12a8bd717b9 0x1b5430c85fd0bfe 0x1a9c321833d0492) (w 0x19545da85dd0d42 0x209c21884970ca2 0x4640e14827918e 0x1c962348724976b)) (q (w 0x1adc3d087d71019 0x1f0c29346b78852 0x1ba25f7c7dd17bb 0x9d43754bf186ba) (w 0x190a5f9c6190bfe 0xd743514bf5852e 0x186412a85fe86bb 0x244c332890497ef))) (q (q (w 0x1e763ce842897f3 0x2fee2ff80370889 0x90c3138bfd8bfa 0x30063028bfc97ff) (w 0x28462fe8a110c05 0x2fd2601c6110dc9 0x9743014bf588fa 0xc4c5fa8005088a)) (q (w 0x2ff430a82490622 0x13b428b86a30bba 0x193c326843109e2 0x177441388c717f2) (w 0x145c372482797b6 0x21825fac6110862 0x23f45818379043a 0x301e0b98bd2980b)))) (q (q (q (w 0x1c0a604c3a1074e 0x2dfc4804c0b8d76 0x303e01f80be981b 0x23fa608cabf1201) (w 0x11cc59a4c1387ee 0x305635486f6966b 0x10a260bc1730ab9 0xcf436a47a18f42)) (q (w 0x102a60cc6a10d4e 0x1b6a60dc38103d6 0x1aa42e18c1d940a 0x307e38487050ae6) (w 0x2f22610c4c90d0d 0x2182611c1e103f2 0x30962a885330246 0x5cc0b18bbb11fd))) (q (q (w 0x2c9e59384289777 0x309e47f83f311f9 0x79448082f91079 0x302447f4c2983ce) (w 0x302617e82870766 0x1f42559cab30815 0x6342b84c2b8fc2 0x2f8e5f188fe985b)) (q (w 0xd5a3e5c9f50f95 0x19ac48749f58232 0x58c0b58be2985f 0x30c6080852097c7) (w 0x11f2619c5970e05 0x30d631f863d00da 0x240458183811785 0x1b042d087029787)))))) (q (q (q (q (q (w 0x30e63818918986f 0x23f261dc5730af2 0x18143414c3d8232 0x2ffa620c2cf187f) (w 0xedc008829717ca 0x1b423e856b01d6 0x1a84217851b0d7a 0xabc14b4bff8d4e)) (q (w 0x2dc448043af875e 0x20f445283ed011a 0x13440e5831d11fe 0x17440ae80eb076e) (w 0x241423e856b0b9a 0x246417e806d118e 0x10bc360851b17fe 0x1a84353833d118e))) (q (q (w 0x125424985cc97ff 0x18f45ff84311887 0x209c5ed8aa10bba 0xedc1d388fe97ff) (w 0xbf41438b6102ba 0x2b4430286da876f 0xeda622c91717fa 0x311440b88190f02)) (q (w 0x2d84075801117ca 0x1af435386a9118e 0x10bc036847d0d42 0x301c5d043b79216) (w 0x1f8441287d10dee 0x23fc3be87851062 0x1df62bc83b31812 0x177431e83b71541)))) (q (q (q (w 0xede5ff8bdb104e 0x2424384877d1231 0xedc2188473092a 0x1a843548bff1216) (w 0x18f403683af08d2 0x2f6c55085dd0d4e 0x1a021d7c8c7104e 0x2340e243b78c22)) (q (w 0x177e11985de8efb 0x972190c2310641 0x8cc2f1425d845a 0xa5e11782968bc7) (w 0xc8a12fc22d04bd 0x8c418f43238462 0xc76118831c863f 0x27aa3e8c2311461))) (q (q (w 0x146c57948178802 0xa2611382889063 0x183a306c5e70c19 0x1074238460f8bce) (w 0x1ae62f586b888e3 0xc3a35ac5eb0d69 0x8a4186430f8452 0xc2e114830a861b)) (q (w 0x13a2324c5e90c91 0x107c27244e9883e 0x139e20f84e689cb 0x93a128c22504a1) (w 0x106c21d424f844a 0x176e11585da8877 0x2892277c12309dd 0x168c5c048c78452))))) (q (q (q (q (w 0x289620e8ba693d7 0x11ba518c233159d 0x245d9446f883a 0x1c6638c8002959f) (w 0xa38dc71b0005 0x1c4c00147118e22 0xe38a80028e27 0x8ea38ac74f0475)) (q (w 0x1d4c11d474f8ea2 0x1d4e3aa823a8ea3 0x9c211dc7570475 0x1e6c21442718ec2) (w 0x10a63cf84288eab 0x19b222cc7a908b1 0x20a439f466d8ffa 0x9c640c82708e7f))) (q (q (w 0x1162396c7ff0e59 0x1f8439c44598ffe 0x1d063f087408e73 0x1cea397c7970e5d) (w 0x20843f2473b8f2e 0x1d8641087a48eaf 0x1c423adc8210eb5 0x208c3a747119046)) (q (w 0x1d5641187548e9f 0x1fba3aec8110eb9 0x204438947979022 0x1d4640887508e27) (w 0xa3cdc8110f39 0x1fec3a940038ff6 0x10a63fd84288ea7 0x1f223cec7d70f75)))) (q (q (q (w 0x1f5c38c479f8fae 0x1e863eb87a08e33 0x1c6a3b3c7890ecd 0x8b4008471b8f12) (w 0x9061208010845b 0x42119c2330021 0x8c4008422f845e 0x8fe11f80108463)) (q (w 0x423c4c8a30021 0x23cc00847a591ce 0x1eee47780108f53 0x423e4c8810021) (w 0x23ac00847d791ee 0x4641d80108fc3 0x922004c0090491 0x3c124400d801a))) (q (q (w 0x179421085da801f 0x176e0348a308493 0x1e823f2c1e51731 0x11f229ec5450a7a) (w 0x310c036843109e2 0x177431e83af1542 0x13f23f7cbdb104e 0x1fee07782310886)) (q (w 0x1a223fec77f0745 0x197415b82430c4a 0x1ffe0b58bea8c4b 0x2442408c3610fa1) (w 0x2411848198cce 0xefc2054821801a 0x13f407786a29047 0x20ee25086869053)))))))) (q (q (q (q (q (q (q (w 0x29b2440c6571685 0x2292304c6090c16 0xfec47e460b87f6 0x149c086810f114a) (w 0x239e3e681c49147 0xe8a475c7190ee1 0x29f429348ef8782 0x5841d148f38dbe)) (q (w 0x1d12518c3bf11ef 0x58c5da47fd8ffa 0x2d7e28a8b5e95e7 0x2e0635185170d4d) (w 0x24125ccc3ed11f9 0x19a44884ba78cd2 0x19723f7c7ef1767 0x2fae3408689056e))) (q (q (w 0x24423f7c7ef1209 0x44c38d4ba7974e 0x1c725ffc1c7022e 0x29842ae4c078796) (w 0xf142bf816b0df2 0x311e35e8c029813 0x10325c9c57f1725 0x17646004c49978a)) (q (w 0x312e38d87e89803 0x1b825e8c3f317a1 0x1814626c40f13fe 0x313e3438681059e) (w 0x3400780091589 0x314e26c86a498a3 0x58c5b54c5585fa 0x87410b88611106)))) (q (q (q (w 0x18445c14c5783a6 0x19141678c4898b3 0x312630886810d12 0x2f763a3854717b9) (w 0x30f652683ed1879 0x220c1e0818511fd 0x229262dcb7f0816 0x7ac0ef888302f6)) (q (w 0x1a8262ec38118b6 0x110c29c4c5f8d52 0x318654586f68a73 0x156c2ae84e308dd) (w 0x31963ca840a98c7 0x2dfa633ca610ab5 0x191461a4c6995ca 0x209434886f30bb2))) (q (q (w 0x156c3e78a63100a 0xf14630874498d7 0xfac0eb88ff0386 0x7bc6344c61949a) (w 0x31844808bc3157e 0x137c4838533020a 0x2f8c334891118d6 0x246435589091106)) (q (w 0x43c4794c61920a 0x1344630883c91e7 0x315c4804c618ae6 0x209437b83cd17a6) (w 0x156c3e98a630e9a 0x30d2634cbe309be 0x1bcc32286810bea 0x19a43a289111516))))) (q (q (q (q (w 0x4140e688a50386 0x241c2978533120a 0x17540e98be318d2 0x2f6c5fc8c611212) (w 0x14542b989170d56 0x168c44185a11232 0x1fbc48a84310b1e 0x2dfc3e5855a97b7)) (q (w 0x3186209890117c6 0x163c5e78c351031 0x1fbc60185e1121e 0x318240cc4310a36) (w 0x137c1b785d503a6 0x22944f98b7e98c3 0x2f8c20981cd1202 0x14cc2ea810503a6))) (q (q (w 0xdbc40c8c61120e 0x15cc3f789150dd2 0x24642c789090a2a 0x2fe42d188830b42) (w 0x20665ed84310a36 0x1bda5edc7cd0ab5 0x2f8e1e2816b18ce 0x14aa630c9f10815)) (q (w 0xc1c5d74c678866 0x301447f810b18d3 0xfb41f5886111fa 0x31ae0e9821d149a) (w 0x15fc1e68a5f0ded 0xac432f4a5f8d56 0x2efa637c64318db 0x24041b78bc30702)))) (q (q (q (w 0x31c640c85d0977f 0x137c62b810d17b9 0x874430820b114a 0x29d61838a7497bb) (w 0x2ff2479c37911e5 0x1fc262bcc350cfa 0x7745d84c738f42 0x1b6a63ac547021a)) (q (w 0x2462600c6911802 0x2f4447e4c779626 0xe0435588f3141a 0x31e63258bb297a3) (w 0x31f648c8c7b8e06 0x192c61a4c7f97a2 0x45c089846e9903 0x1f0c2af84af0a56))) (q (q (w 0x7143a287471546 0x2294441808d02c6 0x86c1038211107a 0x24342a3854510c2) (w 0x1492641c1d3118a 0x2a8c3e1855f095e 0x58c0e287450e8e 0x20f44528883011a)) (q (w 0x74c10d82070422 0x2c4436f4c859906 0x1efc3ca88130816 0x2f4448c88a30f8e) (w 0x320c64288610702 0x74c26f8bdd1202 0x28f448c48a3920a 0xffc5bf829508d2)))))) (q (q (q (q (q (w 0x4b45e18ac5096a 0x14cc5f284ef0866 0x1e2c33489110a5e 0x7143a487430f62) (w 0x2294441808d02c6 0x87410382111202 0x1e843fb429583a6 0x2c461548a3d8c92)) (q (w 0x157437b86f308d6 0x1d145518a8b1726 0x58c2bf808d038a 0x85c1058883114a) (w 0x2e4e0e98903121a 0x12d4307846b18e5 0x1d244fe87b10dba 0x2b0c0e382d50e8e))) (q (q (w 0x17b45a988a5011a 0x14cc54d8433020a 0x140c481890d0a5e 0x12dc482866f0862) (w 0x20642e684d1107a 0x2e4c480838117a3 0x21840e9866f0d56 0x134441e84d9052a)) (q (w 0x228c48385cd096e 0x245440c89050a06 0x31aa5c9c4310fde 0x82c44188a502c6) (w 0x6941104bdd842e 0x1aa4290870716a6 0xe040e9853317a2 0xa544308bdd1202)))) (q (q (q (w 0x173425b84d1107a 0x241428188a3120e 0x10c43f789151032 0x13645c98919034b) (w 0x2f4604681c69727 0x1cdc5a98743114a 0x241429981050286 0x31ce2e684d1107a)) (q (w 0xe045c9803d0aa6 0x74c26c829510c2 0x20f45ee8901096e 0x228c48385cd09a2) (w 0x206448284310a06 0x24425c9c7ef122a 0x156c334857f18ee 0x58c0e287451546))) (q (q (w 0x22944418517011a 0x74c1038211052a 0x134441e84b7120a 0x1fb430742958b9a) (w 0xf1c641c74f18ef 0x102c36e82d105aa 0x32163c58813081e 0x41c0b88c4b0491)) (q (w 0x71c0e286910212 0x19a4642874315b2 0x1aac1c0808d0cd6 0x2dfc2bf8ae48213) (w 0x22941008883157e 0x243437786ab0212 0xe040e988c51206 0x69428b8c7a8213))))) (q (q (q (q (w 0x218433781091232 0x2f744808b93052a 0x241c2e684d1107a 0x241421885031146) (w 0x4263f789151032 0x71c1f9810b11f9 0x207c04688ff0e9a 0x283436f8bd30782)) (q (w 0x145c63e83810d56 0x42401e855318e6 0x2e4c14a88610702 0x134441e8bdd1202) (w 0x241445189070b9a 0x245440c84310a06 0x2fe463881d30fde 0x394562403d922e))) (q (q (w 0x1ac084c53317ca 0x13ac0d2c5670ad6 0x55c12a8048852b 0x48406f80eb06da) (w 0xfcc108818f000e 0x31741b78c0510c2 0xdb60e581d318b6 0x484121804902ad)) (q (w 0x63c1f3836f000e 0x147c205822107fe 0xee41a3819f075a 0x246432587090e06) (w 0x1e2c335890f06da 0x229404681c50e86 0x74c48284310396 0x1734268883d0ba2)))) (q (q (q (w 0x31ac480815d1032 0x15ac5bd815d00d6 0x17443f789150ace 0x23463a41219032) (w 0x82c43088a506db 0x151c63f43ad843a 0x14f43f348a390c2 0x1bdc60082490b12)) (q (w 0x200c54589fd0d22 0x1aac29187450e8e 0x58408c8c2695cb 0x2434572877d038e) (w 0x243c482808d1206 0x74c1e6866b0cd2 0x1fbc48a83ad1202 0x81c45282111106))) (q (q (w 0x31f4268883d120a 0xeb448088a3120a 0x10c409084d90a2e 0x74c48287ef122a) (w 0x1734268883d0ba2 0xa5448341219032 0x20642188bf90242 0xf601e8909122e)) (q (w 0x1d0c4fe878b1721 0x4ac56241218e8e 0x2f8a1d6c5311636 0x61c56248a38afe) (w 0x199448941898312 0x434108886095cb 0x1d345bf81c71106 0x1a4448088090f2a))))))) (q (q (q (q (q (q (w 0x1bac2ec836f0826 0x300c3088c570d52 0x241c26f866b121e 0x1fbc48a8c7103a6) (w 0x134441e8905011a 0x20642e6890917f2 0x19145dc4b1b807a 0x90c03f86831516)) (q (w 0x2c0be82cf0e8a 0x71c1ff839b0442 0x52c09c89011586 0xdbc209810506ca) (w 0x1b2c375853317ca 0x184435485170a3e 0x2c6c335890f1806 0x31c40e988a5011a))) (q (q (w 0x2fe4268883d120a 0x10c440c85cd1212 0x283c3ff4365807a 0x2d7420583070f16) (w 0x220c48088ff11fa 0x82c1fb83fb17a6 0x74c0dd8201040e 0x31c43f7891506ca)) (q (w 0xcfc62843659212 0x1ba438187070ca6 0x246258dc6c716ca 0xf440c8b1b06ca) (w 0x15aa1b2cba70862 0x27c43be4b5d82ba 0x72c48088a518b6 0x15ac1b7841302ba)))) (q (q (q (w 0x300c30885170dd6 0x134441e866b121e 0x74c58d891917f2 0xd9401e85cd18e2) (w 0x2ecc48284311032 0x1b1c38141cb920a 0x104e26c853286cb 0x2c6e0b1857f0ab5)) (q (w 0x2e4635486ab1871 0x24025c9cb5b0395 0x1a1c167841514be 0x2464332891303a6) (w 0x169c537849b1106 0x242448281cb0942 0x1c225dcc7ef122a 0x13145724bdd868e))) (q (q (w 0xdb44304be38396 0xdb610a8211107a 0x1732600c3470da1 0x245c4828bb917c6) (w 0x2e942ac4b939726 0x1b6c3028680974b 0x15645dcc7cf13fa 0x1c0c600870897c7)) (q (w 0x309e24a863c9803 0x2ef41f282970c7d 0x30ec38488830d32 0x2f8a5dec5730af6) (w 0x30ba5f1c4690926 0x2ef45f14c398bba 0x30e461a863d08ee 0x2e9c41383af09b2))))) (q (q (q (q (w 0x24544848905122e 0x2c4c6138c34974f 0x19a448888271872 0x24644828ba70d52) (w 0x2c9c2734ba7922a 0x2e9e5d38bf889cf 0x2c4c30a86c318a1 0x12541468b430d02)) (q (w 0x30d431e863f0926 0xbdc26a428d904e 0x2ef630a86830d02 0xf94628866b121e) (w 0x1c2444186cd085e 0x15cc2bd8c3b1802 0x242c4828c790d1a 0x312e25585c297c7))) (q (q (w 0x2a8c3e187db0a4a 0x2a242924c578f9e 0x156425484af0b86 0x2fe45f18c5798ae) (w 0x2414485890709be 0xf945de8c5097c7 0x1c245dec6cd085e 0x24443258b131802)) (q (w 0x244c3358669121e 0x15cc2bd88830cca 0x2fe634689051216 0x2efa62ec26f0c1d) (w 0x1c1462886e1068a 0xbdc17c82f10c0a 0x1a1c340883d0d52 0x170c25b84bf1772)))) (q (q (q (w 0x1f3c55189fd0fb6 0x23f2635c6651226 0xeac1fd88ff060e 0x1aa43828bbb114a) (w 0x1f6456c86910d2e 0x18f432085c30bb2 0x15642ad84690952 0x3142638c6691222)) (q (w 0xacc5df8b87970e 0x3004384851f0d9a 0x192c34189171626 0x147417c8bbe98e7) (w 0x31cc24d843109aa 0x1b7c30286830d02 0x31ce32589170db6 0x41447e8bc306ad))) (q (q (w 0x229429983fb149a 0x1aa434787051776 0x1f743bd89fd18e6 0x192c48b868d0fc6) (w 0x4a44304bc389b2 0x229448081f90a66 0x1a1c41e8c2905f2 0x170c2e284b7097e)) (q (w 0xe9c1d588fe98f7 0x1aa43478641050e 0x27f42ae8c7308d2 0x1f8c3ee8bc30e46) (w 0x31ac63884d918f6 0x244c33489110c96 0x242c5f18bf90cca 0x245c3468919120a)))))) (q (q (q (q (q (w 0x2f0e26f8c568757 0x242448583ab174d 0x2efc20589008757 0x1c2428f83b907c2) (w 0x15cc48b8c3b1802 0x1b725d3c57b1106 0x2efc4fe82610c1e 0xf841f2878f18a2)) (q (w 0x1c245d3851f0d9a 0x192c5898c011722 0x199433489131222 0x1d5444187ed0cd6) (w 0x15cc2bb85bd0af6 0x15345688903121a 0x16f648b868d0a92 0x10c25d3c1290a65))) (q (q (w 0x1c245f1c5ab0b5a 0x220c48083e117f3 0x1c1261dc1db03ce 0x103c1dc8bbf0692) (w 0xbc46288901081a 0x20f416782f705f2 0x171c25b84bf0d0e 0x1a040588682977f)) (q (w 0x57431e81d10bea 0x2c62ac855b08d2 0x17645c885ad1869 0x1f3c40286970d2a) (w 0xc1c441883d0162 0x240447f81f303f6 0xfec52683f711fa 0x4a45d3853709b2)))) (q (q (q (w 0x192c4848c3b114a 0x2eec5fc88828163 0x12c40e24b9182c6 0x192c5c8855d1777) (w 0x199448986691222 0x1f6453187e30e9a 0x31ce2ec869698d7 0x23fc23483070c7a)) (q (w 0xfec1fb855911fa 0x31ac4528ba709b2 0x192c3ec8a6315b2 0x199448986691222) (w 0x2e445d388a498f7 0x298c2ac855d09b2 0x2efc2e3878b0952 0x244432580b118f6))) (q (q (w 0x1994334890f1226 0x242448285bd0cd6 0x245c2a8886115a2 0x18f423485588163) (w 0x16f61d785dd09b2 0xa5c34382b30e11 0x18f423b8493092a 0x209c61a828d0c7e)) (q (w 0x243c48989110bba 0x241433586650cd2 0x1b042768c30851b 0x2c414689149723) (w 0x2c648c890b0756 0xbdc1d5c2f118a1 0x30c661e8900977f 0x14dc29780e90a01))))) (q (q (q (q (w 0x2f9a63fc43d18fb 0x240434184190c0a 0x19225f3c1e71852 0x321637986f70552) (w 0x318e0e2801918c5 0x17f2643c7f50c91 0x322e21e8c898c26 0x2c463fc42d18fd)) (q (w 0x323656885570b76 0x1c1417d82470da1 0x2ec13981a7041e 0x1a0c34086010b62) (w 0x10b421e86131802 0x74c2e38c7b0856 0x1a342ab85bb191a 0x2184335890f15a2))) (q (q (w 0x246432589170aa2 0x157205dc6691222 0x220c452816311ce 0x184c058820d0406) (w 0x12b425f8681107a 0x2ec25b85c10952 0x155c2dd89190c96 0x19ac48786651226)) (q (w 0x154443086691222 0xc1c5ea40bb922e 0x4b40f388fd1202 0x13645d38533114a) (w 0x12d20d3c6910d26 0x14bc4528433037a 0x2e842ac84d9174e 0x9243f387a108d6)))) (q (q (q (w 0x1ecc481890d034e 0x69e4128ad91856 0x69a0dec6450de6 0x176434941a78d56) (w 0x23fc47e8c35060e 0xfac1f684c915b2 0x240441e86871026 0x79c0f28c2917ce)) (q (w 0x80e1dc86ab17a6 0x155c0de81a70dee 0x80a0d3c6ab1222 0x20b437986f70c8a) (w 0x1aac4888557034e 0x6f626c855a834f 0x2c0c36e8c41081d 0x24041e088ff07e6))) (q (q (w 0x5cc63189f88407 0x23fc1f5820288d7 0x23144868bd308d6 0x2eec5d0446b8d56) (w 0x1bdc322846a8f67 0x298c54589fd0de6 0x1f6c3ee87950e9a 0x69c2e387e30fb2)) (q (w 0x69e355866b0cd2 0x71c235c1050a65 0x2294642882f0e9a 0x9245d284d9174e) (w 0x1e6c3d087f50fce 0x170425484ad0972 0x19ac3348903121a 0x7f41028c108b83))))))))) (q (q (q (q (q (q (q (q (w 0x220c1078202840b 0x81445287b302c6 0x27f437986f70c8a 0x1e543a68a631516) (w 0x1f8c3ec87db0fba 0x17040d381d30b8e 0x244c05d86ef0d56 0x2b442a4854d0cca)) (q (w 0x2ee48b855110c2 0xcc0d3c12d04b9 0x10f45b9853504e6 0x1a0c3408c2918f6) (w 0x229433489110c96 0x816335890f174e 0x8143098c3b18f5 0x24443258ba7114a))) (q (q (w 0x1364335890f0cd2 0x192c3ec8a6318e2 0x244405d86651226 0x243a102c9190cd2) (w 0x14ca29ac66b18fe 0x2c463588a5039a 0x308c48c85570a6a 0x31c426c820510c2)) (q (w 0x1a342dd87d914c6 0x244c48c864b0176 0x81633489110cca 0x74c34086130161) (w 0x16ec2e185c5096e 0x155c48c82050c96 0x19ac48786651226 0x2f0c48386691222)))) (q (q (q (w 0x1d5463b40b18176 0x1b6c36f84dd04de 0x20ac53189fd0ab2 0x13742ac4205904a) (w 0x19143fa8bb90f36 0x12e410286f3190a 0x19ac25b84a90976 0x3212102c6ab0cd2)) (q (w 0x1fcc3fc860f0846 0xaa4137832d0e3a 0x1bcc37b86db0dbe 0x1f6c3ee8a8b13fa) (w 0x1aac10284238b86 0x2314481890d0162 0x19ac3328913122e 0x2ef2058c0bb0cd2))) (q (q (w 0x30043818709085a 0x19a448789110c96 0x15ec48c88830cd6 0x244c05885730af2) (w 0x2c62dd868d0cca 0x14da05dc43d0bf9 0x17746454205887a 0x209c3d9cc2f0b83)) (q (w 0x239e3348911122a 0x2e9622e845b0d01 0x19ac14685c1121d 0x244457285571232) (w 0x2c448a8ad10cd2 0x1a1c2308682974f 0x28ac1a481569773 0x314401483130d46))))) (q (q (q (q (w 0xab430a8603052e 0x1a1c34084430256 0x10bc24984f9158a 0x18f461a83af08ee) (w 0x243c55085dd0b82 0x239c5d386ef0cd6 0x2b442ab86691222 0x154443080b1122a)) (q (w 0x103a5d3cae5122e 0x110c50d4bbb859e 0x2f5617c8688977b 0x20f40178029017d) (w 0x110c25f81d30c06 0x1f6c56285c30b8a 0x2a8c23b84990926 0x243c2ee85bd0c7a))) (q (q (w 0x13b427c84310cd6 0x24545d388e7075e 0x1ecc33289130162 0x2c43328913122a) (w 0x177460c44779766 0x209c2168c2f0b7b 0x244c05889150c96 0x241c62b84d90cca)) (q (w 0x1ece5d98ba708ee 0xebc2158c391869 0x315c26c89150aae 0x11dc48387b31766) (w 0x244a23bcba70162 0x15e448c866518f2 0x239e2ee863c8f67 0x1a0c1398b730519)))) (q (q (q (w 0x314461786150d02 0x244c38483e507c6 0x15cc2ab87b30cca 0x15e448c857b1106) (w 0x2c623b80b1122a 0x2442146c4ed0d41 0x1b0414644778b82 0x1ece21e8600851b)) (q (w 0x1a043418bbf09a9 0x1814600842d085e 0x1c0c35483470db6 0x8ea5d3c9170e12) (w 0x103c19283c906fe 0xbdc4808c51081a 0x231448682cf05f2 0x14a406a84e88793))) (q (q (w 0x7cc5e44bbf8a4a 0x5ec0e84be783b6 0x280a608c1bf114a 0x2f4a61cc8270c26) (w 0x101448084191852 0x74c0418c10880b 0x5ec2b64c11820a 0x18545d28a029883)) (q (w 0x1b042398c510862 0x2a8447382af068e 0x315e32587090e06 0x318e0c184790ad9) (w 0x110460c84fb158a 0x17744138c39085a 0x31ae334891118ae 0x12ac25d8b27177d)))))) (q (q (q (q (q (w 0x10c427883ae964f 0x13ec2208ac498e3 0x10b43098c191406 0x239c036847318e2) (w 0x161c4418c6b1542 0x15cc2ee8c571232 0xf2263bc6691222 0x16fc343883d05e2)) (q (w 0x17221e4c4b7097e 0x1f542c683c917ce 0x240c486879b0f42 0x181415986828793) (w 0xec13f845918a2 0x14a4082815302aa 0x74c6118861086a 0x15aa01dc4bb0b92))) (q (q (w 0x172461d88a502f6 0xf242c284891106 0x1e543df8a530076 0x207c409881b103a) (w 0xd1c28f842d0a2e 0x1c243818c01174e 0x16ec48b89190c96 0x242456889070ae6)) (q (w 0x1b6c62e86de8077 0x103c1a7830a8793 0xb3c17c89010782 0x2fa418544598652) (w 0xc2e194834f187a 0xc2c6188c5b0ad5 0x149429484d909c2 0xc2e2b984ab0b7e)))) (q (q (q (w 0x79c1838b991201 0x5ec0c288a511fe 0x1a442e484d90ad6 0x1a4c37a830b0b1b) (w 0x1efc56c8a8b14a6 0x204c40a881d0f2a 0x1dc412483c9103e 0x1d543d087ed0fce)) (q (w 0x19bc2b98903121a 0x161c44186ab0b06 0x15ba185c6690c8a 0x23fc62281850c6a) (w 0x1bd461e89010782 0x1f6c3ee8a8b13fa 0x30c240dc645120e 0x15ac0bd88a503ce))) (q (q (w 0x2b44483881b0b92 0x241c292852909b2 0xdbc202481b95a2 0x172436f83b903a6) (w 0x2a2c3ee88130dea 0x206c3e087c30f7e 0xc2c22484bb086a 0x2b4448385730c8a)) (q (w 0x220c48b89150d56 0x242463b803b0b0e 0x19ac48786691222 0x1164349430b8162) (w 0x204c3ca8ad9081a 0x1b6c1248901103e 0x13843f3877105f2 0x1e8441e8605059e))))) (q (q (q (q (w 0x1a0434385250a52 0x12ac25d84bf0b7e 0x19a4481890d096e 0x12d2202c6ab0b06) (w 0x1a4a22cc5291822 0x207456c8a530b1a 0x1f9c1e482491026 0x24343aa87a10fda)) (q (w 0x1aac334866f1206 0x30f4101458d9106 0x80e48b86ab120e 0xb3c101840d1861) (w 0x27f436d86050d06 0x17243f187dd0f2a 0x245c3558ad1120e 0x135408080b88407))) (q (q (w 0x4fc340868310c2 0x1b6c36f860506de 0x116421887af13fa 0x74c2b3846908e6) (w 0x14a426c81050406 0x163422484350a4a 0x241c2b985bb080a 0x2454355858315a2)) (q (w 0xec2c38883122e 0x19a4488890918ee 0xc2c058866b121e 0x1d543f683c88173) (w 0xab41fb8296827f 0x11e434885d90c7e 0x5ec2b5856d09b2 0x12dc2e48c29114a)))) (q (q (q (w 0x1b6c30286810d06 0x1efc40187dd1026 0xc2c05c87c10f86 0xec2c386ab1106) (w 0x15cc48b8c77122a 0x2444335890f15a2 0xee05889090cd2 0x24643258c571801)) (q (w 0x244401d85030b02 0x2424335890f0cd2 0x17f201dc5730162 0x2b9205cc6910bb2) (w 0x36c272403b8076 0x2b6406dc6930d22 0x1edc355813f1026 0x17041d7420391b6))) (q (q (w 0x1f9c124430b89ea 0x422101c7a10406 0x4262b3856b08f2 0x101632684730c79) (w 0x13ac34884310bb2 0x204c56c810909b2 0x110c59c860088b3 0x15ac23c817f158a)) (q (w 0x1324342458d8ace 0xa5c3f282ad107a 0x5740bd8185114a 0x11cc320856d00d2) (w 0x163427584310c9a 0x112422c86db0c0a 0x160c35588830406 0x15cc481890d0b0e))))))) (q (q (q (q (q (q (w 0x244418589150a46 0x243c33289130cd2 0x3002101c9090cd6 0x80a22cc64b052a) (w 0xc2c22c89190b02 0x19a448789131222 0x242448b866b0cca 0x80e01d85730162)) (q (w 0x15b427b81831589 0x13d40d245bf8ace 0x2b1421e8a1a834b 0x1dc623984790862) (w 0x13dc3b88bbd0b7d 0x243c4888109052a 0x161c441866b0cd2 0x154443085731212))) (q (q (w 0x244c22c89108b7f 0x24643b8c6650cd2 0xec2b9868d0b7e 0x245c10180b11212) (w 0x15cc01d81a5122a 0x321201dc0b11212 0x4fc3fa88151516 0x1fd2101c6ab0f36)) (q (w 0x16fe64283c90f2e 0x1f043df8a8b1026 0x12e410184db0a4a 0x19a433584ab0976) (w 0x19ac35584230d56 0x18541d542038cd2 0x12fc51d8687107a 0x207452985c3096e)))) (q (q (q (w 0x2c4c5d38c010d9a 0x244410189190c96 0x24343358669121e 0x16ec48b88c51206) (w 0x1994483868d1226 0xf6c5c344238076 0xee41598a991202 0x21c38d44db859e)) (q (w 0x1cc27080ad0116 0x9bc3f9871d0172 0x1b4436f83c9064a 0x136c60f87050d52) (w 0x7c43978ad913fa 0x20f43f187d90fba 0xb3c25b84cf0b86 0x2e945dc88831476))) (q (q (w 0x2a142cf84490c26 0x244448c864b0b2e 0x19ac3348203121e 0x245c4628903121a) (w 0x244c48380b11212 0x108c346803b0cca 0x4fc53e8b2680e7 0x21e25c84bb0cd6)) (q (w 0xcb4137871d0fe5 0x1b6c36f83c90552 0x2a2c40986f30dee 0x136429287c10f7e) (w 0x19ac04385030b7a 0xa5a043c4bb0956 0x1a1c03683b305e2 0x2f4a045caa111ce))))) (q (q (q (q (w 0x31ac37c888303b6 0x246401d808b0c8a 0x243c334891118ae 0x171405889090cd6) (w 0x1f043e18a8b0fba 0x1aa435886a3164e 0x12e425f883d010e 0x2314481890d096e)) (q (w 0x24642ee8907122e 0x244c334891118ae 0x1cc48a803b0cca 0x2c4484866b121e) (w 0x9bc2248c82810f 0x1b7c62282a9065a 0x243437986f70db6 0x22e4878917118a))) (q (q (w 0x184c473847318e1 0x317a05cca031872 0x27f4292808b09b2 0x1f6c3ee87bf1516) (w 0x21c48c85c30fb2 0x10cc2ee890718ae 0x243c33489110172 0x244c03989150cd6)) (q (w 0x2c4484803b0cca 0x19405f883c810f 0x2b1425f81d300be 0x116c22085c30b8a) (w 0x1f0c41387dd08be 0x158429288e70c86 0x10cc2ee84d909f6 0xebc3258ba480bf)))) (q (q (q (w 0x21c5af805f0b7a 0x243c48885dd0172 0x244c483866b0cd2 0x1cc48a803b0cca) (w 0x2c0a02fc0b11212 0x1a245ea8c290c16 0x27f42df40738c0a 0x1aac3ed87dd1516)) (q (w 0x1b6c03986de810f 0x1914614868680e7 0x2a2c37b86f317a6 0x21c2e28073102a) (w 0x12ec25c84bf107a 0x1ce3558913096e 0x924642842701b5 0x1d443ce87570fea))) (q (q (w 0x9bc196823b0e2a 0x1bcc36d86df0552 0x2b6454589fd0dee 0x170c3ec87db0fba) (w 0x231448686ab00e6 0x244418589150a46 0x244c335890f0cd2 0xcc12e40739212)) (q (w 0x9cc516836b010f 0x10f430986011476 0x1dc43258a851772 0x244418580731232) (w 0x245c3358669121e 0x16e2039c9131212 0x14ba045cb2f0306 0x1994039413f887a)))))) (q (q (q (q (q (w 0x17e058805f0076 0xeba039cc650fc5 0x2c1a101c5bd085a 0x220c47f83c5060e) (w 0x15c40ae8183031a 0x2b14096847911fa 0x2184612853317ca 0x36a137c6ab0aa2)) (q (w 0x1edc1248c8514a2 0x1e8446d87e70fee 0x133c0f2883c8617 0x4a423385c7114a) (w 0x974403804714a6 0x14dc3008691025a 0x10f430985d91436 0x120425c84311916))) (q (q (w 0x9bc26c84eb0616 0x1534481890d0c52 0x218448485490a82 0x17b4355866f0aa2) (w 0x11e61789151766 0x11e4215842d0115 0x2b145d984f5075e 0x13d40d28c2517ca)) (q (w 0xec2dd86ef008e 0x17c058890915a2 0x9cc0d3403b922e 0x2ee450d85370c02) (w 0x1164542843d0c26 0xabc14b40478c96 0x22e2b587090762 0x22c5428ba50759)))) (q (q (q (w 0x13ac2b08c008117 0x18f431f84790116 0x2ecc32580470bc2 0x17c2a8886115a2) (w 0x24640588909122e 0x10f461740478076 0x13d40d2852f150a 0x2b4401d8919008e)) (q (w 0xee02f80b11212 0x2b92023c183165d 0x10c142403b8076 0x5ec04c81d080bf) (w 0x2184441883d024a 0x74c61181f303f6 0x22e5268901114a 0x2c6301845d0bfd))) (q (q (w 0x30d20d2cbef0b89 0x69e2ee88e7092a 0x14ba137c4430a6d 0x1ddc0e14285974a) (w 0xa1632582848617 0xcb661a86990e09 0xeb62b680ed09fd 0x10bc2c88473166a)) (q (w 0xec65ac85cc875f 0xf45728423885a 0x1032213c03b1216 0xfec48088a503b2) (w 0x30142ea445987da 0x1f9c38c811b06ae 0xe8c270824900ae 0xc1c34a86930742))))) (q (q (q (q (w 0x1a24167845911fa 0x243c489861316b2 0x1c8c56c866b0cca 0x20bc41287950ef6) (w 0x165444183c50dee 0x241c46289030ae6 0xec48589170d56 0xec4485411b885a)) (q (w 0x109a240c42d0076 0x242c1d7803d0236 0x18a448c89150076 0xec5c9890a8237) (w 0x8041b688a4884f 0x242426f85d106db 0x245c01d890b120e 0x246435588a31106))) (q (q (w 0x245c483890909be 0x13865ac85d489b7 0x136c2d186651226 0x137c451888306da) (w 0xec485811b1212 0x246448a86ab120e 0x2a9c485411b922e 0x120401e44db8076)) (q (w 0x136e01d890b09b6 0x2eca2dfc2170ba1 0x1fba08dc8ff0236 0xec485860b8846) (w 0x297422c472f95ca 0x97432282cf0df2 0x2e9422086891592 0x177405c86130162)))) (q (q (q (w 0x10b45ac8c2f078a 0x220c2b98bb30fde 0x242c08d872f0b2a 0x2b9447f89190076) (w 0xdb61b685d488b3 0x241c48b820309b2 0x30bc3f7842d16b2 0x10ac305872f8b6e)) (q (w 0x242c3f7842d08b2 0x46e5d9811b0076 0x116623e800b09f9 0x2b92305c5730ba1) (w 0xebc213411b8236 0x2ecc01d890b0396 0xfac6028c0c884f 0x1e542ea81d307e6))) (q (q (w 0x1a0432286f3105e 0x220c61784cb0c26 0x242c24085730b2a 0x245c48a86ab0076) (w 0x1dc608d8919084e 0x137c240836d0b6d 0x245448387711212 0x242c265842b122e)) (q (w 0xdb6213842d0076 0x2c42208ac904b9 0xfcc61785dd0172 0xec48587ef0996) (w 0x2e61b6811b1766 0x10b4215872f0b99 0x242c1b687ef0996 0x2b945d980b90076)))))))) (q (q (q (q (q (q (q (w 0x220c55f8c1a8173 0x2d4156807c8237 0x1a1c31e85db033a 0x19342b684a70c82) (w 0xf203ec4c508e6 0x2b942e8807d0846 0x72a01ec03b1216 0x1f62e684cb098a)) (q (w 0x175201ec03d1765 0x2d6429b84670292 0x243c4898613087a 0x46c335866510c2) (w 0x2afc37b882f0f2a 0x163c2c888190b2a 0x242c05c803d0ae6 0x245435589010076))) (q (q (w 0x31f201ec9171232 0x2b9208dc42d08b6 0x14d45c9414989b6 0xf401d890b0172) (w 0x67652d8ae4807b 0x19ac3348477121d 0x10ac3098bea86db 0x109e08284128847)) (q (w 0x2e401e836d0fdd 0xf6572803b1216 0x72c5c9859100f9 0x21a1b6c03b1216) (w 0x180429b83ed1592 0x19ac4878613087a 0xf405c836d0996 0xf6572803b1216)))) (q (q (q (w 0x2e63a28aa31635 0x29bc01d819d1215 0xec485803d0ba2 0xdb632b8c00833b) (w 0x15b203ec07d15c9 0x13fc00580ed08fe 0x184c2f0447796f6 0x11fe3258a3b186a)) (q (w 0x172c334891115ca 0x52453785a50b26 0xec485803d033a 0x129e3098a3a8903) (w 0x19ac334890f1222 0x5242e586651226 0x242c24087ef033a 0x220a01dc03d0076))) (q (q (w 0x1a042c386351882 0x30bc3088c4917fa 0x2f2401d85230782 0x11cc5fa403d914a) (w 0x1c820a4c56b0ada 0xe8c44187850b0e 0xc1c0a4815d02f6 0x243c5e983fb11fa)) (q (w 0x229401e84b70cd6 0x10b45a6403d8076 0xec240c61b033b 0x304c48a8919007a) (w 0xf6572890b114a 0x22c0c4819d0291 0xec335890f0c22 0x242c01e8ae5114a))))) (q (q (q (q (w 0x1be41678adc807b 0x1f6c3ca8a8b081a 0x312425b85c70fc6 0x29344808bd30293) (w 0x2b9401d8c2f0c22 0x220c2cc8b4c833b 0x1844526890103e6 0x16742cc843089b7)) (q (w 0xec26d8c2e89ff 0x24642b9819d09b7 0x1cbe30b8b4c8a6b 0x18f432184a118d9) (w 0xf429a8ae48ee3 0x13ac5a6403d9216 0x52229ac6110b1a 0x184429a88830b0e))) (q (q (w 0x1d8c14445359232 0x14d4617458d8ea2 0x2464526890117a6 0x4cc13745358076) (w 0x14d629a8ae48267 0x11e45ce845d1699 0x15b414a853708e6 0x21840c481290212)) (q (w 0x14d44528c230116 0x18440a4408b8076 0x15cc0ce89188213 0x242c01e89070116) (w 0x52426d8ae48293 0x242c01e89070116 0x22e13c86ea807b 0x1a0c36482b318a2)))) (q (q (q (w 0x192c58986110e12 0x30bc01d8ae50293 0x12dc1678a588313 0x2b943258a3b1772) (w 0xfdc0f988ff077e 0x229452686171202 0x186c51d419d8076 0xa5625b84bd1226)) (q (w 0x167c441819d185d 0xf40c48573150a 0x1be201ec9091216 0x9720cec5c71492) (w 0x136e2ff85fd006e 0x1aa4559453597e6 0xf601e8bb28f2f 0x184460185171699))) (q (q (w 0x1bac1b184da8f3b 0x13521b1c5ff17e6 0x1a0c34082790756 0x1b2c2b386350757) (w 0x1bac3ce842d085e 0x18441b18c03169a 0x19ac332890f1226 0x186c21847af8076)) (q (w 0x1ebe3d789088fe7 0x9ba05dc6170175 0x2d745da47f5826e 0x146c5a6481589b2) (w 0x206e3088c031033 0x2d2c54d48278076 0x209e4138c2e918b 0x1bda47fc64d0d01)))))) (q (q (q (q (q (w 0x2b923cbc3c10f2e 0x159a3d7c7af104e 0x2b5438443ad875a 0x194421848278ca6) (w 0x1eba48bc709121b 0xbbc48041898312 0xb3c13c840f18a2 0x2b94524c36f1772)) (q (w 0x1b9437586c90df6 0x30bc01d8a850c2e 0x76c2e387e30f2a 0x2a142cf82951106) (w 0xec3d781890ae6 0xf601e890b1212 0x15aa0c4c3c10815 0xf04206429582fe))) (q (q (w 0xf601e8bb28f5f 0x1c1a441c4731751 0x11845a64a5987a2 0x1f401e4a5d885a) (w 0x72c3978c2e954f 0x2424553858f0b22 0x1f22c8c03b007a 0x242401e85910b26)) (q (w 0xe643278c50807b 0x2d3437586cb0756 0x244c3088c030902 0x1f63358665121e) (w 0x244c21786111699 0x19ac332807d121e 0x150c430803b00fb 0xf448c85791786)))) (q (q (q (w 0x1a222c8c90b122a 0x20b413c8a531796 0x191432786f318a2 0x1aa4365842f0756) (w 0x300c6118b4d0dd6 0x244c4308c7f0c22 0x19ac332807d121e 0x164448389191216)) (q (w 0x155c48589190af2 0x1b4a01ec03b007a 0xf94384407d868e 0x2922397c6530b23) (w 0x24040fd85c714aa 0x314426782ef107a 0x9e425b849b0756 0x1a042b986eb0d92))) (q (q (w 0x5243088c030d06 0x2b9401d890b0c96 0x22c341403d807a 0x28ea045c64b0c3a) (w 0x1b2462841498c0a 0xf601e8c2e8757 0x10bc5a68611185d 0xec01e84810396)) (q (w 0x10b421781ca907b 0x20f641e8ae48397 0x242633586651561 0x2d6451d490b8076) (w 0x20f44858ae51227 0x1c8201ec03d0396 0xf45d941cb896e 0x1c865ac88fe807b))))) (q (q (q (q (w 0x1a9a41ecae30ded 0x17741b148ff89f6 0x242e5428c0a86c7 0x422345c2f10d15) (w 0x42c0e149198782 0x128424b85669493 0x2ac624d8430954f 0x2a6a559c5730df1)) (q (w 0xd8c4884abf89b2 0x19ac3348909121e 0x2f201dc03b007a 0xdbc375403d80f2) (w 0x242632c870486c7 0x2ea414c8290d41 0x1934218490f8bba 0x2b1615882969223))) (q (q (w 0x1da2568c26314d9 0x10c23b4c2db0e9e 0xcac35c4add8a2e 0x10c2571c6910d2e) (w 0x194c3824ae58d8e 0x2c1e17886869607 0xd9654283650861 0x10ea593c4ff0ad9)) (q (w 0x8629385250042 0x2cd621886511801 0x103a59cca851625 0x1bda5c3c6e10cf2) (w 0x28142e24b938d56 0x2e9e21685b09733 0x2ea616982d70e39 0x231a5d9c119038d)))) (q (q (q (w 0x203435a4327864e 0x17d437248c78f42 0xcd428688c69787 0x14ca19ac6f90de6) (w 0x9e43444bc989f2 0x1be431683a097a7 0x125c3124be78782 0x2fa619c831c8c4b)) (q (w 0x2ee2312c6251685 0x12545a54beb8c96 0xa5627d829497df 0x201a5facc1d0b91) (w 0x10bc1b64c058f8a 0x18641cc86ea86db 0x304653986a4981b 0x1492609c4df0a4d))) (q (q (w 0x1aac5064c1b89be 0x43426f8bb0983b 0x308e53383a4983f 0x1202612c5610a5d) (w 0x29bc59a4c298d1a 0xee01d8904966b 0x2dba617c6c90dd1 0x42c5be4c318216)) (q (w 0x30ee36187069873 0x156a61ec49900fd 0x17745084c4182d6 0xcc074822c9423) (w 0x24b43348920988b 0x1234287832e9893 0x66c0cc8269054a 0x315e0bb88ca865f))))))) (q (q (q (q (w 0x218a62dc3811265 0x295c3d74c5d8252 0x154462e4c5f8af2 0x31762dd8933150e) (w 0x1be2635c5dd0c85 0x5e462b4c6d878a 0x2f165e287ae98af 0x31c60b6816f0e35)) (q (w 0x31de1be83c70815 0xf1c20583310ded 0x169c2d184308663 0xeec1bd840a98f3) (w 0x2ab62648aac86f7 0x31ee007800d1195 0x1802642c5a10e11 0x2463d4c8d858a))) (q (q (w 0x323e335892098f7 0x1902648c3fd11f9 0x15e42e14c93893a 0x325e64888a6992b) (w 0x54264cc62d0de9 0x3b42b34c9b867e 0xf8c3834c9d8ada 0x24741f888a6993f)) (q (w 0x2ade0868ab69943 0x3072651c2530bfd 0xf6463d4ca58782 0x37c0dc4ca787ba) (w 0x119402540df836a 0x1c22025c0c70506 0x97a654c2b3056e 0x1774637425f84ee)))) (q (q (w 0x288c47f4c6f91ce 0x1afc35148ff9196 0xacc3434a238626 0xe341c98c7a9957) (w 0x32be0b181c4995b 0x15aa658c1f110fd 0x20643724cb3950a 0x2cee59d856a9033)) (q (w 0xd6265ac3070d25 0x1aa41b7869115d6 0x2b2a65bc6e50dd6 0x135265cc24305c2) (w 0x2c042064cbb8926 0x32fe0738230997b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,846849518089030855946956030024),(29,174),(30,53199119357155448965939336),(35,8966104026352293486731),(37,70427603630808318149271692),(47,70124486732194071539032209),(57,1589806406616678432),(62,1135041812513849533),(67,819750800968704151),(69,1139547611097555113),(88,127008761258150),(92,10588994098295986184221),(93,1121523315976626377),(109,916177787583101432530488442964),(111,8117414157133615882380),(132,5050916748228279694518374927663136),(141,1089990971021205705),(144,710650428004830577800832614425),(153,127008022716551),(159,127008023134409),(164,1139543212648169577),(196,11806479192865622130720),(200,981886983952629915),(201,3383607),(206,37782916796576829731733536),(210,29319845722928921511723030),(211,8966180598543021744346),(222,1558361475721682970),(229,1932159145617358880),(257,76171477315286115515252910),(258,127008023060630),(278,91819019944070),(279,94018043199622),(280,98416089710726),(281,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,99515601338502),(292,194620672491619),(295,1324114369164148775),(296,1324114368224616454),(302,819750800968704134),(303,1049465169229701254),(311,127008022642823),(312,127243279689435022388150280),(322,9335137998014275797193),(324,1342130966025822218),(326,1139544311555875029),(328,1058439931279917086),(330,1094495670428213395),(331,837765199746654346),(389,29319845686869884500394006),(390,11289920813158069854226),(391,11289920815357093109778),(398,837769598330101906),(399,1089973376620331187),(400,1089973376486105234),(401,1089973376620322962),(403,282280554205729115229634494482),(406,626471110829865676385589756092),(407,212523165492200682788326650029407069528578917757329434),(408,114859759342597481028821024),(410,517249969341432039186687935647780430217282),(430,1099011914909294775),(433,16712007737),(434,9335174027361318961352),(438,9335169527061703000269),(445,11806208973589042167833),(469,9335174032306101125288),(470,8929215044004330766538),(471,8929282601297611768013),(472,132506252443860),(475,1121528814205984976),(484,931039717331005828323848421448),(514,1085496717980950733),(521,14429634643),(529,9298244509318174605513),(531,14429085719),(532,14794739153262386675778),(541,12027736546106405347334),(556,8043744303020015976651),(565,14430126103),(567,2028466290842674116885172300431366),(568,12175328513094859710474),(571,73148646153823890047664332),(575,626470808782878213465190269129),(576,1135044011537342665),(595,9335137998015349522633),(621,8560329705972183711912),(624,132506252378272),(626,12470404365078758055954),(627,2312442308819152052944432278290450),(628,12470512453668838203410),(631,118211795427475),(639,121510733349021),(666,9187523510829667762350),(668,1040449725516660871),(670,122408203798455938494070850),(710,262473513392650549699564290058),(712,1139540462862180509),(729,1135030266232520860),(730,133605361377430),(734,76171477315286115515269330),(735,123709823656093),(736,8966203116541158547657),(749,1090000867430719627),(751,15705358563),(752,16242229475),(753,16242262243),(772,20106703344301110340738612848971055138),(773,15100805213),(774,13282196226605860044872),(775,13282160193960348811304),(784,136905573867689),(785,1121530463741853896),(786,623996742093032377856596467912),(804,13429734148749316948012),(822,1819515829223211086),(837,8892393620597372199057),(854,13872496542212319518776),(858,13724918087124272185396),(859,2515308503280075497729613917339700),(860,13724936103172250435636),(902,14351864145614343323654),(903,13651153631026661179442),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,3449143),(912,8892389116998885998797),(913,3547451),(914,61357597517900201402712124),(918,3481873),(919,1139539913106366621),(924,3514649),(925,3547417),(927,3416349),(928,3514653),(929,3383583),(933,3514655),(934,3547423),(935,14499591230488700059682),(936,14647165183078376472610),(937,14794739135668052885538),(938,14499591248083033849922),(939,3187043),(940,990912324880752787),(941,3186983),(942,3252519),(944,3187015),(947,3350827),(948,277328793864097631546246447120),(950,3186995),(952,9298240006267967611082),(953,36574286156372784414244886),(955,1292586425543950368),(957,3547447),(958,10551893412126692425745),(959,3416379),(963,1711498158918041660),(964,711649014735487006),(970,3547457),(971,940931153109499728499986358304),(972,2028448957264014187361744988487686),(973,14647165200672710262850),(974,9298280542513911357651),(975,3318105),(976,14942313105852063088706),(977,15052993570294320398402),(978,1035908187906162790),(980,1089951383434608754),(982,3383631),(983,11806479192865622065184),(984,3481935),(985,1044962121573015718),(987,3187027),(989,1080944184179867760),(991,3383639),(993,3449175),(994,3514711),(996,702641815480746012),(997,2842945),(998,2842911),(1000,837771247731761298),(1003,1116972981198831736),(1007,963869287847886934),(1008,1053922586415644778),(1010,3579064710499651502097),(1015,133605763907758),(1017,1121528814004502732),(1018,127008022913159),(1021,69823509818040105039192202),(1022,1292566082363998234),(1023,11585118278274758623261),(1024,1860050425496748082),(1025,3416435),(1026,3449203),(1032,837771247530205330),(1034,708168201471382084932696539167),(1035,1080959577744744497),(1036,1135044011537268957),(1037,9298280542513911357661),(1040,810746350761476242),(1041,11806208973589243494429),(1043,1139539913106604205),(1044,9003105606939157643476),(1048,136355885326525),(1053,1085489020191482032),(1054,37783211921949166198521888),(1071,684627416971264024),(1088,76473708761179823231574216),(1089,1139539913509396685),(1105,4612208486017445355549),(1122,1035949424760160456),(1123,2434178864865468816033824912195636),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1131,80273610948686),(1133,14315123807345938333762),(1135,707150362641645626),(1137,1008886590141939808),(1139,1094504467595583690),(1141,11326598117525976858630),(1143,11585118263981107462170),(1145,36574286084332234618626073),(1147,11584825526706189361181),(1149,1135006073687965820),(1151,601707171482019217629267410998),(1156,1139544862318100653),(1157,9335174031210750632136),(1158,1139541013624946888),(1159,9187573052624927908041),(1160,1085497818096500936),(1161,9335137998015416770772),(1163,9335110968169972957372),(1164,5050916748228279694518374927654944),(1268,133605361377478),(1269,131956496572573),(1270,1884273),(1271,16108011694),(1272,2629919),(1273,1445673074652561430),(1274,11437373169657520209951),(1275,9150666047626010296409),(1276,10551947470165694996502),(1277,1292568830941724704),(1278,3449209),(1279,3088705),(1280,1445722008624889912),(1281,1094503917638443206),(1282,3088737),(1283,36574286124865180886564896),(1284,12986944725439260139551),(1285,2892063),(1286,36574286084320138514333728),(1287,3383611),(1288,74962367014719950362837190),(1289,9039999100585275711690),(1290,86441553801713007995387935),(1291,708131022280062442320593084447),(1292,8855139778499468304443),(1293,118210788794503),(1294,16108011627),(1295,10551947470165694996494),(1296,1008885485730537503),(1297,1121529913046163637),(1298,262466865186225991416331452422),(1299,11437526296992653131814),(1300,11806479192865622130736),(1301,1135043461982617785),(1302,118211527385238),(1303,10551974489564368805902),(1304,11584848044704326213661),(1305,139104596893867),(1306,2629947),(1307,309514328670813196232205615135),(1308,8154325639884241059904),(1309,1139543212648366288),(1310,2271899778577775247328590166507564),(1311,2028478672963555933725056765018140),(1312,1044962122311065775),(1313,1139547611231568050),(1314,1139543212648317130),(1315,19647258394216945615552526),(1316,10551785325735635533849),(1317,136905574195401),(1318,1581086),(1319,5940563246797531381790),(1320,3121523),(1321,3514721),(1322,2892097),(1323,1445708812874547232),(1324,1139544860908806325),(1325,132506252288160),(1326,1135044011537080521),(1327,309521584070549411513952895005),(1328,3121499),(1329,3383643),(1330,2892123),(1331,2842939),(1332,2580767),(1333,1134987379708313724),(1334,2028448957264014187371642338213922),(1335,139103322218696),(1336,2629943),(1337,1414228693312036890),(1338,12654984380961251581974),(1339,1292563883072208918),(1340,2810143),(1341,26599578080272879938953242),(1342,3088727),(1343,1292563883072307222),(1344,7896026205551691227270),(1345,9150548936445525671993),(1346,139103053766856),(1347,9150593984536427307062),(1348,2892119),(1349,3416445),(1350,9187347831406638301320),(1351,9150593972441799458873),(1352,16107421726),(1353,12885827648),(1354,16107700288),(1355,139104933011640),(1356,29319845722916825407553568),(1357,126458267320520),(1358,1418664672638681126),(1359,1139547611231699122),(1360,1094504467595583658),(1361,3416411),(1362,2842967),(1363,130306826453197),(1364,139104933011688),(1365,9187528005075795230806),(1366,1139543210634641553),(1367,1085494517078286505),(1368,121510263660744),(1369,1711489362825150524),(1370,121508719665298),(1371,26599578080260235488075790),(1372,15436333086),(1373,15704768542),(1374,1134992872366907451),(1375,126458267238483),(1376,9298212941231439749181),(1377,19647110820264355939139598),(1378,1067455377946534026),(1379,15436791894),(1380,132505111175335),(1381,9150670557827942449320),(1382,8486340030308973068315),(1383,623993417178057513059625566343),(1384,16617053857906804222948496783695994914),(1385,8892371089404626256008),(1386,129206173802669),(1387,3039547),(1388,3383667),(1389,1445719259778662450),(1390,134704336044232),(1391,1116998273120780461),(1392,7084382987553988771984),(1393,921139219441970303187357958226),(1394,1139547611365736648),(1395,986406530055766216),(1396,2332704912893443004169322554933270),(1397,3039543),(1398,7674750867052342616200),(1399,3121463),(1400,1445688469694595098),(1401,86441553801710807428620317),(1402,2028404384168011861222355525255174),(1403,1693481561117065272),(1404,13872496542762679066649),(1405,9298275992726473170974),(1406,9150639008432972570679),(1407,1116976274834137143),(1408,1445688469694529562),(1409,1139544861915447469),(1410,3121467),(1411,1085497266528428177),(1412,129207784136843),(1413,8892393616199057277072),(1414,11806461178466844147744),(1415,1139543212648317098),(1416,2271899778577775247328590166507581),(1417,1139544862318485724),(1418,7084261359569871495198),(1419,13651108582383788974135),(1420,1445686270402904086),(1421,12765709898993713274909),(1422,139102986403957),(1423,139104060407989),(1424,11585073225236054728730),(1425,1085497268072218825),(1426,1139545411738575036),(1427,986399382491603098),(1428,1134973634403524686),(1429,9150449786876590481433),(1430,12886204480),(1431,1094495120404332698),(1432,1013430326440575130),(1433,123709890977992),(1434,76473708765686172778922184),(1435,7084252354570109820987),(1436,9335151512113035043016),(1437,990912328974876819),(1438,8560154010057016500288),(1439,120410617782426),(1440,128108205932745),(1441,9150670557827942711496),(1442,7084401006900703273116),(1443,116562259968199),(1444,8302025743299048464534),(1445,121510196510920),(1446,1135044011537268948),(1447,13872496542762007986201),(1448,120410953392278),(1449,123709823377559),(1450,7084382990303103352984),(1451,1013428127953846422),(1452,132506252378321),(1453,15101173920),(1454,120960977616923),(1455,133605831188693),(1456,1094498968963555482),(1457,1139544861244612796),(1458,16712106153),(1459,1292586425544015904),(1460,29319845722898681519357974),(1461,10551929440923711389721),(1462,1094498968359362743),(1463,27808651491856696322809878),(1464,309504657042854804172140847118),(1465,127007620407462),(1466,1099011915513651410),(1467,1292566082363932698),(1468,1139544860908822701),(1469,1053963273782313164),(1470,16926990841650492131688462),(1471,11806479192865420607517),(1472,133605831123122),(1473,9298244509318241820880),(1474,73752592532275843088703636),(1475,931027628072796158036596424736),(1476,1121528813870252208),(1477,29319698144468883111936022),(1478,132505110650929),(1479,113647919311233919278841905),(1480,76473524199155247959220377),(1481,14020088512500852293692),(1482,29319698112917294823981078),(1483,29319698112917294823981070),(1484,1697910392007360544),(1485,10551803340134145040406),(1486,7933050323380293140618),(1487,5756068777307792465944),(1488,12765709902292852490266),(1489,29319845736440270149648410),(1490,132506990485703),(1491,8265136760399987286172),(1492,123616834470152191827386402),(1493,29319845686869884500393998),(1494,1441240395807162424),(1495,16926990841650492131721238),(1496,26599578134303431016497166),(1497,10551929453568162258958),(1498,10551929453568162258970),(1499,12986944725439193096224),(1500,132506990485680),(1501,1441249191900151840),(1502,127008022667399),(1503,846853145309220565352855535686),(1504,15906644173),(1505,1121530463137849543),(1506,309517654212968340240143351840),(1507,309517654397557380915957006361),(1508,133605092409491),(1509,1585381974309830688),(1510,1855597951952060448),(1511,1121530463809020113),(1512,10551893412126692392977),(1513,1085495067505270953),(1514,1085495067505336465),(1515,8966176068551625236614),(1516,123709018022033),(1517,1292583676697788442),(1518,1139545411738632373),(1519,37782916774041237999468570),(1520,130307229122760),(1521,139103053611165),(1522,14430126215),(1523,940929335145896711482962829362),(1524,851282596369686674),(1525,1139543212648112304),(1526,1950088878576943126),(1527,121510196502728),(1528,136905573720243),(1529,136904701657257),(1530,36574286156395326617550880),(1531,1121523315976364201),(1532,1139540461520126109),(1533,8560329705974331408583),(1534,1044962122311319752),(1535,8296213655892576140887563882840074),(1536,9335169527061367455956),(1537,136905574195431),(1538,3039575),(1539,1012672734756945604285477224482),(1540,4612172457219889520669),(1541,1139547611231781084),(1542,136904701190297),(1543,62870046267194771252543623),(1544,94909679945346522674585626),(1545,12618090910408166268950),(1546,1711502556964552764),(1547,12765561280205473407007),(1548,9298276039463033012434),(1549,12618090910408166268998),(1550,309521584070535900715876286496),(1551,284753715345052483775252078606),(1552,1085497266327126161),(1553,1562782060006162458),(1554,995415928602190022),(1555,1062978719844114637),(1556,1135044011469906035),(1557,3514715),(1558,986403780672577675),(1559,139104932528309),(1560,227808473021290068920909422617),(1561,1139544861982810325),(1562,1062978719844090060),(1563,1139544312227045589),(1564,16926990841650492131713038),(1565,1139544311153000629),(1566,914325292021031050),(1567,132506990280809),(1568,12765561280206010277917),(1569,15101173963),(1570,116009685147786),(1571,1121529914053157077),(1572,15704965174),(1573,12986944727638820380743),(1574,36573843362462369216593952),(1575,596758433233301074223644999712),(1576,98967724851368),(1577,134156727500883),(1578,134156726722611),(1579,6715331001493094449206),(1580,76171514199766513923891408),(1581,9150404751430072582169),(1582,74960116147105199498666038),(1583,309514329630138468605683433504),(1584,1292568831210225696),(1585,1058466873409249419),(1586,1950094376806318112),(1587,1540340479806816278),(1588,284744042757759830836367278102),(1589,1094503917571096746),(1590,14020088505352482938909),(1591,76171292834334579537576138),(1592,123615100291544634567647238),(1593,1666456664415027250),(1594,36573216146123571549315086),(1595,11806479223652350337056),(1596,123709890822301),(1597,819754099772031030),(1598,1089990971021230278),(1599,1089998118048161993),(1600,9335137998015014060236),(1601,2271889873848535090615370251567138),(1602,1139540463198052540),(1603,14610325769466728251436),(1604,1085494518957547718),(1605,1085494518957662409),(1606,1044962120431968431),(1607,12214657078),(1608,12215115830),(1609,1058460825156141226),(1610,12987070831177367224400),(1611,12214255646),(1612,14020088509751536091179),(1613,57128423418805974448898184),(1614,120960977551507),(1615,1139544860908757149),(1616,100059853537310),(1617,1044962122311000233),(1618,309521584070535900715809177632),(1619,7121294492848293650486),(1620,139102986313901),(1621,1085497266528559277),(1622,7121276478450052571190),(1623,10551947455322220896270),(1624,5829873742162616893457),(1625,1139531116342476954),(1626,13651113095330338922551),(1627,616564261504849560192244039702),(1628,9150670557827942441133),(1629,1008921229120831632),(1630,19647258443765338347929626),(1631,98416425255046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c42b685151561 0x330619e831c9563 0x1a9a661c6a70d42 0xcf43534cc589ea) (w 0x1a9a663c4f50d42 0x331e27a8cc7063a 0x17f4301827704b9 0xefc0f7840c9993)) (q (w 0x333621e8cc89997 0x18f254eca9d0745 0x10c2562c643158a 0x12842d84ccf887a) (w 0x1a52668c7070e0a 0xc1c34a4cd395ae 0x335e183835499ab 0x336621085e515e9))) (q (q (w 0xe6a66dc45d0a6d 0x1ba45b2833f082e 0x1f637f807c882f 0xbe01780310c05) (w 0x66237fc6110bfd 0x1a02079c16701e6 0xf5438241678c36 0x1f4419b88210ca6)) (q (w 0x1a8407786e916ca 0x190a66ec6bb0d46 0x149a66fc63f092e 0x7944214ce18232) (w 0x2cc2671c9591156 0x5844464b3188e6 0x2262672c93b115e 0x339e4a488bd02c2)))) (q (q (q (w 0x18fa674c5870b89 0x11146644ceb8c9e 0x338a676c47d000a 0x33be0e980c71442) (w 0xea678c11916f9 0x3bc3e88cf387ea 0x33d637486a30d42 0x1ea600680090f51)) (q (w 0x3c0068009119d 0x24006878899ef 0x3c4694cf9801e 0x28aa67dc009001a) (w 0x197267ec6a31702 0x33fe3418689093a 0xe725cccb990dbd 0x340613a833706be))) (q (q (w 0x180a681c0b10889 0x17742ff4d058bba 0x342628a84fc9a0f 0x54a592cb250da1) (w 0x196465c40418082 0xa2c329863e9a17 0x1b3e59286ce9a1b 0x2c9625f84c11311)) (q (w 0x221a687cb590d11 0x1a0a688c9410af6 0x2ca44c54d138c96 0x17445ad85b69653) (w 0x345e35d87049a2b 0x2f4062849f0101 0x1e1e54587869a33 0x16da629c6a918a5))))) (q (q (q (q (w 0x4e268dc42b085a 0x1e2268ec53317ca 0x10c268fc09b012e 0x134a263c4c7099a) (w 0x348624e84610cfa 0x16c2691c2b119f1 0x2f8c24d8a6f150a 0xa2c6754d258a36)) (q (w 0x34a60c1856c9a4f 0x1a0a695c42f09a9 0x12f42e34d2d84f2 0x34c65af85cc9a5f) (w 0x34ce1a183370d45 0x108a69ac04502a5 0x2c4a69bc42d16b2 0x22925eec64b17ba))) (q (q (w 0x34e632c8bb905c2 0x34963828d250e11 0x32aa69dc6110d05 0x63c6594cab8cb2) (w 0x19c04f847d000e 0x33ac56a85f7059a 0x1a0c1f283d5055e 0x145c2628d250566)) (q (w 0x1c0c5ac86c71972 0x19644528d3914de 0x209c55d4d3d9576 0x34f426a8cbb0936) (w 0x15045fa4d3d9a72 0x15742348ad49a7f 0x171c3ec8a631576 0x35060f9857b02d6)))) (q (q (q (w 0x32cc6a1c06b031d 0x22c442e84ef0ace 0x18145fa85410aa2 0x145c35488c10d06) (w 0x22cc1b285970e06 0x22d421881f31a82 0x22ac69e84d10992 0xacc1ef88a910fe)) (q (w 0x34e469283d507ca 0x1c1269cc659096e 0x22ea69ec6c907a2 0x300c6a0c8b90cce) (w 0x34f669e864b0d92 0x2f4a6a2c6c90dc9 0xfac4554bd38c3a 0x178c2ff8ab89a8f))) (q (q (w 0x2d9437586bb04ea 0x33e46a4c61d0116 0x1b1c5b24d3d9a7a 0x353653787069a97) (w 0x3d4227854309cd 0x171c2e28307091a 0x3104079819b0332 0x298c39f8a530746)) (q (w 0x1e2c3c68793141e 0x21fc1df816b0816 0x15cc5428be31166 0x353445a81f90e0e) (w 0xe14455885d114e 0xdbc19f838f0722 0x186c36488b7115a 0x3d6325870481e7)))))) (q (q (q (q (q (w 0x1b246a280f30dd1 0x34f44548d4919f2 0x22de319855c81e7 0x10c269ec46d0ab9) (w 0x2a2c3e04d49899e 0x31f400384469a9b 0x2fc43514d4f8a02 0x33d26a8c63519ea)) (q (w 0x22ca1aec5dd06ba 0x2c5624d538af2 0x355612a8253063a 0x1a9c35f8bd719f2) (w 0x22926abc5dd0d42 0x356e67c8d5984a6 0x17fa6aecbf319f1 0xa4c4524d5f8c32))) (q (q (w 0x17fa6b1c6431ac3 0x2f5c67c86151aaa 0x239c3218c6f0562 0x6dc43f4d558bba) (w 0x197c60482bd0576 0x11126b2c8c30c8a 0x94c0588d678a66 0x1b42ee8cf9052e)) (q (w 0x136c22e8d669ad3 0x39c6b482430516 0x1c07783150632 0xacc67c4d698bba) (w 0x35ae30a87090d0e 0x35b612183f9052d 0x1b0c18e8d6b0c4e 0x124c3fd8c191052)))) (q (q (q (w 0x18e40d3847d085e 0x1e24220844317fa 0x1fee2ee806d1ad2 0x35ae67c828b1149) (w 0x1a84362831d1ada 0x1fec239843109e2 0x17746b487890882 0x13f23fdc3b300da)) (q (w 0x1e226b4c445000e 0x35a26b6c44309f2 0x1e226b7c43108e6 0x10ac2208c3509f6) (w 0x1a9c5c08d6d1ade 0x177431c806d0ff6 0x13ec23c87888ff7 0x356a22cc4591ae3))) (q (q (w 0x1a9c60c833d0ca6 0x110405884590d42 0x337c31f842d087a 0x359a6adc5dd0ff6) (w 0x189a6b3c00701ce 0x2b3c5fe824319d6 0x1b046b387890886 0x11e427886a10d8a)) (q (w 0x356c2188b810c7e 0x359e2ee87fb19be 0x22a41fa831709b5 0x33e467586271aca) (w 0x10c45c08b5f0c7e 0x17fa6b2c5dd19be 0x90c32f86151ab2 0x1a84362851f1aca))))) (q (q (q (q (w 0x1ac22284ed051a 0x359c459847d000a 0x18fc66f8d5b0862 0x1fee2ee84690ff6) (w 0xa3435086c51aa9 0x17742178b8109da 0x17743fd8d629aab 0x35544868c189ab3)) (q (w 0x239c2ee84431ada 0x194460c490d8ff6 0x35562ee84311ad2 0x22d44558579178d) (w 0x217469883ef06f2 0x22a414b88a702ae 0xc4c18883370676 0x230c6378acf0cfa))) (q (q (w 0x190c47382b10c8a 0x2f1e2ee8b81085e 0x2f1c6adc64b1521 0x111401580351aaa) (w 0x22cc6ac890d17fa 0x1fec47388c10bba 0x1b143608ace978f 0x2b3e21784f10d42)) (q (w 0x2b3c21884051521 0x190c47382b1088a 0x2b3e5e385dd0ff6 0x2b3c59780691219) (w 0x17743fd8643178e 0x3ac37d856e921b 0x13ec35086a71832 0x2f1e2a388f2959f)))) (q (q (q (w 0x3114071815710ba 0x2b1418d86a709b2 0x9d412a8253114e 0x239c15886c319f2) (w 0x355635485dd0c86 0x229c12c83f31589 0x55c42e854711e6 0x28ac26c8c4501c6)) (q (w 0x20a43548d551832 0x22c46ac8789159e 0x10f4220845f0162 0x1fec473890d085a) (w 0x357222fc5dd1182 0x116447386430562 0x1af42ee842b0882 0x348a3fdc45f0d7e))) (q (q (w 0x2ff466f88e70c32 0x35b43fd84311ade 0x117c35f86bd0bba 0x17fc01b8d568ff7) (w 0x239c1588cf90c32 0x1e22479c45f0bba 0x17fc26d80370632 0x125c1db8a90921b)) (q (w 0x10c466f88f30926 0x177422f86bf0d7a 0x24346938a9091e7 0x185c6ae85dd0486) (w 0x1afc3fd86a711e6 0x33d23fdc45f0bba 0x1774479c6a30622 0x3bc5f8831c921b))))))) (q (q (q (q (q (q (w 0x2b162ee86a10d46 0x2434562831719e9 0x117c2ee87fb0d46 0x18fc6a88642862f) (w 0x177422f8317051e 0x2c412c88a48ff7 0x337c3fd86bd0862 0xc445fb8cf9051e)) (q (w 0x1fee2ee845f062e 0x185c29ac3f50a69 0xc745eb8cdf0862 0x142ee86bd0d7e) (w 0x1fec22f83170016 0x117c2ee87fb19ea 0x10c421e845888bf 0xc5c002864319be))) (q (q (w 0x177422f8b810d4e 0x10c218bc3171ac2 0x31ba22cc64d0c26 0x1b0c22c86270856) (w 0x1a8c5c086bf08bf 0x239c6648cf90622 0x140368293051e 0x280c2ee860304ee)) (q (w 0x96c3c4428f862e 0x1a84351829701de 0xa5a3fdc6bf1446 0x3bc189878904b6) (w 0x117a486c6a10d46 0x33e43fd890d0d8a 0x180c13b82b10c72 0xa3c18b8a030bba)))) (q (q (q (w 0x9641f9829688bf 0x21fc52781b29447 0x15640b585730af2 0x8744554a4f8abe) (w 0x15041bb8155116a 0x1f3c4fe86db0dba 0x22c45e3885d149e 0x35c427c80ed1166)) (q (w 0x229412d82910f12 0x13646228a23114e 0xd243618c191186 0x1aa436283470686) (w 0x91c3fd890d1182 0x280c30285dd0c06 0x239c234828f062e 0x34e4343428f88be))) (q (q (w 0x9dc1478d6a8523 0xc5c50185dd0c06 0xa3c6ad863e851f 0xfd418e445f8bba) (w 0x966452824704b2 0x189c21686d50d46 0xc5c501860304ee 0x117c66f865f048e)) (q (w 0x1fee2ee828f0c7e 0x185c21882591701 0x180c501865f0ff6 0xa3c66f863f062e) (w 0x6da12cc45f0bba 0x96c3c4806100d6 0x22cc604887f19da 0x1a8445484ed09e2))))) (q (q (q (q (w 0xc4418983390676 0x33e45af8b810d8a 0x9643098ceb08b2 0x180c13b845f1186) (w 0x11a466f83171406 0xa3c31f86450c86 0xc545c042598bba 0x9dc675845919f2)) (q (w 0x18fc18b8a030c06 0xc4612c85dd051e 0xc4e21686bd1421 0x306422fc6170861) (w 0x1a8467c86530626 0x180c13b80ef062a 0x337c31f83171406 0xc4412c85dd051e))) (q (q (w 0x33e432986d484b3 0x91c361865e8627 0x2e0421886170626 0x337c18882590d46) (w 0x180c13b828f0c7e 0x9662ee83171406 0x1c2a147c36b0a6d 0x2192188cbe307ca)) (q (w 0x218a189c94d0a8e 0x189a18bc9330a8e 0x151c438436b88c2 0x150c4de47fb8a82) (w 0x21b23fdc7fb10f6 0x2172452c9930aa2 0x3bc190490d8aa2 0x135a190c33d0d3a)))) (q (q (q (w 0x267a511c42d085e 0x25f23fdc7fb114a 0x1bd2452c86b0a86 0x117454d4a4f94a2) (w 0x129403f4ac58a5e 0x6e4384805d159f 0xd9c6604bd78366 0x13b429986a101ce)) (q (w 0x96445f4bf19702 0x304c602869697ef 0x7545244c0989be 0x1eae3b387aa9493) (w 0x288441b81fb1169 0x330632887089443 0x33b617682f318f5 0x324a691c5950ba1))) (q (q (w 0x3fc0ad4c938926 0x1b3636684309a73 0x17426a8c3ef11f9 0x6ba6aac6e90a36) (w 0x34e40a9833f039e 0x49446541cf81fe 0x146c03e4d57823e 0x30f60308c3c80fb)) (q (w 0x32b26acc3ed1aa1 0x28846714387870e 0x49e0938d569443 0x2082619c6c11865) (w 0x8ac66c4821801e 0x139e20f84e6995b 0x33ba463c5eb118d 0x7f40e74cd98376)))))) (q (q (q (q (q (w 0x7f62f38608839f 0x28605080050145 0x11fa051c5ab1721 0x1cac049447f8856) (w 0x76c44f46098e26 0x1b54351472b937e 0x1c0c74b919702 0x131c2e74ce3800a)) (q (w 0x355e1e6883c99df 0x2fea6adc5730ad5 0x97a5fdca030bba 0x216212fc0370bf2) (w 0x22322fcc98f097e 0x22226aec835097e 0x2c43134d6183da 0x29845c94d638bfe))) (q (q (w 0x18f403682969acb 0xf145c94d678c7e 0x18fc66f865e9ad3 0x3400787d69ad7) (w 0x340c30147d78012 0x267435589a09a07 0xa4632c82909adb 0x4e26b7c5170a65)) (q (w 0x298437b4d7181ca 0x12940404a619636 0x15be279856e894b 0x24226b9c6370d05) (w 0x8ca6bac6590d9e 0x35de004800d001e 0x1b4a6bcc00f0459 0x15fc4d746d38a2e)))) (q (q (q (w 0x145c1a54d7b913a 0x1aac4994d7d8a32 0xc5e18b89229aff 0x2f926c0c4f50d41) (w 0x6142b64d8389ea 0x30b623c8c2c9b0b 0x21726c3c6cf0e09 0x13646ad412d825a)) (q (w 0x29465288b929ab7 0x314e2ad8c530ded 0x362645f82591175 0x1a4a6c5c30706ad) (w 0x1b45974a4f949e 0x3c42f406980d2 0x1c1a036c009001a 0x334c1d34b2f96f2))) (q (q (w 0x15b42b3815d09b2 0x3400487e096f3 0x241174cd3801e 0x2446b4d8d801e) (w 0x1a0a6c7c00f001a 0x1baa6c8c6e70dfa 0x34943434d938c3a 0x1ba436384310cae)) (q (w 0x1b9a6cac6eb0c36 0x22426cbc7050cfe 0x71450f8d9982c2 0x365e6cb8d949b37) (w 0x365a6cec61109b5 0xbbc6c983ef0756 0xfbc62843ab9b2a 0xeac1ed83df18a3))))) (q (q (q (q (w 0x365e40287469b2b 0x367e4c0846d1345 0x36426ccc1731b31 0xeac6ca82f50c3a) (w 0xeae53785d085eb 0x31426c8c46d16dd 0xbd41ca838f0cb2 0xe541c78c509b2b)) (q (w 0x1b8c484439585ea 0xf7c17782f50d06 0x21b217acd95072a 0x238a1cac1190216) (w 0x1b8e006800f0012 0x31460b5817310fd 0x248a6cac163110d 0x36861ca8863021a))) (q (q (w 0x368e0ee81e11095 0x1e92008c00d0021 0x1e96006800f0012 0x27a23d4c00f0f51) (w 0x4641ac4da588b6 0x36a60b08a489b4f 0x102a6d5ccbf0a65 0xa226d6c37503be)) (q (w 0x36be1d083a300ae 0x141c883850271 0x1ec2d74db18016 0x183a6d9c1b3035e) (w 0x137c66a4db588aa 0x1d441b8824e99ab 0x192433a840904ca 0x1d8c3b3875d0ff2)))) (q (q (q (w 0x15c150848f0512 0x20941d183a10dee 0x2b642f487950e46 0xf043498a4f1012) (w 0x2bc0244225844a 0x2c18e40af88c6 0xf342bf8a60849f 0x1d7610385d484cb)) (q (w 0x31a23b3cc230ab9 0x266a3fcc9231b42 0x1964530c9990cc2 0x1fdc3244db78e5e) (w 0x36ee2c087a09b73 0x1e8a603c3c7180d 0x190a6dec5830b02 0x15345db4dbf88f2))) (q (q (w 0x36ee2c18dba976f 0x9426e0c26304a1 0x335c00f8daf046e 0x283c0c98d8b060e) (w 0x371600f82509b87 0x6ba500c6a91401 0x35b465a4dc780ee 0x17744cb4dc9933a)) (q (w 0x1c543ad82509b97 0xa2c5504dcd803e 0x37461238b909b9f 0x265a6e9c16f0e19) (w 0x2a0a6eac5dd0cc6 0x255451b8dd78dd2 0x267c3058b929bb3 0xdbc6eb460b933a)))))))) (q (q (q (q (q (q (q (w 0x1a8c2ee8ac69baf 0x6c0e34ddb9332 0xe94638811506b2 0x36f43a18193141e) (w 0x102c41e854d0f16 0x25ac4cf8a83141a 0xf0449188d9132a 0x357a6eec95503ce)) (q (w 0x2b1c6afc5dd04a6 0x1aa46ee86bf0fbe 0x266414582871bb6 0x321e3a88c869bbb) (w 0x1bdc15386750b06 0x376420686a90dea 0xdcc1b8878b104a 0xe8451b8a0f06de))) (q (q (w 0x79c6ee899d060e 0xf0449188d9132a 0x1a1a6ecc28712aa 0x17fc6b18b5908b2) (w 0x2b1c2ee82c90586 0x91435f86c51332 0x17746af8b909bbb 0x1bbc6ee87df158e)) (q (w 0x37644c98ddb0516 0x182a6edc9991162 0x182e4aa8a83175a 0x182c5d6c3910dd1) (w 0x20945b2860a9bbb 0xc1c1d08a0f0f16 0x248c4aa83c1133a 0x377c6ee87de9bbf)))) (q (q (q (w 0x1e2c6d6886d104a 0x267418383a1141e 0x377649189550782 0x174433a81d30819) (w 0xb2430585ff1556 0x1bd437b85d90ae6 0x17b46ee86a90d26 0x20143c58825158e)) (q (w 0xc1c1d08781141e 0x37644c98ddb133a 0x22c44aa83c11246 0x182e4cc828b050e) (w 0x1a1a6ecc66912f9 0x37643054ddb89a2 0x5cc5d0460b927a 0x1a241678a289bbb))) (q (q (w 0x280c417845b0f2a 0x1aa421884590dea 0x191432686a31702 0x2b1c1e08aa10bba) (w 0x37546e88d6a9bbf 0x1bbc5418ddf1336 0x19944cd4dd192aa 0x193c6efc97d1bab)) (q (w 0x357c67a86bf0fbe 0x37445638aa10bba 0x13443444dd19332 0x92463887e89bc3) (w 0x362c1d18dc9003e 0x64c5078ad9144e 0xf0437788d912d6 0x28f26e4c99d060e))))) (q (q (q (q (w 0x142c22a848f0cea 0x1b745c986f5054e 0x204c4128a290dbe 0x2a0c6b68dc90f16) (w 0x1bbc4ca896b133e 0x248c4ce89550782 0x139627286969adb 0x894404877b19ad)) (q (w 0x1aa45fe85d90d26 0x1bbc3088c030902 0x8962f6899d060e 0x1c643af87651b85) (w 0xe8c00f811100ae 0x283c1aa8d8b1b87 0x28dc205878b0326 0x372618383c103ce))) (q (q (w 0xd546c58dc30741 0x370e1838193141e 0x74c33a8ab30ba1 0x1e2c412840b1452) (w 0x266c6e489931b86 0xf0446c896b044a 0x89656385ed133a 0x2ace32684730c81)) (q (w 0x25f26e1c6110dd5 0xdbc3758aab0cca 0x2b1c2f68d6d044a 0x22c4112c92312aa) (w 0x168c2634d6d9ba2 0x223c6e4c5d50ba2 0x74c2ea4dd19092 0x182c6ec8d6c9bc7)))) (q (q (q (w 0x37444c9460b927a 0x74c0f381e303b2 0x1a9c5c084fc9adb 0x1be4317855c9ba3) (w 0x182e1fe860a8c5f 0x314a6f2cc4716b1 0x231a629ca8b1546 0x1bdc245844f0a26)) (q (w 0x171437c85c70332 0x18ac5124de78b0e 0x45425880550906 0x2e842e386f90222) (w 0x294c41289f9143e 0x1e14507874b1856 0x28962bc81730746 0x2b1a305c3ef0c15))) (q (q (w 0x2f9c32289991542 0x30f25f3c3c10df2 0xcec0d981b7016a 0x15b418e82470672) (w 0xb0c5f38573052a 0x26440ae878d1516 0xe8c0b0888f02e6 0x35b4206878b141e)) (q (w 0xbf44aa83c1059e 0x89205ac93d0c16 0x24f405a82259bb2 0x116c34440b59162) (w 0x2d8421886131406 0x2dc42ee815d080a 0x199404689991336 0x26444be8ac70cd2)))))) (q (q (q (q (q (w 0x8344c98849144a 0xbf449188d90422 0x289649e89550782 0x1bac16c85ed1555) (w 0x264c10d8849158e 0x2a0c1bb83711bce 0x2094205840d06de 0x283c3a08a530f16)) (q (w 0x223c0b083a30f0a 0xbf4491896b144a 0x1a3449e89550782 0xdd458c8dac944b) (w 0x2f9e491886d1b42 0x4ea6f4cd6d12a9 0xcdc0aa8d39004e 0x340a013c3150676))) (q (q (w 0xc743ef800704a6 0x266c2ee8d27004e 0x2b1c33486651332 0xf045f38a2512fa) (w 0x22c405a8de912aa 0x9e49e860b05fa 0x102c19883771bcd 0x1d04529878b104a)) (q (w 0x161c1d18785141e 0x25ac013888f02c2 0x1a344aa83c11246 0x182c17e88b11bd2) (w 0xb4457a4027927a 0x1034088837306e2 0x1d2c3c581c30816 0x1e145078089010a)))) (q (q (q (w 0xcc61e083a316e2 0xcc40b98d231321 0x26544b58dc91092 0x131c2ea433b91b2) (w 0xdbc5418d551bcf 0x283c424878b0816 0x223c0b083a30662 0x289401389930676)) (q (w 0x23644ca896b1bd2 0x22c45f380b51246 0x182c17e89550782 0x22c449e8225127a) (w 0x2d608a870c804f 0x92c112c2870599 0x71c1a983a10106 0x1e2c3a18193141e))) (q (q (w 0xcee167840c8663 0x1e62013c3fd004d 0x144c0658019089e 0x171c37b848d009e) (w 0x6640e281c30b8a 0x1d2c52988250336 0xe8c3c28a0f0e82 0x32e1e281610b0e)) (q (w 0x9a246c08d12f9 0x341c4cb402787de 0x266c33086631332 0x182e172827d04e6) (w 0x28961f183e50fbd 0x344a6aac61d1335 0x2ee45f14de98c2a 0x373a6f5c6590e12))))) (q (q (q (q (w 0x198c4cc89970ca6 0x373e6f5899b0cc2 0x37b61b78a971505 0x267c54186a915ed) (w 0x2bde60587030d06 0x1e2c53181bd0d49 0xdbc4c8840f02e6 0x1c1c1a585730b3e)) (q (w 0xb843ef86c301fe 0x6f63058a25059e 0x139a15ac2b5035d 0x2c26f7c5050906) (w 0x37c64cb82530bba 0x29c1758dd50125 0x37565dc8a848127 0x37ce4d0860b1449))) (q (q (w 0x1aa435d8af9133d 0x26442cf8df30e0e 0x1e3c3a189fd13f2 0x26844c9840f0f16) (w 0x358a6f9c2cf06ea 0x26644cb85dd153e 0x6f44cd86610cc6 0x268449e82c50c16)) (q (w 0x6f64588955004e 0x18d46eccdd91331 0x265a6fac7030d46 0x266c30286071946) (w 0x1a644cf8af70dba 0x37d435486bb0dfa 0x5cc4c8856d0ad6 0x199c4cc460782ba)))) (q (q (q (w 0x265c331899b1a26 0x89257bc25304ee 0x7141d282258106 0x26426faca0f0e86) (w 0x37d40b986070b3e 0x102c3c5878f13fa 0x37b45128af712aa 0x1a642ff8ac68c0f)) (q (w 0x5740b989910ad6 0x1b7457b86051bea 0x1aec361899f0fbe 0x37ba6fbc7070d52) (w 0x27e42ad8c170222 0x171c4c8844902e6 0x15cc2cf8be30b8a 0x298c4fe8a531bee))) (q (q (w 0x1e2c3c787930e86 0x373c34689950816 0x255449186071bda 0x1a245b989968c0f) (w 0x10c44cc861f0cce 0x245a6f7c6570c96 0x198433189991be2 0x1f7c57b8def1336)) (q (w 0x1c1c38486c10d86 0x37de02280c4922f 0x20c25b8849041a 0x103c0e285c70156) (w 0x298c3ca874d0fb2 0x37c44cc4df98fa6 0x2ee44cd86610cc6 0x37c636186fb0fbe))))))) (q (q (q (q (q (q (w 0x13642ad8dd71bf1 0x26440b98df10d4a 0x245c2b9859f17c6 0x255430383b91b9e) (w 0x375e10885d08c0f 0x181c4c98df18b52 0x2684458893d037a 0x30ec3ef41bd804e)) (q (w 0x16a4654860b144a 0x248c45889a11be6 0x182e2f68ac68c0f 0x6c38c875f04a2) (w 0x37d4517835902de 0x1e2c18287430326 0x36b45f3826115ee 0x23644b583b9144a))) (q (q (w 0x368401389a1127a 0x946491886d06ea 0x212248bcdcf122d 0x71c2e88215091a) (w 0x36b44c9878b0e86 0x248c48b83b904a2 0x368443680271342 0x123635d8b6484a3)) (q (w 0x22c46d0860704a1 0x94649e802710da 0x171426c8a430ff5 0x1d0c55187d90ab6) (w 0x264c0b989f90e8a 0x15cc2cf85a91322 0x24f40de8da104a2 0x9c4d088b112aa)))) (q (q (q (w 0x9465898dd8837b 0x19843318dcb1331 0x2f9c128899a97cf 0x16140cc42518d46) (w 0x1c3439888db01ee 0x44408a82ff00a6 0x2e6c0e283a3074a 0x1e343a18a0f0e7e)) (q (w 0x102c2a685490f16 0x1aec4cf8a83141a 0x26544b582510d52 0x25541df892311b2) (w 0x377a2c2c13d02c2 0x264c12886c10762 0x9c4d0888f0b0a 0x94645881bd127a))) (q (q (w 0x2834054860d04e1 0x144c33086671092 0xa2404984250a1e 0x1c543b2872901ee) (w 0x1c6438887310fd6 0xbfc1a7829f0e1a 0x44408a835100a6 0xe8c1d2819b0332)) (q (w 0x283c39f8b9b038a 0x1e2c3c6878f0e86 0x23644ca896b081a 0x248c1678161077e) (w 0x24e2b988b112aa 0x264c07b850f0b89 0x264438685930e62 0x44408a804f05fe))))) (q (q (q (q (w 0xe8c620819b0332 0x1cfc5298b9b038a 0x1e4c3a18a0f14c6 0x37b4205878b0f1a) (w 0x23644b586a509b2 0x5844aa83bf1246 0xafa054c573027a 0x2bdc0cd87df00e2)) (q (w 0x1e346fa873f0592 0x1bec541840b0f16 0x2a435d86c31062 0x15cc0b08955077e) (w 0x268409e82510126 0x6f444788b1004e 0x1d0c5244071927a 0x1e2c6d6409382c2))) (q (q (w 0x223c43683bf0126 0x6f403889551162 0x1ae2038c923127a 0x1c1c4d040938a12) (w 0x1d6c38a40a98772 0x17bc1338dcc81ef 0x2a0c36e8a271b16 0xc1c46c8995133e)) (q (w 0xeec1de8923133a 0x1cbc4cc419992aa 0x9f455587df0cc2 0x92c2f889970bfe) (w 0x14c0e241bd8bb2 0x454656816f074e 0x335c1ad83730222 0x1a4c0cc86c9037a)))) (q (q (q (w 0x2b644fe80a90d52 0x1e3c3a18193141e 0x267418389a10f16 0x25541dd83bd1246) (w 0x6f613e86ea8153 0x946170872f14c1 0x1b2412881bd0fbd 0x103c1b78a830e0e)) (q (w 0xee416789a10152 0x2f743ef40a992aa 0x19a44cd899905ca 0x26844be82510cca) (w 0x1bf430e8682837b 0x30343ef4251944a 0x198c4cc89970e5e 0x182c12442718cc2))) (q (q (w 0x45431887190fce 0x20c26c81c70d2e 0xa1c4c882cd0ad6 0x5740b6817302de) (w 0x283c56c8df50742 0xc1c46c896b0e86 0x9c46aa42ff933a 0x102c1b78a830dce)) (q (w 0x289457b82ff0f16 0x25544918c9f0e0e 0x13642b5899085ff 0xe8c34a815d02e6) (w 0x37ba212ca0f15b2 0x1c246f587df15ee 0x1b1c138899b04a2 0x1e2c2058a830d92)))))) (q (q (q (q (q (w 0x268417f86a9084a 0x26741838955004e 0x2002128c93d1246 0x1b743f488130492) (w 0x2a0c20786791752 0x255446c8995133e 0x922138c6630cc2 0x1d5c4cd86610cc6)) (q (w 0x98457b87151bde 0x66436486c70fbe 0x64c56c89fd0d26 0x23644ca878b0f1e) (w 0xef4491899d060e 0x66635489550776 0x9c44cd864b1bb1 0xeec491899d060e))) (q (q (w 0x1c1c354870912aa 0x30344cb42718772 0x2bdc6f7899b0cc6 0x9c436486c70fbe) (w 0x1c1c3848db70332 0x268449e82510772 0xe646c94199804e 0x9c0de819884e3)) (q (w 0xb6a0ccc0711162 0x1dac04289990cc2 0xabc3a88cad0c7e 0x265438483e70532) (w 0x1f7a16dc5d911b2 0x92217fc2710cb2 0x19843318ba90fd2 0x1a4c16d82ff1336)))) (q (q (q (w 0x45437486a90d92 0x2a0c1b983710222 0x10345cd81c506de 0x268446c89950816) (w 0x1e2c3c08805004e 0xe8c3c2874b141e 0x584491899d060e 0x24f44aa888f077e)) (q (w 0x109626885d685b7 0x1c4458819905b5 0x5840de888e8333 0x10343c58a0f0746) (w 0x6f64588955059e 0x245c14a83e30639 0x283c1d181731322 0x24f4541840b0f16))) (q (q (w 0xbf44aa80271342 0x266c5f386a08a13 0xf8c18e82ff01de 0x142435d8c0b0e0e) (w 0x94601389a104a2 0x283c3c58ded0815 0x223c16d81610746 0x268449e81bd04a2)) (q (w 0xbf44588955004e 0xcf438341bd8332 0x83456742518672 0xcf40d981b70e16) (w 0x2c07580e1048e 0x2b3a16dc323063e 0x6cc0db820d057a 0x330c00580eb01c2))))) (q (q (q (q (w 0x1c1c384869b0642 0xee41df888f05b6 0x268449e8199037a 0x2672070c955004e) (w 0x24f417e830700e2 0x2c6420340719246 0xdd44588da1059e 0x36b20ccc92310da)) (q (w 0x248c6d083750662 0x666458819910da 0x6f60b087fd1b51 0x22c46d086070151) (w 0x6641df888f10da 0x245c4d040a992aa 0x6641df888f0772 0x1c407080a912aa))) (q (q (w 0x1fe2054c93d004e 0x1aa434a84d916ba 0x200c4fc89910e0e 0x362c3bc87750e96) (w 0x6641dc80a9133a 0x3844368da106ea 0x9c4d08923127a 0x2a603888b112aa)) (q (w 0x38628284830f31 0x171c088811500aa 0x287c60b855b0b8a 0x1d2c6158a5313f2) (w 0x264c0b983a30f0a 0x2f8c2d489910892 0x23644ca896b0b3e 0x2bc20ccc5731162)))) (q (q (q (w 0x13c38642db82c2 0x2e6c0e28111022a 0x66c152871502c2 0xe8c3c287410e96) (w 0x1034205837306e2 0x248c46c899512d6 0x13e0b0857312aa 0x13a152c61b1a1d)) (q (w 0x248c0cc888f05b6 0x14c070404f9162 0x17142e38111022a 0x7141d38c170ab6) (w 0x283c5318a530386 0x5cc3c587930e86 0xe9c5338c1681c3 0x454386805300aa))) (q (q (w 0x5cc0e181c50222 0x171426e85548333 0x1d0c55187d90ab6 0x2a5c4ce81990e8a) (w 0xdcc38a823b0f3e 0x25ac1b78a8306ee 0x4f449188d9132a 0xb6e4aa81730892)) (q (w 0x266c10684cf1bed 0x1c5416a82d71092 0x25ac0e281990106 0xb3c0b988d9132a) (w 0xb5423684c28333 0x8ec5d487b50512 0x1e843d187550eca 0x171c02c85050906))))))))) (q (q (q (q (q (q (q (q (w 0xe9c60b855b0b8a 0x1d0c3bf8aa30fb2 0xb6c20781990e8a 0x11244c9817301c2) (w 0x167c5f185a91322 0xef41df83bb111e 0x23644ca896b009e 0x15cc45889551246)) (q (w 0xef42828ad0809f 0x120c2ad83530b8a 0x1f646d6837b081e 0x3841858aa30e3e) (w 0x2dbc3a287470e86 0x11244c9817313f2 0x167c5f185a91322 0x15cc46c899512d6))) (q (q (w 0xefc0de40e186ea 0x21b46d080e1111e 0x24f403880a9009e 0x255401389a11246) (w 0x25544588d6d1162 0x13e3548b12804f 0x1c1a038cbdd07cd 0xff401340a98d76)) (q (w 0x1e2c5078b20804f 0x6665e5868681c3 0x6f63f187231641 0x1baa013c3ef004d) (w 0x1aa465a42db8c2e 0xc7e0b68dd285ff 0x170a05ac1110169 0x9c48343218a9a)))) (q (q (q (w 0x1a4c0498696804f 0x1c743ab880f0492 0x177466e40938e2a 0xd4e5b98b228663) (w 0x8ec12486af0d25 0x1b04383437b8fce 0x11263258686880f 0x1742261cda11161)) (q (w 0x5cc62944dd8b26 0xfe401345098af2 0x29cc284450f920e 0xadc320450982e6) (w 0x196c3f94555855a 0x35222c2c6870d12 0x16162c286078992 0x1c12305c0790185))) (q (q (w 0xd92306c343067e 0x133c5914631880a 0x184c26786888cb7 0x1ae607f81b28d37) (w 0x1a1a373c65b17f1 0x187c21846fd9222 0x1ca610d85d08e17 0x241a3a0c2010ba1)) (q (w 0x1d466b688b107fa 0x262a1c1c3831a71 0x22123b5c9d70cd2 0x23ac187479f86ee) (w 0x279c2bc89ae8f6b 0x1fae0468bb28fbf 0x204c20586f10dbd 0xf3c1e98c7a8de3))))) (q (q (q (q (w 0x1c4c39e8174879f 0xf4e4f881c482eb 0x1cf620d841f0a55 0x35e11480d70f69) (w 0xdcc3dac2d5081d 0x46453f8bb48ff3 0x195632a86408ffb 0x203e55d82591571)) (q (w 0x1a7e34e869f19e9 0x212615d82b31a75 0x10d429f84bb1715 0x19a43308988886b) (w 0x21b623280488cc3 0x2c9442384bd10a5 0x236626f8b1a9163 0x1802475c16316d1))) (q (q (w 0x316c43149078c32 0x2cac433491195fe 0x43c42e491795fe 0x21d2491c5231b42) (w 0x36324c9c86b0cd2 0x1b245d64995801a 0x2bcc2bd8b669333 0xbc417b8820933f)) (q (w 0x23ae2bd88ea93af 0x2eca512c64b1371 0xddc41f4a6194f2 0x11e43204a7f90ae) (w 0x2aae17b8de89507 0x26aa567cd531185 0x2232568c89902c6 0x1b6a578c97f02d6)))) (q (q (q (w 0x2582579c5eb0bce 0x46449241498292 0x122c5884af79322 0x182a245c6f30dee) (w 0x301c6de460b85e2 0x24007801095ff 0xcf619e88208023 0x6c2588c3b9057d)) (q (w 0x4040d84b1980f6 0x3fc0a84b258b32 0x60c0bf88d69657 0x2da630a868896bb) (w 0x2eea08ec7350239 0x12dc5b447358f16 0x6040be88e296df 0x7cc0fd8834975b))) (q (q (w 0xc8625d83209777 0x2f2e1bb85410dc1 0x22725f3c51d02a5 0xddc4c6479f8f3e) (w 0x3c3e44bf99242 0x33da603c00d0012 0x1eea60bc3e507c6 0x30ee0068009001e)) (q (w 0x1a5a62dc1f31119 0x29b2654c30709be 0x29b647689c512ee 0x1f8215fc079057d) (w 0x15e44d44cad82f2 0xae40d84cb593b6 0x3bc3e84cdd87d2 0x1bda077c6a10d46)))))) (q (q (q (q (q (w 0x32ec1db4d49905e 0x35561cc8d769aa7 0x26526b6c1db1111 0x364e13e8d8d855a) (w 0x20d26d4c3df1ae9 0x37426dbc1db03ca 0x1cac4614dcb9042 0x36dc65888368e57)) (q (w 0x36de0ed8b9a9963 0x224a3c3c7870d0d 0x76c4cf4dcd83ae 0x79c0f08866933f) (w 0x79c0fc885c9b9f 0x3c6bb8dca9ba7 0x7840ed885a9b97 0x21740f6887e9bb3))) (q (q (w 0x15444c641ed9bb2 0x15444194dd990d6 0x171c6ec84bf10ae 0x15444f34ddf8b8a) (w 0x161c4c74ded90fa 0x7dc42e4def911a 0x7844194df383ca 0x21ca6f9cdf3106e)) (q (w 0x2d9c4fc4df58a86 0xbb420c4b678af2 0x2d9c4bf4df78426 0x208454f4b679276) (w 0x36a61238da89bf3 0x27e26b3c64b1acd 0x2d9a6fdcc1314f2 0x37da5b3c98f1bb2)))) (q (q (q (w 0x5cc4d84df787ba 0x126c2d74dfd929e 0x340048d789bff 0x2c0e1ef8b029af3) (w 0x1b42688cd11127d 0x58c49f4d6f9ade 0x2e6c4fc88909c03 0x11cc3b883ac9c07)) (q (w 0x150c4cd4e05885e 0x150c49e4e0790ee 0xaf42524e0990ca 0x9601280ae857b) (w 0x305a057c34d1245 0xbd46d443d787ae 0x248e1238d74894b 0x321a51ec5e91479))) (q (q (w 0x10b41524c178bd2 0x321e1068dc8854b 0x1612065c1db0195 0x76c475458585e2) (w 0x35d61f28dea91d7 0x34aa6d4c4051c09 0xac44ca4d2b885a 0x381615083a09bd7)) (q (w 0x221a705c16b113d 0x20d2706c93f0afe 0x15cc3944e0f83ba 0x2e7e5cf885c9c23) (w 0x384e46181d5113d 0x385645e81d51131 0x383e5cf81d51c1d 0x385e44a816b134d))))) (q (q (q (q (w 0x24f649e85411281 0x27b44e6866b1311 0x265c2a38872939b 0x276c33389d293db) (w 0x26d433589809c33 0x3876335898e9c37 0x387e046866b109d 0x32c44258dcd1169)) (q (w 0x26fc2a089a09963 0x251c33389449343 0x385670a88769b9b 0x269a710c1d51125) (w 0x31546204e238af2 0x38965078a630746 0x23da713c4f50acd 0x2d5c26348f7878a))) (q (q (w 0x2d5e1028430898f 0x333a714c13f0861 0x35a2715c53716b6 0x19a44c24d698afe) (w 0x387670e89d29c5b 0x2c0c6bb88210d45 0x21fc0f488369607 0x25120f4ce0f173e)) (q (w 0x26e25cfc9490cc6 0x383e4ef899b0a82 0x34f2717c93d1299 0x5ac2bd8d2f14ca) (w 0x31446cc88b294cb 0x277c33189d09c63 0x38d61178d6a9c67 0x38de6e78dd31155)))) (q (q (q (w 0x21920fbc1f71085 0xea71cc93703f2 0x8346e34e3b87f2 0x13642b981a49b8f) (w 0x219a0d2c5710ada 0x35b445541f783ee 0x35b6021800c8ae3 0x1a926dfc2931b7d)) (q (w 0x8340d74e3d89da 0x1e544fe8b869c7f 0x31325c3c7e30fba 0x2e1c2e4867b0cee) (w 0x7cc0f3887e970f 0x79c45745718ae2 0x167c2b54c4d92a6 0x25740f388b89c83))) (q (q (w 0x234c0f387889c87 0x391e02280be9c8b 0x1ed2724c59f1139 0x220421847b586fe) (w 0x2c3c15789229103 0x2c3c5c84d679ace 0x8cc11782410462 0x39361c08b4e9c97)) (q (w 0x3752727c64f1971 0x19ac49d4dd58e02 0xb3c3d74e51928a 0x272e71689ca9ca7) (w 0x272c333866b130d 0x38b61fe803a9397 0x1a9a72ac33f07cd 0x20ca72bc0eb01da))))))) (q (q (q (q (q (q (w 0x33ea72cc1fb03f2 0x336c51d4e5b83ce 0x2d7c2d74e5d9102 0x22240f888429cbf) (w 0xf0428441f19776 0xf9c3834bbb8efe 0x77c4354e61965e 0x38f63608e3c9cc7)) (q (w 0x1a9a732c4ed0a65 0x159a18cc31909f2 0x13ac54d4e6788ea 0x39ae28c81529cd3) (w 0x2dea736ca5d09ad 0x11e42b34e679cce 0xfbc01d4e6f96f6 0x39ce56b8b209ce3))) (q (q (w 0x9bc22180330c05 0x2c8456b86968067 0x14e6082853895af 0x972057c0af0985) (w 0x119c56482c50052 0xa630986890c02 0x2d7c60c8bef0ee1 0x52c54b8d1a8987)) (q (w 0x125c2b64ac98422 0x10bc2788b7a892f 0x4be0978bc89ceb 0x20f271ac23f1c69) (w 0x39e61e68e778d56 0x38d273dc43f0a61 0x333c4f44e358466 0x2d945aa86a2999f)))) (q (q (q (w 0x19944a44b558dd2 0x174273fc93b1cfb 0x13b454d4e81840e 0x1baa742cc471d07) (w 0x2fcc30886cb0736 0x31e42e84e879806 0x3a2e59985d09d13 0x39d2746c45b0a5d)) (q (w 0xd040814e8f9666 0x1372081c15302b2 0x19a44a344dd840e 0x2472749c93b1d23) (w 0x382c4d84917922e 0x11ee24a847a9c17 0x3a564af866912a5 0x3a5e330866513a9))) (q (q (w 0x3a66018802d0a6d 0x20d60f181d91069 0x216274dc1730ab5 0x1f3474d4e9d811a) (w 0x184c4e54e9f93f2 0x3a7a750cb8318f2 0x3a82751c10509b2 0x37fa750c5a316b2)) (q (w 0x13645624dff9a56 0x15cc5b38e9f18b2 0x30c445a4b6792fe 0x249c4db88711b3e) (w 0x21440b9877c9863 0x1f8c3a686691176 0x26a26cfcc311bbe 0x367e6cf8ddf8cd2))))) (q (q (q (q (w 0x37cc4388da31169 0x313662689809b47 0x37ce4db81e712bd 0x3a9645981e712ad) (w 0x1d9a753cdf31175 0x2242236c46d18a2 0x22aa3b3c8b303b2 0x3aa6444886703aa)) (q (w 0x16da755c1df10b5 0x69c2ee84a116be 0x1e2c3548e249d5b 0x3abe1e28189107a) (w 0x992758ce3b17f1 0x1bac3548611157e 0x3abc1b78eb10dd2 0x39c44a9426583b2))) (q (q (w 0x22bc4468af104ca 0x3aba132c98f12fe 0x276449681d906ee 0xfe433488bb112e) (w 0x31644e54abf98a2 0xec55f8e8516b2 0x38b42b98d1b04ca 0x346c1328ddf1d2a)) (q (w 0x2afe73885731c5a 0xbac5c1825f0599 0x21641fc853709a2 0xa1c01d8083020a) (w 0x11b450f8d910efa 0x227c4618abd03b2 0x276c69e87d30e9a 0x39c44b3425f8ae6)))) (q (q (q (w 0x26c4705825f08db 0x38b42b98265157e 0xe141ff425f9a36 0x105416186e91aee) (w 0x1a1c30e8699055a 0x1c845a1863d0c82 0x16dc2e58bc1092a 0x3ab454d85151a2a)) (q (w 0x38b41cf8d1b04be 0x36b408589f284bf 0x99471d892084cb 0x296c0e9821110d6) (w 0x254c63c81730782 0xab64c7897f115e 0x24440c48e1f07a5 0x1afc1cd438582e6))) (q (q (w 0xa9437286eb05ca 0x31e42e083850c36 0x203c1fc8211042a 0x19ac4ae42a583a6) (w 0x296c2e082a5070b 0x19ac4d342a598f2 0x31e42e082a5082b 0x27ce5398c52854b)) (q (w 0x274a152c2a50075 0xab415289d38cd6 0x38b47508c790b82 0x31e452d821704be) (w 0x1afc601425f84be 0x21c40fa884a854b 0x48c66142ad9cb2 0x29ce29785330bea)))))) (q (q (q (q (q (w 0x4146188d9f16cd 0xe7c2b9853314e6 0x97c6ff8c591c5a 0x1e54729868694e7) (w 0x3a6c2d787d30942 0x15cc53984d90a2a 0x29ce12f8dff1706 0x2afe4d4866912fd)) (q (w 0x203c4e58e9514e6 0x38b401d8a2107f2 0x1e340c44a7384be 0x26045fc8bbb15e3) (w 0x126c28a85ae96cf 0x1aa432286870d4a 0x1bdc37c82eb05fa 0x1c8c412803b0746))) (q (q (w 0x5cc69e87d314c6 0x33fa618c5731be6 0x16163088c470b0a 0x2bc2623cea51345) (w 0x24b44ec8bbb06ee 0xfe45b38669136e 0x30c46264af18076 0x3a541e0880f15e2)) (q (w 0xec1758585157e 0x38b412f8a731396 0x17742508e5e94e7 0x1e1c3ed4af1834e) (w 0x12fc62f85c7059e 0xf0445a88af106e 0x146c3918c108f0f 0x1be42d7882f0a2a)))) (q (q (q (w 0x2d9e2b986450942 0x1e2c3c68a0f13e5 0x2d9c34382cf0f5e 0x15cc6ff878702e6) (w 0x145454d47878782 0x12fc3bb877c93e7 0x20ee24d883a9823 0x2eec5b387db0331)) (q (w 0x6660b985730782 0x6621c2c38512a5 0x6660f3878705d6 0x6643c3c41512fd) (w 0x2ae470d803b070a 0x97c7168a7315e2 0x5cc6118e9a8333 0x2d9e3348df294e7))) (q (q (w 0x12845a14bbb989a 0x39c40cc4c238936 0x263c33489da8333 0x30c457889d29863) (w 0x6660cc898f04be 0x97e3308e97130d 0x136439246618332 0x19145af8c190ee2)) (q (w 0x15cc4e681a70bba 0x274e4a983c10e4b 0x258262cc4cd0ba9 0x274c39286650782) (w 0x2732392c6610332 0x90c04349d395e2 0x130c05883ef1c56 0x168c0d385dd0cbe))))) (q (q (q (q (w 0x273475682170b4e 0x1c94330819907da 0x21e0cc866113a6 0x130e4d5866512fd) (w 0x1f82043c0870332 0x31e457845a7812a 0x21c330890f1d5a 0x2042043c199139a)) (q (w 0x284037466181ce 0x14263bf85088143 0x12e24d84a30095 0x1c9637285f50d41) (w 0x3a6460749d38a5e 0x2784332898e981f 0x21e0cc808718bf 0x3aaa0ccc66513c1))) (q (q (w 0x2d0c4e64d1583b2 0x180414780289a7b 0x367e309843d1b23 0x29bc2d08b591396) (w 0x3a7c4574ddf810e 0x13345ec4dff92fe 0x22bc0f1884697b3 0x377c12f4e0b92a6)) (q (w 0x336c7518ac49bbf 0x394e21f8a1a9c57 0x283c53188b70749 0x38ec5fc840b0f16) (w 0x22344c38c4d077e 0x389245bcc5112a6 0x2ab43c585b10a36 0x21441bb82eb0816)))) (q (q (q (w 0xfe41df8c11125a 0x26dc44b89d91be6 0x3a5440786690076 0x2afc2b98c51116e) (w 0x22de7168ddf010e 0x256444981d91169 0x22dc12f4c118ae2 0x39666cf8be2916f)) (q (w 0x14cc66180e70d4d 0x4145168be29cbf 0x1f4c3a68bbb0386 0x39640b984d91d36) (w 0x15cc4e5880f1c52 0x16ac2d68e2d1bbe 0x97c55f8087116e 0x260433489b6916f))) (q (q (w 0x29de53b81c29777 0x54a6efc2eb0d35 0x333272cc0fb0246 0xa341fe843107f6) (w 0x69c2ee81330942 0x14dc0828e9e8267 0x964714843d09b2 0x244c715880e999b)) (q (w 0x10c466689cd0862 0x21c2b985a50b42 0x199451281a69c53 0x21c71489811c36) (w 0x10c2512ce2d116e 0x1774250828d199a 0x33360438573034e 0x1774250828d0b61)))))))) (q (q (q (q (q (q (q (w 0x19944dc428d834e 0x38ae4c085c11c53 0x414492837714ed 0x2c429b824b051e) (w 0x10544d785dd087a 0x16a471688b31b32 0x25fc4ab89a314de 0x105645b8087144a)) (q (w 0x34f2512c42b174d 0x14542d8849b0942 0x21c1468a251536 0x2e9e20a85bb116e) (w 0x1f8c0828bed1249 0xbf429b824b051e 0x1a8c21e80b11a5e 0x1bec4bf8be31356))) (q (q (w 0x69c2ee8ccd0c96 0x35da147c0870ae6 0xb941968c3507c6 0x192c1428beb1c9e) (w 0x1c525f6c9cd0076 0x2fb45f14ccd86fa 0x38b414780870b5a 0xa3e45b8415174e)) (q (w 0x2a6c61185150b61 0x296c512441594de 0x105632581a7082a 0x29bc230845b1405) (w 0x10544e6828d0baa 0xa3c0e988b7010e 0x2f8c7158e1a882b 0x22dc04384150b52)))) (q (q (q (w 0x56c15681f6974f 0x35dc13c827b05ee 0xcb41f181ad07ca 0x30d4218828517d6) (w 0x16b42dd81d30c96 0x11469c41ad8b56 0x280c13b8d011042 0x1bec3518a211c6e)) (q (w 0x4cc21e86030ca6 0x16ec0e981a70bba 0x7de04b8e448267 0x6b45f181331399) (w 0x22dc1478ba7082a 0x30442054133810e 0xec712878b07fa 0x2564449816b077e))) (q (q (w 0x2d520d6c6bb1346 0x175456486a306c2 0x185c2308cdb0bbe 0x1aec3728a9714de) (w 0xcfc094839a84f7 0x38f42fa8cd10a6e 0x2a5c1fd87d1153e 0x4bc35d8b650dca)) (q (w 0xfec3e886a2851f 0x1aec097828f0bbe 0x28411f412f952e 0xe6c3fa83f90096) (w 0x22f2025c4a30446 0x3a7c43f88bb14ca 0x22cc6cc830a8143 0x37fc06388b10142))))) (q (q (q (q (w 0x14dc082814d0296 0xe2c3e88a9f0bea 0xf9c1598a330096 0x334424d84a3067e) (w 0x136427c85150b62 0x11ec5b2861113a6 0x1b9454b836f035a 0x4bc0c885730d76)) (q (w 0xe7c043813304f6 0x13e471d87d08097 0x12c2ef8a9b0d46 0x9ec51286bb152e) (w 0x30441cf80870266 0x4cc13d839f025e 0x13e4408404b810e 0x336c2ef8ac50d46))) (q (q (w 0xe7c0258be30c2e 0x4cc35d86e5152e 0x1aec1ae404b810e 0x1f4c1df8c648143) (w 0x3a7c2ad887f1156 0x31845cd412f98a2 0x224445981ad877e 0x74c0e6812f12ae)) (q (w 0x118466d85d5020a 0x1aec372857314de 0xf9a097ca9706de 0x33445f7833f15aa) (w 0x1aec1cf812f144a 0x4be28a84d9152e 0x4bc5f1861b1399 0x2a5c02580a1158a)))) (q (q (q (w 0x21c09986bb0dca 0x87c62c404b9ce2 0xcb41428430810f 0x31441d140a18c96) (w 0x4ce62d8952825f 0x88e512828d1845 0x103a13dca1912c1 0x31542ad428f9222)) (q (w 0x1f8c3918c51025e 0x3892097c7d914c6 0xfd43f742ad82d6 0x12c68d85b31d26) (w 0x21740f5887e865b 0x23121b0cea91a2a 0xcb475689cd1846 0x7644b3438b9a36))) (q (q (w 0xb0c3f743fb913e 0x2a6c5f786411076 0x3ab44f985b70942 0x10562d98d1b065a) (w 0x128420a8a130c45 0x2a6c4f98bef0b6e 0x346c1c5832d1d5a 0xe2e0258e92865b)) (q (w 0x33da20ac03b07ea 0x241a23dc2f105ee 0x96c30144a384a6 0x367c72845b38886) (w 0x16de2d18b5918f2 0xcb42db8af11ca1 0x24ec73e804b082a 0xcb601d83f50096)))))) (q (q (q (q (q (w 0x29da20ac1e30ef9 0x2c429b824b020a 0x21022dbc5dd087a 0xbac0828a47011a) (w 0x2fac72e83b9059e 0x22a449d8b590142 0x7642db8e7f07fa 0x24fc1fe88a902c6)) (q (w 0x246c01d894d06ee 0x1cd22dbc937110e 0x292415e80c10e86 0x345c6d88e9902c6) (w 0xe6c09c82211152 0x2b2443281cd082e 0x2b142ea84f903a6 0xdbc66d846508c2))) (q (q (w 0x243c54b86210dca 0x24fc49b85b70d76 0x29bc2d085a51236 0x24ec74885a9110e) (w 0x306738804b065a 0xcb449d82231cf9 0x27cc2d841398096 0xcb4512828d0272)) (q (w 0xf5a09cc38b0182 0x2845f583ff05ca 0x16ac716893b1cfa 0x4e419685ad17c6) (w 0x286738804b0716 0xacc3c981cb0891 0x18341dc83e70816 0x188c1b7864b1a2e)))) (q (q (q (w 0x289444381f3152e 0x24dc35d89410ae6 0x1b9430d8e7c8273 0xcc435d813917c6) (w 0x1aec51286228273 0xe3c58141cb85ea 0x72c5f18621152e 0x28435d83310272)) (q (w 0x12c49d80c10716 0x1752025ccf3065a 0x2b0a050c4cd0412 0x23f2060c08d05b2) (w 0x7bc41b413987ea 0x4cc4c041cb90fe 0x26f40f388c08267 0x249c0f388a68413))) (q (q (w 0x192c6928b428447 0xaf66bb8df8851b 0x72a025ce3b0095 0x175426881cb906a) (w 0x27cc6a7432d83a6 0x26321c5c04b1536 0x19a44ec438f9652 0x2c143ff43d7931a)) (q (w 0x31fc63c44179ad2 0xe8c5828b928b6f 0x12c42548baa8c43 0x71425685c68c47) (w 0x1f4c531874d0fb2 0xb32311c6230aba 0xd6416780830496 0x1d343bd840f038e))))) (q (q (q (q (w 0x2ccc1c547358f2a 0x1fbe1f789148717 0x2bc45347f592c6 0xba401d40af9b42) (w 0x2086170803a9023 0x14aa41ac2c30075 0x186c537483b94f2 0x22ba458c6bb0dca)) (q (w 0x22de4be892119e2 0x2316262867d1869 0x3652483ca671881 0x9a487c1c313f2) (w 0xb3401d497d87da 0x284e1fe88be93a7 0x157a50cc0770361 0xff448a4427884e))) (q (q (w 0x16542db4a65917e 0x299e1a1839a8b6f 0x2a7e50f89f10311 0xf4e0b083d31995) (w 0x1bac374861b15b9 0x10c436587a89593 0x12e42bb85c68f53 0x2bc624984d295bb)) (q (w 0x2152581c1610389 0x3643cc4b0585d6 0x3343cc40d98a0e 0xaec0da45078a22) (w 0x18541c4805e8a23 0x1b1c601405f84aa 0xedc15b8b888713 0x1e663278d3a856f)))) (q (q (q (w 0x41c0a080cd0385 0x41e30380be819b 0x41a594c1e714c9 0x391a083c1450202) (w 0x2d562d58be30c0e 0x1742594cb290fe9 0x7645324ba78b52 0x2ca44dd8c871136)) (q (w 0x2992594c7ef12c6 0x258c594885503c6 0x77c5094a658fde 0x1fbc4b18a6510f2) (w 0x5e40d847ef922a 0x4845b5496380ee 0x124c23e41218a8e 0x29960ee88669427))) (q (q (w 0x1ff2594c83b0391 0x244a5d5c30702c2 0xcfc383470b8e16 0x2fbe36486e917db) (w 0x3352602cc050a55 0x3cc4604c239ce6 0x3156172803a81e7 0x11f23e6c7cd0abd)) (q (w 0xc1c4a44c59892a 0x2f4e5e986ea98b7 0x2472632c2eb0075 0xe92668c867021e) (w 0x245a154c2a90542 0x15cc2ac49119222 0x34062d2836c922f 0x174254ec3071539))))))) (q (q (q (q (q (w 0x29ba68ac5a9042a 0x34be3948d1b97b2 0xea69ece3b1239 0x16a43a04a419482) (w 0xeae52d83aa8e83 0x2ee26a7c00b08f9 0x172c23f4d959042 0x2ff223fc59314de)) (q (w 0x192c3184d9f8c22 0x164632c85908c63 0x2aa45f9808b0bc5 0x1f3450f4da18c3a) (w 0xb8448247cd82e6 0x36846c786591a76 0x1a1a6d8cc030d92 0x137c2ad4df99042))) (q (q (w 0x389654287069bff 0xd1412084f30a41 0x250441188928483 0x243c49f4e2b92b2) (w 0x34b4376490f9c06 0x199c4db4d2d8c3a 0x391e3258d249c07 0x30d631e84931869)) (q (w 0x1b94381861b1509 0x272c69389049cbb 0x12dc09785c69ce7 0x32ac09983fd1276) (w 0xc444bf898107aa 0xee42b988b11aee 0x302c306861b1cba 0x2a5c55486bb1a2e)))) (q (q (q (w 0x272c32585e10116 0x1bb2045cdb1120a 0x363c318860d0c36 0x18f45898d2d18b2) (w 0xb94689412f8c96 0x4bc3648d8f0c3a 0x22c7398b0f0526 0x22e6d889cb120a)) (q (w 0x992097c5730b8d 0x116c2fe413383be 0x2fe44a9426597fa 0x151c08685268ddb) (w 0x11c43d58288920b 0x157c14e8059090a 0x30ac1d383a31d36 0x1a5c40488070e46))) (q (q (w 0x17744e6405982e6 0x15fc629429d84be 0x12160ec888c88e3 0x3123d5c1631491) (w 0x25f2524c09b007e 0x1d463a8895507d6 0x17124aaca5b1d11 0xb40a9497d8af2)) (q (w 0x31c06281a117f3 0x13240634bfd807e 0x3ec0d84c5380f6 0x36c601a84669a5b) (w 0x1baa013ccf3004d 0x171a533c6e514ce 0x184c68744c18982 0x320a72eca6f0b42))))) (w 0x8444aa4c8384da 0x1a741da856a9ce7 0x158c07684fc876b 0x5638a2a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(16,846849518089030855946956030024),(18,114910240563337),(19,14362787926),(20,8892371089404626256054),(23,127008760782983),(25,127008761372807),(29,174),(30,53199119357155448965939336),(32,7416311777694326096007),(35,8966104026352293486731),(37,133605495619799),(39,1139543212648267893),(44,2332739577330310856690096788619295),(47,72846303851798961763590289),(52,1094495120404078731),(54,810742502202212376),(56,5132046387855317505098096957554844),(57,1589806406616678432),(62,134706416558269),(67,123708548587665),(69,1139547611097202766),(73,4125806661722910743014263376384913609589063714),(80,123708548309137),(81,9335146994218279608473),(84,1139547611231649980),(87,963870386419859479),(88,127008761258150),(90,117570471175457090184601610),(92,10588994098295986184221),(93,1121523315976626377),(96,279798327561762279809043578897),(101,2535548817783202240660741470543901),(102,708186330525489717430808944659),(107,282270278373146871828672757766),(108,16617236416925606785221221818539524102),(109,916177787583101432530488442964),(111,8117414157133615882380),(112,11843327642267988451354),(119,9003105606937009922230),(121,9335137963375833579550),(122,1139544862318485692),(123,10884029392041627942946),(129,64078972100324597892792456),(131,4888456902748607697545472590856332),(132,5050916748228279694518374927663136),(141,1089990971021205705),(142,118477903405421912725274630),(144,4888575734109611359928573638164505),(147,716156463526002742),(150,7932924197298468274200),(151,1585388571379499040),(153,2398346975798534291481),(156,12550848566),(159,127008023134409),(164,76473228997194221915807808),(179,1121528814205796553),(186,1825580289944514897476308764278790),(196,11806479192865622130720),(200,981886983952629915),(201,3383607),(204,138554572243023),(206,37782916796576829731733536),(210,542278793642921171429886263318),(211,8966180598543021744346),(214,19647221536757595215470614),(222,13023919262985399754778),(229,711654512695713825),(231,6678437513345541177480),(244,711654513233231905),(246,711654513232846881),(248,864776900026572833),(251,3894655970672827581642032573849633),(254,2454431560583041301546289728946210),(257,76171477315286115515252910),(258,127008023060630),(260,9150593953745940783137),(273,8264961087019841667105),(274,792729752825061391),(278,91819019944070),(279,94018043199622),(280,98416089710726),(281,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,604181238171977653676791644294),(292,194620672491619),(295,837769598330101899),(296,139102986346675),(300,1094503917570736158),(302,819750800968704134),(303,1966314),(306,1044962122311319761),(311,127008022642823),(312,136905372278937),(317,8855301932278463569979),(322,9335137998014275797193),(324,1342130966025822218),(326,76473708761182573486997692),(327,96723215973969593341706272),(328,9335137965575863779358),(330,1094495670428213395),(331,837765199746654346),(334,16309420259),(338,1121529914053157045),(340,1414190210337841178),(342,1022612225890252600466699935773),(346,56826044448500371395133588),(347,1121528813870252205),(350,9335174031206992150696),(351,71333560125763489681875089),(365,136904701452472),(378,139104932995265),(383,13651694059682269716535),(389,29319845686869884500394006),(390,11289920813158069854226),(391,11289920815357093109778),(392,9335151509361906786461),(393,9150422813659485626426),(395,9150548930945954291766),(396,1094498968694874259),(398,837769598330101906),(399,117570471193471488694116358),(400,12987052816778924777545),(401,1089973376620322962),(403,282280554205729115229634494482),(406,8892344040316050350113),(407,212523165492200682788326650029407069528578917757329434),(408,9335174031210683621558),(410,517249969341432039186687935647780430217282),(413,1441249191900184608),(414,134702188298408),(425,1085497268072161446),(430,9187577560622870356153),(432,864778000343957537),(433,16712007737),(434,9335174027361318961352),(437,1117024664621293736),(438,9335169527061703000269),(445,549957784193497929607120731413282958934050),(449,6752323570481717518472),(450,15436611648),(451,869296444452053046),(452,1139547611097522389),(453,1035951624186159304),(455,1135043461780512846),(458,963853886832238615),(469,139104395993248),(470,8929215044004330766538),(471,8929282601297611768013),(472,132506252443860),(474,9039999091788108751027),(475,1121528814205984976),(484,931039717331005828323848421448),(487,6973711533059362496566),(489,160950038533970314825782403086),(491,16644915320),(509,9298023790048297885727),(514,1085496717980950733),(515,1139544311153205436),(521,14429634643),(522,10551893430268634284049),(523,37783396492986988307562525),(529,9298244509318174605513),(530,1085491220019675281),(531,12766115222959639707671),(532,14794739153262386675778),(538,3579060206902842753046),(541,12027736546106405347334),(548,1139543212648169648),(556,8892398125847945208020),(559,1121524415823773900),(565,14430126103),(566,16912449600),(567,2028466290842674116885172300431366),(568,1032515441575152628214060523546),(571,73148646153823890047664332),(573,8892168412026620747834),(575,76473487400253688637005985),(576,1135044011537342665),(578,702604427185627167),(581,517249969260297448407461202620828797698114),(582,139104933011625),(587,1067474072664383642),(593,1121523314097250473),(594,1139543762806513837),(595,9335137998015349522633),(608,12987016787981905428497),(609,16107913306),(611,8302003221998886633617),(621,8560329705972183711912),(622,1139534415481004185),(624,132506252378272),(626,7505328435577908255056601729613842),(627,282280555275775397087943393298),(628,12470512453668838203410),(631,118211795427475),(639,121510733349021),(643,16617236399593237087901235419493253126),(644,1032515439619671655611281924127),(647,14362820694),(648,71636972158769917806723212),(666,9187523510829667803318),(668,1040449725516537879),(670,122408203798455938494070850),(682,129206173704365),(689,121510397894811),(695,8117553797862142460051),(696,864778000343506977),(706,623997044398305785206686482577),(710,262473513392650549699564290058),(712,1139543211641249949),(723,70728027169676516144496746),(729,1040455773166362759),(730,133605361377430),(731,8929264586899236511901),(734,76171477315286115515269330),(735,123709823656093),(736,8966203116541158547657),(749,1090000867430719627),(751,15705358563),(752,16242229475),(753,16242262243),(764,1134986279256858705),(771,132505379938449),(772,193138594659002634868287946758),(773,72845455256526777952116878),(774,139104060121269),(775,13282160193960348811304),(784,309521584070553912365539541018),(785,29319845736435318991872026),(786,623996742093032377856596467912),(791,7708172341677700124820318760296474),(792,76473745654670720637821128),(804,13429734148749316948012),(810,1058458625931321514),(813,1085497268072161425),(816,102266997989527),(822,1819515829223211086),(837,8892393620597372199057),(845,1085494517279621265),(847,1121529912039489715),(854,13872496542212319518776),(858,13724918087124272185396),(859,2515308503280075497729613917339700),(860,66497856869815823421882521),(870,1139545409590984885),(871,9150688575525389566132),(873,1135041812513841332),(881,1008905284121591904),(883,76473450484245341574242449),(886,1116998272918601785),(888,8357145076113027251948350610014240),(894,8892389106002628772016),(895,1121528813870399654),(901,76473450479738445022986409),(902,14351864145614343323654),(903,13651153631026661179442),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,3449143),(912,8892389116998885998797),(913,3547451),(914,9187577560622601748679),(916,123709823328401),(917,9298167906338033598497),(918,3481873),(919,1139539913106366621),(922,8782716688776668839248514517295126),(924,3514649),(925,3547417),(926,188022327369750),(927,3416349),(928,139103321710749),(929,3383583),(933,3514655),(934,3547423),(935,14499591230488700059682),(936,14362001441),(937,14794739135668052885538),(938,14499591248083033849922),(939,3187043),(940,990912324880752787),(941,3186983),(942,123709018071193),(944,3187015),(947,8043492070646436339745),(948,277328793864097631546246447120),(949,16242262130),(950,3186995),(952,9298240006267967611082),(953,36574286156372784414244886),(955,1292586425543950368),(957,3547447),(958,10551893412126692425745),(959,3416379),(963,15436824666),(964,711649014735487006),(970,3547457),(971,940931153109499728499986358304),(972,9187564045425672847533),(973,14647165200672710262850),(974,9298280542513911357651),(975,9150404801458388541468),(976,14942313105852063088706),(977,15052993570294320398402),(978,1035926881885814886),(980,616568195199713748898828058738),(981,10551947467966604615705),(982,3383631),(983,11806479192865622065184),(984,3481935),(985,1044962121573015718),(986,11806461178465904492561),(987,3187027),(989,1080944184179867760),(991,3383639),(993,3449175),(994,3514711),(996,702641815480746012),(997,2842945),(998,27506087995559712257204238),(1000,837771247731761298),(1003,1116991675178483832),(1007,9298276025712023183453),(1008,1053922586415644778),(1010,3579064710499651502097),(1013,86441406191729420733243409),(1015,16241279009),(1017,1121528814004502732),(1018,16241279040),(1020,11806208971389213605905),(1021,1117015867252736089),(1022,26296202859679909463449626),(1023,11585118278274758623261),(1024,1860050425496748082),(1025,3416435),(1026,3449203),(1031,16308748318),(1032,16174817457),(1034,708168201471382084932696539167),(1035,1080959577744744497),(1036,1135044011537268957),(1037,9298280542513911357661),(1040,16174686381),(1041,11806208973589243494429),(1043,1139539913106604205),(1044,9003105606939157643476),(1048,136355885326525),(1050,1450155),(1053,1292580927314640918),(1054,37783211921949166198521888),(1060,1121528813870096557),(1071,684627416971264024),(1078,1049431081818857606),(1088,76473708761179823500034248),(1089,1139539913509396685),(1105,4612208486017445355549),(1106,963853889651286094),(1112,9335174031211086225629),(1115,529893348768457662137108791310),(1122,72846451650959024357851345),(1123,297140974714950986839901093940),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1131,80273610948686),(1132,104576695600647841765384221),(1133,14315123807345938333762),(1135,707150362641645626),(1137,1008886590141939808),(1139,1094504467595583690),(1141,3579078226246335963158),(1143,11585118263981107462170),(1145,1121530463943147701),(1147,11585118260681968443421),(1149,1135006073687965820),(1151,601707171482019217629267410998),(1154,12618117929806504124441),(1155,11621863147636018077725),(1156,1139544862318100653),(1157,9335174031210750632136),(1158,5829855740962542395422),(1159,86446239720617418101612566),(1160,1116998272919207993),(1161,9335137998015416770772),(1163,1558366973212639306),(1164,5050916748228279694518374927654944),(1169,9335169527061702738093),(1182,8265105217604838694970),(1194,132506251952285),(1201,66496823753066854013345931),(1214,12987070831177367224352),(1225,15704719384),(1226,98967590625448),(1228,139104932503705),(1231,29319808829440772280672285),(1232,9298167937122211668057),(1253,1917158),(1254,1966310),(1257,96768433111182),(1259,1085466478256726161),(1268,133605361377478),(1269,131956496572573),(1270,8486466127797655748697),(1271,16108011694),(1272,2629919),(1273,1035949424760234184),(1274,11437373169657520209951),(1275,9150666047626010296409),(1276,10551947470165694996502),(1277,1292568830941724704),(1278,3449209),(1279,3088705),(1280,1445790178681356344),(1281,1094503917638443206),(1282,3088737),(1283,36574286124865180886564896),(1284,12986944725439260139551),(1285,2892063),(1286,36574286084320138514333728),(1287,3383611),(1288,74962367014719950362837190),(1289,119860794843274),(1290,86441553801713007995387935),(1291,708131022280062442320593084447),(1292,66496823744058005491163275),(1293,118210788794503),(1294,16108011627),(1295,10551947470165694996494),(1296,1008911880251637793),(1297,131955691233424),(1298,1008927827197239452),(1299,11437526296992653131814),(1300,11806479192865622130736),(1301,1135043461982617785),(1302,118211527385238),(1303,10551974489564368805902),(1304,11584848044704326213661),(1305,139104596893867),(1306,2629947),(1307,309514328670813196232205615135),(1308,8154325639884241059904),(1309,1139543212648366288),(1310,277331515939597768003812868140),(1311,2028478672963555933725056765018140),(1312,127558852821175),(1313,1139547611231568050),(1314,1139543212648317130),(1315,19647258394216945615552526),(1316,62870636662092568835793031),(1317,136905574195401),(1318,1581086),(1319,37783212025555599678210098),(1320,13688047119174080364604),(1321,3514721),(1322,2892097),(1323,1445708812874547232),(1324,1139544860908806325),(1325,132506252288160),(1326,1135044011537080521),(1327,309521584070549411513952895005),(1328,12654858277971051143182),(1329,3383643),(1330,7084234306634415071249),(1331,9187523489386238115992),(1332,2580767),(1333,1134987379708313724),(1334,594245071879327059109264850984),(1335,139103322218696),(1336,2629943),(1337,27808651527886044909617183),(1338,12654984380961251581974),(1339,16926990787607296603275286),(1340,2810143),(1341,26599578080272879938953242),(1342,3088727),(1343,9150404794861318774800),(1344,7896026205551691227270),(1345,1062978719373934731),(1346,139103053766856),(1347,9150593984536427307062),(1348,2892119),(1349,3416445),(1350,9187347831406638301320),(1351,9150593972441799458873),(1352,16107421726),(1353,12885827648),(1354,16107700288),(1355,139104933011640),(1356,29319845722916825407553568),(1357,126458267320520),(1358,34758831188952601950732314),(1359,309512515282083774287235506190),(1360,1094504467595583658),(1361,3416411),(1362,2842967),(1363,130306826453197),(1364,139104933011688),(1365,9335137998015349203089),(1366,1139543210634641553),(1367,1085494517078286505),(1368,986403230916870298),(1369,1085496717511073962),(1370,121508719665298),(1371,26599578080260235488075790),(1372,15436333086),(1373,15704768542),(1374,1134992872366907451),(1375,15705260122),(1376,9298212941231439749181),(1377,19647110820264355939139598),(1378,128108541436114),(1379,15436791894),(1380,1121528812528042168),(1381,9150670557827942449320),(1382,8486340030308973068315),(1383,9298140884736309698590),(1384,8855419025868774957083),(1385,8892371089404626256008),(1386,129206173802669),(1387,284755830743754298146871984154),(1388,3383667),(1389,1445719259778662450),(1390,12986944727088460570656),(1391,1116998273120780461),(1392,7084382987553988771984),(1393,921139219441970303187357958226),(1394,1139547611365736648),(1395,986406530055766216),(1396,2332704912893443004169322554933270),(1397,3039543),(1398,7674750867052342616200),(1399,3121463),(1400,1080987069898645704),(1401,206716307021912),(1402,2028404384168011861222355525255174),(1403,8043744286519219970071),(1404,13872496542762679066649),(1405,9298275992726473170974),(1406,9150639008432972570679),(1407,20771215915288153484462613428554760226),(1408,1445688469694529562),(1409,10551803340134145040398),(1410,8929309596504143314960),(1411,1085497266528428177),(1412,129207784136843),(1413,8892393616199057277072),(1414,11806461178466844147744),(1415,1139543212648317098),(1416,8707655931444491026493),(1417,1139544862318485724),(1418,7084261359569871495198),(1419,13651108582383788974135),(1420,66498483964537087903039633),(1421,12765709898993713274909),(1422,139102986403957),(1423,139104060407989),(1424,11585073225236054728730),(1425,1085497268072218825),(1426,66196547657538609962229900),(1427,986399382491603098),(1428,26297162157915291007500302),(1429,55617266144289887205113992),(1430,12886204480),(1431,139104597278893),(1432,1058469622188712090),(1433,123709890977992),(1434,76473708765686172778922184),(1435,7084252354570109820987),(1436,9335151512113035043016),(1437,990912328974876819),(1438,8560154010057016500288),(1439,120410617782426),(1440,128108205932745),(1441,9150670557827942711496),(1442,7084401006900703273116),(1443,116562259968199),(1444,8302025743299048464534),(1445,121510196510920),(1446,1135044011537268948),(1447,13872496542762007986201),(1448,120410953392278),(1449,123709823377559),(1450,5132046383621863369512268780912780),(1451,1040449725651320982),(1452,132506252378321),(1453,15101173920),(1454,986374640459890766),(1455,133605831188693),(1456,1094498968963555482),(1457,1139544861244612796),(1458,16712106153),(1459,8634085138371019284511),(1460,1085494517749383337),(1461,10551929440923711389721),(1462,1094498968359362743),(1463,1085494515601842257),(1464,309504657042854804172140847118),(1465,127007620407462),(1466,1099011915513651410),(1467,1292566082363932698),(1468,544759813427198308464242081834),(1469,1053963273782313164),(1470,16926990841650492131688462),(1471,11806479192865420607517),(1472,133605831123122),(1473,9298244509318241820880),(1474,73752592532275843088703636),(1475,36574175444400737622622240),(1476,1121528813870252208),(1477,29319698144468883111936022),(1478,132505110650929),(1479,113647919311233919278841905),(1480,9298276039463032750258),(1481,14020088512500852293692),(1482,29319698112917294823981078),(1483,29319698112917294823981070),(1484,36574286124867380446691360),(1485,10551803340134145040406),(1486,7933050323380293140618),(1487,131956831895610),(1488,12765709902292852490266),(1489,29319845736440270149648410),(1490,132506990485703),(1491,139103321718941),(1492,123616834470152191827386402),(1493,284752505349182113926925770781),(1494,8264983604474263158880),(1495,16926990841650492131721238),(1496,26599578134303431016497166),(1497,10551929453568162258958),(1498,10551929453568162258970),(1499,12987052816778052313120),(1500,132506990485680),(1501,15705309280),(1502,127008022667399),(1503,846853145309220565352855535686),(1504,15906644173),(1505,1121530463137849543),(1506,309517654212968340240143351840),(1507,4464634531228745654297),(1508,133605092409491),(1509,113643491624268673533354039),(1510,1855597951952060448),(1511,1121530463809020113),(1512,10551893412126692392977),(1513,1121528813937361065),(1514,1085495067505336465),(1515,626464157735231702525732356240),(1516,123708548259985),(1517,1292583676697788442),(1518,1139543212648267957),(1519,37782916774041237999468570),(1520,130307229122760),(1521,139103053611165),(1522,14430126215),(1523,8154420235271450837128),(1524,851282596369686674),(1525,1139543212648112304),(1526,1139544860908789941),(1527,139104932823221),(1528,1094498968695120058),(1529,136904701657257),(1530,36574286156395326617550880),(1531,1058472916629209118),(1532,5903647235703502340231),(1533,8966176093294126874824),(1534,515036254982446491992696430727),(1535,8296213655892576140887563882840074),(1536,9335169527061367455956),(1537,136905574195431),(1538,1670883296013762582),(1539,810742502202245148),(1540,34760233285634986286137366),(1541,1139547611231781084),(1542,136904701190297),(1543,64987437370481044064665735),(1544,1008911880251736097),(1545,12618090910408166268950),(1546,1711502556964552764),(1547,277331515939561726010775109666),(1548,9298276039463033012434),(1549,12618090910408166268998),(1550,309521584070535900715876286496),(1551,284753715345052483775252078606),(1552,1085497266327126161),(1553,287236849089221411937397956634),(1554,995415928602190022),(1555,1062978719844114637),(1556,1135044011469906035),(1557,3514715),(1558,1058466323049701515),(1559,139104932528309),(1560,16913350780),(1561,1139544312226996437),(1562,1062978719844090065),(1563,1139544312227045589),(1564,16926990841650492131713038),(1565,1080962878159519856),(1566,111611974123661),(1567,132506990280809),(1568,12765561280206010277917),(1569,15101173963),(1570,116009685147786),(1571,8265123235304366096417),(1572,15704965174),(1573,12986944727638820380743),(1574,1008911880251097121),(1575,596758433233301074223644999712),(1576,711654509138894875),(1577,72845344589573134576918664),(1578,16174686377),(1579,6715331001493094449206),(1580,121510666264714),(1581,8855274888140710928435),(1582,74960116147105199498666038),(1583,16913399932),(1584,1292568831210225696),(1585,1058466873409249419),(1586,16174686353),(1587,1540340479806816278),(1588,284744042757759830836367278102),(1589,1094503917571096746),(1590,14020088505352482938909),(1591,76171292834334579537576138),(1592,123615100291544634567647238),(1593,1666456664415027250),(1594,36573216146123571549315086),(1595,11806479223652350337056),(1596,123709890822301),(1597,819754099772031030),(1598,1089990971021230278),(1599,1089998118048161993),(1600,9335137998015014060236),(1601,2271889873848535090615370587144226),(1602,1139540463198052540),(1603,123705595469969),(1604,1085494518957547718),(1605,1085494518957662409),(1606,1044962120431968431),(1607,12214657078),(1608,12215115830),(1609,129206643695786),(1610,12987070831177367224400),(1611,12214255646),(1612,14020088509751536091179),(1613,57128423418805974448898184),(1614,120960977551507),(1615,1139544860908757149),(1616,100059853537310),(1617,1044962122311000233),(1618,309521584070535900715809177632),(1619,7121294492848293650486),(1620,111829881506892948957519927),(1621,1139543210836074669),(1622,70728027219221609805037674),(1623,10551947455322220896270),(1624,1008893188419747873),(1625,1139531116342476954),(1626,9298212975316300472413),(1627,616564261504849560192244039702),(1628,9150670557827942441133),(1629,1008921229120831632),(1630,19647258443765338347929626),(1631,98416425255046),(1632,1139539913106628796),(1633,8966135548799832473746),(1634,1094498968963571890),(1635,73450582456316567458594962),(1636,8523413684433464967302),(1637,11806208973588706598929),(1638,960678044181140015910979174434),(1639,8966158071747718054092),(1640,7084369463005371957271),(1641,1053941280395296874),(1642,111829918476942290041921591),(1643,11437499272096421175334),(1644,554660008826812758685718421535),(1645,128107534688406),(1646,41875144472763757057525538908229812372),(1647,129207784546474),(1648,12617969311018801094687),(1649,837756402579759239),(1650,837756402579128347),(1651,8855274911783164182555),(1652,12987070831177165439005),(1653,1085496717980573866),(1654,7121262966551994310710),(1655,1013430876665806993),(1656,26296202859679909463449614),(1657,187),(1658,1121530463943147702),(1659,837768498281513018),(1660,810742502202261534),(1661,864790096045736000),(1662,9298276039463032791218),(1663,9298244509318241452204),(1664,9335169527061703041229),(1665,1040455773099180166),(1666,1094503917571063974),(1667,1094503917638443174),(1668,995415378779332754),(1669,9335169526511208620205),(1670,1139539913509036205),(1671,1085495068646342832),(1672,8265123232005697019962),(1673,1139543212648366256),(1674,139103321694353),(1675,1139547611231781052),(1676,435806883542358030672054009992),(1677,1139534415615172753),(1678,7933045807683017572498),(1679,6457072074813548388382),(1680,130307766091985),(1681,123709756276893),(1682,1139540462124204220),(1683,1085496717980590253),(1684,990912328102027403),(1685,123159598211216),(1686,66496823744058005826723980),(1687,139103321661585),(1688,1094498969366208720),(1689,133605830893749),(1690,7416311777694326096017),(1691,9298244509318174744777),(1692,6789217058629136621704),(1693,1121528814205984944),(1694,12885426230),(1695,36574286156395326550442016),(1696,128658296782878),(1697,7490215850328657715346),(1698,139104932921525),(1699,102814940921886),(1700,1945623766286172220),(1701,139104932765865),(1702,3121495),(1703,119860459298963),(1704,12953501750),(1705,616566986052654815771297906832),(1706,9187500967539676381337),(1707,37783211921949165929889821),(1708,1581110),(1709,120406858768467),(1710,702640713217220636),(1711,9187573052624927580329),(1712,7084252339176946802713),(1713,9150666051479267508390),(1714,12802603403636021887036),(1715,626472622208528154501192302766),(1716,114852565094406981922807837),(1717,9298240006267967209642),(1718,6641602569793717756041),(1719,9150688575523980214422),(1720,6715326496793754263686),(1721,8892389116999019921579),(1722,1139543208688459933),(1723,124806650757288),(1724,98967590600871),(1725,9150566931049000927325),(1726,7859263338288086687922),(1727,9150404784419448447030),(1728,1099011914909573335),(1729,133605361377415),(1730,990912328102273181),(1731,9335169527061367193780),(1732,1040418382992457758),(1733,11437499272096421175318),(1734,98967926169768),(1735,98967590600782),(1736,72846340961481334390857926),(1737,128105185681579),(1738,132506990485677),(1739,3039519),(1740,981870484633411611),(1741,86446239585456102966550542),(1742,75264524642109965081100456),(1743,9187564043226314358984),(1744,1139547611097522345),(1745,1008893188151312417),(1746,1094495120404390089),(1747,11437373169657520111647),(1748,76171255918323485374070989),(1749,968389380619190406),(1750,11806208974138932191257),(1751,94911671576630870917136428),(1752,8560226109434778157191),(1753,41875225666782005104206695762565955729),(1754,13282160193960348950568),(1755,10551974491763392094230),(1756,14905473674646081077292),(1757,122408351372412926619615298),(1758,123315045737123898500644930),(1759,1058470171944280203),(1760,1324114368828596230),(1761,136905372786872),(1762,1324114368224616471),(1763,56825306493165181198278795),(1764,123705796829329),(1765,8966099522201434030248),(1766,128658297012282),(1767,864774697848676383),(1768,8966135553199758000274),(1769,711652310518341665),(1770,9335137990317962666160),(1771,123709823361177),(1772,1116976276981882958),(1773,1085497267669303441),(1774,104576695519583047600529439),(1775,1085494517279613073),(1776,1085495068646047889),(1777,15101198369),(1778,9187573055923462873297),(1779,123709286514833),(1780,9335137998015349260457),(1781,130304208887976),(1782,9298275989428407902297),(1783,1134992874514653262),(1784,139103321694361),(1785,8634085138372831223839),(1786,8486186877131357364311),(1787,869295894763380881),(1788,132506990543021),(1789,284753715345052498618726211606),(1790,9298140900131283918875),(1791,12765664863547799822362),(1792,8043618117555973234715),(1793,128657893679200),(1794,11585046203638290464813),(1795,8855401009271242760281),(1796,7896044216647773003834),(1797,864777999538044961),(1798,8043618171438351753274),(1799,9150666047630171045977),(1800,123705326968925),(1801,9297870667660967288857),(1802,8855148809893817745441),(1803,8486484144393913065499),(1804,138554170458236),(1805,15436873824),(1806,16913318012),(1807,1035907084434268175),(1808,8264843959342521901081),(1809,8486484127351483146333),(1810,1139544860841803964),(1811,1094495670428688586),(1812,131956428505167),(1813,792349332072929274772731658272),(1814,159),(1815,9150593984536695742522),(1816,981871590654828571),(1817,136355549855864),(1818,9298240006262598221958),(1819,864778000075071521),(1820,7084387477404552478753),(1821,183),(1822,1139544310817661106),(1823,56825306493165181198278796),(1824,1139531116342124698),(1825,8486367051903113371681),(1826,58034269170230913495998497),(1827,9335137998013873062076),(1828,9335169515515353694236),(1829,74962367019223544285446278),(1830,13872496542762008059929),(1831,9150670557278186627245),(1832,15436562490),(1833,118210990121095),(1834,7084401006901038776476),(1835,133605830647955),(1836,7932820613957418115208),(1837,58035080944080237218766879),(1838,9335137995815923720368),(1839,8966135551550222188726),(1840,76473561092630749182853276),(1841,684590028676145183),(1842,133605092925590),(1843,1053963273782313099),(1844,1035948325248606408),(1845,7859263322892843270280),(1846,76171514204273410609610896),(1847,990912328639283339),(1848,193),(1849,132506251927705),(1850,1094503367077224661),(1851,309521584070553915114385768480),(1852,309521584070553915114117136413),(1853,968389382095683719),(1854,131953878229050),(1855,16107651130),(1856,123709823377561),(1857,1094501167718375624),(1859,616566985868164850988013240472),(1860,123708481208477),(1861,123709756604576),(1862,118211594559689),(1863,8966171585845403492552),(1865,15704997946),(1866,15705047104),(1868,14429577351),(1869,12765561280206010277919),(1870,9297807599670978142223),(1871,27808651527885493341773846),(1874,8043645194133748531233),(1875,8634085138376321482785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7637c862b0ab9 0x33846c586d919a9 0x1f0c3e9877b0232 0x1b6626f87cf100a) (w 0x3a1629d853f0f45 0x2bd2451c6ab1145 0x9ac00a82a30666 0x50c20780cd0282)) (q (w 0x132c599426b838e 0xb4416a8ccc8667 0x15aa57ac40d0816 0x1732666c5671a86) (w 0x7644114d438716 0x9ae135840a9d23 0x4c609881370f75 0x24da09bc76712ad))) (q (q (w 0x2eca3b3c94d06ee 0x3a5e49888bf0fde 0x3a864d581731291 0x305a6e7cdcf12b1) (w 0x32641d04ea3891e 0x2b2a64cc77f1516 0x1eaa565c2430cb2 0x29a447b40b98172)) (q (w 0x29d653a85288f57 0x3aae2a38ea9821e 0x3ab66c58a710311 0x109e4fc8173084d) (w 0x14a4295850509d1 0x141630386fc89d3 0x18fa37ec4b30a51 0x262a757c709055e)))) (q (q (q (w 0xeec11d4eb18cca 0xddc6e189e29d67 0x3ade2078eb586de 0x18746938cdf0f51) (w 0x370c37586e90bc2 0xdbc1bb89e30902 0x2d5a240c3f91262 0x273c3d4c53309d6)) (q (w 0x3a5c3358105133a 0x26b43a18ab3038e 0x12040c48a9f0f16 0x38b445f87ef13ca) (w 0x3ae6165808307f2 0x102c4f18a011625 0x3ad469d847d0b2e 0x178403384310772))) (q (q (w 0x190430284931c8e 0x2fac6898449161e 0xb1c1658eb90c96 0xfe4498898b0fde) (w 0x344c3be8b04858f 0x1b74659860502ba 0x2a1458986a90a2e 0x1d0c71688bf0fde)) (q (w 0xb2e3c789fd0f16 0x26b450a84271339 0x3ad41c489e30596 0x24c471688bf0fde) (w 0x11a458785e107f2 0x298c3a1864b0c82 0xedc60042cb8f16 0xb2c2188493092a))))) (q (q (q (q (w 0x2c3c2f0864b0c82 0x2fac3098c8c8597 0x3ada213c64b174a 0x28063f78d13059e) (w 0xb344f182cf1619 0xb2c50085f70c22 0x1fbc58785e1084e 0x30d2165c3f91262)) (q (w 0x192c69d85e10c62 0x26b2213c44917d6 0x1b740b986a91672 0x1e3c50789fd074a) (w 0x278c1bb840b0f16 0x181472383b9084e 0xb0c5f58d130892 0x22fc3f782cb050e))) (q (q (w 0xfe4498898b1c5a 0x46429542cb858e 0x180c4ce8433084f 0x18ec23984d9173a) (w 0x226c27f8b270ad6 0x5cc0b089cf135a 0x1efc1d2866b02ba 0x262c71688bf141e)) (q (w 0xa9c7514631850e 0x1ba435486f50dee 0x9a41b8837713c6 0x20943d7818906de) (w 0xf043f788f10f16 0xa4c16486309137 0x2b9a318c3f91262 0x2674478c5331566)))) (q (q (q (w 0x287c74b8105135a 0x22fc3f7808d17a2 0x37744dd49e39c5a 0x190c39489ad08d2) (w 0x14cc2fd851509d6 0x41408588790a6e 0x92c6d38359133a 0x21541758505059a)) (q (w 0x22fc318848113c6 0xb1c1fc89311c5a 0x1d0c16589e50782 0x19ac4e78a630326) (w 0x10f401442c79316 0x4144ce8a2d0053 0x21540468bd11d2e 0x19ac4e782c71bbe))) (q (q (w 0xb2c4f2889b0e86 0x22fc3f783f91262 0x18a44c589dd1c5a 0x252c758876b0076) (w 0x16c04042c78fea 0x12063b282888597 0x34d2282c0e50eb1 0x27ac2694631841a)) (q (w 0x112413e8a3a8ed7 0x16a410885d284fb 0xdd40ef8c388ba7 0x1fd60338a128fdf) (w 0x31a0bec17d035d 0x20ec5d948558432 0x2014349483b8232 0x226e0ef8dce90f3)))))) (q (q (q (q (q (w 0x24c671b8871116a 0x14024a5ce071371 0x2b3c45a498b8a2e 0x26b62308af0933b) (w 0x26ee0e980bd1441 0xada145c28b0075 0x38ec48d49cf9bca 0x150c087852893bb)) (q (w 0x28063df852a93c7 0x156a509c51b0b71 0x1eac5cd455b9856 0x28b673188ae8f57) (w 0x102c4b28b4f10cd 0x1d1c3a189fd0f16 0x10b43638e2495e3 0x2ce62a085c4960b))) (q (q (w 0x32ca5a7c5410b91 0x3042646c42d09d6 0xe4c20c4d359c82 0x75c4214dcf85e6) (w 0x37760e588891156 0x22a390c42f0e41 0x4f444d408b85ea 0x86610c8dce9137)) (q (w 0x17a6e7c59b06d9 0x7fc4b1405f85ee 0x258e4418da883ff 0x16324f9c42d13e5) (w 0x7641e9458d844e 0x320e2f38c8287a7 0x3aaa5fec20d17f9 0xd1c1204da986f2)))) (q (q (q (w 0x36620f80d88483 0x41a3b5c42d0ed5 0x8345aa4107841a 0x3060f180c096ab) (w 0x223b5c42f0ed5 0x2e626f2c393071a 0x2c544534e258a82 0x398e52a8b38962b)) (q (w 0x380274bc16b1125 0x3a744614e019b32 0x15b446f88869d3b 0x161e2ab85730b0e) (w 0x2502330c6610d49 0x1af439248df9c72 0x7b471088708e4b 0x38e60b186229c43))) (q (q (w 0x251a6f9c3ef1be5 0x2afc311817307ea 0x225a755c03b0cd2 0x3aac65a857b1aea) (w 0x97c01d82e11be6 0x37ce5dd8669157e 0x1a02755c15710d5 0x193461a86871b26)) (q (w 0x1740dc468199be 0x6ca02ec1950322 0x5cc49d419199ba 0xa5a457c8af12fe) (w 0xc6c353424f849e 0x18c0ca4cdd89f2 0x1c005809e832b 0x8261048964813f))))) (q (q (q (q (w 0x246a6c9cb151181 0xddc4ef47678ece 0x3202758c92f12c2 0x116c26a4eb58d02) (w 0x1a0c34486570c0e 0x2a415d8c0a9d6f 0x3ae61bb81888577 0x3c275dc579131d)) (q (w 0xf344a740f18246 0x327a55ecabd110e 0x6540db4ebd8d86 0x1740d9405b80b6) (w 0x3aee75d897e80bb 0x3afe4c6866b13a1 0x10c436083a90e0d 0x3b062e6852f08b6))) (q (q (w 0x190a5e2c3c11789 0x2792321c63d1bd6 0xe941d383c1060e 0x24ac08c88b893cb) (w 0x37ae686803a9173 0x212a761ce2d1261 0x7c4449895903de 0x258425e895283e3)) (q (w 0x11e23c8046897b 0x3b163298ad51a2d 0x1a9a35fc6bf11e5 0x15ac65f80e50466) (w 0x13d45f284790a66 0x1afc32148f39c4e 0x172425d8dbc9d8f 0xa6c2c64ec98b8a)))) (q (q (q (w 0x3b2e1d183a100ae 0xcba096c1350259 0x195c3844135889e 0x33e2197cbe30862) (w 0x24c2766c2df05c6 0x123c51f4ecf87de 0x5f607d817c947f 0x3b4604d803f0079)) (q (w 0x19e40e58de11179 0x10242058605059e 0x96455d44098dba 0x105e183841684b3) (w 0x351a33cc3cd1a8d 0x105c4548afb0812 0x31e443f8e3b114e 0x20bc3ca8b331166))) (q (q (w 0x22fc5c9882b13fa 0x96440d88c10ae6 0x102653788c31522 0x10226a3c3eb1b25) (w 0x105c4548d470cf2 0x22fc548881b1182 0x22cc71d88a704b2 0x21fc53788c31666)) (q (w 0x373212ccab918f2 0x414755440987ea 0x1d0c0e2890f1c3e 0x3664090840d0f16) (w 0x4867288ab90396 0x27b40e5c66b10d5 0x74c4888c4f0a8e 0x4843ae8a5b07f2))))))) (q (q (q (q (q (q (w 0x1c141dc83d1068a 0x35dc1c2860d0d86 0x2b1c16782eb05d2 0x11242328ebf1c9e) (w 0x244c38588b10096 0x32042f08b5914de 0x16a44e5803b0c96 0x4862c985a50b42)) (q (w 0x2732174c7cb0ab9 0x34bc1b041218242 0x37721a2c5a907de 0xec2d4834507de) (w 0x1184572836a868b 0x2c344ec436b8486 0x54a1e8c95f125a 0x225a1a0c1590682))) (q (q (w 0x314444345a18cd2 0x19e66cc893f02c6 0x70a165c2cb0189 0x185c537470b97b6) (w 0x16862d0888c8f97 0x22fe44683bf12a5 0x243e48e81e3107d 0x37a2489c66919a5)) (q (w 0x393443749ed85ca 0x26464c88957135e 0x2b1e6578bb31109 0x2c3645e81d91131) (w 0x2fb2516ca2d12a5 0x12ac5044bdb8686 0x1f643a387c30a52 0x4d42e24a098e86)))) (q (q (q (w 0x1f64206840b0b8e 0x1d143a1873f0f16 0x2a946204135877e 0x26f2552c4df1826) (w 0x7cc43d88571a5e 0x3aba0f9c1eb03de 0x12745c44bed8ca6 0xf4c4a04c419a76)) (q (w 0x32be44988b512b2 0x2a5c246833f0579 0x177472b42bd8152 0xefc5808e909a8f) (w 0x13b46d58b809603 0x101e2d584069b33 0x1ba2340c4050d01 0x7ac44940ef81de))) (q (q (w 0x249c3fe88b49b57 0x39361fa89369bc3 0x1b82727c74d13f2 0x1f8c40f85c90cee) (w 0xec4b289111c9e 0x12dc0a489668cef 0x17244be86e10cee 0x154472787e3103e)) (q (w 0x16ec44d891112ca 0x526433891d0216 0x362c00d805102e9 0x28bc0e180cd06b2) (w 0x207c3a6873b0ef6 0x259c3558ce90dbe 0x25442e484b71476 0x16ec44d855111a2))))) (q (q (q (q (w 0x362c72640cd8216 0x12f233bc10b0ef6 0x17243708605019a 0x52433b87e3103e) (w 0x244448e89650aa2 0x33643385bb1136 0xea0a4c4530a0d 0x4ac46940cd819a)) (q (w 0x33cc49b44bd8246 0x226e6428b348cef 0x2582642cbd91665 0xaec15e4ce98cca) (w 0x192c6138c80857b 0x21b6141886c984f 0x258442981e31179 0x243e48788a69c9b))) (q (q (w 0x29964218e7314c9 0x77c0f18e731065 0x1b6474d4a6594ca 0x1aac66a4e4f89be) (w 0x3a6e7238a3a9caf 0x135465d849b0acd 0x7426d2cda509ea 0x27e2092c099024a)) (q (w 0x2c42755c18913e2 0x2c46207840b059e 0x74c757c4c70ba9 0x3a2a769cc111bba) (w 0x199444c4bd997b2 0x30441968e8b911a 0x1e54378432d8802 0x2232378c7c70f7e)))) (q (q (q (w 0x19ec0ce4ed58cca 0x20c4352419d8cea 0x35dc37f467597d2 0x1984374467b9af2) (w 0x10c427686bd0a66 0x20c630e8bd28cc3 0x2f4e5ac84cb1d05 0x2a6a741c42d1d05)) (q (w 0x2f0c2974e8d9d1a 0xf641ee800e9787 0x10c4392852e9daf 0x14bc2fa8e5e8e4b) (w 0x3b642fa8cdc9db3 0x37d44da4ed98a5e 0x70c044831e9beb 0x2f743ef4089838e))) (q (q (w 0x8546e44edb8ae6 0x174419985d49dbb 0xb1e1fa82c69dbf 0x2452770c1ab02b5) (w 0xde41ac42c7858e 0x23dc5348b02922b 0x3b966ea8b129dc7 0x992723cbeb1c8d)) (q (w 0x1122773c2b70c22 0x12ac53d4e479c8e 0x3bae0468a9e9dd3 0x3bb630882651711) (w 0x2402777c21d0ba9 0x2f42778c3ed07f2 0x21241f44ef383ba 0x3bde0b588889deb)))))) (q (q (q (q (q (w 0x21ac77cc66510ed 0x3bf61fa88649df7 0x219a77fce3b1221 0xfac43248119022) (w 0x3c061e683c510ce 0x21ca781c3f91221 0x13b474641cb8396 0x2172782c5cd0762)) (q (w 0x2dfc5e888670416 0x82e0e987950e9a 0x2dfe28d85150d49 0x3642783c9e90095) (w 0x3c1c63e8b330c26 0x36462e6852f0a2a 0x20461678a5f1021 0x74c4084a5f8d12))) (q (q (w 0xfe41f789109023 0x20ac01d89fd0dba 0x204434386450de6 0x21ec3558a5f0c0a) (w 0x21bc02582c71036 0x10f463c8b3310b6 0x17542b981d31b22 0x20460e5887d0b9a)) (q (w 0xfbc4338f031aad 0xb1c2bf81d30d56 0x297e430887d10f6 0xfd44328f031dd5) (w 0x804433885d0076 0x172c52f885b0b7e 0x1344419886b03a6 0x2e6a2e5c87d1022)))) (q (q (q (w 0x1d34778812d03de 0x35a420b882f10c6 0x14cc01d8efd020a 0x17442d1851510b6) (w 0x20cc5ac887b0b96 0x21f4163881109a2 0x82c7808d48825b 0x33cc43241ef8afe)) (q (w 0x804433885d1dd6 0x21ac0f7885b0b7e 0x21f440884d11066 0x14cc08285d103a6) (w 0x206c3ce836f0d52 0x72c0968dc31806 0x39bc282885e825b 0x2ccc275853317ca))) (q (q (w 0x132c5ac812d10de 0x3472096c811098a 0x2db45af8b5319ba 0x14cc4c985dd17e2) (w 0x20445ac812d09da 0x164c025412d8396 0x39c1b3831c83df 0x13b412885331d82)) (q (w 0x17341d884c51c7a 0x80609681ef83de 0x2f7458981cd1add 0x1b20e6c66910ea) (w 0x21d45ee872f13da 0x73411086690076 0x31fc53783b10712 0x80409683ab0aae))))) (q (q (q (q (w 0x1b605381cb10d6 0x14cc5f280e510bd 0x13142758c8d1cde 0x4b42c985cd0762) (w 0x192c208889a839b 0x21ac1d5866910ea 0x31fc53783b10712 0x4b410081cb039a)) (q (w 0x1344419886f00da 0x4b463f8a6f0b9a 0x3bec10081cd0396 0x4b62c683a480db) (w 0x10cc0e6cd05058d 0x15d42bb88da8403 0x21c41fe8dd28417 0x3314163436790c2))) (q (q (w 0x142628482c6898b 0x172e41f808d1241 0x204642b808d1319 0x15aa42dc10b00d9) (w 0x1a9c163485f8b26 0x1a1c5dc8d248d4f 0x226e74782c690c3 0x7220d3c1a7058d)) (q (w 0x4640b98ca91b2e 0x290e52182c68393 0x39cc42dc85b0729 0x2d4e5e482c694bf) (w 0xd846ee81d317b1 0x2f2626885d496db 0x37740e98a9312c2 0xa9433d4a939822)))) (q (q (q (w 0x7641964bd9856e 0x56a196ca911526 0x12144a94cc58502 0x296c12c8728890b) (w 0xcb40e98bc884b3 0x2eca196cc111bba 0x1f643a687bf0dfa 0x1a7237ec1190fc6)) (q (w 0x334234ecaa31516 0x219a52dc10f06ce 0x396c766436786ce 0x20ca668c2df05c6) (w 0x2172419c83703be 0x20ce41981f503c6 0x20de2ee88c517f5 0x2dd2477c17311dd))) (q (q (w 0x3b2a682c5bd0d8a 0x3476134830706e2 0x71c25984ad1715 0x4342a18b8b9412) (w 0x12fc3bb8bd09a4b 0x2a8655082c68eef 0x230235fc5dd0d7d 0x13d4163490d921a)) (q (w 0xc5618a82c689eb 0xb1a362c6c5058d 0x1a8c16346c38d86 0x1a8635082c68d47) (w 0xb1a352c6a5058d 0x1a3436845dd8bba 0x178e34685e28da3 0x140234cc699058d)))))))) (q (q (q (q (q (q (q (w 0x1aec16345018d1a 0x1b0636082c68d77 0xb1a276c4ed058d 0x13ec16344f189e2) (w 0x13e627c82c689f7 0xb1a191c68d0645 0xc6c16346bd8d7a 0x176e34685da8637)) (q (w 0x2d322f0c68d0bc1 0x2d841634b4d8d1a 0x306660c82c696c3 0xb1a605cc0b058d) (w 0x16f41634c37986e 0x30063468c008b7b 0xb1a63ec68d18f9 0x280c16345c18b82))) (q (q (w 0x28e05182c69407 0xb1a101c203058d 0x2e041634b5f96be 0x30ce61982c69703) (w 0xb1a40dc68d1035 0x1a3463f48e791ce 0x27a64f482c698ff 0xeb223bc68d08ed)) (q (w 0x1a3452e43ad8d1a 0x46e346811a94bb 0xeba414c829058d 0x1a3459a43af8d1a) (w 0xdb6346836c966b 0xb1a508ca11058d 0x331c1634295852a 0x33d667a82c6998f)))) (q (q (q (w 0xb1a637cc6f058d 0x1a3440c48ff91fe 0x1f6346807c9033 0xb1a367c68d0d9d) (w 0x34c4163435d86ba 0x34ce69982c69a63 0xb1a67eccfd058d 0x2fec1634b919722)) (q (w 0x35266c182c697f7 0x248a6abcd81058d 0x345c16349238d1a 0x2fc65f882c69a2f) (w 0xb1a6c0c68d1b0d 0x1a41634cc39986 0x242e48582c680d3 0xb1a2dac5b5058d))) (q (q (w 0x2a5c16340a98152 0x360e6e882c6952f 0xb1a198c331058d 0x357c1634c6b98d6) (w 0x203e40782c69abf 0xb1a6b7c68d1add 0x1a342524b7596ea 0x258e3468962894b)) (q (w 0x39b218cc319058d 0x1a346b34d878d1a 0x36463468dce9acf 0xb1a6cbce4b058d) (w 0x397c163404b8096 0x374673a82c69b9f 0xb1a6e9ce27058d 0xa9416342ad855a))))) (q (q (q (q (w 0x333e66782c6854b 0xe3a34fc69f058d 0x1a343ce438f8d1a 0x34063468d008f3b) (w 0xb1a6e5cdcb058d 0x22c41634aa99552 0x11fe346847e9163 0xb1a369c68d0da5)) (q (w 0xed41634d079a0e 0x16162c282c6876b 0xb1a4e7c9cf058d 0x1a344c5447188e2) (w 0xaee15d82c69317 0xb1a713cec5058d 0x3af416348f391e6 0x279634689e49c7b))) (q (q (w 0xb1a246c48d058d 0x33741634047808e 0x392e76382c699bb 0xb1a203c407058d) (w 0x19d41634d479a8e 0x1c9639282c68ceb 0xb1a5e9cbd3058d 0x366416342bd857a)) (q (w 0x396e73282c69b33 0xb1a6d2cda5058d 0x3a0c16340ef81de 0x399676c82c69cbf) (w 0xb1a2dbc68d0b6d 0x2dfc163468d9e0a 0x7be0f782c696ff 0xb1a330c661058d)))) (q (q (q (w 0xa741634bd997b2 0x20de41b82c6853b 0xb1a682cd05058d 0x29fc42142c78d7e) (w 0x29fe64287288d7f 0x35e2642c27b1291 0x39e26bec5011afa 0x18bc1d24e6d86ee)) (q (w 0x18be0b5857f078a 0xb8e17182df0019 0x362a3ffc9070ffd 0x3a4c483c78b0326) (w 0x1c1c32b86cc9ceb 0x2a2460d46578e12 0x2a26332893a8d9b 0x39e644b81db1175))) (q (q (w 0x95e22182570c01 0xeb2741cd511239 0xeb2747c42f08e6 0xeb621784730b36) (w 0x1aac5c98a3f0de9 0x1bd4153871c947f 0x124c4798b7a8e3b 0x3a0a249cdd309ea)) (q (w 0x7e46504e838446 0x7546504ebd83c2 0x49a0eac88503d6 0x7ae0e880bf00ee) (w 0x23f2760cd2f1d05 0x3244760409d813a 0x3b040ea88629d83 0x7e468a892683ab)))))) (q (q (q (q (q (w 0x3b0443183f1123a 0x2e9c4934ec583aa 0x75476288a703c2 0x7560e98ec110c6) (w 0x32440ea8d59121d 0x24740ec8c9683ab 0x173a64bc8851ab2 0x49c7414d599dc2)) (q (w 0x2472760c1d302a2 0x68467681eb0446 0x1dc6ac8ec101fe 0x325c0e980bf018a) (w 0x35660e9815a83d7 0x2484760c665125d 0x404763c6071d8b 0x7ae64b81eb1ab2))) (q (q (w 0x26604a80991195 0x321c0f580fb1d06 0xb446541eb992e 0x56a6acc06301ca) (w 0x88a0f5c1d303d6 0x4944654ecb990e 0x49c0a980fb0342 0x49664b807703a6)) (q (w 0x68608081ab19dd 0xe1c48e81251d95 0x4960f58c9700f2 0x325c1c3c1d31b91) (w 0x3b2e15983e899df 0x2f41fb81cf1c7e 0x88c093809502f2 0x7540e9840119de)))) (q (q (q (w 0x7ac0a38125192e 0x2f46ac81ae812b 0xe341c98ced194e 0x51e0a38c9703a6) (w 0x24720e7cdc90445 0x4940f58147012a 0x49476380be812b 0x74c04a81530202)) (q (w 0x2640e74147992e 0x2540a980fb028e 0x31a04ccc9703a6 0x26448e8ced1d8e) (w 0x2540a983410202 0x25664b81d3024a 0x354448e809d0445 0x325a04ccc97190e))) (q (q (w 0x2cc2eb409d990e 0x30a059c04518f2 0x31ec21882b30936 0x1a9433a83470d7a) (w 0x3534609412597d2 0x1ba44998c5d1726 0x2494684812500fa 0x7fc03b857309fe)) (q (w 0x4a4093811f004e 0x744082814d028a 0xf3c48e822318ae 0x24d40e983b9194e) (w 0xfc0228c9703aa 0x249c04c80950086 0x371c093407d813a 0x74c62b81d1028a))))) (q (q (q (q (w 0x26404a803f192e 0x1f604e8e8300fa 0x354403e8c91121d 0x2560d0815280fb) (w 0x20fc0ee81f51941 0x17442ea8c79099a 0x1f44318c9703a6 0x26475e89268133)) (q (w 0x62203ec07d10c6 0x26603e891d1222 0x246a04ec3b90815 0x2adc453411f87ea) (w 0x20fa092c02700fa 0x198c49741279dba 0x323c49541299256 0x6862ca85cc828f))) (q (q (w 0xe241b781891269 0x391a0e7c07d1b86 0x102c49a81d18772 0xa3c4888099059e) (w 0x73e48e807d039e 0x287c0828b511249 0x73c3c5874317a2 0xfd42df83b11236)) (q (w 0x24b40a3807d0b6e 0x172c41f88fd0cd2 0x39cc64888a71dba 0x7ae4908665125e) (w 0x16fc1d881cf023d 0x23f4334892d028e 0x47e332892f1ce6 0x206c4928317183d)))) (q (q (q (w 0x1e2c08f85a90b2a 0x9c0578bd10e86 0x1f4739886303d6 0x3b742e5883f028e) (w 0x229c4908665125e 0x2a2c37a411f9922 0xcea0fac78d03d7 0x165402541ff8f16)) (q (w 0xa946af8c7a8447 0x24ac49688fd139e 0x47c490866b0cd2 0x3b742e5433b9d8a) (w 0x229c03e8a1f068f 0x49a1c4c91b1922 0x13d42b5815d0efa 0x3244453807d004e))) (q (q (w 0x229a093c11f0b2a 0x3b021a3cc91068e 0x71c05783cf9ce6 0x24940938523068e) (w 0x3244453807d0712 0xf3c49041279242 0x49c3a1878b0132 0x16fa04cc91b0676)) (q (w 0x24aa093c11f0446 0x13642d1892d0b7a 0x31d42e886690cd6 0x19944978e7310c6) (w 0x20fc2e58127004e 0x1bbc04c82171dba 0x24cc08f8c91114e 0x2e9a04cc9210676))))))) (q (q (q (q (q (q (w 0x2e9c49a4127842e 0x73c49643478132 0x24ac3c586690762 0x30421c8743125e) (w 0x2bc18b812517a2 0xd1c10888631222 0x248448d807d0a46 0x229c76e85cb107e)) (q (w 0x16a4093891d1922 0x30619d8099126a 0xb3c16c8e47125d 0x1e2c205828f0772) (w 0x287c3348743125a 0x24442e68493124a 0x20fc490891b00fa 0x32444538edd0b96))) (q (q (w 0x47c2d48127123a 0x9c19d8099126a 0x24d42d48dd70182 0xfd426d40998132) (w 0x26609c80988183 0x49655f857b0b41 0xaec68b82b31ba9 0x2a1432c8d94824f)) (q (w 0x73e1598aca8273 0xa3e32c81390e12 0x9c5dd8d3f07ad 0x32ec30281f11ba6) (w 0x1a0c25b860716b2 0xa3c5508bb91956 0xf7c15982af0d52 0x4e43848591165e)))) (q (q (q (w 0x49c32c8c33069a 0x133c34541278cb2 0x178458789ca851f 0x19643848849055e) (w 0x248a09cc139024e 0x73e0938139039e 0x74c1d583fd1821 0x300428b8b7a862f)) (q (w 0x2ee46c88a85165e 0x4e449182b30cb2 0x2444578433b824e 0x2a040138bb302ae) (w 0xa44041802519c6 0xff41668cb30a5e 0xd34123839d062e 0xf541dc84a50486))) (q (q (w 0x17dc2fa8cab07ca 0x1aa434182af0c7e 0x364421885170a3e 0x73c32c8ee51772) (w 0x4e449182b30676 0x362a012c03b024e 0x2afc7498cd515d6 0xe740138155020a)) (q (w 0x4e6121834d048e 0x1f144098c131321 0x296c6c587790326 0x74c09c88df0ff6) (w 0x289209cc34d004e 0x9409c41cf87ca 0x4e60e983ab094a 0x196449181cf1801))))) (q (q (q (q (w 0xc5e01281cf885a 0xc440f884c9160d 0x196412386d10862 0x7cc44e433b894a) (w 0x38b460841f392ca 0x147c188c311068f 0x196409c83170676 0x4e60e983ab094a)) (q (w 0xeac25286590621 0x73c09c86a903a6 0x4e60e980250756 0x73e12383d51b01) (w 0x18fc3fa85f713a5 0x2b546558d131596 0x4e449182b3055e 0x4e632c81cf004a))) (q (q (w 0xbbe32c82ef10c1 0xbbc188ce2d1441 0xcee61085b0862f 0x1b9c1c4cd0b0075) (w 0x9418b82f10676 0x196438286c10e12 0x1c1436084e10272 0x4e609c81d30cb2)) (q (w 0xf7c18bce2d0659 0xd1a09cc13907ca 0x74c1d583df07ca 0xe760e983aa8677) (w 0x1964491804b0e11 0x4e601281390676 0xbc40f38e471d29 0x4e45478a211b26)))) (q (q (q (w 0xeac716834d05de 0xddc596433b83a6 0x74c1d581f31822 0xcec09c83df07ca) (w 0x4e417a83468273 0xa3e30d828e83e7 0x19641478be30b21 0x4e417a81f30622)) (q (w 0xb846ce41f3873a 0x3222147c2431a76 0x20846ba433b974a 0xbbe1ef82ee868f) (w 0x250449e899f1151 0xd340138887127e 0xf3e4368156873b 0xf7e6d38cd71151))) (q (q (w 0x5ac41183bf01c1 0x26a444b895f128e 0xec693840887ef 0x22c65c44098bc2) (w 0x124e32c866b0076 0x24c4e886690115 0x208c1b8837306ee 0x1e0450788050f16)) (q (w 0x23944e083bf1642 0x124c70b889512ba 0xd1c0f982990dde 0x1024183802505de) (w 0x124e77b89568813 0x3a6c38484cb1449 0x18441db88490bc6 0x2502147c659051e)))))) (q (q (q (q (q (w 0x1c0c2b98e5d0b8e 0x27f452986dd0d52 0x24dc205878f0f26 0x1a0c302894d0ece) (w 0x132e74b89a2894b 0x283c5298b210b8e 0x6f2266c78b0f26 0x255c44485c702d6)) (q (w 0x6f6266840b1c56 0x1e7c1bb816b135d 0x1f8c3918b210926 0xd340de8a8f0b8e) (w 0x12dc25285731cba 0x248c1dc82b31956 0x941a3828f039e 0x19640f982ef0812))) (q (q (w 0x27fc205416b869a 0x26344a981bd8dba 0x1afc36e44cd8dda 0x27f46cd877d1022) (w 0x2c843c287810e96 0xec1fe82911c62 0x1a0c3028ddb099a 0xacc65584b7094a)) (q (w 0xa3c0e789230772 0xbbc2048025068e 0x1aa41a6865903e6 0x21e2270c16b165e) (w 0x2c8464087810bb2 0xff41488e311be6 0x12dc25283070076 0x248c1dc82b31956)))) (q (q (q (w 0x19640f982ef039e 0xd1c204828f06da 0x2cbc354834d004a 0x1aa426684e102d6) (w 0x1a0c302816b165e 0xa3c49183b90566 0x9432c834d0812 0x5ae177834703e6)) (q (w 0x22a0dec3770379 0x6f474a408b8cd6 0x181417781f307ae 0x21841578aa10d06) (w 0x73e0b586591596 0xa3e32c8cab1a2d 0x2dfc7138d4f0639 0x126c07785b10bbe))) (q (q (w 0x34ec15d86bb051e 0x1964123834d039e 0xe7c0b58347004a 0x208461f40ef9042) (w 0x1964679894d037a 0xbbc33b80ef03e6 0x22c4a241cf81de 0x345c147c84907aa)) (q (w 0x5ac32c80ef039e 0x102c25b8a5681df 0x250414787670d0e 0xacc1ea8659126e) (w 0xe8c5e58492839f 0x1f741eb872313fa 0x15cc0e785c70fc6 0xbf425b81f305de))))) (q (q (q (q (w 0x1a0c30285150d4a 0x12c0138a331542 0x1a1c24d85b11596 0x1c0c48482b3068e) (w 0x3bc35480250cb2 0x3782147c34d02d6 0xa3c54784cb1c5a 0x1a9417e804b004e)) (q (w 0x1a1c24d85b10a2a 0xd1c01281cf0566 0x242432c87030ae6 0xbbc0b580ef0d52) (w 0x2a5a147c34d03e6 0xab43c58e2b06de 0x15cc0e789a31126 0x24241ea86590e06))) (q (q (w 0x32ac1568bcc8523 0xa440458895134e 0x15cc0e7828f1092 0x3bc35487031212) (w 0x7cc0128659069a 0x22e0b582ef068e 0x2b2a077c8b10575 0x5ac04580ef1cba)) (q (w 0x2d6434340ef9042 0x30dc07787090566 0x22e0b5808b0cb2 0x29bc5ac8b230711) (w 0x1c1428d816b1a2e 0x196404583b90e12 0x16c424d8df881df 0x1c24382851b01de)))) (q (q (q (w 0x941a3808b0772 0x191c37c408b8cb2 0x1e9c3aa874f0786 0x99c22680230876) (w 0xd5c6e2835481df 0x73e333892a82d7 0x1140e9860d1a71 0xa3e5b38aba83e7)) (q (w 0x7cc3258291989a 0x7ce4988a2117c6 0xab61788079018d 0xbdc159c61f0d11) (w 0x1140f982ad001e 0x28844988be30c0e 0x3120f9c5ab03a6 0x181c5ea8465014a))) (q (q (w 0x1c17c83ef065e 0x3a15dc3e10016 0xbbe0aa838d0726 0x1fc07d81af01ca) (w 0x75409c82bb1b46 0x7cc1f682f507c2 0x2c0e985ab0b5a 0x10c4022885480ff)) (q (w 0x1a920f9c2f90c0e 0xfac44382bb9c9e 0x32fc09180e9111e 0xbd444e800b000e) (w 0xc7407e82ee863b 0x7cc28d85971122 0xc7600585730102 0xe721a3c2f91559))))))))) (q (q (q (q (q (q (q (q (w 0x48c3a883eb0576 0x268c4de82ef197e 0x3f428a851b0b2e 0x388418e81f303b6) (w 0xd1c04080070ae6 0x4e400581d31962 0x30441f681d505ea 0x2a9435242bb80fe)) (q (w 0x1d441f5839d0a82 0x22cc0828cbf0246 0x145428d859705de 0x21fc0f681f301fa) (w 0x20415d80f3116a 0xbd40ea8139068e 0x1fc6088cb107da 0x15cc0e980070016))) (q (q (w 0x379401f815a80ff 0xe341c9800c81e7 0x56c1ed8d6c81fb 0x3cc3c480fd0832) (w 0x11416542bb8a3a 0xaec303843103e6 0xbe403f88b503da 0x4e40e98cb1068e)) (q (w 0x30441f681d505ea 0x34141815a83db 0x1c0455a83db0d06 0x1f2207ec0fd0832) (w 0x346215dc8e303b6 0xfc0f98be7005a 0x388407e80810576 0xd1c0ea813903da)))) (q (q (q (w 0x32c41f682f505f2 0x20603f81d31822 0x1dc722802d0c61 0x74c66c80c50356) (w 0x24c4022808100fe 0x3f65108c651442 0x1dc0a9812b11c5 0x2eb40ca41398356)) (q (w 0x3fc1a081af0256 0x2d5417b86e307c6 0xab42cf813919b2 0x3f40e98931008a) (w 0x1fc2188a210c0e 0x39c404085ab0b5a 0x4ec33f8db08273 0xe0c1a08d390c1a))) (q (q (w 0xab403f82f70dc6 0x7560e98081008a 0x1dc0a9802d11c5 0x75466c80c50356) (w 0x24c402281d30272 0x10c4510860701fa 0x2042d585ad00fe 0x2fe405240fd9ce2)) (q (w 0x3140d580771a3e 0x181c0228c65018e 0x1fc0e98a211262 0x16ac2d680fd0862) (w 0x7a203fce710102 0x6ec1b08e21010e 0x2060dd8e2114de 0x2042d48e711261))))) (q (q (q (q (w 0x3b0a040ca4d0376 0x36aa043c5a91ce2 0x35844ac40a583f2 0xd82052c367014a) (w 0x20604080871c5a 0xd140f883f11961 0x346c04040879c5a 0x39c46084087810e)) (q (w 0x217c69a4087810e 0x131407385b481fb 0x73c4964139998e 0x13141da8d56839f) (w 0x30b40e741d58272 0x2cfc6a48ccf1196 0x4e4262831b09ea 0x6346a488fe83d3))) (q (q (w 0x2d7c0f4418d8272 0x24aa0c6c1d5031a 0x17740a341d58cd6 0x31ea0c6cc49031a) (w 0x1bfc7738dc304ea 0x29e40e241e9854a 0x1c6c3db808f177e 0x45c3d188db18e2)) (q (w 0x129c49a41ed8226 0x7b428185810862 0x2edc2e48489096e 0x247c46489291672) (w 0x634013855700fa 0x10c20f6c5dd080a 0x10143258c330676 0x10b45fd41f18bba)))) (q (q (q (w 0x7c436d8c190c0a 0x149426c8b750d52 0x1f643ee87bf13fa 0x7a44998a8703da) (w 0x16ec0c680270bba 0x7b61b7818883d3 0x199449781e903a9 0x1aec52541e99236)) (q (w 0x1c20f9c64b1216 0x1c240f881f31596 0x23da038c64b0b26 0x3a440388935064e) (w 0xb4416a877f0f16 0xf4c3a28743059e 0x20fc2e5891d0efa 0x24a476f8a7f043a))) (q (q (w 0x44c0dd80af00fa 0x22140b0818d004e 0x249c760891b0132 0x349c664407183d2) (w 0x2dd4661833d000e 0x184c21884f11702 0x280c13b8ec1080a 0x10e449585dd039a)) (q (w 0x63401380710866 0x171c1b7807280e3 0x15cc34384b70dd2 0x35fc3f883c880e7) (w 0x24cc48f89291b76 0x7e61758c4083d3 0x394449d8dc31cf9 0xd64183836f0ece)))))) (q (q (q (q (q (w 0x1994452427786b6 0xab63558bc6854b 0x21f44f38da9129d 0x312c60d42bb926a) (w 0x1f3c53187c30fb2 0x12bc3668c948597 0x137c16585590952 0xbbe5288e568597)) (q (w 0xbd65dd854107ad 0x19ea17cc8a51301 0xb846e18c030686 0x1f7c4de431b85ca) (w 0xb944898d8e863b 0xddc205432784be 0xd166148d9e8677 0xd1e55e8b3712cd))) (q (q (w 0xcea1aac8250f2d 0x2954207436d9cc6 0xddc2a08b868713 0xe7e72288e2873b) (w 0xed62938a7d0dc1 0x6c21e1ce031369 0x2862030c06100d6 0x79c4b0406b841a)) (q (w 0xf5640b840c8793 0x24da1edc9a113cd 0x22aa1a3c347157a 0xfd449c40cd819a) (w 0x74c0308c1087d7 0x10262b08d0880c3 0xf6a21cc5010095 0xf6e36e86e10d56)))) (q (q (q (w 0x2e0a21dc33719f9 0x43c48a444d8936 0x76408c81ac8927 0x5040a48142835b) (w 0x19a44b441498912 0x13fc0bf81b2894b 0x1d345cd83ea894f 0xfae08c873d0f8e)) (q (w 0x12a626882150ba9 0x12dc3e681a112d9 0x1ec41fa84b51272 0x2340ee8ef30e92) (w 0x21a442d84a9108a 0x107c20e841b1ce6 0xb441b8812c8343 0x332c3fc8e91077e))) (q (q (w 0xfbc3bf878b12a2 0x58458187450e86 0x2340eb83f51272 0x15aa000c00112e2) (w 0x25ac0ae8b3309d6 0x2e41f5813312da 0x25ec4a88869079a 0x74c10f821b08b2)) (q (w 0x17546ed86890892 0x211426882eb1bbe 0x107c0d0888b0002 0x2dd205cc4a512ea) (w 0x6f427586a90d56 0x25e4302845912f6 0x2e2434486870892 0xc2a096c4a512ea))))) (q (q (q (q (w 0x14cc66681050ae6 0x12dc30384eb09de 0xefc0998869025a 0x76c0dd83ef12a2) (w 0xfd449c816105d6 0x15ec71c412d9116 0x25bc0ed812d12da 0x222c00088450172)) (q (w 0x76c1f5896b094a 0x605c896f1116 0x337c2bc828714e5 0x2544218896d0782) (w 0x17041f78bf10272 0xfd449c841f0bba 0x6861f78950825b 0xf040c48d1d0f5d))) (q (q (w 0x1e5439183ef12a2 0x4b418386971012 0xd3420f89710842 0x2e44b783f51272) (w 0x34ea096c4a512ea 0x7421f5c64b0636 0xddc207833b059e 0x2f8c02781bc83a3)) (q (w 0x391c5f586050772 0x2a82027c64b0d06 0x2b6402782c3162e 0xfac4bc81d10f16) (w 0x25ec32583ef12a2 0x10841fa8939025a 0x42528975083e 0x4b60f381a08003)))) (q (q (q (w 0x24e420f8421162d 0x3ae45c489788343 0x2d844bd89510c0e 0x6842ee81f107de) (w 0xfd449c8a1512da 0x21145da82eb02ba 0x2343ca874d1006 0x1cf441d87c70f82)) (q (w 0x4b4000896b0232 0x107c20d80b912de 0x64b484a512ea 0x355c218851b11e5) (w 0x2e62ee85c1080a 0x240a000c0011205 0x600088ad07fa 0x25a2096c6bd0dd1))) (q (q (w 0x600089730cd6 0x44bb866512d1 0x41fc891e8003 0x164c1d840019206) (w 0x15cc2e141a1885a 0x11cc5ce856a87d7 0x1a7c4628a108837 0x17742168b811a62)) (q (w 0x96c01d441d9406 0x12c5a0441f839a 0xb245f88cdf0862 0x332450181cd07ea) (w 0x13f2210c41f0bba 0x11f40058cc3083a 0xfd41648c6b19be 0x107c2ee8cc9039a))))))) (q (q (q (q (q (q (w 0x16f220ece3b0842 0xd7c19e86eb0ca6 0x10c40588aa104aa 0x173212ac5dd19be) (w 0x14d42de435f8df6 0x13f412a8cc306be 0x11f4414800b1b06 0x10c422d845d087a)) (q (w 0x177466f8c6b1542 0xd743744255883a 0x2fea1aec2550d7a 0x107e32f82430c4e) (w 0x13b423e80050889 0x10b420e8cdf18d6 0x80a002c5dd04aa 0x33ac19e86151946))) (q (q (w 0x177435082551702 0x330a101c35d000a 0x358c31383690182 0x197c20f82430a66) (w 0x10b466f8aa10406 0xd742ee82551702 0x337c6358d4f000a 0x27ac1f340058bba)) (q (w 0x9442e884110752 0x2c3c32986c10e0e 0x9545c08b5f000a 0x3982002c5dd1542) (w 0x10c468a821f0d82 0x1744128845b09ae 0x12c41440c18b9a 0xecc0608b5f0df6)))) (q (q (q (w 0x194432580050bba 0x2d1c1af40c1883a 0x194406086a31702 0x1732060c41d0bba) (w 0x3040d3cc35034e 0x17740d340c18bba 0x80e2ee8d30834f 0x80c41b83b317e1)) (q (w 0x10b42178b8118de 0x69c31c80c10bba 0x2f840d34203800a 0x2c14b421f8406) (w 0xcf426d8d8307e6 0x343c41482730582 0x2c422e843d18de 0x30420e85dd0856))) (q (q (w 0x140d382b10c72 0x299a002c21f0406 0x5c40e240c18c2e 0x12c15e41a7811e) (w 0x87e30386868407 0x213a128cc610385 0x71212ac985082a 0x1abc641427393f6)) (q (w 0x10c214bc6e10dbe 0x184c30042b18d96 0x110c1378c45173a 0x32740c742c197ca) (w 0x394c218433d8ada 0x16bc28a853286bb 0xda65bb81c286bf 0x219c42181dd1155))))) (q (q (q (q (w 0x20c44e643a99066 0xfce0b983688767 0x10460fd83890981 0x42bb85750d6d) (w 0x10762ee8b90882b 0x7744df8edd10b1 0x107e4618e1303c2 0x16f2210c5dd0065)) (q (w 0x177400584f91b32 0x277c75c894888bb 0x12964f08961125e 0xea254ce5b16ad) (w 0x17742548cdf0526 0x974121824e8983 0x1a9c68383150592 0x13e466e83191cca))) (q (q (w 0x337c21084c1045e 0x122a127c5dd0952 0x25f4227853b0d6a 0x1d0c54587d90b8e) (w 0x97600085790e8a 0x2dd218ccc2717b9 0xafa227cd050d86 0x37d44cb42bf87ca)) (q (w 0x2e246958b4c87cb 0x1f0c25589e28917 0x1bf454844a98e8e 0xc6475a44c18b92) (w 0xf561ea89608633 0x552265ccdb0f65 0x3ec1088e5904fe 0x95e30c825684ff)))) (q (q (q (w 0x15415587191b71 0x1be406a8019090e 0x70c58d855d0336 0x1d0c531873f1516) (w 0x42bf878b0f1a 0x35671d892e80ab 0xfbc4b08c850265 0x14cc4cd419b917a)) (q (w 0x28c43c2874b176a 0x5741f78961161a 0x61c45e80ed01ca 0x2524183817f1132) (w 0x214a0c3c92f0316 0x76c0eb89b914fe 0x62e44c88bd1c2a 0x97a155c3ef12c1))) (q (q (w 0x61a243c9cd1a8e 0x61e243803b07f2 0x26e2243ce2d1179 0x22f40c581e10b2a) (w 0x146c66789cc89b7 0x2cfc2da80e70d4a 0x138627d81870ad6 0x171424386fd1311)) (q (w 0x61c2b585731c0e 0x24bc270899b09f6 0x2ecc2568988890f 0x284c3744503917a) (w 0x4d44b08397152e 0x2714476889919ce 0x44dc89490ae6 0xe5c0c48960826b)))))) (q (q (q (q (q (w 0x1140ad851d86de 0x13fc07d820d13c2 0x1d0c3c581351c82 0x61c59f89490ad6) (w 0x1e5428e413589f6 0x1f8c4f0804502b6 0x390427f80fb041a 0x2ed42818ce70b8e)) (q (w 0x22f44a48573026a 0x15ac270899b1372 0x262209ac4fb030e 0x4d442985038eee) (w 0x121c71688bd0232 0x61c2b585731372 0x24bc270899b09f6 0x2a2c60a86a4826b))) (q (q (w 0x2e6c3d5874505fa 0xe6a243c3c50232 0xc541f884610eba 0x1a9437486e516ca) (w 0xfc41fe83d48737 0x1aa437b882f0f2a 0x121c45e80a10736 0x2ccc44c89e1078a)) (q (w 0x15cc09a859510be 0x252427d81870ad6 0x28649784e11336 0x214c4b080451519) (w 0x26e407d81e503ce 0x136c27f859510ee 0x74c71688bd0316 0x13ec0c3856b0142)))) (q (q (q (w 0x39c51586a48143 0x3ec109863102b6 0xb9c01d4135808a 0x17cc07742138832) (w 0x27f424985290dc2 0x1acc3bd87bf1516 0x1f6c3ee86fd0d62 0x2ce471287e30fb2)) (q (w 0x271447684db06f2 0x445e81190ae6 0x214c0f2850281df 0x27840778877026a) (w 0x15cc720859909fe 0x252427d81870ad6 0x266c45e811913be 0x3be2708e0f1372))) (q (q (w 0x62c5cd8a0b1671 0x15cc4dc80ef1132 0x252427d81870ad6 0x266c45e811913be) (w 0x121c4f040ef89c2 0x165442f88990316 0x4d645e89490ae6 0x32141e08e4113c1)) (q (w 0x3bc4b081e706da 0x15cc45e81351372 0x252427d81870ad6 0x38b44ef84e11336) (w 0x33cc71d892f0142 0x266c69288768143 0x1eaa077c9b903ce 0x4d645e88990316))))) (q (q (q (q (w 0xdd408581df1d59 0xe6e673819a85cf 0x2521e2c1230a65 0x30f42b640958166) (w 0x6cc0d882b9012a 0x25607d82110b2a 0x1744518821d12c1 0x27843a285930efe)) (q (w 0x22640c581351736 0x1d6404a40b3917a 0x25240c380b30b2a 0x2343f7409599e6) (w 0x85c10a896110a6 0x24bc18389891a46 0x339c0cd803a8167 0x46404a88770166))) (q (q (w 0x252471d892f060e 0x266c45e80a119e6 0x12a42568a2e812b 0x25841f6892f0982) (w 0x21dc077894b03c2 0x26e44cd88bd1312 0x3be73889608167 0x13cc218418b83ce)) (q (w 0x66e27f856b1d1e 0xd0c2cf872f1875 0x185c3758b4d0dca 0x2840c3819b085a) (w 0x28c210ec9cd04be 0x87215ccdb714d2 0xae444c89cd181a 0x26e470783ef12c2)))) (q (q (q (w 0x2846798949060e 0x28601d899b0232 0x79c0e384ad0981 0x14a210ec1191412) (w 0xf5625584ad14c2 0x121e1c9838d1875 0x2624050821d0555 0x2cc4dc899b117a)) (q (w 0x15aa04ac03b012a 0x14a426c84ab07d6 0x25406a40a18a4e 0xe6c09f84fe812b) (w 0xf140988877125e 0x273401d856b0a66 0x61c005809509ee 0x208a04ace2d19e6))) (q (q (w 0x48c5a94131920e 0xcec4f88bb2827f 0x2734002825e830f 0x3932155c095043b) (w 0x321c2b98e9f1ce2 0x4644d582ab09be 0x33cc4a48e3b125e 0x174404a8e2d117a)) (q (w 0x118c2ea439b8422 0x12672c827f0092 0x321c1cd899b0246 0x273213fc0070422) (w 0xe6e15585d10b6e 0x15cc74f8cf31291 0x77471d892f10b6 0x22f413f887710a6)))))))) (q (q (q (q (q (q (q (w 0xe6c4cd84df1c5a 0x174404a89ab0556 0x3a8463441dd9dba 0xdd4679839b9292) (w 0x74c43b821712c2 0x24bc13f885b03ba 0x38b445e82ab1c76 0x9ec59041dd812a)) (q (w 0x2b441fa894907de 0x25471688bd03ba 0x70c10bc7450efe 0x22f404a81dd15a2) (w 0x3ba13fc03b1c5a 0x38b40ee827f161a 0x41410d8eae81df 0x3bc08c899b10b6))) (q (q (w 0xea077ce2d117a 0x214c0eb877d042e 0x2b4444c898901de 0x38b445e809503ba) (w 0x94206ac2ab01aa 0x25844978eb10232 0x15e415e89e081df 0x1c5a0eec9ab0ae6)) (q (w 0xca413184d91d3e 0xbf4205840f1486 0x369c3fe89610532 0x26641b783971876) (w 0x2714476848d152e 0x1e2c3a3871f0232 0x97210bcbb50e86 0x1fdc40686490472)))) (q (q (q (w 0x120c19a87a10c56 0x14ec10b89e11742 0x1714185894b0a7e 0x2a8c54587d903ba) (w 0x27145da87450e86 0x266c08c89b91356 0x3240c580010dae 0x24bc06a89b9012a)) (q (w 0x62e71688bd1c76 0x83c07d804302b5 0x27841f08bd683bb 0x1f642e2897d0ae6) (w 0x214c0f28bb50e86 0x55210bc99f1132 0x1b0c3628db301ca 0x3b5c61d83150696))) (q (q (w 0x83c07d821703ba 0x62c707899f1132 0x2544d580d51372 0x22f44cd8e3b125e) (w 0x39415a41dd9c5a 0x7741ee81550832 0x267c44c820f01f6 0x3544dc818b1c1e)) (q (w 0x38ec49780951356 0x77671688bd1336 0x17144be832b0829 0x112c4fe87d90dbe) (w 0x2e543fe87470e86 0x85e08c8bb514f6 0x97628d8be30da9 0x3b40a986a5008a))))) (q (q (q (q (w 0x6e40d780e501d6 0x85c0f2885300f2 0xe4c1c684871dae 0x271410781dd06de) (w 0x267c44c80fb13be 0x3544dc818b1c1e 0x38ec49780951356 0x77671688bd1336)) (q (w 0x258475881e7042d 0x83e4ef892f138a 0x21dc0f08379042d 0x277c707820f03ba) (w 0x26ac4e2899b0316 0x26e471688bd012a 0x62e71d892f01aa 0x25f419584510829))) (q (q (w 0x1f6436f86e10b8a 0x2ebc3a3874313fa 0x11aa0eec1c3172a 0x26e44ef81dd09f2) (w 0x271404a89ab01aa 0x38ec4978e2d117a 0xf1443b420f8316 0x24bc1078379042f)) (q (w 0x38ec4ef818b09f2 0x21dc09f818a841f 0x26e471688bd03c2 0x27da107c20f01aa) (w 0x13e406a820f078a 0x120c2ae420f8316 0xc2c3a284e71546 0x153c2bc81c30e16)))) (q (q (q (w 0x21dc4f081e10a96 0x41407381231486 0x26ac4e280c90a66 0x3544dc8e2d117a) (w 0x2540c584f90a46 0x4cc4b040c9841e 0x278405483b907c2 0x1f642e2897d0ae6)) (q (w 0x70c47587431132 0x32410b81e10216 0x24bc0c584f9041e 0x22f404a89ab1c76) (w 0x2a606a89b91c5a 0x1c4a064c0010a79 0x400140d58002 0x39e00087188007))) (q (q (w 0x2ffa0c5c0010e35 0x43cd420f8002 0x9fe0008428842f 0x236a155c0010f41) (w 0x43d142b58002 0xc56000870c8617 0x231a194c0010e21 0x463843358002)) (q (w 0x7f600081fc8697 0x36ea1f0c0011479 0x46de43eb8002 0x32e00080ca87df) (w 0xc7a05ac0010169 0x40ba431f8002 0x35e00080d682eb 0x9aa20ac0010a0d)))))) (q (q (q (q (q (w 0x4742426b8002 0x10a600086088833 0x222235c0011d91 0x457f40898002) (w 0x82e000820a8907 0x522243c001147d 0x65c70040018002 0x12360dd86788293)) (q (w 0x3422249c1e50eed 0x76c71c44398872 0x16e005805a83b7 0x12a65108a651bb9) (w 0x130640d879d0acd 0x257c4a38eb913b1 0x247226dc9db125a 0x1e543bd840b06ae))) (q (q (w 0x62a270c52b0f8e 0x13d42b544e7811e 0xc2418a82b489e7 0x11b2184c3570d5a) (w 0x13e6461846d83ce 0xbb447d8de51655 0xfc03d80bd05e6 0x7940f3885912ce)) (q (w 0x230c0e989bf0e56 0x29ac729843116b6 0x107c43e8e5b03a6 0x3a64535450396a6) (w 0x2d6a281c50316a6 0x11b44df450783a6 0x29aa236c5071186 0x4040718431087e)))) (q (q (q (w 0xac2778a6a81c7 0x38c31881530862 0x74c39585370a66 0x131c777402b88da) (w 0x26fa015c1d30056 0x259c1fd81e71dba 0x107c43e88c30056 0x396428085308057)) (q (w 0x31e42d1846308b6 0x26fc2df8eef0b2a 0x78c0f2889f12ce 0x21f4015885903ae) (w 0x230c0e98503083e 0x38e0c18b268057 0xddc36f868f06ad 0x7ec1c485c883af))) (q (q (w 0x3b7a0f1c0a70bf2 0xc6c24541fb840e 0x19ac67242078c22 0x2f1470e4389959a) (w 0xe2465e43fb9ca2 0xe1220fc3851ca2 0x15c1d143fb87f6 0x321c43b40578742)) (q (w 0x39340f381df1372 0x11b64b088bd161a 0x56407d803f0f75 0x1032245c20d02aa) (w 0x339c58680e181c2 0x131e4a48961190a 0x140e1ba810b0735 0x71425884130abd))))) (q (q (q (q (w 0x26ac4c481c3020a 0x1d2c5da850f1856 0x3a844a48b210f0a 0x21424588528827) (w 0x70c08280b5009a 0x2732245c8ed038a 0x1d1440180930bda 0xdcc1bb87150916)) (q (w 0xc1c47689c506de 0xeec28188771d42 0xf042008c85077a 0x10064a486290826) (w 0x294c2938d5b0b89 0x122e3c587930f7e 0x114c00a85770829 0x50c0a085c50b92))) (q (q (w 0x1443bc873914a6 0x78461c8357175e 0x5c400040518216 0x28bc2e285c9002a) (w 0x1d2c52981430386 0x608581e10e72 0x5c42bb868f1745 0x1db418a827f061e)) (q (w 0x144c07c87310e66 0x50422b8017019e 0x5619581e10286 0x15dc228830901ad) (w 0x17142e481710036 0x1d0c3f181c3145e 0xcac00a87370e76 0x1de457c86e106b2)))) (q (q (q (w 0x42c0288001103a 0x3b3a000c55103c2 0xec09e85bb07fa 0x235c33287ba802b) (w 0x16ec7388310802f 0x32a426f8c0480a3 0x330a067c5d90bba 0xf2445e40d78bba)) (q (w 0x26e04d81f681f3 0x46406784b30391 0x293a09ec5dd0bb2 0x2cf40a68d7d0772) (w 0x4f401385370a5e 0x79c49b8967060e 0x1f405e801506ce 0x177419185d904a6))) (q (q (w 0x191468983f907ea 0x18d40718ea50c9e 0xa4c16685f70d06 0x74c03b80c3099e) (w 0x3e417585710136 0x16ec626803b0cca 0x2f7a0a0ce2d00a2 0x230c56783070782)) (q (w 0x5740a088ab1152 0x191431a80e300de 0x17742fb86831a26 0xfe403e82cd07ea) (w 0x1dc06184cf0526 0xbac04d81d30ae2 0x199407c80510076 0x1be71685bb189a))))))) (q (q (q (w 0x36fc61a8d210bf9 0x15c403b80c300de 0x3e4175809b03a6 0x16ec626803b0cca) (w 0x9da037c0511c5a 0x41427c86f915de 0x19142b9835f0772 0x30d4640806b035e)) (q (w 0x17ec5f88dbf1612 0x181c080806f088a 0x1f412584c9099e 0x1dc1fc82cd0186) (w 0xd9c0e98e450526 0x26c1fa8571002a 0x14433280f905d6 0x38b42dd8c4d0076))) (w 0xdf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,164713282907300581937537245383196120678425),(1,1805962143481282566),(2,1058472921126355058),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(10,6509830169),(11,131951194357894),(16,846849518089030855946956030024),(18,1139543211574140983),(19,14362787926),(20,8892371093253386739894),(21,76170259447324546872344609),(23,127008760782983),(25,127008761372807),(29,174),(30,53199119357155448965939336),(32,7416311777694326096007),(35,8670956121169920614514),(36,4564074523401344310263866176176262),(37,121510666362994),(39,5132046387853694033956232042569760),(40,9664471073),(42,3579439764158967585178246059538173872339894287),(43,1414163272303001611),(44,2332739577330310856690096788619295),(45,4462669911486872341406305186078859),(46,4462669911486872350414054800654482),(47,8892371075658583056529),(48,554663636010172039685301428257),(52,986406527370879090),(53,66496713050082214595928203),(54,123709487775768),(55,71032915162892919624179745),(56,4766908530817115286564888622915607),(57,41377170873507231264878560947940589600),(62,12214255649),(63,9335137991967364071457),(64,139103053217825),(67,1139532212364083233),(68,963203790936997240536834424849),(69,139104395567159),(73,4125806661722910743014263376384913609589063714),(74,131956093378672),(76,123707273224246),(77,475421871420022898149661876257),(78,1441255788969918496),(79,86871284777103),(80,7140254997666629847310661516386326),(81,9335020892325443477618),(82,1008911880117485601),(84,1080944732324888602),(87,963870386419859479),(88,127008761258150),(89,8855446079355464384624),(90,14351814606019314769930),(92,8892389116448727556210),(93,1121523315976626377),(96,75264155572101810371231896),(100,14942407690241203429452),(101,309515236545769524621889232925),(102,5030619471559233061865463296565312),(103,4766938253766190357717882698653718),(106,1787947744971800582),(107,71032915243979706371031154),(108,2028471242300489109506482273075206),(109,916177787583101432530488442964),(111,8117414157133615882380),(112,284745856294081232413839851546),(115,1823976541990764550),(119,41210936123061253803760776063729524762),(120,64987511238522682488291475),(121,58337017197027276717432967),(122,1139544862318485692),(123,10884029392041627942946),(124,8855301933377975492641),(126,76472638710391065552306209),(129,64078972100324597892792456),(131,596734554919356978718689050764),(132,5050916748228279694518374927663136),(141,981902930294153331),(142,118477903405421912725274630),(143,1013409982253522998),(144,139103657795805),(146,1053962170041901149),(147,9335137989215363416119),(148,131956831862838),(150,136903493353586),(151,1585388571379499040),(152,284745856257174233466464870422),(153,2398346975798534291481),(154,4868320570371933720248125938352150),(155,8043645194137707954209),(156,8338914727845095194738),(158,4766938253766190357722830500978719),(159,118207768846450),(163,15436529718),(164,981886975428763675),(179,1121528814205796553),(181,93702598165047054264844328),(186,222846737750257574251306500102),(190,56826413324833400894414988),(195,299607786041985620508739362830),(196,11806479192865622130720),(197,1841990940500246534),(198,986406528108871734),(200,5111711971772808855189187672096916),(201,3383607),(202,8043618172539877081231),(204,138554572243023),(205,581898015048859899945064489075),(206,37783101264017565484982304),(208,1139543211977171145),(210,542278793642921171429886263318),(211,10551947481160811274251),(214,26296534919090934823247901),(222,36574286156377732552253472),(229,15436283928),(230,1058472919313989746),(231,128658296979510),(232,792358098593123057195991621664),(234,126456051654710),(235,7626953570371634206016490975977494),(237,3579082731498452017181),(238,1349350269887736214376938461898709597021224982),(241,623959260079304414858322509841),(244,4192877687674215211631825992392432482469347382),(245,1878069771875745852),(246,11806749441829015871520),(247,1139543211977138290),(248,9335137998015349612658),(249,9335174030111171895410),(250,1445724207648178236),(252,9187564043224904753297),(253,1085491219952558233),(254,299613227610234533879222730786),(255,1855580357618270240),(256,1058472917166080071),(257,1139547609553887346),(258,127008023060630),(259,623997044324473767414258073715),(260,9150593972440189042721),(261,14315123814493904920648),(263,1012721393541430119660534218762),(265,869298094524858513),(267,1787984033285242952),(268,869298093518168209),(270,131956496613490),(271,1085497266796888209),(273,1013431426622922866),(274,792729752825061391),(278,91819019944070),(279,94018043199622),(280,98416089710726),(281,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,66499000712079526019022982),(292,194620672491619),(295,1058472920454709362),(296,19647258430245742634549270),(298,86446682253294318181933082),(299,1121523315238051975),(300,72846082387277389140992030),(302,9150688563978101489821),(303,1966314),(306,1044962122311319761),(309,29233222134314316329594321042099601097795785900042),(311,127008022642823),(312,136905372278937),(313,19647110820264355939172366),(315,767580859659285786415587442710),(317,8855301932278463569979),(318,1139543212648169641),(319,1805998431794724936),(322,9335137998014275797193),(324,1342130966025822218),(325,15772000427),(326,76473708761182573486997692),(327,8634085138376321261601),(328,1053965470993203233),(330,990912325082046578),(331,511804786755282129721090455014657052999714),(334,16107987058),(338,963853890725093465),(340,1414190210337841178),(341,1824012830304206920),(342,37783396492984790827851801),(344,1121531011081502901),(345,1085481872895901865),(346,1747451636638908488),(347,1121528813870252205),(348,29318849468124207614500886),(349,5111781294601472406989464989786182),(350,139104932823154),(351,76473265746556739791331473),(352,72846303995929545283813511),(355,1121525515335147634),(357,309519770017741720812610314319),(365,136904701452472),(369,810745251450986635),(371,37783174906860529969782809),(372,1445706064028319770),(375,2535600816705977789725482202652727),(378,1117021365481447511),(380,1008923974476439630),(383,13651694059682269716535),(389,1837523629186318408),(390,11289920813158069854226),(392,123158188392481),(393,9150422813659485626426),(394,1751918947952836614),(395,12886179873),(396,1139543212648317146),(397,1121528813869998255),(398,9298276029017134923869),(399,14351832620417824284678),(400,12987052816778924777545),(403,1053941280730898604),(404,1769933346462318598),(406,105563720744993),(407,9335137985368885264541),(408,9335174026812368273522),(409,1085491220087267537),(410,36272091640008665385730100),(413,11806461178467179749408),(414,66499000662538279307149450),(416,815239503753166984),(418,76171514199764864320847987),(419,1135012671697158205),(421,15089702383366206349318),(425,1085497268072161446),(426,1020159315623764066093530308640),(430,968390481808662663),(432,864778000343957537),(433,16712007737),(434,9335174027361318961352),(435,1008911879848075288),(436,18136064199188913963876374),(437,76473598076213430681436333),(438,299610809352780439751368302624),(445,549957784193497929607120731413282958934050),(449,6752323570481717518472),(450,15436611648),(451,123705595404321),(452,1035930179481075739),(453,1035951624186159304),(455,1135043453391888462),(458,963853886832238615),(461,39881261899389527615064919489227513878),(462,36574175444400187866800160),(463,67706930159792552986853409),(468,864778000075456545),(469,139104395993248),(470,9335110967620351402099),(471,8670983144970533838963),(472,132506252443860),(473,136904634400937),(474,36573843362474465589395478),(475,1121528814205984976),(481,128658297323616),(482,118211594100883),(487,70426718083504490834690182),(488,792356587177400500631468638240),(489,19647221500728248306376718),(490,217903744039531901117022855190),(491,16644915320),(493,7626810007714493832351594782195768),(495,767579045237236939775961128998),(496,33853944816845430664527916),(498,8486511197880870289497),(501,14942425704640249831496),(503,15053106169082507141192),(505,27505276271257128777539606),(507,38884340917427581238689006064270499872),(509,623991300118846952941665255456),(512,326710122738502948880034163708071736770591),(514,1085496717980950733),(515,1139527816330846322),(516,995413179554685074),(520,34155733486830477442940945),(521,4868318102952823195200553453092895),(523,37783396492986988307603485),(524,15052993577442018517068),(525,581898317464849823625718743178),(526,76171477279255116050219122),(527,4665429634035850269335508341833760),(528,1058472920454586482),(529,9298244509318174605513),(530,1085491220019675281),(531,12617964804669589348383),(532,23575307942155871548686342),(538,3579060206902842753046),(540,995415378645115026),(541,9298276030114432458866),(548,1139543212648169648),(550,9298244509318241820877),(551,9150643533480057020530),(556,8892398125847945208020),(558,623996741871657929922768322674),(559,1121524415823773900),(565,1010265462141132823407404638240),(566,1080969474289303585),(567,2028466290842674116885172300431366),(568,1032495794575179479080858001434),(571,70730278001254219290083443),(573,8892168412026620747834),(575,76473450479738445626613875),(576,1819512526527094794),(577,2535548817784198423395765091368994),(578,864776895596863519),(579,517249969361716922252418954640481151582236),(581,794823699591872109683300106262),(582,981886983817388059),(585,3579082724898160951313),(587,1067474072664383642),(593,1121523314097250473),(594,6490995069910590485377454237941792),(595,66196068168295132548989075),(596,8892195421527541555231),(606,7932964726946336424000),(608,76171514199764863850987635),(609,16107913306),(610,1017933926738837618),(611,4868253730072366973605221719531568),(613,1040449724912812182),(614,614076294640027436117242904608),(621,6490995069910369124448569723273248),(622,1139534415481004185),(624,31905163512812197951481212663652155414),(626,7505328435577908255056601729613842),(627,123615579794298910191771654),(628,846853145309220564801958363154),(630,118211795902578),(631,118211795427475),(632,120410819158130),(633,990912328974418034),(634,120410953375858),(637,120410684416114),(639,121510733349021),(640,981901281160478835),(641,39881261899389527615105451885873848345),(642,120960977133715),(644,1032479775902164654429017956383),(647,14362820694),(648,71636972158769917806723212),(668,1040449725516537879),(682,129206173704365),(685,1932094823784398874),(689,121510397894811),(695,8117553797862142460051),(696,864778000343506977),(706,623997044324487282061497999474),(707,542278794823679445675146977338),(710,32040223802813787805122570),(712,1139543211641249949),(723,70728027169676516144496746),(729,1040455773166362759),(730,120410952876146),(734,76171477279255118197964914),(741,819734300642762767),(745,1139534414742790297),(749,1062974317032202355),(750,129208120270962),(751,15705358563),(752,15436898419),(753,15705333875),(764,1134986279256858705),(771,132505379938449),(773,72845455256526777952116878),(774,139104060121269),(775,13282160193960348811304),(784,309521584070553912365539541018),(785,29319845736435318991872026),(786,623996742093032377856596467912),(791,940939013525403961419945697309),(792,7416298266895443984529),(801,1058470170803470504),(810,1058458625931321514),(811,9335137989766931775669),(813,1085497268072161425),(816,9187446934790850691186),(822,1819515829223211086),(829,9187564043223227007144),(832,1085496717980836020),(838,8892366595152122929266),(844,134705409843314),(845,1085494517279621265),(846,126035128862779262621941786),(850,134154512908402),(854,13872496542212319518776),(860,66497856869815823421882521),(861,139104933027954),(862,136905641074802),(871,9150688572223633391731),(873,1135041810433212531),(876,859166961513258265664530341919),(881,1008905284121591904),(883,76473450484245341574242449),(886,1116998272918601785),(888,849264650346164774728439889952),(894,106690950599804599530684447),(895,1121528813870399654),(901,27808651527870649867649046),(903,13651153631026661179442),(906,14315123789751604543522),(910,67964488909673283996701188193312374818),(911,3449143),(912,1085496718383653069),(913,3547451),(914,75264155635162102235725938),(916,123709823328401),(918,3481873),(919,1139539913106366621),(922,8782716688776668839248514517295126),(924,3514649),(925,3547417),(928,139103321710749),(929,3383583),(933,3514655),(934,3547423),(935,14499591230488700059682),(936,14362001441),(937,14794739135668052885538),(939,3187043),(941,3186983),(944,3187015),(947,9150449853955188408377),(948,277328793864097631546246447120),(949,131955691233437),(952,9298240006267967611082),(953,36574286156372784414244886),(957,3547447),(959,3416379),(963,15436824666),(964,711649014735487006),(970,3547457),(971,940931153109499728499986358304),(972,9187564045425672847533),(974,9298280541963484291187),(975,9150404801458388541468),(978,1035926881885814886),(980,1040451924875903126),(981,37781108803955435071840278),(982,3383631),(983,11806479192865622065184),(984,3481935),(986,11806461178465904492561),(987,3187027),(989,1080944184179867760),(991,3383639),(993,3449175),(994,3514711),(997,9335174025712856998109),(998,27506087995559712257204238),(1000,837771247731761298),(1003,1116991675178483832),(1008,1053922586415644778),(1010,3579064710499651502097),(1013,86441406191729420733243409),(1015,2398324455051618361358),(1017,1121528814004502732),(1022,26296202859679909463449626),(1023,37782326473739374294351901),(1024,1860050425496748082),(1025,3416435),(1026,3449203),(1031,10604134430),(1032,1116971880478400527),(1034,708168201471382084932696539167),(1036,1135044010866090099),(1037,9298280541963484373107),(1040,16174686381),(1041,11806208973589243494429),(1043,1139539913106604205),(1048,136905372598441),(1049,711652313672458273),(1050,1450155),(1054,37783211921949166198521888),(1060,1121528813870096557),(1069,1013393482733314071),(1088,76473708761179823500034248),(1089,1139539913509396685),(1101,8634089656823047585906),(1105,37783396492986989851140125),(1111,981886983951990811),(1112,9335174030110500823154),(1115,529893348768457662137108791310),(1116,8486322015906839584791),(1119,864776895597092923),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1132,104576695600647841765384221),(1137,1008886590141939808),(1139,1062978720179503218),(1143,94905288935630121780789279),(1144,72846451587902580582596758),(1149,1135006073687965820),(1154,12618117929806504124441),(1158,9150296712870456139806),(1160,1116998272919207993),(1163,1558366973212639306),(1164,5050916748228279694518374927654944),(1169,9335169526508390031475),(1176,1008911880251703329),(1194,132506251952285),(1201,8670987648570161209459),(1221,1103501769634365555),(1225,15704719384),(1226,98967590625448),(1228,139104932503705),(1230,9298167939323516395550),(1232,9298167937122211668057),(1238,1080992018707652811),(1245,554655172533157426116802183201),(1253,1917158),(1254,1966310),(1255,9187564043226246914162),(1257,96768433111182),(1259,1085466478256726161),(1262,12482723894),(1266,777502511240898437642916806682),(1268,120410953269362),(1269,131956496572573),(1270,9335137998015349252265),(1271,16108011694),(1273,126458670014677),(1274,11437373169657520209951),(1276,10551947470165694996502),(1278,3449209),(1280,1860034480363323414),(1281,1058473471284658290),(1282,3088737),(1283,36574286124865180886564896),(1284,710606902247952746125117874198),(1286,36574286084320138514333728),(1287,3383611),(1290,86441553801713007995387935),(1291,708131022280062442320593084447),(1293,118210788794503),(1294,16108011627),(1295,10551947470165694996494),(1296,1008911880251637793),(1297,131955691233424),(1299,11437526296992653131814),(1300,11806479192865622130736),(1302,864778000074915873),(1304,11584848044704326213661),(1306,2629947),(1307,309514328670813196232205615135),(1308,8154325639884241059904),(1309,1139543212648366288),(1312,127558852821175),(1314,1139543212648317130),(1315,19647258394216945615552526),(1316,62870636662092568835793031),(1321,3514721),(1322,2892097),(1323,1445708812874547232),(1324,1139544860908806325),(1326,1135044009322422387),(1327,8892344039759516262423),(1329,3383643),(1331,9187523489386238115992),(1332,2580767),(1333,1134987379708313724),(1334,594245071879327059109264850984),(1335,139103322218696),(1336,2629943),(1338,284752808613717738307371589654),(1339,16926990787607296603275286),(1341,26599578080272879938953242),(1345,1062978719373934731),(1346,139103053766856),(1347,9150593984536427307062),(1348,12483174458),(1349,3416445),(1351,9150593972441799458873),(1352,16107421726),(1353,864778000343236641),(1354,16107700288),(1356,29319845722916825407553568),(1357,126458267320520),(1358,34758831188952601950732314),(1359,309512515282083774287235506190),(1360,1062978720179241074),(1363,130306826453197),(1364,139104932921458),(1365,9335137998015349203089),(1367,1085494517078286505),(1368,986403230916870298),(1369,1085496717511073962),(1372,15436333086),(1373,15704768542),(1375,15705260122),(1376,9298212941231439749181),(1377,19647110820264355939139598),(1378,128108541436114),(1379,708156714351824009264122552334),(1380,1121528812528042168),(1385,8892371089404626256008),(1386,129206173802669),(1387,284755830743754298146871984154),(1388,3383667),(1389,1445719259778662450),(1390,12986944727088460570656),(1391,1116998273120780461),(1392,7084382987553988771984),(1393,921139219441970303187357958226),(1394,1139547611365736648),(1395,986406530055766216),(1396,2332704912893443004169322554933270),(1397,3039543),(1398,7674750867052342616200),(1401,206716307021912),(1402,7870367244415686452791706793541649),(1403,8043744286519219970071),(1405,9298275992726473170974),(1406,9150639008432972570679),(1408,19647221536763092773609498),(1409,10551803340134145040398),(1410,1139547609620979900),(1412,129207784136843),(1413,8892393616199057277072),(1415,1139543212648317098),(1416,792352958149339777467081490464),(1417,1139544862318485724),(1418,7084369466306188484638),(1420,66498483964537087903039633),(1422,139102986403957),(1423,139104060407989),(1424,11585073225236054728730),(1425,1085497268072218825),(1426,66196547657538609962229900),(1427,986399382491603098),(1428,26297162157915291007500302),(1431,139104597278893),(1432,1058469622188712090),(1433,123709890977992),(1434,76473708734155476956676211),(1436,12987052816778924843040),(1437,990912328974876819),(1441,9150670557827942711496),(1442,7084401006900703273116),(1444,8302025743299048464534),(1445,121510196510920),(1446,1135044010866016371),(1447,12987052816778589241376),(1454,986374640459890766),(1456,1017933926604423282),(1457,1139544861244612796),(1458,16712106153),(1460,1085494517749383337),(1461,10551929440923711389721),(1462,8302021227051413110817),(1463,1085494515601842257),(1464,309504657042854804172140847118),(1465,127007620407462),(1466,1099007517198532722),(1468,544759813427198308464242081834),(1469,1053963273782313164),(1470,16926990841650492131688462),(1474,73752592532275843088703636),(1475,36574175444400737622622240),(1476,1121528813870252208),(1477,240186967199484584104573526038),(1478,132505110650929),(1479,113647919311233919278841905),(1481,14020088512500852293692),(1482,29319698112917294823981078),(1483,29319698112917294823981070),(1484,36574286124867380446691360),(1487,131956831895610),(1492,123616834470152191827386402),(1493,284752505349182113926925770781),(1495,16926990841650492131721238),(1496,26599578134303431016497166),(1497,10551929453568162258958),(1498,10551929453568162258970),(1499,12987052816778052313120),(1500,132506990485680),(1501,15705309280),(1502,127008022667399),(1504,15906644173),(1505,9187577554025263587538),(1506,37782916774043986778521632),(1508,132506251952273),(1511,1121530463809020113),(1512,10551893412126692392977),(1513,8892366595151787335794),(1516,9187564043225106022514),(1517,139102986379445),(1518,1139543212648267957),(1521,139103053611165),(1522,14430126215),(1523,8154420235271450837128),(1525,1139543212648112304),(1526,1139539913509404845),(1527,139104932823221),(1529,136904701657257),(1530,36574286156395326617550880),(1531,1058472916629209118),(1532,5903647235703502340231),(1533,8671014676764995158130),(1534,62870636581025026764054663),(1536,9335169523761758765171),(1537,136905574195431),(1539,810742502202245148),(1540,34760233285634986286137366),(1541,1139547610761887858),(1542,136904701190297),(1543,64987437370481044064665735),(1544,1008911880251736097),(1545,12618090910408166268950),(1546,1711502556964552764),(1547,277331515939561726010775109666),(1550,309521584070535900715876286496),(1553,287236849089221411937397956634),(1554,995415928602190022),(1556,1135044011469906035),(1557,3514715),(1559,139104932528309),(1560,16913350780),(1561,1139540462795399282),(1562,1062978719844090065),(1563,1139540463198052466),(1565,1080962878159519856),(1568,1121528813870227632),(1569,15101173963),(1570,116009685147786),(1571,8265123235304366096417),(1572,15704965174),(1574,1008911880251097121),(1575,596758433233301074223644999712),(1576,711654509138894875),(1577,72845344589573134576918664),(1578,16174686377),(1580,121510666264714),(1581,8855274888140710928435),(1583,16913399932),(1585,1058466873409249419),(1586,16174686353),(1587,1540340479806816278),(1590,14020088505352482938909),(1593,1666456664415027250),(1595,11806479223652350337056),(1596,123709890822301),(1597,819754099772031030),(1598,981902930495455347),(1599,1040451375120064627),(1601,277330306866150144393750085666),(1605,1085494518957662409),(1606,1139531116678127770),(1609,129206643695786),(1612,126035128903319903525101618),(1613,57128423418805974448898184),(1614,120960977551507),(1615,1139544860908757149),(1617,1044962122311000233),(1618,309521584070535900715809177632),(1622,70728027219221609805037674),(1623,4543735176413940246811616043212814),(1625,1139531116342476954),(1626,9298212975316300472413),(1627,616564261504849560192244039702),(1628,9150670557827942441133),(1629,1008921229120831632),(1632,1139539913106628796),(1634,8596943934656875757704),(1638,66499000698567076326113426),(1639,8523382168583935721586),(1640,475423383278404302773246763041),(1641,1053941280395296874),(1643,11437499272096421175334),(1647,129207784546474),(1648,12617969311018801094687),(1649,837756402579759239),(1650,837756402579128347),(1651,8855274911783164182555),(1652,131954280882240),(1656,26296202859679909463449614),(1657,187),(1658,1121530462801936498),(1659,837768498281513018),(1660,810742502202261534),(1661,864790096045736000),(1663,9298244509318241452204),(1664,9335169526510873321587),(1665,1040455773099180166),(1667,1058473471284396146),(1670,1139539913509036205),(1671,1085495068646342832),(1672,8265123232005697019962),(1673,1139543212648366256),(1675,1139547610761625714),(1678,52174531574135881825911143057186021425),(1681,123709756276893),(1683,1085496717980590253),(1684,990912328102027403),(1686,66496823744058005826723980),(1687,139103321661585),(1689,124257230561394),(1691,9298244509318174744777),(1692,6789217058629136621704),(1693,1121528814205984944),(1694,12885426230),(1696,128658296782878),(1697,1035951623783448776),(1698,139104932921525),(1699,1058472916428152946),(1700,120410952753266),(1701,139104932765865),(1705,616566986052654815771297906832),(1706,9187500967539676381337),(1710,702640713217220636),(1711,9187537021625127215218),(1714,12802603403636021887036),(1715,626472622171607639805522198643),(1716,114852565094406981922807837),(1717,9298240006267967209642),(1719,9150688560678224183411),(1720,6715326496793754263686),(1721,8892389116999019921579),(1723,124806650757288),(1724,98967590600871),(1725,9150566931049000927325),(1730,990912328102273181),(1731,76171514195249168588603507),(1732,1040418382992457758),(1733,11437499272096421175318),(1734,98967926169768),(1735,98967590600782),(1736,9335169526510470668403),(1739,74962293205176722878677106),(1744,1139547611097522345),(1746,8265127751551800180850),(1747,11437373169657520111647),(1750,11806208974138932191257),(1751,94911671576630870917136428),(1754,13282160193960348950568),(1759,1058470171944280203),(1760,1324114368828596230),(1761,136905372786872),(1765,8043744285425212391538),(1766,128658297012282),(1767,8338896710697806643314),(1768,1053963273782337650),(1769,990912328974811250),(1772,1116976276981882958),(1774,864778000343892001),(1775,1085494517279613073),(1777,15101198369),(1779,123709286514833),(1780,9335137998015349260457),(1781,139103993348269),(1782,9298275989428407902297),(1783,1134992874514653262),(1784,139103321694361),(1785,8634085152670979055647),(1787,869295894763380881),(1789,284753715345052498618726211606),(1790,9298140900131283918875),(1791,12765664863547799822362),(1794,11585046203638290464813),(1796,7896044216647773003834),(1797,864777999538044961),(1798,8043618171438351753274),(1799,9150666047630171045977),(1800,123705326968925),(1804,138554170458236),(1805,15436873824),(1806,16913318012),(1807,1035907084434268175),(1809,8486484127351483146333),(1812,131956428505167),(1814,159),(1815,9150593984536695742522),(1816,981871590654828571),(1817,136355549855864),(1818,9298240006262598221958),(1819,864778000075071521),(1821,183),(1822,1139531664151781490),(1823,56825306493165181198278796),(1824,1139531116342124698),(1825,8486367051903113371681),(1826,58034269170230913495998497),(1827,1139543212648005808),(1828,9335169515515353694236),(1829,9187537018878160076914),(1830,8855301933380123099169),(1832,15436562490),(1833,118210990121095),(1834,7084401006901038776476),(1836,7932820613957418115208),(1837,118211795402866),(1839,126458267345010),(1843,1053963273782313099),(1844,1035948325248606408),(1845,7859263322892843270280),(1846,309521584070553915114050027549),(1847,990912328639283339),(1848,193),(1849,132506251927705),(1850,97024930938033243708383254),(1851,309521584070553915114385768480),(1852,8633787881006215995425),(1853,968389382095683719),(1854,131953878229050),(1855,16107651130),(1856,123709823377561),(1859,616566985868164850988013240472),(1860,123708481208477),(1861,16107405340),(1862,126458267320529),(1863,8670960626972396986483),(1864,11806208973589243486237),(1865,15704997946),(1866,15705047104),(1868,14429577351),(1870,9297870661063897899023),(1872,8855419042361449373723),(1873,277331515939638287204440408098),(1874,8043645194133748531233),(1875,8634085138376321482785),(1876,284752808613717738307371589657),(1877,309512515282083774287235506198),(1878,309519768837001462063827255318),(1880,9150666030035837517881),(1881,1000285777286429109445917474850),(1883,76473450466227096385020080),(1884,96718677800160054364004384),(1885,1135026959375114318),(1887,16644882552),(1888,131953609793590),(1890,16107618358),(1893,9298023808194401697969),(1896,435807790716356108556700885127),(1897,7932964729695451136033),(1898,10469908508),(1901,614091105937131996633853861981),(1902,15100780689),(1903,132506252435616),(1905,37781108803955435071840270),(1906,76473561187229983072297136),(1907,9187564043226314358957),(1908,217903744039531901117022855194),(1910,9187564043226314358960),(1912,1499200),(1914,623997044324473749823011897524),(1916,131951596527640),(1917,16107372568),(1919,136352327991353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd440df83a71151 0x1efc1ef84b50a52 0x204c3bd87230f5a 0x1b84234815d103e) (w 0x18f41b78d330ad6 0x39ac2a08009186a 0x185433e815117ce 0x10cc01a82090c0a)) (q (w 0x180c37f85ff0ea2 0x3b4401f83f50b66 0x29243038101096e 0x15c400a836703a6) (w 0x26c12d82cd050e 0xbac03783f900fa 0xec028866501f2 0xd671685bb189a))) (q (q (w 0x34e426c836f0769 0x1d9a071c4ff0ace 0x137c60483b5060e 0x4142a080e31d4a) (w 0x2450d80390ea2 0x181430a85f50412 0x18ec31b86831a76 0x1f401a85d90bba)) (q (w 0x3b4426782cd07f2 0x1bc01f8a4904b6 0x3e4175809b07ea 0x74c62686650076) (w 0x16ec00a836700a2 0x22a200ace2d0ae2 0xb2a01ac93703ce 0x79c4b340398af2)))) (q (q (q (w 0xbac68940519186 0x38e1cc815a80df 0x39120a0ce3b00f9 0x30c524814380ee) (w 0x26c2b88e3703a6 0x19ea0a6c5bb1442 0x54660182710d96 0x6fe71b84ef0029)) (q (w 0x3141668d7304c9 0x72630a825305ca 0x3a940bf84ff0add 0x150400a8c4d0072) (w 0x18543a880511a0e 0x10b40df82531bd2 0x10c08080e30412 0x38dc51082e50ae2))) (q (q (w 0x313201cc5bb03a6 0x38e72185bb0cd6 0x331468940398072 0x129c1fa83e8837f) (w 0x7de2168243048a 0x26c0fb847d0071 0x314c08081bf012e 0x288417285710086)) (q (w 0xe62dd81d31c6e 0x74c01c81c901c5 0x38dc2dd8a210086 0x4ac0a180bc8073) (w 0xe472c81530136 0x15c471b80430202 0x74c2dd8a2105ca 0x2884303814c8073))))) (q (q (q (q (w 0xacc218409b8b76 0x10c62980390c0e 0xb945108e370ae2 0x2a0a01cc5bb03a6) (w 0x316c49740e38526 0x5cc31189528287 0x42c5d7414d8782 0x38743358e22837f)) (q (w 0xd0c60141c99d76 0x66475d41f79b86 0x6fa129c4c30af2 0xcea138c30706f2) (w 0x82a159cb21146a 0x69c5db82cb816a 0x23e44e4874b14a6 0x2d40e343098af2))) (q (q (w 0x2b742e382b5095a 0x1b72187c74b14a6 0x1e4c40e840f1906 0x2f744a74323861e) (w 0x195a195c5730af2 0x2da21a8c3e317c6 0x1d8415a42f785ee 0x255c0b9893686bf)) (q (w 0x244194811c86cf 0x4760d38a1f13f2 0xb7616f82dd1441 0xb7e095803f0681) (w 0x1a9204dc2eb0135 0x21c2194c343066e 0x14b40e6433780da 0x88a1d3c24f06f3)))) (q (q (q (w 0x305a08dcc790236 0x39ac29942238542 0x2a1466641038206 0x27a42da843d0246) (w 0x4ac02043b589ea 0xb7616e803a8083 0x316062849f0179 0x10c4004843f15d9)) (q (w 0x303a1e4c07b00f2 0x175451043e983a6 0x38b473881d307d2 0xfd62ea893087d3) (w 0x38b473881d307d2 0x39c40e983f487d3 0x6ac02043f59c5a 0xf22020c5cf18f2))) (q (q (w 0xb7c0ac81530202 0x4ac0208a21007e 0x39c40e983e907ea 0x175460840419c5a) (w 0x38b473881d30082 0x6ae72189b48083 0xea201ac0351281 0x24c41d4c3611dba)) (q (w 0x28847448ddc8793 0x118c7168e7103a6 0x3b741b040418082 0x39c4020803f1262) (w 0x39c41d440419c5a 0x10e473d43619c5a 0x4042e8859518f2 0xd840958153000e)))))) (q (q (q (q (q (w 0x4ac081804103a6 0x10400381d306c2 0x9e416e8008800f 0x10c406282df02b2) (w 0x54c0808e991ca6 0x304449880410256 0x1c0e98e711442 0x5fc2b440079c5a)) (q (w 0x34a41cf404189ee 0x39c460880070082 0x10f43038466818b 0x199470d89b90c26) (w 0x31345108931008a 0x26c01d41039ce2 0x2884081866501f2 0x13fc2cc8e71189a))) (q (q (w 0x26e7388c11018a 0x48c07d863109fd 0x304449880c50136 0xaa04dce711442) (w 0x48c27b817f01fa 0x39c460889310016 0x14602889be8057 0x11405e82e30075)) (q (w 0x11d407f81010862 0x167c03b806100ce 0x74c0158051073e 0x28846088931000e) (w 0x3b2a015c09b1ce2 0x1dc03581b501fe 0x2f422d8c2500c3 0x2c942188045017e)))) (q (q (q (w 0x74c03b806708ea 0x39c45108c111262 0x11472c40bf8dde 0xce40c840c589fe) (w 0x13dc07880c50366 0x74c05f839f01f6 0x28846088931000e 0xe7a05fc6ef1ce2)) (q (w 0xac05f818302fe 0x1c7388c110136 0x16540e985d08057 0x2db205fc02b0137) (w 0x38b401580bf1ce2 0x2fe08d85d08057 0x31654886650909 0xe1c7168e710659))) (q (q (w 0xac0e980be81e3 0x39c471680f11bba 0x127c6968500817f 0x134a078c42f0936) (w 0x14044c5842f1626 0x23bc4ce8b9281fb 0x202456c8723104a 0x136418386ab0d2a)) (q (w 0x40e1e08533049e 0x1dd445a877f11dd 0xddc1838d8b002a 0x414091852d01ae) (w 0x311c01a89310206 0x38b4028807d0056 0x193c0a841039ce2 0x46e24e843109a6))))) (q (q (q (q (w 0x181c40d810100d5 0x1940a289ba8257 0x126c649806b00c2 0x30d42ed812b09a6) (w 0x304403b893103a6 0x14b41cf80d71442 0x40c104811b0246 0x1c223802b1c76)) (q (w 0x2fc738893108b6 0x3b428040619c5a 0x134c217806581e2 0x184299824f0f3a) (w 0x24c40e981030412 0x116c00384471822 0x2fc738802b1c76 0x2fc626828f1c5a))) (q (q (w 0x30d2030ce2d1ce2 0x46c3978c0d1aee 0x1daa078cbe31332 0x17d460083ff00de) (w 0x3a9c0788c350bba 0x111c6268be30cd2 0x3044510845b000e 0x38b405f8e711262)) (q (w 0x192c269406f8056 0x19a4753806f093a 0x39c47168c4d1c76 0x18605f845b00c2) (w 0x92c54783b91539 0xb3407e879d00ba 0xbac03e84ed0a2a 0x41c0b98607099e)))) (q (q (q (w 0x14bc45a89b907f2 0x5414980970a6e 0x19a40d58ea70076 0x24c40e986650cd6) (w 0x31340158c47006a 0x1c1cf807700c2 0x38b405f8a211822 0x48c29b406f9ce2)) (q (w 0x2fc498806100de 0x33a2030ce711c5a 0x181c0308c4d1ce2 0x39c471680bf1442) (w 0x3c6738838480df 0x13bc07ec0151d29 0x39c4498895901e2 0x2fc030806f1c5a))) (q (q (w 0x6aa037cde300c3 0x38b405fcc4d0cd6 0x502081ce7100de 0x3b458c411b860e) (w 0x3ec27785330862 0x1904753412b8246 0xcfc00782af0cd2 0x55402180ed035e)) (q (w 0x48c0e98e590a66 0x38b47388c4d01f6 0x10c403d84a1092a 0x18c409584ef18f2) (w 0x3e07d812303a6 0x74c00780491441 0x48c71680071ce2 0x38b473881231da6))))))) (q (q (q (q (q (q (w 0x12640d8e28801f 0x124104811b0c41 0x313462381e702e6 0x14401a83c10ae6) (w 0xac0258c7f17c6 0x38b40378c110206 0x5455d40499ce2 0x40c0078049116a)) (q (w 0x1267388e2d00de 0x3c02480fd12b1 0x1260818e7100de 0x11b203dccd10075) (w 0x39c40378c4d0cca 0x199462640ed9c5a 0x1a1c0ca85108237 0x30a0a2c2f10c16))) (q (q (w 0x54e0d8819518ca 0x54c07f82f70019 0x1840e980ed028a 0x1c007839f00ee) (w 0x38b40378a211822 0x40c01580491ce2 0x33cc7388e2d0792 0x16ec7168ea6800f)) (q (w 0xae07d815a801f 0x56401685a70275 0x1c1f680bd0056 0x334c1c982f30086) (w 0x74c00783dd07b2 0xac0d4815a8057 0xf7466983930086 0xae00781d307b2)))) (q (q (q (w 0x1e4669838d0425 0x3c015821903a6 0x554656813a805b 0x38fc6fb83ed01e6) (w 0x74c6fb8cd301fe 0x3c0158219000e 0x18c3f04043805a 0x1a92024c0c317fa)) (q (w 0x251c3e881191b16 0x24b40bc81811176 0x2fe401e406186de 0x1aa403087e1007e) (w 0x1f743bd89fd0dbe 0x12425b85c30fc6 0x38fc0dc85730ac6 0xdbc01683ed03a6))) (q (q (w 0x1d441cb89d90a82 0xe3466982ed000e 0x3c01582190086 0x31c303825e8093) (w 0xbb40248101029e 0x74c021838d19a6 0xb4007802b0432 0x1a94318825c8087)) (q (w 0xdbc1cb838d15d2 0x158c2b983ed125a 0x4640aa8e3f02ba 0x3ac07288bb1352) (w 0x38fc4a3817702fe 0x10c07d817d01be 0x1d440e9802b005a 0x3c1f6892d000e))))) (q (q (q (q (w 0xb61f888ba8057 0x3c015887503c2 0x21440f2802c8057 0x39e2015c00f0056) (w 0xae007802b07e2 0x1722016c0e70901 0xfbc20c85290896 0x6c1ad40438b06)) (q (w 0x4643a181931766 0x12608285b48037 0xcea030c42d199d 0x1aa43ca87070772) (w 0x18e2e48a070fc6 0xf4437084b71719 0x294c3c588130b92 0xd346c587790326))) (q (q (w 0xac5c389d50dae 0xf42037ce7112be 0xac3c58813171e 0x251a05ec6d71ce2) (w 0x183a037c06f19e6 0x251c66b82670bde 0x1a2462a8cd314b2 0x276c155808b0fe2)) (q (w 0x181422884b70912 0x1ab42e486a90d56 0x27f452986df0dc2 0x1e2c3c787930326) (w 0x2e1c4ea85731386 0x30e738895f0056 0x294c05e84b70b91 0x31e01587790326)))) (q (q (q (w 0x1aa42f888010179 0x18c383816b096e 0x335c13187150eb6 0x31c4e188e9060e) (w 0x257c0158b8713aa 0x2f6192834d1ce2 0xff443a810b1175 0x1a2423281570076)) (q (w 0x2f6c32b8349096e 0x2f44a38a5900c6 0x257c0158b8713aa 0x2f616781051ce2) (w 0x12dc62784970cb9 0x136c3558185140e 0x2f44ed8cb51582 0x2e1c4ea8573048e))) (q (q (w 0xcec15183b900de 0xd3406183d112be 0x2f6738802b0dae 0x334c0458cf309b5) (w 0x2e1c4ea86d70186 0xd34738895f0056 0x18946c240bd817a 0xac65a8ac109b6)) (q (w 0x31e2b98e7112be 0x2204383851f02ad 0x22ec0858875018e 0xa0c140803b07fa) (w 0x15cc3448b690c3e 0xd341e882cf020a 0xac19d83b90dae 0x276a063ce7112be)))))) (q (q (q (q (q (w 0x12dc50386ab00c6 0x27542b980bd018e 0xac061806f170e 0xf92037ce7112be) (w 0x185c54240bd8cd6 0x31e15e8aa90187 0x256206fc4a30075 0x12dc62740cd819a)) (q (w 0xc1c2598b7c81d7 0x177418c40ed9d52 0x15cc71e812481e7 0x7744fe8af28203) (w 0x40e4fc81730e8e 0x17220a2c24b0401 0x282437e81c7095a 0x1f0c0eb8526829f))) (q (q (w 0x9aa0a9c9fd0e3e 0x1cec1ba8b6b02e2 0x23344a187950e9a 0x37ec3e3891b126e) (w 0x9aa0abc10d1826 0x5bc39c874b0f16 0x362c5d787790326 0x249449f8375060e)) (q (w 0x55c46e89a512ae 0x13645d8410d821a 0x19ec3328c3a82af 0x137c49f41599b1e) (w 0x5de3498691060e 0x362c0bcc4031a39 0x8ec1de8af482fb 0x71c08b80e7062a)))) (q (q (q (w 0x1f8c3ca874d0f6a 0x1f942e4816d02de 0x24a42e5883f097e 0x24da0c0c9211192) (w 0x464717893b029e 0x2d3c05584288307 0x740b6816f081e 0x29d45d7878f0fba)) (q (w 0x263437688b702a6 0x9c08c814f11aa 0xf545a7401d860e 0x6c1a540ab8dfa) (w 0x2ea43d780e10f16 0x1c2a00dc3c1060e 0x5f43d7416382c6 0x5f63ca877b0e46))) (q (q (w 0x213a0c2cbdd19f1 0x37ea0cac92b0fd6 0x199c4ec41a98232 0x199c49641ab93a2) (w 0x6be6a088b90232 0x26449288d91109 0x35ec08c81628363 0x109a0b1c933113a)) (q (w 0x30ac56381b10966 0x2024403874d0f8a 0x137c0b186ab0d22 0x3240d488848363) (w 0x6a62be857f1c1a 0x1f9c0d48d651bfd 0x12341a385e50492 0x58e26f81630362))))) (q (q (q (q (w 0x228c15980991109 0xf0461141a98782 0x260048d028363 0x6d61e085090e89) (w 0x1724225802301b1 0x294c2948ce106b2 0x1bc42c1816f0326 0xdb4128878b0f26)) (q (w 0x8e1bb83c11d72 0x24ca0ebc2eb043d 0x247448d8a870302 0x2dc442b41818a1e) (w 0x108a0f0c94d1182 0x15cc27f85c7096e 0x260c46a802283cb 0x31247498119029e))) (q (q (w 0x203c17a8e9507ae 0x4640388920829f 0x8e2a0802280e3 0xbea07bc0f702d5) (w 0x3d437386cf048a 0x80632589231c8e 0x84e2c88b1f1aed 0x24cc4f383c11641)) (q (w 0x2f24254421992ca 0x7bc287421f83a6 0x39cc4374247942a 0x255c0dd813703be) (w 0x26f418e8622826f 0x2eec65a862284bb 0x69c2a4830e84cf 0x1d0c52985c50642)))) (q (q (q (w 0x33dc3c587930656 0xec04589ed03a2 0x19a44a388cd1286 0x15342a48322834f) (w 0x2e641e383cb02e2 0x1aac2bc883d0c46 0x246c3b381a7129e 0x250c4668937129a)) (q (w 0x5c633785ed1282 0x27b40458edb0fad 0x26f41eb89330c46 0x22c44241a78076) (w 0x15ec5ee8213180e 0x84e32586230ae6 0x143c4498c7f06a1 0x22c09e83bf1aee))) (q (q (w 0x27b410989270566 0x4f60b9803b0632 0x2d426c808f0f99 0x1534237820b0a66) (w 0x41408881150a1e 0x15d45d787fd00de 0x3124311830706ee 0x4f45dd88e91386)) (q (w 0x2c7a037c1730cd2 0x192c4f68cfb0ae6 0x256474a808b0c46 0xec0d3806f123a) (w 0x1be71d817102e6 0x103c66b826301ed 0xeec18487930ef2 0xddc1598baf077a)))))))) (q (q (q (q (q (q (q (w 0x23e44e48935060e 0x3de0b986230af2 0x249c09ec3c10565 0x3de0b980f7137e) (w 0x259c105c5790c45 0x97407b821392b2 0x38ec0b8817300de 0x12bc594406f8bda)) (q (w 0x46436c855f0962 0x137c0b983f900fa 0x1c3a880350412 0x1be01d81bb00de) (w 0x1e2c420874317a1 0x2f7423f83aa81ef 0xc644f6808b1aee 0x1b7c3f68db482e3))) (q (q (w 0xb544fe874f0dba 0x2b0c3a3830105a2 0x21040468bd10fde 0x39cc432885b1dba) (w 0x9ae46689430cde 0x9ac4438e0d1cd9 0x1d9c0b8894f0d56 0x24dc4a689471236)) (q (w 0x1bc01d86690bda 0x5c4499426b9c76 0x17dc166427987ae 0x2b54689847d00ce) (w 0x1c2463d8b45055e 0xeac04c847f17ba 0xc644f68d0102e2 0x39cc43a40678c96)))) (q (q (q (w 0x312457e827107ee 0xec334827900ce 0x35ec258855c80cf 0x1d2c6158e73143e) (w 0x864173878510f6 0x5cc4b2893313ce 0x20bc3a6811c82e3 0x58c0d48d6909c6)) (q (w 0x2644648935110a 0x5cc334838106ee 0x221402a8a9e823b 0xacc20588c9126a) (w 0x2eba0b1c173068e 0x58c04c830714be 0x5cc334866f023a 0x39cc444409982e2))) (q (q (w 0x259c138841710ce 0x19c0b88099123a 0x17b471d826b02e6 0x6ec037821f00de) (w 0x25040c1850e80cf 0x1ac03b810680df 0x124c6cb8841012e 0x93c21081050246)) (q (w 0x4432806f0096 0x188c0ed815d091a 0x1d9c079894f0af2 0x23344a689471236) (w 0xec33489411286 0x396a000c0671c76 0xbd4128850f020a 0x12dc20380630772))))) (q (q (q (q (w 0x18545578b691d6e 0x4940808cd3064e 0x31243118afd0ae6 0x69c6f98bbb1d2a) (w 0x38ec01d866901e6 0x1ae000817300ce 0x1de493820b1269 0x92c12783791b9d)) (q (w 0x17740ee8a771342 0x143a04bc9c9137e 0x2660828119049e 0x5cc04c8eab012d) (w 0x19a4133409786ee 0x40404b82128203 0x5cc035825d00ee 0x60338e3b0002))) (q (q (w 0x3a443c58743048d 0xee42038d0e80d7 0x334c19381330c2a 0x16a47398e3d10ea) (w 0x5cc045806b112e 0x39cc44b406b9d26 0x3aac54f885b00aa 0x1ac61884db0782)) (q (w 0x23a46248afd02e6 0x40028e951d26 0xec334866f1c76 0x2f244db400180ce) (w 0x3e0e980f3001e 0x328c6bc80e90681 0x2c402285bd09fa 0x1774693842d0c26)))) (q (q (q (w 0xfc074813a80d7 0x3fc21d815b02aa 0x2fec30a8dcb089e 0x3a9c2ee8d2700d6) (w 0xcb400381d31262 0x12a41fc800f1792 0x6ec033800103a6 0xd42000c03b0cd2)) (q (w 0x2bdc12588910996 0x362c66b8a31020a 0x35dc3c58193141e 0xc6404589ed03a2) (w 0x3e4928377060e 0x5241a583ef090d 0xacc22a850b1516 0x283441e878d022a))) (q (q (w 0x3ae475683c1037a 0xddc00789b10d56 0x269446e83f9124a 0x311a007c9af127e) (w 0x35a033c1bb026e 0x108422e824b06f2 0x64c2878359049e 0xddc04c878b0046)) (q (w 0xfe41e089250676 0x1407989a31362 0x2afc4d78067001e 0x23744d2893f12ae) (w 0x263a000c03b0002 0x24ec4c689211d72 0xd4c5f1400f92a6 0x13c1008709058a)))))) (q (q (q (q (q (w 0xd446b740238c96 0x178c6458be30e0e 0x22fc28781050046 0xacc3fe8baf0772) (w 0x263449086ed060e 0x6ec4a9893b115e 0xef475940678002 0xc540738af50f6a)) (q (w 0x19e71d806680d7 0xf041fc82b31241 0x22bc4c6898f0076 0x19c0dd89531276) (w 0x38f46bb40678002 0x18cc17440778b22 0x4944468b011d22 0x28c6ec4097930e))) (q (q (w 0x2abc25b8eb700c6 0xc9c6c78b690c2a 0x26344c080971c7a 0x12c04580f30076) (w 0x2dcc344409783de 0x101c19782cf0c26 0x1e2c12583b9081e 0x1d0c53b8251111a)) (q (w 0x143c50a8119035a 0x38ec49086ed012e 0x6ec4a9893b115e 0x260204bc0670002) (w 0x1a744468ebb1ce6 0x298c54589870c5e 0x1e344358099141e 0x3c0998eab0f16)))) (q (q (q (w 0xf0471d89210dda 0x254c49d88af131e 0x25c03380010376 0x1212033c00112fe) (w 0x6ec5168c4d1ce6 0x60338001012f 0x29b2033c66513bd 0x1f94139854d05aa)) (q (w 0x146402e40a3811a 0x14cc63f812b0a02 0x28c429805d841a 0x188c2b985750aee) (w 0xef41dd81050a1e 0x1ff443b83b904f6 0x50c28182b30736 0x5cc0dd892f1d62))) (q (q (w 0x28e332800100ce 0x9cc20880850595 0x2f8c02e884705b2 0x263c2a6810518fe) (w 0x21ac1dc88bf0a1e 0xe7409e8b87175e 0x1bb418382710566 0x260c46a898d1242)) (q (w 0x5cc0dd80a31312 0x1760008e3b1cfe 0x174051ce291301 0x17600084c30002) (w 0x14cc26b8a2300c9 0x174c1088d2f18fe 0x9ec4f081050a1e 0x4f41cd87fd10ee))))) (q (q (q (q (w 0x3ac40a185030566 0x38ec73f8173125e 0x19c332800100ba 0x37c44c740658002) (w 0x9c409e88bf10d6 0x1944c689210566 0x471d8e7f02e6 0x17600084c300ba)) (q (w 0x17400081bb08d9 0x1740dd811a80cb 0x6c44c740f380ca 0x28b47058d2f071e) (w 0x6ec54481730cca 0x1f426180070ea2 0x403280f31c76 0x1760008a9500ba))) (q (q (w 0x29dc707824b074d 0x97c04c80d70206 0x26e471d892f1d62 0x2a44ef89ab1292) (w 0x87402e80011d42 0x1994032c05d0002 0x14b412581cc8153 0x2641278dcf14ee)) (q (w 0xe74287825f053a 0x26344c089210dda 0x38ec0dd80a9115e 0x874000805d00ca) (w 0x143a032c05d0002 0x19454a40a9873a 0x38a462640658002 0x17400081bb000a)))) (q (q (q (w 0x1940f3825f00ca 0x454a405d8002 0x160c2e3400180ba 0x2c94303405d8972) (w 0x19610680790c16 0x32ca079cc8d1801 0x2fac2188ee50a2e 0xfba07fcd911c8e)) (q (w 0x21340e18bb70696 0x1d0c52985c71072 0x1e4c2568091011a 0xf043d78a470f16) (w 0x40e12480da8203 0x1bd437b8c771d45 0x1d143a18a8b0f16 0x294c0978bdc820f))) (q (q (w 0x27b4012879319ee 0x11a42c3411b83a2 0x294c21985c7096a 0x1e4c13785370f5a) (w 0x2b0c20781050f16 0x171c50286dc823b 0x15341e384831906 0xfac3f84123940e)) (q (w 0x6f441e81258c1e 0x47416882d50246 0x1aac503806f0a9a 0x250c00085ed129e) (w 0x1d9c48d894d119a 0x250449d84bf011a 0x47408d803a823b 0x246c4a08841097e))))))) (q (q (q (q (q (q (w 0x19bc000893b129a 0x39245ee411b9c76 0x215c40887d707a6 0x357452b81d0823b) (w 0x1c242b9859f110a 0x48e32583b9077e 0x357459183510021 0x143a008c4b7097e)) (q (w 0x171c5a7857301e6 0x714581815d0022 0xacc0e083568023 0x3ce2e5830706ee) (w 0x2484095c11501cd 0x3440b788d50cda 0x3cc52381c50022 0x1e4c3a1819314a6))) (q (q (w 0x17b4091840d0f16 0x474325866f0c52 0x32bc2cf8bdc8023 0x260442586e3011a) (w 0x6ec4f682e10022 0x2c2c167811b1c76 0xec0008d910c96 0x1c9c14f80748023)) (q (w 0x2d41d080ad00ba 0x5bc507872d14a6 0x291c3c587910f26 0xf4c1e087af03c2) (w 0x20444f38307097e 0x6ec47a893310ae 0x2b424885c680eb 0xd2c3968a530616)))) (q (q (q (w 0x1e443c9854d0a92 0x2b0c20781e3022a 0x21642fc837704e6 0x2b649a88f91392) (w 0x1ee410787e70205 0x9fc18582ab046a 0x5bc2c085e907c2 0x2e4c37a805d176e)) (q (w 0x2b645458a53038a 0x1e2c3c687930e86 0x2b41e086ab0f5e 0x4f40e08100815b) (w 0x1d405685cb1d3a 0x5b409540758376 0x19b45078057015b 0xc1c09e8ead0782))) (q (q (w 0x2484376898f0f16 0x1d446a898d001e 0x15e00085570bda 0x1c543a580b50111) (w 0xb440bc83710f0a 0x454016407585aa 0x1d47568a370113 0xb440f0816f02da)) (q (w 0x215c40889e7060e 0x6ec4e388f51266 0xdec575816a80eb 0x13dc53540b58ebe) (w 0x39c026826f0a66 0x4140888115016a 0xb546788b7d0a1e 0x2164183837705a2))))) (q (q (q (q (w 0x17b449a88f91392 0x13fc63188ca81a3 0x9bc299843d09ee 0xdf460e40f38a6e) (w 0x22140798181150e 0x41c5e88b03020a 0x232441f82d105aa 0x38ec33786290002)) (q (w 0x406355811b0782 0x89c14d83eb0169 0x20f42f3826d08aa 0xddc0de8a37183a) (w 0xf043558101060e 0x1d400085ed01a2 0x46c008866f00ae 0x3ab2068c6291c76))) (q (q (w 0x3a741bb813d0382 0x1d40dd80d10b96 0x46c008866f00ae 0x2b2068c6291c76) (w 0x4f4756866d02de 0x235449086ed131e 0x17b402b807501a2 0x46c71d866f0c52)) (q (w 0x2a2c24340578022 0x1d63c6850b08aa 0x3b8c60e883d037a 0xf0435583071d72) (w 0x26fc4938a8f011a 0x26cc4de89811096 0x155c08d801100ae 0x33da008ce3b0002)))) (q (q (q (w 0x2a145ee847b1bd2 0x15e32580250cb6 0xad43f387b70205 0x1745db85490556) (w 0x2b644fe8a530dbe 0x1e2c3c787930a46 0x155c2f6840f00de 0x250449d89430002)) (q (w 0x2922046c94d0d56 0x13dc27588cf0c0e 0x8340ba804d0a66 0x23342ab8347079a) (w 0x9b4092404d929e 0x307441e81bd0a9a 0xfbc2e340ad8d56 0x23c256818b01a3))) (q (q (w 0x2edc432804d038a 0x41408881150216 0x27f43b987470fba 0x1da413682630dba) (w 0x250c053866f0076 0xf2c1e382cf119a 0x23403780ad129e 0x250402b894f0d56)) (q (w 0x24ec4a6891b0ece 0x431485ed1286 0x1360088e3b0cde 0xec046c9ed0fad) (w 0x2fd2080c933004a 0x17d42978927150e 0x31ec25b86051a1a 0xbac4f684491a26)))))) (q (q (q (q (q (w 0x57408082b30076 0x1aa428b83b90ad6 0x10c45898bdd0e12 0x3644325865b150a) (w 0x12ec21b84b48203 0x1f9c07383eb0122 0x136423486970492 0x18a42b9856b0ada)) (q (w 0xa8425d83e08217 0x1bdc5e285c70a1a 0xe8402e810b1532 0x1eb456c8a8b14a6) (w 0x5740b7816d141e 0x3843c5878d0f26 0xf0418386290f5e 0xa9c08586f88237))) (q (q (w 0x1da43d88805104a 0xdc43c18781141e 0xc1c314826902f2 0x5b40b7815d0782) (w 0x3ab414d80888217 0x5bc0b6810b146e 0x22608d83070c52 0x1ef42c0824909c9)) (q (w 0x4440c585c70fd2 0x2ed40478091095a 0x294c40281c50386 0x8643c287810e96) (w 0x271c31485570112 0x24cc18389e711ea 0x1ee40814089931a 0xfac13f85410fce)))) (q (q (q (w 0x1745db858103d2 0x2a2c4fe8a531726 0x1e343c7879315b2 0x40e35589290f16) (w 0x244256834b01a1 0x2a1c0f48b3881a3 0x71c08280f30a1e 0x2edc0b0888501a2)) (q (w 0x1c8c52989fd074a 0x20bc416882b0e9a 0x1da4153829b0dea 0x31dc3d7818904d2) (w 0x24d41e086ab0206 0x155c2f689291192 0x106c59340f38c52 0x8944f2410398c6))) (q (q (w 0x13fc081815d04e6 0x414287889f0996 0x362c4fa8a310496 0x1e2c0c98a0f144e) (w 0x42e1bb8307081e 0x171c47d85730d71 0x83404184ad00ca 0x10f427f810280cb)) (q (w 0x1945be81050a6e 0x2edc14b83db1bda 0x1de40c98a531026 0x984136826319ae) (w 0xee41de83bb0ed2 0xc1c053866f0bda 0x5744e488f906ee 0x2d2032c161113e))))) (q (q (q (q (w 0x7c131829b01ce 0x283c5138d8b0742 0x19419d878b0326 0x18a42f6816f02da) (w 0x272447c8377060e 0x2794047802c80cb 0x1dd43a5877f038a 0x1da41318cd70ef2)) (q (w 0xef41dd8111022a 0x42c03282b3175e 0x19bc31488f91392 0xc1c01d82eb014e) (w 0x62c1f7402d86ee 0x4542a685e700cb 0x20f40b7816d044e 0x28dc7568c1d037a))) (q (q (w 0x20e1e086ab027a 0x3cc1838377005a 0x29c02681010112 0x43378e3b0022) (w 0x160c06c402d8bda 0x5bc08a870f0a9a 0x3ab456c8c1d107a 0x1e2c18383c1027a)) (q (w 0x2484376838f131e 0xb44c188d5001e 0x29c33785ed0112 0x38ec008804d0202) (w 0x58403a402d8002 0x3ae460e81bd107a 0x2a3c1e086ab027a 0x26cc4de89bf124e)))) (q (q (q (w 0x440268101005a 0x4600085571c76 0x9bc287402d9cfe 0x64c6c589f5020a) (w 0x167c631878b0f76 0x2540dd84c7081e 0x1dec6e08a26809b 0x1d7c12486971012)) (q (w 0x4c1a580e70fd2 0x167c63184d90f76 0x5bc0b68ce71c82 0x23b431481bb02ba) (w 0x2ef43dd4013812a 0x21dc287859f18c6 0xacc13887fd04f6 0x24bc758804d0026))) (q (q (w 0x19c00080950286 0x4471d86650bda 0x2d740814075805a 0x223413784cb0b3e) (w 0x362c518824b020a 0xc1c0c98a0f19ae 0x200c58e80da8113 0x1edc124816b0eea)) (q (w 0x1c542cf87570eb6 0xb5c1dc83bb117e 0x1e2c207833b05a6 0x2e1c28785490112) (w 0x24843768307073a 0x23544c6803b07f2 0x17b403a89891306 0x4400086290aae))))))))) (q (q (q (q (q (q (q (w 0xf040564075805a 0x24bc75889e10236 0x199403388ed138a 0x4400085ed1c76) (w 0x7aa044c075005a 0x3c266878d0ce2 0x263c1e0803b07f2 0x1d40448989071e)) (q (w 0x44051802d0022 0x38ec037891a8023 0x39f400880010172 0x45c0ab85bc805b) (w 0x17740ae831f16c2 0x294c0688bb480df 0x291c3c587930e86 0x1d61e084350f5e))) (q (q (w 0xdc420c83350e39 0x1f64205805d04d2 0x1d143a18a8b0f16 0x1efc27440898a76) (w 0xd2c3ec808f8f7a 0x244259816d01a2 0x2e2c04481c7176a 0x24cc4f383c100ea)) (q (w 0x1d621a89c711ea 0x1d4044c5411715 0x2e42878e3b00e2 0x44000855703e2) (w 0x2240334075805a 0x38ec09c850f00e2 0x442ee800100ea 0x5b41a5808e80eb)))) (q (q (q (w 0x9443c580910966 0x2a3c0388eb9030e 0xf0401d83f9124e 0x7c405c89bf0a1e) (w 0xb400880010aae 0x38a403a89bd11c2 0xd7c010402d80ea 0x2ce426c84510912)) (q (w 0x294c5ba86e1169e 0x1aa435887bf13fa 0x28343c5878f0f26 0x15041e085ed0312) (w 0x8471d86ec8043 0x7c405c898f0a1e 0x263449d89830002 0x248409c80a88043))) (q (q (w 0x260401089891c76 0x442ee802d131a 0x46475640118002 0xb608c81528043) (w 0x2a1432082c31771 0x1dec13b40758c96 0x1a4c082824b1012 0x10f42ec85370c02)) (q (w 0x222427f86131916 0x1d44b386ab0196 0x2474183895b11a2 0x192c6004075926e) (w 0x2acc1ae88d28113 0x2de4444828718c6 0x2244b386ab0196 0x1d464e856709d6))))) (q (q (q (q (w 0x25944ad88d10002 0x1d649b891d060e 0x6940ae8ee91729 0x1d428785410232) (w 0xec778891d019a 0x25644b280010376 0x234a03ac01112a6 0x12f4160853309ee)) (q (w 0x150408c80aa811f 0x2474066808f0a1e 0x1d423984791de2 0x25644b280010376) (w 0x29ea03ac01112a6 0x12ac25682b500de 0x2ce45a7805d0b02 0x247403884350dfa))) (q (q (w 0x259c28785411de2 0x403a81f10172 0x259449b895b11a2 0x33a4008895312b2) (w 0x2cca008c01112a6 0x63a014c3330052 0x39bc2828d711ce6 0x13ac2b58be50a66)) (q (w 0xa601483b1085e 0x22744f388111dc5 0x2ccc2ca85931bbe 0x227c0b082b280df) (w 0x2a2c5c9894f126a 0x343c167840d0f1a 0x16542c98613068e 0x1d62b98b330b1e)))) (q (q (q (w 0x960128bdd0119 0x1eac43d8e731139 0x1bc01289e705ce 0x24cc08c83070076) (w 0x2802012c50f129a 0x1e2c2a2858901b2 0x20f40af80910966 0x61c19d8251183a)) (q (w 0x23344a18347110e 0x1be4a786ab0232 0xb415687471029 0x1bc739831310ca) (w 0x15c07b402d929e 0x1d9c08c802d03a2 0x1d4287893b1236 0x6ec71d8029004a))) (q (q (w 0xf3a016c0010022 0x338c3418adf01ca 0x2d1411083e7199a 0x147c268856b033e) (w 0x2f7438485cd0a2e 0xeac32580891626 0x1e7c010889e80af 0xb54083406f910a)) (q (w 0x20fc0e283d305a2 0x173435584d10b96 0x58415988c9126a 0x1be337834700de) (w 0x33c44c784b30575 0x24441ca83071d5a 0x15c0378e73023e 0x143c0128075005a)))))) (q (q (q (q (q (w 0x400886290052 0x2632012ce3b0376 0x31145b9402d80ce 0x15ac5a48b3508f2) (w 0x19e2e68c8d0ada 0x3b12037c0251cfd 0x3a2c1a381610566 0x1d600085950b26)) (q (w 0x3b04159866504f5 0x844138806c811b 0x22fc159408f823e 0x574047808d1242) (w 0x3b02033c0670ba2 0x3a2c1a381610566 0x23e7568198811b 0x110c29984f71c69))) (q (q (w 0xddc04781050a6e 0x44046811f18c6 0x19c437a40918002 0x1e341e08a8b037a) (w 0x2484007838f131e 0x1d403380911312 0xb4000801100de 0x132033ce3b004a)) (q (w 0xc1c3fe86650026 0x143c73f8ec106ee 0x942f6802d00ce 0x211a009c0011c76) (w 0x348c207821505b2 0x362c44681930f16 0x248437681191756 0x143c73f80131312)))) (q (q (q (w 0x4471d802500ce 0xddc04740138002 0x136046811f0232 0x24843768021131d) (w 0x143c73f8013009a 0x38ec012802d00ce 0x10242de40138022 0x862ee858f0ee2)) (q (w 0x184c05882c51a1d 0x35a012cb330b1e 0x17745b084f11a8e 0xec401283fe805b) (w 0x992012c02d0bba 0x220c21885cd08c2 0x3ba026c5dd0b26 0x6ec1a3866519ce))) (q (q (w 0x7343df8c6680cf 0xec252825b0f16 0x19c6318e350cca 0x16f426c84fb0042) (w 0x1c40168025009a 0x38ec2ee81390a1e 0x440dd80010026 0x369c0a2852a8043)) (q (w 0x3c3c581930f7e 0x136401089210dda 0x1c4016804d0b7a 0x177471d81390a1e) (w 0x4e00080110026 0x4008802919d1 0x2222010c0130376 0x165451c80298f56))))) (q (q (q (q (w 0x3b2026c5bb0aae 0x259443389110a8e 0x259a033c91d0232 0x6ec02b8e730052) (w 0x24dc48e8307009a 0x143c08c806719d2 0x4778891d0042 0x4c4a989370022)) (q (w 0xa60098ef08043 0x84014802519d1 0x6ec000801112a6 0xf045c940118026) (w 0x4e2b9807f00a2 0x2f742c889ed0dc5 0x2d424780c88043 0xe8437a86df0536))) (q (q (w 0x1aac514826d1726 0x8402883db0782 0x2a2c3c588130026 0x64c4dc803b0efe) (w 0xc1c4fa86650eea 0x313471d807d151e 0xd43a886290bda 0x23840038c110412)) (q (w 0x440dd81e71366 0xec6df839e8027 0x1dc422c8a030882 0x16f427d856111ce) (w 0x304427f85990b3e 0x275c01e40218bba 0x17c1c1841d0dc6 0x962ee802f007e)))) (q (q (q (w 0x10c4303844115a5 0x7c42028025005a 0x238c714803f0bba 0x31340108c63052a) (w 0x304449881d30002 0x440f381bb1442 0x109425440138026 0x1ca2010c1d30376)) (q (w 0x199472640258b2a 0x3be451640299c16 0x840ef8029004a 0x440dd8b6d0b2a) (w 0x282009c0130002 0x209441687bf14a6 0xbac34286450de6 0x46407e890102fe))) (q (q (w 0x184c2678ef100fa 0x19944b380f90d56 0x28842b984ff0b3e 0x1d444ac85410376) (w 0x33ea010c953000e 0x965ee85911556 0x6cc07480451935 0x3ec2b5819b0322)) (q (w 0x74c01280fd02fe 0x25645108931000e 0x25940dd8a930042 0x33a400080110026) (w 0x3f2010c01312a6 0x16642cf85bd09f6 0x9414a80fc804b 0x25640dd8a930002))))))) (q (q (q (q (q (q (w 0x8601080130022 0x6ec009809b1525 0x4601080010022 0x31245dd82f50039) (w 0x860dd850f0027 0xf5c61883771ced 0x322c54283471892 0x442f18e930042)) (q (w 0x97c71d80010ae6 0x184c52040218022 0x4c74940258bc6 0x6ec64580250a1e) (w 0x13fc12f80110bc6 0xa4400880010042 0x2dea009c0110376 0x178c6458d9115ce))) (q (q (w 0x143c2a0801c8043 0x23a4032401d8376 0x20c61840259386 0xc1c1bb801d0042) (w 0x2eec7498e3b1892 0x44000825f07ae 0x440dd82910026 0xc2c2a4846a8027)) (q (w 0x3a5200ec05d176e 0xf5a009c0110026 0x2abc03b40298022 0x1312017c59f07fe) (w 0xa5473382310466 0x3a4a01ac4f50b3e 0xed443a403d8022 0x225c0b083bf0266)))) (q (q (q (w 0xba01fc6690376 0xbe09c80350886 0x22fc09983b510d5 0xbc01f81bb19ca) (w 0x71a017c18d0376 0xd6068834b022a 0x71408a811109cd 0x23a400e803504a2)) (q (w 0xddc3348bb71386 0x294c3c587430782 0x2c0200eceb90f26 0x33946f78c6d0c5a) (w 0x13ca01ac1bb111a 0x14e4128403f83ca 0xd401f815d16ba 0x2a2c529801d130e))) (q (q (w 0xf0475c878d0f26 0x13d41bb802f1862 0x2dbc6c7401d831a 0x167c71e8063064e) (w 0x49c0d68b8b111a 0x150462483770232 0x38ec01e801d0a1e 0xa400080110026)) (q (w 0xbc0a78c30805f 0x6ec01e801d0a1e 0xa400980110002 0x445dd803b1c76) (w 0x6ec148801104be 0x4474a40138022 0x34dc59940138026 0x4400980010b26))))) (q (q (q (q (w 0x339425984e0803b 0xddc15981870232 0xf5c7498c49060e 0x136428b8b630772) (w 0x845bd84770a1e 0x4400081bb1b22 0xa600e80131c76 0x1e340b08c99112d)) (q (w 0xc1c19d82b30d56 0xf5c7498c491862 0x38ec0088029068e 0xbe73a840a8053) (w 0x2d8c5bd851708ed 0x30c2010cd910042 0xee40108e931d5a 0x39cc488885b005e))) (q (q (w 0x4c0008029023e 0x97c00e8e3b0022 0x37441d8401d8022 0x2ccc1d840218b26) (w 0x440108d371136 0x97c000801d0026 0x760088e950022 0x74c010cd230659)) (q (w 0x6ec0008013003a 0x17841fc8d668003 0x272c00081470002 0x9041f340138002) (w 0x2c2c303856519c6 0x192c22480ff1c8e 0xa60008e50803b 0x47470d8123083d)))) (q (q (q (w 0x7416782e505d6 0x22c441834d0376 0xc646b380e30026 0x2c3c143864b0c7a) (w 0x7601480010bc2 0x2654172804f1d7d 0xc6400e859f17ba 0x42f08d67161e)) (q (w 0x44e580130116 0x1234688855c8027 0x44e6401d927e 0x3a009c013005f) (w 0xddc3ca8e3b03aa 0x1aac5c9883d105e 0x394470e83c11d7e 0x46c1bb80ac806b))) (q (q (w 0x19ac4e088e51256 0x64c513403d8782 0x13343c583070bde 0xf400789851242) (w 0xf0401a81c91c76 0x387475f8e1b0d56 0x19bc00980011ca2 0x4c70c802f805e)) (q (w 0xbc0d540138002 0x326401240358002 0x5bc0b68455022a 0x3294756883d0f1a) (w 0xddc75c813d037a 0x1aac71d81cf060e 0x373400983c1006a 0xbc1e18001005e)))))) (q (q (q (q (q (w 0x475f40138002 0x22547398872804b 0x1c240d08c58805f 0xd6149864b051a) (w 0x145c61a819f1c81 0x2f7404485cd07ce 0xeac01a81211626 0x359c5878a451a4e)) (q (w 0x4c00085e10c96 0x272a01ac0011c3a 0x44e680350002 0xf60fa840a806b) (w 0x5cc243403f8c8a 0x8841f081970552 0x173436e84d108aa 0x17445078a8b13fa))) (q (q (w 0x15cc28585e9091e 0xf43c5878d0f1e 0x3bfc6528189107a 0x18a433785bb0376) (w 0x88a022c3c10d56 0x1bdc247841f044e 0x1ebc3c68a8b0dea 0xdf41e086ab0cde)) (q (w 0x260c2c6404d86fe 0xe9470f80530536 0x1c8c0dd8389038a 0x86c417804f8e9a) (w 0x1a1c32285d50dea 0xdf41e086ab0c52 0x1a4a028c2cf06fe 0xa9c60b82290456)))) (q (q (q (w 0x20bc37a86f7091e 0x144268804f1012 0x18a433781bb009a 0xa402283c10d56) (w 0xdf40008013006a 0x952026c02506fe 0xaa4114830303fa 0xe241d186dd09a2)) (q (w 0x1d0c50789fd0b9a 0x1e2c3c78573091e 0x62441e803d0a16 0x114739804d194a) (w 0x9435580290782 0xd400980010376 0x4a2012c0011396 0x27bc719837707f2))) (q (q (w 0x5cc0b0858a808b 0xf8410b82a90faa 0x27f436e867108aa 0x1e3c2f4848f141e) (w 0x20f401e850b0f16 0x28740228ca50312 0x38cc3558b9f0782 0x4c2dd8035004a)) (q (w 0x41c240138002 0x1aa009c013004b 0xa145a14035810a 0x1bd2022cda50c96) (w 0xec2026c5eb0bd2 0x9f2027c121186e 0x2c4c6bb86991d1a 0x272c18c804b17ba))))) (q (q (q (q (w 0xddc0ea86ec8097 0x1e5404e80f480a3 0x2d3c50387e30d52 0x15040288c4f096e) (w 0xec65c804b0a1e 0x38ec4e58e1b0c96 0x20fa025c0010026 0x45c3ca88c9006a)) (q (w 0x1f8c2f581190226 0x2d3c5038b95172e 0xd62a08c4f096e 0x272c027c64b009d) (w 0x273400980010096 0x470e80011d7e 0x11627a80448097 0xd402bc15d0915))) (q (q (w 0x11428780710a82 0x386c0eb81230816 0x192c027803b1866 0x3afc4e58e3b00a2) (w 0x4c02580010052 0x470e8001139a 0x14243c6800e806b 0x4c01d83c107f2)) (q (w 0xa43c381730c46 0xd437780010392 0x39cc335888c801f 0xc34099885b005e) (w 0x1d8c3b782890472 0x14c02a80d50006 0x23bc1d2822901a6 0x3aac3c58019141e)))) (q (q (q (w 0xfe40288189153e 0x1e1c0b9800f1c36 0x272c75f803b0c52 0xd41e080130002) (w 0x44e6866f0052 0x2acc4f985b88007 0x2c0348047199a 0x15cc60a400b89ea)) (q (w 0x57417e84f30d4a 0x12427a825106ae 0x1e2c0c983c1031a 0x3e0c4878d1516) (w 0x150400cc05704a1 0x624007850f00e2 0xf0470d83f900a2 0xa401a80031d7e))) (q (q (w 0x11601d80010026 0x143c2a081af0031 0x73c09c8eb906ee 0x1142ef83c31c76) (w 0xf0400081bb1d7e 0x4c0018029006a 0x1364482886a8033 0x165410a856b1c3e)) (q (w 0x5741c48d231ce6 0x1efc0388251038e 0x3c3c5850f0e86 0xec1fc80510312) (w 0xd41e080011d7e 0x6ec00980030052 0x273400089cb0032 0x1c0250002)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019714067316767),(1,1116998273186660383),(2,1058472921126355058),(3,1761313),(4,69823804974935439404499110),(5,343044673616614768745893196732674589417586),(6,98967590600843),(8,9150643533478849101855),(10,8671010151720326799393),(11,131951194357894),(13,37361029557394780168056576227783341733437218488351),(14,856722215074999740898906423327),(16,8302021227051547344929),(17,23112760260770772661238221772779503024629979996192),(19,14362787926),(21,128649974784033),(22,71032915284526946693070962),(23,8892366595144202551320),(25,127008761372807),(28,596758130411793599123986063393),(29,174),(30,37783211994006760236449824),(31,71633467020638500919115808),(32,8117553798961654112403),(33,67797768039999964398932169738355474454),(38,208915598712892),(43,794823697488902752330318045206),(44,2332739577330310856690096788619295),(45,4462669911486872341406305186078859),(48,8523382168583398826098),(54,123709487775768),(57,41377170873507231264878560947940589600),(61,58035080966592741019230241),(63,9335137991967364071457),(64,139103053217825),(67,1139532212364083233),(69,139104395567159),(73,4125806661722910743014263376384913609589063714),(75,1085473068547317791),(76,71032915135853724371771415),(79,86871284777103),(81,16107962464),(82,1008911880117485601),(87,963870386419859479),(88,127008761258150),(89,8855446079355464384624),(93,1121523315976626377),(94,8486511197880870182991),(95,1035951072483721249),(96,75264155572101810371231896),(97,9335174025712856965339),(98,8855301933380928413729),(99,1139547610426335346),(103,4766938253766190357717882698653718),(104,3925101312742167678801309775330626084567998479),(111,136904701427881),(112,284745856294081232413839851546),(113,1062978719373975691),(115,1823976541990764550),(117,596758430023418982762189094944),(120,1884224),(122,1139544862318485692),(132,5050916748228279694518374927663136),(134,36225357568351563639451569706118668313),(141,11802293822167368935827891598122790287963871852444646073696287),(150,136903493353586),(152,284745856257174233466464870422),(153,2398346975798534291481),(154,4868320570371933720248125938352150),(156,8338914727845095194738),(159,118207768846450),(160,442401),(163,15436529718),(166,3894532158230787802892022227140639),(168,9187564043225441599641),(172,1121523312889266344),(179,1121528814205796553),(181,93702598165047054264844328),(187,916141522391061676920597569591),(190,71947000857817277339220382600986361878),(194,626470506329994801637519245342),(196,11806479192865622130720),(201,3383607),(202,5801338654073886930349219314401311),(205,581898015048859899945064489075),(206,37783101264017565484982304),(214,26296534919090934823247901),(218,710615365687965782955581202463),(223,16926990841650492131721241),(228,1135033564565086301),(229,15436283928),(232,792358098593123057195991621664),(246,11806749441829015871520),(249,9335174030111171895410),(251,136905372786869),(252,9187564043224904753297),(253,1085491219952558233),(255,1855580357618270240),(257,1139547609553887346),(258,127008023060630),(259,623997044324473767414258073715),(261,37782510941178460310331418),(270,131956496613490),(278,91819019944070),(279,94018043199622),(281,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(296,19647258430245742634549270),(297,1135039062123225181),(299,1121523315238051975),(300,72846082387277389140992030),(303,1966314),(306,1044962122311319761),(311,127008022642823),(325,15772000427),(338,963853890725093465),(344,1121531011081502901),(345,299616248522722925113529073690),(347,1121528813870252205),(348,29318849468124207614500886),(351,76473265746556739791331473),(355,1121525515335147634),(365,136904701452472),(371,37783174906860529969782809),(375,2535600816705977789725482202652727),(380,1008923974476439630),(383,13651694059682269716535),(392,123158188392481),(395,12886179873),(396,1139543212648317146),(397,1121528813869998255),(404,115461137539186),(408,9335174026812368273522),(411,118207701319704),(414,66499000662538279307149450),(418,76171514199764864320847987),(419,1135012671697158205),(421,15089702383366206349318),(426,1020159315623764066093530308640),(433,16712007737),(434,9335174027361318961352),(435,8043645209524696244251),(436,18136064199188913963876374),(437,76473598076213430681436333),(450,15436611648),(453,1035951624186159304),(461,39881261899389527615064919489227513878),(470,9335110967620351402099),(471,8670983144970533838963),(472,132506252443860),(473,136904634400937),(475,1121528814205984976),(482,118211594100883),(495,767579045237236939775961128998),(496,33853944816845430664527916),(501,14942425704640249831496),(505,27505276271257128777539606),(509,623991300118846952941665255456),(512,326710122738502948880034163708071736770591),(514,1085496717980950733),(521,4868318102952823195200553453092895),(538,3579060206902842753046),(550,9298244509318241820877),(559,1121524415823773900),(566,1080969474289303585),(568,1032495794575179479080858001434),(581,794823699591872109683300106262),(585,3579082724898160951313),(608,76171514199764863850987635),(609,16107913306),(613,1040449724912812182),(622,1139534415481004185),(628,846853145309220564801958363154),(634,120410953375858),(639,121510733349021),(642,120960977133715),(644,1032479775902164654429017956383),(682,129206173704365),(685,1932094823784398874),(706,623997044324487282061497999474),(750,129208120270962),(752,15436898419),(753,15705333875),(771,132505379938449),(774,139104060121269),(785,29319845736435318991872026),(801,1058470170803470504),(810,1058458625931321514),(816,9187446934790850691186),(829,9187564043223227007144),(832,1085496717980836020),(838,8892366595152122929266),(844,134705409843314),(845,1085494517279621265),(861,139104933027954),(862,136905641074802),(873,1135041810433212531),(881,1008905284121591904),(895,1121528813870399654),(912,1085496718383653069),(914,75264155635162102235725938),(919,1139539913106366621),(922,8782716688776668839248514517295126),(928,139103321710749),(929,3383583),(936,14362001441),(937,14794739135668052885538),(948,277328793864097631546246447120),(952,9298240006267967611082),(963,15436824666),(964,711649014735487006),(971,940931153109499728499986358304),(972,9187564045425672847533),(974,9298280541963484291187),(978,1035926881885814886),(980,1040451924875903126),(981,37781108803955435071840278),(991,3383639),(993,3449175),(997,9335174025712856998109),(1017,1121528814004502732),(1022,26296202859679909463449626),(1023,37782326473739374294351901),(1025,3416435),(1026,3449203),(1031,10604134430),(1036,1135044010866090099),(1037,9298280541963484373107),(1040,16174686381),(1041,11806208973589243494429),(1043,1139539913106604205),(1048,136905372598441),(1049,711652313672458273),(1050,1450155),(1054,37783211921949166198521888),(1060,1121528813870096557),(1069,1013393482733314071),(1089,1139539913509396685),(1111,981886983951990811),(1112,9335174030110500823154),(1143,94905288935630121780789279),(1144,72846451587902580582596758),(1158,9150296712870456139806),(1163,1558366973212639306),(1164,5050916748228279694518374927654944),(1176,1008911880251703329),(1194,132506251952285),(1201,8670987648570161209459),(1225,15704719384),(1226,98967590625448),(1228,139104932503705),(1230,9298167939323516395550),(1238,1080992018707652811),(1253,1917158),(1254,1966310),(1255,9187564043226246914162),(1257,96768433111182),(1262,12482723894),(1269,131956496572573),(1270,9335137998015349252265),(1274,11437373169657520209951),(1276,10551947470165694996502),(1281,1058473471284658290),(1287,3383611),(1290,86441553801713007995387935),(1291,708131022280062442320593084447),(1296,1008911880251637793),(1299,11437526296992653131814),(1307,309514328670813196232205615135),(1309,1139543212648366288),(1316,62870636662092568835793031),(1321,3514721),(1322,2892097),(1326,1135044009322422387),(1331,9187523489386238115992),(1332,2580767),(1335,139103322218696),(1336,2629943),(1338,284752808613717738307371589654),(1346,139103053766856),(1349,3416445),(1352,16107421726),(1354,16107700288),(1357,126458267320520),(1360,1062978720179241074),(1363,130306826453197),(1364,139104932921458),(1368,986403230916870298),(1369,1085496717511073962),(1372,15436333086),(1373,15704768542),(1375,15705260122),(1378,128108541436114),(1380,1121528812528042168),(1387,284755830743754298146871984154),(1388,3383667),(1389,1445719259778662450),(1392,7084382987553988771984),(1393,921139219441970303187357958226),(1394,1139547611365736648),(1405,9298275992726473170974),(1410,1139547609620979900),(1412,129207784136843),(1415,1139543212648317098),(1416,792352958149339777467081490464),(1418,7084369466306188484638),(1423,139104060407989),(1431,139104597278893),(1432,1058469622188712090),(1437,990912328974876819),(1445,121510196510920),(1446,1135044010866016371),(1447,12987052816778589241376),(1458,16712106153),(1465,127007620407462),(1469,1053963273782313164),(1474,73752592532275843088703636),(1476,1121528813870252208),(1477,240186967199484584104573526038),(1497,10551929453568162258958),(1501,15705309280),(1502,127008022667399),(1504,15906644173),(1505,9187577554025263587538),(1508,132506251952273),(1511,1121530463809020113),(1513,8892366595151787335794),(1516,9187564043225106022514),(1522,14430126215),(1525,1139543212648112304),(1526,1139539913509404845),(1527,139104932823221),(1529,136904701657257),(1531,1058472916629209118),(1533,8671014676764995158130),(1537,136905574195431),(1541,1139547610761887858),(1542,136904701190297),(1544,1008911880251736097),(1545,12618090910408166268950),(1553,287236849089221411937397956634),(1556,1135044011469906035),(1559,139104932528309),(1560,16913350780),(1562,1062978719844090065),(1568,1121528813870227632),(1569,15101173963),(1574,1008911880251097121),(1576,711654509138894875),(1578,16174686377),(1583,16913399932),(1585,1058466873409249419),(1586,16174686353),(1593,1666456664415027250),(1597,819754099772031030),(1598,981902930495455347),(1599,1040451375120064627),(1606,1139531116678127770),(1614,120960977551507),(1615,1139544860908757149),(1617,1044962122311000233),(1618,309521584070535900715809177632),(1627,616564261504849560192244039702),(1629,1008921229120831632),(1632,1139539913106628796),(1638,66499000698567076326113426),(1647,129207784546474),(1657,187),(1658,1121530462801936498),(1660,810742502202261534),(1661,864790096045736000),(1663,9298244509318241452204),(1665,1040455773099180166),(1671,1085495068646342832),(1675,1139547610761625714),(1681,123709756276893),(1683,1085496717980590253),(1693,1121528814205984944),(1694,12885426230),(1697,1035951623783448776),(1698,139104932921525),(1700,120410952753266),(1701,139104932765865),(1705,616566986052654815771297906832),(1706,9187500967539676381337),(1711,9187537021625127215218),(1717,9298240006267967209642),(1723,124806650757288),(1724,98967590600871),(1731,76171514195249168588603507),(1732,1040418382992457758),(1733,11437499272096421175318),(1734,98967926169768),(1735,98967590600782),(1744,1139547611097522345),(1746,8265127751551800180850),(1747,11437373169657520111647),(1750,11806208974138932191257),(1751,94911671576630870917136428),(1759,1058470171944280203),(1761,136905372786872),(1769,990912328974811250),(1774,864778000343892001),(1775,1085494517279613073),(1779,123709286514833),(1781,139103993348269),(1790,9298140900131283918875),(1794,11585046203638290464813),(1796,7896044216647773003834),(1797,864777999538044961),(1800,123705326968925),(1805,15436873824),(1806,16913318012),(1814,159),(1816,981871590654828571),(1818,9298240006262598221958),(1821,183),(1829,9187537018878160076914),(1832,15436562490),(1834,7084401006901038776476),(1839,126458267345010),(1844,1035948325248606408),(1847,990912328639283339),(1848,193),(1849,132506251927705),(1855,16107651130),(1856,123709823377561),(1859,616566985868164850988013240472),(1863,8670960626972396986483),(1865,15704997946),(1866,15705047104),(1878,309519768837001462063827255318),(1884,96718677800160054364004384),(1890,16107618358),(1898,10469908508),(1903,132506252435616),(1907,9187564043226314358957),(1910,9187564043226314358960),(1914,623997044324473749823011897524),(1917,16107372568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc0f380011c35 0x25c335802e801f 0x3c0ef81d9139a 0x41c280030002) (w 0x1b9436386068003 0xc6c57040039476 0x9947738b891b86 0x20c45ec400f8c22)) (q (w 0x6618d803a8027 0x1a24326861b0cc1 0xbac30380258d0e 0xd63258c0a8053) (w 0x11640d879d0ad5 0x11e60186d30a65 0x182024c7710ad9 0x196463d404b8856))) (q (q (w 0xc6c53383911a76 0x13e3088da11b86 0xdbc354803f1a75 0x370c601831b0782) (w 0x2b24562403f926a 0x136465b40518dd6 0x180429781050496 0x14e30b843d040a)) (q (w 0x194c37481a31ca9 0x2c1464684eb0a42 0x2a1421883650d8e 0x17644180bb00ab) (w 0x17e11982571aed 0x146c2828e6f0465 0x13ac5e1853317ca 0x18422f8b4c80c3)))) (q (q (q (w 0x374c0fc8d5280c3 0x1c9422683ff154e 0x12c06384f50c22 0x8ca025c1390bba) (w 0x2fec2c240639a92 0x19630882eb1bbe 0x1ffa033c21d0145 0x167c04340698afe)) (q (w 0xae01589b680d7 0x2c22037c4f70789 0x159c2b684d918e6 0x1c6037878908f2) (w 0x1c203ac4f71675 0x2f417c4071977a 0x1f6164803a80ef 0xea041cd270075))) (q (q (w 0x36fc01d40859abe 0x22639a803a810f 0xea046ca490075 0x81c01d408f9946) (w 0x256071803a8123 0xea01cc0390075 0x19401d409793da 0x13e027803a80cb)) (q (w 0xea01fc03f0075 0x1c3a840298052 0x185c57286e88077 0x266bb80088137) (w 0x27673880011571 0x267441e82ef0075 0x28646183c11166 0x2d3a04ece2d0139))))) (q (q (q (q (w 0x382053c54101d6 0xdd40df40a9833a 0x2b63c583548157 0x2d61f08a0f1c09) (w 0x2e650a8a6911dd 0x1baa056ca0f0159 0xdbc05dc12d0fe6 0xee436480f4817b)) (q (w 0xe8462a8d8d018f 0x2c3c1b2828717d6 0x10c2064c4050c96 0x2faa065cc291cd2) (w 0x192c5878365106a 0x1b2c6c740cd880a 0x30a437584310c3a 0x1b2c3d240d38dd2))) (q (q (w 0x30a437584310c3a 0xdbc069866b0dd2 0x387401381191d5a 0xe1455c80cd0196) (w 0x20c04e8e711ca2 0x27342f08405069a 0x23ba041ce71017e 0x1e1c0e48e1d015a)) (q (w 0xc1c0788e1b1572 0x20c18c809d1ca2 0x39c405f89cd0bc2 0x3634063840c8107) (w 0x2fac3c582cf18aa 0x2c3c0648365141e 0x3ab2063c4050c96 0x20a064c375021e)))) (q (q (q (w 0x4fc03140839c5a 0x2e0f981390016 0x18e2058a7113e9 0x934274834b0f79) (w 0x64c3df8da70be6 0x46420582510f16 0x1a1c0ae8ab08197 0x11cc143883506d2)) (q (w 0x3362158ab30c9a 0x13429f80d11309 0x294c24580cb1766 0x5b411487431516) (w 0x1e2c3c6879302ba 0xdbc205825100c6 0x9c08c80cd0176 0x38b455c8e1b0016))) (q (q (w 0x7cc70e83c10aae 0x274041834d139a 0x2e7288e71070a 0x35dc559832900a1) (w 0xecc0128821106a 0x4e427a80291b4a 0x15c09940299cbe 0x2bc5c5886b1b5a)) (q (w 0x2c014802700ee 0xd340f98e1d0782 0x394473883851c36 0x27340418e2d1572) (w 0x7fc039400b813a 0x345c50b83b90e86 0x192c35d80271816 0x70a014c34d0406)))))) (q (q (q (q (q (w 0x1e343a28189069e 0xf0405685090746 0x5cc0148e1d0392 0x394455c800b0f0e) (w 0x38b47388e1b070a 0x2fc04e89cd0106 0xc62005ce711c5a 0x2f3c61a4029818e)) (q (w 0x2a6c1d88e690a2e 0xa4614838b1a86 0x21aa026c5e1060e 0xbc335888d1ce6) (w 0x14608c87aa805f 0x72c01781fb1572 0x137c034802e80af 0x9c06480570f0e))) (q (q (w 0xc1c0148e1d009a 0x2741a680f11ca2 0xa62f0800b139a 0xfea01ac8b10069) (w 0x15cc0b382cf0c8a 0x2f4c3468d43004a 0x18a012c0351ce2 0x1361e0805706ea)) (q (w 0x22543a182150329 0x32c0d6878b130a 0xc1405e834d0816 0x3b7c066804d0452) (w 0xd470e83c10aae 0x136716880f0232 0x1d140998471005d 0x2e450a817305fa)))) (q (q (q (w 0x94013804d0f0e 0xe144078e1d0782 0xd41a68e711c5a 0x2744e6800b0052) (w 0x255418b40259ca2 0x2734005802503a6 0x44548400b9ce2 0x967168e710016)) (q (w 0xa64608afb0141 0x33e2017ca55014d 0x22c04b802307c6 0x1c2011c8ab1182) (w 0x20f44868ad90ae6 0x3ae41e08ca50f16 0x8c4618afb0052 0x22ac1a688c1162a))) (q (q (w 0x742011c8b5060e 0x3294461864b005e 0x132c478402f8a82 0x289c1d0824b050e) (w 0x4147188193141e 0x208c09882b30f16 0x9c011887f077e 0xd344608b15005e)) (q (w 0x8e45a83071156 0xbe045807f0309 0xa40bf869b0335 0xe46328015005e) (w 0x8c0038a211822 0xd344608b15116a 0x25c0c240159156 0x2d2011c08b0b52))))) (q (q (q (q (w 0x1e2c2858553091e 0xf04652803d107a 0x8c4618afb1d72 0x19bc3148e7310ba) (w 0x36ba011c3071182 0x1d7c3b2816b046e 0x283c513801f01ce 0x1e2c0b481650326)) (q (w 0xefc41181310566 0x17b4314802310fe 0x7e18388a11182 0x8e0e98bc91065) (w 0x8c73982591bb9 0x22ac00a801f03a6 0xd344608b151152 0x94738800b0022))) (q (q (w 0x38b45fb40159c5a 0x540058e710022 0x561b78c2e8023 0x1bac36385f518f9) (w 0x39c454a401f8dd2 0x2fbc0618a668047 0x2fcc0ac8999004b 0x39c4008800b1bd6)) (q (w 0x2ac77d4029869a 0x39fc4cc8173060e 0x2c00881590986 0x38240868864805f) (w 0xba01ac0271ce2 0x37ac005801117e6 0xa601180291522 0x2c0088c2f02b1)))) (q (q (q (w 0x39c40298054805f 0x17a01cc00b0022 0x2c7c19e8041104e 0x19442cd8473012a) (w 0x1764008800b0072 0x1b9417f8e7e8083 0xd9404486171012 0x26640ac86530516)) (q (w 0xd92026c00b0022 0x299c0ac86170ca6 0xeb42ec804d004a 0xa402080270232) (w 0x39c4008800b0046 0xa9453a4025869a 0x1bac1cc8e7f0166 0x9430c80df0866))) (q (q (w 0xa402080270232 0x961a680110016 0x13632982db06c9 0x13401786190dd5) (w 0x44005802506de 0x2a440148041075a 0x2fbc5a58bc2804b 0x30ba017c6c918fe)) (q (w 0x4401786510c1a 0x14545e1402f8016 0x31fc21886c7165e 0xc1c3548ada809b) (w 0x126473f8b2f1622 0xa2c320804d092a 0x176400580110ca6 0x1566a5843080a7))))))) (q (q (q (q (q (q (w 0xc1c0558c0d1df5 0x2c2618e7f02e6 0xdbc00f40578022 0xbc02b8d7700a6) (w 0x1ff200fc00b0022 0x266401a402f915e 0xe6c332802e80a7 0xc1c00a802f8232)) (q (w 0x9400f802700a6 0xd3400880230052 0x137c48b872e802b 0xba00ec93f003a) (w 0x2243e9801d060e 0x190423480270232 0xa400f828b0ca6 0xbe1a68023004a))) (q (q (w 0x2b8c609850d0d21 0x1f3c40587c3100a 0x24fc00e875309be 0xa6437788cd1286) (w 0x14e04d86ea803b 0x14c24a872f1119 0x199400e83070572 0xdbc1b983710802)) (q (w 0xa2c3208469005e 0x4642ec86d70ca6 0xa4012801f004e 0xd34008800b0046) (w 0x446068034803b 0x24a017c34d0016 0x23741de83bb1006 0x33c0318775134a)))) (q (q (q (w 0x18a401783071b16 0x46437786d70bda 0x9841a6801f004e 0x2c00880df0866) (w 0x746bb861906c6 0x8c008800b002a 0x28c54880250052 0x25c6a2867a802b)) (q (w 0x4400a86110116 0x176401c40158016 0x2c0088e7100ba 0x7e63f8054803b) (w 0x33e200ace2d0029 0x24c44cc8cfb03ce 0x39c47168bf31bd6 0x9600a800b0022))) (q (q (w 0x1ac029872f1aa9 0xa64cc8007075a 0x35dc329828b057d 0x30444cc807b181a) (w 0x39c47168a211262 0xbe00a800b0022 0x26640528081193d 0xbc01240358d92)) (q (w 0xd46f586e2804b 0x54005801117e6 0x3042017c0251ce2 0x4471689310052) (w 0xbc73880150016 0x38b402c88b48053 0xa44d184df0cca 0x26e4183802f0bb2))))) (q (q (q (q (w 0xec31480251282 0xc1884025802a 0x39c400a80250c22 0x22001c00b0022) (w 0x2fb45f98bef1af2 0x26738859300ba 0x36006847d0c85 0x1b245f787cb0dc9)) (q (w 0x2652006cbf3001a 0x169466f8b1f17e6 0x37ac004800d0ca2 0x1b1c5b984308013) (w 0x1bac5b285cd04ea 0x5ec1f3400d8c32 0xebc5988cc10082 0x247388d77001a))) (q (q (w 0x2c001859317de 0xc1c73f400d8022 0xf7c3ba88030d26 0x2dcc26e836f0496) (w 0x173453386eb004e 0x11cc218801d0c2e 0x2cbc41386a90d8e 0x164c00682430116)) (q (w 0xc00485d91ce2 0x361a6800b0022 0x2fbc53789990181 0x43c06740159aee) (w 0x10cc2618e7f1df6 0x303401382750c02 0x2400f86eb1b42 0x1864006834d0006)))) (q (q (q (w 0xfca00ec00b0022 0x130c73f8a9110b6 0x1d046068641050e 0x1864390800d1886) (w 0x33041f383b90ca2 0x5400e82450b4a 0x2c00880030012 0x39fa00fce71069a)) (q (w 0x303405784c3019e 0xd3401380110016 0x186439080df0866 0xc004800d003a) (w 0x5471680110016 0xd3400580110012 0x7a00ac0031ce2 0x308a00ac015000e))) (q (q (w 0x130c73f8e8118a2 0x1aa41dc836b14ce 0x1cbc59787090b9a 0x194c04582431ce2) (w 0x3400a804d004e 0x2c00880030012 0x31442ad401d869a 0x39fc4038e2d09be)) (q (w 0x1b9435481770986 0x15cc2d48a6f0c2e 0x17640268027003a 0x2c00880030012) (w 0x54045800d069a 0x169462188268013 0xe00180150012 0x2884498808d1a05)))))) (q (q (q (q (q (w 0x2222003c1d3000e 0xdbc3d584ff146e 0x38d408280dd170a 0x21c01987a90dd2) (w 0x150c77d40098862 0x1ba41b7839114ea 0xc1c00480270232 0x28c62f8e7f1522)) (q (w 0x10cc21886cb000e 0x17fc30180b1135a 0x2fcc03e8835132a 0x197c143863d1c5a) (w 0x441a68e711ad6 0x8b2003c00b0006 0x206c02280751612 0x1bfc2fe8345006e))) (q (q (w 0xc00880070c22 0xcc11740078016 0x1243b88c9d1612 0x10142398cdf12c6) (w 0x1e001800b000e 0x260378bbd0465 0x1ba46bb86170561 0x3bec1b78c0d0dd6)) (q (w 0xf040f382e700c6 0x39fc54a8a91060e 0x39c471680a318be 0xc0038061004e) (w 0x361a6800b0022 0x34ec52e8c6509a9 0x18d42604015876e 0xc008800d002a)))) (q (q (q (w 0x3bea006c0070016 0x2a5454882e70012 0x39c47168c5f1cfe 0x4d2004c0030016) (w 0x5608c80511daa 0x317c73f8a91060e 0x3a3c2ce8e2d1822 0x39c404a8009004e)) (q (w 0x340038003069a 0xc1c1e08ad68013 0x57462f8e7f152a 0x2a9c25084d90ada) (w 0x17640018e710012 0x1e0068473000e 0x1c55988351881 0x1e0058011001a))) (q (q (w 0x53420981730151 0x317c54a8a9104a6 0x39fc73884c30146 0x2a42004ce2d0006) (w 0x79c548400d9c5a 0x7671680230146 0x6ca00fc0070012 0x2e2428f81b7016e)) (q (w 0x10c400c8c030122 0x2d32012cc291036 0xee43088025085e 0x39c42bc8109068e) (w 0x2c454862302ba 0x39c449b801f0022 0x253c4a085791276 0x38b4003893f0006))))) (q (q (q (q (w 0x254c1b3820a804b 0x22ac4ac896712ae 0x5445a640299ce2 0x2ac43e802f8c22) (w 0x2c00f88c31bfa 0x1c0148025060e 0x21ba019c0110006 0xd645982e7005e)) (q (w 0x1baa01bc5791231 0x23bc507878b03da 0xcc01a8037116a 0x184400380030052) (w 0xc1c008800b003e 0x24c2003ce2d004a 0x39c40038e2d005e 0x44005801f0006))) (q (q (w 0x30341c8867a800f 0x1954030401f9b86 0x2ef411f808708f2 0x2a441738efb00de) (w 0x317c54a828b1c5a 0x4400180071cfe 0x1be2012ce710016 0x20bc02185c70ce6)) (q (w 0x5f400d87c70fc6 0x464332898311aa 0xc1c1e0806306e2 0x1da41f584928037) (w 0x262408d823b086a 0xdcc00d88ed138a 0x18a408c806306e2 0xa6400683c1060e)))) (q (q (q (w 0x317c1a68025004e 0x17b473f8a950146 0x39c40058003000e 0x20843cc40098012) (w 0x1c00580110012 0x32ec2aa4009803a 0xadc3cc8a5d05e2 0xc00580110012)) (q (w 0x3ab462f4007800e 0x38d41ba826f020a 0x1654631807500da 0x1732004cd230422) (w 0x85400483af1b0e 0x182004c5951a46 0x5c04380951782 0x16ec19b806f177a))) (q (q (w 0x3400a8026801b 0x2462f8a9105ce 0x2c1a68e7f060e 0x8c00380030022) (w 0x1e5c70888468013 0x3843c5882505b2 0x5cc3328efb141e 0xf0420982e711de)) (q (w 0xc1c2618c5f1522 0x4400380031cfe 0x2671680090046 0xc402d809f0479) (w 0x18dc31a856713a6 0x2fcc13a80df0442 0x1e6469d8159003e 0x13447388ef50032)))))))) (q (q (q (q (q (w 0xd0c5a6851f0b9a 0x1e742e88c031b86 0x184400380031032 0x38b400580110012) (w 0x382c4f58de68013 0x39c423680c50cca 0x38b400481d3000e 0x184440c85d0801b)) (q (w 0x1c00481d3001a 0xe00580110006 0x1914375836f0079 0xa2c2188aa10c2e) (w 0x392c0ac86a908e6 0x2142ee82c719ea 0x2a540168c5f0782 0xc00883311cfe))) (q (q (w 0x1e738834d0016 0x130c62f81b513f1 0x39c454a800700ce 0x2641a680110662) (w 0xc3148d891cfe 0x28a003ce2d0016 0x18a46c4802303ce 0x38b4003800b0006)) (q (w 0x1471680208013 0x1c0e98e710012 0x4a002c00b0006 0x1a0435e843108b6) (w 0x18441638cf51406 0x4400185dd000a 0x97c001c34d0016 0x39c40008aba800b)))) (q (q (q (w 0x272a003ce2d0006 0x1b2460140098006 0xc2f1808f0cf6 0x1400386110116) (w 0x1c00486111552 0x6467f400b800a 0x52c023400d939e 0x370c68781f71d0e)) (q (w 0x174400c86111dda 0x6e2008c5e31036 0x212403c851f041a 0x7c6018091169a) (w 0x1e7466640138c22 0xd144c9806f0026 0x2400385e305ce 0x2aec0058c31000a))) (q (q (w 0xc7498e711d2a 0x1a646208b7a8027 0x1940078c030032 0x2afc2b980130096) (w 0x2eec74980371232 0xd347388c311d2a 0x2400580050006 0x3132007ce2d000e)) (q (w 0x3c01586691c5a 0x32007c0031ce2 0x1c308800f0022 0xc002800b0012) (w 0x229a001ce71069a 0x39c400080031c76 0x1600181408003 0x1e71d80031d89))))) (q (q (w 0x260018e711a79 0x2e71d8003028d 0x13a006c00313b9 0x1c0018e711c76) (w 0x3c71d803e801f 0x1c001800d0012 0x38b4002800b0002 0x19e6)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h103 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,Z807,Z1606,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R Z298 u66 66),Z3942,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1011 82),Z1905,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z498,(R Z4019 u23 23),Z498,Z498⟩,Z1239,(R Z2115 u97 97),Z3223⟩,⟨⟨Z652,(R Z4105 u103 103),Z652,Z652⟩,Z1413,Z2341,Z3593⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z824,(R u34 (R u1 Z1669 1) 34),Z2693⟩,⟨⟨(R Z350 u103 103),Z3961,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z541,(R Z4038 u103 103),Z541,Z541⟩,Z1286,(R Z2166 u108 108),Z3337⟩,⟨⟨Z702,Z4123,Z702,Z702⟩,(R (R Z1469 u31 31) u61 61),Z2367,Z3639⟩⟩,⟨⟨⟨Z176,Z3902,Z176,Z176⟩,(R u82 Z903 82),Z1782,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z402,Z3979,Z402,Z402⟩,Z1156,Z2031,Z2997⟩,⟨⟨Z588,Z4056,Z588,Z588⟩,(R u82 Z1328 82),Z2229,Z3456⟩,⟨⟨Z735,Z4141,Z735,Z735⟩,Z1504,Z2453,Z3718⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3922 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,(R u98 Z1837 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z440 65),Z3999,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z621,Z4075,Z621,Z621⟩,Z1370,Z2307,Z3510⟩,⟨⟨Z784,Z4164,Z784,Z784⟩,Z1542,(R (R Z2538 u97 97) u114 114),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,Z812,(R (R Z1628 u31 31) u64 64),Z2655⟩,⟨⟨Z305,Z3946,Z305,Z305⟩,(R Z1046 u23 23),(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z517,(R Z4024 u23 23),Z517,Z517⟩,Z1251,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z659,(R Z4110 u103 103),Z659,Z659⟩,Z1428,Z2349,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2700⟩,⟨⟨Z354,Z3965,Z354,Z354⟩,(R u18 Z1094 18),(R u55 Z1961 55),Z2965⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,(R u18 Z1293 18),(R (R Z2195 u47 47) u59 59),Z3384⟩,⟨⟨Z714,Z4128,Z714,Z714⟩,(R u95 Z1474 95),Z2371,Z3656⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3907,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1799,Z2776⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,(R u95 Z1166 95),Z2053,Z3004⟩,⟨⟨Z596,Z4061,Z596,Z596⟩,(R u82 Z1334 82),Z2235,Z3464⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4151,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1514,(R (R Z2460 u47 47) u64 64),Z3730⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3926,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z981 18),Z1852,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1217,Z2089,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z626,(R Z4079 u103 103),Z626,Z626⟩,Z1381,(R Z2324 u111 111),Z3546⟩,⟨Z788,Z1548,(R u34 (R u18 Z2560 18) 34),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3854,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z816,(R u95 Z1635 95),Z2678⟩,⟨⟨Z318,Z3951,Z318,Z318⟩,Z1064,(R u34 Z1923 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z524,(R Z4029 u23 23),Z524,Z524⟩,Z1265,(R u34 Z2135 34),Z3319⟩,⟨⟨Z667,Z4114,Z667,Z667⟩,Z1436,Z2357,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z864 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u55 Z2713 55)⟩,⟨⟨Z389,Z3970,Z389,Z389⟩,(R u82 Z1109 82),(R u55 Z1974 55),Z2977⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,(R u18 Z1303 18),(R (R Z2218 u108 108) u111 111),Z3412⟩,⟨⟨Z719,Z4132,Z719,Z719⟩,Z1481,Z2377,Z3684⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3913,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z940 u23 23),(R u34 Z1811 34),Z2787⟩,⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1196,Z2057,(R Z3015 u114 114)⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,Z1355,Z2242,Z3489⟩,⟨⟨(R Z772 u111 111),Z4156,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1533,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3739⟩⟩,⟨⟨⟨Z247,Z3931,Z247,Z247⟩,Z995,Z1875,(R u55 Z2860 55)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1224,Z2096,Z3196⟩,⟨⟨Z633,Z4087,Z633,Z633⟩,Z1395,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨Z792,(R u127 (R u95 Z1589 95) 127),(R u55 Z2607 55),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,Z820,(R Z1658 u128 128),Z2682⟩,⟨⟨Z331,Z3957,Z331,Z331⟩,Z1076,(R u98 Z1938 98),Z2946⟩,⟨⟨Z531,(R Z4033 u23 23),Z531,Z531⟩,Z1277,(R u98 Z2152 98),Z3325⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,Z1440,Z2362,Z3632⟩⟩,⟨⟨⟨Z139,Z3898,Z139,Z139⟩,(R u18 Z894 18),Z1763,Z2736⟩,⟨⟨Z398,Z3975,Z398,Z398⟩,(R u82 Z1119 82),Z2013,Z2991⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨⟨Z723,Z4137,Z723,Z723⟩,Z1500,Z2381,Z3703⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3917,(R u1 Z213 1),(R u1 Z213 1)⟩,Z961,Z1824,Z2794⟩,⟨⟨(R u1 Z424 1),Z3995,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1202,Z2064,Z3087⟩,⟨⟨(R Z616 u108 108),Z4070,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨⟨Z780,Z4160,Z780,Z780⟩,Z1538,Z2488,Z3758⟩⟩,⟨⟨⟨Z287,Z3937,Z287,Z287⟩,(R u82 Z1007 82),Z1898,(R u55 Z2866 55)⟩,⟨⟨(R Z484 u2 2),Z4015,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1228,Z2106,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z646,Z4099,Z646,Z646⟩,Z1404,Z2332,Z3578⟩,⟨Z796,(R u127 (R u95 Z1597 95) 127),Z2630,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3835,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z808,Z1617,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z300,(R Z3943 u23 23),Z300,Z300⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4020 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1242,Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z653,(R Z4106 u103 103),Z653,Z653⟩,Z1423,Z2343,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,Z826,(R u34 Z1719 34),(R Z2696 u114 114)⟩,⟨⟨(R Z351 u103 103),Z3962,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z542,Z4039,Z542,Z542⟩,Z1287,Z2170,Z3339⟩,⟨⟨Z703,Z4124,Z703,Z703⟩,(R (R Z1470 u31 31) u61 61),Z2368,Z3641⟩⟩,⟨⟨⟨Z184,Z3903,Z184,Z184⟩,(R u82 Z906 82),Z1792,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z403,Z3980,Z403,Z403⟩,(R u95 Z1157 95),Z2034,Z2998⟩,⟨⟨Z590,Z4057,Z590,Z590⟩,(R u82 Z1329 82),Z2230,Z3460⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4143,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1509,(R (R Z2456 u47 47) u64 64),Z3719⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3923,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),(R u98 Z1838 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,Z2083,Z3112⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,(R u95 Z1372 95),Z2309,Z3521⟩,⟨⟨Z785,Z4165,Z785,Z785⟩,Z1545,(R (R Z2539 u97 97) u114 114),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,Z813,(R (R Z1629 u31 31) u64 64),Z2656⟩,⟨⟨Z307,Z3947,Z307,Z307⟩,Z1053,(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨Z518,(R Z4025 u23 23),Z518,Z518⟩,Z1256,(R u34 Z2128 34),(R Z3229 u128 128)⟩,⟨⟨Z663,(R Z4111 u103 103),Z663,Z663⟩,Z1430,Z2351,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R u55 Z2703 55)⟩,⟨⟨Z363,Z3966,Z363,Z363⟩,(R u18 Z1095 18),(R u55 Z1964 55),Z2966⟩,⟨⟨Z547,Z4044,Z547,Z547⟩,(R u18 Z1297 18),(R (R Z2196 u47 47) u59 59),Z3385⟩,⟨⟨Z715,Z4129,Z715,Z715⟩,(R u95 Z1475 95),Z2374,Z3670⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3909,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R u34 Z1800 34),Z2781⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u95 Z1169 95),Z2054,Z3007⟩,⟨⟨Z597,Z4062,Z597,Z597⟩,Z1337,Z2236,Z3465⟩,⟨⟨(R u95 Z753 95),Z4153,(R u95 Z753 95),(R u95 Z753 95)⟩,Z1515,Z2476,Z3733⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3928 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z982 18),Z1854,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1218,Z2091,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,(R u95 Z1384 95),(R (R Z2325 u111 111) u125 125),Z3547⟩,⟨Z789,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2561 18) 34),Z3793⟩⟩⟩,⟨⟨⟨⟨Z88,Z3858,Z88,Z88⟩,Z817,(R u95 Z1638 95),Z2679⟩,⟨⟨(R Z323 u23 23),Z3952,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1065,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z525,(R Z4030 u23 23),Z525,Z525⟩,Z1268,(R u34 Z2137 34),Z3321⟩,⟨⟨Z668,Z4115,Z668,Z668⟩,Z1437,Z2358,Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z866 65) 82),Z1746,(R u55 Z2716 55)⟩,⟨⟨Z392,Z3971,Z392,Z392⟩,(R u82 Z1113 82),(R u55 Z1977 55),Z2978⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,(R u18 Z1305 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3417⟩,⟨⟨Z720,Z4133,Z720,Z720⟩,(R u95 Z1484 95),Z2378,Z3686⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3914,(R u1 Z206 1),(R u1 Z206 1)⟩,Z950,(R u34 Z1812 34),Z2788⟩,⟨⟨(R u1 Z420 1),Z3988,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1197,(R Z2058 u103 103),(R Z3016 u114 114)⟩,⟨⟨(R Z613 u108 108),(R Z4067 u103 103),(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1362 u31 31),Z2243,Z3491⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1534,(R (R Z2485 u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨Z261,Z3934,Z261,Z261⟩,(R u82 Z997 82),Z1886,(R u55 Z2862 55)⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,Z1225,Z2097,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z634,Z4091,Z634,Z634⟩,Z1399,Z2329,Z3572⟩,⟨Z793,(R u127 (R u95 Z1592 95) 127),(R u55 Z2613 55),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,Z821,(R u34 (R u1 Z1663 1) 34),Z2690⟩,⟨⟨Z332,Z3958,Z332,Z332⟩,(R u18 Z1077 18),(R u98 Z1942 98),Z2947⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,Z1280,(R u98 Z2160 98),Z3327⟩,⟨⟨Z695,Z4120,Z695,Z695⟩,Z1441,Z2363,Z3633⟩⟩,⟨⟨⟨Z141,Z3899,Z141,Z141⟩,(R u18 (R Z900 u2 2) 18),Z1769,Z2745⟩,⟨⟨Z399,Z3976,Z399,Z399⟩,(R u82 Z1120 82),Z2016,Z2992⟩,⟨⟨Z564,(R Z4053 u103 103),Z564,Z564⟩,(R u82 Z1322 82),Z2224,Z3439⟩,⟨⟨Z724,Z4138,Z724,Z724⟩,Z1501,Z2435,Z3704⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3918,(R u65 Z221 65),(R u65 Z221 65)⟩,Z962,(R u98 Z1826 98),Z2795⟩,⟨⟨(R u1 Z426 1),Z3996,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1205 u23 23),Z2067,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z617 u108 108),Z4071,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3498⟩,⟨⟨Z781,Z4161,Z781,Z781⟩,Z1539,Z2511,Z3759⟩⟩,⟨⟨⟨Z288,Z3938,Z288,Z288⟩,(R u82 Z1008 82),(R (R Z1899 u97 97) u103 103),(R u55 Z2869 55)⟩,⟨⟨Z486,Z4016,Z486,Z486⟩,Z1229,Z2109,Z3220⟩,⟨⟨Z648,Z4101,Z648,Z648⟩,Z1406,Z2333,Z3579⟩,⟨Z797,(R u127 (R u95 Z1598 95) 127),Z2636,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,Z809,Z1618,Z2647⟩,⟨⟨Z302,Z3944,Z302,Z302⟩,Z1021,(R u34 Z1910 34),(R Z2908 u119 119)⟩,⟨⟨Z512,(R (R Z4022 u23 23) u103 103),Z512,Z512⟩,Z1247,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z654,(R Z4108 u103 103),Z654,Z654⟩,Z1424,Z2344,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),(R Z2697 u114 114)⟩,⟨⟨(R Z352 u103 103),(R Z3963 u23 23),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u18 Z1088 18),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z543,Z4040,Z543,Z543⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨⟨Z709,Z4125,Z709,Z709⟩,(R (R Z1471 u31 31) u61 61),Z2369,Z3642⟩⟩,⟨⟨⟨Z185,Z3904,Z185,Z185⟩,(R u82 Z907 82),(R (R Z1794 u97 97) u103 103),Z2753⟩,⟨⟨Z404,(R Z3981 u23 23),Z404,Z404⟩,(R u95 Z1160 95),Z2051,Z3001⟩,⟨⟨Z593,Z4059,Z593,Z593⟩,(R u82 Z1331 82),Z2231,Z3462⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4145,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1510,(R (R Z2458 u47 47) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3924,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),(R u98 Z1841 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,Z2086,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z624,Z4077,Z624,Z624⟩,(R u95 Z1373 95),Z2311,Z3524⟩,⟨⟨Z786,Z4166,Z786,Z786⟩,Z1546,(R u34 (R u18 Z2551 18) 34),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,Z814,(R (R Z1630 u31 31) u64 64),Z2668⟩,⟨⟨Z309,(R Z3949 u103 103),Z309,Z309⟩,Z1058,(R u34 Z1918 34),Z2912⟩,⟨⟨Z519,(R Z4026 u23 23),Z519,Z519⟩,Z1259,(R u34 Z2131 34),Z3317⟩,⟨⟨Z664,(R Z4112 u103 103),Z664,Z664⟩,Z1432,Z2354,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R u55 Z2704 55)⟩,⟨⟨Z377,Z3967,Z377,Z377⟩,(R u82 Z1103 82),(R u55 Z1968 55),Z2968⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,(R u18 Z1299 18),Z2211,Z3395⟩,⟨⟨Z716,Z4130,Z716,Z716⟩,(R u95 Z1476 95),Z2375,Z3680⟩⟩,⟨⟨⟨Z194,Z3910,Z194,Z194⟩,Z937,(R u34 Z1802 34),Z2782⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1178 u119 119),Z2055,Z3010⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,Z1341,Z2240,Z3467⟩,⟨⟨(R u95 Z756 95),Z4154,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1516,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3735⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3929,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z983 18),Z1866,(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,Z2093,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z630,Z4083,Z630,Z630⟩,(R Z1391 u123 123),(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨Z790,(R u127 (R u95 Z1586 95) 127),Z2594,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,Z818,(R u95 Z1640 95),Z2680⟩,⟨⟨Z328,Z3955,Z328,Z328⟩,Z1069,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z529,(R Z4031 u23 23),Z529,Z529⟩,Z1271,(R u98 Z2148 98),Z3323⟩,⟨⟨Z670,Z4116,Z670,Z670⟩,Z1438,Z2359,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z886 18),Z1751,Z2732⟩,⟨⟨Z393,Z3972,Z393,Z393⟩,(R u82 Z1114 82),(R Z1980 u47 47),Z2989⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,(R u18 Z1306 18),(R (R Z2220 u108 108) u123 123),Z3424⟩,⟨⟨Z721,Z4135,Z721,Z721⟩,(R u95 Z1485 95),Z2379,Z3690⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3915,(R u1 Z207 1),(R u1 Z207 1)⟩,Z952,(R u34 Z1813 34),Z2789⟩,⟨⟨(R u1 Z421 1),(R Z3993 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1199,(R Z2059 u103 103),(R Z3017 u114 114)⟩,⟨⟨(R Z614 u108 108),Z4068,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1363 u31 31) u59 59),Z2247,Z3493⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,Z1535,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3935,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z998 82),Z1887,(R u55 Z2863 55)⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,Z1226,Z2102,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z643,Z4093,Z643,Z643⟩,Z1400,Z2330,Z3574⟩,⟨Z794,(R u127 (R u95 Z1594 95) 127),Z2623,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,Z822,(R u34 (R u1 Z1666 1) 34),Z2691⟩,⟨⟨Z334,Z3959,Z334,Z334⟩,(R u18 Z1081 18),(R u98 Z1943 98),Z2948⟩,⟨⟨Z536,Z4035,Z536,Z536⟩,Z1282,(R u98 Z2161 98),Z3328⟩,⟨⟨Z699,Z4121,Z699,Z699⟩,Z1442,Z2364,Z3635⟩⟩,⟨⟨⟨Z159,(R Z3900 u23 23),Z159,Z159⟩,(R u82 Z901 82),Z1780,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z400,Z3977,Z400,Z400⟩,(R u82 Z1121 82),Z2019,Z2994⟩,⟨⟨Z565,Z4054,Z565,Z565⟩,(R u82 Z1323 82),Z2226,Z3445⟩,⟨⟨Z726,Z4139,Z726,Z726⟩,Z1502,Z2448,Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3919,(R u65 Z225 65),(R u65 Z225 65)⟩,Z964,(R u98 Z1828 98),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2070,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,(R u95 Z1368 95),(R (R Z2300 u47 47) u61 61),Z3501⟩,⟨⟨Z782,Z4162,Z782,Z782⟩,Z1540,Z2525,Z3760⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3939,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1009 82),(R (R Z1900 u97 97) u103 103),Z2897⟩,⟨⟨Z489,(R Z4017 u23 23),Z489,Z489⟩,Z1235,(R Z2112 u97 97),Z3221⟩,⟨⟨Z650,(R Z4103 u103 103),Z650,Z650⟩,Z1407,Z2337,Z3589⟩,⟨Z804,(R u127 (R u95 Z1599 95) 127),(R (R Z2641 u119 119) u123 123),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,(R Z1627 u31 31),Z2652⟩,⟨⟨Z304,Z3945,Z304,Z304⟩,Z1023,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z513,(R Z4023 u23 23),Z513,Z513⟩,Z1248,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z657,(R Z4109 u103 103),Z657,Z657⟩,Z1426,Z2345,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1723 34),(R Z2699 u114 114)⟩,⟨⟨Z353,Z3964,Z353,Z353⟩,(R u18 Z1089 18),Z1955,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z544,Z4041,Z544,Z544⟩,(R u18 Z1290 18),(R (R Z2193 u47 47) u59 59),Z3372⟩,⟨⟨Z713,Z4127,Z713,Z713⟩,(R (R Z1473 u31 31) u61 61),Z2370,Z3644⟩⟩,⟨⟨⟨Z187,(R Z3906 u103 103),Z187,Z187⟩,(R u82 Z910 82),(R (R Z1795 u97 97) u103 103),Z2773⟩,⟨⟨Z405,(R Z3982 u23 23),Z405,Z405⟩,(R u95 Z1163 95),Z2052,Z3003⟩,⟨⟨Z594,Z4060,Z594,Z594⟩,(R u82 Z1332 82),Z2233,Z3463⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4149,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1513,(R (R Z2459 u47 47) u64 64),Z3724⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3925,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z974 18),(R Z1850 u108 108),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z625,Z4078,Z625,Z625⟩,(R u95 Z1379 95),(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨⟨Z787,Z4167,Z787,Z787⟩,Z1547,(R u34 (R u18 Z2557 18) 34),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3849,(R u65 Z31 65),(R u65 Z31 65)⟩,Z815,(R (R Z1631 u31 31) u64 64),Z2670⟩,⟨⟨Z315,Z3950,Z315,Z315⟩,Z1059,(R u34 Z1922 34),Z2922⟩,⟨⟨Z522,(R Z4028 u23 23),Z522,Z522⟩,Z1260,(R u34 Z2132 34),Z3318⟩,⟨⟨Z665,(R Z4113 u103 103),Z665,Z665⟩,Z1433,Z2356,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2710⟩,⟨⟨Z386,(R Z3969 u103 103),Z386,Z386⟩,(R u82 Z1107 82),(R u55 Z1970 55),Z2969⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,(R u18 Z1302 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3399⟩,⟨⟨Z718,Z4131,Z718,Z718⟩,Z1478,Z2376,Z3683⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3912,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z939 u23 23),(R u34 Z1810 34),Z2783⟩,⟨⟨(R u1 Z414 1),Z3986,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1182,Z2056,(R Z3013 u114 114)⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,Z1344,Z2241,Z3488⟩,⟨⟨(R u95 Z762 95),Z4155,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1532,(R (R Z2483 u108 108) u111 111),Z3737⟩⟩,⟨⟨⟨Z244,Z3930,Z244,Z244⟩,(R u18 Z985 18),Z1867,Z2859⟩,⟨⟨(R u65 Z452 65),Z4010,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,Z2094,Z3177⟩,⟨⟨Z632,Z4085,Z632,Z632⟩,Z1394,(R Z2327 u125 125),Z3559⟩,⟨Z791,(R u127 (R u95 Z1588 95) 127),(R u55 Z2601 55),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,Z819,Z1644,Z2681⟩,⟨⟨Z329,Z3956,Z329,Z329⟩,Z1070,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z530,(R Z4032 u23 23),Z530,Z530⟩,Z1274,(R u98 Z2151 98),Z3324⟩,⟨⟨Z671,Z4118,Z671,Z671⟩,Z1439,Z2361,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z890 18),Z1753,Z2733⟩,⟨⟨Z394,Z3973,Z394,Z394⟩,(R u82 Z1115 82),Z2011,Z2990⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,(R u82 Z1316 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3432⟩,⟨⟨Z722,Z4136,Z722,Z722⟩,Z1490,Z2380,Z3697⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3916,(R u1 Z211 1),(R u1 Z211 1)⟩,Z953,(R u34 Z1815 34),Z2793⟩,⟨⟨(R u1 Z423 1),(R Z3994 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1200,(R Z2060 u103 103),Z3071⟩,⟨⟨(R Z615 u108 108),Z4069,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3495⟩,⟨⟨Z779,Z4159,Z779,Z779⟩,Z1536,(R (R Z2487 u108 108) u128 128),Z3756⟩⟩,⟨⟨⟨Z275,Z3936,Z275,Z275⟩,(R u82 Z1000 82),Z1888,(R u55 Z2865 55)⟩,⟨⟨(R Z483 u2 2),Z4014,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1227,Z2103,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z645,Z4095,Z645,Z645⟩,Z1401,Z2331,Z3575⟩,⟨Z795,(R u127 (R u95 Z1595 95) 127),Z2624,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z823,(R u34 (R u1 Z1668 1) 34),Z2692⟩,⟨⟨(R Z348 u103 103),Z3960,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1082 18),(R u98 Z1944 98),Z2958⟩,⟨⟨Z539,Z4036,Z539,Z539⟩,Z1283,(R u98 Z2163 98),Z3333⟩,⟨⟨Z700,Z4122,Z700,Z700⟩,Z1447,Z2365,Z3637⟩⟩,⟨⟨⟨Z172,Z3901,Z172,Z172⟩,(R u82 Z902 82),Z1781,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z401,Z3978,Z401,Z401⟩,Z1126,Z2020,Z2995⟩,⟨⟨Z571,Z4055,Z571,Z571⟩,(R u82 Z1325 82),Z2228,Z3452⟩,⟨⟨Z729,Z4140,Z729,Z729⟩,Z1503,Z2450,Z3716⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3921,(R u65 Z226 65),(R u65 Z226 65)⟩,Z967,(R u98 Z1829 98),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,Z2076,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z620,Z4074,Z620,Z620⟩,Z1369,(R (R Z2302 u47 47) u61 61),Z3505⟩,⟨⟨Z783,Z4163,Z783,Z783⟩,Z1541,(R (R Z2537 u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3940,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1010 82),(R (R Z1901 u97 97) u103 103),Z2898⟩,⟨⟨Z497,(R Z4018 u23 23),Z497,Z497⟩,Z1236,(R Z2114 u97 97),Z3222⟩,⟨⟨Z651,(R Z4104 u103 103),Z651,Z651⟩,Z1412,Z2339,Z3591⟩,⟨Z805,(R u95 Z1600 95),(R (R Z2642 u119 119) u123 123),Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
