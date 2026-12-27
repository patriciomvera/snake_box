import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577931 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63225610018867) (lf 1135028616360984732) (lf 102264782405656)) (node (lf 113811198828687) (lf 4228243487) (lf 59930565173323) (lf 102266795671606)) (node (lf 972861642219094152) (lf 15906480331) (lf 16309313747) (lf 15033172058)) (node (lf 811043) (lf 14295916693) (lf 1007679) (lf 811043))) (node (node (lf 13355786375) (lf 101717107957911) (lf 123709890961617) (lf 102265050841116)) (node (lf 1204243) (lf 630857) (lf 13429734148749317144652) (lf 113262180548666)) (node (lf 102814874558611) (lf 114363102478534) (lf 2040023) (lf 128658296356966)) (node (lf 58827831894059) (lf 14564384919) (lf 3178773) (lf 58827831894059))) (node (node (lf 10403029131) (lf 1531963) (lf 893029) (lf 13087522846)) (node (lf 117108525703317) (lf 127007486189767) (lf 7449927759) (lf 1597530)) (node (lf 846763051944411276) (lf 123709085573325) (lf 16712016089) (lf 846763051944411276)) (node (lf 1941681) (lf 136904298930389) (lf 3342667) (lf 1941681))) (node (node (lf 43432789811215) (lf 68723570860061) (lf 1044962122311188646) (lf 15704342563)) (node (lf 100615985488007) (lf 14027399305) (lf 132506990739664) (lf 123159127523406)) (node (lf 10671571086) (lf 8265082710607389065360) (lf 4722929499901061333084) (lf 10671571086)) (node (lf 96768768655502) (lf 68725987057755) (lf 102264245534736) (lf 96768768655502)))) (node (node (node (lf 1204363) (lf 92487031319405306755432466) (lf 6510338079) (lf 117657945423896)) (node (lf 7600842271574581174410) (lf 1540280) (lf 130307900334283) (lf 117659958689846)) (node (lf 1269787) (lf 15906611405) (lf 68727597867123) (lf 16107044954)) (node (lf 56628540153895) (lf 16443482325) (lf 576527829895462974) (lf 56628540153895))) (node (node (lf 11208417415) (lf 828762948696850582) (lf 15101264080) (lf 10469720092)) (node (lf 10403094675) (lf 1745091) (lf 139104127639757) (lf 12483076154)) (node (lf 837756402579759250) (lf 113813011087502) (lf 1990839) (lf 138553901154406)) (node (lf 15772016811) (lf 66526963769431) (lf 3309861) (lf 15772016811))) (node (node (lf 11476885643) (lf 4501284810151336230954) (lf 495453140528414758) (lf 123155906297886)) (node (lf 30238650343447) (lf 118211393151111) (lf 1974385) (lf 15436636262)) (node (lf 990895282651824268) (lf 132505178595529) (lf 1121530463204868280) (lf 990895282651824268)) (node (lf 1433647) (lf 136904298930329) (lf 3342697) (lf 1433647))) (node (node (lf 87420906365063) (lf 12685107357) (lf 66528037642313) (lf 13087653934)) (node (lf 7896026202252887867526) (lf 1663051) (lf 1085497268139327664) (lf 133054732320846)) (node (lf 18144022470673) (lf 8855446076609772716176) (lf 139104127525053) (lf 18144022470673)) (node (lf 62125695688721) (lf 68725987057693) (lf 9664413712) (lf 62125695688721)))) (node (node (node (lf 2617319431) (lf 133053390700723) (lf 6376054863) (lf 128653061865496)) (node (lf 114908697059465) (lf 581699) (lf 129758144512170) (lf 126456051843126)) (node (lf 32437673615379) (lf 4058707078566841499718) (lf 139104664576213) (lf 126458870415456)) (node (lf 88859811084653856798556166) (lf 1761367) (lf 8658034801) (lf 88859811084653856798556166))) (node (node (lf 13745036271623) (lf 31339772715033) (lf 106993846205060452603936802) (lf 131951865233436)) (node (lf 12013756563) (lf 116561924391106) (lf 16175177933) (lf 133053390143546)) (node (lf 1286173) (lf 62128917192783) (lf 1117025763931635894) (lf 138554169589866)) (node (lf 129204361715851) (lf 123709622509781) (lf 3309875) (lf 129204361715851))) (node (node (lf 86321394720907) (lf 102816351084699) (lf 128108608643271) (lf 133051511095326)) (node (lf 87421443301523) (lf 7047028807) (lf 4722875450107926216784) (lf 16107724912)) (node (lf 3468267126628559306774) (lf 132505178595473) (lf 8389615675) (lf 3468267126628559306774)) (node (lf 4058562945784431853582) (lf 67626206978131) (lf 3309941) (lf 4058562945784431853582))) (node (node (lf 113810124972175) (lf 2072765) (lf 132506789404873) (lf 123156980039726)) (node (lf 3246879176145877778440) (lf 99740291179273090748661770) (lf 549502933931933778) (lf 123159664394326)) (node (lf 53328528793617) (lf 63228026216531) (lf 139104060407996) (lf 53328528793617)) (node (lf 11879702673) (lf 123709890863261) (lf 131951059927056) (lf 11879702673)))) (node (node (node (lf 4764917767) (lf 279253966913945638) (lf 4722803383716721393744) (lf 138548666662936)) (node (lf 7674638247921714299016) (lf 1630403) (lf 129207784521898) (lf 136351656640566)) (node (lf 50031738707987) (lf 114912858300615) (lf 136355885498580) (lf 136354475212896)) (node (lf 126456052375686) (lf 423386749323591702) (lf 3187075) (lf 126456052375686))) (node (node (lf 109961364447366) (lf 12416639129) (lf 133056343859394) (lf 95668115193886)) (node (lf 29139004497941) (lf 47834057990151) (lf 7584210991) (lf 13826023502)) (node (lf 121506572230805) (lf 53331750395921) (lf 576527280542253112) (lf 136355683172466)) (node (lf 1400973) (lf 136904298930391) (lf 3260741) (lf 1400973))) (node (node (lf 13758505101) (lf 103366643761306) (lf 128108608413863) (lf 12214255651)) (node (lf 118208171548823) (lf 15638012103) (lf 132507057856721) (lf 16912449603)) (node (lf 87421577519247) (lf 132506252353737) (lf 8255266907) (lf 87421577519247)) (node (lf 97318524477583) (lf 4501428942383386017818) (lf 85771570872336) (lf 97318524477583))) (node (node (lf 113811198697611) (lf 4228341807) (lf 136355080093896) (lf 131953073193006)) (node (lf 101715094462601) (lf 927853687049044106) (lf 16443662563) (lf 131955757547606)) (node (lf 53328528744465) (lf 1744981) (lf 1056863) (lf 53328528744465)) (node (lf 1974449) (lf 1135030266232471756) (lf 85772107743256) (lf 1974449))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 6510338139) (lf 10201096216)) (node (lf 6420178585566483398790) (lf 12685090993) (lf 4501501009324950700074) (lf 12214362166)) (node (lf 972878684850667668) (lf 14832771277) (lf 16309313715) (lf 827482)) (node (lf 1315106070263562274) (lf 14832836821) (lf 909407) (lf 1315106070263562274))) (node (node (lf 10134610055) (lf 12416639155) (lf 123709823844560) (lf 13087506460)) (node (lf 3422724115) (lf 11953940565911115726914) (lf 139104396091627) (lf 117660227125306)) (node (lf 102814874558603) (lf 936862535504150670) (lf 2039991) (lf 131956831289446)) (node (lf 58827026554891) (lf 14430036119) (lf 3277077) (lf 58827026554891))) (node (node (lf 10403045515) (lf 33539064487979) (lf 958565) (lf 113260301500446)) (node (lf 116558434312338) (lf 113812943986823) (lf 7449927727) (lf 15033172035)) (node (lf 990878240020267148) (lf 132505178595533) (lf 16712016057) (lf 990878240020267148)) (node (lf 1548429) (lf 123709622493337) (lf 3318163) (lf 1548429))) (node (node (lf 43433863553039) (lf 1548475) (lf 1908841) (lf 100067235512366)) (node (lf 118208171532423) (lf 15638143177) (lf 132506990739632) (lf 126457662455886)) (node (lf 10671538318) (lf 8855378520966094717072) (lf 4722929499901061201980) (lf 10671538318)) (node (lf 96218677297294) (lf 53332555816989) (lf 13087408144) (lf 96218677297294)))) (node (node (node (lf 1597579) (lf 133603213631667) (lf 6376087639) (lf 10201284632)) (node (lf 7600842271574581174406) (lf 1540272) (lf 130307900137643) (lf 12214550582)) (node (lf 32437673631771) (lf 14832738445) (lf 66528306159669) (lf 16241279066)) (node (lf 30239724199943) (lf 14832803989) (lf 8658067577) (lf 30239724199943))) (node (node (lf 13355901063) (lf 1515577) (lf 123709823844560) (lf 123155772080156)) (node (lf 12013707411) (lf 1679561) (lf 16980484331) (lf 126456320278586)) (node (lf 837756402579759242) (lf 1712209) (lf 1892567) (lf 131957099724906)) (node (lf 15772115115) (lf 53332287348761) (lf 3326245) (lf 15772115115))) (node (node (lf 13624369291) (lf 4501284810151336230938) (lf 495453140528185382) (lf 126454441230366)) (node (lf 47830836387863) (lf 127007486173319) (lf 62129856946257) (lf 15704342595)) (node (lf 1302559) (lf 114912858284177) (lf 8389615731) (lf 1302559)) (node (lf 61026049810471) (lf 9150593986187843240136) (lf 3244397) (lf 61026049810471))) (node (node (lf 96216999387271) (lf 16980091067) (lf 66528037642281) (lf 113261375242286)) (node (lf 7896026205551422750854) (lf 50033081294923) (lf 1990771) (lf 136353267253326)) (node (lf 53328528793629) (lf 1728595) (lf 139104597410012) (lf 53328528793629)) (node (lf 1450159) (lf 139103322218709) (lf 123154966773776) (lf 1450159)))) (node (node (node (lf 1543626759) (lf 133053122240658) (lf 6376054815) (lf 131951596797976)) (node (lf 114910844559497) (lf 614467) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 32437673615371) (lf 4058707078566841499662) (lf 139104933028053) (lf 128657893703776)) (node (lf 127005875364007) (lf 52232641470535) (lf 8658034785) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 66524279136297) (lf 106994141370980030466244642) (lf 133051376877596)) (node (lf 14161240211) (lf 1630279) (lf 7584211051) (lf 136351925076026)) (node (lf 33537319477275) (lf 53331750412305) (lf 2039929) (lf 133057014022256)) (node (lf 1053944579064422538) (lf 136903762043093) (lf 3350935) (lf 1053944579064422538))) (node (node (lf 9731940491) (lf 846779546229620890) (lf 128108608643239) (lf 136350046027806)) (node (lf 118207768879251) (lf 7047028745) (lf 4722875450107926216752) (lf 16241942642)) (node (lf 3468267126628559306766) (lf 132506252353741) (lf 8255332459) (lf 3468267126628559306766)) (node (lf 4058562945784431820814) (lf 4501428942933745877066) (lf 3252619) (lf 4058562945784431820814))) (node (node (lf 113811198713999) (lf 16980091037) (lf 136905372803273) (lf 11677769774)) (node (lf 84122774184073) (lf 129206509478091) (lf 549502933931933746) (lf 14362124374)) (node (lf 18143888220177) (lf 118211795902611) (lf 1139544861982818492) (lf 18143888220177)) (node (lf 16174686383) (lf 139103322218653) (lf 133050571571216) (lf 16174686383)))) (node (node (node (lf 9597689991) (lf 279253966913945622) (lf 4722803383716721393696) (lf 86871887822876)) (node (lf 936845489248256140) (lf 1663171) (lf 1941613) (lf 138550679928886)) (node (lf 87421711769747) (lf 114912858300559) (lf 138554908754132) (lf 138553498501216)) (node (lf 3825541159) (lf 423386749323493398) (lf 3293443) (lf 3825541159))) (node (node (lf 1138699) (lf 16711622839) (lf 133056612294850) (lf 100066161770526)) (node (lf 10182981059645553156114) (lf 56630687883271) (lf 7449960551) (lf 14362001475)) (node (lf 103914386186381) (lf 62128917192777) (lf 576527279736946744) (lf 138554706460786)) (node (lf 1941675) (lf 123709622509721) (lf 3293509) (lf 1941675))) (node (node (lf 13758603405) (lf 102816283967642) (lf 15504007335) (lf 14362001443)) (node (lf 118207768879239) (lf 13490512009) (lf 132507057856689) (lf 16913031292)) (node (lf 87421510402190) (lf 123709085524113) (lf 8255266875) (lf 87421510402190)) (node (lf 96218744414351) (lf 1810525) (lf 86871082516496) (lf 96218744414351))) (node (node (lf 96217938911367) (lf 4228341791) (lf 136355549880520) (lf 133052584837166)) (node (lf 119309428007061) (lf 1053954476615417994) (lf 16443662547) (lf 133055269191766)) (node (lf 319523) (lf 7852433429) (lf 1056831) (lf 319523)) (node (lf 16174686353) (lf 1008927826794610844) (lf 86871619387416) (lf 16174686353))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 6510338135) (lf 13087473688)) (node (lf 7600770206283894702214) (lf 12617973936) (lf 4501501009324950503466) (lf 13087719478)) (node (lf 972878684850667656) (lf 15906513101) (lf 1099011914909499570) (lf 15435874394)) (node (lf 1368103) (lf 16443449557) (lf 909375) (lf 1368103))) (node (node (lf 11208351879) (lf 12416639143) (lf 15101296856) (lf 113260167282716)) (node (lf 1812127763) (lf 1646787) (lf 132507057873101) (lf 12482986042)) (node (lf 102815008776339) (lf 114363102478478) (lf 1990887) (lf 133056342933606)) (node (lf 12550791339) (lf 972895731106496662) (lf 3293461) (lf 12550791339))) (node (node (lf 11476787339) (lf 67623924949019) (lf 1892455) (lf 117658348077086)) (node (lf 116558702747794) (lf 118210990497927) (lf 7449731119) (lf 15033983072)) (node (lf 990895282651873428) (lf 114912858316945) (lf 16711884985) (lf 990895282651873428)) (node (lf 1941693) (lf 136904298930377) (lf 3309923) (lf 1941693))) (node (node (lf 43433863667727) (lf 12685107357) (lf 66528037642343) (lf 102266258800686)) (node (lf 118209782210711) (lf 14564270217) (lf 132506990543024) (lf 128656685744206)) (node (lf 87421510402190) (lf 8855446076609906966672) (lf 4722929499900524331068) (lf 87421510402190)) (node (lf 1450033) (lf 51133398294557) (lf 113259361976336) (lf 1450033)))) (node (node (node (lf 1597587) (lf 133603213598867) (lf 6376087631) (lf 123155503644696)) (node (lf 1187857) (lf 1507504) (lf 129207851638955) (lf 123157516910646)) (node (lf 50029859676187) (lf 1695823) (lf 112434676543674628493180980) (lf 16643981402)) (node (lf 56628540203047) (lf 16443416725) (lf 8658067569) (lf 56628540203047))) (node (node (lf 13356032135) (lf 31339772813337) (lf 1859683) (lf 126454307012636)) (node (lf 10403111059) (lf 1745097) (lf 139104396091597) (lf 128655343566906)) (node (lf 837755303000948874) (lf 53331750412365) (lf 1892535) (lf 133056611369066)) (node (lf 102816082649227) (lf 66526426882073) (lf 3309863) (lf 102816082649227))) (node (node (lf 13624500363) (lf 4501284810151336165402) (lf 495452590436827174) (lf 128653464518686)) (node (lf 47832447000599) (lf 7896134315035445444742) (lf 70926084186161) (lf 15705071722)) (node (lf 17044242358287) (lf 132506252353743) (lf 8389615723) (lf 17044242358287)) (node (lf 61026049777679) (lf 9150562459341049888920) (lf 3162479) (lf 61026049777679))) (node (node (lf 113809185431687) (lf 139100906021021) (lf 108807751488355205353373736) (lf 117659421818926)) (node (lf 1253401) (lf 58829979639883) (lf 67627817787443) (lf 138552290541646)) (node (lf 18144022437905) (lf 50033618231379) (lf 139104597409980) (lf 18144022437905)) (node (lf 11879702673) (lf 123709890928797) (lf 126453501706256) (lf 11879702673)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 6375989279) (lf 133051108442136)) (node (lf 792713258540826760) (lf 680003) (lf 129758144315562) (lf 131953610063926)) (node (lf 50029859659787) (lf 4058707078566841466894) (lf 1135043461982863572) (lf 131956428636256)) (node (lf 127005338427527) (lf 52232641470487) (lf 8657969249) (lf 127005338427527))) (node (node (lf 84122371432583) (lf 66524279136281) (lf 133606435250403) (lf 136349911810076)) (node (lf 7748434236364146507923) (lf 47834058006599) (lf 7584211047) (lf 138550948364346)) (node (lf 51129505521691) (lf 62127843434513) (lf 576527280542384216) (lf 136355548954736)) (node (lf 1450155) (lf 119311441764505) (lf 3178821) (lf 1450155))) (node (node (lf 10537246859) (lf 103366643826858) (lf 15638257863) (lf 138549069316126)) (node (lf 87421443301511) (lf 14027399367) (lf 4722875450107926020144) (lf 16643981379)) (node (lf 3468267126628559273998) (lf 123709085556881) (lf 8255332443) (lf 3468267126628559273998)) (node (lf 4058562945234340462606) (lf 4501428942933745877018) (lf 3187075) (lf 4058562945234340462606))) (node (node (lf 96217938911371) (lf 16980091037) (lf 136355549880550) (lf 126455514972206)) (node (lf 101715094462613) (lf 113813212455051) (lf 549502933931802674) (lf 126458199326806)) (node (lf 53328528777241) (lf 133604958691475) (lf 1056891) (lf 53328528777241)) (node (lf 132503030849681) (lf 139103053717661) (lf 136349106503696) (lf 132503030849681)))) (node (node (node (lf 10134560903) (lf 279253966913847318) (lf 4722803383716721328160) (lf 95667980976156)) (node (lf 936845489248256136) (lf 1728707) (lf 68727060930667) (lf 12482797626)) (node (lf 87421711769739) (lf 114912858267791) (lf 2040051) (lf 15435874405)) (node (lf 1400875) (lf 423386199232135190) (lf 3326211) (lf 1400875))) (node (node (lf 5033385995) (lf 16711622809) (lf 827491) (lf 102265185058846)) (node (lf 86321931657363) (lf 98531217785703672605851654) (lf 7449960527) (lf 14362894422)) (node (lf 121506572181645) (lf 53331750363153) (lf 16712114393) (lf 138555109113976)) (node (lf 1548465) (lf 136903762043081) (lf 3342661) (lf 1548465))) (node (node (lf 1171471) (lf 1548349) (lf 127008828350631) (lf 737315)) (node (lf 100615985488019) (lf 14564335817) (lf 132507057660081) (lf 117661569302606)) (node (lf 87421510402190) (lf 132505178546321) (lf 8255135803) (lf 87421510402190)) (node (lf 96768768688294) (lf 53332555817045) (lf 95667175669776) (lf 96768768688294))) (node (node (lf 113810124955783) (lf 4228309039) (lf 1925227) (lf 136351119769646)) (node (lf 119309428007049) (lf 14027432139) (lf 16443662515) (lf 136353804124246)) (node (lf 352291) (lf 14564368595) (lf 1007727) (lf 352291)) (node (lf 1466419) (lf 1135030266232471708) (lf 95667712540696) (lf 1466419))))) (node (node (node (node (lf 1597575) (lf 63225610002451) (lf 6510338127) (lf 113259898847256)) (node (lf 7600842263877932630150) (lf 12617973936) (lf 4501501008774590709802) (lf 113261912113206)) (node (lf 972878684850651272) (lf 14027432077) (lf 2007157) (lf 15704342618)) (node (lf 30239724216359) (lf 14564368533) (lf 778303) (lf 30239724216359))) (node (node (lf 13355835527) (lf 12282290327) (lf 15101296848) (lf 117658213859356)) (node (lf 10134659219) (lf 1679555) (lf 16175177963) (lf 123157785346106)) (node (lf 102815008776331) (lf 114363102445710) (lf 1990871) (lf 136354877866086)) (node (lf 11745452171) (lf 1777753) (lf 3178789) (lf 11745452171))) (node (node (lf 13624270987) (lf 67623924883483) (lf 495453140528414790) (lf 10603937822)) (node (lf 1237015) (lf 127008023109831) (lf 110620845065368920025317422) (lf 15435874371)) (node (lf 990895282651873420) (lf 123709085573321) (lf 136905641238745) (lf 990895282651873420)) (node (lf 1941645) (lf 123709622395033) (lf 3342691) (lf 1941645))) (node (node (lf 87420906365067) (lf 16980091067) (lf 66527500754985) (lf 11677491246)) (node (lf 6715326495144419672198) (lf 15638012041) (lf 132506722107568) (lf 131955220676686)) (node (lf 18144022470681) (lf 8855446076609906933904) (lf 139104664395965) (lf 18144022470681)) (node (lf 26941189333009) (lf 68725718605853) (lf 117657408552976) (lf 26941189333009)))) (node (node (node (lf 106662426919046) (lf 102266796662930) (lf 6376087583) (lf 126454038577176)) (node (lf 97316511015049) (lf 1597507) (lf 129758144512202) (lf 12214640694)) (node (lf 50031738724379) (lf 61028331806795) (lf 139104933028083) (lf 16912449626)) (node (lf 56628540137479) (lf 9003002018649834406036) (lf 8658067553) (lf 56628540137479))) (node (node (lf 7305658333200028598407) (lf 66524279136309) (lf 63229100089443) (lf 128653330300956)) (node (lf 12013723795) (lf 1745101) (lf 16980517101) (lf 131953878499386)) (node (lf 837756402512576650) (lf 53331750412361) (lf 1761463) (lf 136355146301546)) (node (lf 129205167055019) (lf 66526963769369) (lf 3162419) (lf 129205167055019))) (node (node (lf 7453250302387237781643) (lf 4501284809600976371738) (lf 15638257891) (lf 131951999451166)) (node (lf 47832447049751) (lf 8486466154191170060422) (lf 70926084153393) (lf 16107044931)) (node (lf 52228882915343) (lf 123709085573265) (lf 8389615707) (lf 52228882915343)) (node (lf 4058562945784431853606) (lf 52233044189211) (lf 3285391) (lf 4058562945784431853606))) (node (node (lf 96217938927759) (lf 1548445) (lf 136905372803303) (lf 11677679662)) (node (lf 3246879176145877778452) (lf 50033081278475) (lf 64329148424243) (lf 14362034262)) (node (lf 53328528793625) (lf 63228026200147) (lf 139104597278908) (lf 53328528793625)) (node (lf 16174686383) (lf 139103322218701) (lf 128652524994576) (lf 16174686383)))) (node (node (node (lf 4764852231) (lf 1499191) (lf 1843297) (lf 136349643374616)) (node (lf 936828446616682632) (lf 811075) (lf 1062978719843958954) (lf 133053121708086)) (node (lf 50031738740763) (lf 4058707078016750108686) (lf 138555110105330) (lf 133055940280416)) (node (lf 100067236438150) (lf 423386749323591750) (lf 3162371) (lf 100067236438150))) (node (node (lf 109960827576454) (lf 66524279021593) (lf 128658297348290) (lf 138548935098396)) (node (lf 15944596496403) (lf 56630687948871) (lf 7584211023) (lf 13825065027)) (node (lf 103914386186389) (lf 62128917192781) (lf 576527280542384184) (lf 138554572243056)) (node (lf 1548459) (lf 123709622509769) (lf 3227973) (lf 1548459))) (node (node (lf 10537279629) (lf 103366643826842) (lf 15638257831) (lf 11677319203)) (node (lf 100615985504407) (lf 14564270279) (lf 4722875450107657584688) (lf 16644595832)) (node (lf 3468267126078467915790) (lf 132505178579089) (lf 8255332411) (lf 3468267126078467915790)) (node (lf 97318524510351) (lf 4501428942933745811482) (lf 83572547584016) (lf 97318524510351))) (node (node (lf 113810124955787) (lf 4228341815) (lf 131957033582792) (lf 128654538260526)) (node (lf 119307280507029) (lf 129206509461643) (lf 549502383035138098) (lf 128657222615126)) (node (lf 53328528777233) (lf 1089987672217763986) (lf 1056879) (lf 53328528777233)) (node (lf 1450129) (lf 139103053652125) (lf 138548129792016) (lf 1450129)))) (node (node (node (lf 11208302727) (lf 279253416822489110) (lf 4722803383716452892704) (lf 100066027552796)) (node (lf 936845489248239752) (lf 1859779) (lf 68727060930637) (lf 13087752250)) (node (lf 102815008792731) (lf 113813078204559) (lf 2040039) (lf 15704342629)) (node (lf 32438747488267) (lf 14564384967) (lf 3350935) (lf 32438747488267))) (node (node (lf 9597722763) (lf 136351858475160) (lf 860261) (lf 10603749406)) (node (lf 117108257235091) (lf 118211393167559) (lf 7449960495) (lf 737347)) (node (lf 121508719730837) (lf 62128917192721) (lf 16712114361) (lf 121508719730837)) (node (lf 1450125) (lf 119311441666201) (lf 3342663) (lf 1450125))) (node (node (lf 25840603766799) (lf 68723570860085) (lf 15503777959) (lf 15435874339)) (node (lf 118208171532435) (lf 15638077641) (lf 132506789224625) (lf 13825163342)) (node (lf 10671571094) (lf 132506252353681) (lf 2072701) (lf 10671571094)) (node (lf 96768768688270) (lf 53332555817037) (lf 100065222246416) (lf 96768768688270))) (node (node (lf 113811198697607) (lf 4228309023) (lf 61030211084363) (lf 138550143057966)) (node (lf 828746454143238280) (lf 14832738507) (lf 134706483716275) (lf 138552827412566)) (node (lf 417827) (lf 14832804051) (lf 1007711) (lf 417827)) (node (lf 32439284441139) (lf 1135030266232406172) (lf 100065759117336) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfe25a84b70dc5 0xc923a0c2dd0561 0x19d23a1c32905aa 0x19e23a2c7230972) (w 0x1d163a284b50986 0xc923a3c05f03a1 0x45c3534749868a 0x1d361df82b08e97)) (q (w 0x1aaa3a7c4650a69 0x16223a8c705022e 0x12d42c447538aba 0xa6c14f848e8eab) (w 0x1d6617e87408eaf 0xd2c158475b864e 0xbd4158434b868a 0x1d7e0d781e28ebb))) (q (q (w 0x18c23b0c18d039d 0x5823b1c70907c6 0x18f23b2c163015a 0x58a3b3c639035e) (w 0x118c29a476981aa 0xcfc0bc841e8ed7 0x15642ad86a48edb 0x12cc25d87228edf)) (q (w 0x100c20286ee8ee3 0x1bc420587008ee7 0x54a3b9c7730eeb 0x1d6c1944777822e) (w 0x100c20486468eb7 0x1c0420786488ef3 0x6840e847798ef2 0x1df61d4841e8ef7)))) (q (q (q (w 0x1dfe2f382c70bd9 0x16ba3c0c20d001d 0x119429d45af8baa 0x15b23c2c58b0f07) (w 0x13823c3c1b70376 0x99435a47898946 0x1e361e481068f17 0xa323c7c3c70851)) (q (w 0x9cc3c5479183e6 0x1e4e1a684288f17 0x57a3cac0d902c5 0x18e4336879781b2) (w 0x1e6e04081608f33 0x4023cec6bd001d 0x1a1a3cfc3bb01b2 0x3a3d0c6630102))) (q (q (w 0x1e8e331868500ea 0x10a23d2c2730ca9 0x102c32347a786b2 0x1eae13b863c8f53) (w 0x1eb6352854f0d69 0x1dca3d7c6c1001d 0x102c37f47b18f2e 0x1b6c00747b38e1e)) (q (w 0x1ede362800e8f6b 0xa323dcc69f001d 0x1ef614487bb837a 0x16ac151859f0b79) (w 0xfac1a382b08b7b 0x1efe212842907de 0x109a3e0c2c70641 0xac41f787c38682))))) (q (q (q (q (w 0x1f163df83c70786 0x1f1e1f783eb0561 0x15c43e4c1c10515 0x1d323e6c2710f97) (w 0x64c0ee43b5876a 0x19bc04086de8e9b 0x103420886ee8f9f 0x1af43e286dc8fa3)) (q (w 0x1b7a3e9c40b081a 0x1b823eac7af00ee 0x3a3ebc7b700ee 0x1af436e87d980ee) (w 0x1bc23edc7d7080a 0x1f6c3eec4070822 0x5840af80d101b2 0x1b8404086708fb7))) (q (q (w 0x1f86115821c8fbf 0x101436e80810cd9 0x2409447e38fbe 0xd0415841298256) (w 0x190c20986dc8257 0x105420886448fcb 0x102c34547e58fca 0x100c38747e78d12)) (q (w 0xc142b547e98e36 0x3a3f5c2b10a32 0x35c07f47ed8d0a 0x69c0ef47ef8472) (w 0x1fce0f5828a8fe3 0xea434c47f584e2 0x5823fbc68d0d12 0x1fee09387f980ee)))) (q (q (q (w 0x1a1c3fec7c50d35 0x98c34047ff8d0a 0x200e04081de9003 0x1a0413e81eb0cc9) (w 0x201e2a58562900b 0xa2a404c5b50545 0x201435a880b84e2 0x1e040938638901b)) (q (w 0x203e331866904fe 0x18ec34281270f01 0x203e407828104fa 0x204632784b70c85) (w 0x167e0c1859f0b55 0x57a2d5c07502c1 0x2056092881381a2 0x205e20984050c91))) (q (q (w 0x95a40cc1b504a9 0x99c144481b84ce 0x1a1440a800e903b 0x1d4335481f8d02) (w 0x4943d7482180ee 0x6bc0ee4823824e 0x49c03a8164904b 0x49c092800e904f)) (q (w 0x20ae04081649053 0x1072416c4350921 0xd643e3482f880a 0x20ce2c586549063) (w 0x1cda3c6c23d0f19 0x1a5241ac6ed069a 0x20c6342869b1062 0x20de2c7858b0e31)))))) (q (q (q (q (q (w 0x20e62c885950e31 0x20ee34685930d31 0x20f638d87f50ce1 0xd0419282ff084d) (w 0x7e4145483f8102 0x312421c2711083 0xb3a422c38b027e 0xbfc15848478532)) (q (w 0x212621383210536 0x1dbc356855d0e0d 0x1b2425a86d08edf 0x21361a088489097) (w 0x1094427c0a71089 0x1992428c107020a 0x18f2429c63904f6 0x214e429828104f2))) (q (q (w 0xe1c05481370189 0x35c3f7885102be 0x1912428c2390512 0x103c37747a98f52) (w 0x19323d4c7a90826 0x78a42ac64f0966 0x130432148578326 0x12f432648598c96)) (q (w 0x152c2c4485b8c86 0x194c207870c90bb 0x2186334800e90bf 0x2a41c581390189) (w 0x219635c800e90c7 0x205c37884090c89 0x1944217864c8813 0x219e0d681de902f)))) (q (q (q (w 0x11e2434c28103a5 0x21ae27284e305be 0x21b625d84b50e55 0x1aac325810b0c59) (w 0x1c542c9873490df 0xb8c27348399072 0x12fc33c487185ba 0x12cc33b48738e56)) (q (w 0x19f2439c8730972 0x1c4a43ac66d0752 0x1c0243bc671097e 0x21e6315871b07ce) (w 0x21ee15682af06d1 0xc9a43ec5090a71 0x684126487f8596 0x14e2441c2611103))) (q (q (w 0xe443b94885875a 0x2226102824a910f 0x10bc445c57f09e5 0x14243898711111b) (w 0xbea447c7190e36 0x2246193832905fa 0xa2a449c4e30e29 0x1a9c13188199032)) (q (w 0x14ac44781fd040a 0x149c38b852f0d1a 0x1342443c8870de2 0x225624e888f88ca) (w 0xe9244bc0050259 0x1c1244cc299053a 0xe9244dc68b031a 0xebc29c489d876a))))) (q (q (q (q (w 0x228624e8560913f 0x15fc451c20509e5 0x229e0fe84f2914b 0x101c454c4030fa9) (w 0x22ae3bc807d110e 0x1a94456c12502bd 0x1c2c284842f114a 0x100c383868b0e0a)) (q (w 0x149c295852f110e 0x1dcc3bc88ab01be 0x221c20384030dbe 0x22be06f800e9157) (w 0x149c39248b181c6 0x149437d48b38a56 0x225245ac8b30dea 0x182a44ac5830af2))) (q (q (w 0x1c2c2848795113e 0x15e445587730a4e 0x1de444384030456 0x221c201870d0fd2) (w 0x22ae0d081d4910f 0x96a45bc5870b06 0x1dca45cc257036e 0x22e2443c8870a42)) (q (w 0x1c0245dc07d1052 0x22fe37088bd881a 0x169c460c5d50b2d 0x68c2d3c1830002) (w 0x230e23185368347 0x160c0e981e50519 0x231602e88870b0e 0x1f7a463c5090ca5)))) (q (q (q (w 0x101c3e747df917a 0x1de43efc7df0806 0x22f2462c8c5117b 0x86a45ec8c5031a) (w 0x161c2bf84f5072a 0x1c442958774872b 0x22ec3514775917a 0x101c20486bd0dba)) (q (w 0x14ac38248bb880a 0x22f43ba87730806 0x22f6297868a8eeb 0x22aa462c4030eea) (w 0x7f411488bb030a 0x374284842f09e6 0x1e7437e86fb0dea 0x1f429185290a5a))) (q (q (w 0x1b743f1868900ee 0x231420486f70dfe 0x160c2bf8407080a 0x1dd402e88870b0e) (w 0x22ae0c2844c8fc7 0x13c40fe83930452 0x3742c1857f09e6 0x1b8403b807d0f6e)) (q (w 0x10243788509085e 0x1c6438b87110fba 0x148c294852d0a5e 0x1f8c38d87130d1a) (w 0x1832114c8870eea 0xe4e38c87db046a 0x3fc08283870189 0x1dd60af87788813))))))) (q (q (q (q (q (q (w 0x1f6e393852b0df9 0x1f6c28f85210de9 0x1f7646386548fb7 0x1f8e28e85210df5) (w 0x1f8c39c85270df9 0x1dcc293870a8fc7 0x1a2429486fa910f 0x14bc29386969177)) (q (w 0x98440348bb9176 0x22f645e8772918b 0x165e2cc85970001 0x227a2ccc2d5108d) (w 0x12742b2489f846a 0x23260158326918f 0x922465c50909e9 0x8d410e48cd840a))) (q (q (w 0xca42cc8324919f 0x77c0ce824c8b33 0x78c0da81e091a3 0x1acc0d0867c91a7) (w 0x100c20386de91ab 0x227c30548bf917e 0x15e446cc79511af 0x1c34284852f0d16)) (q (w 0x149c201870b0a42 0x2376284888a91b7 0x1c4c21785210e32 0x149c38b852b0e22) (w 0x8a43b987e911b6 0x49c164889091bf 0x1343db48919052 0xe8c07180df0652)))) (q (q (q (w 0x7f4448816504b6 0x142445286a711be 0x1c643888717085e 0x236c36287130d1a) (w 0x14bc11487e9117e 0x1dcc293852b0a42 0x22460c6821c8453 0x14e2114c2290ef1)) (q (w 0xfa42b148db846a 0x23861a482b091bf 0x161c2bf8205049d 0x23960c681d491c7) (w 0x15e41f482610ac5 0x1f445748e78afe 0x1b040b0815f008a 0x1dcc3bc8403117e))) (q (q (w 0x238e0ce88e30212 0x15e4411807d11b1 0x1484201870d0a12 0x1ec63d888d691b3) (w 0x1c34352850911b2 0x1dcc29087e9117e 0x1de4201857911c6 0x100c4438403117a)) (q (w 0x238e201888691af 0x1ebc474c07d02c5 0x1a9447386290236 0x1484386850911b2) (w 0x1ec420186c11162 0x1c3424c850905ee 0x22f4290852b0872 0x1dcc3f488bf0d82))))) (q (q (q (q (w 0x1de446b88e309d6 0x1ec611485790806 0x7f4102825b0d4d 0x1f5c17b83288fd3) (w 0xe8c07180df1162 0x126246bc30d0d8a 0x18aa46cc0490096 0x1edc08d8879118a)) (q (w 0x1b142bc88290d4e 0x58a471c7790e36 0x1ec4114877911ae 0x238c03e8773117e) (w 0x142446b877511b2 0x149c38c84390e2e 0x1de445f85210a56 0x1c6c36282290ee6))) (q (q (w 0x1fa434642298f62 0x1dd629387170a5e 0x138c27282df06c1 0x11402384988f63) (w 0xe5628483948fd3 0x86246bc4a30921 0x161c33888e3831a 0x23ae28384f291cf)) (q (w 0x7f4102881b0d49 0xbdc458815e91db 0x23be3b9829b117e 0x1a9a478c1af03bd) (w 0x1f44738829040a 0x14bc34681630102 0x149c38b852b0e22 0x1dcc477804b1162)))) (q (q (q (w 0x239e45f87790536 0x8ac479c2710511 0x239e11488e711eb 0x8d4059889d0c15) (w 0xc7c45e870d0f5e 0x148414d82f300fa 0x1de4477804b0ee6 0x58c45f88e70806)) (q (w 0x12c3b9829b1162 0x86244ec77911de 0x63435288f7840a 0x221c38287cf1046) (w 0x14ac2c3807d117a 0x101c4588163113a 0x23bc02588e70806 0x22fc3bc829b0ee6))) (q (q (w 0x2276251856a910f 0x239e34685230e31 0x23be29185210d11 0x10e247cc20509ed) (w 0x10e247dc51f0a3a 0x12ac24748fd853e 0x1dcc295852711fa 0x742443c229110e)) (q (w 0x101c35c48ff83d2 0x14643c349018d8a 0x24161c285189207 0x86a483c18d03a5) (w 0x242e11a89098192 0x341da80d30749 0x243e102821a921b 0x87245bc18d116d)))))) (q (q (q (q (q (w 0x6f40ef4911818e 0xa40cc4913836e 0xe8c0b1491583c6 0x14642b549178ef2) (w 0xabc17f83011233 0x1484443822905f6 0x22f248dc04b0a4e 0x58245ec68d0806)) (q (w 0x22fa48dc7791236 0x246e48b891b0652 0x246c14d83291201 0x3440074901922e) (w 0x24043b9491781aa 0x246e23884e09203 0x247638884030e09 0x37c0af491f8a56))) (q (q (w 0x248e3bc87731243 0x100c49188230d49 0x862491c0050ef2 0x1a9c41487750726) (w 0x14842c3818d1246 0x247c3bc800d000a 0x1dcc29788bd0ee6 0x1f445487d68727)) (q (w 0x24043bc88bf061a 0x100c38343938726 0x126c27047758e26 0x240402e88b68faf) (w 0x221c48e88bd0eea 0xe4c3b9852b0a5e 0x1dd61c485708727 0x221e3c381bb1206)))) (q (q (q (w 0x14841148393036e 0x1de43ef87730a4e 0x142437642299202 0x1dce1a684228727) (w 0x1de603e808110c1 0x27a3efc07d0ed1 0x99c2b748a985ca 0x22f62bc8782916f)) (q (w 0xac245fc49d09a9 0x20419249018706 0x247623c84e09207 0x247e1d883b70561) (w 0x1392491c587119d 0xf141584925869a 0x24a616b82b0924f 0x10a2495c50909e1))) (q (q (w 0x247c1d2492d923e 0x24c624d8560925f 0x1122499c5090a6d 0x81427a4935831a) (w 0x24e6115821a926f 0x134a49dc4630895 0x63449144d388ca 0x160c2bc84d69247)) (q (w 0x24fe0f284d6927b 0x13424a0c1b103c5 0xd1c0954943893a 0x161c2c1877a8257) (w 0xd3c0388322928b 0x1f260e287c8928f 0xc824a4c0810651 0x634364494b869a))))) (q (q (q (q (w 0x74c297852b0d0a 0x1b440f4832900ba 0x178c4a488611296 0x1b0420586bd128e) (w 0x1c005800d0532 0x1e724a6c5870b06 0x3a4a7c7af0816 0xa6c4a649518c0a)) (q (w 0x19c01c8096929b 0x446085b492a7 0x80c2d345b58546 0x119449a48c183fe) (w 0x25561378140926b 0x1034386405580aa 0x99420049578dd6 0x160c49a495984ce))) (q (q (w 0x1ebc2068864926b 0x257611f828892b7 0x5824afc3590561 0x1034343496180ce) (w 0x103430549638d16 0xc0c21249658c0e 0xabc1e689678852 0x102c36e49698556)) (q (w 0x135a4b5c7d10dbe 0x2b40b1496d88ca 0x16f62de818292df 0x25b62c1857912d9) (w 0x1092440c8810ded 0x15aa4b8c42705ba 0x10443364973870a 0x102c35249758cd6)))) (q (q (q (w 0x43c31349778d46 0x102c38249798dde 0x102c337497b8dea 0x102c305497d8cda) (w 0x102c384497f8c12 0xabc1ff49818df2 0xcfc20f43fd87fa 0x260e28e867c87ff)) (q (w 0x5424c2c55d0e11 0x10e24c3c4130196 0xd54213445d88ba 0x262e2c785889313) (w 0x8dc078498d8806 0x14ac21c40338066 0xdc41ea42378a4e 0x16d24c7c55d0873))) (q (q (w 0xe2175c2eb05de 0x139a010c02105b6 0x9ec0a842ef88de 0xf5a4c8c1170b6b) (w 0xf0c1584993822e 0xf044934995878e 0x257e1a9895e924f 0x265e27381c109c1)) (q (w 0x5424ccc06102a5 0x17e24cdc27b0216 0xe24cec5d702d2 0x267e04f809b0036) (w 0x26862a783e107ad 0x268e02580430649 0x17024d2c4c50b11 0x4178859d0b66)))))))) (q (q (q (q (q (q (q (w 0x17063a2858885e3 0x13424d3c54f0cdd 0x31c1cd49a98662 0x26b603081549357) (w 0x162c33c84a30cfd 0x33c1cd49af8b22 0x9fc06781509363 0x26d61f0841a9367)) (q (w 0xa224dbc16b0c39 0xadc1cd49b984e6 0x26f61f085609377 0x16224dfc3e90835) (w 0x18724e0c6750982 0xf8c33f89c384da 0x4244c349c587c2 0x27261328288938f))) (q (q (w 0x5424e5c5510b11 0x9fc33149b7936e 0x273e3a78678939b 0x1d144e8c465088d) (w 0x3e404a49d38cf2 0x141c24d89bc93ab 0x275e288867f0a9e 0x24224e9c9d30ce9)) (q (w 0xf8420c490984fe 0x223a4edc67f13b3 0x19d44eec6790e8a 0x5c420d49df8656) (w 0x277c25189da93c3 0x3aa4edc32b0936 0x19a4057800f1042 0x278e0b8841e93bf)))) (q (q (q (w 0xc8443a89db0cf9 0x276e28e8669059e 0x276c338894b13b9 0xc84195851d0cfa) (w 0x19a4293897d059e 0x276e33786750936 0x277626084651351 0x10924f2c54f0b11)) (q (w 0x12624f3c3850712 0x10b44e949e98376 0x129c4f6c9e913d7 0x19b428e867d056e) (w 0x19d44ed866b0a4e 0x27be13f858893b7 0x19d24f8c2770b11 0xadc18849cf939e))) (q (q (w 0xd3433584c10623 0x108c19589cf13e7 0xba433a89d70ce2 0x19bc28e867d0cda) (w 0xe14283852712fa 0x109433849f58712 0x27d44fcc87513ef 0x147429383850712)) (q (w 0x2794253874493eb 0x19a43c0866504ee 0x58431c49fb8cc6 0x11c33582b71362) (w 0x27ec4d8c8d905ee 0x14a433184890cea 0x19924fdc5270cda 0x27fe13b89fd84ce))))) (q (q (q (q (w 0x19aa500c6630b12 0x19943c082f713ba 0x19e43a28a010aba 0x27ec33f84a30ade) (w 0x19d424d86690706 0x19c428e867d0a52 0x25f44fd866e93bb 0x12244fa85050a4e)) (q (w 0x5ac0af863893f7 0xf6c1fa841b0c3a 0x2c405580af071e 0x198c4d88669001e) (w 0x1414293866d0a52 0x19c44ee89fb0cfe 0x149c4be866f0cea 0x276c24489f50a0a))) (q (q (w 0x1e0402381609363 0x9dc31c86651052 0x2776331866904fe 0x27ee29485050b12) (w 0x17f406682350435 0x43c1254a038786 0xfb430e8a0584c2 0x2ac3328a03071e)) (q (w 0x19ac17b800f0f02 0x19a42a789fb0982 0x149c33686630cea 0x27740fe851d0cfa) (w 0x27f2055c5290a0a 0x1d141c7ca010aba 0x19fc3e384a30ade 0x19a429489b10156)))) (q (q (q (w 0x27d4293897d0cde 0x18e2055c9db0912 0x1e4c33549b1821a 0x27ee33a87450982) (w 0x19fc4fec7c70849 0x19c44ee89fb13ca 0x141405583a710ea 0x1224337897d13ea)) (q (w 0x19a4293852913b6 0xe9c4fc40ab8a3a 0xc94013832093b7 0x27d6195841893bb) (w 0x19ba4fcc9dd0cd5 0xeb446d49d793ae 0xe144eb89f693f7 0xcc44fc49d78712))) (q (q (w 0x1d1423284d10656 0x19c433a849b0cf2 0x27e6015832893ef 0x27da500c0d502bd) (w 0x2ac28e867d094e 0x171421989d293ef 0x16ec19385c30566 0xcdc2ee82a300da)) (q (w 0x199c195833b067e 0x19e423e86730cae 0x126c33c8745111e 0x8ac146406d8cea) (w 0xbe4253806c866f 0x13ac334867113ee 0x19f40018379055e 0x1342036c0ab0a3a)))))) (q (q (q (q (q (w 0x19ac4ee833b8656 0x1d144f68465056e 0x19b433a849b0cf2 0x149c055851d0cfa) (w 0x27bc31c45bb894e 0xf9c1eb46578cc6 0x42432b811f0c3a 0x19bc2a781c504b2)) (q (w 0x19fc3e388b68caf 0x1d1410786690cae 0x27c43324657800a 0x17f411a853a93db) (w 0x27c6015816293df 0x25f429484a70cad 0x122424585050a4e 0x275c03685bb05d2))) (q (q (w 0xe9c212406d8156 0x1b6292806c8157 0x1b603689af1305 0x16ee19089dd059d) (w 0x214c13f820b0cc5 0x260e2c689a88caf 0x11944c184270ce1 0x14742dd867d0cd6)) (q (w 0x126c33a87450a4e 0x19e418283090602 0xac4254867f094a 0x1b6292866900da) (w 0x18724c1c11707a9 0x9740848133028a 0x275e15b83969353 0x100c1e949f78cd6)))) (q (q (q (w 0x281e283874e9407 0x106a504c2e907a5 0xcc420c4a0b90ea 0x16de2db82a2941b) (w 0x19ac4ba89db13ad 0xc0418483050b76 0x25d633686750cd2 0xba42a783e11405)) (q (w 0x6ec25584990cfe 0x19c419d842293b7 0xdf41bf866f13b6 0x1d1423289750562) (w 0xdac24d86690cf2 0x149433a806d0a02 0x147433e89af0a4e 0x126402283288677))) (q (q (w 0xb3e167800f05ee 0x18e4500810907a9 0xe6406680cf0bfa 0x19b43318669059e) (w 0x21d44fb83e10a9e 0xe5a167c66d0cea 0x1dcc33582b70156 0x19bc4be82cf0ce2)) (q (w 0xac41ba837d06fe 0xcec25184a50cfe 0x147428086750cda 0xdac29285290a4e) (w 0x15aa036c66900da 0x3240a842cf8a1e 0x19c43e382ce8677 0x19a42c685950cfe))))) (q (q (q (q (w 0xcc42028418859f 0x25d617985ba86eb 0xf5a4d7c2b10256 0xf8433749db8212) (w 0x153c207858893ef 0x27d42dd4a0184fe 0x14d24fac66b05e6 0x1992501c4650b22)) (q (w 0x270e08b810d1386 0x1772507c5930831 0x264a508c17103f6 0xadc22349938aba) (w 0xf5a509c4c1088f 0x123a50ac55d021e 0x153c2e04a1793d6 0x286e1a6891c9433))) (q (q (w 0x199232bc6570c71 0x8c4ef4a1d84ee 0x287e038836893bf 0xbe2510c5bb0652) (w 0x288e248848f009a 0x26a42b149eb93d6 0xf842a7841b1342 0x27364e686389353)) (q (w 0x1444512c3eb0ad5 0x164c33f8671144f 0x15ac33f4a298b16 0x283c515c3db07c2) (w 0x2474195866f145b 0x28c6508886a945f 0xadc157866913d5 0x147433e86750cd6)))) (q (q (q (w 0x27ae293866d00da 0x118c519c1f909c5 0x288c216866b1426 0x149c33682af0cd2) (w 0x27ae036867513d6 0x28063a28a010cc5 0x20a440a87d902c1 0xeb42fe87df13da)) (q (w 0x27ba3ecc54f0cd2 0x20a633488290fbe 0x58403b891713dd 0x20a6334882902be) (w 0x245e21383830851 0x198c13b88290cc9 0x162428e867d0a52 0x153c50086390fb2))) (q (q (w 0x149c33685290cc6 0x27ac0368a250cfe 0x19f433c84650e8a 0x19bc50d86750a3a) (w 0x1f6628e806d13d6 0x20a633583311459 0x15ac1fa89c3136d 0x33c50c867f0ada)) (q (w 0x19c4294866304fe 0x1b4293866d0fb2 0x8343bc8160936f 0x123c282804d04a2) (w 0x4244d042518922 0x2884174848d04b6 0x10b428189d30566 0x19a413b866504a2))))))) (q (q (q (q (q (q (w 0x19e441485290cc6 0x147433e82af10ea 0x26dc31c806d0a4e 0x94650c87d90ce2) (w 0x15b2414c9ff0cc5 0x1d14128867f071e 0x28b2128c52900da 0x1f6433888750656)) (q (w 0x147448e85270cfa 0x946337825100da 0xadc05582ff142d 0x109a055c6750cd6) (w 0x10b424782ff05fa 0x1f1c2b5438f93a6 0x19ac15b838e8fb3 0x257c48e49b78cea))) (q (q (w 0x1b44d789b71387 0x147433e85270cda 0x26de33482510562 0x19a4515837513e9) (w 0x28bc33786790cda 0xac44db867110ea 0x149c036866904a2 0x1d3a128c51d0cfa)) (q (w 0x279c15889af0156 0x19b433a86690cf2 0x944283851d0cfa 0x2ae036852712fa) (w 0x2ac48e832b13e5 0xba428e866d0cea 0x25f412884f9091e 0x19ba055c06d0a4e)))) (q (q (q (w 0xe341c4867f1352 0x247417e82b10a22 0x19c443a8a070cf2 0x13e424782e90156) (w 0x1b433482510a0e 0x25f428e867d0cea 0x270c33840ab8a4e 0x16442c98a290cf2)) (q (w 0x19a428e867d0156 0x11bc27040ab80da 0x2ae29280aa84a3 0x58a1bac58d0b11) (w 0xf523a7c15f0086 0x164433e49a9821a 0xa6422e42cf859e 0xb3614c82cc88bb))) (q (q (w 0xbe21bbc29d06ed 0xa6c17d42f98536 0x1d6614d875885f7 0x14323bcc0770ef1) (w 0x10fc23644438886 0x5fe0bf820888db 0x642104c4410941 0xa4415e419182f6)) (q (w 0x10c60c08430857b 0x20020c0c1810865 0x164c44f44338472 0x128620789908883) (w 0x2682286c0751281 0x16543b648018806 0x203e105880e8edb 0xffa402c2391009))))) (q (q (q (q (w 0x1544441489f8b2a 0x26362a7898c9107 0x2032178c29305e1 0x9dc10f480d8472) (w 0x242e13f890a9323 0x86a0bec17d0345 0x10141cd41a384fe 0xbae14982ea9343)) (q (w 0x26624dbc54f07a5 0x100c4da4999882a 0x270e20183d4936b 0x283a426c2ab1099) (w 0x166c00049d38752 0x62ce80008b37 0xa8a0c1c5a90305 0x173426342a38b72))) (q (q (w 0x174c2db44c78baa 0xa8e2e782a28b3b 0x166a2d2c5c30b49 0x16cc000459b8b86) (w 0x10c614b84308003 0x10c20c0c2970301 0x10f40c04431887a 0x10f614f88fa8303)) (q (w 0x3a11bc29f046d 0xa3c00745a9853e 0x16de320800e8b67 0x3a2dcc6c9001d) (w 0x1b4400745c38da6 0x173e311800e8b9b 0x3a2e9c6d7001d 0x178c00745d58d9a)))) (q (q (q (w 0x26ce20989b291f7 0x264a441c2791105 0x163c4da4993881e 0x263e205898e93cf) (w 0x10924e9c41113a5 0x19a4158837f06fa 0xacc19049eb8156 0xadc48e838e93db)) (q (w 0x19f4247866b05fa 0x1474280866d135e 0x19d44f582af0a4e 0x1494055806d0cd2) (w 0xc461768310871f 0x126c24e87d90cfd 0x12ec334846509a2 0xc423ecc38f0cee))) (q (q (w 0x12ec2c443118976 0x27be188866a93d7 0x1f6433c89f3869a 0x10a41c786770656) (w 0xcac4f947d98706 0x70423c84e693e7 0x8ec33149f5923a 0x88410749ff84ee)) (q (w 0x28061ed84268443 0x27ba503c5590b11 0xf4a507c32b0682 0x45c1254a1385da) (w 0x286e0668398942f 0xb3c33c4a218cc6 0x19b2167c30506a6 0x19bc293897d13de)))))) (q (q (q (q (q (w 0x27be195838f0cee 0x49c40782fb13f1 0x27bc3bc816302c2 0xac41c78657122e) (w 0x1f6232bc20d0cd2 0x19f433686750712 0x25f433482b10a3a 0x5123ecc66f0a4e)) (q (w 0x1992407c265023e 0x14a433182770cae 0x10941be83850a0a 0xac41c784370cea) (w 0x12ec2c487d90cd2 0x1564293897d0cea 0x10de1c786770cde 0x245c29389f30cd9))) (q (q (w 0x25f421b85910cf2 0xe3c33a86770cde 0xac428e867d0a4e 0x26ac0af44378cd2) (w 0x259c31c83a713b6 0x25f4294866304fe 0x19bc17683db0ab2 0x19ac15b838f0cee)) (q (w 0x10dc18182ff0b76 0x19d4293866d0cd2 0x25f433a84bb0b12 0x19dc33785590a4e) (w 0x283c2134505871e 0x1f6608689b28caf 0x19b433a85050cad 0x19bc293897d086e)))) (q (q (q (w 0x24721c7c38f0cee 0x19fc33c8505895a 0x19f4167858b0b22 0xb3e1c784370a3a) (w 0x5820d1c0cf0345 0x12f4503438f8212 0x195e4398588886f 0xbea4d5c4bd0b11)) (q (w 0xc9c19089ef808e 0x281e0e2856e93f3 0x283e335840d0cdd 0xa2a512c9ab0ced) (w 0x14941674a2984de 0x50c05380c2859f 0xfc44c44a2b82be 0x28be08483d8945b))) (q (q (w 0x55251ac2670ae1 0xd342134a37819e 0x28ee12e828a9473 0xba418d838f07ad) (w 0xf5a1c7c48f1446 0x19bc334838f1362 0x18e21c7c48f05d2 0x25f4207892f1162)) (q (w 0x288c17b8319071e 0x18741bf87c9091e 0x127433b88fd07da 0x1554195874509a2) (w 0xf6c167867b0cde 0xac41f5867f0cf2 0x19d433c84650cd2 0x13460b48998871f))))) (q (q (q (q (w 0x288a458c2390bf9 0x14242aa86691262 0xd3447e867b0cfa 0x10344f9492f8cde) (w 0x22e24ccc34d0cd6 0x9dc33289db114e 0x2664336852f0cc6 0x19dc217843705da)) (q (w 0x14242aa83db125e 0xfac33f82cf0cf6 0xd34335840d0cea 0xac4337867d071e) (w 0x155421c438f8cd2 0x24be11a8536914f 0xe3c33489170561 0x26c621684f0871f))) (q (q (w 0x8fc12a88150425 0x26a431c49db836a 0xa24145866513b6 0xf6c403825d04c2) (w 0xdc429685550c3a 0x14241c7852b0cda 0xfb4337867d0cfe 0x19ec33482b107d6)) (q (w 0x14ac4be49a9859e 0x19da1c7c38f1352 0x19a43358a230622 0x277c45c49a98cde) (w 0x18e4332815f02c2 0xf54084810d021e 0x15543e489a9061a 0x148433683710a46)))) (q (q (q (w 0x1874195867b0cde 0x19d447e891707b6 0xb3c33482b107da 0x22e61c7851f071e) (w 0xe3c45c852112f9 0x111e2178446871f 0x266433b84a71445 0x26660f283369173)) (q (w 0xf4c27884810ac1 0x26a64ff86648903 0xc9a4edc10f07a9 0xbec0238003108e) (w 0x27ce2aa858893bf 0x27fe1d680cb0731 0x162251ec26d0add 0xe3c2124a3f896e))) (q (q (w 0x290e28489ce9483 0x273a522c025001d 0x142446d86630a5a 0x14b44478674939f) (w 0x15bc2b588290936 0xcac33c89cf0cfe 0x14b451048298b0a 0x20a44e7c9f30e8a)) (q (w 0xe9c33e838f122e 0xdc41e185fd070a 0xac452083b10cda 0x20a6167867b0cd2) (w 0x14b4510c9d70ce9 0xd3433588db0cc6 0xbb408783d8948f 0x99c33b861d0cca))))))))) (q (q (q (q (q (q (q (q (w 0x15bc2518a4984e6 0x19ac284867f0ad6 0xe3c48b834d148e 0x17f41c283a70aaa) (w 0xec433683710786 0xb3c33d86690562 0x20a6414867d1482 0x275a523c52b0ce9)) (q (w 0x1a40b149d786e2 0x29362848a029497 0xca2527c5530b11 0x28fc33c4a5180ba) (w 0x29562ab858894a7 0x25f2414c8290cdd 0xac441484250762 0x23121c7c38f0cd2))) (q (q (w 0x31c0b1482987ce 0x127e24f85bc918b 0x7e42dec2630515 0x296621b867694af) (w 0xac41c783c11481 0xdc4278438f8cd2 0x2906260867489e3 0x270252dc0cb02a9)) (q (w 0x281c2b54a5d8a3e 0x138a52fc513140f 0x155451f4a61894e 0x29961a98a5294c7) (w 0xf4a533c967071d 0x8e41444a698aaa 0x214c331826514d7 0x50a536c14b04fe)))) (q (q (q (w 0x30a537c15f01ee 0x29c60a481470152 0x198c539c2390f79 0x29ba53ac66504ee) (w 0x29b431c8a75023e 0x15544d8848e94db 0x26c450986769363 0x155433683711363)) (q (w 0x19f4167867b0a12 0xe3c17f830907b6 0x247452686789427 0xc0c509852b0cea) (w 0xe3c167867b0612 0xf9c4d84a138cfa 0x25a41b88a6d0c3a 0x19f428485550cda))) (q (q (w 0x109c183830505fa 0x26c42958a429363 0x19ec509842706a6 0xe9c33e838f059e) (w 0xfbc3f584269363 0xb3c33489b10cfe 0x19bc335838f055e 0x1dac27047eb94ce)) (q (w 0x27cc25b86790ed7 0x14241d383090606 0x155453284269363 0x19ec1c7866b1362) (w 0x12943b549b1859e 0x26c433e476b8a12 0x12a425686569363 0xb3c33d8555071e))))) (q (q (q (q (w 0xfbc16782af1232 0x1fac4d8867f071e 0x123a3f5ca670cde 0x284e51189b185fe) (w 0x27161ed89c50ae1 0x15aa506ca0d0cf1 0x2ac27d85011426 0x16242ac867700da)) (q (w 0x19ec29286750982 0x19fc337866b0cd2 0xf4c187841889f7 0x9d42b84a138b12) (w 0x12f433b84a314cb 0x298c33c8a6d93e6 0x19c41ed83e30c3a 0xdc45094a758cd6))) (q (q (w 0x19d4295866d1427 0x155453a89f30982 0x19bc335867109f6 0xfdc15844fb8cfe) (w 0x13045234a7587ea 0x21d4337866b13e6 0x19ec2938874948f 0x13ee33884fb148e)) (q (w 0x24644b9c38312e5 0xaac11b8a22948f 0x19a433f84fb0946 0x158253bc875082e) (w 0x14ac48e42098412 0x19dc1868a7694f3 0x11c427d4a77897a 0x19e227dc32b09c2)))) (q (q (q (w 0x29de4f98a6314ee 0x201c53dc25d1081 0x298c33c8a770a12 0x7ec1454a778cfa) (w 0x105c27d841894fb 0x19e4186867f0946 0x19dc260867514c6 0x13ee53b89f3097a)) (q (w 0x172c2ce836f07a5 0xc3c197832d0412 0x13ec20c8509097a 0x298c33e86670ce6) (w 0x1872104ca7713e6 0xf841f1867f14da 0x298c33c820907b6 0xb6416a84e08413))) (q (q (w 0x139416f84e2865b 0xdbe0fd84e6865f 0x19ec27dc5251381 0x10d424742098412) (w 0x172e28488a08b3b 0x107a104c2090cdd 0x99c12c46738662 0x15c40de832e9143)) (q (w 0x274c19886790946 0x270633784a3138a 0xadc1cb83d10831 0x19e419885250cea) (w 0x157433280ab1382 0x153c33f85550cf6 0x270633785590cee 0x15544e9c5250cf5)))))) (q (q (q (q (q (w 0x19d2531c2090cde 0xdac1cb8a63056e 0x19b4104867d1382 0x13e42b649c190ea) (w 0xc3433484a31446 0xab41fd826d141a 0x21d420b80ab0556 0x155433d855d0cca)) (q (w 0x156433b854f0cfe 0x27041ed82090cde 0x167417f8a2294c7 0x128c5108a6d886a) (w 0x155433d830d0cd2 0x156433b854f0cfe 0x298c1b58a0d0cde 0xf6c10488750cda))) (q (q (w 0x84c12d49c19382 0xb741718788941b 0x1554293867a9443 0x8264e082090cde) (w 0xd4c53383a70ed5 0x824338838f0cfa 0x27064af84268ed7 0x1dae512876b0cf5)) (q (w 0x198c4f9852d1481 0xe9c1e385fd11b6 0x19ec284866f0852 0x82433883590cfa) (w 0x13ee27d867f0ed6 0x294a3b5c5250ce9 0x13ee33f89a709f6 0x41a4d3c1ab0931)))) (q (q (q (w 0x213e1448105109e 0x289613181ab04b1 0x29064e083b10849 0x1e9a3f5c9710fd5) (w 0x19dc5298a639442 0x13ec10486711356 0x1fac3e3866f0aaa 0x19c427d830d0cd2)) (q (w 0x24623f5c67b0412 0x298c52c49ab895a 0x19c43f582cf0cde 0x294c27dc4fb0412) (w 0x256449f828a94a7 0xcac292867508ca 0xb3c4b882ad0556 0x14ea49fc679096e))) (q (q (w 0x11944ac82890456 0x10a41d385250cea 0x294c2ae8665127e 0x19bc15682ab0cfa) (w 0x19c43f582cf12e2 0x82627d86790412 0xa3227dc51f0ce9 0x27a424747eb83f6)) (q (w 0x27a6198841c927f 0xac2529c4a5091d 0xa321d9c3bd0766 0xc0c3a043bd847a) (w 0x129427047418706 0x299e2558a3494b3 0x95412c80b10425 0x155452e820894ef))))) (q (q (q (q (w 0x299252ec67b0cde 0xabc1c74a658956 0x257c3c44a7f855a 0x29664af8a589503) (w 0x15b2400c1171001 0x98c1434a83895e 0x82428e8a5c950b 0x27b617489ec8413)) (q (w 0xf4a52ec07102c1 0x19d24f6c39713da 0x19dc25d887308de 0x2a2625282b0950f) (w 0x16ea545c371072d 0xaf2546c32105ae 0x417885bf0542 0xf5400c803d014a))) (q (q (w 0xf61cc839707a6 0x15b2052c5130561 0xeac50d42a18956 0xbc652f82b0857b) (w 0xf4e19f81770839 0x1702289c55313d5 0x129c24745bf8aaa 0x147c2df843d1412)) (q (w 0x148433683710aaa 0x16fc4f586768b7f 0x19bc28f86750aaa 0xdc44f645bf8cf6) (w 0xac4254891893db 0xf61b8803c9233 0x128c51089730795 0x286e1798a529413)))) (q (q (q (w 0xf2529c55513d9 0x2fc05a403d8aaa 0x2fe2848806816b 0x19ba403c1f70519) (w 0x17062e08a5f8aaa 0x97413880bf0cfd 0x14ac2e0867d1082 0x11222e0c67b0b7e)) (q (w 0x15820c4c4670312 0x119e28484190996 0x106419589ed0cdd 0x19b433d82090cd6) (w 0x19c42df85c110ea 0x16fe11588068997 0x132e33d8a5f0995 0x24022e0c23b0511))) (q (q (w 0x2864337490185fe 0x297e0fb828a9433 0x1d22547c2f70649 0xc04270474985e6) (w 0x1de406885fc9523 0xbcc1904a9382f2 0x23861a188e0952b 0x27ae33b854d13d5)) (q (w 0x26da4bac2ab12e9 0xac24dbc66f05d2 0x2a5e2518a2112e6 0xb1c3e089ef064d) (w 0xaac15783ca93df 0x2a6e02581609533 0x33c2504a9d8652 0x2a8615f89f8953f))))))) (q (q (q (q (q (q (w 0x123a551c11b0c39 0x1b41b58501136e 0x19fc33a89eb0156 0x1474505406d8a4a) (w 0x2ae33884cb0a4e 0x18e42ee8a9302bd 0xdae1978a3103f6 0x17743bc81771545)) (q (w 0x28c41b581fb0c72 0x18e21b5c4a7065e 0x139c4308a110eca 0xc9416c82c305ee) (w 0xd24055836b064e 0x2864104866b00da 0x132c292851d0cfe 0x19d433f89eb0ce2))) (q (q (w 0x14ea036c4cb0a4a 0x21d419f85dd0b7e 0x19d433c84650a4e 0x106428e867d0a4a) (w 0x210c28e852710ea 0x1b633884cb00da 0x1d12055c49b091d 0x19fc2a785890a4a)) (q (w 0x132e543858886d7 0x19fa280c5090a69 0x14d6036867113ee 0xc9a2dfc2af1355) (w 0x9bc42042c38586 0x26de1b883989357 0x1b429a83db0f99 0x57608d815c80db)))) (q (q (q (w 0x14d63368a5b0c71 0x1b453f812b13d9 0x153c33482090cd6 0x27ac1b5867a93d7) (w 0xb8c336866f06de 0xe9c1c7891f07b6 0x4ac2148a2d084e 0x19a4104866b14fe)) (q (w 0x26da1b7c06d0cfe 0x4ac21349eb8196 0x19ac0368a7f1417 0x57a508c6690412) (w 0x142446d4a1981ba 0xdac25384e09463 0x28643318a310cf6 0x14d41b5c7790236))) (q (q (w 0xb8c1d3867f0cde 0x247c4ca85fd0cfa 0xc9c02e89f9124e 0xfc41c7842905ae) (w 0x1b453f812b1422 0x14d633482090cd6 0x14d40b6836b0c71 0x19f42fe89f9064e)) (q (w 0x249c4ca82e305ae 0x29fc0958429074e 0x19fc33482090cd6 0xfc41c7836f0bba) (w 0xdae0368a110cde 0xb1c33e891d1485 0x1b453f812b0772 0xe9c33482090cd6))))) (q (q (q (q (w 0xdbc4f6866c86df 0x1004155884d0612 0x4ac2148427074e 0x824335806d14fe) (w 0x19bc1f3854b0cd2 0xdbe1b5861d0cfe 0x29fc0958401084d 0xdac33482090cd6)) (q (w 0xdbc33d82cf0556 0x147c4d7436b80da 0x19a453f85550cae 0xee403682090cd6) (w 0x24621b7c06d078a 0xe9c4e745358f8e 0x19b41b883c70bfa 0x29fc29a806d076e))) (q (q (w 0xdbc036836b0cd2 0xb5c4fc436f8cf6 0xdbc43989f28caf 0x132a1b7c67b0cde) (w 0x12b4270846f135e 0x4ac1e289270772 0x1b41b5866914fe 0x16fa265c2090cd6)) (q (w 0xdac334838f0f8e 0x19ec2aa84cb00da 0xb5c51089f88997 0xdbc26587798556) (w 0x19ac0368a7f0256 0x19bc1b586690412 0x19a453f812b0852 0xdbe104866b00da)))) (q (q (q (w 0x19f411a85290cc5 0xb3c1e385fd078a 0x149433a84650a76 0xf1433e83a70cf2) (w 0x10a4036836f059e 0x19ac3348a7f0256 0x195a265c06d0412 0x4ac21482ab152e)) (q (w 0x132c167866914fe 0x1b4104866b06de 0x12bc270406d86d6 0x15bc25680a48413) (w 0x19a423982710ae2 0xdae0fc84e4814b 0x19fc2ca8679095e 0xe24158436f8b1e))) (q (q (w 0x29413883030ada 0x29633482df09b2 0xdbc05284af1465 0x165433c85930cfa) (w 0x19c4052c58f0cfe 0xee44eb866c86df 0x13ec2c5867d074e 0x19f41e282cf0cf6)) (q (w 0x19ac33784290b16 0x12b6036867f06de 0x19b2265c10f131d 0x148421e86751172) (w 0x19f425683530a3e 0x19fc2c6858b0cf2 0x1b41b7866f0cd2 0x109c1e287c6895b)))))) (q (q (q (q (q (w 0xdbc33484d98852 0x1b42c8867d095a 0xc1429e856a89f7 0x22e633489270e82) (w 0x19f445c866913f9 0x22e603686790b22 0xc4433b84ab1445 0x148421e86750cda)) (q (w 0xcac45c82ab0a3e 0x19e42c8867d09f6 0xdbc335866f0cd2 0x109a188c4ad00da) (w 0x82433482e30f8e 0x12b4036836f0852 0x2a5c52442098622 0xec433683710ade))) (q (q (w 0x19ac0368575070a 0x19a44af83eb06a6 0x10941ac82cf0cf6 0xc44104895f07d6) (w 0xdbc3378669095a 0xdc4534420980da 0xac418484e08623 0x12b6063821a86df)) (q (w 0x2a32052c0a500d9 0x109c17f830904a2 0x19f433489270772 0x163433c834d0b16) (w 0x294338820900da 0x163433c834d0852 0x19c4036867f0412 0x1f1c3e144fb814a)))) (q (q (q (w 0x19a433bc3c5124e 0x13ec05286710412 0x164451c86788f87 0x1b43e1867d0412) (w 0x1de43e380a50ce2 0x19f42c88679069a 0x82403686690f86 0x1efc27d80a50ce2)) (q (w 0x19c4104866909f6 0xd04493406d814a 0x8260e0856c814b 0xa2c0fb876d0bb9) (w 0x26a411e82630bfa 0x19c433c806d0f7a 0x10b422444fb874e 0x22e60fb85dc8f87))) (q (q (w 0xf6c48cc0fb0291 0xcfc3b684190bfa 0x1db60fb81bf0bba 0x1db24d7c57b10f9) (w 0x1b414583a70af6 0x1b42bd853a8edb 0x22e24e7c22b074e 0x18741f4841b02ee)) (q (w 0x1b42bd828b0eda 0x15ec05f476d874e 0x288603881629423 0x19ec4e784650ed5) (w 0x9bc30e83e91422 0x1ef4036876d04ba 0x19fc33c84fb0cfa 0x22c433144fb8ce2))))) (q (q (q (q (w 0x22e23b5c27f02de 0xa2c20c876d867e 0x26a2458c06d0af6 0x70c04d48b984c6) (w 0x177433580711353 0x5dc19583310c72 0x187420d84190ed6 0x15ec458828304de)) (q (w 0x1dae33c89f700da 0x177419f81790839 0x15ec11e81f70bfa 0xe0406248b180da) (w 0x9c00d83a50202 0x58c08f812710c2 0x18e406c8799102a 0x198c13b827f0cca))) (q (q (w 0xebc1d485fd0472 0x22c23ccc67d10ea 0x1e6445c828b13ee 0x1ef433c806d0ed6) (w 0x13ee27d86710cfe 0x1a1a3b5c54f0d15 0x6c424a4799898a 0x22c608d87ec90eb)) (q (w 0x1e8245cc19d03a1 0x96a4e7c4b70972 0x12400749f7835e 0x290e1d789e69467) (w 0x78221ac4350931 0xc9c3434a4983e2 0x2a1e1f0868a94d3 0x11a6234846b093d)))) (q (q (q (w 0x22c2235c4b3117d 0x101420f449f823a 0x154434048b18756 0x231e2a688c6917f) (w 0x2a4e1f883ed0561 0x29a2551c3eb0ae1 0x24c2534c4b7139e 0xccc2ef49318a12)) (q (w 0x1a540f98870954b 0x2a9e2628663096e 0x1314554c1f30cc5 0x1a5427384b70d2a) (w 0x7642304aab896e 0x1a44292875b0876 0x21c425f84bb0cc6 0xab434287890d26))) (q (q (w 0x1a1c16e82d705c6 0x5c444f4aad954e 0x18ec558c5df155f 0x1a143ad8a6900e6) (w 0xb741568583074e 0x12e43318aa70d0e 0x2a1c34d8aad0d2a 0x7640cb4a8785ae)) (q (w 0x27842ef41d9804a 0x1d6c3d080730c76 0x1a540ec84e693c3 0x1a4c21d84b308c2) (w 0x27b43454aad8d0a 0x149429586970d12 0x160c2be83a70d22 0x2a1c553868705ba)))))))) (q (q (q (q (q (q (q (w 0xe9c34289e09567 0xb5c15685830aee 0x198c5438aa70d0e 0x2aa24f0cab30986) (w 0x122423086910986 0xc8427384e103b2 0x27ac34b41d98d0e 0x1a4431d8a878a4a)) (q (w 0x76434a84b5139e 0x1d6c4fc85830d16 0xf1c1db85ff0d12 0x2a9c34389e10d1a) (w 0xab417182d705ba 0x7661d386850556 0x12ec34885251559 0x12f434383270d26))) (q (q (w 0x2a644fc49e18d26 0x1a444f0846f0a56 0x1a1c25986950976 0x21224f0c693097a) (w 0x12f434381d9122e 0x13924f0c9e10d26 0x2a9e1458a99838a 0x5c42ef8aa983f6)) (q (w 0x23f44d8889c955b 0x128c54b846f0a8e 0x150427045478f12 0x284c4f686869363) (w 0xecc346868907c2 0x1a6c4d884a5124e 0x15dc1d386850a8e 0x27842c1857d0b0a)))) (q (q (q (w 0x15dc4de43b38d2e 0x1a322a3c5090afa 0x1a6c1c18547084e 0x126c25284a30562) (w 0x1a5c4f081d90d0a 0x15dc1d385008a8f 0x151c27084630d2e 0x2822280c3b30d32)) (q (w 0x2a5c2df87c714f2 0x1a642a385010d36 0x27840ec86850766 0x140622b81dc8767) (w 0x24721d9c3b30d15 0xecc0ec851d094e 0xece1d9852513c2 0x151e25b8a950d0d))) (q (q (w 0xf8c34d8a650c3d 0x26f6345838307c2 0x17fc4ca8aaf0d19 0x1a64344837113fe) (w 0x18ec2ef851f0a56 0x1a2c1938a6900e6 0x198c2c183a70a8e 0x1a1c29286970972)) (q (w 0x1a5425a8691096e 0xece34289e10766 0x27622a3c06b03c1 0xcac4f0c5830aee) (w 0x1a541a9868d0d16 0x27b61d383b3096e 0x27b434d851f0b7d 0x1a4434287410a4a))))) (q (q (q (q (w 0xecc25b86950982 0x15dc1d389d88b7f 0x227434d832b0b06 0xac41c284b70d2a) (w 0xecc3a081d90b7e 0x8ac3c849d98d0a 0x1a5c284853913db 0x130434885770a4a)) (q (w 0x131433184b70d2a 0x276434683c10d32 0xe9c44e869b0d16 0x12dc34a83b30e82) (w 0x7642df82b1070a 0x7d40ef45bf8d0a 0x27fe0d7825893b3 0x138c2a0845708f1))) (q (q (w 0x7cc0f081df0916 0x1a1c0ec80811292 0xf43444a098b7e 0x227434d852b07c2) (w 0x11f42c186590d06 0x130c34885250d2e 0x1d041d38a090cc6 0x1a2c1c2834d0d1a)) (q (w 0x7641d983430562 0xf62df86870d0a 0x15dc1d389bd0831 0x26f61d9832b0b06) (w 0xf434a89cf0eb6 0x28262df86870d0a 0x1a240b08371145d 0x1a5c504868d123e)))) (q (q (q (w 0xabc17485250d16 0x273c348875b0652 0x1a1401e8695096a 0x16fc34385830afa) (w 0x17fc5438690807b 0xec41e184b50d12 0xe9c1a6812b0d2a 0x1a1c34283b30b06)) (q (w 0x1d6e01e863b0b7e 0x26f63ad89bd0d19 0xd0c1a28ab10d29 0x160c1d386850562) (w 0x16fc34383b303b2 0x1a344de803d0c76 0x77a01ec68b0eb6 0xe9c4f145bf83de))) (q (q (w 0x1a3419585830aee 0x1a541a885df069a 0x12f434383b30966 0xbea3adc03d0d26) (w 0x18ec3d089491536 0xd0c25f86630eb6 0x12f434384b30d2a 0xf61d9803d0d26)) (q (w 0x1a5a1d9c0790651 0x6640f1475b9516 0x278e22f81e2937b 0x282634b8a8b0d15) (w 0x160c1d385250eb5 0xe9c545475b8566 0x1a242c1803d0566 0x129421e891c9427)))))) (q (q (q (q (q (w 0x12d434a8a1b0686 0x16745044a2f8d22 0xb1c34482b30b3b 0x147c21383ca9413) (w 0xabc2c18a090612 0x76451782c705e6 0x1672504c03d074e 0xb1c3448a09060a)) (q (w 0x160c1d382f3145e 0x167601e82b303b2 0x1a2a504c48b03c5 0xf41cf86971426) (w 0x28be1cf803c9427 0x278420d832b1559 0xe9c1f085830aee 0x12d434a8a970d36))) (q (q (w 0x1a2c50985250d22 0x28224f0c59d0d0a 0x2474423831f005a 0x249c48f834d0b76) (w 0x198c25a8695007a 0x284c29286910986 0x167634281d90b3a 0x28bc3d089f1108d)) (q (w 0x167434689e10c76 0x284c29286910986 0x1676186803d03b2 0x1a224f0c5710d35) (w 0x12ec34882c70eb6 0x1a2c01e859d0d26 0x1d6e28f86908b3b 0x27c61e08a59124d)))) (q (q (q (w 0x1d6a504c1f503c1 0x284e2ce86870982 0x1a1a517c1f309cd 0x14e252cc59d1556) (w 0x1a5c2848577066e 0x130434883a70a4a 0x227434d8a130d32 0x1a141588383070a)) (q (w 0xd840fa84bd0d26 0x198c20b81d914b2 0x1a1c25b8695098a 0x1a4401e84550b3a) (w 0xd862ce86870982 0x12dc34a84a509c9 0x198c0f984bd0d26 0x227625b8695098a))) (q (q (w 0x7cc2718451091d 0x129401e889d05fa 0x1a54262866306c2 0x1a4c2608691096e) (w 0xd862ce8687097a 0x198c22a81f309c5 0x1a4425b8695098a 0xf42ce86870982)) (q (w 0xb40f981e0913b 0x129448f82cd004e 0x198c1b0868d113a 0x12dc26286930d2a) (w 0xf42ce8687097a 0x58201ec68503b2 0x20419341d9823e 0xd8617e82fa859b))))) (q (q (q (q (w 0x58a2cec2cd0652 0x4943f6489d8102 0xc0417c4a13824e 0x59252cc4990922) (w 0x58a532c0750096 0xd3c21343a18742 0x2a1e0fb8a2894d3 0x12e4555c2790b11)) (q (w 0x8361068256955b 0xc9419382ff1251 0x147c29587f69253 0x860108096955f) (w 0xebc1d588ef0d31 0x16ec29084789563 0x66222ac45505b2 0xb9c4cf445f88be))) (q (q (w 0x2c412a42e7813e 0x1bc5524ab384b2 0x512552c6630f42 0x220a0a1c1430386) (w 0xcd42ef4ab5821e 0xbb41eb4ab78d2a 0x43420781529573 0x5fc2a884429577)) (q (w 0x110e10a85b10ba2 0x74a2d8c1770c35 0x7a423545d1830a 0x2bc011800e957b) (w 0x2b060d08486957f 0x86a561c1ef10d5 0x38c3db421b8b0e 0x2b1e057800e958b)))) (q (q (q (w 0xc9a564c19911a5 0x6b4506436186c2 0x2b3628484409597 0x2b3e14c829b1291) (w 0x1c4a54ec0771539 0x38c0b14ad18342 0x121e174848695a7 0x2542568cad10d4d)) (q (w 0x1c2a56ac60901be 0x7a42f04ad79112 0x2b6e181836895b3 0x112256ec1f91509) (w 0x159c28d4adf885e 0x2b860d082488a37 0x2b8e07080dd0f39 0x2b96001800901d1))) (q (q (w 0x4aa573c18d0e21 0x2bae2148ae987da 0x3543d74aed884a 0x2b44a74aef81a2) (w 0x58c0b083270056 0x233a578c7a912d6 0x1f443f48cf819a 0x10a448b892895e7)) (q (w 0x2bd6038834f14d2 0x19dc3df4af78452 0x1c2a57cc2290cef 0x22f44bd852510fa) (w 0x38406e894e95f7 0x1e144c04afd8f52 0x714138886b0e1e 0x2bfe386897b0516))))))) (q (q (q (q (q (w 0x2bfc0fc88bd1301 0x8ac11c897f075a 0x1ef4291870d12f6 0x14243874aff8816) (w 0x14b457f4b018e16 0x1f1457c823e95ff 0x2602581c96b0452 0x2af6195834d157a)) (q (w 0x17a41148579084e 0x1ea44b586c115ee 0x14942e5870a960b 0x15fc2bc88bd12f6) (w 0x212417f8454960f 0x26044cb82e30562 0x1d041c1870d160e 0x8ac11483a70a8a))) (q (q (w 0x2c141ed896b0d82 0x10a222ac7070e1e 0x2c0c3878455157a 0x17a411485790e0e) (w 0x1ea44b586c115ee 0x14dc23484d488ab 0x1c2c1ca85090402 0x15e44b6897b0a4a)) (q (w 0x1afc32e87030b06 0x24440b143958816 0x24fc4bd831b031a 0xe54386843d0a3e) (w 0x4ac4c0837903d2 0x8a42c3832b069a 0x25ac3608af70bd2 0x2446205870f0f52)))) (q (q (q (w 0x25b6205857915f5 0x25ea55ec57910f9 0x2af43858525120e 0xe9c20585830b0e) (w 0x13944388a88957b 0x25b44c08abd03ca 0x1514494870d00ba 0x24442148917074e)) (q (w 0x25ac360822b0452 0xe52488c40b0e1e 0x1c344c0837903d2 0x1514195834d0256) (w 0x1c3c4888425084e 0x17a43f3822b0452 0x1ea44b586c115ee 0x243c4bb43958816))) (q (q (w 0x10841c2856f04ce 0x25ac11485870256 0x33410d45458d82 0x23b409289768437) (w 0x2bcc3ea821b040a 0x1494385854515e2 0x2a5c4c088bd12f6 0x25a41d3870d019a)) (q (w 0x1f143df8af912fe 0x2bfc3f38455072a 0x25ac3e887a90452 0x1ef4115840b0d82) (w 0x109405284268437 0x2dc2d343958452 0x3c407780310172 0xca41a388468063))))) (q (q (q (q (w 0xbdc05bc229064a 0x211c19140b98006 0x8a449383c505ea 0x25ac3d480770006) (w 0xc8e16c884685eb 0x11ac383851f0171 0x1c3438784290656 0x15e41d383ad0f7e)) (q (w 0x1dc20586c10452 0xc44b587a90436 0xec35f865d0e06 0x25ac10d8077118a) (w 0x7a40b987a90816 0x8a417a84288063 0xd1c4238a9c8077 0xc114851f0076))) (q (q (w 0x2da01dc96b0f52 0x1a2c0b0804b0a5a 0xc401d870d046a 0x1dc001840b0d82) (w 0xc64b587a90436 0xc941c182d70eb9 0xd341938429084e 0xeb4019403b8452)) (q (w 0x1ef4205823b0e1a 0x5cc018816315ca 0x3b4360803b1302 0x25ac10d8077118a) (w 0x251a018c7a90816 0xc42f4834f0042 0x3b40b0804b0082 0x86c03b840b0452)))) (q (q (w 0x2b5a010c96b0f52 0x220c38380b90a4a 0x208c3f3897704c2 0x58c0b080d70212) (w 0x1c3c001857f0b0e 0x1b043d480770f8a 0x84305896b0452 0x582010c21b0816)) (q (w 0x843148031823a 0x25ac3d4821b00ee 0x278c42340218816 0x2bbc06a8a9d0092) (w 0x1f443e7816102c6 0x102c3d4802112fa 0xce4b58229068e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(16,117654120226863),(24,87421711663243),(25,963885229490823255),(30,119309226336310),(42,86321998758027),(54,95663820357678),(82,9187491977934554128578),(85,129207784521837),(90,64383048328715367900954771),(95,4722929499351238279228),(148,102265185861787),(149,1013426478418354370),(161,120956816408724),(174,716158662482223246),(190,2170465435547780508135207559380998),(191,11289920815357093109778),(192,194621209395299),(193,1819509228529057826),(196,4464607518428148195369),(200,10847144907794660253702),(209,391843957598208031),(236,102815008792718),(260,139104597016753),(262,1094478076094660755),(272,837771247530205330),(276,1835103),(283,1859799),(296,1121528814205984976),(336,139104597401788),(337,14794739153262386675778),(350,3579091736498885025817),(353,936862535436583047),(358,936862535235526815),(359,1094498417932353582),(371,8597119583838369095820),(373,2028466290842674116885172300431366),(375,1121528813870252208),(376,9335174018564219273410),(380,113263389532298),(381,128656552321162),(392,4243174525901812195402),(401,1049465171377447046),(406,132506990485703),(407,132506990485680),(411,1441849),(413,28412044404924499362005017),(421,954878033860771985),(432,8634008583232654786698),(437,16175169744),(439,72846340916443688849703106),(442,4612235519711716819006),(443,133055135768722),(455,8301953677456122576942),(457,9298086821201158496334),(458,1121517267387433055),(464,119311441322126),(473,932356186829086859),(474,977399330331181209),(478,16711549081),(489,38689795628729639024959505),(510,138553499295900),(511,38689795628729638756548625),(516,6789104464789691842696),(536,194620672491619),(537,851282044666724406),(538,1094503917571096746),(539,4722848419712927916094),(540,36876480672772091640733722),(542,2040035),(544,544999333096251417),(545,122106046207103513397714962),(547,34760676079559146520371279),(558,133056142303399),(559,109413622145158),(563,174245343525708220499559552772610842132568),(564,20771641885508748347590385332159676450),(565,4722929494952654798896),(566,13282196226605859799080),(576,21270183535851543102898591488895836242),(579,7489927593560938135594),(591,6715331001493094449206),(592,409860003831472150),(598,680077632351952946),(611,117572168528153037779877934),(613,4243165518152532975645),(616,2914864803867382726673),(617,38690090848701209583083568),(620,1139547610023592130),(632,4501528034770401583191),(637,9298240000217162956846),(640,1049465718582927530),(642,76473708761179823231574216),(646,1058442130840871051),(649,4722884455657577889854),(653,1103514964445528253),(666,626472622208501127404930531522),(675,792729752825897095),(715,14351864145614343323654),(716,8486466158039661658246),(717,14942159955973048975366),(718,70729798291311266632941706),(719,1842027226665910306),(722,3318037),(724,124804368777350),(725,96217939001483),(727,3186995),(728,5829873742162616893457),(729,80273610948675),(730,3468253615829677195286),(731,711649014735487006),(732,1035908187906162790),(733,69521130771167260737863874),(734,1532080),(735,132502896590990),(736,16711647415),(737,1089951383434608754),(741,316950433490470860305430569052),(742,1080944184179867760),(743,702641815480746012),(744,6161707950666083065870),(745,1116972981198831736),(746,1053922586415644778),(811,8634053621978312048841),(825,38689795628729638756933664),(827,1139547610023583938),(927,126457662546031),(928,121510599205058),(929,113813011112078),(930,131956831797359),(931,33247747651866065744683025),(932,1058459725644046478),(933,8264979067335235330075),(934,1040432131049119914),(935,10671538315),(936,1035930175721955355),(937,4722861930511809888315),(938,4722915984153504366654),(939,15839617219),(940,119311240405195),(941,136901412306998),(943,1058448728514674830),(944,33249260347934903160397866),(945,1080949679992873053),(946,10671513742),(947,8670739917045080899614),(948,87421443227783),(949,100063947743286),(950,6530931090557260931118),(951,15704998011),(952,131956831281259),(953,1085491220020134095),(954,1139545411738575036),(955,28413114347620815381717006),(956,9335137988118201360585),(957,33249407921889691860066318),(958,38690090776634818042658848),(959,7637848342013284106256),(960,8965991420966902775942),(961,4722911480553876947000),(962,4612231016111619637304),(963,16980541611),(964,1139543212648366288),(965,103914385932346),(966,1121520012542247048),(967,123709018415257),(968,16174743727),(969,132506252411087),(970,118208171548814),(971,118208171557017),(972,927841586245976111),(973,113811198828698),(974,963850593868234838),(975,8302003194510626160776),(976,6715330993791345016878),(977,55011991514685236757053486),(978,851267201528725534),(979,132506252411081),(980,14362591327),(981,837756396337815582),(982,138550948356154),(983,80273610948698),(984,72846488503903778604712080),(985,138552827412575),(986,1134987379708313724),(987,1008886590141939808),(988,837749804301860922),(989,1548472),(990,184),(991,1139534415280070850),(992,1040449725382910154),(993,1022377595532795942),(994,1139534414675984537),(995,1139534415615557826),(996,237),(997,16980345020),(998,2072796),(999,716150961873731630),(1000,14362075215),(1001,9335065928871204085851),(1003,132506722107501),(1004,3357699264821437128733),(1005,8053899350),(1006,9298275992726473170974),(1007,113810125037703),(1008,833200019615301654),(1009,8053997654),(1010,117661569892447),(1012,129207784038539),(1013,16174743697),(1014,819735405792378934),(1015,824246153252077704),(1016,96768768458891),(1017,1540271),(1018,2072751),(1019,9150593984536427307062),(1020,113810125045899),(1021,113812004135051),(1022,68009715179167800368267318),(1023,8301854572422441320502),(1024,4612122917623988445215),(1025,932341891634380959),(1026,6863022058668063973434),(1027,1507473),(1028,14315123807345938333762),(1029,2072752),(1030,6863022045471978283066),(1031,990894733030301844),(1032,1080977170870689822),(1033,87421510426771),(1034,102815008759955),(1035,8929278060856559296542),(1036,12617998514),(1037,139100771729562),(1038,16980074680),(1039,55011991546207685369610294),(1040,716150965162065966),(1041,842260551895662682),(1042,1058448728581857446),(1043,842269348257251467),(1044,38690238436167345779466269),(1045,932341340804694166),(1046,1094504467595583658),(1047,4722803382616874156064),(1048,68010231755555856700014646),(1049,1134993976173994014),(1050,9298172437973059895374),(1051,136354475286653),(1052,136355549806721),(1053,1117015865105063990),(1054,123153624596526),(1055,1013423729370587295),(1056,1974460),(1057,2072817),(1058,121508719665298),(1059,1035945575462789254),(1060,8301989710653403234502),(1061,131956831969391),(1062,1013426478284120262),(1063,995414277253963912),(1064,1013410532143865992),(1065,102266259619903),(1066,1080992564033478686),(1067,1040432130981970062),(1068,1035941174596984862),(1069,1053955573106466846),(1070,4722929496052367867966),(1071,136350046027871),(1072,783706608773414958),(1073,14832328853),(1074,927821796849270862),(1075,842269899086741643),(1076,4058499894839288782862),(1077,1117025214578606256),(1078,131957099716711),(1079,8486340030308973068315),(1080,132505715417264),(1081,131957100232815),(1082,1062978718233125003),(1083,1053965469784858720),(1084,1135030261869445213),(1085,1080987070167130256),(1086,4722929499351238246456),(1087,1040445877024571527),(1088,4746613722466715639444347703123994),(1089,4612167936026263920666),(1090,4722911482202070384665),(1091,1139547061408465067),(1092,36876480528639309231087642),(1093,522480785271021618),(1094,4280162597888548659250),(1095,38690090848701209583083600),(1096,3800308533151081553942),(1097,8707908161061572706400),(1098,37783396483988588099002448),(1099,837755303000883335),(1100,118761685803158),(1101,1035927975893524519),(1102,113811198828694),(1103,4169401061505165950993),(1104,139100771664026),(1105,4501528034770401321015),(1106,4280162592940209168439),(1107,4243174525901812195354),(1108,8006823787225169404044),(1109,752161617823416390),(1110,102815008735379),(1111,7932973737444126048390),(1112,4722803379867624931353),(1113,14429339750),(1114,7651246166),(1115,139104597278907),(1116,6309281903255759478798),(1117,7651115062),(1118,4464621029226829250616),(1119,837769594638655542),(1120,2028404386284037923460473700827142),(1121,1049409090042626104),(1123,4722929494952654897212),(1124,936862532081139847),(1125,4612235524110098776114),(1126,36876480528639309231087658),(1127,4464503913093844484121),(1128,435807789572486786967824457754),(1129,11745411214),(1130,9150422825756194070571),(1131,1139543212648317098),(1132,129207784136843),(1133,4722911482202137485337),(1134,4612231017210795778098),(1135,38690238463189493702164509),(1136,1085484072456282306),(1137,3800308533151081578543),(1138,33249260347934903093248014),(1139,123153356161078),(1140,113810125013127),(1141,1103448986633388082),(1143,16710811702),(1144,1058448728581857422),(1145,2072760),(1146,2072633),(1147,4243030392569445408806),(1148,4501523521823851372599),(1149,657604719695413264),(1150,16242229475),(1151,34156212967058508525740046),(1152,995414828285231298),(1153,936862535503962271),(1154,136355885498585),(1155,33249260347934903160397838),(1156,252231819058208793),(1157,544965794837291033),(1158,7933045819780329840787),(1159,4243030392569445408790),(1161,12685009038),(1162,8486322025257252348046),(1163,15101239504),(1164,66498926812511039862808716),(1165,1085497268072218825),(1166,9150670557827942711496),(1167,1013429227600052418),(1168,118208171557011),(1169,36573806500493921026777110),(1170,1085497267669557424),(1171,1121520016837673154),(1173,4612235524110098907218),(1174,1013428127618662594),(1175,4722911482203211227161),(1176,71633577741666679998275676),(1177,4722929499351238377528),(1178,36574175471427834958241839),(1179,4501528034769327579191),(1180,833200019615399958),(1181,1049399193229639718),(1182,508963938873507888),(1183,15772434634),(1184,1058442130840731787),(1185,38690238422653799192395856),(1186,3948031106177258872846),(1188,932356186829086879),(1189,1085491219147604166),(1190,1013423728699367519),(1191,963850593868234847),(1192,684627416971264024),(1193,515043508500448168123758108806),(1194,86321998758028),(1195,136353267253343),(1196,995412079573180603),(1197,927821796849270879),(1198,136352059801752),(1199,1085491219483205826),(1200,87421510361227),(1201,113261912252470),(1202,113259898986520),(1203,15101264077),(1204,1117016417008984216),(1205,14362984543),(1207,87421577486478),(1208,15101296841),(1209,139104060383445),(1210,71032878368518053767520450),(1212,963856087936098331),(1214,117659421892654),(1215,117657945497624),(1216,131955757547615),(1217,36875705900513246224801823),(1218,131949650640955),(1219,3210012709596625584153),(1220,123709823754385),(1221,4612235518061576962110),(1222,563010433071145022),(1223,4243165518152532975642),(1224,265742617940377622),(1225,414381198463688735),(1226,1013429226861772953),(1227,16175136976),(1228,466993),(1229,3468253615829677219862),(1230,5756068777307792465944),(1231,7674746351355872551052),(1232,436897548205604886),(1233,114363102093451),(1234,4722915973706533027887),(1235,129207784521915),(1236,936852638154236046),(1237,1974429),(1238,28412671625748202878320657),(1239,4612231017210124427320),(1240,1121528814205870288),(1241,391843406298734618),(1242,4722929486155488100384),(1243,4243174525351855054870),(1244,16980050077),(1245,3800452665933491200022),(1246,8486322025257252274310),(1247,38690238350587407785787421),(1248,1085491220020101314),(1249,4501442453732627988506),(1250,626468993401625645455355109422),(1251,5718882510104550432793),(1252,12550865053),(1253,4722929493302514794555),(1254,819750800296763438),(1255,6715330993793694294070),(1256,4464621033075656900678),(1257,127005270884398),(1258,55919313100224310939861132),(1259,34760417766588171598618703),(1260,1085463728873414798),(1261,36875705900513246224801821),(1262,114363102478471),(1263,579425459516329135913662243016),(1264,8707854098075237711926),(1265,1040440927074992270),(1266,4722929493302515032126),(1267,563003285842886688),(1268,38689795628729639025369120),(1269,34760085711682396609568793),(1270,16174669881),(1271,8634116676221453066444),(1272,75264524660127665011499202),(1273,4722884457306241327166),(1274,1117025214175772872),(1275,1058448728716075162),(1276,1053956675907190982),(1277,4722911482202070376473),(1278,1139534415280013506),(1279,1058449279075868826),(1280,15101198429),(1281,544999334170386520),(1282,37783433278372801751171101),(1283,16980541660),(1284,1085463728604979342),(1285,1013430876666192066),(1286,8929066404872709161106),(1287,113261375381550),(1288,4612231017210392862780),(1289,6899902026121131114550),(1290,3468402267055859392541),(1291,36875595084923771172569119),(1292,100615985512595),(1293,1085496717980852429),(1294,837765192430837806),(1295,594278926414552331282430550159),(1296,113810125013137),(1297,8707921672961980465346),(1298,15772115098),(1299,1139544312227045589),(1300,1441949),(1301,66498742214450520209424524),(1302,123708816728209),(1303,132506722107567),(1304,38690238458685343714959385),(1305,873792346357121158),(1306,139104060407995),(1307,28412966773666026682048526),(1308,132506252443855),(1309,1441853),(1310,1139544860908806301),(1311,4722915984152900263998),(1312,1085491220020125890),(1313,4612231007314720849945),(1314,873790146729861258),(1315,9335169527061367455961),(1316,96218408689806),(1317,87421241925767),(1318,4612231017211802476632),(1319,4722884457307113766974),(1320,113813011087375),(1321,515045622497057777319638925399),(1322,4722884457306241089595),(1323,1974459),(1324,1058470171071824010),(1325,28412966773653382231171086),(1326,113810125045905),(1327,1540241),(1328,132506923630768),(1329,1139543212648308937),(1330,914326942295179403),(1331,139103993299131),(1332,123709823770769),(1333,12617965721),(1334,73450951463264434129584322),(1335,66498926681891257304948876),(1336,8117522258917835604108),(1337,1499289),(1338,1139532215182966941),(1339,1089974476467519658),(1340,9150670557826936078536),(1341,1974333),(1342,16174776465),(1343,1013427025824710702),(1344,76473450479742294186164418),(1345,139104597450940),(1346,12550865072),(1347,1286289),(1349,4243174525351855054918),(1350,69521241478653850850771138),(1351,1058460275534053515),(1352,1085495067505434827),(1353,1013431425616593053),(1354,1058460275534569670),(1355,9335137998014409965762),(1356,132505111339184),(1357,111611101692043),(1358,113812742332555),(1359,3357699267022003896351),(1360,8634044614779057307849),(1361,1139540463198052540),(1362,55011991501149145550733358),(1363,16174940336),(1364,16174940305),(1365,4722915982503632658479),(1366,4722915984152900100143),(1367,1040454671439437878),(1368,819708464468508697),(1369,103366643761299),(1370,4612167953619255418909),(1371,8855256889683039871030),(1372,36876185524866912287842330),(1373,3357586662186302021646),(1375,873796744135172234),(1376,36876296263881447094837295),(1377,1117025214578606255),(1378,67707778714526292569571424),(1379,873796744135131270),(1380,1035927981598556294),(1381,73146911988719982226849931),(1382,4612231017210728341529),(1383,113812541137055),(1384,8634085135073625366571),(1385,118208171458695),(1386,48060409819999336426815512),(1388,6862837375892594237487),(1389,8855446083207178027152),(1390,16174768312),(1391,4243246591743059877926),(1392,36876185380734129878220847),(1393,7896030709700805869654),(1394,963870386017198219),(1395,8486511133003174240295),(1396,8302030243599805333661),(1397,8302030247448096030877),(1398,1013428677307285661),(1401,1040445877024710791),(1402,1013423728632258705),(1403,932351786165084255),(1406,963870935705796703),(1408,1135040155125456986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577931,get4 s2577931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1245728857108d 0x5840b18003153a 0x78c0d4859c8077 0xec3d780290056) (w 0x58c0b080ad0066 0x1ea401087cf12fa 0x8a41a3840b0fa2 0xac3d7403392d6)) (q (w 0x2b401983271346 0x102c3e7816302c2 0x25ac01087a90fa2 0xce23984e08043) (w 0xee24883010931 0x176a05bc58d1395 0x179205cc06300ca 0x2e605c864300be))) (q (q (w 0x135a10dc2b70629 0x9f431d42f5866a 0x1940aa44558502 0x15fe573868c8a8b) (w 0xe622d3c5950ce5 0x47c0af465d819e 0x193c08586308ce7 0x129c24847038d5e)) (q (w 0x1f3e0f885f28ebb 0x9fc13d84330fe5 0x1f9e13b87b88fab 0x231606a807b02c5) (w 0x1a2a3f3c7e70fd9 0x18ea476c6a504ee 0x9f450e47ab8f56 0x10cc13c86629223)))) (q (q (q (w 0xf5a494c2391222 0x20a24a3c5870b02 0x149434b896d8a12 0x1a6c0ee857b0332) (w 0x8f421986990c3e 0x6dc462827104de 0xa2c13189290472 0x149405f86b08867)) (q (w 0x18841f381dd0332 0x10cc13b880d0d66 0x1f543d588ed118a 0x98c13781b71252) (w 0x97411e82390af6 0x10c52244338516 0x1a023eac1df03ba 0x198a406c27f04f6))) (q (q (w 0x24a613b827903d6 0x7ac21949778472 0x115622a89cc92f7 0x31400d83c70201) (w 0x35453f8163059e 0x13ec4e283d2818b 0x95410980c50ce2 0x47c33788610c3a)) (q (w 0x161c2bd8259024e 0x2054420867908aa 0x6d40e081f70bba 0xf9c4f040c588aa) (w 0x125434945dd87b6 0x9f44a382e905da 0x3542ee88e90d0e 0x47c509868b0c3e))))) (q (q (q (q (w 0x6d40e082590212 0x25ec22a80c504fa 0x10cc1418977100a 0x49c12c40c58472) (w 0x177640687aa8867 0x1eae12c8ab30fa9 0xdda27ac37109e9 0xcd4235480586fe)) (q (w 0x15b41c4851890c3 0x9524bdc57112ef 0x15ec430497d8446 0x12ac4bb8a6690c3) (w 0x84c12a497784d6 0x27361358a76938b 0x9623bac7750a31 0x145a4f0c1a51226))) (q (q (w 0xcfc37345178eea 0xf8c31b47758666 0x129c4354a1d87c2 0x18740ba85fc948b) (w 0x161c2c083d494cf 0x2a264af84e687ab 0x1f9a55ec3350629 0x18823f3c07b00ea)) (q (w 0x138a56bc6a707c6 0x31411f4ae78946 0x2bc6297852115df 0x77c0ee807b0331) (w 0x2bee024891495f3 0x52257fc11b1241 0x2c0e1f88427060e 0x1a2a490c1251241)))) (q (q (q (w 0x1a32582c66f04fa 0x1c3a583c67104fa 0x287650e862907d2 0x26ba1c9c3930dd1) (w 0xe9c29c49af875e 0x58402282589613 0x6d41454b0b824e 0x10944b38400961b)) (q (w 0xeb42bd8a30961f 0x2c46533841a9463 0x2c4e344827d0cd9 0x94a1eac37107a9) (w 0x95a129c161157e 0x2c3a55fc161157e 0x13ec53f82cf078a 0x161c2bd823f14ae))) (q (q (w 0x143c1044b15818a 0x2c54145823f162f 0x84c40c4b15818a 0x2afc056811f162a) (w 0x19a40628af115ca 0x2c66287856c9033 0x2b458dc51d0425 0x8fc0da825304aa)) (q (w 0x206413e86850516 0x94e57880c515ca 0x16140fc8abd0d29 0x271240cc2b70b0e) (w 0x20643488525036a 0x11540928af11626 0x17403486870bbe 0x94c145816311d2)))))) (q (q (q (q (q (w 0x206613184551426 0x94e0af826304a5 0x2c4240cc4551032 0x17f42c3857b0756) (w 0x47c5788b13018a 0x271622a881904fa 0xaac4b889591629 0x15ec53f811f059e)) (q (w 0xb3e22a881904fa 0x2c4c16783d50cf5 0x2c1413e810915e2 0xb3e4e28b071032) (w 0xf6c1f387cd0cfd 0x47c582861d059e 0xb3e40c827d08aa 0x94e167825308a9))) (q (q (w 0x135a167cb0b157d 0xa221eac5850af6 0x94e129845584c6 0xa3240cc0c50f79) (w 0x284c0b049c583d6 0x2af403a881e957b 0x2af60f585bc903f 0x994142425384a6)) (q (w 0x2c160148162957f 0x15ac4b9853d0799 0x100229ec42512e2 0x21e22b5c2ab055a) (w 0x15ac4b84879943a 0x2c56133828a9623 0xac258ec19503c1 0x78258fc35506b6)))) (q (q (q (w 0xfea590c0230052 0xe2453a83030f8e 0x2c8e25c84d687f7 0xd961b282ab06cd) (w 0xd9e32a854f0c8d 0x23f2592c6410f8e 0xfec2b844ff89fe 0x11bc27143fb8ada)) (q (w 0x276e2ae89da964f 0x15b2594c543050d 0xdc44ed4b2b8946 0x2cbe2ac8646965b) (w 0x250a1aec35d0561 0xf843234b318b1a 0x2cd625c85889667 0x2cde31e85510ca9))) (q (q (w 0x20dc38d85930e79 0x1acc1d68600906f 0x19f41d6866c9673 0x198c2fe85230a5e) (w 0x1c9c10d86ea9677 0x14b402e80810656 0x1a6432981630852 0xe9c1d583ad0e32)) (q (w 0xadc1958314967b 0x183c30686070852 0x14b41d4805d0102 0x17ec2ff861702c6) (w 0x2cec13d83a7167a 0x182259ec27904ee 0x288a59fc5ff0a5e 0x251c17686f70f92))))) (q (q (q (q (w 0x20408486dd0dde 0x14bc35e816302be 0x1d4469494787b6 0x251c1138ae31447) (w 0xebc3788967084a 0x14b432286fd11fa 0x1ef24a3c3a70a5e 0x2cfc4a3868915e2)) (q (w 0x17fa4a3c8bb09d6 0x174a59fc699075a 0x37407082271446 0x16141d68653167a) (w 0x2cec4a38b3f0b0e 0x2d0613b827b04f2 0x3841138a2312a1 0x2d042fd8b3d01ba))) (q (q (w 0x161c2c28947167e 0x9e413b8b3b04f6 0x3c01488d2844f 0x58c0b08ae5015a) (w 0x251e29186850a42 0x251c02e821b0f41 0x2ac434684290656 0x23bc34885ff0bba)) (q (w 0x2cec113851f0a46 0x161c2c28241074e 0x11ea10dc27704f2 0xeb4306422785be) (w 0xeac38c447b8752 0x182223dc47b0c2e 0x11ec37e86f1075e 0x251e1f189da88f7)))) (q (q (q (w 0x1842511c2ed0e61 0x1c5a558c7130756 0xa1a59dc6150756 0x64c4354b3d84e2) (w 0x2d060db81c503ba 0xda10dc8190435 0x26543d3481985c2 0xd7c05c4b438556)) (q (w 0x14943284b45869a 0xaac17d8742968f 0xcee0b3833a9693 0x219a5a5c23d0511) (w 0x2b3c432486780ea 0x6b45634b4d801e 0x27225a7c25704b2 0xb6c01b4b51847a))) (q (q (w 0x2d561d8812a96a7 0x42c1254b57884e 0x1943434b5984c2 0x2d7625f858896b7) (w 0x1fb23bdc4bf0ef5 0x10ea5afc0d101aa 0xe44010443b853e 0xe261c4851a8043)) (q (w 0x201228dc2531019 0x253411448058166 0x3960728ae2901b 0x2aba22fc02d08bd) (w 0xa6c480494d8a5a 0x2abe06b8b5e9203 0x11aa3e9c7d30451 0x13b4221446b8b1a))))))) (q (q (q (q (q (q (w 0xce1a480328887 0x231a05fc58b017d 0x104c32e44ed8b1a 0x231e20589b68cbb) (w 0x1772571c0d51495 0x6a42df47e78fce 0x28162a78a0496bf 0x275a3bbc40f0eed)) (q (w 0xb743bc49d7881a 0x13ee11484fa8ef3 0x27a251bc413146d 0x12dc17a49e98b2a) (w 0x2136157884c85eb 0x29e2453c40b114d 0x154c2e54a798a42 0x254e001895296c3))) (q (q (w 0x28fa5b1c58b0b11 0x102c1ec4a3f8b2a 0x10fe21f846896cb 0x27aa234c58f11bd) (w 0x104c52d48df881e 0x27ae2c9841e8827 0x119a52dc55d1555 0x100c20d44678b06)) (q (w 0x224001808a9557 0x124402682f88113 0x101415e408b891e 0x9ee13d8776857b) (w 0x28da3bbc40b1515 0x101c4f44a3784fe 0x2a2e2c88b6093d3 0x2b2a2d3c4070b4d)))) (q (q (q (w 0x152c5b14acb8012 0x101e2038a3e96c3 0x167221bc40d086d 0x102c188459d8102) (w 0x119e2bb84668623 0x23f2205c40b14a5 0x18da281c45b0a06 0x274251fc71b02d6)) (q (w 0x9bc14449d1896a 0x31401480e894a7 0xa34578828d03c2 0x17740b18161015a) (w 0x9e4331892916cf 0x1a625b4c2770482 0xdb4175475b8eb6 0x31c1cc88ed06db))) (q (q (w 0xad434786590436 0xc4c3f380a10572 0x16142c3805d062a 0x2bc43448b670f42) (w 0x9042ee8929051a 0x23b613b82790cc6 0xbac1b683e513b5 0x57c08d861f0d16)) (q (w 0xad415c80a111da 0x1f9c34483150626 0x2d9c578805d0f42 0x161c2c28929051a) (w 0x1a3c32c82790cc6 0x28613b82410bba 0x2ada15ac003112d 0x66215cc1f103e6))))) (q (q (q (q (w 0x1a52175c02d08b2 0xae42ef8335154e 0xcac5b487a100de 0x9042ee86630142) (w 0x2a9a050c27704f2 0xccc2fb42778656 0xccc31242b98dda 0x148c23c436d8bb2)) (q (w 0x98405f43e58326 0x19662e3818088b3 0xa340628a67083d 0x9dc10d85870af6) (w 0xf9213bc67104f2 0x7140ee84e3065e 0xf9614580a1036e 0x2a644b48359071d))) (q (q (w 0xa2c0628af10476 0x28413c857b051a 0xf94514827707ca 0x46c50c427784f2) (w 0x16745a4884687cb 0x1e8629180a08d1f 0x2823f3c0490fa9 0x15ec3c148978a5a)) (q (w 0x6dc14547838436 0x26ea494c1dd11db 0x240421349bb8b0e 0x2a6603a803094cf) (w 0x28449482250519 0x9842848468844b 0x24a606b815e88d3 0x19f413b87830cf1)))) (q (q (q (w 0x1e0e13c87a1044a 0x9e42af827709f5 0x28444e94277844a 0x25a41c7897107b6) (w 0xa2c0628af104ba 0x1e0c33a8277051a 0x1e84112867d0af6 0x202c33f427784f2)) (q (w 0xcdc13c822504ee 0x9de0da882c844b 0x89219bc2830ad9 0x2804205478383f2) (w 0x29fc4eb866b0256 0x19bc334821b0af6 0x14bc33685290cf6 0x9e444b86750142))) (q (q (w 0x8940f283d48437 0x119410d86710eda 0x89405085230cfa 0x1e0c33c88970cea) (w 0xf6c05f40a184f2 0x9e603781628437 0xf562f583350dc1 0x28611281eb0141)) (q (w 0x16da112c37116c9 0x15ba335c07f00f2 0xbdc2cc466f87e6 0x231c378476d8006) (w 0x1bfa3c1c7170e02 0x18f23d0c6fb0a12 0x274e050889794ae 0x2d024ebc1a903b9)))))) (q (q (q (q (q (w 0xa34145851b0476 0x123a4e9c9d303e6 0x2fa500c4e50636 0x295c4294a1187ce) (w 0x145c541485393a6 0xfc448f49d3895e 0xbd623282f49507 0x1cca453c3e7114d)) (q (w 0x1c8255bc7370a12 0xf9c3864b499516 0xf9c3854b658c6a 0x142434c4b678c66) (w 0x2cfc3444b698d2e 0x9545598b1a967f 0x2a3414c83209637 0xa7c14d89a6951b))) (q (q (w 0x2dae12985dc934f 0xf4e2c3857b07a5 0x106a5b6c20b04a9 0x205c2414b6f88f6) (w 0x193424e85850b02 0x6ec28b856d0caa 0x214c32781b70356 0x18f429685290c96)) (q (w 0x18f2241c19d0142 0x9522c0c0a104a6 0x148c111848304c6 0x88e050863d0b02) (w 0x98c0d58b6d12ed 0x205e1d688c68907 0x95412d80431225 0x2db6291858090a7)))) (q (q (q (w 0x2dc605082650c79 0x194c32a8a110c8d 0x14a4328825d16da 0x9ac5b8861b0b02) (w 0x25ea2c0c0a10c7a 0x7042484b6d8382 0x2dce0f485da96e3 0xa225bac52d0c95)) (q (w 0x280a111c5810446 0x29343274581875a 0x2de605f865296ef 0x19425bdc4b50c95) (w 0x94c3004b7d90ba 0x22e424a4b7f8142 0x7a430089450c22 0x184c4a885d71242))) (q (q (w 0x247402e807700e2 0x160c2c389dd064a 0x17ec48185fd0f82 0x247c4808309081e) (w 0x182c4b2897f076e 0x22e629984210c0a 0x25fa4a2c52b12fd 0x10a41144b818a42)) (q (w 0x8a430b88b91707 0x1245a648b99702 0x58c0b087650052 0x17f404081df03c2) (w 0x119449e81e503d2 0x148420786170bf6 0x184c2eb860b12fe 0x22e4195834d069e))))) (q (q (q (q (w 0x8a418689450c1e 0x38c56a48b992ca 0x634343493d8722 0x28412649458dc6) (w 0x130c25f872092ff 0x1b4050866495ab 0x2e060858628969b 0x1dea5c2c15304f6)) (q (w 0x2845704b878142 0x68425f84849713 0x9f43404b8b8ab6 0x155c4444b8d8142) (w 0x2e0608b8b809113 0x14fc257833709c5 0x95219bc8f30a86 0x63447b4b8f84ce))) (q (q (w 0x99c2b64b9184fa 0x155c2a986ac9727 0x33c0648608972b 0x1a040d08692972f) (w 0x2e6e2c985889733 0x2e762e7817711f5 0x2e7e0bb81750bad 0x186a47bc0a111ed)) (q (w 0x190a5d0c10f022e 0x18825d1c40d081e 0x32c3444ba5821a 0x17aa5d3cb970bfe) (w 0x139a5d4c16d02de 0x33c3404bab86a2 0x2eb629385290d46 0x87205bc0a1016d)))) (q (q (q (w 0x2841254baf819e 0x2ece0c688ce9763 0x3a5dac02302bd 0x21a206dc0d301b6) (w 0x16225dbc4c500ca 0xdc449b4bb98986 0x2eee1408222926f 0x145628a88e10f11)) (q (w 0x2461708091006d 0x1dec349818d0e41 0x12fc372477b83a6 0x1af44ca4789898a) (w 0x2ef61dd862707e2 0x1a825dfc1f10515 0xf325e0c0a104a6 0x1bc4ec4bc3870a))) (q (q (w 0xadc260831493b3 0x4ac03e82c2978b 0x45c02f81528587 0x2f2602e827a978f) (w 0x1e725e5c05f0c89 0x57a5e6c161023a 0x2f3e08f82cf859e 0x8be119822f0b3d)) (q (w 0x1e72119c1ad10a5 0xba44c948538242 0x2f4e08d881297a3 0x154437d87a11145) (w 0x8a405b48a38dfe 0x2f5e037816097ab 0x1bba5ecc1170ddd 0x12cc05b4bdb8a9e)))))))) (q (q (q (q (q (q (q (w 0x2f7e08e896097bb 0x2c9a5e7c265179d 0x2842c44be18376 0x1bba5f2c55117c7) (w 0x1622400c2e91002 0x285c3774be78f52 0x2fa62a88a178142 0x2c7a5f5c34f0851)) (q (w 0x10a45f6c42507da 0x2fc6516899517df 0x57250bca170c89 0x2f24468415d81a2) (w 0x1a8c2a880a1022e 0x12d437c86ef03e6 0x234632284eb116a 0x12d437c81f30515))) (q (q (w 0x234412e84eb116a 0x2845b187e291a3 0x2f263d484eb0aa2 0x2f225f9c18503b9) (w 0xa2a468c6a311a2 0x154450b4bc99226 0x2fde0f58a2897eb 0x8145fa82610c4e)) (q (w 0x2fd635186fb0d12 0x8ac10c81b717e5 0x2fd25f9c28b051a 0x149437a48d191a2) (w 0x7cc37c84b517eb 0x20b425e86f697f3 0x1cc03581990dba 0x6dc0e285e703ba)))) (q (q (q (w 0x28a45e4862702d2 0x9bc313406b8516 0x1aa5fdc60902ce 0x2845f9406b97f2) (w 0x1bec10286a317e7 0x7ac351868900d6 0x2f9a035c8d10c8a 0x2841de86fd0b16)) (q (w 0x1ac0f586a30aa2 0x2f9e0ce897e80d7 0x7ac145806b17f5 0x2642035c8d10c8a) (w 0x2fe60c288d1818e 0x2fca5fdc9791761 0x2fce35186fb040a 0xa2c0db852515f1))) (q (q (w 0x7ac5f981eb00d6 0xd044ca406b8d12 0x15440508b5897e7 0x2ff6058815e96b3) (w 0x1bba5ffc9950849 0x2e6c37e4c018aba 0x9601281989807 0x1bd2602c55d17c5)) (q (w 0x4ac2114c07896a 0x302e2ab8be29813 0x1bec1028557142d 0x11cc5444a178d12) (w 0x27041e0842488e7 0x30361c381489513 0x2c7a444c0a11111 0x303e21284270786))))) (q (q (q (q (w 0x2fee2ab820517f5 0x1d0e3a18adb0649 0x1bfa56dc22b0511 0x7ac145806b04e2) (w 0xcee050833a80d7 0xcec3444c118216 0x147c37a433b8c12 0x30560508bb89827)) (q (w 0x14cc33684c30fb5 0x1134168846c982f 0xc2415842d18892 0x3066272887108db) (w 0x1f6a60dc2e709d1 0x28410c4c1d831a 0x28446688b4983f 0x1bfc35185510d12))) (q (q (w 0x2336035866d0986 0x200637f88010869 0x72c40088f70df5 0x1a8c34488cd033a) (w 0x1bd425f86f70de2 0x3086035866d0986 0x19b4611c4c317e9 0x10c440088a2984b)) (q (w 0x23340ce822f0b8e 0x1a2432d86f31842 0x1bdc37886450d46 0x19b426186f5097e) (w 0x3092400c6fd00d6 0x10c445148cd80d6 0x196c379859f0b8e 0x1bfc12f84c3097e)))) (q (q (q (w 0x30840c382189843 0x28446686fb040a 0x1ac33686890d46 0x97456d88010dfa) (w 0x28412448019002 0x2eaa610c2050493 0x304c4004bab83f6 0x2006035866d0986)) (q (w 0x1bfc378858f1395 0x200435180a10452 0xf3423889969003 0x245c2148427177a) (w 0x1b741a684c30dea 0x19b425c86f9098a 0x272e0858888932f 0x1bfc4cb8c2584c2))) (q (q (w 0x149460b86fb0c8a 0x19b434484c30dea 0x309e2a8897e932f 0x162c035899717c9) (w 0x200435186ff0dfa 0x162c5f24c298f52 0x6346094c2b8f52 0x30642134c2d83aa)) (q (w 0x30b43444c2f922e 0x2fac5168926985b 0x19402f86dd0bce 0x9341308627185a) (w 0x2f642a880a10d7a 0x6041684c2d8c8a 0x304c2cf85c70b92 0x196c37981d303ce)))))) (q (q (q (q (q (w 0x23020f3c53309d6 0xb460cf818b030e 0xd7c2e4c4a709c9 0x74c0f281e70bce) (w 0x16242c686f905a2 0x196c37986bb03fe 0x1bdc2a886890142 0x2e9a0f3cbe90342)) (q (w 0x79c12e81571696 0x30b43228bd90142 0x1bfc40089971852 0x79e035866d0d46) (w 0x179c3a4892717d5 0x174032805f0dba 0x1ea40f341ff8d7a 0x30b40d086f703fe))) (q (q (w 0x191437f866d1852 0x1a8c0358801132e 0xb4661586fe83cf 0x15440508bd9049d) (w 0x1a2410286450dfe 0x2f9437f47498df6 0x10a41c5895e97d3 0xf2411e8103084a)) (q (w 0x1af40ab80c7174e 0x2fa42c686f917b2 0x1bf40ff86ff0142 0x1d240d086f705a2) (w 0x1ea43368645132e 0x1ac351880103ce 0x284611858883cf 0x1a8c2a8806b0cda)))) (q (q (q (w 0x1bfc378858f0452 0xa2411588f683ff 0x1d260508b5c85a3 0x26ac37c84b9016d) (w 0x1bec444822912f2 0x1be425c8bd49003 0x200413086271356 0x19b434486a303fe)) (q (w 0x2f920ffc6ff00d6 0x1f5c37c48019846 0x149437a88bd0aca 0xac421483a705c6) (w 0x8d40a183ed0256 0x29c068860912d2 0x25ac1e780770f3a 0x1af437789791002))) (q (q (w 0x8c37e858b0aa2 0xf3e084816102be 0x8723ebc58b1001 0x17406381d31332) (w 0x1bf2400c16102be 0x1ac33686ff0fae 0x291437c47d78d46 0x257245ec1e503d2)) (q (w 0x4b43ce826f01aa 0x58c0b087650eda 0x1a8c05081d300ba 0x22f434486f5031a) (w 0x1ac33681e70bce 0x308c35e896b15ee 0x19b40f385250fae 0x19640c447d780d6))))) (q (q (q (q (w 0x610188c10002 0x58c14680c70fc1 0x7540e7805d03ca 0xf3c3eb88808313) (w 0x1a8c2a886890142 0x1ac33681e703fe 0x90c10c42038dfe 0x149437a818d039e)) (q (w 0x2b6c3368c230142 0x97414581e50d12 0x19660c688b4879f 0x1ac35183cf0405) (w 0x68405081888407 0xf3e49384288313 0x1f5e1f683f10256 0x1f864b58395872a))) (q (q (w 0x109c21483f1124d 0x80e28e82029103 0x1e4a45ec8d102c5 0x1be4460c34d185e) (w 0x74c2f381e503d2 0x25ac45e805d00e2 0x130c05086bd182a 0x1bec10288bd831a)) (q (w 0x86c21348d18d12 0x131437c86dd069a 0x162437f86fb0972 0x1bfc2c585510142) (w 0x160c08488008437 0x1544050821b1762 0x200637d82050dfe 0x222a08cc1190ddd)))) (q (q (q (w 0x4642cd85c50862 0x196c35d8249033e 0x154444485c5840a 0x15445c4488b8df6) (w 0x222c10d4997840a 0x23444cb88010316 0x162c34486fb0aa2 0x86e37e87a10dfe)) (q (w 0xb4637d825d05a1 0x2844518b5d0861 0x10c637f858b0aa2 0x46c3ce807d12d5) (w 0x12b40af81630086 0x61c2cf85c70862 0x2b6c3138b9105a2 0x86c12e826104be))) (q (q (w 0x28432d86f30dfa 0x1a2437d82050dfe 0x1bfc2a888bc8437 0x26ac4bc86a284bf) (w 0x97c2c686f91762 0x1bec10286ff0aa2 0x1a8c33682030d12 0x1f6c03581e703fe)) (q (w 0x19b4101821b0a66 0x1ac0f381ff0d46 0x1af43f0837484bf 0x98431389ab0df2) (w 0x80c10d8c1704be 0x1bfc2a881e703fe 0x1ac33686a30142 0x7fe57386f883cf))))))) (q (q (q (q (q (q (w 0x80e2ab851d0df5 0xfd453a84710a29 0x1b7425185710ada 0x12fc26286f90dee) (w 0x191210dc6bd0972 0x424063814d02b6 0x8ac59e425f80ba 0x7540f2825f043a)) (q (w 0x130c050824d039e 0x11940ff425f831a 0x74c22581e508c6 0x4e26180130032) (w 0x1be40e981e515cd 0x11342318465002e 0x8bc2e381810892 0x67c0008013043a))) (q (q (w 0x1bcc35d86f704be 0x63426180a10cb6 0x4e139821a8003 0x1a8c29286fb17f6) (w 0x79c035866d0d12 0x28460a86f50b12 0x8a4035866d0d46 0x300437886fd0b26)) (q (w 0x2f8c35140178d46 0x1ac33684b90452 0x5c19b86f90b2a 0x5c10186f103ce) (w 0x28460140178d46 0x6626186f10452 0xcdc37c85950b11 0x79c35180a10032)))) (q (q (q (w 0x19b426186f10452 0x128c4bd401980d6 0x12fc29286f90dee 0x79c035866d0972) (w 0x15ba00bc01704ba 0x5c2c441818a22 0x1a8c05086fd0b26 0x6437a86f10452)) (q (w 0x5c00c8c12802f 0x139200bc6a31802 0x2e9c32240198946 0x64513895e83ff) (w 0x6345fa42038946 0x80a117c6fb0437 0x2101c6bd03f2 0x1a2410288b5040a))) (q (q (w 0x19140a7824c8003 0x2840ea818917c6 0x81400086590342 0x245c60c40018d12) (w 0x1b742f38beb14d2 0x19145a2806500be 0x7540e7818903ca 0x53e0d080a10d7a)) (q (w 0x53a0c4c3831831 0x1be410186f70436 0x81437d80010b22 0x79414540018d12) (w 0x28411781cf029f 0x108a0e7c25d0d12 0x7e437c4203874e 0x412181ce8437))))) (q (q (q (q (w 0x233437e8689040a 0x1a2435182050df6 0x5c0f3806b0cda 0x149447186f48003) (w 0x1a8c47a86890142 0x40f3806b0cda 0x2f6419d8626839f 0x1bd436e80130f8a)) (q (w 0x1af42c184c3098a 0x1f1448586088027 0x8be32286bd0fca 0x235c2b6842d11d5) (w 0x6740d086f70946 0x285c12e80a1049e 0x8bc5f185910df2 0x1a24322801317b2))) (q (q (w 0x14f2009c6fb0dfa 0x128c53187c50f8e 0x131437c86f70dba 0x8be35e84b9097e) (w 0x1622121cc1f0d11 0x1af43e286dd0fa2 0x139a126c22f0142 0x142c0c1425f869a)) (q (w 0x222408c85c50b36 0x2f8c12481a1033e 0x1a2432d86f30d76 0x46611786fb0dfa) (w 0x93408c825d12b9 0x90c0c6818b030e 0x57a08cc66d0d12 0x92c0508109095a)))) (q (q (q (w 0x19b400986890142 0x4642c886f914f6 0x9745d840138dfa 0x8ac4dc8adb12f2) (w 0x1a8c00081cf0026 0x600b81e700d6 0x307447b40138a3a 0x5e37d86890a66)) (q (w 0x25e408cc25d1111 0x5c11589b90512 0x1a8c00080130df6 0x79c035866d0d12) (w 0x1252000c6a31802 0xd72009c1b50382 0xe3428c401786ae 0x1194591406b8292))) (q (q (w 0x61e05087548307 0xd8a0c5c52d0de9 0xbe20cfc4a30952 0x249c21241cf808e) (w 0x8be213835503cf 0x1364117835b0f8d 0xfb44af88808487 0x9361ad878e8497)) (q (w 0x297a168c0a1178d 0x21b4390433b84e2 0x12f437443558ee2 0x153c38343578e5a) (w 0xccc417435d8a9a 0xe3620d83a90dd6 0x1c32218c54b0e15 0x231a224c73d07c2)))))) (q (q (q (q (q (w 0x21e420d444b818e 0x19444d986968953 0xa4414a839c895b 0x144603f8b1c8a17) (w 0x1456327852516f5 0xdc429ec3a70cb9 0x10c62a784308b3f 0x17162a6854b0e59)) (q (w 0x28da2e3c52510b1 0x1554387465980ca 0x17c0aa465d8e76 0x1dc603f81e28de7) (w 0xe3420d83a90be9 0x12f425986e6871b 0x18d41b6877c8fa3 0x1cf415c877c86db))) (q (q (w 0xae61c6836d07d2 0x1dd42f283310be1 0xe36218865c86db 0x1314218c4c30dc5) (w 0xf4e1f483d28cbb 0x1c323bac54d0e25 0x163438a477d8752 0x16244d284308fb7)) (q (w 0x1f860f681de8863 0x1c223f2cb5b0c75 0x3342fd48018972 0x1cea417c391174e) (w 0x1622436c70f11be 0x156439648019002 0x130c483488b8aaa 0x1dde15987769147)))) (q (q (q (w 0x1b9a45ec4370e25 0x1942466c4c50972 0xf8438448d1949e 0xf842f448e38e6e) (w 0x2ccc32a48eb8bee 0x18c4086870891eb 0x13d62be84f4920f 0x1c3a4bccb470c95)) (q (w 0x33c34549978aa2 0x154c38549998dde 0x214a445c88b0e0e 0x27cc37d48538246) (w 0xea44f34a178dde 0x2b6e0d58490944f 0x2bde3f68a370f39 0x4be0018005025d))) (q (q (w 0x265a58ec1170d01 0x235439749978aba 0x12ac13a8b1891ab 0x2c661d388c684eb) (w 0x2cce09181210f6d 0x1c0221fc43f1645 0x3544324b238aba 0x2d164458588967b)) (q (w 0xd7438785590e61 0xe0c1c5810086bb 0x2c00685b896b7 0x1cdc2a7870896bb) (w 0x295652a865096f7 0x138a5c4c55d0c8d 0xf843834bc7838a 0x5ac3ec4bd58e62))))) (q (q (q (q (w 0x2fa60b5862097b3 0x2e54358855b0e59 0x2fd613889d2972b 0x1cba5fdc5530e61) (w 0x3006398872b066e 0x300e326855b0c79 0x304e0b581710bb1 0x1ab25b9cb730c9d)) (q (w 0x153435a4c158aa2 0x163c39b4c178ab6 0x28fc32a4c198b2a 0x1abc0d0872a947f) (w 0x304c2d885da983b 0x2b6656c86ae8b63 0x2e361298b8d1699 0x1a92609c5570ca1))) (q (q (w 0x188431e8c1f9576 0x1eb64cb87ac9847 0x18f24cbcc1f0c41 0x154439d4b899712) (w 0x152c3584c1f8aae 0x17a260fcc1f0d6a 0x153c3824c298a9e 0x30a661485f69857)) (q (w 0x18aa5edcbdb0dfd 0x1f643174c2d82d2 0x30be25c85cc8fb3 0x297a618c76b0d35) (w 0x5c41684c3384c6 0x15542ae86b085a3 0x1a942ab870a986b 0x15743004c37986a)))) (q (q (q (w 0x15743404c398c16 0x5ac2fc4c3b8d16 0x5d430d4c3d82de 0x2ae261ecc3d0bf6) (w 0x5e42f34ab98ab2 0x5e42ec4c3f8c12 0x238a5cfcb9f0bf2 0x238e20d88eb113e)) (q (w 0x310630c83ab0dfd 0x2dba621c879017d 0x5e42fd4b6f90f2 0x5bc2eb4c4582e2) (w 0x183a622cc450bb6 0x5d43124c478756 0xf8430c4c498c0e 0x312e47581790c16))) (q (q (w 0x105c23d836d0832 0x184c0ba86308833 0x313e08f8258989b 0x1bfc37e87a10ac5) (w 0x51c1c580c28ac7 0x7dc14241478282 0x305660b8c1498a3 0x1622629c05f0825)) (q (w 0x128436f4c559776 0x5bc3794c578d42 0x1bcc53e88ea8de7 0x9bc40080cb1776) (w 0x1eb420b83e110f2 0x151462b46f39776 0x1bcc43648019776 0xeac294816f0836))))))))) (q (q (q (q (q (q (q (q (w 0x21b629687448de7 0x30dc5fa88eb8b12 0x72429185290de6 0x2fec39d46f39776) (w 0x26d439445c58b8a 0x1624261852d0e0a 0x5bc5dd8529071a 0x271c12b49b58756)) (q (w 0x82e133816f0416 0x25da12bc33717e9 0x14b43a28b450a46 0x1bcc4da820b04ae) (w 0x1cc2105cbbb0392 0x11aa379cc17182a 0x9bc628497783d2 0x1ad408b870e936b))) (q (q (w 0x1ba419985f2938f 0x1bd43d08a02968b 0x1e8637e847b0df2 0x2fee35a81a10e61) (w 0x1bfc37a854b1771 0x85c297852d1176 0x1cd25dcc20b1776 0x1acc39e872f17ba)) (q (w 0xcdc2948bf497bb 0xa825dccbb917eb 0x157436f42a184e2 0x26143574c158d42) (w 0x12ac28b82a0930b 0x2b5c352451784e2 0x1d142978a1695af 0x2eec294852d0392)))) (q (q (q (w 0x2952105cbb90416 0x2eec261863d0a52 0x285e105852d0c96 0x192c261852916f9) (w 0x82c32a8bbb0a5a 0x2df650b881d14ab 0x193425f852911a1 0x29545be823b0906)) (q (w 0x82e5dd820b142e 0xa12168c2d10c15 0x10fc26a48d184de 0x11a4393443f8972) (w 0x1aac39487250c5a 0x294c60f8c550986 0x11a6291852d0a52 0x175a26acb590c59))) (q (q (w 0x18042fd8a8705a2 0xb4610584690472 0x98429480bf0c29 0x185c16885f907d2) (w 0x8e411d86010c32 0xb465fa820b08d2 0x184c5dd8c391669 0x18a2168c20b05a2)) (q (w 0x3152234c99b0942 0x29cc16845d78e8a 0x14a442e861485a3 0x183c26186191776) (w 0xb4242ec20b0a5a 0x175c42e823915ba 0x2dc22ebc1c90a5a 0x171450bca850356))))) (q (q (q (q (w 0x217411c82d10bae 0x175e296852911fa 0xb4242ec26318a1 0x185240ec5d7103a) (w 0x184425f8529149e 0x207411c823b0906 0xb441058bbb0bae 0xb4611c84548417)) (q (w 0x11565cf841716dd 0x120e30983ab0df1 0x175e2ec833f0c61 0x107a40ecab10ded) (w 0x1fe220cc36d0832 0x26fc2eb4a55823a 0xffc39b45d7883e 0xffe23d85d70bee))) (q (q (w 0x23aa2ebcb9f082e 0x19c54d48eb8392 0x2a6e0708a4a937f 0x173c2e983e9017d) (w 0x1a92558c5c30f6a 0x2ac256ec6211422 0x1ee43da85cf04c2 0x31342038c489563)) (q (w 0x2f1c1454b358836 0xb8401c4b7d83f2 0x2d8201cc0950136 0x1ee43da8bb98142) (w 0x1aca5fac5c30ba6 0x180435a86b1135e 0x8ec22a49af8142 0x2fd222ac7bd0472)))) (q (q (q (w 0x9bc0a34bf5985e 0x2fd408e8161007e 0x26ac22a4bf587ca 0x384474841888ab) (w 0x11ec22a85d717ea 0x8e410584170a5e 0x38629487bd0476 0x14b420cc1c510d5)) (q (w 0x8ec53e81fb08ab 0x2fd260bc0e10f7a 0x1c459a4bf59536 0x307c06e816310f2) (w 0x38460b8bf5135e 0x105c23d822b0416 0x14a43de823b0472 0x1040fb8038935f))) (q (q (w 0x2ac459ac06702c2 0x305c5fa8a9b135e 0x8ec294820b01c2 0x38629787bd0472) (w 0x170c07289b70f5d 0x24206ec0dd018e 0x20433540918036 0x24f606c893c8cd7)) (q (w 0x93a417c217105d 0x284502424f8142 0x10462088bc4935f 0x25d24a3c403128d) (w 0xa945a14975854e 0x134e2c884d2940b 0x24da558c55b15c1 0x2845c245558aaa)))))) (q (q (q (q (q (w 0x1d262ad8748926f 0x228a239c2ad08e5 0x13140e848a384fa 0x1dee050877a95c3) (w 0x15125a1c58b0a6d 0x100c4db4545882a 0x26de13e821e8807 0xae2161c2ad0585)) (q (w 0x162c21f42b9880a 0xdd62a58374880b 0x2eba21fc5871719 0x2844874b8584fe) (w 0x134e25a84d2921f 0x2ac255cc40d1571 0xa942394ab18142 0x119e2be846688e7))) (q (q (w 0x15123bdcad50ef5 0xc0c27445458502 0x295c0704b8d8612 0x14b447e8a16975f) (w 0x1be455b8884942f 0xffa5e2c6130e6a 0x2fd620b815f01ae 0xffe20b8baf07fd)) (q (w 0x1e72471cbaf11c5 0x41400d85d30752 0x35c0b188e3074e 0x2fd4093812507fe) (w 0x4165d780e10416 0x99414281b504b1 0x6c20443ff823e 0x57c0b18127173a)))) (q (q (q (w 0x4145cf80d7102a 0x148c070820b07fe 0x35c23d80dc820b 0x105c0b0815f00ce) (w 0x172c2e140dd9536 0x174c2ea85cd0f6a 0x171406e8127024a 0x105c1ff88791536)) (q (w 0x38410581050a46 0x14a40708a17175e 0x4160df828a81bb 0x47c13283e5028e) (w 0x8ec5d785d70472 0x82c07080dd0472 0x37461980e081bb 0x99c5b640dd8a5e))) (q (q (w 0x17a41f185d881c3 0x82e20d8763113e 0x99c14585c101c1 0x23cc06e40e181ba) (w 0x6fc035857287ff 0x82c139828b0382 0x11ec19d841b07b6 0x5e4300406b882e)) (q (w 0x2e545f1820b8bc2 0x8e4035833b10e6 0x38406e81c907fe 0x37442180dd0a2e) (w 0x1ae29785290a46 0x1c2206ec54b0901 0x314c30a40e191be 0x18b21ffc6510be6))))) (q (q (q (q (w 0x21bc3828729114e 0x17b4629860e8813 0x2eec2618b750a5a 0x17dc62986188903) (w 0x120462a854b0caa 0xffe5dd83ff1776 0x62a240c8290c15 0x1bec2a585890986)) (q (w 0x62e5dd83ff0dfe 0x17a21ffc22b1109 0x21a22b9c5e10aba 0x134a2e2c05f03d2) (w 0x2f7c3db44d3893a 0x18341ff87bc8b97 0x1c5c38d850914e6 0xffe03587190de2))) (q (q (w 0xeb430784d30c21 0x25f22ebcbc510fa 0x1ef4131828b036a 0x21be48b83cc90d3) (w 0x134c37b487d8852 0x134e37f86f50df2 0x2b622ebc5d717b9 0x175c26948859772)) (q (w 0x1d143de822b110a 0x21a40e48bdd14e6 0x175e5f186b489a7 0x21a43a28c1f09a6) (w 0x6d45b844d38392 0xa2c0db8490910b 0xa2a453c7c9110a 0x229c2694885910a)))) (q (q (q (w 0x2ce435144d391fa 0x237e5f186b0914f 0x307c0e4874509a6 0x12042fc44d390d2) (w 0x142429c83ad1672 0x1cd455686b28903 0x238e1308a1090d3 0x189a240c48110d1)) (q (w 0x1bf4377826f1422 0x284612e88698dfe 0x134a0e9c4b903a5 0x285e61984d38a5a) (w 0x21440b1808f0519 0x18da047c0d70472 0xf9c3104aad821e 0x1aca5bacbe30d4a))) (q (q (w 0x2cb63868b65165a 0x307c54384810bad 0x1ef41158a5f1422 0xffc269808f142e) (w 0x1c40e180388903 0x120446f45d7919a 0x1ef452f82830bae 0x2a6c0478a17183e)) (q (w 0xda240c3ff09a6 0x21440b1801b011e 0x1202047c0d7140a 0x10c04344d39082) (w 0x237e5ba80be8baf 0x1ad438780a113e5 0x2cb439e48df91be 0x20a43124a118c6a))))))) (q (q (q (q (q (q (w 0x285e35086df0726 0x307c4d588df1421 0x285c37548df84ba 0x2c4443e834d106a) (w 0x21c443748358992 0x13144d5883490df 0x20d612e886911be 0x21f41a689a50dd1)) (q (w 0x1ac405089ab1622 0x295c60f808f106a 0xffe26983ff0902 0x12061f68c0d0849) (w 0x191c2f4816d0c15 0x20d60b685d889a7 0xe341ff8bbb11d5 0x1c5c621871a90d3))) (q (q (w 0x26742fd48718e32 0x193c0b3863091bf 0x26764ca842891d7 0x9bc30d81730315) (w 0x26961ff85fb0bb6 0x20d646f81671069 0x62e4d283ff0316 0x10944d2c3c31381)) (q (w 0x2a6e4208868942f 0x11ec30680cb0f05 0x10a23c1c6f10c92 0x21be1af81fb10de) (w 0x1e0c43789ab0315 0x21a41ff806b1536 0x57a035c52314e6 0x16220c5c1630bae)))) (q (q (q (w 0x2db414543ff986e 0x1094482856e8baf 0x1efc09586568adf 0x1aa3c1c3eb0f8e) (w 0x148c03582710bae 0x10a432b887c80d7 0x21a619a84108caf 0x1aea32bc9690cad)) (q (w 0x22a44cf486f8a16 0x14a403548a98852 0x1c54526871080d7 0x1a9a4cfc71b0e2e) (w 0x1be2539c6a30752 0x162425483a9180e 0x25b431544a9983e 0x1c6c38b87010d4e))) (q (q (w 0x130437344a98952 0x1c9a39fc73f0e46 0x61e3598735030e 0x2a6e0d789a70f55) (w 0x1602596c3a9118d 0x19d42fe85818a12 0x19e433e867f0cda 0xeb430746758cf6)) (q (w 0x142430c467d8dea 0x1aac59c8a4c8cff 0x1a8c35a86b10d5e 0x16043554b658142) (w 0x1a8c35a86b10d5e 0x1bd22c0c6b30c02 0x307c3aa87250812 0x185422c86188813))))) (q (q (q (q (w 0x2842044b6d8bf2 0xf4c31044098b02 0x1ad435786a70bc2 0x12ec39243d38142) (w 0x130437045818e5a 0x2af427d4b758e22 0x2e7c2544abd80d6 0x19221e9c3d3133e)) (q (w 0x12a62d885eb185a 0x267c0378c3d16dd 0x1ce21e9c47b07a6 0x1e8448983d31422) (w 0xa3411c81b70e9a 0x2af45fb81eb0516 0x19d21e9c06b09f6 0x2a2a27dc1eb00d6))) (q (q (w 0x14b427d467587b6 0x2d32168c5bd05a2 0x13ee03582d103d6 0x41e2148819020d) (w 0x184c04080e10c9d 0x12d448987330df2 0x2db2070c5890e7e 0x307c2b18b39075a)) (q (w 0x3841d3842507b6 0x38612e8b65183e 0x1cfc48980810811 0x1ca4392872316c2) (w 0x9bc0c38b6501c2 0xb445a68c1f07a6 0xa3411c828b00d6 0x2d32070c52d09f6)))) (q (q (q (w 0x7e452b828b1682 0x1bfa070c06b01c2 0x1c1a0c3c71b0752 0x38211cc7050976) (w 0x23ac30940e18a52 0xf4e0b3862a85a3 0x13ca204c3e108cd 0x59c31944678a12)) (q (w 0x12f437144f38c2a 0x38629780e089f7 0x14a407082670bad 0x1aac2ae87048ac7) (w 0x186c0b985da8baf 0x1aa2edc83511be 0x1ae2b18b4d0a5e 0x158e35784b50d55))) (q (q (w 0x1c523a6cc130c79 0x1e8639a86f90752 0x1aa40cca730d65 0x1c4a035c0e10fea) (w 0x191a41ac6a70ab6 0x2b8246fcba11702 0x9cc2b748eb80c6 0x9cc3e5499f87e6)) (q (w 0x6e401c47cb87e6 0x12d42dc41b983be 0x2b3c0074a118b9a 0x1a843a986de94e7) (w 0x1ee42ae87ae957b 0x1acc2ae870c9683 0x16e425d85d496cb 0x141628282b096db)))))) (q (q (q (q (q (w 0x274e46b81b713a5 0xc8415583011239 0x129c5614b6f93f2 0x2ebe0db88d6972b) (w 0x2ee635584c10d41 0x1b9227dc4fb0e41 0x13ee27d84bb0982 0x2f1632584bb0c99)) (q (w 0x2f7602580430b31 0x4025fac31b05f1 0xf6c5e840a98152 0x191c20a86de97a3) (w 0x1fc46944159746 0x8a409589dc9747 0x2bf44744c07800e 0x2bf600187a912d6))) (q (q (w 0x3036382840f0c95 0x304e387840f0ca9 0x305e382840d0dc5 0x30b6384840d0dcd) (w 0x2c061c9840d1601 0x1eba57ec52f15f9 0x193a617c5b7081e 0x17ea621c709081e)) (q (w 0x1fc2628c60b081e 0x2ddc32847f183d6 0x103c3854b778c96 0x310c6068a4d16ee) (w 0x1c1c207864c949b 0x1c2c207865096ef 0x315629787a898a7 0x315e14c829b0641)))) (q (q (q (w 0x30be005800d185d 0x1dc57e8bdd02c1 0x145c3c14bdd98aa 0x1bbc3e989690f9a) (w 0x1f4e11480210d7a 0x1a8c3e988e30f65 0x57c08d81250c4e 0x2bf43ce86fb0dde)) (q (w 0x148c01086fd01ca 0x14bc62a852917ba 0x394297896a81cb 0xec41db850481cb) (w 0x1a8e1a683b90a0b 0xafe5b782bf13e9 0x22323e9c4270451 0x1a92446c25b03fa))) (q (q (w 0x1bb24fac6a1081a 0x2a3a57ec70f081a 0xc145234a8f80ee 0x2f7621283b9123e) (w 0x243a072c52d01c9 0x250c39d4c558456 0x18ec207868a9287 0x236c628440f81ca)) (q (w 0x15e43b983a70776 0x103c20a87a90452 0x236e629885f0a12 0x236c29582031499) (w 0x80e42f87a90452 0x14ac24e888f1819 0x80c195834d1886 0x8a42c1857916ee))))) (q (q (q (q (w 0x236e42f84150f52 0x293614d82f3123d 0x30ba101c2031825 0xec4526891f180e) (w 0x109420a87a90452 0x80c60988db0682 0x1ea429084150452 0x236e0038c2e8407)) (q (w 0xd04603c91f0f7d 0x1f4c3d488db0406 0x7fa101c4150452 0x149c3d441ff905e) (w 0x24bc45c42038406 0xbfc4f740db81b6 0x8a41a682bf0f82 0xafe20a87a90406))) (q (q (w 0x2a8233ac6750405 0x19d460987c707de 0x10543d482030452 0x304a33acb7711b6) (w 0xcac1a087831662 0xafc62184650cea 0x80c114858316ee 0x314c42f88db082a)) (q (w 0xafe3d4852b181a 0x8a450d891f0f25 0x1ea411b88db082a 0x24fc48084288ceb) (w 0x10a23c1c2030452 0x8a43c1882f876e 0x1e0e3d482bf046e 0xbdc18c80db0749)))) (q (q (q (w 0xdfc609893f0a12 0x1e0c210812b0f7e 0xafc33a8c4308ca 0x314c11b852b181a) (w 0x1ea410182290af2 0x217c46d840f082a 0x1ea429087a90a4e 0x80e0318b8681b7)) (q (w 0x1c005800d12b5 0xc660718a4a857f 0x1c1a207c0e512c5 0x30b220ac6e5081a) (w 0x14ac53c8c170f0a 0x1f1c48f8afd0612 0x103c4ab82bf046a 0xe9c1dd87d31172))) (q (q (w 0x57a207cb830452 0x103c4b54675900a 0x1e0e40680da881f 0x10a448b839f1091) (w 0xe923c2c40f0452 0x36c16487a981c6 0x277403b879c8fa7 0x205448080db064a)) (q (w 0x36c114887d084e 0x3940008b83081e 0x1ea2207c7850042 0x36c1bb895b058a) (w 0x8a44b583b7055a 0x1ba4206870a858b 0x103c417896a881b 0x20bc11447858452)))))))) (q (q (q (q (q (q (q (w 0x256416747a9881e 0x195c547894f024a 0x1ea400089710586 0x36c07282290f1e) (w 0x103c15682ab054a 0x272161c7850042 0x234a04bc097037e 0x147c2dd440f88be)) (q (w 0x844b586bd1202 0x10a421383c50772 0x36a161c2c30452 0x2443cf445f8b56) (w 0xb0c11480db0f2a 0x58c01383a48f0b 0x22323cfc0db01c6 0x256c0938161008a))) (q (q (w 0x22944fa89210f3e 0x1f1c1588b0106fe 0x3944b182bf01b6 0xb0c18182290842) (w 0x149c206842f12ae 0x25ac2958c17082a 0x36c33a83a4881b 0x19d616182290842)) (q (w 0x39403a8afb08bd 0x248c4b2445f81b6 0xb1422f80d9141e 0xb5433a80c701be) (w 0x149c2958c17081a 0x258c4b580db12ae 0x25ac29082c301ca 0x10361dd8424858b)))) (q (q (q (w 0x8a452088951859 0xafc4b582c30656 0x8a222fcafd12ae 0x38c4ad440d881a) (w 0x1e7e4b580db01be 0x14ac60b8bdd08bd 0x25ac16182290a4e 0x148416282bf082a)) (q (w 0x2d5411442c592d6 0x109411444158586 0x189c1c3880e88bf 0x2a2c1ed83e7084a) (w 0x49409385cc8f53 0x1fb42178934901b 0x19a436686d316ba 0x2c0068acf0dae))) (q (q (w 0x1dc2e64669800e 0x1abc406892102c2 0xdfc55b87d3114a 0x247c217845f0f7e) (w 0x1cac39186d10256 0x39439986950e6a 0x36c161834d0682 0x2d24394482f8452)) (q (w 0x14ac1ed882f1166 0x217e293841508be 0xcac2c185791285 0x204564488d8586) (w 0x229606d80e5112b 0x10bc49a8a8b0d35 0x223623280e5111a 0x1cb439882351265))))) (q (q (q (q (w 0x217c232888d0d26 0x1e1445c882f01ca 0x1f4c4528a7f0716 0xf6c095857906fe) (w 0x14ac293841508be 0x1e161618229058a 0x1cbc2fa89770e79 0x1f4c4528a7f0f0a)) (q (w 0x105422f812b06fe 0xb0c1a7832b0af2 0x149c295882f0452 0x3943344415858a) (w 0x301c20a466981b6 0x149c295882f0cd2 0xb0c11482c50682 0x40f285bc882b))) (q (q (w 0x22d2334c02101ca 0x1bbc37e80db0f52 0x260437b80e50002 0x8a4162812b069a) (w 0x1ecc16180210d7a 0x1ecc24e888f082a 0x1bf419585830af2 0xb141a689810dee)) (q (w 0xb0c01084150452 0x281c1c287be8f0b 0x1af409587850f8e 0xb141a38021082a) (w 0x148420ac2c30452 0xe561ca82288f0b 0x1ea63b280e902c5 0x97414581b51635)))) (q (q (q (w 0x1bdc37783e709da 0xb0c114834d1302 0xe5431380e50002 0x8416284150d7a) (w 0x1f1c17843958f0a 0x1e1435e83950dfe 0xb141a08347082a 0xb1616182290042)) (q (w 0xac2178c23f0519 0x6dc57c43958da2 0x13b6293896a882b 0x25ac3e482370115) (w 0x1e161618303058a 0x13b45808b0908bd 0x1e142bc8957046a 0x20be072896312ca))) (q (q (w 0x25ac41783b90849 0x5823c2c7850452 0x58a3f4c8d90fd2 0x1f4c18d82f7115e) (w 0x1094095837f127e 0x8a416280db0f06 0x293449f431b8586 0x8dc11482c50636)) (q (w 0x43c1c7850637 0x36a3e9c0e50042 0x19a426b482f8ff6 0x119419585830af2) (w 0x8427588b50fc6 0xb0c114834d1302 0x23a226bc7850a4e 0x67447f466981c6)))))) (q (q (q (q (q (w 0x174040825b071e 0x4940af8161158e 0x160c2c385790f3a 0x20bc06d83470682) (w 0x269c1a785e71302 0x1e14114834d0fa6 0x843c182c3058a 0x237410084048b07)) (q (w 0x806161832b085a 0x7a4100822708c1 0x23a4014875f071e 0x1bf42c1807d0596) (w 0xd1c1a085790a62 0x39434484d70df6 0x1aec32d89810f66 0xde406d834f0bce))) (q (q (w 0x269c01087830256 0x1e14114834d0fa6 0x2b6a100c2c3058a 0x1f4c100843d0f92) (w 0xbe449f4201858a 0x57c021823712ce 0x8a41dd82c502c6 0x8044b580db01b2)) (q (w 0x149c402840c86f3 0x1e540af831d074a 0x80416183bb01b2 0xe3e1bc822901b6) (w 0x1af440a882f001d 0x3943ef838f0002 0x841bc80db0402 0xde6251808a8403)))) (q (q (q (w 0x8041148bdd0585 0x19d43f4879e871f 0xe3c3e3823705aa 0xb0c06d822909da) (w 0xafc4b582c50402 0x117a15fc31b01b7 0xb0c1a386bd0f8e 0xafc100822901b6)) (q (w 0xe1445b42c58042 0x409587c7058a 0x39401082bf0d7a 0x8a406d83470402) (w 0x36e2c480218586 0x1a6c34988830c3d 0x16442c5873681cb 0x8a6556870e8403))) (q (q (w 0xafe3e884b70e55 0xb0e34088a30d55 0x1cd2162c02108d1 0x162218dc58b0b1a) (w 0x1842f4438589f6 0x2af4010875302aa 0x844c1438f8042 0x18345d48648880b)) (q (w 0x8450a440d988a 0x2de01080b6887b 0x2a4a20dc0210835 0x2844f2445f8f4e) (w 0x32425044698042 0xaac15683f889af 0x1c1c25e86de87f3 0x14c60108be289db))))) (q (q (q (q (w 0x15e636f84c10e09 0x160e18183091239 0x1b922c3c0211315 0x10a22c4c7d1057e) (w 0x7a4451465b86b6 0x1e0e5ef85d48ceb 0xb9a110c0af0441 0x1cf2173c3030616)) (q (w 0xcc438447858402 0x12f4389479f8dbe 0x840a847b38dc2 0x2f4069810082a3) (w 0x1f4e0108c048fa3 0x193a417c4a3065d 0x101242fc6430662 0x842da44058aba))) (q (q (w 0x1bac2c886e68b6b 0x1cbc2c8872a911b 0x1c342c88708911f 0x194c2c8864e914b) (w 0x23542c98712915f 0x841208b4d0342 0x1c9c2c88722916f 0x164419a85f49173)) (q (w 0x23765df840c91b7 0xe1247fc3b70f8d 0xc6c3c243858042 0x12742c685608637) (w 0x151e0ca8546893b 0x1e5a0a9c02102a5 0x8420e4785823e 0x10c601084309247)))) (q (q (q (w 0x1c6a497c1711851 0x2e6a3edcc190fb6 0x10dc34949338042 0x22f438044378d16) (w 0xe4e1c986ea917b 0x24d637584bd0e5d 0x250e37684bd0e61 0xf5c010830f0839)) (q (w 0x840aa430f8042 0xe5e010839682ab 0x55a20ec021083d 0x841eb41578042) (w 0xe6e010839a87af 0xe621cec0210739 0x841ec43998042 0xc4e010831287b3))) (q (q (w 0xc5a18ac0210629 0x8444f43178042 0x227e0108b60883f 0x2d8a4a7c0211335) (w 0x844f949578042 0x258e0108c0a92b7 0x296a036c02100d9 0x844ed49658042)) (q (w 0x144e010851292d7 0x293a4bbc02113d5 0x8449b49818042 0x260e0108b4c926f) (w 0x30424c5c02113c9 0x843a4499b8042 0xdd601083748e93 0x1d4a4d3c02117c9))))))) (q (q (q (q (q (q (w 0x8428547538042 0x26b601089ac8a17 0x10e23aac0210ea9 0x841ff44398042) (w 0x2006010880087ff 0x372437c02110dd 0x8403540dd8042 0x8601080e080d7)) (q (w 0x1cea070c10907b1 0x16542c78733066e 0x16ec18089de93b7 0x1e4a180c34d09ca) (w 0x24043c949dd878a 0x249c2a08a9093bf 0x277c3b949e5869a 0x147c4ee85bb13ca))) (q (q (w 0x27761a686d30a42 0x26c24efc2e907ad 0x10a421389270612 0x10443f149b18da6) (w 0x1ba4299851f0e4a 0x1f8e4d8832b13ba 0x18c03681f31791 0xd7c2f987e300ba)) (q (w 0x2774374857b1362 0x2e9c0ff863a8fc7 0x26c6066839883ff 0x10f24eec18d1321) (w 0x3341cd49e587ce 0x27be159839a93d7 0x5524dbc18d136d 0xbb44f249f383fe)))) (q (q (q (w 0x129c00984e493eb 0x1f8e28e87e28027 0x152249bc937132d 0x265e214838909be) (w 0x27aa503c02503bd 0x281c0ee4a0f856e 0x5442508ba4940f 0x285602f81548943)) (q (w 0x138a525cbcb0bcd 0x150e2a18a770376 0x552526c9ad0dcd 0x37c2e14a4f82da) (w 0x296e018816301c6 0x170253cc2ed0625 0x10a23ddc23b0f76 0xcac20e4a7f8312))) (q (q (w 0x57c08d85c29517 0x1a403385c2951f 0x2a4625c80da80d3 0x1ba4550c4c501b5) (w 0x228c28f8724955b 0x24cc39c83bd03ca 0x2af45e78c36957b 0x131406b843f0d2e)) (q (w 0x5e433d86e90c2a 0x17cc02e807500ee 0x35e3698bdf0062 0x2af606a80d10b85) (w 0x17ca564c33b0e75 0x2af430a8179150e 0x27543f540d781ae 0x12e433d49d583f6))))) (q (q (q (q (w 0xef439c81df1266 0x2bf62ca8a9095f7 0x2bf433d4b018142 0x27543998afb03e2) (w 0x10461a86b10142 0x58438581270092 0x18542f98abd00ce 0x35c319817502ee)) (q (w 0x25407c828c81af 0x26d23e7c5f30f9e 0x2c0439949b581ea 0x3e44684afb83f6) (w 0x1f3c33d8afb012a 0x10c09186b1186e 0x1462f9861500a2 0x7402b81f70129))) (q (q (w 0x2b402885c30046 0x18ca028c6330be6 0x26d44aa405780ae 0x17cc028863300ae) (w 0x5bc0b8816b0c2a 0x18ca028c0d70ca2 0x5c40b585f3150e 0x1440af865100af)) (q (w 0x4043a0809e81af 0x234602e81568f9f 0x161e4dc85870e75 0x161c11e89330e71) (w 0x28433d86e9098a 0x1ac461b807b00fa 0x10c08d811f0b86 0x20dc06d458782c6)))) (q (q (q (w 0x105c0fb833b077a 0x30dc050867b098a 0x1a437481250d62 0x5dc2f9827900e2) (w 0x19440b185870c66 0x15e02880d700ae 0x57c08d806902c5 0x5d432885f30c66)) (q (w 0x15c30a816f02f2 0x164406d405180a2 0xa04032815680af 0x35e084815680d3) (w 0xe3439c80570e65 0x99429886b08b0f 0x8041c6806b12ba 0x220439c83f30992))) (q (q (w 0x14438b84270da6 0x1b416686e8936b 0x26d42c284b9096e 0x1b4c2138a9305ae) (w 0x5b432880510e2e 0x26d630a8a870be6 0x161425c8bf700d9 0x1a5c45188b295f7)) (q (w 0x17439c859100d6 0x14438b8a5b0772 0x7a430a816d0ca2 0x2a1c2f98bf70cf6) (w 0xe1c40783fe9167 0x194439c83cd0b22 0x1b4c3a0861502da 0x17cc57d89b505ba)))))) (q (q (q (q (w 0x2c0a1ffc8b3150e 0x28ac08d80c304de 0x1c5c49383c1060e 0x18540b6865100a2) (w 0x17cc36989b50e82 0x203c35840c3950e 0xf341ff83870142 0x1d0416e88b30186)) (q (w 0x5b432886d3136a 0x30e30a8a870be6 0x30e06189ab0e65 0x16341c3c38d01b5) (w 0x14438b83f30e76 0x1aa1ffc6e9096e 0x1ac4129880f8a46 0x1ccc2c683ff0142))) (q (q (w 0x2a4c22f873b068e 0x30c212842907e6 0x30e02887170da6 0xffe05082530d61) (w 0x12dc03588b381b6 0x26d43dd88b2936b 0x1ba425b855f071a 0x18cc0b985f31592)) (q (w 0x1cea3ddc6150186 0x16442c687390486 0x22ce02887170da6 0x1b4c4598af50f75) (w 0x13cc32880510e2e 0x30c31981730be6 0x15a427444f38c2a 0x29f40e188a889d3)))) (q (q (q (w 0x13cc39981fb06be 0x30c31981730be6 0x30e02887170c2a 0x109c4ca830906d5) (w 0x14438b86d30852 0x35408344f38186 0x1d42df41078206 0x15a4556867a8ad3)) (q (w 0x2440804569957a 0xa2c0db856902c6 0x8f439c81f90b16 0x194404783ff020e) (w 0x18cc1c6873b02d2 0x109454983eb0716 0x257c1a685f30786 0x1b4c50284f306be))) (q (q (w 0x41e06180510e2e 0x1ccc11e80570e71 0x15e06180c5020e 0x1ba41c5c4b701b5) (w 0x1ce42c880c509e7 0x41c39980c3047a 0x170c4ca80a88ad3 0x2442b487df0682)) (w 0x57c02180c30da6 0x307c028871702c6 0x54c27104c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(9,132506923434186),(11,1085484072456175761),(12,1139543212648169648),(16,138555109597312),(18,126456052375695),(24,87421711663243),(25,1121528814205788361),(28,6493938540813246103686),(29,129207784546474),(30,119309226336310),(40,133048558166049),(42,86321998758027),(43,8929057364684347129889),(52,355810211166109718),(53,16644497536),(54,11677450286),(68,927837191354318991),(69,1062978719843991756),(71,1085491217536639129),(72,14026924169),(75,114358941237384),(80,516155),(82,9187491977934554128578),(84,599226152361901430640070246433),(85,129207784521837),(90,64383048328715367900954771),(91,68727060938811),(92,927828394320977935),(95,563016481593065532),(97,133051108442145),(98,12416393279),(107,698092029183442958),(109,70376932360254),(110,316950433269082905423695798354),(112,698125018559299658),(114,623992508675596551167242788890),(130,1540237),(131,133057081131041),(140,851243555451494426),(148,102265185861787),(149,1013426478418354370),(151,102265185853575),(161,120956816408724),(163,6936682921528885657740),(167,1540145),(168,279240771163602966),(169,279240771163602958),(170,279240771163570190),(171,279240221072211982),(174,716158662683549838),(190,2170465435547780508135207559380998),(191,11289920815357093109778),(192,1139544311153205436),(193,38690090848697359412887599),(195,9298167937122211668057),(196,8892326058356624605360),(197,7600842272124739649670),(200,10847144907794660253702),(207,76473302905777058850865296),(209,391843957598208031),(220,6494042127453167665286),(231,113263389532303),(233,4169243410226689130510),(236,102815008792718),(243,1121520017038999746),(255,963870386419859479),(256,138554572284025),(257,3947959048583220944913),(260,139104597016753),(261,6862873421734660751393),(262,1094478076094660755),(269,117659623358550),(272,102266997989527),(273,10603716638),(274,4501523517975896342554),(275,136355549880529),(276,1134992876326314011),(279,1121520017038917777),(281,102816284008587),(283,1859799),(284,128658296397914),(289,1139547610023477393),(292,549472143847866410),(293,9187564039927443767453),(294,123708548259985),(295,549471593488007194),(296,1121528814205984976),(297,12550848575),(299,16980525297),(303,1085495068646301872),(314,1139547611231772829),(315,1094504467595583665),(316,96217938968721),(317,409860003831472142),(336,16980541675),(337,14794739153262386675778),(346,102265051635847),(348,5111781300645142238344178762965024),(350,436896998114123801),(351,1080992567254704207),(353,69520097636323618739052558),(354,702593979610554390),(358,936862535235526815),(359,873801694353547418),(360,8855148809893817745441),(371,8597178146578054185105),(373,128106460790951),(375,1121528813870252208),(376,136351657099416),(378,38690090848697359345778705),(380,113263389532298),(381,128656552321162),(384,4888640139939974756698420328022192),(391,2596450520188270024089781601042458),(392,517964540790104138),(393,495439944778072078),(394,495439944778039310),(395,495439394686681102),(396,118208171483271),(397,138555110064257),(401,1049465171377447046),(406,132506990485703),(407,132506990485680),(411,16980582641),(413,2072721),(421,954878033860771985),(426,131957100691567),(427,1089999766509469807),(430,16913350779),(432,8634008583232654786698),(434,1080987069898670224),(435,138549069307934),(437,16175169744),(438,1080977169931051089),(439,72846340916443688849703106),(442,563013182924111934),(443,133055135768722),(444,9335137998015013961932),(450,8634112167668653965374),(451,1135040155595161662),(452,134706416558269),(453,576527830096666686),(454,16913416315),(455,34231393776213283936952025126235529238),(457,9298276038911934242894),(458,1080980472493310064),(459,48384350765126),(460,48384350765078),(461,48384350666774),(462,47834259308566),(464,119311441322126),(473,932356186829086859),(474,977399330331181209),(478,16711549081),(487,1121520016233693378),(489,8264843959342521901081),(490,8265069165717538734161),(491,549489738181591066),(492,549489187821797402),(498,100615985537171),(508,138553499295945),(509,9335115465721481019580),(510,138553499295900),(511,133053121708095),(513,4243188036150737166358),(514,414381199000559647),(515,549501283456376894),(516,309521584070648515997811302488),(517,62871780089971773629202519),(518,1008893188151312417),(519,109413622210702),(520,463918595744325646),(521,3210012709596625575950),(522,8486353554303337488543),(524,1117025214175617200),(525,576514084792107040),(526,576514084523606048),(527,508960090112655377),(536,8486430085806564032559),(537,846779545692659851),(538,1094503917571096746),(539,8633895952002297872438),(540,4501523518525920698394),(541,16242262243),(542,414381198463688733),(543,12215238719),(544,544999333096251417),(545,14905523218638552064018),(547,34760676079559146520371279),(548,1135043453593067613),(549,680106771759169623),(554,1117025211424104624),(556,4612231017210392829981),(558,133056142303399),(559,8892344074954694213789),(563,4612235524110098907186),(564,576529479162880059),(565,563012083009585200),(566,1067474621950394562),(569,1121528813467541680),(573,1117015867252736089),(576,1013427026764472460),(577,8855401009271242760281),(579,7489927593560938135594),(590,4612235521361185693788),(591,6715331001493094449206),(592,56220806406092907102855190),(596,1008893188419747873),(598,73146727413159314472566810),(611,117572168528153037779877934),(613,4243165518152532975645),(616,2914864803867382726673),(617,711652313672663073),(618,69518990574998207399870495),(619,3357573164031870754841),(620,1139547610023592130),(628,76473450466225446849061040),(630,128656685785178),(632,4501528034770401583191),(633,73147612721771263569043518),(634,4280162600086766542898),(637,128658297176175),(639,134705611301043),(640,1049465718582927530),(641,15235178663),(642,5132063720829625313359546310852802),(645,5839020054),(646,1058442130840871051),(648,1040445325188653191),(649,576523981403512894),(650,1094506661450473502),(651,139104865894635),(653,12214329375),(664,70376932360251),(666,626472622208501127404930531522),(670,977328953398583327),(673,616567288468383485039536947376),(674,355810211233259542),(675,1040428282691068039),(682,4280162589091381600311),(689,1080990366889271354),(693,138553297805468),(695,9335169527060629258428),(697,102264246067216),(700,126457662529626),(703,8486511180284925698087),(704,1089999768120082543),(705,9150670554528803823816),(707,76171477310785256814395454),(708,131957100494959),(715,14351864145614343323654),(716,8486466158039661658246),(717,14942159955973048975366),(718,8634008580482332352650),(719,8006404891980710993951),(722,3318037),(723,508960090113040416),(724,124804368777350),(725,96217939001483),(727,3186995),(728,711654512695975969),(729,80273610948675),(730,265729972281491478),(731,711649014735487006),(732,1035908187906162790),(733,69521130771167260737863874),(734,1532080),(735,132502896590990),(736,16711647415),(737,1089951383434608754),(738,4169459582458443063313),(739,1094487969752801310),(740,132506923434160),(741,67705712670180088998838368),(742,1080944184179867760),(743,702641815480746012),(744,6161707950666083065870),(745,1116972981198831736),(746,1053922586415644778),(747,126456320450662),(749,711654513233231905),(750,102266796490815),(811,74962034905761082764812440),(812,3210089283435748392991),(813,123709555286161),(814,126457662529583),(820,118211392823431),(821,932341339932188702),(823,1139544861244358813),(825,102815008792726),(826,4169428061659701846030),(827,1139547610023583938),(830,8486466127797655748697),(831,9297843626821280489496),(839,4746653364357731243776642494054534),(849,626470506145549903640726724802),(889,138554170097787),(897,8855274911783164182555),(927,131956832059503),(928,121510599205058),(929,72543814313632103021019278),(930,131956831797359),(931,33247747651866065744683025),(932,70375925309487),(933,8264979067335235330075),(934,1089973375009251358),(935,10671538315),(936,1035930175721955355),(937,576521231550365755),(938,576527830096863294),(939,15839617219),(940,119311240405195),(941,100063612026934),(942,132506923581610),(943,1058448728514674830),(944,33249260347934903160397866),(945,1080949679992873053),(946,10671513742),(947,8670739917045080899614),(948,87421443227783),(949,100063947743286),(950,8671005660219421343883),(951,15704998011),(952,932341341542989959),(953,1085491220020134095),(954,1053965466496622688),(955,896279553872953431),(956,1139543211440201929),(957,70730646769417284110114830),(958,1116946039942357079),(959,7637848342013284106256),(960,8965991420966902775942),(961,70728027219216661935603818),(962,968376734893449369),(963,16980541611),(964,128656685785135),(965,103914385932346),(966,1121520012542247048),(967,123709018415257),(968,16174743727),(969,132506252411087),(970,118208171548814),(971,118208171557017),(972,927841586245976111),(973,113811198828698),(974,963850593868234838),(975,1080977166776877137),(976,9150666047630171045977),(977,55011991514685236757053486),(978,851267201528725534),(979,132506252411081),(980,7896026206101245640838),(981,7158183480145401471146),(982,16912957563),(983,80273610948698),(984,72846488503903778604712080),(985,1053965471932342368),(986,1134987379708313724),(987,1008886590141939808),(988,837749804301860922),(990,184),(991,1139534415280070850),(992,1040449725382910154),(993,1022377595532795942),(994,1139534414675984537),(995,1139534415615557826),(996,237),(997,16980385949),(998,2072796),(999,4482892896340643333590559902236808),(1000,7969961800084342595720),(1001,70376126898235),(1002,7158129430352400441490),(1003,9187491980133443059869),(1004,579403090403642558215566393375),(1005,138554573062273),(1006,9298275992726473170974),(1007,113810125037703),(1008,96218677125262),(1009,1121528813466951794),(1010,7600878300365559554063),(1011,7158129430351393734795),(1012,129207784169611),(1013,16174743697),(1014,819735405792378934),(1015,824246153252077704),(1016,11745214603),(1017,1540271),(1018,2072751),(1019,9150593984536427307062),(1020,113810125045899),(1021,113812004135051),(1022,68009715179167800368267318),(1023,8301854572422441320502),(1024,62266542610543404246097942),(1025,932341891634380959),(1026,133055739748507),(1027,1507473),(1028,14315123807345938333762),(1029,2072752),(1030,8855279415932480438384),(1031,1499264),(1032,1080977170870689822),(1033,87421510426771),(1034,102815008759955),(1035,4464630029828476837910),(1036,9150593984536695742522),(1037,139100771729562),(1038,8634085150470546735193),(1039,463044587274601270700449153078),(1040,716150965162065966),(1041,842260551895662682),(1042,1058448728581857446),(1043,842269348257251467),(1044,38690238436167345779466269),(1045,932341340804694166),(1046,1094504467595583658),(1047,1139543212648112304),(1048,68010231755555856700014646),(1049,1134993976173994014),(1050,1053965470590263392),(1051,138555109933185),(1052,136355549806721),(1053,1117015865105063990),(1054,123153624596526),(1055,1013423729370587295),(1056,1974460),(1057,2072817),(1058,121508719665298),(1059,1035945575462789254),(1060,8301989710653403234502),(1061,131956831969391),(1062,123708951339206),(1063,995414277253963912),(1064,1013410532143865992),(1065,7896048723000072126550),(1066,1080992564033478686),(1067,1040432130981970062),(1068,1035941174596984862),(1069,1053955573106466846),(1070,12550865041),(1071,8855364983771751915550),(1072,37783101309046415134425105),(1073,14832328853),(1074,927821796849270862),(1075,842269899086880907),(1076,4169428079254035374094),(1077,1117025214578606256),(1078,131953677680751),(1079,14361845782),(1080,76171477310776463539830844),(1081,131957100232815),(1082,1062978718233125003),(1083,1053965469784858720),(1084,138553498763357),(1085,1080987070167130256),(1086,9150598488137800417432),(1087,1040445877024571527),(1088,1121520016233611421),(1089,4612167936026263920666),(1090,15772434620),(1091,1139547061408465067),(1092,517946946456313882),(1093,16242262139),(1094,1117024662808698958),(1095,1117024664687747178),(1096,3800308533151081553942),(1097,8707908161061572706400),(1098,8486434619096562917510),(1099,132501754822686),(1100,118761685803158),(1101,1035927975893524519),(1102,113811198828694),(1103,563016481593212990),(1104,139100771664026),(1105,463901001410535438),(1106,136355549028442),(1107,9150548933144977547322),(1108,8301971678659016269964),(1109,752161617823416390),(1110,102815008735379),(1111,1117024659587473438),(1112,4722803379867624931353),(1114,7651246166),(1115,74962034901235487602073643),(1116,1117024664419311718),(1117,7651115062),(1118,8634085103187788423230),(1119,837769594638655542),(1120,1085491219147538608),(1121,1049409090042626104),(1122,96217938993287),(1123,517963990832963606),(1124,936862532081139847),(1125,4612235524110098776114),(1126,131955220668463),(1127,4464503913093844484121),(1128,644048833655029782),(1129,11745411214),(1130,9150639005139001606187),(1131,1139543212648317098),(1132,129207784136843),(1133,9150233649832362909775),(1134,8264988117969696653345),(1135,86871888060443),(1136,1085484072456282306),(1137,4612231017210325721117),(1138,33249260347934903093248014),(1139,123153356161078),(1140,113810125013127),(1141,2914864813214439653393),(1142,1441963),(1143,16710811702),(1144,1058448728581857422),(1145,2072760),(1146,1134993974026280990),(1147,517946396499173414),(1148,4501523521823851372599),(1149,657604719695413264),(1150,16242229475),(1151,9335065932723790733506),(1152,121510599155912),(1153,936862535503962271),(1154,136355885498585),(1155,1080949679992332315),(1156,252231819058208793),(1157,544965794837291033),(1158,7933045819780329840787),(1159,517946396499173398),(1160,102266258841655),(1161,12685009038),(1162,8486322025257252348046),(1163,15101239504),(1164,66498926812511039862808716),(1165,1085497268072218825),(1166,9150670557827942711496),(1167,1013429227600052418),(1168,118210050646163),(1169,576514084792041504),(1170,1085497267669557424),(1171,1121520016837673154),(1172,100615985512601),(1173,4612235524110098907218),(1174,1013428127618662594),(1175,9297807599122430304287),(1176,71633577741666679998275676),(1177,549505682375450686),(1178,1117021364273741935),(1179,6862891391048831197198),(1180,833200019615399958),(1181,1049399193229639718),(1182,968361341193633816),(1183,15772434634),(1184,1058442130840731787),(1185,1135035762783256687),(1186,8486430115490425069607),(1187,436899197137412125),(1188,932356186829086879),(1189,1085491219147604166),(1190,127008626122806),(1191,265729972281516054),(1192,684627416971264024),(1193,62871522033746114272919691),(1194,86321998758028),(1195,563017031751680062),(1196,995412079573180603),(1197,576523981604741182),(1198,136352059801752),(1199,1085491219483205826),(1200,87421510361227),(1201,70376462598203),(1202,576521231550341167),(1203,15101264077),(1204,1117016417008984216),(1205,414381199000559645),(1206,38690238458685343916318749),(1207,87421577486478),(1208,15101296841),(1209,139104060383445),(1210,8671005660219488985293),(1211,544988887132012576),(1212,86869069840414),(1213,1139547061408858300),(1214,846779546699489450),(1215,549472143847800858),(1216,576523981604872254),(1217,12483674158),(1218,131953878589552),(1219,3210012709596625584153),(1220,123709823754385),(1221,576529479162880062),(1222,563010433071145022),(1223,4243165518152532975642),(1224,265742617940377622),(1225,414381198463688735),(1226,1013429226861772953),(1227,5050919227134362721644771410378929),(1228,963870381855465495),(1229,265742616665235481),(1230,1013424279059447961),(1231,1139547061408768157),(1232,436897548205604886),(1233,114363102093451),(1234,8892344074405005508761),(1235,70377133686843),(1236,936852638154236046),(1237,1974429),(1238,2914864804417272725521),(1239,562999985160208413),(1240,396364601467789337),(1241,391843406298734618),(1243,463901001544753174),(1244,16980050077),(1245,3800425643785434161174),(1246,8486322025257252274310),(1247,111611101716619),(1248,1085491220020101314),(1249,4501442453732627988506),(1250,1507503),(1251,1135009369000501275),(1252,12550865053),(1253,4243021385370123362333),(1254,1139543759182545066),(1255,6715330993793694294070),(1256,544997684231815238),(1257,9335169527061703123170),(1258,8892019777293851410572),(1259,129204428857510),(1260,1085463728873529489),(1261,1121529356780191841),(1262,3800295021802108084246),(1263,914297800740266010),(1264,102816082509966),(1265,1040440927074992270),(1266,562999986166915101),(1267,563003285842886688),(1268,508960090381475872),(1269,396364600662482969),(1270,16174669881),(1271,109407313256470),(1272,75264524660127665011499202),(1273,529893348768790931806861123598),(1274,4612167953620597694493),(1275,1058448728716075162),(1276,1053956675907190982),(1277,4722911482202070376473),(1278,1139534415280013506),(1279,1058449279075868826),(1280,72846488553454369823391887),(1281,544999334170386520),(1282,132506252288153),(1283,1035927981665935530),(1284,1085463728604979342),(1285,1013430876666192066),(1286,8929066404872709161106),(1287,3800425643785434095641),(1288,8855473063568490938479),(1289,6899902026121131114550),(1290,2287607951916737413137),(1291,1085491220019953817),(1292,100615985512595),(1293,1085496717980852429),(1294,138548934877277),(1295,594278926414552331282430550159),(1296,113810125013137),(1297,9298212923638247186507),(1298,15772115098),(1299,4612231007314721300512),(1300,1441949),(1302,123708816728209),(1303,132506722107567),(1304,37783396492984789552783385),(1305,873792346357121158),(1306,139104060407995),(1307,391843406298734606),(1308,132506252443855),(1309,1441853),(1310,1139544860908806301),(1311,9298167906338033598497),(1312,1085491220020125890),(1313,4612231007314720849945),(1314,1117025214511497392),(1315,9335169527061367455961),(1316,96218408689806),(1317,7895918111459421577231),(1318,594273482669042598636180127761),(1319,2287535890473804767246),(1320,113813011087375),(1321,1507485),(1322,113810125070475),(1323,1974459),(1324,1058470171071824010),(1326,113810125045905),(1327,1540241),(1328,132506923630768),(1329,1139543212648308937),(1330,914326942295179403),(1331,1013429227130282184),(1332,123709823770769),(1333,12617965721),(1334,73450951463264434129584322),(1335,66498926681891257304948876),(1336,8117522258917835604108),(1337,7637740263871517638790),(1338,1139532215182966941),(1339,1089974476467519658),(1340,4058765631409378418702),(1341,1974333),(1342,16174776465),(1343,8892344074954157342896),(1344,76473450479742294186164418),(1345,8302030247998388715677),(1346,12550865072),(1347,1286289),(1348,1121528813467697346),(1349,941322697374892064),(1350,8486479672687237652682),(1351,73145878858448118838509682),(1352,576527830096527407),(1353,1013431425616593053),(1354,1058460275534569670),(1355,9335137998014409965762),(1356,96217939026059),(1357,1058449279075877039),(1358,113812742332555),(1359,3357699267022003896351),(1360,576527827814826031),(1361,1139540463198052540),(1362,55011991501149145550733358),(1363,16174940336),(1364,16174940305),(1365,4722803382617142657056),(1367,716156463526002742),(1368,481918149437308975),(1369,103366643761299),(1370,4612167953619255418909),(1371,9298249016208954138736),(1372,481935743771074586),(1373,3357586662186302021646),(1374,8928940288138948984946),(1375,102816686669981),(1376,36876296263881447094837295),(1377,1117025214578606255),(1378,67707778714526292569571424),(1379,873796744135131270),(1381,8929066404873044705419),(1382,4612231017210728341529),(1383,113812541137055),(1384,8634085135073625366571),(1385,118208171458695),(1386,128658296397871),(1387,1008908581582118970),(1388,8855274904080005603375),(1389,129758144512187),(1390,56220806559247735596744762),(1391,4243246591743059877926),(1392,2914864813214439653390),(1393,87421443252359),(1394,963870386017198219),(1395,1139543212648366256),(1396,8302030243599805333661),(1397,8302030247448096030877),(1398,1013428677307285661),(1399,136351858475071),(1400,14429921343),(1401,1040445877024710791),(1403,529893348326006063225467297806),(1404,8486322025807343861919),(1405,10537017455),(1407,118208171581587),(1409,1013422628717961364),(1410,91819892392071),(1411,1008906383766847551),(1413,103366643671179),(1414,1540267),(1415,1135030815652741276),(1416,138553566240924),(1417,963870387493060671),(1418,16980074672),(1419,1139547611231387825),(1420,977344347165614102),(1421,1121499673859113130),(1422,6863008500583537827867),(1423,1013426478418247825),(1424,96768768532615),(1425,123153557487675),(1426,8302030238648714092574),(1427,1121528814205984944),(1428,136904835563696),(1429,1139544862318485692),(1430,4464630033127280664598),(1431,86869673861150),(1433,8264983604474263158880),(1434,716155913367543942),(1435,1135009371282956318),(1436,9150422813659485626426),(1437,8929233021562488823895),(1438,62265546463902608049389646),(1439,9150548930945954291766),(1440,837749804301860987),(1441,563016481660272696),(1442,8929151952371149709393),(1443,127004197142558),(1445,16711647385),(1447,58639839069350577686372486),(1448,136901748301977),(1449,109411071762566),(1451,8302025744398761451714),(1452,562982392370028573),(1453,995412625906122888),(1455,132506923163790),(1458,136351925100664),(1459,1089956880120168541),(1460,9150675031733708955702),(1461,12215107647),(1462,8634112134683976319087),(1463,74962293200719307437891782),(1464,129207784317098),(1465,8855148803289835233310),(1466,1035951073422860384),(1468,74959230550247482564509726),(1469,138554572234864),(1470,1974504),(1471,100065759191064),(1472,85765866643483),(1474,391843957598109727),(1475,481917598943272974),(1476,102265185591326),(1477,486447588594638895),(1478,1085495068377850032),(1479,139100771729578),(1480,4243215040154167599151),(1481,139104597409979),(1482,1117025214511497391),(1483,963853886832238615),(1484,8633913996085943459883),(1486,47153494062834282639663137),(1487,702645114417979425),(1488,711654509138894875),(1489,113811198886023),(1493,132506722099345),(1494,1094476967924981783),(1495,1139543212648317117),(1496,549472143847866394),(1497,36573806464468972835561497),(1498,87421510344839),(1499,355810761995763743),(1500,1035941176476033082),(1501,10603716655),(1502,8302030247994227081244),(1503,12617900177),(1504,113261912113215),(1505,9150688561780017922200),(1506,1053968767246000158),(1507,132506721951920),(1508,11812593806),(1510,64683398121143515860746326),(1512,995407124186488863),(1513,87421711753363),(1514,1135035756072149085),(1515,96217939001489),(1516,3579078225698190778397),(1517,138552827404374),(1519,87421711687819),(1520,1121528813869990059),(1523,770182610516664346),(1524,6862891410292029530143),(1525,123709555335313),(1526,8302007725600795762833),(1527,1013428676434567313),(1528,1013416579323601041),(1529,8302012229201295851673),(1530,941364485930737802),(1531,1433757),(1532,752184154858643506),(1533,9298212957725321977899),(1534,98416962224275),(1535,1013430876129214617),(1536,1053910490579599466),(1537,1053944577990287390),(1539,9335065929424584671426),(1540,8302025743848804311234),(1543,1013430875457790097),(1546,113262180917326),(1549,72846488431829688402452620),(1550,8855491099955487432747),(1551,138554706968699),(1552,4501523500931586908202),(1553,56220880485803179464982542),(1554,4612203964823819771933),(1555,562982942729912346),(1556,138548129783824),(1557,126452226809958),(1560,138550679920694),(1561,1532049),(1563,16241868923),(1564,102264782938136),(1565,102266796204086),(1566,711654513232846881),(1567,7895891089862395871265),(1568,9298122867041077305433),(1571,8486186877131357364311),(1572,7600761203479598972961),(1573,9297843639464321851425),(1574,8855139800492855271457),(1575,846779545692659869),(1578,833229156942012438),(1579,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc03689030dd1 0x109c48080570972 0x14438b84290f1e 0x30c06281070e66) (w 0x98c1388c1f0152 0x1094431810080af 0x1d042b785868153 0x31436980910152)) (q (w 0x58c061815f047a 0x19ec25c80510e2e 0x15a6083873303d6 0x1e3c21387c7070d) (w 0x7ac33d84b90ad2 0x1c5c36980570516 0x1ce42c880c500a2 0x41c39980c3047a))) (q (q (w 0x1b441087f080af 0x222a2b4c4b9096e 0x15a406d838d0a2e 0x1ce42c88057157a) (w 0x1ccc06180c5047a 0x1c2a02bc7bd020e 0x5a43194569822e 0xa0c0fb8b030be6)) (q (w 0x14438b86d3132a 0x303a2b7c0c301f6 0x18cc0b485f30f9e 0x15bc14581c304de) (w 0x1c5c36980fb01fa 0x1ef402b865100a2 0x2fac27940fd8186 0x307c31981690be6)))) (q (q (q (w 0x1944131827104de 0x18cc4cf83868adf 0x19ec2f984b902d2 0x15bc14581eb03ee) (w 0x8f439c859101fa 0x14438b87bd018a 0x194408387330186 0x35c0a0405180ae)) (q (w 0x17cc0b4805f0c66 0x7ac0fb81bf0cf6 0x31c02b86510506 0x30c02880f5018a) (w 0x17cc468809481af 0x1ac4319810b02d2 0xa2c13181c304de 0x30c06280f901ae))) (q (q (w 0x14406380570ca2 0x243f340518f7a 0x30e44580da80af 0x2fd206bc5230041) (w 0x14ac37d40fd85fa 0x164c4ed8738820f 0xc5e02e8316870f 0x15be3b88079001d)) (q (w 0x121a1b0c3610651 0x6bc4de4487885e 0x6f40e1809e8b0f 0x1e3e1768224813f) (w 0x93a17cc2ff05f1 0x71c04c47bb8212 0xac412889748133 0x1aba019c03311c2))))) (q (q (q (q (w 0xdc44d84251840a 0x1f9e1f984248f9f 0xc4a3f8c65b13f9 0xc42189c2ed00c6) (w 0x1e9c4fe431185da 0x20863ab86cc8f4f 0x1af2223c577088d 0x1dec16148b38a42)) (q (w 0xb1425086a48587 0x128625d8712858b 0x1d5e251875707f5 0x123e24782fd0115) (w 0x1bb23bdcc2b0e51 0x6a43f048d18b1a 0x267e2c680da8fc3 0x824d8c35109c9))) (q (q (w 0xa3411d86fd0b16 0x419d81fb0dfe 0x23bc03540219866 0xcec10b86ff0b1a) (w 0x30cc01086f90002 0x8ee45186f48043 0x5c4322815d1799 0x30fc2f381770c4e)) (q (w 0x9624dac0210de2 0x24a400089db84ca 0x26d43ce8043008a 0x189c0b8864517a6) (w 0x1bc461f85e702ee 0x4dc53549298042 0x47c00d80010fde 0x24a406a815f02c6)))) (q (q (q (w 0x30fc0b886270c8a 0x842f386f102ee 0x47c42880008de3 0x3540b1815f0036) (w 0x24644e447ef8de2 0x1644035800104ca 0x109c4e083070df2 0xf0c4ca8bbd0dfa)) (q (w 0x4c437886bd0792 0xc6c466898a8263 0x2d2c1a386ef0dfe 0x9bc54983f303f2) (w 0x2eec0988429084a 0x1fbc5fb8a290cda 0x1b72098c6f10d7a 0xfbc51a47ef9542))) (q (q (w 0x16443f7854f0dfe 0x26540e081f90df2 0xa2c5a586fd0152 0x412986f10d7a) (w 0x214400086ef04c6 0x58c0af866d0036 0x191406a87df118a 0x179c098862702d2)) (q (w 0x762054c6f10042 0x86a098c11f176a 0x170437e806b0b22 0x4c400081d98516) (w 0x5cc313816d0c8a 0x842f380a90c12 0x18240b9862704de 0x2a601085e70152)))))) (q (q (q (q (q (w 0x23c291831b01ad 0x5a40b986450c12 0x179c13782710c4e 0x23e0ec86f10042) (w 0x6d406bcb1714ed 0x189c62786448263 0x18240da817302da 0x401085e7047a)) (q (w 0x7661458289011e 0x2a440a84330f39 0x214c12c421b8002 0x86c32281690c4e) (w 0x842f3895d036a 0xa2c04780010152 0x23c000826303b2 0x28145498a168043))) (q (q (w 0x98c0f587aa811f 0x153406d40a9834a 0x86e2a6899e83b3 0x1e743ef8ab90db9) (w 0x10ce08481270dde 0x1bfa2e0c58d1315 0xa2437785c104ce 0x2c4c000866d0972)) (q (w 0x303c12687c68b83 0x18266198000849b 0x292c589802102a9 0x29da36ec66d0296) (w 0x149411d46ef910e 0x1b740ff823d0dde 0x18242f38a4b03d2 0x99c2e0866d0d12)))) (q (q (q (w 0x125a11dc14b0002 0x23a427f86f705f2 0x2e3c5c9843301aa 0x6d40e083db0f3a) (w 0x205458582cf0a4a 0x8f4377828b0f9a 0x413385c10d7a 0x257211dc23b0c8a)) (q (w 0x8ee11d800104ce 0x99c11d81310515 0x2c4c06d41318002 0x1bfc2c6866d0972) (w 0x4c45ed423b8262 0x6543b841318476 0x86e259821a8477 0x435e80a90261))) (q (q (w 0x1be452b80008263 0x11fc1eb40018262 0x130c3b041318aca 0x1f540928084859f) (w 0x194a042c1df00ae 0x1e3c34944339066 0x11fe34b868b0d0e 0x1a6c2b8883106d5)) (q (w 0x1a642c886950b16 0x12bc34d436b9076 0x1a642c886950b16 0xcb619687c6892f) (w 0x1a6c138849706d5 0x1a021b5c6990b16 0xc8224bc0a104a6 0xa456344ff85fe))))) (q (q (q (q (w 0x1a6a2b2c75f13ee 0x163c1b58695066e 0x179e48f87728b83 0x38c06f8acb0fd9) (w 0x149448a46098a4e 0x1a3a336c1ad1596 0x121a344c0810a4a 0x67434885990976)) (q (w 0x1a2434b855304b6 0x15943498609158e 0x284c41580810cda 0x231c345425b8d0a) (w 0x1a5c12d851f167e 0x42b28aaf0d12 0x20ac06386090cda 0x96e04086851426))) (q (q (w 0x147c23084df044d 0x121e0f58b20844f 0x1826040856582c6 0x1a2604089e31379) (w 0x1a3e040840f064d 0xbea207c081081d 0x103c19482fd153a 0x1e6a17dc0810d1e)) (q (w 0x1a2c61d837101c2 0xca434b800105d2 0x26f434485250a56 0x386304825b0102) (w 0x6c43f6808112dd 0x58430482fb01c2 0x11fc00040e18102 0x116c292852b11b2)))) (q (q (q (w 0x12461d81e3122a 0x3840b081630212 0x209a12dc7650fda 0x1fb412d8a130cda) (w 0x96e0b184870eca 0x20a217dc49701b5 0x149428f869716d2 0x109421486911062)) (q (w 0xbec01e89cf0982 0x1a0430f80e10d0e 0x1fb40928c3b0d16 0xbee12d807b00ea) (w 0xdac145851f0829 0x103e26080da85fb 0x109c4b8819f148d 0x11fc4b583db084a))) (q (q (w 0x67e345869706e2 0xbee0f582fd05f5 0x67e087855d033d 0x1a5c0cf896d0d35) (w 0x157420786910a4a 0xdac34c84970d0e 0x27dc21b419f8d16 0x1a1c1b5819f0d02)) (q (w 0x125c037861f01c2 0x37c0008685158e 0x1d43f682fb02be 0xc520cfc25b00f6) (w 0xe6c1d384290656 0x147c34884c1056e 0x31c06f8001033e 0x174070868702be))))))) (q (q (q (q (q (q (w 0x96c03d80750fda 0x1d6a0cfcbf705f6 0xdc41ce8817056e 0x96e07086870bfe) (w 0x187a17dc5950b81 0xbf61b8849f128e 0xbf42d58aaf02bd 0x1a2c0cf868d118a)) (q (w 0x57c03d82fc862b 0xc5412d80c702c6 0xbf60cf868d0d16 0x96e063825b0d15) (w 0xbf43408a1302be 0x1ec12d8162862b 0x231440f425b862a 0x96e17e868104b6))) (q (q (w 0x5840af80df0f45 0x284c4b1868085fb 0x1a3417d81c905fa 0x14ac34884c1033e) (w 0x384343825b0002 0xc5603d8ad285fb 0x96e12d800105fa 0x149c28e87f70735)) (q (w 0x149434882b7033e 0x22ec07086870d2e 0x61449d42fd84b6 0x1a540fa81e109ce) (w 0x2a9419983310bbe 0x67c34681c90656 0x149434882b70982 0x22ec07086870d2e)))) (q (q (q (w 0x31c13c40e184b6 0x1ec24f41f585fa 0x5dc0af81630c3e 0x3840fa85df083a) (w 0x14743fb82fd018e 0xbec12d86970a4e 0x2022070c19f0d1a 0x24020cfc339067a)) (q (w 0x7d6192832705ae 0x1b441f988810635 0x23fc18d425b884e 0x109c21486d10772) (w 0x2a3450786e685f7 0x148c34a851f0e46 0x184c17d83a70df2 0x1b4449382ff0792))) (q (q (w 0xa2a17ec4270852 0x10a448282710412 0x1fd418d42ff8a52 0x149444887228673) (w 0x1abc087898f0e66 0xce433c895d04ce 0xbfc34a8235019a 0xc6c1f789950c26)) (q (w 0x18c438482fd0e6a 0x109c214825b07b6 0xcac36882fb0df2 0x25fa12dc7150af6) (w 0x15ec40742fb84ba 0xbfe42a80da85fb 0x28da19cc4510925 0xcf634b865100a2))))) (q (q (q (q (w 0xdae38481170d5d 0xe6e435883901b5 0x12ec28e81b50376 0x156c05085250e22) (w 0x7e4435439d8e26 0x147441b8839095e 0x140444944158a4a 0x10de38988770966)) (q (w 0x281c1028ab10ce1 0x14cc291845191ce 0x154c38884bb0736 0x2844c0439b8142) (w 0x20dc12b883888ff 0x12cc0f7871484af 0x1c6a257c71310ee 0x7f4473897b08ce))) (q (q (w 0x29dc12a82170a46 0x95c4b1446789d6 0x7040da84670d4e 0x170625784eb037a) (w 0x147c47382cf0e21 0x1a9c0d085c10a66 0x6f40f2871308ce 0x36a233c1b50382)) (q (w 0x12bc2338717082a 0x15ec4078b0688cf 0x170425780da8b83 0x147c2178710895f) (w 0x12bc20a82570e2e 0x1704338871308ce 0x95427e856c88cf 0x1a9c38b871b095f)))) (q (q (q (w 0x13f62ad85530a9a 0x6d427e81eb08cd 0x119e38981bd0382 0x10dc23f44fd8516) (w 0x1c4c12b839b0e26 0x71412e84eb08ce 0x11421cdc4fd036e 0xe6c29985230a3e)) (q (w 0x1c4c27e825d036e 0x15b43ed439b88ce 0x2c6c2a1853f0376 0x10de2918263150a) (w 0x694228c5c10a25 0x11fc503845088ff 0x148c28f8711086e 0x170406d443789d6))) (q (q (w 0x1a9c21b825708a3 0x12ec27584670736 0x21c223fc7130e22 0x1eac12e826904d6) (w 0x10dc27586c508fe 0x1c4c233839b0d4e 0x14b41318a7684d3 0xe6c35384eb04d2)) (q (w 0x69443b845084d3 0x1a9c21b825704d2 0x119c38984eb0736 0x9a625d845084af) (w 0x9a40d2839d0d4d 0x14943898711082a 0x1142134c2570e2e 0x10542338269140e)))))) (q (q (q (q (q (w 0x1c4c38884bb0a52 0x95e12b87170a4a 0x1c4c12b85590e01 0x9a62c6875484af) (w 0x1bba135c3ad13d5 0x17c33a439b84ce 0xce2528032873b 0x41a20ac3a90835)) (q (w 0x6c424c4107819e 0xd5c06d443785ee 0x1ccc3f1873888a3 0x1f1a233c58d0b16) (w 0x9fc111447f94c6 0x13f6586825884ff 0x109a289c11f04da 0x116c47e454387e6))) (q (q (w 0x23f452c45538ebe 0x182608387248b83 0x19b600c882f0ead 0x30dc133897d14ed) (w 0x11c07e4671871a 0xf0c1e38534808f 0x222c0d58c3681fb 0x30dc13382890ce2)) (q (w 0xa040aa438d871a 0x19c625188208787 0x16e44258b6d0976 0x19e61c680da8ceb) (w 0x183a347c74501b5 0x1b76325871102de 0x1bbe30c854b0c29 0x79e5498a2d03cd)))) (q (q (q (w 0x1922378c4830e29 0xf5438a46ff91ea 0x14c01c436d86da 0x6bc24840398006) (w 0xe16379838480a7 0x1ca21eac8bd0dc1 0x1a9a379c6ab0aa2 0x1d5e46a88b70b26)) (q (w 0x22023adcc570d71 0x1d8634286870256 0x1dc60a5827f02ad 0xac00780490d11) (w 0x85c3cd8163015a 0x88c4a48081159e 0x1eae10b82528f1f 0xbdc3dc802911d1))) (q (q (w 0x25bc3cd47ef8142 0xb42ce48098102 0x78405087ef0f72 0x2040f581df009a) (w 0x88c3c787ab1012 0x1992026c2171782 0x85c13e804d04a6 0x203c21f404d8142)) (q (w 0xbf424b46658af6 0x15c3cd404d809a 0x13217ecacf03e2 0x1362bd880f0a36) (w 0xa6c194478f81b6 0xcec18d47ef8532 0x207e46886e6902f 0x1f141f5812b0cad))))) (q (q (q (q (w 0x1f3418d88390dae 0x14a42c8852f0a2e 0x1ddc4fc48278636 0xfac1f7812b114a) (w 0x184c1d685170f9a 0x1b4437c87330f8a 0x14bc29488270e6a 0x203c44688390636)) (q (w 0x119c39d47778a46 0x109c0fc818888cf 0x20dc1a6875b0f26 0x6263bb8523101e) (w 0x622413c837101d 0x1f1a0c4c7771086 0xd343df84270ef2 0x20a61a6875b0ef3))) (q (q (w 0x1baa3bbc8430eed 0x1bb4291806b0b16 0x203a0c4c1890eee 0xcac20847779072) (w 0x20be1d4872e901f 0x20ce1338b0d171d 0x20ee2ea854d0f69 0x1d7215fc30d057d)) (q (w 0x2c02b48518356 0xb3e13e82ce80af 0x1aa33ac0070ce9 0x148c58d48538b26) (w 0x16ee62b85ba90e3 0x132430c8610099 0xa040e848879376 0x20060a5880083a3)))) (q (q (q (w 0x2392449c5571761 0xaac2c148b78986 0xa061408a148b07 0x60a07ec3c901f9) (w 0x49c4f041838b22 0xc3e2bb830e9177 0x36a100c20101b5 0x1c419248bd84fa)) (q (w 0x114c2494325869e 0x19d6005867491a3 0x232a299c53310a5 0x16443aa48538a96) (w 0x22de13e88b69197 0x6e245dc0751175 0x1dbc45e41b983da 0x1dd63ba871a83db))) (q (q (w 0x175245ec51d1115 0x208e09288230ab2 0x1a72472c80300d9 0x1b32473c6cb0ab6) (w 0x193247ac6c10ab2 0x17c0e84905965e 0x1ddc421882683a3 0x209e420831a8eef)) (q (w 0x17c212dc8db04b5 0x1392420c5f50b22 0x162c38744b18962 0x162c2fa48db8e1a) (w 0x210c42049198bee 0x7ec4d48a7c924f 0x24a63bb881706be 0x18c0db85bf00d9)))))))) (q (q (q (q (q (q (q (w 0x6244218919104e 0x16fe02e89290af6 0x18c413c7f500d9 0x24a42df88410636) (w 0x16fe02e81890af6 0x1aa48cc1eb1791 0x71460d45bf8b7e 0x7e455349298386)) (q (w 0x1acc2c586b49277 0x7e422a828a92db 0x8a42c5863488ab 0x51a46dc8db021e) (w 0xdc44294147807e 0x822429c6470ca6 0x9c41f5828b0a32 0x164431842098f9a))) (q (q (w 0x1644359496f8c6a 0x104437e497d8d5e 0x96c29688b90a5e 0x16fc3bb8417102e) (w 0x164403584550312 0x104437c46fd80d6 0x14b445c86fd0a5e 0x105c40b825b0b7e)) (q (w 0x115403581890eee 0x1634318406b8a46 0x18c43441898c6e 0x1a9c234870088ab) (w 0x154435344698e36 0xf84305452f8e36 0x107449183ab1882 0xf4c30643ab8722)))) (q (q (q (w 0x1ac5b543d3987a 0x15f4086830e8b7f 0x123c0da84e4861f 0x1a6a01dc03b094a) (w 0x45c35046fd8a9e 0x281a3bbc6430dbe 0x288c38748178352 0xf563ed83d49303)) (q (w 0xde24d4c0c90a89 0x1ac2ee403b8076 0x17761da87d086f3 0x1b9a4dac3e10dd9) (w 0x226a4ddc64f00ca 0x1bf63bd818d0dfa 0x1c9a4dac9b50dbd 0xe324e4c6eb0982))) (q (q (w 0x15bc0f149cf8a4e 0xc945338bea8adf 0x108a4f1cb11069e 0x10724f5c91d076e) (w 0x12fc29849fd82f2 0x284e5b3873a941f 0x285634f85570da5 0xdba45fc8bf0d35)) (q (w 0x21b7c3830e82 0x1544300438380d6 0x154434f4a238c32 0x14741c645518db6) (w 0x257251acb651457 0x216406d4a4b80d6 0x22041ad81e694b7 0x19441ed8b7883cf))))) (q (q (q (q (w 0x24b448f8bec94cf 0x8144d74a2d945a 0x2a163f1843294d7 0x14563278515133d) (w 0x1634592822305fd 0x19043e386550c9e 0xdc44b5863c85ff 0x1d9c25c895a933f)) (q (w 0x88c05f825d04aa 0x214a3b3c63d0b1a 0x14ac322876703fa 0xf6c28f865311c6) (w 0x1944549861b0c8e 0x19043e386550a4a 0x299a17fc64f05fe 0x1f1c32a85250a3e))) (q (q (w 0x230c27347678c82 0xbfc53d876690a7 0x1d9e111875485ff 0x18f43b38a570c9d) (w 0x19543238b2511c6 0xbfc3258a930c36 0x19043e384330ca6 0x9a432744338ca2)) (q (w 0x1f1c32a8b250446 0x9a617f864b0c82 0x19141b8896b112d 0x186c32383db0a42) (w 0x10cc32886411526 0x10ce28e826984d2 0x2a14592822314b5 0x9a427586410f8e)))) (q (q (q (w 0x11b448e464585fe 0x1904322834d122e 0x145417fc43305fe 0x1f1c592865504d2) (w 0x1f1a219c6410446 0x7d432d446d9096 0x11b41a3874500e6 0x4341eb45158e7e)) (q (w 0xb5c3df43d78c96 0x193a16bc73f08da 0x191631887091576 0x1de216bc29905ad) (w 0xcb23b3c2d70532 0xb5c3b384fb0946 0x208423f42d78532 0xcb627d847d0946))) (q (q (w 0x15f438283d70c59 0xcb4186882887af 0xf5c25a8644865b 0xb342c283f307b6) (w 0x17419082e90e8a 0xb5c2368347064e 0x176a1ebc32d0e7e 0xd1c16683d70f8a)) (q (w 0x212c3a2846d0a2a 0xfcc16b832d0e7e 0xb5e2938208859b 0xcb616f84df08ed) (w 0x1ab21ebc00306c1 0x15b2236c6af0966 0x1ef40de81c10a7e 0x149c28c856c88ef)))))) (q (q (q (q (q (w 0x145625e862e88ff 0x4360868ba10c41 0x14661f986230f8d 0x249a2b6c69f0f8d) (w 0x43435246458676 0x11dc4ae410d9702 0x11de03582710516 0x257228ac5150c49)) (q (w 0x1a2a3b3c06b04e6 0x1ac1294821963a 0x225e05082c49053 0x15dc15d818f0899) (w 0xa7c14d8498831f 0x2a52461c1af0577 0xca1cfc91f073e 0xfd40c04033855e))) (q (q (w 0x1ab421786aa8303 0x26f401683d6885f 0x12620f1c08103c6 0x75c03643d7846e) (w 0x67424588b71402 0x2a4c21348b780ba 0x23140688a32924f 0x280613c8bd713b2)) (q (w 0x28ce0c684c30899 0xeca202c3710809 0x81427a4a5b85ee 0x153c4994a678a12) (w 0x27f619989fc94f7 0x4024bbc3a912ed 0xb8c3c9437d86fa 0xe5a23ac47508f2)))) (q (q (q (w 0x5443284a858752 0x32e0658b18954b 0x2dba464c0231191 0xe041be4aa791c2) (w 0xe0659186a686fb 0x2ab6305854f0c31 0x300243ac2f710e9 0x18b2558c5930b1e)) (q (w 0x2aee25a8ab98a56 0x299e3138a670c51 0x187c25a852d0c59 0x15ba533c62114ce) (w 0x2a6c5598b710a06 0x1242281c1af04aa 0x152c278456f838a 0x15bc21686290a12))) (q (q (w 0x189c53381af0a06 0x1874312862f1576 0xdd425c84b70966 0x10921bac6350c46) (w 0x23ea216c42717e6 0x37c071893d02f2 0xd0c179801289e3 0xe603380388027)) (q (w 0x125a1a1cc470e21 0x147c40c45039222 0x189e0f580568c3b 0x16fc0b087650f72) (w 0x121c33280a11052 0x24462df866502c6 0x7940f982f50d5d 0x2ce4066888685eb))))) (q (q (q (q (w 0xbd414680c50c02 0x1acc35585270002 0x1342bd851d0a4a 0x2842f0806b0d02) (w 0x4518860085eb 0x1ac43408af1018a 0x16fc037806b05ea 0x199441480a11222)) (q (w 0x9741378adc910f 0x1ac435988870512 0x24442df806f05ea 0x221e33288290142) (w 0xc340eb851f0b81 0x147c50345c180ea 0x221c2e081a9127b 0x20a4488806f05ea))) (q (q (w 0x1994035804d0b7e 0xa2c0db893c85eb 0x16fe332806b03d6 0x17822e0c5210001) (w 0xa340f281f110c2 0x28417a86ad0cca 0xbd43c886ae85eb 0x16fc57780a10cca)) (q (w 0x148439742f580d6 0x94c17a45bf875e 0x233c38c466580d6 0x11823c8c68d0c1a) (w 0xb0448d83210912 0x199406d447188e2 0x15bc5b88a9a8913 0x1b4c054456f835e)))) (q (q (q (w 0x221e09285c290c3 0x244603d80750b85 0x1a5a1ffc06b07fd 0x2bc456491b80d6) (w 0x36a456c06b0426 0x299e1c68a3187fe 0xffc0aa88a30c11 0xa0606482808c13)) (q (w 0x17c03586090d2d 0xe1c33c460983d2 0x295c3994a9b87fe 0x19ec2f980510c12) (w 0x802304c8ad0ca2 0x289439c888b10e6 0xffc11e833b14ae 0x24e442e420190ba))) (q (q (w 0x1a5c30a80c907fe 0x2c4304820100d6 0x84c456865103fa 0x12e4533420180d6) (w 0x1cea109c67b0e66 0x804109858d1066 0x19dc39d42018e66 0xe1c2c687390e2e)) (q (w 0x802109c6d30b22 0x1b4c3bc420194ae 0x18261c3871708ce 0x10f424d83db148d) (w 0x1b4c31987a71716 0x1ba43f1870b05da 0x1c5c23389ab0c12 0x2a8a21ec6b1070e))))))) (q (q (q (q (q (q (w 0x23f42278a8104e2 0x1cb424dc4a313a6 0x19ec36987e3087a 0x8041c3871708ce) (w 0x10f65a584768403 0x1ccc2c8873904e2 0xe1c38b84670402 0x18261a6893a8403)) (q (w 0x12e426287330dd2 0xffc10080db0cf6 0x9c41fd4833871a 0x128c22784e10692) (w 0x1ccc392833713a6 0x12fc25c84c30e5a 0xffc06d867b0da6 0xd263748201071a))) (q (q (w 0x1c9428f84150e71 0x1cec1f08a310986 0x1c2c1c6867b0692 0x14441987170402) (w 0x130c29587248693 0x19ec1a486fb14ce 0x80433d8aa10402 0x2da100c3ff071a)) (q (w 0x29fc21343498972 0x113e55e8a8e87f7 0x1c2a270c7f50401 0x1234113467b8fa6) (w 0x65411d887f0652 0x89e03f85110596 0x8044628a99089d 0x1ccc50485f28597)))) (q (q (q (w 0x80437485a713fa 0x2a2c464444f870e 0xa437d8b3b089e 0x144100807b01c6) (w 0x2af430a8387082e 0x4943cd8200889f 0x17ca246c44f0b86 0x123437489fd17ae)) (q (w 0x49406f86fb1676 0x2af430a844f0b86 0x113e1c384170402 0x113e22788bb0401) (w 0x6b4004806b1419 0xc3c374448d8402 0x36c22e83e30766 0xe34385875f0c66))) (q (q (w 0x236402580430246 0x14410083ff091a 0xc3e2278651070e 0x160442b852b01d5) (w 0x1e406d83b38402 0x24001838707fe 0xc3c4458201035a 0xe1c1ff8451089e)) (q (w 0x2d3a187c30f1116 0x1b4c100844f84c6 0x17ce18785c3015a 0x232423084df0e65) (w 0x10ec1ab85810966 0x2c84014802b0e5a 0xffc2f980db0402 0x1d7a21dc88b070e))))) (q (q (q (q (w 0x27da26fc0290046 0x17ce2e18ac7015a 0x1b4c187843b09be 0x1b4c2f9430f8402) (w 0x123421dc20109be 0x10c2a988d8891b 0x10ee100843b091a 0xffc08481271549)) (q (w 0xeca246c0c700a2 0x10ec1ab807902c2 0x123410081ad0012 0x28c445084668767) (w 0x8040d6848d0766 0x10ec445830f0e2e 0x170c056844e835b 0x6b610086d3035a))) (q (q (w 0x6b60d684870401 0xffc37484b70cf1 0x1c5a187c7390b22 0x28c41d9c38708ce) (w 0x694100443b983e 0x119e087870a889f 0x17404081530ca1 0x10a20a9c20107fe)) (q (w 0x9743f9448783ea 0x542246c201184e 0x802083c3ff020e 0x6dc50344df97ee) (w 0x7cc51d45538516 0xe342f9c20112fe 0x20ce0f582008df7 0x1ccc39284b50cf5)))) (q (q (q (w 0x1bec39982130df6 0x19ee2b486b08427 0x6740d7848d0d61 0x17419e48578402) (w 0x8040ef8803067b 0x784175832690bb 0x252422e849885d7 0x12cc0f9873288bb)) (q (w 0x7cc100487f8e5a 0x84c28885c2915b 0x6c40ce81090236 0x80440181af0d62) (w 0x22ee41982010f36 0x119c24684e10e75 0x6bc35888bb0c66 0x20cc1008803033a))) (q (q (w 0x22ee23386fa891b 0x6b443388871055 0xbac27348878402 0x1bec084879a85d7) (w 0x144439988870d62 0x123439685810966 0x2a6c1008803033a 0x115c573448d9066)) (q (w 0x1ce4521870a88af 0x11be39d805108de 0x774443c19d1175 0x137c31988330402) (w 0x123437484b70e66 0x11bc5be44df9536 0x185441984df08ae 0x1c9425b873306ae)))))) (q (q (q (q (q (w 0x123454d86e90982 0x1ec042815e88df 0x6b447881af00de 0x12341ab846f0d62) (w 0x20cc54d82010da6 0x6b60d6815e810b 0x784016836106ad 0x1f5448885c3035e)) (q (w 0x1b4c43381ad024a 0xb64198a9b0402 0x200c399819d0be5 0x80439683570966) (w 0x1ac44198a9b0afa 0x2af444e41ad805a 0x214100883300ae 0x115c509892286c3))) (q (q (w 0x1c942f9819d03ba 0x2d1425b84c10e66 0x9e40d683610dd2 0x8040848057157a) (w 0x2a6c2be838700a2 0x1ac404282cb1066 0x204c4884361805a 0x1ccc443820103be)) (q (w 0x20cc54d86e9096e 0x1ac404282cb0c66 0x2af21c3c361005a 0xe1c401882b0362) (w 0xd8404288330402 0xd8423381ac86c3 0xb2c319802d0d62 0x15a437d402d810a)))) (q (q (q (w 0x1944227819d0d62 0x1cb42598733005a 0x217445a40859536 0x12ec04281dd0326) (w 0x80439683570b02 0x23c433d40859536 0x33c4d9815500ba 0xffc29688b50d2e)) (q (w 0xb432880510402 0x84a0c9c445010a 0x6b60ce870b022e 0xb4328820103be) (w 0x64c39284c10dd2 0x9447842139536 0x22dc5034025904a 0xb2c0d684988597))) (q (q (w 0x1a5c01286b10426 0xb4328820107fe 0x1ccc26086e911fa 0x2a6c0c98725096a) (w 0x14cc39c4085810a 0x1a5a042c0850a46 0x1944028852d020e 0x22b40424107805a)) (q (w 0x12d408387248327 0x41e54d81930e66 0x8040de89ff0cf5 0x424042802d0ca2) (w 0x80454d887f020e 0x111445a402d810a 0x41e1d980da810b 0x194408b852d0959))))) (q (q (q (q (w 0x1ba409582f31206 0x804028843b096e 0x14d4042870b0d62 0xb438b82af0da6) (w 0x23420c9c51f0556 0x246410041ad808e 0x1944040830e8427 0x11c24a8857022e)) (q (w 0x147c35887330426 0x80421487c90e76 0x802023c02d0e2e 0x265428f823f138a) (w 0x1b4c3998193008e 0x1c2c035802d0e2e 0x45c3cd8650808f 0x12b20c9c2010212))) (q (q (w 0x1f141c880510f52 0x1c5c29680850da6 0x64c0288153005a 0x11c3588201044e) (w 0x1ac41ff855d09e6 0x1ccc28f87390b22 0x218410040478e16 0x6b42724047808e)) (q (w 0x129c48981dd09c6 0x11c10081f30352 0xd340e7849280a3 0x138c272845306a6) (w 0x146028828a82a7 0x1420c9c51f0935 0x11e023820103e6 0x1fd440183b308a1)))) (q (q (q (w 0x8041ff828b036e 0x2e12023c0471116 0x19440c2828d0456 0x1ac34b8085008e) (w 0x14419e81e080a3 0x804023808500d6 0x138408340479066 0xc8a028c38d07fe)) (q (w 0x12942458321125a 0x97c272807f140e 0x80436981f305d6 0x1ba41a68581042e) (w 0x1ccc01687170982 0x11c3928051096a 0x11e26d8a06805b 0x582016c02d1235))) (q (q (w 0x4cc05f4051828e 0x19fc501407f826a 0x18141cf40858a6a 0x12ec3c741078c0e) (w 0x1a8c30985910c22 0xee430b86050c0e 0x255a099c9cf0c1e 0x13409986190a9a)) (q (w 0x185c30786110976 0xb2099c52b0772 0x41c09941358a4e 0xec430286070256) (w 0x1814042802c820f 0xedc1d385270c2e 0x2161dc860f0762 0x257c2c184a513d5))))))))) (q (q (q (q (q (q (q (q (w 0x247c1dc80850c26 0x21629583b10c0a 0x4ce05088290c01 0x41e08384bd01b6) (w 0xee430b86130b22 0x21430885271116 0xee42958504828f 0x18141d8814712be)) (q (w 0x18442a68106828f 0x51c30c858b010a 0x762042c3b90c2e 0x162c30786110976) (w 0x41e09986190c2e 0x162c29386ef01b5 0x51e09986170c32 0xf6c016893100a5))) (q (q (w 0x181c3b98527046e 0x15f426184c100da 0x2140838133028e 0x186430b858b0c1e) (w 0x51e0428792820f 0x162c0a3840f0c0d 0x183c05086170c32 0x148408386011446)) (q (w 0x21430287a70a56 0x4cc4e780da810b 0x12d429086170b22 0x214309852b0c1e) (w 0x41e292802c810b 0x2f7c18c8aff12a1 0x51e28e802c8267 0x165430b83370c25)))) (q (q (q (w 0x283a0d6c6190b26 0x185c30885fd0b26 0x8dc29088d9122a 0x58c035860d0a56) (w 0x58409386010092 0x163c0d641cf80ce 0x49c61c81ce835b 0xc644a8806702c2)) (q (w 0x184c25c85fc839f 0x181a0ecca7d177e 0x1bc03885fd1542 0x248406f8c3902c6) (w 0x1ac5bf8c3d039e 0x182a0d6c60d035a 0x18434341cf918e 0x165434642018bbe))) (q (q (w 0x14fc3c342138d2a 0x6d414381bb12f6 0xb2e133806b139a 0xa2c58681c1095d) (w 0x1c62165c2cb04ce 0xbce32985f502e2 0x14740358b0d14ed 0x1654380430f84ce)) (q (w 0x99c52543238e12 0x15fc3c8430f861e 0x68e11581a2867b 0xd5e30980cd0d29) (w 0xcdc60e859515a1 0x2ac21b0c9830eae 0x265c14443878b2a 0x8f43f184eb051a))))) (q (q (q (q (w 0x10941c387130792 0xe7e1c387130792 0x14844c880cd0001 0x147c3088721031a) (w 0x1a4c3f18205073e 0x1cac1c3871300d6 0x1e9c47f8a40873f 0xecc3e780008767)) (q (w 0x1c4c36687a7074e 0x1c1c0358693070e 0x1494448872087ff 0xb41d98001019a) (w 0x1a4c2bd823507fe 0xe1c38986cd00d6 0x1e9c3e389a487ff 0x2fec1ff8611140a))) (q (q (w 0x1ab41cf88d50b16 0xe1c38986cd0392 0xe1e3958a570e56 0xe1c2c684770e61) (w 0x10ee11e87bc87ff 0xe1c264888f07fe 0x1a9c2c78bfa870f 0xe1c0d081c906c2)) (q (w 0x308c0b3862086c3 0x17821ffc63d07e6 0x109c195835f0626 0x1a943bc86a10aee) (w 0x8c04343138d3e 0x1ac0af816115ca 0x62c05680e88047 0x8e0358023056a)))) (q (q (q (w 0x21e53e81fb09d1 0x1784011806307fd 0x26541718601010e 0xfbc1f987c70842) (w 0xecc3d386a10626 0x7242bd897d0ef2 0x21e1c381a10d3e 0x148401683110001)) (q (w 0x2b61ed86a50a3a 0x17840318a790d49 0x1a8419580ad045e 0x1a7c043867709b2) (w 0xe1c0d0806b0aee 0x162c36b40878596 0x163436d40ad8db6 0x109c1a080a5072a))) (q (q (w 0x3a61e083c5103e 0xe242a4832d0851 0x17020c5c289051a 0x21c2117c31b00d6) (w 0xc4e18d831184c6 0xcb62fb858d0be1 0x1ac34d858d0d29 0x295c0ce83128713)) (q (w 0x63c0be4395810e 0x87c1168231040e 0x1aa42bd80cd043a 0x5f60c681a10d3a) (w 0x1a842158063101d 0x1fac3c9818b0bc2 0x5f4300823d0792 0x1aac4b687e309d6)))))) (q (q (q (q (q (w 0x147c21785c10342 0x25b42c686af0fc6 0x21c1ca8b9917f6 0x21e1c381a100d6) (w 0x20e413380d70515 0x21c1b08a570fb6 0x1b42043c19d00d6 0x193a06bc6db0b1a)) (q (w 0x1a620bec6550b1a 0x62e03586950b22 0x63e388858f0e51 0x1ac346858f0d35) (w 0x1a6c2c586988343 0x8b62c68618840f 0x1d1a118c0c90109 0x83a1b0c57b0aee))) (q (q (w 0x886035822117fa 0xd840be81b50622 0xc6c14481f7065a 0xc460fc808703ca) (w 0xd860358b170421 0xd8445787470c89 0x794043857b0aee 0xc44165831103f2)) (q (w 0xa24165822086c3 0x886145831106c2 0x445c80cf13b9 0x57c457818b12fa) (w 0x2c428e85270a4a 0x99c1078211015e 0x842058c1fd00d6 0x1ac28e820f84c6)))) (q (q (q (w 0x1c8a058c0b10636 0x882188c7290b1a 0x147410840b18162 0x1f8c275820e86c3) (w 0x2c6058822100d6 0x15d4131824912d9 0x88412e81fd010e 0x1ac10340b18162)) (q (w 0x88413880b0840f 0x1a9c2c986b28163 0x1a9c2c786b4841f 0x1f6c1338360870f) (w 0x83a1b0c06b1072 0x15d413383370492 0xe1a107c25d03fa 0x9740fe85750492))) (q (q (w 0x2c41b0820f04c6 0x20da058c0870442 0x3084016420f8a3a 0x21c2ba820f0443) (w 0x98c1c381a104ba 0x9262ba8c20841f 0x83c41b81f91651 0x2e4453b838686c3)) (q (w 0xa1c271822b0376 0x14740c7802d03f2 0x1ac10783610a3e 0x10620ddc8370342) (w 0x8fa107c445077a 0x2494343436180d6 0x71430f868b13ea 0xe7c124869b04de))))) (q (q (q (q (w 0x21c03583610fc6 0xd8612e81bb0992 0x418084470d41 0x2f1c239852108c6) (w 0x1a7c356844500d6 0x6ec1b0896d0fc6 0x83e131828d041e 0x147c3558c210d21)) (q (w 0x21c03585750fc6 0x6ec107826304ba 0x15d446d897e8377 0x98c0dd826f12da) (w 0x6ee145825d010e 0x6ea107c4110001 0x252c35c41bb83f2 0x2b7a180c2990536))) (q (q (w 0xb6455343618aee 0x6ea1cac479055a 0x15d424241bb9086 0x1654353439f8aee) (w 0x163439543c18d5e 0x163438443c58e62 0xbb61e282ed1302 0x1ac1ab80cd0459)) (q (w 0x43c452422d8712 0x21c2ba897d12fe 0x5f4320867687ff 0xcb42f186768833) (w 0x2e605c841900be 0x1066196805f02f9 0x1a1a215cc210781 0x177c0f486770406)))) (q (q (q (w 0x1a4c34a86810486 0x6ec03586850426 0x8a101c43d04ce 0x10be21283c90772) (w 0xb7c011823d0a91 0x159c3e385210842 0x13641398267085e 0x2e45c342df8cee)) (q (w 0xb7c3268b730c7a 0x10f413381bb0392 0x97404382488173 0x10f428e802d0406) (w 0x178456c81d085bf 0x99c0dd80870aee 0x1a7a0e8c2df087a 0x21c0e880b90492))) (q (q (w 0xb4101826704ba 0xb4215843d0a3a 0x6ec04385750a3a 0x80c21e826704ba) (w 0xf0428e82208173 0x9740dd80870aea 0x746101843d04ce 0x63416784cf06c1)) (q (w 0x21c36886cd0d92 0x2e410182430376 0x2e60a3851f03a2 0x1f2c4b782cb07fd) (w 0x7460dd80b91072 0x74412e814f059d 0x62c04385251172 0x53e01680b90376))))))) (q (q (q (q (q (q (w 0x62e1a7848714d1 0x53c27582091071 0x1aba05cc1bb0172 0x52c39b87031106) (w 0x18644cd86b4829f 0x98c0c4814f0b1a 0xc6c1de828b04de 0x6ec05c83c50712)) (q (w 0xf0c067822e829f 0x7dc196841902d2 0x52c0dd80b90712 0x5b414041d1829e) (w 0x80c21d86128407 0x6ec05c83890636 0x8240f3832c8413 0x6243ed80d70636))) (q (q (w 0x74605c81bb03a2 0xcb4101843b0c31 0x53c0e8858d03ee 0x6ec05c83890636) (w 0x4ac475881e829f 0xa2c0f281bf0902 0x21c2bd826f1102 0x2e43ed80d70636)) (q (w 0x79457041d18376 0x8a101c0870af6 0x18c101828b04c6 0x109c1dc80a501d2) (w 0x5f406b81c9084a 0x74404687db029e 0x6ec05c831b047a 0x23655a87088047)))) (q (q (q (w 0x3a635a822912fd 0xf142c6808d0d5d 0x6ec05c81d10312 0x21c2ba80e9011b) (w 0x2e40e8826304ba 0x44c7814681d3 0x148435a82290e1e 0x8c1ed806b011a)) (q (w 0x2e40dd81d10636 0x2c40748b0d04aa 0x4b40b040238f7a 0x2794384408d8eca) (w 0xe7c26687370d5e 0xbb4046805d15c2 0xe4454834f103e 0x7dc619823d0386))) (q (q (w 0x21c2bd87bd14be 0xcb40f38189078a 0x53c0be80d70046 0x2e40dd87db0636) (w 0x1abc2c686b48047 0xa7c49f80228073 0x147c18840878536 0xe241028991031a)) (q (w 0xc4a058c147045a 0x2c401c80230356 0xe603585210002 0x136433b84ab091d) (w 0x147c043851d11fa 0x22a01cc0390046 0x23f43c98967094e 0x22e3f184eb0a3e))))) (q (q (q (q (w 0xe4045854113e1 0x1b4201cc0870046 0x1b5c05685910ce2 0x29b4016408788fa) (w 0x7e4138866c8117 0x1ac11f87bc815b 0x315414640398072 0x2e6405831a8163)) (q (w 0x1ac20882d70001 0x96c42080631172 0xc6c12687c5111a 0x105c01180870072) (w 0x70413b851681af 0x8c18d80d70172 0x1e9c4b989c08173 0xe42518a050f8e))) (q (q (w 0x35e01180b9010e 0x21c05c8a170071 0x46414540e98046 0x2a4c53688db005a) (w 0x7e4272832f069a 0x8c103808701d2 0x35c05c8a5712da 0x21e05c8023094e)) (q (w 0x281406bc47916f9 0x21e01c80b9010e 0x1400e88450205 0x213c04982e1006e) (w 0x2d2c1de84250852 0xe4043823d0792 0xe60fd89b0803b 0x1d72043c1f914c1)))) (q (q (q (w 0x7e40118287036e 0x21c23185770f86 0x7e4593818f031a 0xcdc0d08023094e) (w 0x15dc3e14093803a 0xe1c47b802c8173 0x8ac05c88510a3a 0x118c0c7818d0126)) (q (w 0x7e42538087164e 0x7401183370342 0xb42aa8322810f 0x84c15085070a1e) (w 0xf0403580010046 0x743ed85210596 0x33c4c84087810e 0x2b441b4093840a))) (q (q (w 0x7404388390046 0x8e1188b96803b 0x209a043c1ff118d 0xb2056c57b003a) (w 0x71414540b989f2 0x1b4056831b03e6 0x2b0a074c57b003a 0x3a40db8b7d0a02)) (q (w 0x2b418d81f30516 0x2b62bd801d00da 0x74036806b1279 0x1b40f580ad0af6) (w 0x6dc00ec57b003a 0x2b4586801c815b 0x2b60db8b0c803b 0x122206dc01d01b5)))))) (q (q (q (q (q (w 0x153c38640e9803a 0x12dc4c541038e7a 0x744c5414f803a 0x4c600e813082fb) (w 0x2a820c4c9f700d9 0x2fdc1e9418f803a 0xbd435a41a18296 0x7c41de41ab8142)) (q (w 0x706208877a8377 0x1a1c350899b0c49 0x29c20e1c6430c0e 0x18ba0dec1bf037a) (w 0x741c541d191c6 0x7be0f789d68407 0x29da103c01d0a61 0x9f406d42098a4e))) (q (q (w 0x886416802c8427 0x1bb2114c01d12c5 0x101c346422d8a9e 0x1e3a117c6870d2a) (w 0x742184231803a 0x926294802c8487 0xdda12ac7810059 0x7420e425b89d6)) (q (w 0x9f600e841a84ef 0x14ea140c01d0a71 0x7429b42a1803a 0xb7e00e856085af) (w 0x842176c01d1245 0x13ac47e421189d6 0xc4600e89fa85eb 0x14d2189c01d12b5)))) (q (q (q (w 0x74555431b89d6 0xcb627588048647 0xb2197c01d12c9 0x13ac55b420d841a) (w 0xdde5d6802c86c3 0x269a1c3c01d0e91 0x743e94389803a 0xe7e21a802c8717)) (q (w 0xae21dec5c70059 0x13ac28b42b9803a 0x37600e80dc8783 0x7b21e1c4eb0e99) (w 0x9d401641ed803a 0xe3e00e838e84eb 0x29da1c9c4eb0725 0x13ac1cd43c589d6))) (q (q (w 0xffe00e88b08737 0x1052207c01d081d 0x743a94411803a 0xeae00e83aa882b) (w 0x30a1c6c4eb0719 0x222a061c01d09d6 0x13ac07e441989d6 0x106e00e846881fb)) (q (w 0x214a1c2c01d0709 0x13ac33c441d803a 0x13ac1344421803a 0x10ae2758a1484d3) (w 0x1d52016c1810059 0x745484181803a 0x7600e868e885f 0x64a218c4eb08b9))))) (q (q (q (q (w 0x21e413e419389d6 0x10f6332871a886b 0x2282223c8c30151 0x1cfc06d41a5834a) (w 0x1146332869a889f 0x248441d858901b5 0x58403a808104a6 0x295c223806b062a)) (q (w 0x12f407441a5834a 0x1ac58683c481d3 0x3a43da826704a7 0x219422385d51046) (w 0x49418a812714e6 0x36a0d2c135034a 0x14ac27d4447897a 0xb5e28482d688a7))) (q (q (w 0xc03a81b11379 0x6c619582ec80eb 0x115e35084bd0d59 0x93a22ec77d0e01) (w 0x12fc0364467822e 0x12cc34a44698b0a 0xc642e5446f8d26 0x1a9c2d386a088e7)) (q (w 0x5ac32644778d5e 0xf406d44798c5e 0x36a242c4970903 0xcb409a448990e6) (w 0xf4189432d874a 0x7d2245c4970d16 0xf8c13e415982b2 0xcce1998276891b)))) (q (q (q (w 0x36a1f4c3e908b1 0x5d43464493892e 0x1a1453a87c70c3e 0x187c1398a5e8937) (w 0x12ae0bc81750bbe 0xb2c256cc3b01b5 0x5cc2ef865b007a 0x12ac34683f30c3e)) (q (w 0x126e24b85ff0936 0x60c255c1070d21 0xa2c331869903ca 0x9c43fa83131696) (w 0x267434a832b096e 0xfbc3ff8a050d16 0x177c0bb868d0f8e 0x157c24b86850676))) (q (q (w 0x12e449944af8936 0x1a6442186630d2a 0x144c11e87f51876 0x125c0b8863b1372) (w 0x187c1f9868d0936 0x2a1c2ef449b895e 0x12bc30f849b099b 0x30c406d449b8f9a)) (q (w 0x125c4b3803d095f 0x5f434d44cf8936 0x136e24b849b09b3 0x1c427288cd0cc5) (w 0x297c04d81c500de 0x136c02cc1f700b2 0x177c0b5863b0d16 0x187c267868d02ee)))))))) (q (q (q (q (q (q (w 0x137e101869489b7 0x136c1a280170d0e 0x5dc2ef868b0a9e 0x1a1415784cf0d1a) (w 0x187c24d869b092e 0x12e44728686802f 0x1e643314345896e 0xd1434a89d906a2)) (q (w 0x7dc14581b701b6 0x1a6c345854f092e 0x288411744cf8936 0x27c0e280f909ca) (w 0x153c24b828d0516 0x133c24d869b0d16 0x27e3428c0f03ee 0x125c117c17d0d15))) (q (q (w 0xf424d84cf8d36 0x5d4346842509b7 0x27e30f809f0bfe 0x5dc2ff8bff0d19) (w 0x1a1404f85df02e6 0x177a00bc0170c3e 0x5a42ff868d181e 0x5c31d816702d6)) (q (w 0xff200bc61f0d0a 0x137a04fc0170936 0x125c4ce83fd86be 0x1a6c342868b0a9e) (w 0x36a26fc6870936 0x153c26f830300b2 0x1a6c24b868b13c6 0x16604f80170936)))) (q (q (q (w 0x122c09a814712d1 0x16602c809f12ce 0x10042a783fd122d 0x126c34d84970d16) (w 0x1a1c02c809f002e 0x16604f849b13c6 0xb8401b80910ed1 0xf2411e8429109e)) (q (w 0x1a44189839e8793 0x198c0c184b901ca 0x7940fc81eb0d2a 0x41a1fec49b092e) (w 0x3941a2876d0626 0x126c24b869506c6 0x49c34080490212 0xe7c52240e58d16))) (q (q (w 0x131407483130d26 0x198c07287930d0e 0x1d0418183fd03be 0x1a6424b86850656) (w 0x1dac08483c90f2a 0x1a0402580490d36 0x2abc2b5868b024e 0x177c0b985ff02c6)) (q (w 0x126c04f816100b2 0x1a4a072c61f002e 0x103c07486910116 0x564184848b0d0e) (w 0x1dac072899d0852 0x125c342816302c2 0x5cc2ff849b0d36 0x5c04f80590bbe))))) (q (q (q (q (w 0xf4117408b8c3e 0x126c34d84970852 0x63c34340e5813e 0x34406a80770f46) (w 0x153c5878b5b155e 0x24424d869b092e 0x1a1407287410116 0x1642ef81730bfe)) (q (w 0x1a2c30f8017013e 0x1a540a7868a802f 0xd3c1af80598d0e 0x177c24d869b092e) (w 0x187c04f842902d2 0x153c24080170c76 0x125c24d869b0d16 0x522045ca87002f))) (q (q (w 0x24600b826f020a 0xd1c345814f0d0d 0x1a4444f8106813f 0x2fdc33181e90306) (w 0x12dc170878d0d32 0x125c34a836506c6 0x177c00b849b0d36 0x244181832b0116)) (q (w 0x35600b89ab0d0e 0xda2072c9ab002d 0x394181849b07f2 0x5c34280d515d2) (w 0x267206ac0910116 0x1fe43f640e587e2 0x2552082c7df093e 0x18ec08e8031007e)))) (q (q (q (w 0x354072868d02e2 0x177c34280170122 0x4d41e5414f8116 0x4045ad823d0916) (w 0x58c00d83f901fe 0x2f4c0a78aaf0fda 0x39434681710c76 0x126c342809101aa)) (q (w 0x24604585df002e 0x1a642128a7b0d19 0x125c144823d01f6 0x1fb44628663098a) (w 0x4e409b8687017a 0x126c34d815f0122 0x35600b8aaf0d16 0x1094346898d0d15))) (q (q (w 0x3cc07b80f5109e 0x47433184c502be 0x1a6c24b80d51532 0x1a1c04880170936) (w 0x13c08b89de81ab 0x9642a780890d02 0x4e4586868b17ee 0x10941ed813f027a)) (q (w 0x1a34048849b0d36 0x5c06a863b02e2 0x12aa027c08b0bbe 0x122c1dd800110d2) (w 0x23c34a8201009e 0x35431d81710d1a 0x1a1400b808b0bbe 0x1744017404f8d0e)))))) (q (q (q (q (q (w 0x2fdc331808903d2 0xa2416a82e101ea 0x1094214813f1526 0x1a5425b8201092e) (w 0x18ec0b8868d011e 0x177c343868501aa 0x2f402787ed0116 0x294a017c0170122)) (q (w 0x5c048802f01f6 0x3043428a0a805f 0x39401780170122 0x24406086850256) (w 0x18ea027c02f002e 0x13c3468171020a 0x177c04880bd005e 0x249a017c0170116))) (q (q (w 0x153c242404f8d0a 0x10a404f8a928113 0x1a6c24b8685084a 0x22e26d80170936) (w 0x5c342845f0849 0x24404586948123 0x22fc249408b89b6 0x5c0bc84cc8123)) (q (w 0xbc2ff808b0d1a 0x125c51e84ae802f 0xb745e18741007a 0x2fbc51681e717e2) (w 0x2dc34d402f8d0a 0x22e3408695007a 0xbc04582730059 0x2fbc245835f163e)))) (q (q (q (w 0x22434d402f8d0a 0xbc213868b07e6 0x1a6a017c68517de 0x1a0406d854f0596) (w 0x226186804d0716 0x1a2a045c30d0461 0x2d5c21240898112 0xfc41a3892c813f)) (q (w 0x2baa04fc09f1526 0x109205bc03d0d0a 0x22604480b7007a 0x122c15781350799) (w 0xcac48f820e816f 0x1a144b88427016e 0x2de34880890d0e 0x114434d854f081d))) (q (q (w 0x1a4405b868b07e6 0x224343848b020e 0x198c070863a816f 0x1a1c05b806300c2) (w 0x18601785df0112 0xfb44af834700b1 0x1094214869b1526 0x16624b86850fce)) (q (w 0xc1c537811f0959 0x26541e383f1009e 0x1a1402c803d00c2 0x1660a3804f892e) (w 0x1a5434884550cc5 0x23bc28f80e10ec2 0x122c21283ed0496 0xbc2ef804f00b2))))) (q (q (q (q (w 0x12d4210404f8d0a 0x1a4424b869500b3 0x1e4c207868680c3 0x125c3488061071a) (w 0x125c21040618916 0x1862958060816f 0x23c03081ff1359 0x177c24b80170d0a)) (q (w 0x1a1c25b8695005e 0x186027863b016e 0x184245868515d9 0x22040528aec80c3) (w 0x9ec0178200814b 0x1a04027863b002e 0x15c205ec68b0112 0x13641368543060a))) (q (q (w 0x125c212803d132a 0x2f605e86850d16 0x1a1a060c685011d 0x30434a80890406) (w 0x2f41f9869b0a9e 0x27ca05ec68b092e 0x5c0448201026a 0xbc02784970c76)) (q (w 0x1452017c0bd00c2 0x36a027c4ed07c6 0x21dc06d40bd8f66 0x3565a082068183) (w 0x19b2072c03716b5 0x342ee40f383e6 0x1edc0b888fa81ef 0x126c13f80da81f7)))) (q (q (q (w 0x210c42a890500d6 0x232c13a8652820b 0x126c13f82cb1712 0x193c5a3864b00d6) (w 0x10bc5fb8638826f 0x193c0828137071a 0x1ac24d827f1086 0x18a42028620820b)) (q (w 0x4dc0b381ce826f 0x8c2ed865b074e 0x841e9806b0936 0x181209bc14b0596) (w 0x4dc28c87c702ce 0x4de0a583d307b6 0x59c3118b1f1259 0xfac1f78137010a))) (q (q (w 0x4de0a585db07a6 0x210c0b7842f0e29 0x9cc46e806d071a 0x4dc1f9806b0a36) (w 0x10bc30941398296 0x1b41c688430272 0x1ac28d827311ba 0x4de0a5813707e6)) (q (w 0x4e60358b7f0841 0x2a7409ec22714e5 0x184430382c11012 0x12cc25b860f00da) (w 0x184c09c84b50972 0xac4421806b16fe 0x257209cc5fb0c0a 0x4fe0358273066e)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(9,132506923425997),(11,12214255649),(12,1139543212648169648),(14,1080990366084055102),(16,14362001441),(17,1013393482733314071),(18,8671005645374336925871),(22,1139527816330846322),(23,123707273224246),(24,87421711663243),(25,75264524660117768198791362),(28,132506990534801),(29,1139543212648317134),(30,119309226336310),(35,72846525437937515333279914),(38,639039),(39,8634004053788665323613),(40,56825380293652824942854283),(41,1062978719843836079),(42,86321998758027),(43,96768768565387),(44,63229502742590),(48,1013409982253522998),(52,355810211166109718),(53,183),(54,11677450286),(58,8671005642625087955083),(63,4612231017206433161243),(66,123709487775768),(67,529893348768790960947879149655),(68,1013423727826935862),(69,13892534382),(70,837756952335466634),(71,1085491218274820249),(72,1135009372893462582),(73,4243142982560062423071),(75,114358941237384),(76,8744693536427575722120),(79,1013428127551471773),(80,516155),(82,1121520016166502557),(84,13020651695),(85,129207784521837),(86,171),(88,792696760295677974),(90,64383048328715367900954771),(91,100063276548150),(92,16443531378),(94,8634085146070486876222),(95,563016481593065532),(96,8634085128478300831806),(97,128650578870334),(98,12416393279),(101,8006404891980710797337),(106,6862846396840845099067),(107,136355616964808),(109,8188182590),(110,37783212025555049519997010),(112,100067303481398),(114,66801010747487710352638086),(116,68727664894031),(121,1139543212648005807),(123,7933018772341022417032),(125,67705232996282978609143839),(126,76473229073769164979773555),(129,138555109105784),(130,1139497577679691806),(131,1892466),(134,837756402578743323),(140,851243555451494426),(148,102265185861787),(149,1013426478418354370),(151,102265185853575),(152,309521886154502435021900972058),(153,7932816110357723619352),(154,1761394),(155,9335047880385283498015),(156,76472380428930442735108120),(158,71032915230462858631463050),(159,139104395436184),(161,120956816408724),(163,2039922),(168,279240771163602966),(169,4888645093211510583189242364878991),(170,279240771163570190),(171,279240221072211982),(174,716158662683549838),(190,68726859456574),(191,11289920815357093109778),(192,67077793439806),(195,9298167937122211668057),(196,8670811985640677687342),(197,123708950847630),(199,67075511402543),(200,10847144907794660253702),(201,76473450479741744430202995),(207,117269494288329120636485649),(208,1008902533999239199),(209,833213763510747167),(210,118210050777247),(213,16912957503),(214,67707778701016043375304728),(216,114905475416096),(220,788213507405496454),(221,136900942962833),(222,990908478133608600),(224,76170812691986132691968014),(225,62266542718690826520821838),(232,579403091104753956401936293947),(233,4169243410226689130510),(236,846760302561058840),(241,70730646882074903283318943),(246,1053944574768504879),(247,132506923163814),(250,995414828620832910),(255,963870386419859479),(259,8188182587),(260,968377286528516266),(261,6862873421734660751393),(262,846779544618819698),(264,102266796662899),(265,67077591719983),(269,68727060914238),(272,1062978720179241074),(273,10603716638),(274,4501523517975896342554),(275,1058472919918043271),(276,7718420539),(278,1135020364050161742),(281,102816284008587),(283,1859799),(284,128658296397914),(285,1040445325121503367),(289,1035941172180664367),(292,1499250),(293,9187564039927443767453),(294,1139534413803233425),(295,549471593488007194),(296,8855274888140710928435),(297,12617998451),(298,7158178972145177116786),(299,15705309280),(301,116562393710707),(303,1085495068646301872),(308,8302030238648714027038),(309,544983388365709337),(315,53332220182560),(316,96217938968721),(317,409860003831472142),(318,53332488683552),(319,10603716663),(320,66528238829624),(336,66527433523256),(337,14794739153262386675778),(346,102265051635847),(348,623996740801408964639542927392),(349,15772180650),(350,436896998114123801),(351,131957099716687),(353,70730646787499302584705038),(354,6862891391048831197206),(357,2072763),(358,1139537164663234671),(359,463901001410535466),(360,8855148809893817745441),(363,563016481593163832),(367,563017031416119388),(371,8597178146578054185105),(373,72845455409661261185933454),(374,53332488618016),(375,1121528813870252208),(376,136351657099416),(377,9150593953747551846433),(378,15436898419),(380,121509860958346),(381,851247403742085146),(382,932341340804620427),(383,8892344074953620176926),(384,132506252238926),(391,16980074648),(392,544999332425162777),(393,63229301317694),(394,118209245339783),(395,644075225155715142),(396,118208171483271),(397,626472621950201667229092167795),(401,436899747497443360),(402,1013423729169129617),(406,8154433776309922652310),(407,60479246917679),(409,436897547668422673),(411,16980582641),(412,71335294376443485124878506),(413,2072721),(414,5030607101830246737927361733836847),(417,8486511163792654278743),(420,68727060521007),(421,954878033860771985),(426,131957100691567),(427,8855256894083166822423),(430,16913350779),(432,9298239943588489093232),(435,138549069307934),(437,1080966172666748955),(438,1080987069696835665),(439,8892375600152152965314),(442,74959156763271189135605788),(443,837732206746263575),(444,12483543103),(446,959382729375531144),(448,123157785567328),(449,1753174),(450,9298212981920081854526),(451,7181131823),(452,8389509179),(453,7382720571),(454,1007731),(455,4178636935572246337873877267636246),(457,9298276019114752237646),(458,74962293200720958181728450),(459,48384350765126),(460,48384350765078),(461,1139547057717428339),(462,4169428061659701960721),(463,1058472919582457970),(464,119311441322126),(469,9297843613625127403552),(473,1139543211977138370),(474,977399330331181209),(478,927828392308236318),(480,139104865837171),(481,837756400364838942),(482,846779546498056307),(487,1121520016233693378),(489,8264852999535111446559),(490,76171182126842490523484222),(491,129207046324394),(492,549489187821797402),(498,100615985537171),(500,4612231017210728374301),(508,138553499295945),(509,1085491219214647472),(511,436896997979717657),(513,4243188036150737166358),(514,4243165518152532975647),(515,549501283456376894),(516,309521584070648515997811302488),(517,62871780089971773629202519),(518,1008893188151312417),(519,67077122154558),(520,544988887400505376),(521,3210012709596625575950),(522,60479246942267),(524,15704481907),(525,1135030263882825824),(526,8892267489015641309240),(527,508960090112655377),(528,7718420542),(533,107214866964595),(534,1013430876330541209),(535,67077793103919),(536,581894387828566615445524963443),(537,1013431425616298014),(538,9298167905234562252832),(539,1058470171138973835),(540,4501523518525920698394),(541,2039961),(542,138553498271807),(543,12215238719),(544,544999333096251417),(545,14905523218638552064018),(547,67077390590014),(548,1135043453593067613),(549,680106771759169623),(551,1080990368231538750),(553,128657290543215),(554,4169428079254035619857),(555,1053955574985515066),(556,4612231017210392829981),(558,1117015858930720855),(563,4501415413990170116127),(564,11677851755),(565,563012083009585200),(566,1080992565912526906),(567,1080992565644091446),(568,72846451641941928290361510),(569,67707778714529591104512096),(570,1117020816129401039),(571,72543814246066556087255072),(572,8633787881006215995425),(573,1117015867252736089),(575,9335169523761423220924),(577,8855401009271242760281),(579,1013431426153570446),(580,1080992565107310654),(581,119309226369078),(582,436899197539844125),(583,1062978719844016334),(589,139100435169313),(590,4612235521361185693788),(592,1053965465556934752),(596,1008893188419747873),(600,132505111470256),(611,117572168528153037779877934),(613,4243165518152532975645),(615,138550679814198),(616,2914864803867382726673),(617,711652313672663073),(618,69518990574998207399870495),(619,3357573164031870754841),(630,128656685785178),(632,64985629549024475609833505),(634,4280162600086766542898),(637,128658297176175),(638,12617998490),(639,995409880751382726),(640,1049465718582927530),(641,102266796621887),(645,5839020054),(646,1058442130840871051),(648,1040445325188653191),(663,1135030263882932320),(670,977328953398583327),(674,355810211233259542),(675,1040428282691068039),(680,138551552852091),(681,126456052449455),(682,4280162589091381600311),(689,1080990366889271354),(690,96217938903175),(693,138553297805468),(694,9335065932722649645114),(695,129207784399023),(697,102264246067216),(700,126457662529626),(703,8486511180284925698087),(705,1117025214175879373),(707,71032878246906568029356166),(708,131957100494959),(715,14351864145614343323654),(716,8486466158039661658246),(717,14942159955973048975366),(718,8634008580482332352650),(719,8006404891980710993951),(722,3318037),(723,508960090113040416),(724,124804368777350),(725,96217939001483),(727,3186995),(728,711654512695975969),(729,80273610948675),(730,265729972281491478),(731,711649014735487006),(732,1035908187906162790),(733,8486466158589753508040),(734,1532080),(735,8634044558696581373977),(738,4169459582458443063313),(740,132506923434160),(742,1080944184179867760),(743,702641815480746012),(745,1116972981198831736),(746,1053922586415644778),(747,126456320450662),(749,711654513233231905),(755,72846082657524706488975554),(772,16175079631),(782,8523404686030570987578),(787,11745321099),(811,74962034905761082764812440),(812,3210089283435748392991),(813,123709555286161),(814,126457662529583),(820,118211392823431),(821,932341339932188702),(822,1139543212648005808),(823,1139544861244358813),(825,102815008792726),(826,1139537162649354351),(830,8486466127797655748697),(836,62569253788949747051257990),(878,8486511167094544711713),(888,8855446079355061403737),(889,1135033562417815654),(894,9298194941127722131495),(895,1135030262003638302),(927,131956832059503),(928,121510599205058),(929,72543814313632103021019278),(930,131956831797359),(933,8264979067335235330075),(935,10671538315),(936,1035930175721955355),(940,119311240405195),(941,13960241230),(943,1058448728514674830),(945,1080949679992873053),(947,139104865198232),(950,8671005660219421343883),(951,15704998011),(952,247715023680618510),(954,1135035763991208032),(955,927843788423544859),(956,1139543211977072834),(959,7637848342013284106256),(961,70728027219216661935603818),(962,968376734893449369),(964,128656685785135),(965,103914385932346),(969,132506252411087),(970,118208171548814),(971,118208171557017),(973,113811198828698),(974,963850593868234838),(975,1080977166776877137),(976,9150666047630171045977),(978,851267201528725534),(979,1139543211977146562),(980,7896026206101245640838),(981,12549873719),(982,16912957563),(983,80273610948698),(984,72846488503903778604712080),(986,1134987379708313724),(987,1008886590141939808),(988,837749804301860922),(989,698125016411553834),(990,184),(991,1139534415280070850),(992,1040449725382910154),(994,1139534414675984537),(995,1139534415615557826),(996,237),(997,16980385949),(998,2072796),(1000,7969961800084342595720),(1003,9187491980133443059869),(1004,579403090403642558215566393375),(1006,9298275992726473170974),(1007,113810125037703),(1008,129204361502862),(1010,7600878300365559554063),(1012,129207784169611),(1013,16174743697),(1014,819735405792378934),(1015,13893132430),(1016,1139534415279964305),(1017,1540271),(1018,2072751),(1019,9150593984536427307062),(1021,113812004135051),(1022,68009715179167800368267318),(1024,7600896253739697168406),(1025,932341891634380959),(1027,1507473),(1028,113811198828691),(1030,8855279415932480438384),(1032,1080977170870689822),(1033,87421510426771),(1034,102815008759955),(1035,1058472368484516015),(1036,9150593984536695742522),(1037,139100771729562),(1038,8634085150470546735193),(1040,837769589873172507),(1044,1531967),(1047,9150638961153368858711),(1048,68010231755555856700014646),(1050,1053965470590263392),(1054,123153624596526),(1055,1013423729370587295),(1057,2072817),(1059,1035945575462789254),(1060,8301989710653403234502),(1061,131956831969391),(1062,123708951339206),(1066,1080992564033478686),(1068,1035941174596984862),(1069,1053955573106466846),(1071,8855364983771751915550),(1073,14832328853),(1074,927821796849270862),(1077,1117025214578606256),(1078,131953677680751),(1079,14361845782),(1081,131957100232815),(1082,1062978718568669323),(1083,1053965469784858720),(1084,138553498763357),(1085,1080987070167130256),(1086,9150598488137800417432),(1090,15772434620),(1092,517946946456313882),(1097,517946946456272922),(1098,8486434619096562917510),(1099,6862891389399563755542),(1100,118761685803158),(1101,1035927975893524519),(1103,563016481593212990),(1105,463901001410535438),(1107,9150548933144977547322),(1109,752161617823416390),(1113,16711704662),(1114,7651246166),(1118,16712024187),(1120,1085491219147538608),(1121,129205704024239),(1122,96217938993287),(1123,517963990832963606),(1124,114363102060679),(1125,549505682576826430),(1126,131955220668463),(1127,4464503913093844484121),(1129,11745411214),(1131,1139543212648317098),(1134,8264988117969696653345),(1135,86871888060443),(1136,1085484072456282306),(1137,4612231017210325721117),(1139,128655343706179),(1140,113810125013127),(1142,1441963),(1145,2072760),(1146,15705071739),(1148,4501523521823851372599),(1151,9335065932723790733506),(1152,121510599155912),(1155,1080949679992332315),(1156,252231819058208793),(1157,544965794837291033),(1158,7933045819780329840787),(1159,517946396499173398),(1161,12685009038),(1162,8486322025257252348046),(1163,15101239504),(1164,1433742),(1166,9150670557827942711496),(1167,1013429227600052418),(1168,118210050646163),(1172,8892267496166158172305),(1173,4612235524110098907218),(1174,1013428127618662594),(1175,9297807599122430304287),(1178,1117021364273741935),(1179,6862891391048831197198),(1183,15772434634),(1184,1058442130840731787),(1185,1135035762783256687),(1186,8486430115490425069607),(1187,436899197137412125),(1188,932356186829086879),(1189,1085491219147604166),(1190,127008626122806),(1191,265729972281516054),(1193,62871522033746114272919691),(1196,995412079573180603),(1200,87421510361227),(1205,414381199000559645),(1210,8671005660219488985293),(1211,544988887064903712),(1212,86869069840414),(1217,12483674158),(1218,131953878589552),(1219,3210012709596625584153),(1220,123709823754385),(1223,4243165518152532975642),(1225,414381198463688735),(1226,1013429226861772953),(1228,963870381855465495),(1230,1013424279059447961),(1231,460561451427201758267407843357),(1232,436897548205604886),(1233,114363102093451),(1236,2914833287466285522969),(1237,1974429),(1239,562999985160208413),(1240,1085497266461343889),(1241,391843406298734618),(1242,1135020362305347662),(1243,463901001544753174),(1244,16980050077),(1245,8855364983772758269967),(1246,8486322025257252274310),(1247,111611101716619),(1249,4501442453732627988506),(1250,1507503),(1251,1135009369000501275),(1252,1117019165250486383),(1253,4243021385370123362333),(1255,1761403),(1256,544997684231815238),(1258,8892019777293851410572),(1261,102815746990234),(1264,102816082509966),(1267,563003285842886688),(1268,508960090381475872),(1270,16174669881),(1271,109407313256470),(1275,1058448728716075162),(1276,1053956675907190982),(1280,8892204438073652748433),(1282,132506252288153),(1283,1035927981665935530),(1288,8855473063568490938479),(1292,100615985512595),(1293,1085496717980852429),(1294,138548934877277),(1295,594278926414552331282430550159),(1296,113810125013137),(1299,4612231007314721300512),(1300,1441949),(1301,2039931),(1302,1013428126678753425),(1303,132506722107567),(1305,463924642386993199),(1306,12483256440),(1307,391843406298734606),(1308,132506252443855),(1311,9298167906338033598497),(1312,1085491220020125890),(1314,1117025214511497392),(1316,96218408689806),(1317,16644538520),(1318,594273482669042598636180127761),(1319,2287535890473804767246),(1320,113813011087375),(1322,113810125070475),(1323,1974459),(1324,1058470171071824010),(1325,1058459725174530187),(1326,113810125045905),(1327,1540241),(1329,1139543212648308937),(1330,914326942295179403),(1332,123709823770769),(1333,4612203982416274448413),(1337,7637740263871517638790),(1338,1139532215182966941),(1342,16174776465),(1344,76473450479742294186164418),(1345,8302030247998388715677),(1346,544988887064920134),(1347,1286289),(1348,1121528813467697346),(1350,8486479672687237652682),(1353,1013431425616593053),(1354,1058460275534569670),(1355,9335137998014409965762),(1356,96217939026059),(1358,113812742332555),(1359,3357699267022003896351),(1364,16174940305),(1366,138548666654744),(1372,118207969804316),(1375,102816686669981),(1376,36876296263881447094837295),(1378,67707778714526292569571424),(1382,4612231017210728341529),(1383,113812541137055),(1385,118208171458695),(1386,128658296397871),(1387,1008908581582118970),(1388,8855274904080005603375),(1389,129758144512187),(1393,87421443252359),(1394,963870386017198219),(1398,1013428677307285661),(1401,1040445877024710791),(1403,529893348326006063225467297806),(1404,8486322025807343861919),(1405,10537017455),(1407,118208171581587),(1410,91819892392071),(1414,1540267),(1415,1135030815652741276),(1416,138553566240924),(1418,16980074672),(1420,977344347165614102),(1423,1013426478418247825),(1424,96768768532615),(1429,1139544862318485692),(1430,4464630033127280664598),(1433,8264983604474263158880),(1434,716155913367543942),(1435,1135009371282956318),(1438,62265546463902608049389646),(1440,837749804301860987),(1441,563016481660272696),(1443,127004197142558),(1448,136901748301977),(1449,109411071762566),(1452,562982392370028573),(1455,132506923163790),(1462,8634112134683976319087),(1466,1035951073422860384),(1469,138554572234864),(1470,1974504),(1471,100065759191064),(1476,102265185591326),(1478,1085495068377850032),(1482,1117025214511497391),(1486,47153494062834282639663137),(1487,702645114417979425),(1489,113811198886023),(1493,132506722099345),(1495,1139543212648317117),(1497,36573806464468972835561497),(1499,355810761995763743),(1500,1035941176476033082),(1503,12617900177),(1506,1053968767246000158),(1512,995407124186488863),(1513,87421711753363),(1514,1135035756072149085),(1515,96217939001489),(1516,3579078225698190778397),(1519,87421711687819),(1520,1121528813869990059),(1523,770182610516664346),(1524,6862891410292029530143),(1525,123709555335313),(1527,1013428676434567313),(1528,1013416579323601041),(1531,1433757),(1532,752184154858643506),(1536,1053910490579599466),(1537,1053944577990287390),(1539,9335065929424584671426),(1540,8302025743848804311234),(1543,1013430875457790097),(1546,113262180917326),(1554,4612203964823819771933),(1556,138548129783824),(1560,138550679920694),(1561,1532049),(1564,102264782938136),(1565,102266796204086),(1566,711654513232846881),(1572,7600761203479598972961),(1573,9297843639464321851425),(1574,8855139800492855271457),(1578,833229156942012438),(1579,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53e38486f1118d 0x243c0acc20b0d4d 0x1b45df82890456 0x9cc2c2814f0972) (w 0x1ac24d80cd0596 0x2efc0ac414f8042 0x36c03580a1087e 0x9cc165813f029e)) (q (w 0xfd41fb8139071a 0x1eda09cc13707e6 0x4fe569816309e2 0x4e413985211495) (w 0x53e06f8ac48273 0x60e4668a810f11 0xc4a0e7c06f012d 0x10fc03889830306))) (q (q (w 0xb940e780970596 0x1f1c3f88b1f05c6 0x36a0f3c3eb00d6 0x4b2100c38d087e) (w 0x2c1008bd7034a 0x132c2b64201801a 0x80e1ed80210596 0xb32100c06b0401)) (q (w 0x188c10182010a56 0x79e09c81e7054a 0x260c03881830841 0x73c04b82cb087e) (w 0x1fc458f82e305ca 0x1ac0f386c10f8e 0x5cc305409787d6 0x17820c1c5e90c52)))) (q (q (q (w 0x5cc01082cb0996 0x79e05088ca839f 0x17b42fa839b0bc2 0xecc29585210be2) (w 0xf6c0b985e3039e 0x4e40c1838d00d6 0xe6c0f38620839f 0x1484318862d0c6a)) (q (w 0xe3403583b30a56 0x79e0e781390c46 0x243c11a851f0c69 0x188405080db059a) (w 0x79c01082cb019a 0xe34035849b039e 0x18020e7c139012e 0x84165837112d6))) (q (q (w 0x60c0e780850bf2 0x25e09c83db012e 0x24b401082cb133d 0x191c2ed861b06b6) (w 0xfbc04b82690c82 0x25e09c813707b6 0x36a09bcc3d0c91 0x73e0358b7f03b2)) (q (w 0x17ac30681730c55 0x4e404b833b173e 0x18840bb85e0812f 0xf0443980c28273) (w 0x8f406288430fea 0x1c02062c09711e6 0x10ba0ecc62902d6 0x12dc35741e78aae))))) (q (q (q (q (w 0x80e21e83d48403 0x82e3768a270dd5 0x1a52107c5090621 0x251c318422f896e) (w 0x151c0dc42318d5e 0x9b6224871884b3 0x96213ac06b0789 0x222212cc1f100de)) (q (w 0xe1c03642b1822e 0xb56132828a8583 0x130c56a82f70b71 0xb8e250871085bb) (w 0x1c120c3c1870e79 0x36a172c709096a 0x226c2e242f78f5a 0x16da181c5e90e12))) (q (q (w 0x3d4144430781f6 0xdfc09543098282 0xa7614e842d0852 0x1c021a2c42f0c9d) (w 0x99427e435b8756 0x14ac0d389bc86c7 0x1e603c800300d6 0x10c01f826f0611)) (q (w 0x3ac07383a30652 0x4d201fc06b0006 0x1b416e81a78842 0xfc186804d00f2) (w 0x1ac00180eb0a56 0x15407a87bc807f 0x156035800301ce 0x1540918379034d)))) (q (q (q (w 0xe035800301d6 0x233403681eb03bd 0x12409183790006 0x26ac01f80550086) (w 0xfe0fc84b08007 0x2f202acbd50645 0x284362803f11c2 0x7cc060403f855e)) (q (w 0x1e635380a1106a 0x2f605082c10e25 0x204037803f0f61 0x2f41458913038a) (w 0xfe03c88350d4e 0x1e60358be10331 0x1a9c050883501b5 0x1c4c01f87150966))) (q (q (w 0x13410d871a817b 0x3063898715061a 0xfa05ec2cb0179 0x2f4060803f94ae) (w 0x30401f82028183 0x272c353403f817a 0x1fd43ba80da817b 0x1ac346803f04fe)) (q (w 0x30638987150966 0x1c0443c813101b5 0x1c4c5fb862b0216 0x1924035868d04fe) (w 0x157c353825d007e 0x295c41a81c9107a 0xfe06081f30516 0x1b4060c4c312f1)))))) (q (q (q (q (q (w 0x156435f40e78446 0x3d6067886e81d7 0xa5c495410b8d76 0xb2c36c8123852a) (w 0x69e23e81070832 0x69e0d3851f0da9 0xa4c4c184691581 0x1a7423e88e7052e)) (q (w 0x1b5454286c28407 0x7841758079069a 0xa5414880811006 0x33c285407983e6) (w 0x1e610b80790c7e 0x144403c852b0d75 0x111c35b407983e6 0x239c050820300f2))) (q (q (w 0x1e623e81a70d3a 0x11f40d3c8e701b5 0x42c31f4203897a 0x48e2a581228437) (w 0xa5414b838d11f1 0xea40c986c28447 0xa541488397051e 0x14ac35d851f0daa)) (q (w 0x1e603c86cb020e 0x1b5403c81230db1 0x1b0a03cc1070a3e 0x180c1a683ad1342) (w 0x16cc06387df1192 0x204148880902c6 0x85c03a81470daa 0x3d431f412380f2)))) (q (q (q (w 0x58a07ac6bb0246 0xa442608293062e 0x42c31f886f018e 0x1e436380f50d6e) (w 0x42e11180f5826a 0xbd40298047145d 0x1a740d7807901ea 0x1a72023c2170216)) (q (w 0x1374012410b8446 0x11c08582f500a6 0x9603c821701ea 0xa440128a330ccd) (w 0x9603c86c7052e 0x295c34e80a10405 0x69a023c0250d96 0x12ec023804d14ae))) (q (q (w 0x1e436380250d96 0x11e4e886d4804b 0x9436784b90425 0x51c029c667071a) (w 0xa5c14889d080f3 0x1b1a07ac0250d9e 0x1e436a80f5020e 0x3ac365405380a6)) (q (w 0xc34026841480f3 0x1b1c25a808a81d7 0x1d7a045c0250d9e 0x22c2ac86cb1156) (w 0xa4435f80eb0d3a 0x1b3c36384b5052e 0x22e0298081004a 0x86a023ca2b008d))))) (q (q (q (q (w 0x1b3a045c1350116 0xc34026802500b2 0x81a026c6c70116 0x9436786c7096a) (w 0xa5c148869d008e 0x11e01286cf0d8e 0x9436781810d8d 0xa4c18b875e80b3)) (q (w 0x11c02686b700a6 0x1b3c25a844d030a 0x1b1c1488297004a 0x11c3d5805900f2) (w 0x152c16586d8808f 0x11c08385570d3a 0x2843d5869c809b 0x88c083804680b3))) (q (q (w 0x494295821a80f3 0x41c27b81fd13ee 0x1b2c14a8297008e 0x16402680db0966) (w 0x1e434e80250d9e 0x8cc2d9408b80a6 0x8ec27b81fd0116 0x1e434e81af020e)) (q (w 0x12cc25b86cb0d6e 0x1b3c14a829701b6 0x14c0238059004a 0x1ac3414025809a) (w 0xdcc05a4025804a 0x1360388098808f 0x14ac3808b750625 0x262448f4053826a)))) (q (q (q (w 0x1e60e4801c80b3 0x140c3fa88290355 0x103c045c06b1052 0x28604580da8133) (w 0x22c0be40b589f6 0x3d61a186f481d7 0x42e39484d50c95 0x1082091c9770ca5)) (q (w 0x4244f0417d8116 0x60651b89b300ba 0x1ac1328b0d0411 0x69e26180a08327) (w 0x113a0d5c7a104f9 0x22c24441fd8116 0xafc26281888407 0xd8439a41898116))) (q (q (w 0x84e1aa80a08413 0x243a10dc52d0e7d 0x41c3a24223846a 0x8ee1e38a928467) (w 0x1cfa118c3710461 0xc4c3a2827f9012 0x22c38482490a5a 0x162407e8106851f)) (q (w 0x1f1421281fd0142 0xf9c3b187370e2a 0x2614384800d07b6 0x46c3188005101a) (w 0x10e438440fd9026 0xa4429586f88523 0x2614084873f020e 0x3f44098005101a))))))) (q (q (q (q (q (q (w 0x14406898501b6 0x81a148c08b1026 0x41a149c6af130a 0x1c24149874514d6) (w 0x20243e287370d5e 0x14406800d0522 0x1a54409811b0c62 0x28842f8428f851e)) (q (w 0xa4e38a863102ee 0x2040368745065d 0x1abc384808b0f2a 0x204c2958005101a) (w 0x51c0d542958df2 0xa541c882310e2a 0x203406887090526 0x3f4409811b000a))) (q (q (w 0x1cfa07ec28f0e2a 0x14ac39f41ab820e 0x3f607e82908463 0x9fe119810704fd) (w 0x184c1f282bd0d29 0x9fc37c837101fa 0x2c64576428f8e12 0x28641ab8709001a)) (q (w 0xa4613f80fd0236 0x83c39b83f30285 0x1cd2149c6130df2 0x57c05382930a3e) (w 0x286434a82910e7e 0x1be414787150236 0xa22147c0fd04fe 0x43c487822b0232)))) (q (q (q (w 0x147c3a2410f8d2a 0x83c37387351012 0xc3c05787370312 0x43c357869502be) (w 0xa3c318806b06ae 0x3f4309827f0df2 0x33408740af8e12 0x2042cc40cd842e)) (q (w 0xf64174886d0a5a 0x1abc06686950436 0x18c40578109101a 0x1437c8371051e) (w 0x15f407e86130e12 0x33611880af84fe 0x334404852b0e89 0x157406d80af815e))) (q (q (w 0x2eca066c08b0e12 0x2dec06d40fd8116 0x1abc09280af1036 0x95206dc08b019a) (w 0x3400280db0842 0x33435780af0012 0x2dec05040cd8116 0x36e090820d04ce)) (q (w 0x1c2406d838b0d5d 0x1d142c3835481b7 0x7d4534410f820e 0x5b42f88bef069e) (w 0x34384861309ae 0x36c08786af0356 0x3343278005042e 0x2bb43a08486821f))))) (q (q (q (q (w 0x6ac006810f085a 0x8ec216410f81b6 0x184c0118a4e8233 0x1cc2f88aed0232) (w 0x6ac119810f00ba 0x334327800d01b6 0x92434a40db8116 0x46457640db81b6)) (q (w 0x76045801c821f 0x193a08cc00d17e1 0x1ac34a80cd0a7a 0x49638480db06e2) (w 0xd8a0c4c3bb0df2 0xf6c4c741218242 0xdac357870901b6 0x1094066864f0242))) (q (q (w 0xb8449641218312 0x1be43e880370556 0x1408c81890242 0xd045264119801a) (w 0x5b448f8a83084e 0x2bb452641218116 0x1a54011800d0242 0x184c2f8816d00d6)) (q (w 0x22c066864f0232 0x1cd43eb8a4c8243 0x341f98737041e 0x5b403586950046) (w 0x193c08c86130be2 0x36c09086f9019a 0x32c21241898116 0x1c2409086f90312)))) (q (q (q (w 0x193c08c861301b6 0x4945f740cb819a 0x1be206dc0cb001a 0x3406580db145a) (w 0x32c48381508197 0x36e04580cd0c9e 0xe9c1dd88c70df1 0x193c4dd87708233)) (q (w 0x1cd447186ae8243 0x1b40f881bb0b7a 0x1cdc08c8beb0242 0xb440b485f1049a) (w 0x18c4384800d01b6 0x33432780cb120e 0x8dc49f40db8116 0x340048c0f05f2))) (q (q (w 0x93439b80e90e56 0x1be4011838d001a 0x33432780db019e 0x13442f840e98dce) (w 0x241c31886e701d2 0x22c066864f0196 0x844094804681d3 0xdcc1d2831d0b0e)) (q (w 0xeec29584231812 0xc4a002c005001a 0x1c2400e8005059a 0x14ac0638217071a) (w 0x33c37c802301d2 0x32c066864f01b6 0x1d1418940058116 0xd5418940478116)))))) (q (q (q (q (q (w 0x29ac357856f01d3 0x22c17a87090e6e 0x46400280e88233 0x32c3188709008e) (w 0x36c06786f90a56 0x1604580cd0c9e 0x11e49683ef084d 0x542065c1eb102d)) (q (w 0x22c0ea40db8116 0x466045815481d3 0x872090c08b02ad 0x22c10c41258116) (w 0x546045821e8253 0x227a0aac08b130d 0x22c20341578116 0x6ae012859a8313))) (q (q (w 0x165a0eac0250545 0x22c18941f5804a 0x1b6045806c841b 0x233a108c08b0825) (w 0x22c1c742198116 0x74e04581d28437 0x67a10ec08b0589 0x22c0614025804a)) (q (w 0x67e04583848187 0x10ba10fc08b126d 0x22c1ba42318116 0x63e045818e8477) (w 0xd1212ac08b0679 0x22c12142678116 0x79e04581e68487 0xbda029c08b00a5)))) (q (q (q (w 0x22c03c427f8116 0x22e4e780a080f3 0xf4a144c5890141 0x52c086428f8296) (w 0xe0048002821b 0x28209bc28f026d 0x1ac3d4428f8976 0x92e1258a888523)) (q (w 0xbc2149c52108fd 0x90410d429580d6 0x2600480508437 0x282028c4bd0141) (w 0x11a40504297896e 0x18f460182068547 0xaae1e180a0840f 0x1cda157ca2b0141))) (q (q (w 0x204405042bd8b4e 0xb1642c80a08583 0x28216ecbb90141 0x19740be42e18f12) (w 0xd3426e848e85ef 0xc26295838285f3 0x47c1b1430f9366 0xf7c27789c28627)) (q (w 0x754221817f022a 0x168c2d285af03ea 0x28c1bd80bb0b42 0x3c407782d30022) (w 0xa84092821502de 0xebc06489090882 0x17b40bc860e8023 0xcdc43d81bc8147))))) (q (q (q (q (w 0x1d9a05dc06b047e 0xa2c05d8097028e 0x105c5cf82731372 0x3be083865c8177) (w 0xbc2078c18f00d9 0x2042f2411583e6 0x2c14539417f80de 0x5fc2f2880914aa)) (q (w 0x7564d585f0837b 0x3b45cf81bd096e 0x6a415f41bd82f2 0x6f403781df1356) (w 0x7d412c862c83eb 0x5d407684c103e2 0xa453941f5837a 0x202417e82159442))) (q (q (w 0x85212cc0ed1892 0x29f210ac80914aa 0x1cfc04a815b0276 0x1bc0ca801f0052) (w 0x1bc0dc821503e2 0x3b40de81f504b2 0x2560378a48803f 0x7c0bc817f11a5)) (q (w 0x17bc0f785f082b7 0x2540ad84bd096e 0x2fa00fc179003e 0x9cc3d286530dfe) (w 0x216453e851f04ba 0x78403983bd1022 0x29f205fc1f1082e 0x6e20adc81104de)))) (q (q (q (w 0x56c03980ed032a 0x6f61a885c88373 0x1b745e284b50c9e 0x7c405f815b0372) (w 0x105c00f840d026e 0x107200fc16f01da 0xbbc3ee8653046a 0xd440fd80170032)) (q (w 0x190c32786dd00d6 0x3b4073840d0c9a 0x130c25c84c508d2 0x3b411f401980da) (w 0x2fe3f5851f00d6 0x424188c7020d 0x173406380e30e12 0x1b9c0668a551442))) (q (q (w 0x12e426280ed017e 0x26a05fc06b00da 0x1c452e83510276 0x1d1437181fb14fa) (w 0x1b426184c5017e 0x7ec4948a7c8137 0x26c6248c4d06a2 0x1b425c84c501da)) (q (w 0x105c0b7801f0032 0x640ea8b9e8033 0x5e400f806d0972 0x26ac309401981da) (w 0x26e25c8019003f 0x26c5e989ab0b99 0x26e03684b914aa 0x47c625898f02b1)))))))) (q (q (q (q (q (q (q (w 0x2ec00081070212 0x38c30781610c16 0x1f7c03e88e91192 0x105c03684c30136) (w 0x2e8a04dc06b0032 0x20240b18a730052 0x295404d80298102 0x181c25b801e8137)) (q (w 0xc459e8162803f 0x2fdc0ae806d098a 0x12dc2e6401f803e 0x26ac46640bb90ca) (w 0x26e04d8bf700da 0x2fe2f881710c9d 0x2fa071cbf700d9 0x26e04d89ab15f6))) (q (q (w 0x17dc11088e30bd1 0x12f40bf891881cf 0x17d407385ef08d2 0x6dc0e288430bb2) (w 0x1892073c1f90516 0x3b623484bd1006 0x3b431782d70441 0x39c0bb86350c6e)) (q (w 0x4e40e281b710d6 0x2df452b828b08c6 0x8ac11e884303f2 0x39e04d85b1173e) (w 0x39e07381f90519 0x1244a08431073d 0x20243cd8b9d0096 0x17940bf87df0097)))) (q (q (q (w 0x12dc03685ed0bde 0x17c425c84b50966 0x39c04d85b1173e 0x1f7c040804a81db) (w 0x1b4316862f0c4a 0x12e425a84b3096e 0x39c07681770c62 0x12e04d85b1173e)) (q (w 0x4f204dc4c300d9 0x13041c440e79012 0x33c0b2864081db 0x6140a887bb018e) (w 0x234c0078205033a 0x1fb4083800f0856 0x27b45a1413b8f72 0x28209ec7b50a12))) (q (q (w 0x119c3d7415b8176 0x814215815b0cd6 0x210c09e415b8f72 0x147c23186d702b6) (w 0x67409d81db08c2 0x85c00782990b52 0x4f649f81b28277 0x16a409e813b0611)) (q (w 0x1a1209dc00f0536 0x41c007813b0a5a 0x56e18086d08277 0x4ea0aec18f10c9) (w 0x12f40ad41658596 0x33c596416f8966 0x41c3ce86d702f3 0x3c3db852b0a3e))))) (q (q (q (q (w 0x5fe3d7852d0fda 0xe9c21289591619 0x4ec15382a9118e 0x14ac3ce87af019e) (w 0x5fc007852d0fda 0x112c339417f820e 0x14ac3ce83e70b9e 0x2ac366418f874e)) (q (w 0x153c14d80dd05be 0x14242d4818f0157 0x1e741b8851f0dae 0xf6c05540dd8a56) (w 0x14242d480dd084a 0x1ebc1b8851f0dae 0x3763da852b0f3a 0x3743db83e10155))) (q (q (w 0x1e7436b83710a12 0x1ebc2d4852b0a3e 0x41c0bf86410f6a 0x2ae0b2813b001e) (w 0x5f206ec8f50141 0x2ac2dc806d0986 0x2c5407587b48277 0x6743d782cf03ca)) (q (w 0x4f412487ed0986 0x4ec2d4800f0536 0x3ae03680ab0b72 0x37206ac0d50f71) (w 0x3ac00780d51186 0x92409a8af681bb 0x3c35c8acf0b6e 0x1fbc039804b01d6)))) (q (q (q (w 0x28444a587b701d6 0xa6c35c80ab01ba 0xa64528800f0532 0x37600786b90536) (w 0x1cc025827b0d81 0x1ee43db832900ba 0x2db450881af1296 0x16dc055829b0532)) (q (w 0x3ac00786b9159e 0x4ec0be80dc8277 0x2ae05585b90132 0x2ac5a088c311e9) (w 0x822055c00f01d6 0x1a5206ec393096e 0x12dc38440eb84a2 0x814485413b8dbe))) (q (q (w 0x8ac0c28128827b 0x9740ce828703ba 0x4a61028889049e 0x18020b2cbe90c79) (w 0x5fe12e82650562 0x22a0c7cb370141 0xc6406a40198032 0xe340bf81ce833b)) (q (w 0x103461e85fb026a 0x64305806b002e 0x6b45cf417f882e 0x12c0be41ad882e) (w 0x5fc00c81ad0266 0x2143064019826a 0x5fe57f84728267 0x29540a788e90f6d)))))) (q (q (q (q (q (w 0x240a741ad95fe 0x1c42004c27302be 0x1ec07841af8a56 0x4741c087b7027e) (w 0x1b840bf8aff023e 0x106a078c019035a 0x2a6403684c50012 0x1b84078815f029e)) (q (w 0x1144ed8019035a 0x3c40af8161029e 0xc6459a40098032 0x2431581730bd6) (w 0x14a022c0190266 0x17ac022814f1442 0x4cc004862b02e6 0x23fc02c40098032))) (q (q (w 0x233405040458fe2 0xa543d681fb00a7 0x1c40068521008a 0x572046c08d025a) (w 0x28b45a0829b064a 0xc64004808d15fe 0x131406f819c811b 0x58406f807110ca)) (q (w 0x30cc18c808d02be 0x254c1af805280e3 0x49c02087ad1622 0x2f7c4b08045064a) (w 0x24038800b137e 0x17840b98620808b 0x1c62b980a080a7 0x24b2046c52b0cb9)))) (q (q (q (w 0x18b41a682c7152a 0x188c31286310c5e 0x56c04f808c81bf 0x24b2046c4c50972) (w 0x17c43bf834d109a 0x23406f81730bca 0x12e423484c302b6 0x2360e48391098a)) (q (w 0xdbc48087c108e9 0x1e4c52083b70772 0x5cc31840df869a 0x23404540f18be2) (w 0x11400480190266 0x17dc0b98636808b 0x37c1a6875a8117 0x5cc2fa408d861a))) (q (q (w 0x22cc36b411f8c6a 0x155c05a413f8722 0xa6c295813507ae 0x2c00680070156) (w 0x1b456781a50d3e 0x116411d414f808a 0x47c14a81f301e2 0x4d404b808b0a42)) (q (w 0x1b40d28bf700a6 0xf6c00c8133008a 0x8ea04bc009084a 0x4d40c1815d91c6) (w 0x11c08a808b01e2 0xee408f81a500a6 0x64099806b17ee 0x114036814f012e))))) (q (q (q (q (w 0xe8404b40478012 0x47e3b7828880a7 0xedc1d8831b0269 0x47e0d2811f0772) (w 0x12542f781730c5d 0xa540f281d708d6 0x3c4029811f0116 0xcac1a98759060a)) (q (w 0xee448f883f008e 0x4cc5fb80970762 0x11403680090032 0x6dc0ef4009829e) (w 0x245df81f100de 0xa52004c04500da 0x178a022c1f10a42 0x176a023c64102da))) (q (q (w 0x116004804517ee 0x28425c87eb0e29 0x2afc14282730a5e 0x14e022806d0032) (w 0x492045c4c3035d 0x1ac0be81070afe 0x324029822b0116 0x4cc03580170c92)) (q (w 0x11403680090032 0x131425c815a80a7 0x14c516813502fa 0x5f2029c04500da) (w 0x1b4404bc1350972 0x83438040c9945a 0x32409a87150972 0x64029806d03f6)))) (q (q (q (w 0x10cc4c44053808a 0x32632083b7123e 0x109432d82690269 0x25c03640c98192) (w 0x1642124097808a 0x24b41738b8c80b3 0x25c16881fb06be 0x3240b3862300b2)) (q (w 0x640998053026e 0x14ac17b40538012 0x4cc023809f026a 0x14c20685db0032) (w 0x26004804500da 0x4d4295838d03f9 0x1b4200cc09f011e 0xf5c366849d1356))) (q (q (w 0x4d405585090a9e 0xa6c09f86db0d82 0x64003800b001a 0xeec21283db07e6) (w 0x18dc11d86308033 0x1f2456d8212808b 0x17dc47185e105ea 0x1140b485f50bd2)) (q (w 0x15ac21985210a56 0x641dd8425018a 0x14ac06b40198012 0x2400c8521140a) (w 0x7f200cc135071a 0x10a41af852b17d6 0x11e1dd8135071a 0xa2a00cc0090032))))))) (q (q (q (q (q (q (w 0x14e35283e10f16 0x28fc0b283e90269 0x8f4329833b1866 0x186c00c86490012) (w 0x18aa02cc807150e 0x130455c4097817a 0x25c0b586250142 0x5c02c825d1362)) (q (w 0x71413181f700d6 0x297c1c68a870032 0x6ec0f3806c817b 0x5ac0b280450c62) (w 0x98c02c8a870012 0x25c05e8a5f04e2 0x64035801704c6 0x16452f825d150e))) (q (q (w 0x3ec3204059826a 0x25e003800b001a 0x240698003060d 0xe00c80590952) (w 0x12a205ec26f0951 0x32600c805917ee 0x34e09781bf05a9 0x16c07b8b531219)) (q (w 0x10406983070166 0x12a400481450292 0x22a02dc01900b2 0x32403680a10096) (w 0x16c13282730f5a 0x16e00c80590952 0xcb40a081c70525 0xefc1fc82db04e6)))) (q (q (q (w 0x12a40048037055a 0xc02d801900b2 0x1d0c4d18082806f 0x16405e828a8107) (w 0x79c09a408b8032 0x1c540f586a700da 0xed418581411666 0x12a402d80970202)) (q (w 0xdc04581f9017a 0x6402c80090006 0x55c0c486ec8167 0x2fc0418135071a) (w 0x7e4059804b0fe6 0x29d418581410116 0xed43a0890105e6 0x40411e80bd077e))) (q (q (w 0x24001803701fe 0x6402c80970952 0x64c097400380b6 0x12a413781bf0282) (w 0xa2c001801900b2 0x6402c84a904de 0xde1d382808007 0x12a202dc04b0141)) (q (w 0x6402c80839356 0x17dc0b886548117 0x24bc1b340b38e36 0x16402580a10abe) (w 0x8dc4428256817f 0x6402c80bd017e 0xd8c43187cc817b 0x1c441ce85ea817f))))) (q (q (q (q (w 0x1ac00b86490a56 0x64045871500b2 0x22e00c80bd107a 0x12c05f817100e1) (w 0x2f405984a90116 0x414001801900b2 0x16405e80b30952 0x3143e640038032)) (q (w 0x130c0ab4019826a 0x2ac14181dd00da 0x1b202cc23d0ba6 0x794451807183d6) (w 0x1ed42dc80590516 0x1ac0cc801700ba 0x7e40f5801c80b3 0x1d140f6408b8516))) (q (q (w 0x774435849100da 0x22c14181c5036e 0x8dc0cc80591242 0x1e5c3ca80430a56) (w 0x4d43de823d071a 0x1ac00b80030032 0x79451440198012 0x1e140568a590586)) (q (w 0x1e5c021805d00d6 0x1ec03680d911d2 0x10e11b852b0f2a 0x10c15a826304a5) (w 0xc09a80190f2e 0xdf412d40038012 0x663b780a08013 0x1b2021c2e100d9)))) (q (q (q (w 0x142e64059834e 0x22e25b820c800b 0x2ce02e88a300d9 0x1dbc05ec2cb06b9) (w 0x57c0688782817f 0x47408d85d4818b 0x16a062cae3018a 0x80a064c0bf150e)) (q (w 0x1cac0c486e505fa 0x11e40bb85ef017e 0x1044ea80c90c5e 0x11e4033816102c6) (w 0x5d430881770bde 0x10a020c0c90c5e 0x17540688a2104f2 0x184405f8ae30082))) (q (q (w 0x11e40bb85ef02ea 0x132020c0c90c5e 0xd444d88a2101f2 0x21cc3c481fb0fd6) (w 0x344096404380da 0x7c413c85bd00ae 0x1ab2021c04317ae 0x1c1c1c580a1017a)) (q (w 0x10e0628043009b 0xcfc395884317a9 0x17bc020827704fa 0xccc37240578086) (w 0x1b43ef889480cf 0x1bda05ecad509f6 0x2f4295851f105e 0x1dbc050806b00ae)))))) (q (q (q (q (q (w 0x241d240578482 0x49c2ea80270036 0x1e5406c8797026a 0x10ec39783a90dee) (w 0x1b2004c3a7102a 0x1343ef88c50f12 0x17543fd80668037 0x1ab4004801b102a)) (q (w 0x10c2f7804100ae 0x295c61286ac8013 0x193403586930e62 0x210c5fb862f0012) (w 0x14ac56a835500da 0x15200dc1350186 0x9e38380410596 0x1f62021ca9f0d59))) (q (q (w 0x9c1d4872f16a2 0x1a4c00d86f70082 0x1c1c004864d00d6 0x1bdc02087070086) (w 0x193403586930036 0x27bc19340098012 0x5600a81508037 0x9f2013c0bf0141)) (q (w 0x9c18689ab009e 0x10e02085a70e56 0x10426489e71801 0x2b94532404d8e0e) (w 0xd52027c59d1292 0x136397804d0a3e 0x19345ec8a9f0021 0x8d413582b3009e)))) (q (q (q (w 0x10438f8661009a 0x2430886f70e0e 0x10c372806b0d26 0xe52021c0bf0142) (w 0x7cc19b84e7088a 0xcfc012872b098e 0xf741398bbf0bde 0x724366871f17aa)) (q (w 0x9f419586e50e0e 0x10413b80270082 0x94246862e804b 0x9a012c7070082) (w 0x10c012830d08a6 0x20742df8610804b 0x9620b80250012 0x22f4050851f15a9))) (q (q (w 0x152012c02500da 0x1cbc1d780410ece 0x18bc0048611004a 0x123438340278e0e) (w 0x9439783af0082 0x260048611004e 0x1012012c0a900d9 0x604036402787b6)) (q (w 0x237c0aa40438a8a 0x1ac017863b0d02 0x13e20186a4809b 0x1ac06540558d4e) (w 0x6440d585ac80af 0x2a63a5870080cf 0x54202ac0cf00a9 0x2ac24c40bd830a))))) (q (q (q (q (w 0x282062c00d0536 0xb8c05040c98ac6 0x34640c84768197 0x34e34a84b50d21) (w 0x2d206bc24300d9 0x104437540d98ede 0x217c09140f193d2 0x3e611686de81ef)) (q (w 0x279a07dc17d020d 0x27e207fc6a71032 0x174090410189fe 0x1a8404586ae820b) (w 0xa5c38a408b8d4a 0x14ac40c411d8dc2 0x48e08b830e823f 0x1552092c9770705))) (q (q (w 0x11bc05041278726 0x4ce1178686825f 0x4fe35984110d4d 0x3c620880f10e69) (w 0x506348828f0d25 0xc020a2c1170471 0x26cc1c141498982 0xe0a0a7c117026a)) (q (w 0xba42dd4157944e 0x5ae2eb80a082cf 0x2ebc46b81b50cd9 0x86c3608a2c82e7) (w 0x5ec03341758716 0x279c3cf40678336 0xfc036417b84ee 0x606004883482ff)))) (q (q (q (w 0x243c088806702a1 0xfc43b4067840a 0x4460e68150807f 0x44c0334151946e) (w 0x5651b80151366 0x19e37084b70e29 0x1a6a089c2010d41 0x1fdc34589e70782)) (q (w 0x60e20b806b08de 0x5e638481790e69 0x12e410280cf0029 0x14ac1c1818302f2) (w 0xe0a00ac0fb088a 0x1ac340841700aa 0x5e620486b480ab 0x5408f852b00a9))) (q (q (w 0x1a6a00ac107082e 0xdc44e183e11086 0xe0c035868b1042 0x16d45fb810c80ab) (w 0x33c0a84183819e 0x1540c1806d040a 0xe0c07d857d002a 0x54408f804e82a3)) (q (w 0x15f41c18055019e 0x5600a841701f6 0x1c343058acd0e1d 0x41c2958014809f) (w 0xd340478656802b 0x17fc47187fc80ab 0x2241c1804d0c3e 0x1a64346868b0a56))))))))) (q (q (q (q (q (q (q (q (w 0x13603586850d02 0x18a408782230c15 0x22636080cf129e 0x54654f870d0e02) (w 0x52c00a804d0612 0x616087821c8307 0x141c35a82730cdd 0x554188820f021a)) (q (w 0xe0c06781850c02 0x1a7c35986a70a56 0x52c00a804d0306 0x48c09d404d820e) (w 0x3ec026806b0266 0x4ce02680fb0226 0x55638d88e30c55 0x1ac34681230e01))) (q (q (w 0x1e9c34d4015802a 0x18430f868511c6 0xf434c868b00d6 0x5409980fb00d6) (w 0x46402e8b5e802b 0x2a7c40084ed00da 0x4cc02680fb019e 0x87200ac309002a)) (q (w 0x1ac34080cf17ee 0x1a84262806d0612 0x41c02680fb002a 0x1e8446340158a3e) (w 0x17c40b68612807b 0xf6c01e8a69085a 0x1abc3688709080a 0x5c067817d0972)))) (q (q (q (w 0x54001802100d6 0x48201ec2af00da 0xdac026c0cf0222 0x8401e84b901d6) (w 0x1ac00a80170006 0x68c4e2403d80da 0x5c10280030042 0x1fd40bc406180d6)) (q (w 0x1a9408f86af0d4e 0x540be80610d66 0x8f40d04061807a 0xf400a8061138a) (w 0x446039818a80c3 0x1f1408781690089 0x52c36084d30bd2 0xc2cf8020823f))) (q (q (w 0x9c2124123802e 0xc01080278246 0x43c310412380d6 0x17840b681690c02) (w 0x48c08f41338d3e 0x18401e81110266 0x1b04052403d802a 0xf2030c10d022e)) (q (w 0x23340be403d8a3e 0x4a400b411f807a 0x4ec1c6811700d6 0x44c033804b03e2) (w 0x5408f806d02fa 0x9c09d411f807a 0x8a403580030042 0x9e00a803d023e))))) (q (q (q (q (w 0x47e0b48bf70c41 0x9e01e80270115 0xf6234804110ed 0x8ac0e582fb0509) (w 0x84067890f0126 0x1ac00b85570006 0x22e0fd81bc8083 0x540138229007a)) (q (w 0x12c054804c8247 0x5c10280030042 0x1b400a822900d6 0x48c3bb8040809b) (w 0x1b4262804d03f6 0x5401382290296 0x10462a89c48083 0x840358017019e))) (q (q (w 0x1a92020c0150006 0x1a841a880530816 0x7ec30e817d098a 0x5c45fb85e100da) (w 0x52c02086a702ca 0x9c00a80030042 0x1b40f980b08083 0x43c314404d898a)) (q (w 0x231c38784d316b2 0x1de446083a703f6 0x84067814b0f26 0x1ac00b82050006) (w 0x24c0e5824e80a7 0x4a2049c2050aae 0x1ddc049806d03e6 0x8a4026830100a6)))) (q (q (q (w 0x5c067814b0aae 0x54001802100d6 0x2302026c041004e 0x14e34f813303f6) (w 0x47c1fd835f0bc1 0x1a84262806d03e6 0x13434f817d00a6 0x5600a80270082)) (q (w 0x41a013c55b0301 0x243894015802a 0x9c00a82128013 0x13600a80570083) (w 0x3a2049c015003a 0x175a054c14d1136 0x91c05480b1936e 0xe0a054c55d048a))) (q (q (w 0x155c074c0cf026a 0x1ac05480db0126 0x54026874500da 0x1ac0498c3b0126) (w 0x134058806c8153 0xc01080cf002a 0x914054806b002e 0x5402b404d8126)) (q (w 0x1ac00a83028163 0x1574058806d0afa 0x1c1208fc0410126 0xd2c00d4123802a) (w 0x76422e8273005a 0x19460a87ef0f5a 0x33c08f812100ba 0x1ac00b80030042)))))) (q (q (q (q (q (w 0x2c4036804d1456 0x2a404985570aba 0x540a2401b8082 0x7cc094802d8142) (w 0x5403581410036 0x36c06788b48083 0x2401680a10976 0x5403581410082)) (q (w 0x3ca016c0090546 0x2c4016404184e6 0x19604c8686809b 0x28403684c30ea1) (w 0x130c4d5810a8127 0x1b4102814b0142 0x13400d82f502e6 0x24a016c015005a))) (q (q (w 0x3a406d804d002a 0x69c348402d805a 0x54026802d00da 0x7cc2a9402d80d6) (w 0x282026c01500d6 0xb400d804d007a 0x13402b8092809b 0xd44234093802a)) (q (w 0x2eac193809d05b2 0x1b742f681fb06a2 0x197426181050006 0x15c03680930142) (w 0x540a58171009a 0xc01080cf0036 0xb6035802d002e 0x1c44065805700b1)))) (q (q (q (w 0x432016c015005a 0x6c01387ad0082 0x1ac4cc4035805a 0xd406d8041826a) (w 0xd6016855d0aae 0x1ac2eb89b71875 0x914020806d002a 0x102026c55d0aae)) (q (w 0x3052049c55d0aae 0x24c06d406980d2 0xd60168035009a 0x2e52026c3810059) (w 0xb40138a2b002a 0x26dc09140938036 0x33c016855d048a 0xd400b80030042))) (q (q (w 0x276049806d00d6 0xc01080cf00d1 0x1b40358035002e 0x24e04e802d0126) (w 0x1eb42b984a30071 0x13401a81710126 0x6e00d802d004e 0xb600d80150191)) (q (w 0x130c0368bf7043d 0x6c00a86ab0142 0xcac56b82ec806b 0x2fdc01a805d05d6) (w 0x1b45dc81f30d4e 0x5435580a10986 0xb600d806b005a 0xb40b28bf700b1))))) (q (q (q (q (w 0x1a9c00a86ab0296 0xddc1c6802d8036 0xf4409f40358036 0x4d41c188190732) (w 0xd4515838d0d4a 0x1782016c01b005a 0xb40b28171150e 0x6e00d814b0d4e)) (q (w 0x2c44016c2c901c9 0xeec587829d074a 0x1f14087842d008e 0x31c06780230706) (w 0x1ac340869f0036 0x229c11a82a0806b 0x4d43d687c50c02 0x1acc232806b0d02))) (q (q (w 0x2841c686ab1456 0x1a7c00a85630d5e 0x9343d640398036 0x2edc4d48ad90c02) (w 0x1a84058806d031a 0x1a042b180a10072 0x54035869f0d56 0xb41d240398036)) (q (w 0xa7444c83470256 0x4441dd8429084a 0x6c06780230706 0x34c050402d818e) (w 0x54035802d008f 0x434360809e805b 0x16d4026c01b022e 0x542049c039005a)))) (q (q (q (w 0x36a04ec01b082e 0x24c1c1809d00c2 0x11c01680390036 0x5400e801500d6) (w 0x28454f82e4803b 0x1ac09a80470706 0x7f400e8039002a 0x1f2c10e401d802a)) (q (w 0x155c2ae80410f5a 0x7600d8039003a 0xc34180809f0439 0x271a016c0350036) (w 0x2943bc86b3041e 0x6c1868301021a 0xe0c06d806b0d02 0x286c4ce8601005a))) (q (q (w 0x6c1868301069a 0xd400a82f5003a 0x9845f38a06805b 0xb34036869b03e6) (w 0x1a4430f80a10986 0x8c026809f0bce 0x54035814b03fe 0xc041a6899d005a)) (q (w 0xe600d801d061a 0x13438680890705 0x1ac08b882100c2 0xe406d40418036) (w 0xbd450d802d0082 0x121a016c01d002a 0x109c08a81e50166 0xd3403580a507f6))))))) (q (q (q (q (q (q (w 0x87401cc30d0602 0x1ac3558681006a 0x2a3201ac01b002a 0x1e4c213870517a2) (w 0x2302020c34d0072 0x6c186830103e6 0x15ac0b38992809b 0x1c1451c83db059a)) (q (w 0x104026806d0986 0x267401a80a1026a 0xd3400a802d0026 0x7400d830d0602) (w 0xe2c026809a805b 0xd401686910d16 0xd341808013133a 0x6c00a806b061a))) (q (q (w 0x5416e402d803a 0x2912020c02d006b 0xeec290842905f2 0x23c44b40238046) (w 0x7417a80230082 0x2722030c0150036 0x2260ba824b027a 0x284260894f0c59)) (q (w 0x18404280890386 0x1ac00d814b0046 0x74016801505ea 0x2a7c2bc40238082) (w 0x8c1c180a1002a 0x1a6a011c041005a 0x8c348868701da 0xbd401d806b0082)))) (q (q (q (w 0x8e00e802d002a 0x8c003800b0189 0x15e2011c01505ea 0x5401a80a1029e) (w 0x192011c023005a 0x540118691005a 0x210c3d6402380d6 0x1b200ec023003a)) (q (w 0xb632e802380ae 0x15c3a240358142 0x54030c0a10083 0xba44c984d280cb) (w 0x2a344ce81fb07b6 0x1e4c4608053084e 0x52c032834d0026 0x74001801b002a))) (q (q (w 0x4c05880d68027 0x5244254013802a 0x5400986c90142 0x1f1403440138036) (w 0x1b40c682191872 0x28d43e5810d0162 0x6c00a85d70f5a 0x5c0018021019e)) (q (w 0x6e009806b003a 0x1c005800d1681 0x84a009c0130036 0x4c00a801b8ede) (w 0x14e0098018803b 0x156125809f00a9 0x404243831f1519 0xd340468793084e))))) (q (q (q (q (w 0x1b456a805280cb 0x740098015009a 0x7427d8052803b 0x2462009c013002a) (w 0x1cc3f0401580e6 0x5600a806c803b 0x1eda026c10700ad 0x14e3ef8a5517a6)) (q (w 0x1e6c0f180490051 0x202403a8a7280af 0xcec20f857280d3 0xe3409a83830752) (w 0x2612039ca350702 0x1ce3d680731086 0x1d601484690011 0x12e4042c7f500d9))) (q (q (w 0x22642180130c9e 0x23632584c30045 0x4c323852b02ad 0x23c28f8652811f) (w 0x2240098655011a 0x4c32480730142 0xf8c09886548113 0x9bc46f861b1086)) (q (w 0x11a40f9828b04ba 0x284044800910aa 0x191c324863d00e6 0x9cc58640898026) (w 0x20240b1812d122a 0x1d1421b879b0102 0x296a046c06b05ea 0x39c11380490d12)))) (q (q (q (w 0x147c1e040498f36 0x1343a2408f811a 0x1cc050808f020e 0x16aa026c8430112) (w 0x2403a84690c4e 0x22403980a1009a 0x2042b28068809b 0x21d2049c06b0e8a)) (q (w 0x20241138a730f92 0x19a454e85cc8137 0x29542e6409d858e 0x26bc24186310fbe) (w 0x3ac1f0809d0646 0x1c5439b86af0e12 0x26c03684b9015e 0x24c083809300d6))) (q (q (w 0x7cc5908162813b 0x296035808100d2 0x2a652a8aff0b71 0x1c1435589af0c59) (w 0x2a633480a8815f 0x1f7c058cbd30b71 0x2954054832301ea 0xf843558205015e)) (q (w 0x1c9a054c7050e22 0x2a40a388b50822 0x1ca4388870507c2 0x274052806d0986) (w 0x2be04089188153 0x46c0af80a70285 0xf6c50e8a550f6a 0x147c38781870646)))))) (q (q (q (q (q (w 0x289c3d740a78a56 0x100c02740b38ba6 0x2f4c0af847b018e 0xe0c52a80b30236) (w 0x1c341f48628809f 0x289c31a40b38d4a 0x2cc07f8205135e 0x14ac0538383009e)) (q (w 0x14c306404f8112 0x1c64471820f0c56 0x13c35387010e36 0x41c29583830a3e) (w 0x284044804d0152 0x8941ad404f80e6 0xca4195810905d2 0xac464838302c2))) (q (q (w 0x19a43ef88e900fa 0x2840548107009e 0xae026808900e6 0x16ac4d188790361) (w 0x2403a846914aa 0x284026802b007e 0x11a015c08900e6 0x27201fc06b1876)) (q (w 0x18ec08380a1011e 0xfc0358c3b0026 0x11e0358c3b025e 0x18ec026c0a500b1) (w 0x1a440238c3b0026 0x1ac61d814100d6 0x2534191404f8056 0x1a34421869b07c2)))) (q (q (q (w 0x1ac01580470d16 0xb40be402b809e 0x2f4c525402d8056 0x12dc4a3862504e6) (w 0x7a023c371019a 0x5841b6812d07fe 0x2ec0ca807b012a 0x143200fc8cd00da)) (q (w 0x11c00f87e908b6 0x5f409d88cd00da 0x3441c1801301ee 0xe3408e852b0a3e) (w 0x1bb447186ea803f 0x33457f84b7008a 0x13e295802c808f 0x9b41d4817b0579))) (q (q (w 0x13c1c180f1136a 0x147c015802d003e 0xe34015811d005a 0x1b45fb861a803f) (w 0x191c32984c511c6 0x4c31e86430caa 0x1ce10586de80a7 0x8fc5fb8a010571)) (q (w 0x131403681f3051a 0x14c027838300e6 0x210c015806b02fa 0x1314071404f803e) (w 0x1c6447180a10c56 0x1a9c38086e10e36 0x7c421851f009e 0x7e016802b071a))))) (q (q (q (q (w 0x7c20c802b0511 0x1ac0f98af8805b 0x2d2027c1f311da 0x238c27640538832) (w 0x26ac42186251286 0x30c22b84bd126a 0x2401580530a3e 0x28200fc02d003e)) (q (w 0x4d4092402d9712 0x28460a89850662 0x28451a802b003e 0x2caa029c0a10702) (w 0x9fc01d80b904e2 0xee00f802b00a6 0xec08380ef0045 0x36201dc01f0056))) (q (q (w 0x7c015803b020e 0xee03580e0803f 0x1fba029c0e100d9 0xa9c1528c57143e) (w 0x2c05582ba80e7 0x14203ac00d000e 0x1ae424c8009004e 0xa6c34f80ab0056)) (q (w 0xa7c003800b001a 0xadc135402b803e 0x1ee5e280a080a3 0x193c32584b50059) (w 0x23439f40898026 0x4d4046c08902fa 0x1a415a879a811f 0x30e410c8a34812b)))) (q (q (q (w 0x5ac1c180a1031a 0x1f2c3e2809500da 0x23c044806b00ea 0x15cc22a8084813b) (w 0x9340508985182a 0x296047809d0706 0x2c00680ab14b1 0x5aa053c29f000e)) (q (w 0xac04e80a7014a 0x30e40288a348153 0x1461c180a1182a 0x23c04e80a902d6) (w 0x1f2c04a408f8056 0x1ac047873f0e8a 0x23e00d802b0112 0x6c04787ad00c1))) (q (q (w 0x58415a82908037 0x2a5c1a9891c80c3 0x23e25187a714c6 0x23c3b787790169) (w 0x35204ac01b0056 0x1c005800d0cea 0xe42004095812a 0x245c2138975132a)) (q (w 0xe61a680df0f26 0x254325801b0056 0x4c59b82c50026 0x13c02c40a9812a) (w 0x1bcc05040598f5a 0x13c036865d00b2 0xac05480598c12 0x67a054c0950036)))))))) (q (q (q (q (q (q (w 0xac05480ab80ca 0x56a054c0950036 0x1b242a880998132 0x132401580950152) (w 0x2c4421940958036 0x4c19b824b1512 0xd3401983ce8153 0x13c03685210486)) (q (w 0xcdc0558a2b0152 0xcc04c86c88067 0x6c26480951456 0x21c1c1401b8056) (w 0x1f143df852b074e 0xb040098b4700d6 0x4c5a383c30c8e 0x17ec1888382810f))) (q (q (w 0x574408810f013e 0x19543ee86470142 0x194c327863d010e 0x21e0098b470786) (w 0x1f403682310009 0x1d9c030804900ee 0x41c1c6806b0f8a 0x43c02240058a56)) (q (w 0x1cdc18888e30c26 0x1abc39a83610e12 0x26c036817d0972 0x41c2958383000a) (w 0x1161e08106800b 0x1b203ec1c9032d 0x7cc03640958352 0x27e0e487448133)))) (q (q (q (w 0x1b2037c06f00d9 0x72443940818102 0x2ae286806c8153 0x1b2059c50100d9) (w 0x231403640b5959e 0x30e590806c8173 0x1b2062c8dd00d9 0x2d7c03640c9977e)) (q (w 0x33648c806c8197 0x1b2067ca9900d9 0xc5403640d183de 0x356469806c81a7) (w 0x1b206bc1c90465 0xec03640db907e 0x2be057806c8077 0x1b201ec1c90079))) (q (q (w 0x1a403640298052 0x15e02b806c80d3 0x1b206fc9c500d9 0x124036401d803a) (w 0x26e04d806c8093 0x82027c04f00d9 0x7402540218006 0xb432584c310b2)) (q (w 0x7600986490056 0x1ea00ac0150105 0x4c31e801d004e 0x58c03880c2803b) (w 0x74035808100d2 0x2f4c52a87b8804f 0x2843d6833b0272 0x63410c86010fbe))))) (q (q (q (q (w 0x8435386ab0d66 0x740158027013e 0x2f4c52a800e805b 0x1dc3b640698fbe) (w 0x1c603c802680db 0x5dc61c80690c51 0xcec0c685e90432 0x1eb42eb83810aba)) (q (w 0x840168071146a 0x9c00e80730056 0x261422a8572804f 0x8419d81fd182a) (w 0x624371402d8056 0xb438887230bae 0x1cfc13f80270046 0xb64218027804e))) (q (q (w 0x132034c3511551 0xb400e80270f5a 0x1f7c058862c809b 0x1c442f680a302ee) (w 0xc0368069009a 0xd4013801d0056 0x282013c02d0f5a 0x9c51580690126)) (q (w 0xabc013402d803a 0x130c0258710806b 0x8c015802d006a 0x9c51580230486) (w 0x1ac02b80d88047 0x6200ec023003a 0x8c004801d097e 0x195403f88928013)))) (q (q (q (w 0x97407180850c36 0x814050804b0192 0x4dc13780c4803b 0x37c00e8653047a) (w 0xac009863d0c92 0x33200ec009020e 0x33c3dc402380de 0x56409c80b917a6)) (q (w 0x12403340278d4e 0x8c025806b1086 0x18aa016c02b0012 0x1c6c38088e301c6) (w 0x2840258719005a 0x240118027020e 0x16a00ec02b003a 0x147c00e40238046))) (q (q (w 0x24083838d0012 0x215400a885a803b 0x2fc01580a10026 0x2fc0bf8023003a) (w 0x99a00ac02b003a 0x2d1c1e180151086 0x190a00ec0130012 0x8a4262804b0116)) (q (w 0x7432a83490c9e 0x192431e80150056 0x760098009168e 0x81a011c2ab168d) (w 0xac009801d007a 0x3ec004401d802a 0x12c2258a20804f 0x233438487150f42)))))) (q (q (q (q (q (w 0x41c01580210006 0x9c25c801d0012 0x1a4025401d802a 0x1b7a016c6a70d42) (w 0x1c0201ac069024e 0xd4025871902aa 0x74421802d1356 0xac0108027098a)) (q (w 0x147c0048107002a 0x1a1400f40098012 0x26004806b002e 0x27200ac03100c1) (w 0x2403a877901f6 0x22200ec01904fe 0x2200fc009011e 0x8c00f4027810e))) (q (q (w 0xabc009818f0026 0x175c05280508047 0xc00e80090142 0x162001c27f0036) (w 0x8c0048003011e 0x29a001c2af01f6 0xe00c8003003a 0x9a00cc51f0065)) (q (w 0x193c25a864b0a3e 0x26a00dc0030026 0x1abc23681130972 0x7600d80030ac6) (w 0x52011c0450119 0x2040148c070f8a 0x8c054858901b6 0x56004801b0006)))) (q (q (q (w 0x52011c04106a9 0xc01181070a3e 0x1d3c5fc80aa802b 0x81402380d30176) (w 0x2013c13b119a 0x37409d802709ea 0x8c004806b000a 0x81400a80030036)) (q (w 0x31c05e4005803a 0x1624040816301aa 0x7410280050152 0x8a002c0030036) (w 0x147c0024015820e 0x160018023002a 0xe432540159086 0xc004801310b2))) (q (q (w 0x28142fd401b800a 0x421383110866 0x4c035852b069a 0x109200ec0050012) (w 0x8ac1ac82ff006e 0x131404c828d07f6 0xc004801d0c86 0x1f7400d8013000a)) (q (w 0x560098653002a 0x216c25f80991181 0xc00480130c9a 0x7c01c401b800a) (w 0x545a383bd0c96 0xc00480130036 0x182432e4015800a 0x140018009009e))))) (q (w 0x129419c401b802a 0x26541b789011092 0x245c2138793140a 0x11c443e401d869a) (w 0x2bcc056807d003a 0x1ac295834d015e 0x1d8012 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(1,12483149879),(2,131954415976503),(4,1835194),(8,164713282907300581937537245383196120678425),(9,1523743),(10,1116999372699320375),(11,12214255649),(12,1121528813467484346),(13,1117019164445720631),(14,614091105937190557727627624607),(16,704545),(18,13020651566),(23,123707273224246),(29,10670751790),(31,131956831895606),(33,56520492156267348659265558),(41,100066228879406),(42,8892384609549759824029),(50,1085496168493621455),(53,183),(58,1925315),(60,131956831371311),(72,1135009372893462582),(74,15771983918),(75,1008913529519079457),(76,16174686254),(79,131956831281199),(80,999534),(87,13892837422),(89,1049465718582886446),(90,113812541005870),(91,100063276548150),(96,711631420736790558),(101,132506922893358),(104,132506923089966),(107,131949046652975),(124,138552290533454),(126,4464575984431777832985),(129,138555109105784),(131,1892466),(140,17594266599438),(154,1761394),(163,2039922),(169,4888645093211510583189242364878991),(183,123708145262699),(211,8188125231),(224,76170812691986132691968014),(232,579403091104753956401936293947),(233,508933149326360590),(255,963870386419859479),(264,391830761847857166),(268,544983387358937113),(289,126457662619695),(298,614087780985137541250898649135),(303,1085495068646301872),(314,103366643761267),(315,53332220182560),(336,66527433523256),(357,2072763),(393,12550660253),(435,138549069307934),(538,9298167905234562252832),(556,4612231017210392829981),(573,1117015867252736089),(581,119309226369078),(615,138550679814198),(637,128658297176175),(705,1117025214175879373),(749,711654513233231905),(812,3210089283435748392991),(830,8486466127797655748697),(894,9298194941127722131495),(956,1139543211977072834),(964,128656685785135),(1007,113810125037703),(1010,7600878300365559554063),(1021,113812004135051),(1034,102815008759955),(1048,68010231755555856700014646),(1057,2072817),(1100,118761685803158),(1137,4612231017210325721117),(1146,15705071739),(1163,15101239504),(1186,8486430115490425069607),(1237,1974429),(1307,391843406298734606),(1317,16644538520),(1323,1974459),(1366,138548666654744),(1414,1540267),(1462,8634112134683976319087),(1469,138554572234864),(1470,1974504),(1487,702645114417979425),(1516,3579078225698190778397),(1556,138548129783824),(1560,138550679920694),(1561,1532049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x34404a84a702a5 0x7e00480990196 0x1b7c47189ab0c49 0x131435086eb0dda) (w 0x6c421801d003e 0x7600a80050006 0x1cc200fc06509f5 0x1c1c356872f03a2)) (q (w 0x2bc3bc84bf00aa 0xc0028015003a 0x6dc05940158012 0x1e2404c828b16fa) (w 0xc00e801f002a 0x6a00ac009000a 0x1400c8015020e 0x1d436640058012))) (q (q (w 0xc002816f002b 0x1601f80038012 0x14c26188430121 0x1a44009863b000a) (w 0x2da002c06b0006 0x1ac083803b0972 0xc31d80050d2a 0x20c2009c06b0026)) (q (w 0xf6c00984c908b2 0x41c24584250852 0x24017861f0d02 0xc0358699000a) (w 0x1002001c0050a3e 0xd3421389170b06 0x260b786cc800b 0xa009c2410005)))) (q (q (q (w 0x99400140198596 0x7613180028037 0xa00fc8150005 0x30cc001402394ae) (w 0xa61898002804f 0xa012c0250005 0x9d4001402b8ff6 0xe0218002805b)) (q (w 0x92008c0130021 0x2c340164013834e 0xb60a3801d803a 0x41a017c01d0269) (w 0x3f43884031803a 0x92019c60d0e32 0xde08380358486 0xe632580fd0ca5))) (q (q (w 0x86201dc0c10141 0x940818aad0dfa 0xfe32c8606807b 0x1063f282110bfd) (w 0x10e4a282190dd5 0x10a020c0410c75 0xb400080250006 0xc4035802f03fe)) (q (w 0xbc0008025007e 0xe42fd400380d6 0x401880250006 0x104016806b005e) (w 0x1ac012802f0002 0xc400c803c8007 0xb4017806b0002 0x4201ec0a10073))))) (q (q (q (q (w 0x1c44382823517b2 0x183c38e865f0e4e 0xbc000803d0986 0x1ac018802d004a) (w 0x118c0fc825e8023 0x8d4050809f0542 0x9430787270cfa 0x4d401c8031005a)) (q (w 0x4c001801d0022 0x9401c803b0072 0x646188003803a 0x1a4426180a100d6) (w 0x1ac01280310006 0xc421a80328007 0xbc00c800108f6 0xa40358025005a))) (q (q (w 0xc401a40118006 0x4c00280788027 0xc400c8029004a 0xe40088005805a) (w 0x6426740038006 0xc34884c300d6 0xe018806b004a 0x4600180270bb5)) (q (w 0x292a009c0d70141 0x4601680110036 0x9412a8027173d 0xc00880290042) (w 0x6e016803100d6 0x5c00d80390009 0xe008806b0006 0x74a002c02b001d)))) (q (q (q (w 0x9461486fd03d2 0x18c0e0400f80d6 0x3a008c0251852 0xd9c6148b7b00be) (w 0xc40138019004a 0x9401180130046 0xcd4008400f803a 0x30a40358001020e)) (q (w 0x9c09a801916f6 0x1f7c0024001803a 0x7c00080f9000b 0x8c0018019001e) (w 0x7c002801d006e 0x1c000c003001e 0x1614c80008007 0x2003c00b0001))) (q (q (w 0xa6c000400b801a 0x3e03a8000801b 0x284008c00111ea 0x3c36684bd0027) (w 0x5200bc0010d72 0x440508001097e 0x405a80168023 0xca400b40118022)) (q (w 0xc8200ac00d000a 0x160068017000a 0x3600886410001 0x1200ac05d0029) (w 0x31c44c40058656 0x1b1413b8119074e 0x540068001012e 0x160138011000a)))))) (q (w 0x2db42968a370d09 0x25c00286bd0026 0x1c0008015001a 0x9c005800f0006) (w 0x2400040038022 0x98003001e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h80 h86 h95 h96 h109 h123 h128 h136
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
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
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1239,(R Z2380 u109 109),Z3924⟩,⟨Z346,(R u63 Z1573 63),Z2706,Z4034⟩,⟨(R Z613 u80 80),(R u98 Z1937 98),(R u123 Z2952 123),(R Z4124 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2152 98),(R u63 Z3240 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1370,Z2472,Z3945⟩,⟨Z406,(R u34 Z1719 34),(R Z2776 u22 22),Z4053⟩,⟨Z650,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z4153⟩,⟨Z1038,(R u123 Z2206 123),Z3412,Z1038⟩⟩,⟨⟨(R u65 Z225 65),Z1447,(R u34 (R u18 Z2560 18) 34),Z3968⟩,⟨Z498,Z1778,(R u63 Z2823 63),(R Z4084 u109 109)⟩,⟨(R Z718 u80 80),Z2039,(R u123 Z3105 123),(R Z718 u80 80)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2261,Z3670,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z309,Z1510,(R Z2643 u119 119),Z4007⟩,⟨Z555,(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),Z4105⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2059,(R Z3198 u190 190),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2332,Z3902,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1260,(R u63 Z2392 63),Z3929⟩,⟨Z350,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2732,Z4039⟩,⟨Z618,(R u98 Z1948 98),Z2966,(R Z4129 u109 109)⟩,⟨Z926,(R u98 Z2160 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z926⟩⟩,⟨⟨(R u65 Z128 65),(R Z1388 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3951 u109 109)⟩,⟨(R u65 Z437 65),(R u98 Z1732 98),Z2787,Z4057⟩,⟨(R Z667 u109 109),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3057 123) 127),Z4157⟩,⟨(R u86 Z1053 86),Z2229,Z3495,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1469 u157 157),(R (R Z2616 u59 59) u179 179),Z3972⟩,⟨Z518,Z1790,Z2859,Z4092⟩,⟨(R Z723 u80 80),Z2043,(R Z3123 u128 128),(R Z723 u80 80)⟩,⟨Z1129,Z2268,Z3800,Z1129⟩⟩,⟨⟨Z331,(R u86 Z1534 86),Z2664,Z4021⟩,⟨Z562,Z1852,(R Z2911 u128 128),Z4111⟩,⟨Z779,Z2063,Z3223,Z779⟩,⟨Z1192,Z2345,(R Z3908 u109 109),Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1283 u81 81) u90 90),(R u63 Z2399 63),Z3935⟩,⟨Z386,(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z4044⟩,⟨Z630,(R Z1979 u167 167),Z2997,Z4135⟩,⟨Z940,Z2170,(R u63 Z3269 63),Z940⟩⟩,⟨⟨Z146,Z1402,Z2511,Z3957⟩,⟨(R u65 Z449 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u86 Z2795 86),Z4062⟩,⟨Z671,Z2019,(R u123 Z3068 123),Z4161⟩,⟨Z1065,Z2250,Z3560,Z1065⟩⟩,⟨⟨Z275,Z1490,Z2623,Z3978⟩,⟨Z539,(R u34 Z1802 34),(R Z2880 u184 184),Z4096⟩,⟨(R Z747 u143 143),Z2047,(R u63 Z3128 63),(R Z747 u143 143)⟩,⟨(R Z1153 u151 151),Z2282,Z3848,(R Z1153 u151 151)⟩⟩,⟨⟨Z335,(R u96 (R u86 Z1541 86) 96),Z2679,Z4025⟩,⟨(R Z590 u140 140),Z1875,(R (R Z2933 u59 59) u185 185),Z4115⟩,⟨Z786,Z2076,(R (R Z3227 u125 125) u128 128),Z786⟩,⟨(R u96 Z1216 96),Z2370,Z3914,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1363 u59 59) u155 155),(R Z2456 u176 176),Z3939⟩,⟨Z402,(R u98 (R u65 Z1689 65) 98),(R (R Z2752 u119 119) u125 125),Z4048⟩,⟨Z637,Z1985,(R (R Z3015 u90 90) u114 114),Z4139⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2193 u59 59) u171 171),Z3318,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u96 Z1426 96),(R (R Z2538 u81 81) u114 114),Z3963⟩,⟨Z471,Z1764,(R u63 Z2815 63),Z4080⟩,⟨Z704,Z2026,(R (R Z3094 u59 59) u188 188),Z4165⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2255,Z3637,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1497 u95 95) u125 125),Z2630,Z3983⟩,⟨Z545,(R u98 Z1828 98),Z2897,Z4101⟩,⟨Z761,Z2054,(R u63 Z3138 63),Z761⟩,⟨Z1161,(R Z2302 u173 173),Z3896,Z1161⟩⟩,⟨⟨Z342,(R u63 Z1568 63),(R (R Z2697 u84 84) u114 114),Z4030⟩,⟨Z599,(R Z1900 u109 109),(R u123 Z2940 123),Z4120⟩,⟨Z795,Z2117,(R u63 Z3235 63),Z795⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z2376 u109 109),Z3918,(R u96 (R u86 Z1223 86) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,(R u63 Z2385 63),Z3926⟩,⟨Z347,(R u96 Z1643 96),(R Z2722 u181 181),Z4036⟩,⟨(R Z614 u80 80),(R u98 Z1942 98),(R u123 Z2953 123),(R Z4125 u109 109)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z2154 98),(R u63 Z3244 63),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩⟩,⟨⟨(R u65 Z125 65),(R u123 Z1371 123),(R (R Z2482 u111 111) u128 128),Z3948⟩,⟨(R u1 Z414 1),(R u34 (R Z1729 u2 2) 34),Z2781,Z4054⟩,⟨Z652,(R Z2006 u111 111),(R u127 (R u123 Z3051 123) 127),Z4154⟩,⟨Z1039,(R u123 Z2216 123),Z3417,Z1039⟩⟩,⟨⟨(R u65 Z231 65),Z1452,(R u34 (R u18 Z2561 18) 34),Z3969⟩,⟨(R (R Z509 u66 66) u90 90),Z1779,(R u63 Z2824 63),Z4085⟩,⟨(R Z719 u80 80),Z2040,(R u123 Z3106 123),(R Z719 u80 80)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2262,Z3756,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z310,(R u96 (R u86 Z1528 86) 96),Z2647,Z4017⟩,⟨Z556,(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z4108⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2060,(R Z3200 u190 190),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2333,Z3905,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1274,(R u63 Z2394 63),(R Z3930 u109 109)⟩,⟨Z351,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2736,(R Z4040 u109 109)⟩,⟨Z621,(R u98 Z1949 98),Z2969,(R Z4130 u109 109)⟩,⟨Z934,(R u98 Z2161 98),(R u63 Z3265 63),Z934⟩⟩,⟨⟨(R u65 Z129 65),Z1394,(R (R Z2487 u80 80) u128 128),Z3952⟩,⟨(R u65 Z440 65),(R u98 Z1735 98),(R u86 Z2788 86),Z4059⟩,⟨(R Z668 u109 109),Z2011,(R u127 (R u123 Z3061 123) 127),Z4158⟩,⟨(R u86 Z1058 86),Z2230,Z3496,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1470 u157 157),(R (R Z2619 u59 59) u179 179),Z3975⟩,⟨Z519,Z1791,Z2862,Z4093⟩,⟨Z724,Z2044,(R u63 Z3125 63),Z724⟩,⟨Z1142,Z2270,Z3813,Z1142⟩⟩,⟨⟨Z332,(R u86 Z1535 86),Z2665,Z4022⟩,⟨Z564,Z1854,Z2912,Z4112⟩,⟨Z781,Z2064,(R (R Z3224 u125 125) u128 128),Z781⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2367,Z3909,(R u96 (R u86 Z1210 86) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1285 u81 81) u90 90),(R u63 Z2401 63),Z3936⟩,⟨Z398,(R u34 (R u1 Z1666 1) 34),(R Z2749 u119 119),Z4045⟩,⟨Z632,(R Z1982 u167 167),Z3003,Z4136⟩,⟨Z961,Z2181,(R u63 Z3270 63),Z961⟩⟩,⟨⟨Z158,Z1403,Z2513,Z3958⟩,⟨(R u65 Z450 65),Z1746,(R u63 Z2808 63),Z4063⟩,⟨Z674,Z2020,Z3071,Z4162⟩,⟨(R Z1075 u81 81),Z2252,Z3613,(R Z1075 u81 81)⟩⟩,⟨⟨(R u86 Z276 86),(R Z1494 u95 95),Z2624,Z3979⟩,⟨Z542,(R u34 Z1815 34),(R Z2881 u184 184),Z4098⟩,⟨(R Z748 u143 143),Z2051,(R u63 Z3135 63),(R Z748 u143 143)⟩,⟨(R Z1154 u151 151),(R Z2297 u173 173),Z3854,(R Z1154 u151 151)⟩⟩,⟨⟨Z336,(R u96 Z1542 96),Z2690,Z4026⟩,⟨Z593,Z1881,(R (R Z2934 u59 59) u185 185),Z4116⟩,⟨Z788,Z2094,(R Z3229 u128 128),Z788⟩,⟨(R u96 Z1217 96),Z2371,Z3915,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1364 u59 59) u155 155),(R Z2458 u176 176),Z3940⟩,⟨(R Z403 u80 80),(R u98 (R u65 Z1692 65) 98),Z2753,Z4049⟩,⟨Z645,Z1988,(R (R Z3016 u90 90) u114 114),Z4140⟩,⟨(R u18 Z972 18),(R (R Z2195 u59 59) u171 171),Z3325,(R u18 Z972 18)⟩⟩,⟨⟨Z194,(R u96 Z1427 96),(R (R Z2539 u81 81) u114 114),Z3964⟩,⟨(R Z484 u2 2),Z1766,(R u63 Z2817 63),Z4081⟩,⟨Z705,Z2028,(R (R Z3096 u59 59) u188 188),Z4166⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2256,Z3639,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1499 u95 95) u125 125),(R u123 Z2635 123),Z3995⟩,⟨Z547,(R u98 Z1829 98),Z2898,Z4102⟩,⟨(R (R Z771 u80 80) u95 95),Z2055,(R u63 Z3139 63),(R (R Z771 u80 80) u95 95)⟩,⟨Z1167,Z2329,Z3897,Z1167⟩⟩,⟨⟨Z343,(R u63 Z1569 63),(R (R Z2699 u84 84) u114 114),Z4031⟩,⟨Z607,(R Z1903 u109 109),(R u123 Z2941 123),Z4121⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2137 34),(R u63 Z3236 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u96 Z1228 96),(R Z2377 u109 109),Z3919,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,(R u63 Z2388 63),Z3927⟩,⟨Z348,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z2724 u181 181),Z4037⟩,⟨(R Z616 u80 80),(R u98 Z1943 98),(R Z2963 u125 125),(R Z4127 u109 109)⟩,⟨Z917,(R u98 Z2157 98),(R u63 Z3245 63),Z917⟩⟩,⟨⟨(R u65 Z126 65),(R u123 Z1376 123),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3949⟩,⟨(R u1 Z417 1),(R u98 Z1730 98),Z2782,(R Z4055 u109 109)⟩,⟨Z656,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4155⟩,⟨(R u86 Z1051 86),(R Z2218 u111 111),Z3418,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1466,Z2594,Z3970⟩,⟨(R (R Z510 u66 66) u90 90),Z1781,(R u63 Z2826 63),Z4086⟩,⟨(R Z720 u80 80),Z2041,(R u123 Z3107 123),(R Z720 u80 80)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2266,Z3773,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z320,(R u96 Z1529 96),Z2652,Z4018⟩,⟨Z557,(R u98 Z1840 98),(R (R Z2909 u119 119) u128 128),Z4109⟩,⟨(R (R Z776 u95 95) u111 111),Z2061,(R Z3201 u190 190),(R (R Z776 u95 95) u111 111)⟩,⟨Z1182,Z2336,Z3906,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1280,(R u63 Z2396 63),Z3931⟩,⟨Z353,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2745,Z4041⟩,⟨Z622,Z1958,Z2990,(R Z4131 u109 109)⟩,⟨Z935,(R u98 Z2163 98),(R u63 Z3266 63),Z935⟩⟩,⟨⟨(R u65 Z130 65),Z1397,Z2488,Z3955⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),Z2793,Z4060⟩,⟨(R Z669 u109 109),Z2013,(R u127 (R u123 Z3062 123) 127),Z4159⟩,⟨Z1063,Z2233,Z3505,Z1063⟩⟩,⟨⟨(R u65 Z239 65),(R Z1471 u157 157),(R (R Z2620 u59 59) u179 179),Z3976⟩,⟨Z522,Z1794,Z2874,Z4094⟩,⟨Z735,Z2045,(R u63 Z3126 63),Z735⟩,⟨Z1148,Z2273,Z3818,Z1148⟩⟩,⟨⟨Z333,Z1536,Z2673,Z4023⟩,⟨Z565,Z1866,Z2919,Z4113⟩,⟨Z782,Z2065,(R (R Z3225 u125 125) u128 128),Z782⟩,⟨(R u86 Z1211 86),Z2368,Z3912,(R u86 Z1211 86)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),(R u63 Z2402 63),Z3937⟩,⟨(R Z400 u80 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z4046⟩,⟨Z633,(R Z1983 u167 167),(R Z3012 u114 114),Z4137⟩,⟨Z962,Z2183,(R u63 Z3272 63),Z962⟩⟩,⟨⟨Z172,Z1404,Z2525,Z3959⟩,⟨Z455,Z1751,(R u63 Z2811 63),Z4064⟩,⟨Z675,Z2021,(R (R Z3092 u59 59) u188 188),Z4163⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2253,Z3632,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1495 u95 95) u125 125),(R u123 Z2628 123),Z3980⟩,⟨Z543,(R u98 Z1826 98),(R Z2883 u184 184),Z4099⟩,⟨(R Z749 u143 143),Z2052,(R u63 Z3136 63),(R Z749 u143 143)⟩,⟨(R Z1155 u151 151),(R Z2299 u173 173),Z3866,(R Z1155 u151 151)⟩⟩,⟨⟨Z340,(R u86 Z1546 86),(R (R Z2695 u84 84) u114 114),Z4028⟩,⟨Z594,Z1882,(R (R Z2935 u59 59) u185 185),Z4118⟩,⟨Z790,Z2100,(R u63 Z3232 63),Z790⟩,⟨Z1218,Z2374,Z3916,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1366 u59 59) u155 155),(R Z2459 u176 176),Z3943⟩,⟨(R Z404 u80 80),(R u98 (R u65 Z1694 65) 98),Z2755,Z4051⟩,⟨Z646,Z1991,(R u127 (R u123 Z3045 123) 127),Z4141⟩,⟨Z1023,(R (R Z2196 u59 59) u171 171),Z3327,Z1023⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1439 96),(R u34 (R u18 Z2551 18) 34),Z3965⟩,⟨Z486,Z1769,(R u63 Z2820 63),Z4082⟩,⟨Z715,Z2029,(R u123 Z3100 123),Z4167⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2257,Z3641,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z300,Z1500,Z2636,(R Z3997 u109 109)⟩,⟨Z550,(R u98 Z1836 98),Z2901,Z4103⟩,⟨(R (R Z772 u80 80) u111 111),Z2056,(R u63 Z3140 63),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2330,Z3900,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z344,(R u63 Z1571 63),Z2700,Z4032⟩,⟨Z611,(R u98 Z1932 98),(R u123 Z2942 123),Z4122⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2145 98),(R u63 Z3238 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1235,(R Z2378 u109 109),Z3922,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1251,(R u63 Z2390 63),Z3928⟩,⟨Z349,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2726 u181 181),Z4038⟩,⟨(R Z617 u80 80),(R u98 Z1944 98),Z2965,(R Z4128 u109 109)⟩,⟨Z922,(R u98 Z2158 98),(R u63 Z3246 63),Z922⟩⟩,⟨⟨(R u65 Z127 65),(R u123 Z1387 123),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3950⟩,⟨(R u65 Z434 65),(R u98 Z1731 98),(R u86 Z2783 86),Z4056⟩,⟨Z658,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4156⟩,⟨(R u86 Z1052 86),Z2223,Z3488,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z233 65),Z1467,(R (R Z2615 u59 59) u179 179),(R Z3971 u109 109)⟩,⟨Z512,Z1789,Z2829,Z4091⟩,⟨(R Z721 u80 80),Z2042,Z3111,(R Z721 u80 80)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2267,Z3774,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z328,(R u96 Z1530 96),Z2656,Z4020⟩,⟨Z559,(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128),Z4110⟩,⟨Z778,Z2062,Z3222,Z778⟩,⟨Z1188,Z2339,Z3907,Z1188⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1282 u81 81) u90 90),(R u63 Z2398 63),Z3934⟩,⟨Z385,Z1659,(R (R Z2747 u119 119) u125 125),Z4042⟩,⟨Z628,Z1961,Z2992,(R Z4132 u109 109)⟩,⟨Z937,Z2166,(R u63 Z3267 63),Z937⟩⟩,⟨⟨Z139,Z1398,Z2499,Z3956⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),(R u86 Z2794 86),Z4061⟩,⟨(R Z670 u109 109),Z2016,(R u127 (R u123 Z3063 123) 127),Z4160⟩,⟨Z1064,Z2242,Z3553,Z1064⟩⟩,⟨⟨Z244,(R Z1473 u157 157),(R u123 Z2622 123),Z3977⟩,⟨Z531,Z1796,Z2877,Z4095⟩,⟨Z739,Z2046,(R u63 Z3127 63),Z739⟩,⟨(R Z1151 u151 151),Z2280,Z3823,(R Z1151 u151 151)⟩⟩,⟨⟨Z334,(R u96 (R u86 Z1540 86) 96),Z2678,(R Z4024 u109 109)⟩,⟨(R Z588 u140 140),Z1867,Z2922,(R Z4114 u109 109)⟩,⟨Z784,Z2070,(R (R Z3226 u125 125) u128 128),Z784⟩,⟨(R u86 Z1212 86),Z2369,Z3913,(R u86 Z1212 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1341,Z2435,Z3938⟩,⟨(R Z401 u80 80),(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z4047⟩,⟨Z634,(R Z1984 u167 167),(R (R Z3013 u90 90) u114 114),Z4138⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2191 u59 59) u171 171),Z3317,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1414,(R (R Z2537 u81 81) u114 114),Z3960⟩,⟨Z460,Z1763,(R u63 Z2814 63),Z4079⟩,⟨Z703,Z2025,(R (R Z3093 u59 59) u188 188),Z4164⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2254,Z3635,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1496 u95 95) u125 125),(R u123 Z2629 123),Z3981⟩,⟨Z544,(R u98 Z1827 98),(R Z2884 u184 184),Z4100⟩,⟨(R Z750 u143 143),Z2053,(R u63 Z3137 63),(R Z750 u143 143)⟩,⟨Z1158,(R Z2300 u173 173),Z3895,Z1158⟩⟩,⟨⟨Z341,(R u63 Z1566 63),(R (R Z2696 u84 84) u114 114),Z4029⟩,⟨Z595,Z1894,(R (R Z2938 u59 59) u185 185),Z4119⟩,⟨Z792,(R Z2115 u109 109),(R u63 Z3234 63),Z792⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2375,Z3917,(R u96 (R u86 Z1222 86) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1367 u59 59) u155 155),(R Z2460 u176 176),Z3944⟩,⟨(R Z405 u80 80),(R u98 (R u65 Z1695 65) 98),Z2767,Z4052⟩,⟨Z647,Z1997,(R u127 (R u123 Z3049 123) 127),Z4143⟩,⟨Z1037,(R u123 Z2204 123),Z3328,Z1037⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1444 u84 84) u90 90),(R u34 (R u18 Z2557 18) 34),Z3967⟩,⟨Z489,Z1777,(R u63 Z2821 63),(R Z4083 u109 109)⟩,⟨Z716,Z2031,(R u123 Z3101 123),Z716⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2258,Z3651,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z308,Z1507,(R u123 Z2640 123),Z4005⟩,⟨Z551,(R u98 Z1837 98),Z2904,(R Z4104 u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2057,Z3177,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2331,Z3901,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z345,(R u63 Z1572 63),Z2703,Z4033⟩,⟨(R Z612 u80 80),(R u98 Z1936 98),Z2947,Z4123⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2148 98),(R u63 Z3239 63),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1236,(R Z2379 u109 109),Z3923,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
