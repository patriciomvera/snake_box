import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2576989 : Store4 := (node (node (node (node (node (lf 90119) (lf 3825655861) (lf 68726792478765) (lf 128653464518686)) (node (lf 86321931657363) (lf 1876173) (lf 8658034785) (lf 138550948364346)) (node (lf 157236471259158) (lf 7852433429) (lf 3522881) (lf 16107110512)) (node (lf 129205167038635) (lf 139103322218709) (lf 3187075) (lf 129205167038635))) (node (node (lf 4764917767) (lf 1414163272302936090) (lf 1974385) (lf 15033720928)) (node (lf 1677910037) (lf 58829979639883) (lf 3383707) (lf 16913031292)) (node (lf 319523) (lf 1777753) (lf 3473755) (lf 319523)) (node (lf 15906250925) (lf 12913153249393756454942) (lf 10200834072) (lf 15906250925))) (node (node (lf 11476885643) (lf 68723570860061) (lf 66528306159669) (lf 15369355310)) (node (lf 50029859659787) (lf 893005) (lf 3260709) (lf 131956025983066)) (node (lf 1876141) (lf 12765570287955625000986) (lf 3178857) (lf 1876141)) (node (lf 131953275011240) (lf 1876195) (lf 138548666662936) (lf 131953275011240))) (node (node (lf 3422740499) (lf 175930450870328) (lf 14020102025498824900700) (lf 15704342582)) (node (lf 120409073868947) (lf 7584096335) (lf 3424567) (lf 16108003440)) (node (lf 7046897705) (lf 51133398294557) (lf 3359091) (lf 7046897705)) (node (lf 12416622771) (lf 131957033566376) (lf 10469916700) (lf 12416622771)))) (node (node (node (lf 1335431) (lf 66524279136281) (lf 110016824868412175078228012) (lf 138549069316126)) (node (lf 30238650343447) (lf 56630151012359) (lf 3162371) (lf 14631329882)) (node (lf 720663361889681550) (lf 14832836821) (lf 3260741) (lf 16912449656)) (node (lf 6862972516324592599178) (lf 139103322218653) (lf 3416479) (lf 6862972516324592599178))) (node (node (lf 13355835527) (lf 102816351084699) (lf 132506990739632) (lf 16107044899)) (node (lf 972878684850667668) (lf 129207314784459) (lf 3424537) (lf 15369617486)) (node (lf 1368227) (lf 1549291054346960920) (lf 3318163) (lf 1368227)) (node (lf 20267261994) (lf 123709890961569) (lf 102264782405656) (lf 20267261994))) (node (node (lf 113810124955787) (lf 8389107741) (lf 68727597867061) (lf 11677876270)) (node (lf 87421711769739) (lf 15906611405) (lf 3162411) (lf 15033213024)) (node (lf 30239724216359) (lf 121510733439131) (lf 3391851) (lf 30239724216359)) (node (lf 63225878470707) (lf 57731273482279) (lf 95667980976156) (lf 63225878470707))) (node (node (lf 10403094675) (lf 1630403) (lf 139104127525053) (lf 16912449590)) (node (lf 1286173) (lf 925793) (lf 3359035) (lf 16912449637)) (node (lf 15637749927) (lf 68725987057749) (lf 3539315) (lf 15637749927)) (node (lf 12685090997) (lf 1630362445917470762) (lf 10940039198) (lf 12685090997)))) (node (node (node (lf 1597579) (lf 12416614552) (lf 139104127639757) (lf 12482723875)) (node (lf 87421443301523) (lf 13490512007) (lf 3293443) (lf 835651)) (node (lf 87421510402190) (lf 14564352199) (lf 3211591) (lf 87421510402190)) (node (lf 4094009387) (lf 9298154428528259072156) (lf 3383707) (lf 4094009387))) (node (node (lf 204807) (lf 846779546229620890) (lf 64329148424243) (lf 1335416)) (node (lf 17044376608779) (lf 129207314768011) (lf 3522845) (lf 13825359950)) (node (lf 10773348927599370633250) (lf 15101272217) (lf 3490145) (lf 10773348927599370633250)) (node (lf 97318524510351) (lf 15101264032) (lf 123155503644696) (lf 97318524510351))) (node (node (lf 113811198697607) (lf 851282596235411612) (lf 134705476960436) (lf 548918)) (node (lf 120407060603027) (lf 1504253957890457670) (lf 3408175) (lf 131956428636256)) (node (lf 56628540203047) (lf 120960977617050) (lf 3244397) (lf 56628540203047)) (node (lf 102816485367955) (lf 1908841) (lf 113260167282716) (lf 102816485367955))) (node (node (lf 14161207443) (lf 1459221260487196738) (lf 139104060407996) (lf 123157785346106)) (node (lf 121506840682651) (lf 14698586323) (lf 3506491) (lf 933990)) (node (lf 58827026571307) (lf 123709890977997) (lf 3252619) (lf 58827026571307)) (node (lf 31339772796967) (lf 129758144512202) (lf 10603749406) (lf 31339772796967)))) (node (node (node (lf 1105927) (lf 33539064422427) (lf 9298240007368016167116) (lf 13825761358)) (node (lf 10268893319) (lf 15638012103) (lf 3449251) (lf 16107724912)) (node (lf 123705863938201) (lf 1728711) (lf 3277145) (lf 123705863938201)) (node (lf 11879686315) (lf 6510338079) (lf 3506559) (lf 11879686315))) (node (node (lf 5033517067) (lf 4094124077) (lf 1666395090623021106) (lf 13087653934)) (node (lf 50031738724379) (lf 1679437) (lf 3522847) (lf 14630559834)) (node (lf 1417385) (lf 1794139) (lf 3424615) (lf 1417385)) (node (lf 96218677297294) (lf 827491) (lf 128653061865496) (lf 96218677297294))) (node (node (lf 927837190347636870) (lf 175930450870328) (lf 13872528070710125199416) (lf 15033172022)) (node (lf 120407194820755) (lf 13893189774) (lf 3162419) (lf 835685)) (node (lf 96218610196615) (lf 53332555817037) (lf 3441009) (lf 96218610196615)) (node (lf 4094074931) (lf 66528037642281) (lf 15369207836) (lf 4094074931))) (node (node (lf 7748434236364146507923) (lf 1679561) (lf 8658067569) (lf 128655343566906)) (node (lf 52228882915351) (lf 5973385299) (lf 3408193) (lf 15704408170)) (node (lf 58827026554891) (lf 121510733455517) (lf 3449251) (lf 58827026554891)) (node (lf 1396146674501828630) (lf 1941613) (lf 123155906297886) (lf 1396146674501828630))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825655849) (lf 68727060930637) (lf 131951999451166)) (node (lf 99516339658901) (lf 1876181) (lf 1056889) (lf 13825065027)) (node (lf 88521357615255) (lf 14564368595) (lf 3547567) (lf 138554572243056)) (node (lf 102816082649227) (lf 123709890928797) (lf 3219847) (lf 102816082649227))) (node (node (lf 4765048839) (lf 1414162721943142426) (lf 1657395039200706664) (lf 835619)) (node (lf 10330573028832560988180) (lf 58829174300683) (lf 3178773) (lf 119860592590926)) (node (lf 352291) (lf 66526963769429) (lf 3490139) (lf 352291)) (node (lf 15906349229) (lf 1843297) (lf 10939990040) (lf 15906349229))) (node (node (lf 13624369291) (lf 8389107765) (lf 68727329415253) (lf 11677777966)) (node (lf 50031738740763) (lf 7315628109) (lf 3309861) (lf 14630666330)) (node (lf 1876149) (lf 12765570287955624935450) (lf 3309929) (lf 1876149)) (node (lf 1466419) (lf 1908965) (lf 86871887822876) (lf 1466419))) (node (node (lf 5570224147) (lf 581699) (lf 14020102025498824900668) (lf 16107044918)) (node (lf 120409073868939) (lf 794703) (lf 3473719) (lf 1876082)) (node (lf 860201) (lf 68725718605901) (lf 3391859) (lf 860201)) (node (lf 12685058227) (lf 128108407095464) (lf 10469965852) (lf 12685058227)))) (node (node (node (lf 1597575) (lf 8120639541) (lf 139104396091627) (lf 11678277678)) (node (lf 30238247673863) (lf 1468216364241534982) (lf 3187075) (lf 15033172035)) (node (lf 87971601793174) (lf 16443449557) (lf 3293509) (lf 87971601793174)) (node (lf 8633859947400709554314) (lf 139103053717661) (lf 3441021) (lf 8633859947400709554314))) (node (node (lf 11208417415) (lf 103366643826858) (lf 16175169712) (lf 16107462768)) (node (lf 972878685320454294) (lf 129207314800843) (lf 3244315) (lf 13825261646)) (node (lf 1400995) (lf 15101272277) (lf 3375457) (lf 1400995)) (node (lf 20267261990) (lf 15101296856) (lf 13087473688) (lf 20267261990))) (node (node (lf 113811198697611) (lf 139100906021045) (lf 112434528969722038816768052) (lf 11677925422)) (node (lf 102815008792731) (lf 1695823) (lf 3309867) (lf 15369764960)) (node (lf 56628003282983) (lf 121510733373595) (lf 3441003) (lf 56628003282983)) (node (lf 63225610002451) (lf 1612345848116297798) (lf 10469425180) (lf 63225610002451))) (node (node (lf 12013707411) (lf 1663171) (lf 139104597410012) (lf 13087752250)) (node (lf 1279072875734867994) (lf 1728595) (lf 3391803) (lf 16913309820)) (node (lf 12416589993) (lf 68725987057741) (lf 3277173) (lf 12416589993)) (node (lf 16443187381) (lf 1630362445917274154) (lf 95668115193886) (lf 16443187381)))) (node (node (node (lf 1335443) (lf 12416516248) (lf 139104127639725) (lf 12483584058)) (node (lf 10268893331) (lf 13893165191) (lf 3326211) (lf 1597542)) (node (lf 88521357631641) (lf 1777875) (lf 3342663) (lf 88521357631641)) (node (lf 7315234859) (lf 9298167940976408625308) (lf 3408255) (lf 7315234859))) (node (node (lf 1138699) (lf 102816283967642) (lf 1666395641519816786) (lf 16912449571)) (node (lf 32437673631771) (lf 8043708269824413548682) (lf 3359007) (lf 13825409102)) (node (lf 1384611) (lf 14564270233) (lf 3514795) (lf 1384611)) (node (lf 96768768688294) (lf 63229100089443) (lf 10201374744) (lf 96768768688294))) (node (node (lf 113811198828687) (lf 1135011022429913244) (lf 1135041811574325428) (lf 1597494)) (node (lf 120407060603019) (lf 113813078204559) (lf 3440943) (lf 15033319520)) (node (lf 56628003266567) (lf 120960977551514) (lf 3309933) (lf 56628003266567)) (node (lf 102266662445218) (lf 66528037642343) (lf 119857237147676) (lf 102266662445218))) (node (node (lf 12013756563) (lf 1646787) (lf 1056863) (lf 12483076154)) (node (lf 121506840682645) (lf 14295916691) (lf 3522875) (lf 983142)) (node (lf 58827831877675) (lf 139103322218715) (lf 3375481) (lf 58827831877675)) (node (lf 31339772698647) (lf 129758144512170) (lf 13087522846) (lf 31339772698647)))) (node (node (node (lf 319495) (lf 32439015923739) (lf 8855504637150434525356) (lf 14630469667)) (node (lf 10671546515) (lf 15638143177) (lf 3482023) (lf 1597554)) (node (lf 88521290514584) (lf 1728663) (lf 3359067) (lf 88521290514584)) (node (lf 12684992683) (lf 6376087631) (lf 3539327) (lf 12684992683))) (node (node (lf 10403045515) (lf 4094124061) (lf 2007157) (lf 113261375242286)) (node (lf 32437673615379) (lf 630859) (lf 3178789) (lf 15369715802)) (node (lf 1482921) (lf 52233044189211) (lf 3457383) (lf 1482921)) (node (lf 132503030849709) (lf 860261) (lf 131951596797976) (lf 132503030849709))) (node (node (lf 1204243) (lf 175930450870328) (lf 13872528070710125068344) (lf 827446)) (node (lf 102815008776331) (lf 13893157006) (lf 3277107) (lf 1876070)) (node (lf 92370185240710) (lf 68725987057755) (lf 3457393) (lf 92370185240710)) (node (lf 7852171315) (lf 13282160193960349040680) (lf 10469818396) (lf 7852171315))) (node (node (lf 15944596496403) (lf 1745097) (lf 8658067553) (lf 131953878499386)) (node (lf 157232243359766) (lf 6241820755) (lf 3440961) (lf 15704457322)) (node (lf 90067113590792198824411146) (lf 139103053766861) (lf 3473785) (lf 90067113590792198824411146)) (node (lf 1396146674501730326) (lf 68727060930667) (lf 10604027934) (lf 1396146674501730326))))) (node (node (node (node (lf 1138823) (lf 3825655833) (lf 68727060930605) (lf 10604134430)) (node (lf 1237015) (lf 1026937276964864194) (lf 1056881) (lf 13826023502)) (node (lf 88521357615247) (lf 14832804051) (lf 3178821) (lf 983154)) (node (lf 129205167055019) (lf 139103322218701) (lf 3375485) (lf 129205167055019))) (node (node (lf 10134610055) (lf 103916399648939) (lf 132507057856689) (lf 1335398)) (node (lf 828750302635278484) (lf 120410416455883) (lf 3277077) (lf 123159127523406)) (node (lf 417827) (lf 66526426865689) (lf 3539291) (lf 417827)) (node (lf 1433647) (lf 6510338141) (lf 95667712540696) (lf 1433647))) (node (node (lf 13624500363) (lf 4094009373) (lf 68727329415221) (lf 128654538260526)) (node (lf 85232590957988797898440714) (lf 14832738507) (lf 3326245) (lf 14630715482)) (node (lf 1026919682631073954) (lf 12765561280206010400794) (lf 3342697) (lf 1026919682631073954)) (node (lf 32439284441139) (lf 1941733) (lf 10469269532) (lf 32439284441139))) (node (node (lf 5570256915) (lf 680003) (lf 14020102025498824769596) (lf 933942)) (node (lf 6862900449933387776138) (lf 925775) (lf 3506487) (lf 983141)) (node (lf 11879653543) (lf 51133398229021) (lf 3424627) (lf 11879653543)) (node (lf 12148170901) (lf 1925227) (lf 138548935098396) (lf 12148170901)))) (node (node (node (lf 1204363) (lf 8120639529) (lf 132507057873101) (lf 442403)) (node (lf 30238650327059) (lf 13893181639) (lf 3227907) (lf 15033983072)) (node (lf 87971601793166) (lf 16443482325) (lf 3342661) (lf 87971601793166)) (node (lf 8633913990596238000266) (lf 139103053652125) (lf 3539325) (lf 8633913990596238000266))) (node (node (lf 13356032135) (lf 103366643826842) (lf 16175136944) (lf 1335410)) (node (lf 1269787) (lf 120410416439435) (lf 3375389) (lf 128656685744206)) (node (lf 1466531) (lf 14564368537) (lf 3408225) (lf 1466531)) (node (lf 166029410254886) (lf 123709823844512) (lf 113259898847256) (lf 166029410254886))) (node (node (lf 96217938911367) (lf 139100906021037) (lf 112434676557187076642734132) (lf 138550143057966)) (node (lf 120407194837147) (lf 6375989323) (lf 3391789) (lf 15033221216)) (node (lf 56628540153895) (lf 120410684874907) (lf 3457387) (lf 56628540153895)) (node (lf 92484965266054652776169490) (lf 1612345848116297766) (lf 102265050841116) (lf 92484965266054652776169490))) (node (node (lf 10403111059) (lf 1728707) (lf 139104597409980) (lf 113262180548666)) (node (lf 1279072875734867988) (lf 63228026183699) (lf 3440955) (lf 15704342630)) (node (lf 15637815465) (lf 68725987057693) (lf 3309941) (lf 15637815465)) (node (lf 16443220149) (lf 1630361895557480490) (lf 10603642910) (lf 16443220149)))) (node (node (node (lf 1597587) (lf 1531963) (lf 139104396091597) (lf 1597603)) (node (lf 87421443301511) (lf 927851487757353094) (lf 3350935) (lf 15704342595)) (node (lf 123705863954589) (lf 1777863) (lf 3490127) (lf 123705863954589)) (node (lf 7315365933) (lf 6510338139) (lf 3441023) (lf 7315365933))) (node (node (lf 2885902347) (lf 1548349) (lf 1666395641519816754) (lf 16912769148)) (node (lf 50029859676187) (lf 8634004080183119200394) (lf 3440927) (lf 138552290541646)) (node (lf 1417379) (lf 123709622493337) (lf 3359079) (lf 1417379)) (node (lf 96768768688270) (lf 125359560868002) (lf 15369175064) (lf 96768768688270))) (node (node (lf 783713206178758790) (lf 1135011022429847708) (lf 66527500640313) (lf 13825065014)) (node (lf 120409073885339) (lf 13893189830) (lf 3457327) (lf 15033368672)) (node (lf 56628540137479) (lf 120410617757850) (lf 3285391) (lf 56628540137479)) (node (lf 98968060313746) (lf 62129454243881) (lf 123155772080156) (lf 98968060313746))) (node (node (lf 14161240211) (lf 1679555) (lf 25636634718) (lf 15369453626)) (node (lf 121508719763613) (lf 14698569875) (lf 3350935) (lf 16912449638)) (node (lf 32438747488267) (lf 123709890977949) (lf 3408249) (lf 32438747488267)) (node (lf 30239992635415) (lf 129758144315562) (lf 113260301500446) (lf 30239992635415)))) (node (node (node (lf 581639) (lf 1414163272303001642) (lf 9298226494919463764140) (lf 14631067738)) (node (lf 10671546503) (lf 127557845983430) (lf 3514795) (lf 983107)) (node (lf 123156108132508) (lf 1630359) (lf 3391835) (lf 123156108132508)) (node (lf 15906218155) (lf 6376087583) (lf 85772107743256) (lf 15906218155))) (node (node (lf 11476787339) (lf 8389107771) (lf 68727597867123) (lf 119858445107246)) (node (lf 50029859659795) (lf 7315497035) (lf 3195173) (lf 14630568026)) (node (lf 1876137) (lf 50033349713947) (lf 3506535) (lf 1876137)) (node (lf 132503030849705) (lf 893029) (lf 10201481240) (lf 132503030849705))) (node (node (lf 3422724115) (lf 21475885116) (lf 13872528070709319761976) (lf 1876022)) (node (lf 120407194820747) (lf 113813011087502) (lf 3359031) (lf 15705350250)) (node (lf 1384489) (lf 53332555816989) (lf 3482023) (lf 1384489)) (node (lf 4094107701) (lf 13282196226605860028456) (lf 128653330300956) (lf 4094107701))) (node (node (lf 46731190542357) (lf 1876169) (lf 1056893) (lf 12483182650)) (node (lf 1288081172555055126) (lf 7852433491) (lf 3473729) (lf 138554169589866)) (node (lf 102816082665643) (lf 121510733389981) (lf 3506553) (lf 102816082665643)) (node (lf 1396146124410372118) (lf 62129722712109) (lf 15369224222) (lf 1396146124410372118))))) (node (node (node (node (lf 1204359) (lf 8120639543) (lf 110016382146554406048989228) (lf 10604183582)) (node (lf 30238247673875) (lf 1630279) (lf 1056865) (lf 14630469699)) (node (lf 88521357582479) (lf 14295916693) (lf 3195205) (lf 16912449650)) (node (lf 129204361715851) (lf 123709890863261) (lf 3391869) (lf 129204361715851))) (node (node (lf 11208351879) (lf 103916399583387) (lf 16175169768) (lf 15704809578)) (node (lf 972865490711134356) (lf 129206509478091) (lf 3375385) (lf 13825253454)) (node (lf 811043) (lf 66526963769369) (lf 3211615) (lf 811043)) (node (lf 166029410254886) (lf 12987084341976450695256) (lf 10200989720) (lf 166029410254886))) (node (node (lf 96217938911371) (lf 8389107757) (lf 68727597867093) (lf 131953073193006)) (node (lf 87421711769747) (lf 15906480331) (lf 3211559) (lf 138553095848026)) (node (lf 1368103) (lf 121510733439179) (lf 3359083) (lf 1368103)) (node (lf 63225610018867) (lf 2007269) (lf 10940022812) (lf 63225610018867))) (node (node (lf 5570453523) (lf 811075) (lf 14020102025498287898684) (lf 983094)) (node (lf 8043618171440365453450) (lf 925773) (lf 3522871) (lf 1876088)) (node (lf 12416524455) (lf 68725718605853) (lf 3506547) (lf 12416524455)) (node (lf 16443154611) (lf 1630362445917470794) (lf 10603487262) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 8120639513) (lf 132507057873069) (lf 1335350)) (node (lf 30238650327047) (lf 113812943986823) (lf 3260675) (lf 1876163)) (node (lf 87971601760398) (lf 14832803989) (lf 3162439) (lf 87971601760398)) (node (lf 8633913991695749628042) (lf 8265136760400524181660) (lf 3359103) (lf 8633913991695749628042))) (node (node (lf 891803995751956615) (lf 103366643761306) (lf 64329148555315) (lf 983075)) (node (lf 17044376608787) (lf 129206509461643) (lf 3391773) (lf 131955220676686)) (node (lf 1859747) (lf 15101272265) (lf 3440993) (lf 1859747)) (node (lf 97318524510375) (lf 15101296800) (lf 119856968712216) (lf 97318524510375))) (node (node (lf 113810124955783) (lf 139100906021021) (lf 138554908639412) (lf 12482723894)) (node (lf 102814874558611) (lf 52232104534087) (lf 3359023) (lf 128657893703776)) (node (lf 30239724199943) (lf 120960977617098) (lf 3506539) (lf 30239724199943)) (node (lf 92487031319405306755432466) (lf 1612345298024710182) (lf 13087506460) (lf 92487031319405306755432466))) (node (node (lf 12013723795) (lf 1859779) (lf 139104597278908) (lf 119859250413626)) (node (lf 103914654638235) (lf 12470404363979179180050) (lf 3473723) (lf 16107044966)) (node (lf 1400875) (lf 123709890978005) (lf 3342709) (lf 1400875)) (node (lf 9002857885867424759956) (lf 130307900137643) (lf 102265185058846) (lf 9002857885867424759956)))) (node (node (node (lf 873787397950750854) (lf 33539064487963) (lf 139104396091565) (lf 13825064995)) (node (lf 10671562903) (lf 14564270279) (lf 3416479) (lf 15705071722)) (node (lf 123705863954585) (lf 14564253847) (lf 3162451) (lf 123705863954585)) (node (lf 1351139265865949226) (lf 6510338127) (lf 3473791) (lf 1351139265865949226))) (node (node (lf 5033385995) (lf 4094124085) (lf 1666395641519685682) (lf 11677384750)) (node (lf 50029725442059) (lf 8634058123378647646346) (lf 3490079) (lf 123159932829786)) (node (lf 1482915) (lf 123709622395033) (lf 3408231) (lf 1482915)) (node (lf 96768768655502) (lf 1876069) (lf 10201382936) (lf 96768768655502))) (node (node (lf 927828394254614662) (lf 1135011022027194524) (lf 13872528070710125199448) (lf 14630469686)) (node (lf 102815008776339) (lf 113813011087502) (lf 3522863) (lf 138553498501216)) (node (lf 88858040197222780681601030) (lf 1810525) (lf 3375473) (lf 88858040197222780681601030)) (node (lf 1482805) (lf 66527500754985) (lf 10469810204) (lf 1482805))) (node (node (lf 14161436819) (lf 1745091) (lf 8658067577) (lf 12483084346)) (node (lf 1302559) (lf 981901281160872082) (lf 3375425) (lf 131957099724906)) (node (lf 58827831894059) (lf 139103053766869) (lf 3424633) (lf 58827831894059)) (node (lf 1396146674501828646) (lf 129207784521898) (lf 119857371365406) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 1414163272303001626) (lf 9298240007367613317292) (lf 15033172003)) (node (lf 1253401) (lf 1663051) (lf 3547567) (lf 1597560)) (node (lf 123156108116120) (lf 118761350283414) (lf 3440987) (lf 123156108116120)) (node (lf 12685025453) (lf 6375989279) (lf 86871619387416) (lf 12685025453))) (node (node (lf 13624270987) (lf 68723570860085) (lf 66528306159701) (lf 123156980039726)) (node (lf 32437673615371) (lf 761933) (lf 3227941) (lf 128657491050586)) (node (lf 1482925) (lf 12765570287955625001034) (lf 3539303) (lf 1482925)) (node (lf 97318457409704) (lf 958565) (lf 10201530392) (lf 97318457409704))) (node (node (lf 1812127763) (lf 21475885112) (lf 2072701) (lf 835638)) (node (lf 120409073901723) (lf 6510207053) (lf 3408183) (lf 16107044965)) (node (lf 3825541159) (lf 68725718605909) (lf 3539313) (lf 3825541159)) (node (lf 7852171285) (lf 132506789159081) (lf 131951865233436) (lf 7852171285))) (node (node (lf 10182981059645553156114) (lf 1745101) (lf 8658034801) (lf 12483231802)) (node (lf 157236471259162) (lf 7852499029) (lf 3506497) (lf 16107061360)) (node (lf 129204361732267) (lf 139103053766813) (lf 3539321) (lf 129204361732267)) (node (lf 1515577) (lf 68726792478797) (lf 10604036126) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b54385c2e10d65 0x99c1e5470d8e02 0x49c1e6426784c6 0x164429a41278242) (w 0x12ce2c884b28a6b 0x15e4269470f89ee 0x1c4e01e82d88e23 0x1c5636683d30da9)) (q (w 0x13da38bc3270b6d 0xc9c2dd47198b22 0x140238dc7010da2 0x1c7612f8501893e) (w 0x1c5e37987170d99 0x13ec38fc5790aed 0x1c8e12f84590e43 0x15662bb85790ab1))) (q (q (w 0x133a392c3330509 0x15e429747278b22 0xf4c22b452f8aee 0x12842c784748e53) (w 0x1cb62c885728e57 0x14ac397c5910b1d 0x14d42b9473188ea 0x1cd62c884e88e67)) (q (w 0x180a39bc2e90ddd 0x13ec12f473985d2 0x116c2bbc5770932 0xf3c24d853a8e77) (w 0x1cbe39785728e7b 0x133a39fc72908ea 0x1cb426e47418e32 0x1d0e155834e8e5b)))) (q (q (q (w 0xfc23a2c1850455 0xb523a3c26b04de 0xec16c47498526 0x1d3624f84b88e97) (w 0x102425f85710aa1 0x12fe0c281b88813 0x8ba2a8c151034d 0x1c9c2ab474f82de)) (q (w 0x1d4e063810c8ea3 0x166a2ccc59908e9 0x12e625c8475093e 0x17ba3aac23b0bbd) (w 0x19ea3abc5eb030a 0x1d6e338875985d2 0x43a3aec1510355 0x30c07f475f812a))) (q (q (w 0xe541cc85f68ec3 0x1adc1ce85f88ec7 0x5dc0d447638ec6 0x13662c084d88ecb) (w 0x9623b3c20703ed 0x15642114769847a 0xfec2acc3d308ba 0x224080476b88ee)) (q (w 0x66c0ce846c8edb 0x1dc639a84f68edf 0xfc23b9c40b084d 0xcdc1d847758816) (w 0x161c2c4852c8eef 0x1de6127822c8a5b 0x4323bdc097021d 0x25c053477d80a6))))) (q (q (q (q (w 0x12842c2477f8662 0x14c629985308f03 0x14cc28a478389fe 0x1e1624c84e08a2b) (w 0x1e1e2c3858909f1 0x34c00b478984ba 0x164428d40d181a2 0x13c23c5c52b0a37)) (q (w 0x1624275478d893a 0x1e363c685228f1f 0x1e46344861d002d 0x1e4e31a86a1002d) (w 0x1e56310868d002d 0x1e5e3358613002d 0x131413884950a19 0x1e6e17a80168f33))) (q (q (w 0xeba2cac59508e9 0xcdc19a8285070a 0xe04142479d8762 0xa941a9479f870a) (w 0xcb439247a186f6 0x18f402986a2865b 0x1e4402486a28e4b 0x1e9624d84d48f47)) (q (w 0x1dfa3d3c4fd0356 0x124352477f822e 0x1c9c2c247a98f2a 0x1eb626781aa8f57) (w 0x14c31f47af8942 0x1e6c1aa47b18d4a 0x4400a80e48f37 0x1ece06e801681cb)))) (q (q (q (w 0x9b41a747b581b2 0xe5435d47b784d6 0xe5436347b98d96 0x164426e47bb8dae) (w 0x116c39681fa8f7b 0x116a3dfc6d50cb2 0x1ef427b47c18e42 0x11aa3e2c1fb0f87)) (q (w 0x12d23e3c3c5078e 0x183c00b44b58f0a 0x15742cb47c98ca6 0x13560d5847509aa) (w 0xa1226bc49f09ad 0x16242c347cb86f6 0x127624e84b68f9b 0x196425bc2070da9))) (q (q (w 0x1f4602981108f9f 0x9c23e9c0490219 0xf1c23647d58a0a 0x125426247d7878a) (w 0x1c41a844958262 0x1e0e3c1825c898b 0x18ea3ecc0df0221 0x1e423edc049008e)) (q (w 0x1f7606f80db01ae 0x1f7e06d80d7002d 0x1f8632c87c504c1 0x972204c4090261) (w 0x162428e47e38f4e 0x1f9625a80fa8a3b 0xeaa3f3c4830c0d 0xa3416d47e98f3e)))))) (q (q (q (q (q (w 0x121c24186d48fd7 0x1c4638884e08fdb 0xfc02a47ef8356 0xa1202ac2db05aa) (w 0xebc16a826b058a 0x18ec1cf85ea8fe3 0x1fd6156834e8fe7 0x1fde11e823b0bc9)) (q (w 0x11d412e87190b1d 0x176a3fcc2490b1f 0x19323fdc6770476 0x1b123fec5c90492) (w 0x1aca3ffc607073a 0x5a400c607073e 0x5a401c60b0c72 0x17fa402c6850c32))) (q (q (w 0x1802403c6cd0732 0x1b3a404c6050766 0xe64369880b8766 0xe6436548099012) (w 0xe642f4480d8bfa 0x12e4080480f8c42 0x204e14d842c9023 0x1ada2adc49b0ab5)) (q (w 0x20562ea86d706ce 0x15cc40bc5910a8d 0x9040bb82209033 0x84c09d82109037) (w 0x84e23985768423 0x15de23987a704bd 0x13dc12f47a782a2 0x75240fc4a1103b)))) (q (q (q (w 0x2086115822f00e6 0x15923a8c7510845 0x10d427688238af2 0x209612081c9043e) (w 0x1c541f4881908b1 0x209e36a847307f6 0x1582414c47304bd 0xfe421545918b22)) (q (w 0x20b614982da9057 0x20be149805105b5 0x20c604b81130215 0x1c6612d87190a8d) (w 0xd441aa82c50569 0x69439280531067 0xd5418c82dc906b 0xe641cb87630bea))) (q (q (w 0x9a4136831e906f 0xe543d387249073 0x9ac16a483b872e 0x13c00b483d84d2) (w 0x1e1e3c3825a907f 0xdb4124884188ca 0x2116196831e9087 0x24c1aa82a505a6)) (q (w 0x1e9c2f5484785ea 0xe641cb85f500a2 0x210e23988429093 0xe641cb882d0be9) (w 0x213640b85849097 0xde43f5c7eb0509 0xa9400b82f506a2 0x212c0688837055a))))) (q (q (q (q (w 0x17d4407880d0ec6 0x213e1cc85f3072e 0x70c0e482330bdd 0x15841f6843502de) (w 0x116c2b984a10a8e 0x5c423859f064e 0x17d4239829f055a 0x18142f685f3072e)) (q (w 0xc6402a48518732 0xd5417a80170096 0xe5c2fa80d110a2 0xe64302843d0be6) (w 0xa74178828490a7 0x116419083d1063e 0x1eb4250857308b6 0x1eb62f98473054a))) (q (q (w 0x21562b1858909bd 0x215e0e4843503ee 0x17ac0a887ad05a9 0x214c1498051004a) (w 0x203c4068763109e 0x201c2f683970bea 0x1eb61cc8605087a 0x213e16a831906a9)) (q (w 0x10d423287810ac1 0x1e0623981c90482 0x5c429c29305b9 0xfe4213860290b3) (w 0xd54066839290b7 0x9b413a82770f6e 0xdb43c0427784d6 0xe4c184831e90bb)))) (q (q (q (w 0xd541a882a505a6 0xe4e04d80d905ea 0x217e04e809b002d 0x21861aa8111055a) (w 0x36406e882d002d 0x21961e2841c90c7 0x434036809d0f65 0x7a411647b3821e)) (q (w 0x1f342ba486783c2 0x21ae22c846110d3 0x2186088831b10c1 0x13dc12d486390c6) (w 0x96c3b8821e90db 0x1c4638881f690df 0x21c60e48177035a 0x8cc439c19b0315))) (q (q (w 0xf44394875845a 0x1ada439c22d0466 0x122243bc6a50736 0xc25d88798b02) (w 0x5c40bc887b8262 0x21f621f845a82f3 0x7da43fc32708b5 0x10f430347ef8fde)) (q (w 0x10f442185c29103 0x180430386050f5a 0x8b23d6c3990c12 0x16140378465046a) (w 0x137419084a1063e 0xb4c04481fb0f7e 0xd441aa85b106ae 0x1a3423980e1108e))))))) (q (q (q (q (q (q (w 0x1a9436986d5087a 0x158a3dfc2f5073e 0x215c33848838b12 0x14402587950f7e) (w 0x1b4c1cf843d0d4a 0x1b5c31f85f90daa 0x1d8c40688090f5a 0xbd441947bf8f4e)) (q (w 0x13435b879501b2 0x18fc165839b008e 0x20d2419c68d0f62 0x13440280d905ea) (w 0x20d63ed87250c76 0x70c22d872d03ed 0x3cc2d28079064e 0xe4c42383510216))) (q (q (w 0x10f406c809b05ea 0x182c326864b002e 0x14c02786490c82 0x1c943ed8277106a) (w 0x1efc4198395072e 0x15ca396c4730f4e 0x70c22d84350b22 0x3cc2d28079064e)) (q (w 0xe4c42383510216 0x10f406c809b05ea 0x193432580170766 0x191432486410c16) (w 0x9dc41a8053009e 0xe541cb87250fb6 0x7e2322c4731066 0x1b423dfc43510aa)))) (q (q (q (w 0x66c413841d0856 0x8b4119816f0362 0x1efc0e181c90ce2 0xd542d882a50112) (w 0x1b3c346880d108e 0x1b4c36b86d5087a 0x12c028879505ea 0x18fc2fc839f0d4a)) (q (w 0x19143b188090f5a 0x19c2413c72d02a2 0x34407085d5104a 0x12c3ca8827015a) (w 0xe7c21e86a500a2 0x18fc2fc86d50da6 0x20243d6868d0dae 0x5443228763101e))) (q (q (w 0x1cb636686458e5a 0x211c12f87170f81 0x124027801701b2 0x1a4c40386bd0db6) (w 0x11cc37986ab0c4a 0x19143968397072a 0x1bcc21e86f48e2f 0x191632286f10e2e)) (q (w 0x70c25085610869 0x3cc12f807909ee 0xbd41c9810b06a2 0xecc00b80d90136) (w 0x1994024804f087a 0x17b433086670cbe 0x183c33486570caa 0xe5432284730ca6))))) (q (q (q (q (w 0x2072079c399072e 0x3cc32c439388e6 0xfe421340f38c8a 0x1c5e10485b08c8b) (w 0x1cb621a885503f9 0x158c24b84d10355 0x20763e780f28f5b 0x20962fa86851069)) (q (w 0x12400b80d9108d 0x18c434f85bf009e 0x1b1430386e70d66 0x20d610386fa904f) (w 0x215e1038205104d 0x972440c8810c11 0xe6442b48858492 0x207442bc395072e))) (q (q (w 0x211c2d3488781e6 0x12400b80d9041e 0x195c32a8667009e 0x194c32e860f0bda) (w 0x6a43a0825c9113 0xe6444388888e83 0x3cc40e8395072e 0x122c244800281e7)) (q (w 0x207615682d88913 0x1c123c7c78f0a6d 0x7ec0fe82090392 0x222601682da910f) (w 0x131606c84c50221 0xe4a445c43d086d 0x22360fd84dd0942 0x632447c77104b9)))) (q (q (q (w 0x162426848918332 0x225611e825c9127 0x1e24232489789ee 0x222644481b89133) (w 0x22460dc8891036d 0x226e0fc881f09b9 0x2276094812b0371 0x81c2df48919122)) (q (w 0x1dc4110489f840a 0x11cc11e825b0ee3 0x3cc44e88629143 0x10f442e486384ee) (w 0x18b42e386130766 0x18c4313860f0c4a 0x20b43c98795002e 0x18de103863690bb))) (q (q (w 0x37c06c80cd10b9 0x217613b80f301ba 0x10f430981c90e59 0x182c11981510766) (w 0x189c30786250c5a 0x4ac09686310c6a 0x21740888861010a 0x18d613b80f310c6)) (q (w 0xe5c2e882071085 0xe5c358472d887a 0xe5c32a485d8da6 0xe5c35948638cb2) (w 0xe5c36b48a38daa 0x37c1a848a58d6a 0x72417583570ce2 0x161c21a843308ca)))))) (q (q (q (q (q (w 0x13e425084970ac2 0xecc124825b09ee 0x1b3c3e786cd0baa 0x10f443184730e5a) (w 0x1efa453c85d1146 0x19c41d988a98392 0x22ae36787cf0d9a 0x19b41d9889f1151)) (q (w 0x22ac1cb86ad0d56 0xdf415a8045045e 0xc6c1a8835501ea 0x4440868831010a) (w 0x10f443188a7019a 0xd52453c85d1146 0x229c45248a9808a 0x18d607982770c6a))) (q (q (w 0x21dc1ca83970d45 0xb6c14987dc90ef 0x70c0228232914f 0x26c3df82dd0f22) (w 0x444042831d013a 0x22ae36186570196 0x126405684ed043d 0x10d404285650222)) (q (w 0x19bc0e4823d0f7e 0x81c42185d31156 0x1b0c36283b3087a 0xe5435f86570d7a) (w 0x119419d821e9087 0x12642c284ed047a 0x10d42b085650942 0x1efa19dc4730392)))) (q (q (q (w 0x19640888085096e 0x20b43ef48ab8da6 0x188434688ab115b 0x1b5421e833b0ce2) (w 0x1adc36686cf0766 0x21dc42186590da6 0x22ae07986350f76 0x26c16e80450f29)) (q (w 0x444119831d013a 0x19c445581c3115a 0x1adc1d9843d0676 0x196436a86cd0da6) (w 0x210c34686210d9e 0x3cc31a87bb10ee 0x18d642683ec8677 0x8cc11a816f08ca))) (q (q (w 0x1d3a421c473045a 0x152c23283ed046a 0x159425084990b0a 0x210c0e184350ac2) (w 0xd441aa8357053e 0xc6416d474f88e6 0xcb438b845a9087 0x1a9238bc68d0642)) (q (w 0x38c3ca839f105a 0x1b5421e874f01c2 0xe7c35288430da6 0xa4c015831e909b) (w 0x18fc06880d31122 0x88c12081770baa 0x1b3c34680ad043e 0x196436986710392))))) (q (q (q (q (w 0xd5c11e84649157 0xb72457c47306a2 0x22ac18a8717054a 0x15cc2c284ed115e) (w 0x15842b284a10932 0x213433881c9086a 0x10f41cf86a51086 0x196436a86d30bf2)) (q (w 0x3cc23986d70d9e 0x2024407880d0ec6 0xb6a38bc33b100e 0xe641cb85f5062a) (w 0x8d41b68464909b 0x1d3c06a822b0b86 0x11cc0e181c90bde 0x6e42f548ab8732))) (q (q (w 0xc7a457c14702a2 0x7f41e78085050e 0x125c45784df0a6e 0x17b445584350ac6) (w 0xe643028607087a 0x38412085ee8a6f 0x34400b84650b86 0xd3c149804106ae)) (q (w 0xfb414f82dd106e 0x152c2c5853702de 0x201c407876308e6 0x10f42f983970bea) (w 0x21341cc86050c0e 0x38c42580168a6f 0x7242f7874f01c2 0x14dc24c8565086a)))) (q (q (q (w 0x17cc2f6880f0ec6 0xe643028607087a 0x17d430486011086 0x202438b83970732) (w 0x3ce079833b100e 0x35406880510311 0x16141d284608677 0x1824303843d08e6)) (q (w 0xaac1f883f90c0a 0xed41cb85f50ec6 0x203440783990be6 0xf419d43a581e6) (w 0x14de0e482228677 0x13a429b85510ead 0x17b41d284a1099e 0x2b40b78605100e))) (q (q (w 0x203c1da83f7109e 0x17d42f980f30556 0x1d8c4068399072e 0x127e24f84f2874b) (w 0x1192279c58d0a6e 0x904451854b887a 0x214c45285d106da 0x9dc06c80cd002e)) (q (w 0x1c5e1d2839708e6 0x118c06382410ba5 0xa4c21e83f90f22 0xed416e86c507e2) (w 0x1ee43dd88770d12 0xe5407984730e2e 0x9042324717874a 0x116a3a7c47306da)))))))) (q (q (q (q (q (q (q (w 0x44c19085af0412 0x274149810f063e 0x1d3c2e980c70f22 0x1b1421e843705d6) (w 0xe5423987bb10ee 0x16142b981c9074a 0x12642b284e90942 0x10f4451475789da)) (q (w 0x33445285d10e9e 0x10438b87570556 0x4ac1d2839701e6 0x1c5e27484a10b0a) (w 0x1d3c21e88610d65 0x21842e84757872e 0x434089889e906f 0x1d5c43086b49097))) (q (q (w 0xe5c13b884b106e 0x8242d74757874a 0x7e43ab80970d8a 0xe5438b8111010a) (w 0x16140e4812b074a 0x125c26f84e90942 0x154435e471789d6 0x81c35947578e4a)) (q (w 0x213645088a49097 0x1e6e155804f0f35 0x4ac0798857109a 0x1c5c3ab8277007a) (w 0x5bc275849709a2 0x21361d28395072e 0x5c026804f0c75 0xf4095884d01b2)))) (q (q (q (w 0x134438b875704ee 0xe5c0b784eb092e 0xfc2426c3a5072a 0x1aac0ce83b50556) (w 0x6b40a881890db6 0x1d5c13b884d034a 0xe941cb839501e6 0x134410a816f0256)) (q (w 0x1c5c01e84eb092e 0x215e104887e909b 0x1d3c2e888310b5a 0x1e6c45286b3087a) (w 0x21343ab80ad04ee 0x16142688717007a 0x13ac25084970ae6 0xe54079847309d2))) (q (q (w 0x5bc09583a5072e 0x1e6c11e88a48e2f 0x9dc09580f3007a 0x22a400b484d874a) (w 0x27404d887f8636 0xe9413b884d0222 0x8f43dd484d8256 0x14dc10e80ad109a)) (q (w 0x1c5e0b781c90e2e 0x1e6c336818500b1 0x1c006809b0222 0x4ac38b839701e6) (w 0x1cb2426c3a504ee 0x1cb642b85ad1062 0x6b426784a10ae6 0x13421e863b02a2))))) (q (q (q (q (w 0x5c45286b30d56 0x11cc088803d0f36 0x4ac0b7839701e6 0x228642683a504ee) (w 0x2134450809d10fd 0x21361d282770256 0x5c155804f10a5 0x37c02080d90cda)) (q (w 0xe5c0798277109a 0x21360958717074a 0x1f7443fc04f1059 0x81c41d48a1872a) (w 0x1af436280970222 0x21408848ab872a 0x133c26e875703f6 0x82442b85730942))) (q (q (w 0x54445088ab0b5e 0x19bc21e81850c7a 0x1eec43b86c50d7a 0x3cc2398717109a) (w 0x5bc1d28397072a 0x5c02988528e2f 0x37c02080d90312 0xaac1f8819d109e)) (q (w 0x197432a8757876a 0x14c16c484d8256 0x195c13b884c90a7 0xe5c1ca80f30e2e) (w 0x1b8c3ab4717874a 0xe5c07982770d62 0x1b0c38b812b074a 0xfda38bc3950e2e)))) (q (q (q (w 0x1b8c31682ab076a 0x3cc36182770d62 0x1c5c1d28397072a 0x4bc1e083b48eaf) (w 0x125c2ba872c909b 0xd441ab84610b0e 0xfcc1fc847305ea 0xe5c359843d10c6)) (q (w 0x21341fb82ab114a 0x3cc38b83a504ee 0x1ebc2c2472d8eae 0x8bc11e866c8f5f) (w 0x5443d78463046a 0x1cb400b804d0c76 0xac41f983f908e6 0x10f4355861910c6))) (q (q (w 0xaac45283970d66 0xe9413b884d07ee 0x4443ab80f30e2e 0xe5c155861910be) (w 0x1c5c42683f70562 0x1cb61d2827701e6 0x87c457c7350b09 0x724120874f1163)) (q (w 0x37c066866d0ba2 0x1acc21e872d015a 0xfdc1558863114a 0xe5c0798277109a) (w 0x9de3ab8717074a 0x1284274823d043d 0x19bc0e480ad0b0a 0x118a396c3951142)))))) (q (q (q (q (q (w 0x2284337872d047a 0xe54362843d08e6 0x16bc104883a8e5b 0x1cb4455874f8222) (w 0xfdc1fc82af10be 0xed436286bd07e6 0x21dc344861d0cae 0x1d5c13b87b90f76)) (q (w 0x3cc1ca83a50e2e 0xe9624d84e284ef 0x70c0e482330ce1 0x1ec425b87a68d13) (w 0xb2c3b187178222 0x9dc366865910ee 0x1ea415782dc8e5b 0xc7404e809b10be))) (q (q (w 0x1d5e16586210d1a 0x1eee020804307ed 0x175412088b108c9 0x7243ca80c7102a) (w 0x1a3423987df0ce2 0x2b43b186d70c42 0x21343dd882d1143 0x1d8c3ab872d0d1a)) (q (w 0x1b5c36a843d01e6 0x21dc13b86590da6 0x1cb43dd88a1009e 0x2134369843d0eae) (w 0x1d8c43b86590daa 0x9dc36b868d01e6 0x11641e481f68e5b 0x1b5436687cf08e6)))) (q (q (q (w 0x15cc26f8565086a 0x13b425084970932 0x72410f84e909d6 0xf2613b86d304ee) (w 0x1b4a450c2ab05b1 0xf24452c6d5087a 0x19c42ea82410cb2 0x9dc36b80df019a)) (q (w 0x11821e4c0ad0e5a 0x3841ab867109e6 0xa4c18c8795069e 0x1b5c45280ad08e6) (w 0x5bc3dd86d30cb2 0xaac1f883f907ee 0x1cb42fc839f0d4a 0xf2413b868d109a))) (q (q (w 0x1a9415582d501e6 0x3cc1e485f9073e 0x213a1e4c72d04ee 0x1e9c31f44f38556) (w 0xd5417a8795009a 0x17e432c84b70d9a 0xf2427986a5073e 0x213e13b80f30e5a)) (q (w 0x161c24b84f904bd 0x11cc1ab88b188c2 0x196425b86d7114a 0x1a2432c48b384ee) (w 0x215421b46898da6 0x18fc0a8868903ee 0xbac17a8795009a 0xfe41f788b306a2))))) (q (q (q (q (w 0x1b4c36686d7114a 0xe7c2fc8659096e 0x1cb41e484f30d4a 0x213e427827701e6) (w 0x18fc36881b10851 0x11640d683d10e2a 0x128424c857309a6 0x1b5423984dd09c2)) (q (w 0x1284436485582de 0x18fc11a81ad099e 0x7243388185045a 0x11cc42a81f70386) (w 0x12dc36986d7114a 0xfcc0b783c90cb2 0x1a3442680f3109e 0xb9436841ad84ee))) (q (q (w 0x18fc0d8842b099f 0x213c1f981ad02a2 0x1a9442686cd0cb2 0x1a3439683c909e6) (w 0xfda0d6c27701e6 0x6b4427c03d007e 0x9dc34680f3109a 0x215618d8110835b)) (q (w 0x1cb41e48355035a 0x13cc1cf86a490db 0x1cb413b80f30bf2 0x21b643684f38792) (w 0x44443682b110bd 0x1cb41e481ad09e6 0x3cc13b868d0c42 0x6b6103825e81e7)))) (q (q (q (w 0x102c13bc2e90d5d 0x9da1e4c39707e6 0x1641cb81b10856 0x15de103857689e7) (w 0x15da396c3d308b9 0x13431d886d82a2 0x4441e483ef09e6 0xe5c30c86ab10be)) (q (w 0xac4135884d01e6 0xf2615588a310c6 0x1fba279c40b07e5 0x133a452c63f02a2) (w 0x109c26748b38816 0xccc18f82991166 0xddc1bf8285023e 0x1343ca82f506a2))) (q (q (w 0xaa407987a70c7e 0x44436686a50d96 0x188442f810b096e 0xaac431826b0562) (w 0x1d5c38b43338792 0x21dc16586590d9a 0x217c3a743c98666 0x187436286bd1156)) (q (w 0xabc1e483950cae 0xcce135833310ee 0xf261cb83990be9 0xf24352839f0bf1) (w 0x1c5e3b182ab0793 0x6e23a7c43b08d5 0x22ae111814702de 0x13a626e84e903ee))))))) (q (q (q (q (q (q (w 0x21be239823b10dd 0x19c42ea81c9096e 0x196405680df019a 0x1c5c19988b58da6) (w 0x11c4186838e916f 0x22e60c281b4871f 0x13a40fb81510c7d 0x11b245dc4dd0392)) (q (w 0x22b4338438f871e 0x4141c984a11176 0x1b4c3668659015a 0x1c5c13583330c42) (w 0x19c2456c8b710ee 0x13c45287df0392 0x1964456810f00a6 0x188442f86d30d9a))) (q (q (w 0x1c5c13583330086 0x2aa452c8b710ee 0x12dc45240ab865a 0x21142d748a58cb2) (w 0x1b143c8820900ea 0x13c16987b90cae 0x10c13582ab054e 0x22941ca87170666)) (q (w 0x82405585ac908b 0x218c45186a90552 0x217c087884510ee 0x1c5c199804304d6) (w 0x2ae0ff88a5072e 0x211630c82ab0c39 0x19bc3f7c1c90fdd 0x1af439287dd02a2)))) (q (q (q (w 0xaac02786570d86 0x211442f810f0156 0x10c4528395072e 0x22b638b826b0666) (w 0x5c02687a70c75 0x21dc43186ab01b2 0x217c055810f115a 0x22941ca8397108a)) (q (w 0x1c5c13583330086 0x10ec11a846e8157 0x22b60e4886e908b 0x37c066866d0ba2) (w 0x2b443b886310ba 0x1c5c19988a5072e 0x72440f84e8916f 0x18f40dc81850cde))) (q (q (w 0xe54239814702a2 0x724453866e89d3 0x13dc25084dd03ee 0x1af4274847304be) (w 0x195c36180ad020a 0xe5438b83330156 0x2ae45b82ab114a 0x1b12199c40b08d5)) (q (w 0x228a274c657040e 0xaac4318717840e 0x22941ca80ab09d2 0x2184024879a8157) (w 0x36408288588f37 0x167c1cc85b0903f 0xfc420587388b63 0x3cc1cc85f3109a))))) (q (q (q (q (w 0x81c30348598156 0x207a452c7cf0732 0x5a40fc79b01ba 0xb7406e80d90526) (w 0x18c434f88270f36 0xe5c35980f70672 0x81c10288a50156 0x1952453c2070daa)) (q (w 0xe5c329860f103e 0x229c32c88a70156 0x19641cc85ec903f 0x207e453881f116f) (w 0x5a453c2070d3d 0x37c06c8189009a 0x1ecc01e885f0216 0xfdc1f8812b0826))) (q (q (w 0x229c32947b3909a 0x2ac07988590f66 0xed240fc7cf103e 0x13a21dac12f04de) (w 0x207e40f87cf072a 0x195c35e883b05b1 0x21dc3b1881f072a 0x22b42ea48598156)) (q (w 0x1e543ef80c70ce2 0x41402082dd0526 0x21dc3b1881f015a 0x1ee41da83f70256) (w 0x1b4c32c868d0156 0x1e9c3d848a790b2 0xb2c40f88a70222 0x196443b87630eae)))) (q (q (q (w 0x6223d8c8590d9a 0x10402780530fbe 0x1d5c3d8810b021e 0x21dc3b188590d1a) (w 0xfc420983f70256 0x3cc05587b9076a 0x213409583f68eaf 0x1e6e1aa826d0f36)) (q (w 0x1ec63ab80ab020a 0xd3c3e5c3770f95 0x2ac3d882d8903f 0xa443da83548f63) (w 0x9dc35247b58632 0x21641cb88b290b3 0x3cc1f8840b0f62 0x2152453c0ab109a))) (q (q (w 0xe5c34248558692 0x1ec445388b38d1a 0x18fc3a881a88f63 0xcec08e475188e6) (w 0x14400b82f506aa 0x5bc40787570ea2 0xf41e4841307f2 0x1b4438a868d07ee)) (q (w 0x20341da83f10816 0xcee3d880f30156 0x1c5607082f506a9 0xcec39cc3990e71) (w 0x20341da83f10816 0xcee3d880f30156 0x1d461a783770509 0xb741348319051a)))))) (q (q (q (q (q (w 0xfc420883c90676 0x3cc3d8880d076a 0x1d4219dc7570156 0x9a418c828d0822) (w 0xf241da82dd07e2 0x1d5c05580f3101a 0x1ec645987b28ea3 0x1d44087831d05ba)) (q (w 0xcec3ab80ab01e6 0x2ac3d880f28ea3 0x6223d8c33b0eae 0x37c1fb83f10826) (w 0x1ecc3cd861504de 0x3cc3d8804900a6 0x1d4419d87570156 0xe6442485ec8677))) (q (q (w 0xcec3a483c88827 0xe642f9479b8156 0x1ec640780170f2a 0xa143d9c28d05a9) (w 0xbd41a783771093 0x10443cd87b1002a 0xed41fb83f1007a 0x1d4419d880d0792)) (q (w 0x2ae07980ab0eae 0xcee09f84510edd 0xd3c0708377031a 0xc2c22843b586aa) (w 0x63418f813f0ede 0x1d4617a80e100da 0x204c112841b08d9 0x1c623abc31f00f2)))) (q (q (q (w 0x18042f683ed114a 0x201c40484730732 0x1c641f6479b8156 0x8d43cd86cf0f9e) (w 0x2ac403880908e6 0x74422887568e33 0x1c64116806f00d6 0xcec0c6818b0362)) (q (w 0x1d441a88377050a 0xed414f82a505a6 0x203405580f302de 0xbd400a83c9101e) (w 0x5443f043b58ec6 0x1f3c2fc863f0112 0x7e238cc4730cb2 0x2243a8c25b0f86))) (q (q (w 0x1ce432c87cf0bf2 0xa1418f829b084e 0x70c037823508d2 0x8cc11785b106ee) (w 0x11cc070884706a2 0xbd400a880d01e6 0x1d8c15287b1076a 0xd4239cc3c905a6)) (q (w 0x7e2068c37f01a2 0x1d5e10480890fca 0x541968093063d 0x1f8605987568f37) (w 0x17e433885d50d12 0xa723f2c6590daa 0x15cc22e88a587a2 0x7240fc84dd0942))))) (q (q (q (q (w 0x18142f78209064e 0x1f941cc85ed0c0e 0x1b41a88377050a 0x3cc239831f010a) (w 0xbd43cd85b1002a 0x216a3f2c80d0ec6 0x125c2a483e705d2 0x12ea42dc39909be)) (q (w 0xbbc09885170b02 0x15841f6843902e6 0x5341c984a10a8e 0xa1414d885b03ee) (w 0x21441bb8441087e 0x17ec14f833906a2 0x72430385f10bce 0xe4e1cc86050bda))) (q (q (w 0x7241c980ad10dd 0x18142e185ef0412 0xe6430085ed0c0e 0x2ac4038809101a) (w 0xa94079880f01a2 0x1f821c9c3c90ec6 0x17e433885d50392 0x151e32c86d50da6)) (q (w 0x203c06885b10726 0x21c21c9c0f30ec6 0xe4c3f2456182a2 0xa9416987390f36) (w 0xed402d83c9101a 0x1ec400a82f501a2 0xe4e0798763101e 0xd3c1bb837b1091)))) (q (q (q (w 0x1ec400a82f50726 0xf24406876301e6 0x17ac10485608727 0x17b430386050bde) (w 0xed62a383990c02 0x4fc0f1818b045d 0xdfc1da887503aa 0x1d8c05580f30696)) (q (w 0x11ba1dac807101e 0x8ac410854783ce 0x181c10484128bcf 0x1c62209c5f90bda) (w 0x14411a84130732 0x6740c545f18792 0x2ac2f884710bce 0x16c41da8807101e))) (q (q (w 0xa4c16a82a5065a 0x144079880d0016 0x1d8c1c980070792 0x19c40e487568be3) (w 0xe6432c86d50da6 0xd4405685f10826 0xa9419685b1076a 0x20343b1831305aa)) (q (w 0xa4c0058007100e 0xed61e4839300a2 0x10e42a888930ac5 0x17ac209c1c902ee) (w 0x18042f686050bde 0x19c4209863e8b63 0xe6436786590da6 0x10e2209c8090b62))))))))) (q (q (q (q (q (q (q (q (w 0x5122d8c1510f5a 0x8ac0ae824b049a 0x1d3a2f8c16f02f2 0x158c1f4843307f2) (w 0x154426884970a92 0x72c43983490be2 0x18fc2d881c3038e 0x1b2436786590da6)) (q (w 0x3cc1cc861f0d16 0x2024407880d0ec6 0xc7c17584130032 0x1440128293076a) (w 0x2ac40383c90726 0xed619d818a8397 0x17b4303886d0bd5 0xf241c980510396))) (q (q (w 0x92c0ea41cb900e 0x16c6439822f0727 0xfc1aa82eb0826 0x3401d803d0096) (w 0x1d8c05580f30396 0x72e40383c9101e 0x21d41da83930bcd 0xb74156834d068e)) (q (w 0xd3618c82f505e2 0x9ac1dac3770fd5 0x1e841aa83510827 0x18fc1cc85ea8bcf) (w 0x38441687b08be3 0xf240e5834d0bce 0x2ac3b1880d101e 0x10ec23745e781e6)))) (q (q (q (w 0x3841a845f986ae 0xa143d883770bf7 0xb6c152828d0526 0x20343b180f305b2) (w 0xd52345c1cb0792 0xd342f380e3055a 0x20343b180ab01e6 0x38e0e583c9101e)) (q (w 0xc6414687cb0fe9 0xd3600882ad05ba 0xd3c134828d0f95 0xe6430045e785ba) (w 0xa9420946c98d9e 0x3cc40681cb0bce 0x1532209c3c90ec6 0xfb4277854d8aba))) (q (q (w 0x19c4277c1770a6e 0x13bc2f7455d8da6 0x2b42ae83990c0a 0x179c14f841306a2) (w 0xf24406876301e6 0x22dc0e588071012 0x38c2f880ab0d92 0x38e1e481cb1086)) (q (w 0x104e0ce81a10369 0x13be0cd819f0369 0x6d2209c41308e2 0x6340ad85f182ca) (w 0xb6c34582931122 0x9ac1a6880f0826 0xf240e580e31086 0x3cc0558763101a))))) (q (q (q (q (w 0x594015815a81c7 0x38a1a6c1b50372 0x72c13582a5076a 0x3cc3b1880d0792) (w 0xb7418c85e681c7 0x20341e481cb01c6 0x1872071c0f30ec6 0x6e20e5c621072a)) (q (w 0x14ea1dac8910082 0xe961e781f7074a 0x5441e4c3b50c7d 0x1ed414245e7828e) (w 0x9a431086cb0c3b 0x1864354861c8c43 0xddc1bd8621072e 0x3cc16c8877069e))) (q (q (w 0xdde18c826901c6 0x11c423581ed08a1 0x9fc30ec2c70c33 0x21dc15a86a90696) (w 0x188602180ab01e6 0xadc13f82c50c39 0x187605580f30f72 0x5dc1e7878f0a6d)) (q (w 0x182c30983b302a2 0x183c312862d113a 0xa4c3ee80170c4e 0x2ac1ca83970c42) (w 0x187406c80ad050e 0x44413483770086 0xf22345c0e3063a 0x1e541d9802d0aba)))) (q (q (q (w 0x1b3c32c86cd0da6 0x187406c868b01be 0x2b41bb829f0086 0x2ac134831d0222) (w 0x22d4071437781c6 0xe5c16d86208793 0xddc021861d0792 0x15761ca86568793)) (q (w 0x183c431865910c2 0xb6c43b461d81c6 0x740bc462186ee 0xf3c0ef807b02c6) (w 0x28c42b845d07da 0x129c2b985490a76 0x138c25084970936 0x5440fd84dd09be))) (q (q (w 0x18ec1d983270412 0x1a0c35386ab0b5a 0x228c42e86ad0c2e 0x188443080d1106e) (w 0x2ac0798473072e 0x25c18d8085053e 0x5c022834d0c3a 0xf24088809d0136)) (q (w 0xe4c119401d81c6 0xfe40bb846d0ce2 0x125c2a483e707da 0x7e43df84df0876) (w 0x1a2425b863f0766 0x7436786cd0da6 0x3cc00b8045069a 0x26c042829f0156)))))) (q (q (q (q (q (w 0x18740718111013a 0x16242a4401d8792 0x221c1f684df02c7 0x200c309815102ee) (w 0x22742d182330766 0x4b431386250c5a 0x187400e800f0256 0x21404d8097013a)) (q (w 0x2ac14f83c90222 0xc6c1aa401d81c6 0xe5c40241df8222 0x5cc09843938f2a) (w 0x14dc25d844107ae 0x13ac245885708ba 0x128424b850f0ae6 0xe9426e84df0516))) (q (q (w 0x824017814703ee 0xdec190832d0b5a 0x64239834f063e 0x1aa435386830c2e) (w 0xb741cb86ab0766 0x8ec10f43c98392 0x10e42b2849909da 0xecc0e483c905d6)) (q (w 0x1ab4355866d0ba2 0x218c05580f3072e 0x37c056885d1146 0x3641c9809d019a) (w 0x21dc07181df01ba 0xf261bb801d05ba 0x8d41fc843b08d9 0x158c10f83e7086a)))) (q (q (q (w 0xb3c24b84eb0a92 0x179c0fb83a509be 0x1a9433883b30392 0xf2436786cd096e) (w 0x21740ef80ad01be 0x7416e887710c6 0xddc07180ab01e6 0x9ac16e88b2803b)) (q (w 0x1c1200ec377003a 0x42a0efc6f30766 0x13840fb42cf823e 0x211c16743778932) (w 0x93c35e86ab059f 0xe541cb87dd045e 0x3cc36686db0cee 0x26c00a8007003a))) (q (q (w 0x15dc41343a581c6 0x7407b811f013e 0x26c0858397072a 0x3cc117824f01c6) (w 0x122e3ae83a48793 0x8bc12782cf0cad 0x196432783950fbe 0x26c245865d10c6)) (q (w 0x3cc0038013002a 0x20fa167c01d01c6 0x194c30788630092 0x19b41cb86708917) (w 0x5c01d80490b62 0x7407180ab01e6 0x184c06f82328937 0x72e071812d0396))))) (q (q (q (q (w 0x13c3d483950f45 0x19b2250c8770596 0x19c424d8397009e 0x72c00e80e30cd6) (w 0x126c06f85b08937 0x38c05580f30942 0x197224dc1cb003a 0x27c423882710da)) (q (w 0xb1415a82cb023e 0x2ac19c835506a2 0x54006801d01ee 0x1376071809b0216) (w 0x1adc32b84e91075 0x7da26fc01d01c6 0xe5432c84b702a2 0x1dc12784dd09be))) (q (q (w 0x3cc439822f0386 0xe940e5801d0156 0xb3c269849909c2 0xf9a0e5c1a50936) (w 0x19ec14f842707f2 0xf441e982f506aa 0xe541d983cd0cde 0x19c433e867f02a2)) (q (w 0x15241d281cb0c9e 0x126429c84d1092e 0x69424d82cf09a6 0x19bc1ca8670849f) (w 0x93c167c0d901ae 0x69407181770936 0x8243f743a582de 0x211c1e485b90cf2)))) (q (q (q (w 0x124027801701b2 0xe5c0a886bf0d5a 0x1bec37686f9072a 0x1a5c31386dd0cc2) (w 0x2ac0b783a50d9e 0xdda1d2c01d01c6 0x7242dc84d30412 0x1be4423855102a2)) (q (w 0x1b7433086fb0dda 0xd4416282b5003a 0xd5400680ab002a 0x34426e437785ea) (w 0x5407980070026 0x191439b43c985ea 0x134424b854907d6 0x1b6c3e5829b0352))) (q (q (w 0xa7c1d283c901e6 0xb1415a82d3063e 0x34055801506a2 0x38c04d8355003a) (w 0x12dc2b043c985ea 0x196436684998da6 0xdde1d283770792 0xe5436184e90ac1)) (q (w 0xe5435e43c98932 0x157432c44998d9a 0x1b3c1ca86be896f 0xddc24c84b70792) (w 0xe5436143778156 0x125c27585370da6 0x126425b855109a2 0x38c1bb80ad01b2))))))) (q (q (q (q (q (q (w 0x72c33c4377874a 0xddc16780ab049e 0xc3423841cb81c6 0x1dbc0ce833b049f) (w 0x72c0c581410336 0x2ac079800d0026 0x4fc0ea41cb834a 0x63c0c580df10e6)) (q (w 0x1ab20c7c12b007a 0x1a5c1cb8017009e 0x9b41aa42cf8d9e 0xe5c355433b84d6) (w 0x20f41c943778d9a 0x15841bb4393802e 0xe4c027885d0e2e 0x63c24d848b059e))) (q (q (w 0x2ac071801d0942 0x54438842cf834a 0x72438b83770aa2 0x74071804910ba) (w 0x18b4103856086ef 0xb3c31886270c4a 0x12840c7849b06ee 0x6941d281cb0916)) (q (w 0x63e00e80e30156 0x47a0e5c5810a2d 0xbd4085884701a2 0x200c320885f01b2) (w 0x13c029860b0c72 0xe5c41287250fb6 0x3cc0c78833072a 0x7407180f70156)))) (q (q (q (w 0x125c26881a8803b 0x34621e86b48157 0x1d7a071c2ab06a9 0x11cc39640f3809e) (w 0xb3e1fd8466831f 0xa121bbc5790a71 0xc24142439386e2 0xe961b8834e872f)) (q (w 0xeaa1e4c0d90221 0x5b41f1448b868e 0xa1224bc4270856 0xeba24cc32b065e) (w 0x126418f449b822a 0x2ae05584ea8943 0x128225bc2c506a1 0xf32250c2c5068e))) (q (q (w 0xc1414244d18e66 0x134e1b78392860b 0xd5226ec4990755 0x15341f544df8562) (w 0x6a43d5846689c3 0x13a6239817707f6 0x5a275c05305b9 0x1aea276c5ab0b46)) (q (w 0x1412287c6a90736 0x1416138800310f2 0x28c03e807b0062 0x1acc1cd86c480f7) (w 0x4ce099801680fb 0x145e3c8839b1009 0x14e632b839b0ca9 0x14ee2d6839b0b5d))))) (q (q (q (q (w 0x8822a4c7990261 0x8d423840ab8156 0xc2e185846a8abb 0xb522b0c783074d) (w 0x12dc1aa45638556 0x11d4397845a896f 0xe9a2bbc43d0acb 0x14742c945a38e62)) (q (w 0xad22d8c475067e 0x179e1a8834f0086 0x12d60fc84b50201 0x182e23e824904b5) (w 0x183e24187c104b5 0x8b220ec2c90839 0x86c21c461381be 0xfec1f3421b87da))) (q (q (w 0xcdc19a82848c2f 0x1886107825e8c3b 0x10b421381a10839 0x79c0f6822a8c7f) (w 0x17c62f881b88c8b 0xe9a021c0430e95 0x159a1a0c3410f16 0x159e29184330a66)) (q (w 0x9c207ec4b901f9 0x164c23a44b98a1a 0x19f61ad85a28a1b 0x11d42c385890b25) (w 0xec22c9c4610b0f 0x127c2cd4689822e 0x1b2623a82230d17 0x139a365c8af08cd)))) (q (q (q (w 0xc841d544e78a06 0x1c5e16483aa8e23 0x96a38cc3d30795 0xaa41d247258ffa) (w 0xe9606183428553 0x96a285c50b04e1 0x165c23a472d8c6e 0xf2c1e884268b2f)) (q (w 0x148e29985228e5f 0xaca299c68b08e9 0x1a2e1f983f1008a 0xec2299c533043d) (w 0x2132398c3af0612 0xf1c228473384de 0x114e1e3845288a3 0xbda0eac12d03a9))) (q (q (w 0x4ac0c442f784da 0x636095818c8313 0xaca0c5c12b0315 0x4a40ad42b384d6) (w 0xa56134829482b7 0x74a227c3c7089d 0x9ac15b41d3825a 0x106e1e2841a856f)) (q (w 0xf8215ac26b0569 0xf1420f43e18786 0x10661e28418883f 0x1ca21f1c3c307c5) (w 0xeec1ed472988fe 0xf761dd83dc87b7 0x112a226c3bf0899 0x4940e7444b877e)))))) (q (q (q (q (q (w 0x49609281cc839f 0x101a0abc12102ad 0x99417741cd877a 0x5ee091817a85df) (w 0x1db2145c2630515 0x120442b43998732 0xd3644e834c880f 0x15820bcc12302f1)) (q (w 0x9ac2504561890e 0x19f61ca867c8943 0x1fe21a0c3950681 0x1244001439588fa) (w 0x124e24980028923 0xa246c48d0005 0x12ec0984003891e 0x12ee25e8130891f))) (q (q (w 0x4c225ec4c10261 0x13340cb41318986 0x13062838270832f 0xe82138c50904e1) (w 0x166c23a43a18a4e 0x12be2c484ae88eb 0x12a20cbc589032d 0x140c25844a98af2)) (q (w 0x130e2c084c88963 0x130225dc5830975 0x15c424644c18b06 0xe2aa8002891b) (w 0x9c225ec5550979 0x14a424842718aaa 0x1326294850a8923 0x5a249c4f50925)))) (q (q (q (w 0x4dc00b41298252 0x4be0978016826f 0x5a095c12b002d 0x4d400b412d825a) (w 0x13362f48016826b 0x5a27ac625002d 0x18ac00b45038c5a 0x14262e380168a0f)) (q (w 0x5a285c631002d 0x240a240178c4e 0x3e00781448013 0x512009c0130289) (w 0x9bc09741458c2a 0x5163478144825f 0x13d2266c5f30999 0x1a6c28144f58d26))) (q (q (w 0x141e34c85068a07 0x142a284c5cf0a11 0x1a5c00b450b8d3e 0x149e23e8768802f) (w 0x10b2294c47b0cf9 0x21940d0813907c6 0x108a2aac49707c7 0x2409645718ab6)) (q (w 0x2e44374579801e 0x160e11d825a8b03 0x16c228ec51d0a19 0x22425a45898542) (w 0x12c625880ea896b 0x62a2cdc3d70a91 0x1cac27b45b18082 0x17a620a84968b8f))))) (q (q (q (q (w 0xb6c16a803f056d 0x10b40d08864807f 0x91c24a42b7884e 0x18562e3825e8be7) (w 0x189612f872108b9 0x39a313c42707a2 0x5cc2a440e7800e 0x15fc28087248c57)) (q (w 0x140412d462d88b2 0xf4c31b862c8c63 0x192421e83830c8e 0x190414283810c9a) (w 0x1cb2316c6430c72 0x11842c685010ffa 0xe0c1ab849707f2 0xe043268649087a))) (q (q (w 0x18b431c8641050a 0x171c12d462d8c96 0x18b631683aa8b8f 0x10f41b382491131) (w 0x1a3e0ce841e8cfb 0x4a234bc3f107ee 0xcac3164725804e 0x18b631c8641050a)) (q (w 0xecc39488190c2d 0x45c3bd4639887a 0x1cde39588968e5b 0x1522326c43d0c99) (w 0x1522201c4050806 0xd3a1ffc3ff0802 0xaac34b4401853e 0x15260f68470880b)))) (q (q (q (w 0xcfa0f6c1ed08a1 0x7b423845678ace 0xb141f841ed88d6 0x144e249851288d7) (w 0xe2e1c5838d0509 0x7b4185c3090615 0x1ce61fd84608d2f 0x118423281950399)) (q (w 0x1d3e14c8426839b 0x7323abc2c70569 0x1ce20e6c4c90aa6 0x78c0ea4553887a) (w 0x1d7e119822f0e73 0x107a14dc29b0ee5 0x1d8e1fb83f10302 0x1a2a3b6c41503d9))) (q (q (w 0x96a345c40b0e66 0xa122b2c565108a 0x1a3a1bcc37d06f2 0x1a3e1f883f70592) (w 0x7523b7c40d07e1 0x1dee115822f00e6 0x130e24784c302f5 0x1e0e2ca88230865)) (q (w 0x6fa3c5c3730755 0xd5c1d5478f8332 0x1e8e11c848e8f33 0x1ea616482c7069d) (w 0x11b23d5c24304b5 0xc0c3a147ad882e 0x1ec60ce81888607 0xd4a3dac4b30731)))))))) (q (q (q (q (q (q (q (w 0x10440f647b986f2 0xb040e647bf850a 0x1c4c1fb41cd88c2 0xc0a3e0c2af0e27) (w 0xa9c3b743038612 0x14be29783a68edf 0xf32288c4c10a21 0x112a3edc3d7029a)) (q (w 0xe5a225c4c90ada 0xabc16c4397858a 0x1f7e16384268adb 0x102c14d830b0509) (w 0xc2e146803e8537 0xada1f1c2c707c5 0xf8c24b47df8fbe 0xc16162830487c7))) (q (q (w 0xada26dc4db0249 0x20c05447e187a2 0x1f960e487508107 0x106a3b6c27f0ed9) (w 0xa3c16d427f84fe 0x1fae21e860e851f 0x1c01282f7063d 0x1e34110405580aa)) (q (w 0x1efe3cf87be8f1b 0x1c723f7c79f0ed9 0x18de32584750c6e 0x88238ec4830c95) (w 0x139c0fd4221893e 0x18de38e86368feb 0x111e22484470805 0x1964224c2e30ca9)))) (q (q (q (w 0x1fe617486588e3b 0xfd23fec2e90cc5 0x31c3e44803830e 0x20261728662900f) (w 0x1582406c2e50ca9 0x199a2b0c24906da 0x25c2d3480f841e 0x20860c282329033)) (q (w 0x201a412c23b04b9 0x82c3d548078192 0x8f43b888948f57 0x2f40608490904f) (w 0xe1c1c18284817b 0xd52419c3ab0707 0x78c119483781be 0x3c3e4483b845e))) (q (q (w 0x20fe004865d0026 0x6e2421c185045d 0xe4a422c5f102b6 0x1d41a743938612) (w 0x11c4334484786a6 0x213602982da9093 0x35c3e44851805a 0xb1c159485781b6)) (q (w 0x6e242dc3f707e6 0x2146029884510a2 0x189241fc65d107d 0x5a40ad462587a6) (w 0x8bc039822a82d3 0x206e05c881a90bb 0x217e05a839d01fd 0x752430c7cb06a1))))) (q (q (q (q (w 0x6ec215486383ce 0x15c6239857090db 0x1d421e4c09b0791 0x1d4611d8473040a) (w 0x4b23e2c7c504bd 0x4e40c6486f80de 0x104448884502b6 0x8143e24041908a)) (q (w 0x21c638f84588f8b 0x1d7a439c19110f5 0x4a40dc48758306 0x9ac27548778256) (w 0x14c41644eb84d2 0xb640228844905b 0xfdc3d883f090f3 0x221e04d810a8f63))) (q (q (w 0x70c0e482330cd9 0x225e04d84ec9127 0x1b2a44cc287079d 0x11cc40d83670482) (w 0x54c0a5887a8d97 0x206e1d984328297 0x98e13185110515 0x7da21bc883086d)) (q (w 0x8f43cb45118392 0x21bc09587930466 0xf1421386e090f7 0x21a422c489d8786) (w 0x5bc11a87409147 0x36403881108e83 0x8b43a0823280e3 0x223e447821c8e83)))) (q (q (q (w 0x229e15b829905b5 0x7160e2823f0439 0x8fe361843d0d8d 0x65a3a8c1c90ea1) (w 0x5c6122817107fa 0x65e12f8721031d 0xfda390c3b30869 0x1b42457c3f3058e)) (q (w 0x1fcc31b48b385c6 0x13560a884d48fe7 0x177a45ac2490ba9 0x22de33d86030166) (w 0xe42207c40f07e5 0x22ee1d583b101e2 0x5ee0bd84910995 0x1b8c00780090a05))) (q (q (w 0x3c00487968997 0x13408748bd8cea 0xec3924095812a 0x19b2392c1b50366) (w 0x4c45e48bf85c6 0xd5c1b38848917b 0x8bc42e87249093 0xd9c3c382ce8e4b)) (q (w 0xc3422842cf8492 0x2306238846d0f0f 0x21c62c583d310e1 0xd52297c52f08b5) (w 0x7a411548c380ee 0x5ac0b381b2918b 0x5ae126877a82cf 0xd5425b80530569)))))) (q (q (q (q (q (w 0x93e1278450918f 0x1ad245fc8bf0ce1 0xb9438048c985c6 0x21b620b886c9197) (w 0x8ba466c04d0221 0x2312467c17d09de 0x93c22741e183c2 0x9de1718276849f)) (q (w 0x113e1ad835d0bc9 0x1732462c117021d 0x1ea468c67106ba 0x35c443407b8116) (w 0xd5425b82b491a7 0x233604e88cc91ab 0x4ac17a88c70791 0x60c06f833b119a))) (q (q (w 0x9dc26748c7830a 0xa4088427790b2 0x133e0ea822c8053 0x1a8a014c09d0051) (w 0x219c267485985c6 0x174c1b686c6899f 0x344358436d889e 0x113e21e86c281a3)) (q (w 0x106a433c3b30cbd 0x61442d48d78592 0x23660c283f690b7 0x236e13c827b0721) (w 0x11ba1b6c36d1029 0x103a40ac46d11ae 0x11e421148d782fe 0x237e1e9842291bb)))) (q (q (q (w 0xcce20585490665 0xe8c00e84870b45 0x10b22a4c3570642 0xa841a148e1837a) (w 0x35606a835091c7 0x952472c35b0bed 0x165a129c253027e 0x21e212ac3b30e7a)) (q (w 0x9e4453473d8096 0x14e4197839290f3 0x7432e86530596 0x10761e2841c914f) (w 0xe5a473c02d02b5 0x9b4182439784d6 0x225623e8894860b 0x15e21d2c39d0749))) (q (q (w 0x11dc2a545798026 0x23a61cf80fe8a97 0x1eaa3b0c39d0ec1 0x11fc46f47ab88ee) (w 0x179e3db85e691bf 0x1cf2225c3bf0895 0x48c0bd473d800a 0x1cfe23f873e82f7)) (q (w 0x19f22bbc4770aed 0x11f4420467d88ee 0x100e1de84029083 0x111a345c2730d15) (w 0x4840a54447877a 0x166e1dd859a8297 0x189a167c485059d 0x120c31046278906))))) (q (q (q (q (w 0xfcc02282b28c43 0x5142bc42b387e2 0x11fe23f85528af3 0x21d22a9c47d104d) (w 0xe6c2c44827801a 0x1a2e13c868a8b13 0x189239bc47d0e6d 0x8ec2c74625890a)) (q (w 0x6760ce841a90eb 0x210233ac6751179 0x23ae34088bd8492 0x39a476c3b30799) (w 0xb40b440e7800a 0x23c617185d091df 0x10a61e183c50851 0x23ce37a83d30e11))) (q (q (w 0xfcc1f880450311 0x23d626381568313 0x107a027c04f051d 0x1bea147c3f3115e) (w 0x21da20fc6ed07a6 0x4c28548f78026 0x23e63738009001e 0xa5247dc2a107d9)) (q (w 0xaac3a448fd84f6 0x240618a82d491ff 0x8b2481c4170855 0x16c4116490580da) (w 0x241e205842a8b63 0x1eb2484c3df0859 0x98a127c417049e 0x10f43754263864a)))) (q (q (q (w 0x132a20bc6e70dc6 0x4c2858793087a 0x132e20b8009001e 0x1ad23d6c2e50d61) (w 0x6141f9490b85ca 0x3c009812e921b 0x1bfa1e0c3c10012 0x1eb2487c703087a)) (q (w 0x1eb6487890b087a 0x242e2f183670d89 0x199a0c8c1910985 0x244633284c3887a) (w 0x230e07088c30459 0x9bc13582750ec5 0x1d8e028888884eb 0x2be05880af0925))) (q (q (w 0x2372050c0a101d9 0x1142058c8170aae 0x3b640a88c104fe 0x9fe14781a107e5) (w 0xd52228c4bb11e9 0x161c2a54493853e 0x7240fc458788ee 0x23d6125822c9113)) (q (w 0x16e41fa816f0155 0x16a412080b909d2 0x1242dd84ed11a6 0x16d43a482d9092e) (w 0xe742cf88530b4a 0xe5c16483870b3a 0x16bc29d832f0932 0xea41ab85ab0b6a))))))) (q (q (q (q (q (w 0x5bc31a854a8157 0x16a41168233046a 0x169c2df843d0f02 0xd2c156802510de) (w 0xb5416d829f0942 0x17041ba859d06ae 0x16dc2de83b306e6 0xa1414685630b72)) (q (w 0xdc42d585b506de 0x22f42ce4387803a 0x16f408a843d113e 0x16fc00e85a70762) (w 0x167c00e80ab0943 0xd5c1c385af073a 0x169c44f87a68157 0x1e7c146884d0b4a))) (q (q (w 0xe742cf80ab0b82 0x16ac2da83870b5e 0x1702055c5b7003a 0xdcc2cf84990942) (w 0x16b429d839f06e2 0x16ac2da801d0156 0x27444b40ab86ae 0x12860be885c870f)) (q (w 0x13a600980090255 0x1d84276c0b30ba5 0xf14213459d81fe 0xecc35e45a58786) (w 0x13b606184ec8b57 0x16f632781770cc1 0x14243ca835d0f21 0x2e406185c28c6b)))) (q (q (q (w 0xe6c1ce85f48f03 0x4c00484f48beb 0xfaa3cac6db001e 0x1bca44bc3f9053e) (w 0x165a45ec66702a2 0x264095491388f2 0x54437640998126 0x1d960d587650cc2)) (q (w 0x245624284830e01 0x1dda48bc2070c29 0x1e341a14919822e 0x246e0ac81b68f1b) (w 0x17ca48ec74d0ec1 0xda425c45f38486 0xac41fb491f86d6 0x24862a683e88563))) (q (q (w 0x211a491c04b0369 0x2fc24449258556 0x8f423e888e924f 0x8861108474911f) (w 0xfd2494c119075d 0x118a1fac40d054e 0x23c24447898f12 0x24b6234842a9257)) (q (w 0x21d248bc483122d 0x9c0b44487890e 0x21d6484828482d3 0x1132484c3891251) (w 0x78c2a3444d85fa 0x188627b86208a8f 0x23a2299c1c90a65 0x1c4c3d849298e9a))))) (q (q (q (q (w 0xf741e647138556 0x204c164828487bb 0x2ec49348138856 0x249e046892a8177) (w 0x113621a844d0871 0x11b2184c3091025 0x1dca0f4c1eb03d2 0x58c1f641eb82da)) (q (w 0xa12409c3b30a1a 0xe2424d492b87be 0x178421e85e48937 0x24be10385ca8bc3) (w 0x312415c82b0e01 0x97a062c48d0956 0x12c2f8448d8406 0x24c612488f08957))) (q (q (w 0x203e44f880f0b4d 0x13a2207c181081d 0x217a274c145001e 0x16c41154933893a) (w 0x1141f787568b63 0x239647286088eaf 0x24d62ef82490e05 0x99434385890d29)) (q (w 0x1a1e0b681be8b13 0x1a561df83bb08ad 0x181c2f682070b8d 0x24de2f9891e8b8f) (w 0x109a49cc0c30c9d 0x6aa343c42b0d0e 0xfec357493b917a 0x24bc2f1493d8d5a)))) (q (q (q (w 0x212e4258654925f 0x24fe41f820711f1 0x3c00480130a0d 0x240e0cf89029283) (w 0x5b44a1c19909d1 0x19ec0bb86f6928b 0x1ad41728702928f 0x250637089409293)) (q (w 0xb8c2d683270d65 0x2536193867e9297 0xe9a078c0f108e1 0x25342d4494b9296) (w 0x24f649e86b4929b 0x1b1a4a7c40b0311 0x1bf24a8c6810186 0x1c020bbc68102ee))) (q (q (w 0x2344337470b8e16 0x254e0f280a891a3 0x1bfc37b890f0e41 0x255e09583f692ab) (w 0xe1a3e9c0c90fa5 0x1bc4824387812e 0x2416242825e80df 0x642127c13f049d)) (q (w 0xcec3dc41918246 0x238e1cd88e28f73 0xc224acc4830359 0x255437743098852) (w 0xecc27a44298e02 0x1b5c1b6858692ab 0x369c6d50da6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,1835103),(20,109412078534791),(31,1053962173465329862),(32,8633913992244431536262),(33,13892804747),(39,113812943659143),(42,539807146945036831070497259663),(55,103366643605651),(56,986404327542382734),(61,3122240455364105195389350213347628507411333127),(62,119860592836703),(65,7969822201690302128278),(74,788217906391621767),(76,873792346222944394),(80,10478164998020038598679),(85,121506236194840),(87,123615100178952994481725446),(88,1634875391796412520),(93,117570471193471488694116358),(94,122407096840658888262115334),(98,1825580289944514897476308764278790),(104,1135020363916157006),(106,990912328639144093),(113,1058466323049865370),(114,878304192523108507),(115,981886983818403975),(118,9335133493863080427692),(120,9335115454173991379099),(121,932333094467477639),(126,576512431430516758),(146,11289668611578937106450),(147,196819561537571),(148,873790146729820294),(149,873792345753075846),(150,873796743799586950),(151,124804368777350),(152,14905419600110310195234),(153,873791246241448070),(154,873793445264703622),(155,873797843311214726),(162,107214464712872),(165,2089335797133173826439968242941962),(171,10846928735012546469894),(173,11275657350),(177,3416427),(179,101716571013289),(180,15637733519),(181,1139513522142945450),(184,15385093523058685485085),(187,9298212957725321977899),(188,2170465435547780508135207559380998),(189,163425616307353245215308726278),(196,8707921672960638042284),(197,1053937981860438154),(198,1053944578930204810),(199,113643491664804369251631160),(200,247606446115881703097323814922),(203,38690090848697360419848248),(206,1080994218401956011),(214,175930451370039),(226,11585118260682304167978),(229,3187027),(230,63140926257732844179407102635525439554),(231,11289920815357093109778),(233,12483723443),(234,12081062034),(239,8053940323),(240,102816753819818),(244,139104060121269),(245,1139543212647915689),(246,139104060408020),(264,1515672),(265,25300820024),(269,7505387856700126030729720984199195),(272,4722789854223926640666),(287,1135026960985923674),(295,139104395690157),(297,138551150198940),(298,38689869460746878073749542),(305,299611715936424159932397592582),(307,196819561537603),(312,1805998431794724930),(314,1135039063264878779),(315,16107962574),(319,9298240006267967250602),(325,179225630400518),(327,9298240006267967209642),(330,113263121064070),(333,76473450479740094625972418),(340,1058469622188753101),(344,1058470171944239243),(345,8707921672962785788108),(346,1053955576194228362),(347,1135039612953886924),(359,4612194984015260221469),(375,1522266157712302098),(379,119860996235410),(385,1058466323519676623),(386,1026942225236975816),(388,1085489020795371696),(389,1053962173465329865),(406,1026940025743884441),(409,1139543212648267957),(413,14698438810),(416,38689205310399632647012378),(422,96218677174414),(438,1135030266030686301),(443,3449191),(444,8412710713539151020189),(449,8412728729037172129949),(451,87421308977176),(453,9335079443521531822237),(455,76473265962754263198695580),(457,68917073748282960992862402),(458,8389378077),(459,1026942225639629000),(460,1288082823433150489),(464,14462679751585358790686),(466,12765561280205473407007),(474,8633913992245169840270),(480,124806650757288),(484,120407194755214),(493,1621357445551800360),(494,891425031574052344718489354278),(496,16108036264),(497,9298244509317973237960),(506,1085496716705767594),(511,2535571103727478417738062826373154),(512,120960977616971),(513,309519165997517728723721584674),(514,76171182131347190535807180),(515,13872496542762679066649),(516,2515288693821595256373964144181282),(519,1085496717980688557),(521,1139531663749259406),(523,16913309813),(524,1135039063399416012),(525,1080994218401956012),(526,1135037413930541228),(527,128650444619881),(532,13651725653608265285682),(539,1878064824006098994),(547,309521584144435491191057088546),(548,13825220662),(549,36272091640008665385680948),(550,921139219441970303187357696050),(551,981853446364635226),(552,2028374673607142817089751238328326),(553,138554908508340),(565,1062978719844114637),(570,28992077918),(575,114852565094406983399596124),(579,53332622663709),(580,14351864145614343323654),(581,1013430327178846411),(582,175930450829353),(583,14315123789751604543522),(584,14942159955973048975366),(585,120410617364555),(586,15089887040847405711394),(587,132506990706888),(588,1026944424662892738),(589,139103321710749),(590,3514655),(591,3547451),(592,846779546028318867),(596,3449113),(597,932341341543014539),(599,3416349),(600,1950109220213071898),(601,3383583),(602,3468240117676453912601),(603,120410617782426),(604,1837523629186318402),(605,14499591230488700059682),(606,14794739135668052885538),(607,1058448728514674830),(608,1769969634775760962),(609,68727329415222),(610,990912325216264334),(612,1824012830304206914),(613,1135006073687965813),(614,711649014735487006),(615,846779546699251858),(616,1697914241036337190),(617,8412728729038447247554),(618,576517383460937775),(619,3547439),(620,3186995),(621,14757656497436332810258),(622,1026944424864219330),(623,1058466323049431179),(624,1914089222441615402),(627,3547447),(628,1026919682631098536),(629,113812541137055),(630,981870484633411611),(631,103915594293390),(633,1139543212648317098),(634,80273610948710),(640,3547457),(641,80273610948722),(642,247613398103490317664657686534),(643,1080944184179867760),(644,702641815480746012),(645,80273610948728),(646,27918336094),(647,125908712800351),(648,11437499272096421175334),(649,12064467880474358923270),(650,3514703),(651,8043708237934213775455),(653,3383643),(654,23287824478),(657,3514715),(659,175930249535544),(660,68725987041368),(662,3121505),(663,316949224343182218854402818104),(664,3514721),(665,38689869402176441069002778),(666,3383655),(667,11585073224686030372890),(668,119860592631862),(669,981897978665754648),(675,139102986346675),(676,14832836705),(677,14020088512500852293692),(678,3481963),(680,1360143716006092842),(681,68723436503066),(682,9298244509317973246152),(684,38690090848700109735788600),(685,3481969),(686,139104060407869),(688,563003286044213277),(689,129207314800838),(690,792358097817877920942008238136),(691,287236849347507371761057022026),(694,129206508961931),(696,1914091971288039519),(699,4612231017210527285304),(700,1026919683100868776),(704,3505291234010257047581),(705,1441222253462618141),(707,4612231017210527318076),(708,8634058081589755764803),(711,8590704700),(712,3383667),(713,4722929496601989464156),(714,28186771550),(715,28455207006),(716,28723642462),(717,2454431560583041301546289728946210),(718,10552519480648845975583),(721,576514084926357592),(722,1974501),(725,981847947866824794),(728,8633923006042299809964),(734,1053944571010342955),(739,711639116177440798),(752,1134992876125462556),(755,8634067138824709456076),(756,1139543212178383048),(760,96218677321870),(761,15089999657227509891106),(762,113260301639771),(764,139100838338653),(765,990912328639144083),(773,175930249510941),(775,544999332492312632),(777,986391685037965471),(778,8590704696),(779,13356005721448725102666),(780,1139540463399436500),(782,8412728726838417309849),(784,27649843225),(786,544997684231733304),(787,1085497260689260600),(789,17780452892580513592883336991614500898),(790,8301953677456122576942),(792,238052857839672),(794,67707889381477186628796509),(795,11677712430),(796,309521584070648513799190675530),(799,9298244509318241878237),(802,134702725243050),(806,9297942706013082640430),(826,837768498281513018),(830,563016481593057309),(835,132506990264492),(836,123709554942105),(837,9335137998014477091017),(839,9298240006267967611082),(842,1693423836756484184),(843,139104060408025),(868,4722789853673566847002),(869,309517654766505787482681237533),(873,76170591758937147002568764),(901,131955220742241),(902,131956429406328),(903,2629919),(904,15101296729),(905,8670987648569691291822),(906,120410080764051),(907,130307229155533),(908,13208413754460270772294),(909,1080987066072694873),(910,15034073142),(911,3449209),(912,13651113095330943262770),(913,576527280542384184),(914,7158183480145401471146),(915,3383599),(916,13872496542763753201752),(917,27717009502),(918,123705729687694),(919,13208954254035520340038),(920,15101239456),(921,227),(922,3383611),(923,8389378107),(924,12685041810),(925,576527280542253112),(926,13892968587),(927,4464634545523806421080),(928,842270997188968495),(929,1058466873409683663),(930,1058449279075893423),(931,15839617219),(932,13893189767),(933,113813010735243),(934,3547423),(935,132506990485703),(936,34760122461037210118594582),(937,720663362090983566),(938,1080949679992578107),(939,130305953980587),(940,131953878376506),(941,131956429242426),(942,166033168457775),(943,102815746965650),(944,157236270161951),(945,113811198918791),(946,166041959751727),(947,1396182408629731366),(948,1441222257891827768),(949,37783396483988588098945080),(950,139104395952333),(951,1085496717980852429),(952,1445688469694529562),(953,139104396075240),(954,1139543212648317130),(955,123708548317337),(956,1139513522008596634),(957,103366643843242),(958,932341340871843994),(959,123705729687700),(960,711654509138894875),(961,4722888963654916227154),(962,3449143),(963,16443482292),(964,576529479565672508),(965,139103322202328),(966,232760536037143348928926007322),(967,97318457401512),(968,981864992377716826),(969,1134987379708313724),(970,98967590600806),(971,837749804301860922),(972,15101263965),(973,8412661165696778182803),(974,9335079445720152146073),(975,9335079445721964413122),(976,1139531116141191322),(977,117269494126185788209430562),(978,3481903),(979,463922992180027439),(980,130306826453197),(981,175930250043445),(982,1135039061318115445),(983,25568862246),(984,8670987639222433071242),(985,13893189833),(986,1860039976109203481),(987,14765744323),(988,8412701696994047139994),(989,129207784136843),(990,3383607),(991,76473229087284363116740802),(992,129207784562827),(993,2629943),(994,576490991423528982),(995,16980418780),(996,80273610948662),(997,9335079443522806939842),(998,3416445),(999,15033172025),(1000,932341340804694166),(1001,932333094467510411),(1002,1747451636638908482),(1003,16980418748),(1004,986391133402873998),(1005,13208413748962376736809),(1006,842260551895662682),(1007,1135039612953886923),(1008,1135039612953657449),(1009,70372771094566),(1010,38689869249053503781265430),(1011,10604257310),(1012,9335079445721628868802),(1013,4612231017210124402744),(1014,1835137),(1015,76473450448213247161598146),(1016,68917073707743966135894176),(1017,113261375897646),(1018,1950089428668301334),(1019,138548934582331),(1020,15033311286),(1021,102265051201597),(1022,16106922038),(1023,119857371611231),(1024,113260301844575),(1025,1062978718233125003),(1026,927821796849270862),(1027,716158662817660982),(1028,16106774582),(1029,8634085096041432768608),(1030,13825351734),(1031,1245241),(1032,70375052664854),(1033,38689869460746878073782314),(1034,9335151511563211866284),(1035,3383659),(1036,87421308289048),(1037,13651113095330943262802),(1038,120410415939723),(1039,76472970792326687528386754),(1040,1058448728716075162),(1041,3449203),(1042,175930450862109),(1043,102816082509963),(1044,21475614776),(1045,96765077225581),(1046,113811198828679),(1047,13892968583),(1048,87421711761561),(1049,8412728726288393060509),(1050,128649974456375),(1051,986403780672577695),(1052,14497112214),(1053,102816485294234),(1054,1695939),(1055,98967590600758),(1056,563013731270230072),(1057,1058449279075868826),(1058,96218677100678),(1059,120960977551507),(1060,8707709930654252056605),(1061,13825065017),(1062,113812742463647),(1063,129207784038539),(1064,113811198918815),(1065,113813010899103),(1066,995415928333394062),(1067,842260551895662646),(1068,119860592648282),(1069,71032730812578761746538634),(1070,103366643761299),(1071,157236269932573),(1072,76472970792326687394119834),(1073,16443138194),(1074,1135037413930401964),(1075,63229100056630),(1076,3121529),(1077,316950433453554850310979813432),(1078,139104395583661),(1079,873796744135131270),(1080,115154907229775632706363448),(1081,16616688737389691836617105506075492358),(1082,72846193301954303540723881),(1083,7158124910807975280774),(1084,9298244509316563935374),(1085,623980418384360266584017649725),(1086,113643749955256794804297784),(1087,13892837511),(1088,1134993975368638494),(1089,3416435),(1090,175930451402781),(1091,87971601793171),(1092,11437499272096421175318),(1093,13651153631026661179442),(1094,427872754617073686),(1095,68723436568618),(1096,8633913992245169733770),(1097,62265952296756033513513011),(1098,21475860539),(1099,1630433370859986986),(1100,1612398074918617126),(1101,576491542320398358),(1102,1876080),(1103,10201014327),(1104,129207314800782),(1105,14056995511447220715576),(1106,118760746303593),(1107,995414821036482614),(1108,986403778591932555),(1109,94907133839717774592892954),(1110,34760122461037761619271706),(1111,129207784546474),(1112,4722929496601989447736),(1113,131956428636239),(1114,1008892086827352125),(1115,8855274911783164182555),(1116,1058448728581857422),(1117,76170628652458287556034715),(1118,8053448743),(1119,123159128260666),(1120,139104060145844),(1121,986399381686542483),(1122,1013397337601654926),(1123,986391134476787871),(1124,138552290541665),(1125,16107110479),(1126,96217939001479),(1127,842269349196808334),(1128,8265123232005697019962),(1129,102815075917971),(1130,8634062630277010899082),(1131,1085496717980590253),(1132,1058470170803527855),(1133,1135028616763613340),(1134,1657393389933265000),(1135,1657391190910009447),(1136,132506721837225),(1137,12765628834750780792858),(1138,9298140884736309698590),(1139,13356040359),(1140,157235464626202),(1141,76169189346985196162318365),(1142,13208386729564038815782),(1143,15637995687),(1144,113260167438364),(1145,138546787524713),(1146,1139513522210095258),(1147,4624869764775942602002249773301894),(1148,98967590600824),(1149,13355924648408021327914),(1150,117111814414470),(1151,129207314800775),(1152,14564319434),(1153,139104395698349),(1154,21475762232),(1155,139104396075184),(1156,139103321694361),(1157,981870489063325789),(1158,1062978719843836079),(1159,1135039055613829232),(1160,8389566518),(1161,233104854622302),(1162,1966209),(1163,8120942647),(1164,123708548309145),(1165,792729753027199111),(1166,238050374803487),(1167,15053106169082507141186),(1168,1914089222441812010),(1169,932341891634380939),(1170,1058466873409659027),(1171,117570471175457090184601610),(1172,238049569267738),(1173,72846377841457033391915177),(1174,1139543211708489904),(1175,10469449756),(1176,927827293534691389),(1177,235851351318557),(1178,1135039057962598461),(1179,309515236545922655807124865058),(1180,837719562094108699),(1181,20267860015),(1182,9298240005716868702286),(1183,98967590600761),(1184,1080962878159519856),(1185,1026919682966642856),(1186,1049464069583937707),(1187,8855491099955487432747),(1188,138554572914812),(1189,106393072869263254324232284),(1190,837753100084912186),(1191,76473450479738993033724076),(1192,9298140900131283918875),(1193,7969822201691778523286),(1194,5387070839946763657315),(1195,71032730740514567887077510),(1196,21475827767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576989,get4 s2576989 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576989 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1322072c0e50675 0x68c147495b85ce 0x176c05c86bc8347 0x61413a872492bb) (w 0xe00184da84eb 0x119c23183670bc1 0x1e52227c463089e 0x2504265845907a6)) (q (w 0x136e1d986fc8997 0x2372392c8b711d1 0x2cc10f44038806 0x19bc42f85cc843f) (w 0xa2e289828a916f 0xa3a289c35d0d89 0x83c312428f8256 0xaac34788468c4b))) (q (q (w 0x34e06987b891bb 0xa12275c4eb10ed 0x14223d0c28d0f42 0xac23dcc0d70196) (w 0xdfc1a842b1830e 0x2586025881c92bf 0x142a4b1c37f0bc5 0x97a4b2c0d701b6)) (q (w 0x17a41424967841a 0x1d863b084cc8bd3 0x253c279819b049d 0xa0416384968337) (w 0x253e01f82d504f2 0x159639584f70ac9 0x255a4b4c74f05a9 0xecc47d49578f6e)))) (q (q (q (w 0x238c494852491f7 0x17dc1cf86a29253 0x1dc441245f58bea 0x15c62b8857a8bef) (w 0x105c1e9872907f6 0x1b6c36e86e10dd6 0xc8400e84990dce 0x17f41cf86a88af7)) (q (w 0x17fc1cf86aa8d53 0x180c1cf86ae8ee3 0x167c1cf85ac92d7 0x25b612487ea8b5b) (w 0x1c7c1e5826308b9 0xb9c27b84fb0a6a 0x83c23983d31052 0x1af41ce85fe84c7))) (q (q (w 0x1b1c1ce860892df 0x17f41ce86ba92e3 0x1af41cd86aa8bfb 0x1b041cd86ae92e7) (w 0x3441cd823e92eb 0x8fe47585cc81a3 0x2012275c05309d5 0x1ad2475c4cd073e)) (q (w 0x21024bbc609073e 0x1e4211fc23f0fee 0x180a4bcc4cd073a 0x17aa4bdc6c1073a) (w 0x167a2f5c63d073a 0x722cfc5af073a 0x140441445af8fd2 0x25f6109818e8fd3))))) (q (q (q (q (w 0x185a2c1c5010b05 0xecc1fd83d30162 0x1afc1ce86008163 0x26061f0829c92ff) (w 0x1ab24c1c39f0d61 0x18124c2c601073e 0x83c11f49839306 0x1b0c1ce8604847f)) (q (w 0x261e1d5801c8c0b 0x25e6008801512f1 0x1bd437887fb0fd5 0xcac19785e88fd7) (w 0xb54188834e8bd3 0xf8c1e187de9313 0xadc1e1855487c7 0xa3424b82c9056f))) (q (q (w 0x10f411f4555929e 0x1e4c281812b0466 0x6fa096c12d0a16 0x17a42d7498b830a) (w 0x183a4c6c01d0b4a 0xe6c337498f8492 0x1ad24c9c66d1323 0x19b24cac6c70736)) (q (w 0x160635185d10b02 0x17ea2b6c0490ad9 0x5447546a385ea 0xe7c2f748eb8022) (w 0xe6c31e49978cda 0xe6c2e9463b8c76 0xe7c32a45d18ba2 0x11cc3f2439f8bda)))) (q (q (q (w 0x1f9600588ea8c7b 0x206c17583e3069d 0x10f422d85730b22 0xc84239876d12ee) (w 0x1aa43f28499065e 0xeac19885ad0412 0x26141cf801d1002 0xe7a2d6c7711306)) (q (w 0x100431c481b840e 0x16b4190831312d6 0x20044c1801d0756 0x1ea2200c9850ee2) (w 0x7424c86970626 0x10044bb83ab0b5b 0x10063f286a9003a 0xeac24c83130551))) (q (q (w 0x7435487e50802 0x9ac15284988803 0x81c0a8888c8c73 0x26242d28638911b) (w 0xa942bd48eb803a 0x23ac3db89890af7 0x18e44c448eb8802 0x100400e88eb0f8e)) (q (w 0x158c188874291d7 0x741d5840111d6 0x1994058865e8803 0x2c633186610cd2) (w 0x1d0e2f6839d0cad 0xe41dd81510321 0xf2c1e7846307ce 0x1f6c1f481c9038e)))))) (q (q (q (q (q (w 0xecc390828707f2 0x1f344b7894f092e 0x15d429a88170b22 0x167c104845b0ae6) (w 0xeac1908331065e 0x17f42fa801d08e6 0x18143ff843d0e86 0x1ca2390c40112fe)) (q (w 0xf4c1fd843d0ae2 0x1c44302896f12f6 0x25fc3ff801d0e42 0xa9c24c45718802) (w 0x103424c471184d6 0xb5424b82690e43 0x23ae1d5832f0e22 0x167c10482130e51))) (q (q (w 0x1d0c00e83210662 0x19bc1ce85ee8427 0x25bc10983aa873b 0x17d400e88eb12f6) (w 0x18143ff843d0bfa 0x84e20089710ae2 0x253a2b8c2070e85 0x167e00e85e904d2)) (q (w 0x25bc2cf819712f5 0x11cc1d583210ae2 0x7410985f50bfa 0x25e20cbc4010ffe) (w 0xcbc3df459f8016 0x65c00e83ab0656 0x10042fe82130b3e 0x84e40d8800832f)))) (q (q (q (w 0x11cc31f83d10e45 0x11fa200c6a9032e 0x1dc4200896b10e2 0x25dc1ab8473087a) (w 0x740cb898506e6 0x100610989831002 0x109c1fc87af08c1 0x17be0cb835708e6)) (q (w 0xc7c2bf80850fe9 0x17bc1e8829908b2 0x17be1cf847302a2 0x11cc21383f91161) (w 0x265c11a87448e53 0x7e444484650386 0x15d404284e70f9a 0xa6422c831f0afe))) (q (q (w 0x17bc3f9872907a2 0xe7c0cb835708e6 0xf4439445ef887a 0x11842c5871f08b2) (w 0x17bc1a383f107f2 0xdbc142835708e6 0xdc43f286a90932 0x741b98977087a)) (q (w 0x15441cf458b832e 0x90407c85c28bdf 0x6144cb88890a6e 0xfcc0b785ef0fe6) (w 0x1f34232846107f2 0x15d426b84e7093e 0x25ac1e984590afe 0x10f439987710b16))))) (q (q (q (q (w 0x260c1ba835708e6 0x10041b98977073e 0x200400e81970426 0x126413487f081f3) (w 0xdbc1b883a9065e 0x82432e42138b4a 0xcbc18a80ab0fe2 0xe7e00e83a90662)) (q (w 0x83c3e480930155 0xab418f8025040e 0xa343d982db068e 0x9a42b14401832e) (w 0x169420082b7050a 0x65c1b7837106e6 0x81c05842b7803a 0xa1414682d5053e))) (q (q (w 0xdc41b9840506de 0x24fa058c733003a 0x2c40a1813d0282 0xdbc1cf82b7107a) (w 0x2c607c801d032e 0xcbc373869f0509 0x92445e87e2856f 0x11cc38485e30c96)) (q (w 0x142c049889e873f 0xd1c156831f004a 0xa1414682d505b6 0xadc41e86670dce) (w 0x65c1b783710162 0xb52058c0f9003a 0x101418a883d0af6 0xdc41b982130e66)))) (q (q (q (w 0x84e0cb80f9003a 0xfb401a80230515 0x205c07d83cb079a 0x15fc2b9874d0a6a) (w 0x24441d9805b08b2 0x183432f86610f92 0x17b433486650ca2 0xdd408d40fb88e6)) (q (w 0x100600e81970517 0x8cc43d863d0ce9 0x26409b8503026a 0xb2c07d84010f36) (w 0xd2c14f83b10162 0x158c3ef83df07a2 0x94437808506e6 0xa341a3831f05b6))) (q (q (w 0xa143d982ad0426 0x65c1b783710b4a 0x3ee07c883d003a 0x3ec28580930235) (w 0xd1c156831f004a 0xa1414687b305b6 0xdd41b783710b4a 0x740cb82130762)) (q (w 0x11fa07dc0f9107a 0x1b9c36e84cb10d2 0x50437086eb0dc6 0xec2200c143027a) (w 0xa2e0cb801d0516 0xa2c3cd81331301 0xab416d831f004a 0xa1414682d5068e))))))) (q (q (q (q (q (q (w 0x1ccc202840106de 0x11cc1ab83730162 0x84c07c883d01f6 0x960cb801d06e2) (w 0xa7c0f8889905a9 0x205c2c88617086a 0x11cc23085850a6a 0x65a058c3fb0766)) (q (w 0x942fe85f50aaa 0x3ee164849681f3 0x3e44a7828d0f3d 0x17f42fa8197003a) (w 0x228a07cc0250b3e 0x11cc21e847f0162 0x1d0c2fa819706ae 0xc2a058c3d3004a))) (q (q (w 0x2c44b8879f070a 0x17f42fa8197003a 0x25ec012897f0b3e 0x25bc30287ff01f2) (w 0x10f445840b1804a 0x1e7c24b897107f2 0x15c40cb835708e6 0x9400e859f0bfa)) (q (w 0x6040c2868681f3 0x8f41ce822f07de 0x236c21e80f51082 0x65c1ab89711176) (w 0x17f424c83b10ae2 0x1ecc13d801d0b3e 0x1520c0c0250bea 0x60448384f30362)))) (q (q (q (w 0x3e413d828d05b6 0x17d400e876f0932 0x1ccc302859f0bfa 0x1e042e94055804a) (w 0x3e60e482230482 0xe740c285510bd5 0xfe41f9816f01f2 0x127c3e6854b08c2)) (q (w 0x11642bf857509ae 0x10f41cb88330ae2 0x11cc3cf89710d1e 0x17f40cb8357003a) (w 0x25ec1e9859f0e86 0x10f439140f9804a 0x942b8847312e2 0x15fc28089048303))) (q (q (w 0x84e1e9847308b2 0x146413882c10845 0x63c08d809f0652 0x14fc2af857f04ce) (w 0x65c1c483a308e6 0x604109843f077e 0xec42b8897b07a6 0x15407c801d065e)) (q (w 0x1814399896f0162 0x15c43f480250ffe 0x21aa012c0250ffe 0x1fac379405588e6) (w 0x176c4b686f4813f 0x203433140b18de2 0x243c49a860e81f3 0x25f400e8025022a))))) (q (q (q (q (w 0x178c456867e8303 0x227c04f81810e0a 0x45405680df01f2 0x19ea04fc01d004a) (w 0x45437f85df115a 0x19da0cbc01d004a 0x45437885db115a 0x263a109c01d004a)) (q (w 0x145a145c99501a2 0xc2e0058011002a 0x1ea194c4150c31 0x1c8431340018002) (w 0x1ee190801d0b4a 0x1efa1cec1810161 0x27a202c32b0f8e 0xa043d485ad092e))) (q (q (w 0xebc19883210bce 0xc4c1a887b7003a 0xc8403d839c813f 0xadc00e8025022a) (w 0x1edc04f84050552 0xebc40783130656 0x156203dc01d0662 0xca434b897507f2)) (q (w 0x25cc2e884990516 0x1ec287807d0616 0x11cc1d78115101e 0xcac1988321004a) (w 0x229c32a407b803a 0x105c4c785d8813f 0x25b4284428b8dd6 0x4400a869b0d42)))) (q (q (q (w 0xc8414583930016 0x82400e837506e6 0x2ac1958371056e 0x1afa154c01d0662) (w 0x162434142b78736 0xadc356432988e6 0x25cc4ba876b056f 0xb24399849707e2)) (q (w 0x8243cf8499132a 0x143c03e830b072e 0x1ec055809f0552 0x1ee00e83210662) (w 0x9400e8689101d 0xb2603d8986813f 0xcae12484171081 0xe1a1cec6eb0bb2))) (q (q (w 0x14243e480850ea2 0x1a6c19d87dd0f2e 0x2c00880151072 0xce4012839d050a) (w 0xd5c1b8836f06ea 0x1ec04f801d0592 0xdc63c5801c86df 0x21021b7c07b06de)) (q (w 0x20cc2e8824901a2 0x1f429c8207003a 0x1ec18585af132a 0xb241ab836f0a1e) (w 0x45c407860a80f7 0x2272068c025003a 0x1b7437585d9059e 0xb3c36142c98d76)))))) (q (q (q (q (q (w 0x178421e890f0df2 0xfec1e980548617 0x92449a85dd0bb6 0xf3202ac30b1082) (w 0x13dc131853502aa 0x1bd441488f30766 0x1ba433486fd0e06 0x155405580550e0e)) (q (w 0x203c08a82cb06ae 0x15600e8025022e 0x1ec185c315129d 0xeac19080b10302) (w 0x45408b880f00aa 0x15603d8025003a 0xec439883150fe1 0x15603d801d00aa))) (q (q (w 0x1f3423383f9092d 0x34416784f90e02 0x178c485889f0492 0x742398115022e) (w 0x1c2433386c5004a 0x142a058c0550df6 0x234c16c87490092 0xfec32586cb0cfe)) (q (w 0xe0c38088530bc6 0xec41d78555072e 0x1b1438486fb0162 0x20f4012801d00aa) (w 0x227c164405580f6 0x9400e8115022e 0x169420040b18cba 0xcc41ab80ab0412)))) (q (q (q (w 0x197405883b1075e 0x7423980550dce 0x2c63d3864680ab 0x606331802510a6) (w 0x1bbc0c082c70d2d 0x13240b881308303 0x190c1ec887d0882 0x176c34886230de2)) (q (w 0x116c0c7869508ba 0x97c27c84fb0e3e 0x35c020417188e6 0xa4c18b88770fa2) (w 0x94029884d0e7a 0x18943764041907a 0x5e20b8c1710b72 0xf3404381c707aa))) (q (q (w 0xecc3e281a703ee 0x178c37988bd0002 0x1b9437d87050b7e 0x12a4333862f0d3a) (w 0x192c39387bd0a6a 0x97c27b84fb02e2 0x263440781810082 0xcc424c81150572)) (q (w 0x1e7c2d783af0642 0x20f4012801d08e6 0x1f12000c05500f6 0x16d413181550116) (w 0x9400e8473022e 0x1172045c65d076e 0x1904104815109a2 0xc8419880410156))))) (q (q (q (q (w 0xf4c04583b1075e 0x263436d86e10766 0x1b9c32e86dd0dc6 0x7423980550002) (w 0x603d883d0596 0x211202ac7a70c95 0x2134429829307de 0x113a0b8c02500a6)) (q (w 0x1bd20c0c4730492 0x6042f042638f4e 0x13e43e6826308c2 0xc7a0c0c47312b2) (w 0x9414982b9813a 0x19a448884608593 0x97c27c87cd0302 0x125c1fc81710c5a))) (q (q (w 0x20f42d7847301f6 0x45408b880f00f6 0xeac1ab83b1004a 0x1a0207dc001003a) (w 0x178422380eb0fee 0x49c133845911be 0x14d4257871f0ab6 0x13dc27c84fb09fa)) (q (w 0x84c0cb882907a6 0x74012811508e6 0x19a4488823e82e3 0x7bc274815d02e2) (w 0x44412980ad00e6 0x21dc18e817f030a 0x20f4029884d108a 0x203c10881150ada)))) (q (q (q (w 0x5c600e8025022e 0x1af4378867d0bb5 0xfcc0b781a702a2 0x1ccc0c0826307f2) (w 0x11cc12f84f70e4e 0x199433e85ca82ff 0x18b40bf86690cae 0xa14187830d02e2)) (q (w 0x1a3c18282c50592 0x4541ab847301f6 0xec408b80ab101e 0x1ccc00e83ab004a) (w 0x1ec41e85af0002 0x35c2a9867e81f7 0xc7c1698111015a 0x5bc164850b0136))) (q (q (w 0x125c34783f3060a 0x13e43e6846707f2 0x1c242f180d10492 0x15b423985af01f6) (w 0xec408a83ab06ae 0x20f4399801d004a 0x190207dc00100f6 0x1c9c0b781850aa2)) (q (w 0x11b427b83f304a2 0x197436d83911052 0x5041408283078a 0x1ccc07d8143078e) (w 0xec408a8117101e 0x4012801d0756 0x1ec388890081f7 0x25f436d4171803a)))))))) (q (q (q (q (q (q (q (w 0x16942da89410412 0x4f40a086e70cba 0xc8419881710286 0x6000801d01f6) (w 0xcaa07dc135051d 0x176432e86eb113e 0xd5c1ba84d3022e 0x741b883ab0762)) (q (w 0x403d883d004a 0xc4408282d682e3 0xebc012834f06a6 0x20f400e86390726) (w 0x5fe0b8800100f6 0x22c0df842d0dc1 0xb2c36e80410766 0xf0c36d8141027a))) (q (q (w 0xebc08a828b080a 0x16d410482a90dc6 0xcc40bf86e70cba 0x9400e81710642) (w 0x6000807b107a 0xae2020c9110cd1 0x9417b85170522 0x1ee00e832f04f6)) (q (w 0x22e358839b0d85 0x4c40b982cd0cd9 0x124442e801303ae 0x55401c816f037a) (w 0xfa431d83bb0242 0xf2c1e787db07ce 0x13dc29a88170f4e 0x6841fc846904be)))) (q (q (q (w 0xa1c14c842d0e9e 0xecc29c827d08e6 0xe602d89730116 0x14e444981c91321) (w 0x15a42c1866e82e3 0x5c42c084390736 0x5c62e88473031a 0x8cc11681b11259)) (q (w 0x44402c886d02e2 0xc7c175807500ee 0x1ec003809b0072 0x74197807d004a) (w 0xecc1ab832911b6 0xe615b89730116 0x51c0b780470371 0x1e9c1e783e90c76))) (q (q (w 0x97c27b8535102e 0x11cc143874f07f2 0x22c1d98539004a 0x223431d407592e6) (w 0x40c3a88993104e 0xbdc03a831f010a 0x1a2c15b8039001a 0x22c2e8853904f6)) (q (w 0xeac08a88db12e6 0xec401289190a76 0x4197807d013e 0x1f6c0984039803a) (w 0xacc15b83b307fa 0xc9422083f912b6 0x63c22c88df0d4e 0x156c172812704ce))))) (q (q (q (q (w 0x13ec27e85350e3e 0x25d441483d309ee 0x25cc399808b0072 0x9423989190a76) (w 0x1f404f853904f2 0xe600e8001065e 0x8b447a824d09d1 0x1dcc0cd84f307be)) (q (w 0x257433b407584fa 0x1af432183450e82 0x2c4331407b88e6 0x2dc018848880fb) (w 0xe843a083450b92 0xef426087d50312 0x99c173832507f2 0xf4c0c788df024e))) (q (q (w 0x3dc00e83a300fa 0x13dc29a851b004a 0x13f42ad84fb0e3e 0x199a018c47304be) (w 0x146c03d803100aa 0x260412f813909ee 0xbdc03b805b00ea 0x236c18f873305d6)) (q (w 0xa7c0838105101e 0xb6c1ab80ab022a 0xec4426803f05aa 0x11cc197828d0756) (w 0xe4165827b04f2 0x400e80251232 0x24d448784648063 0x10f442040398e06)))) (q (q (q (w 0x1bc437a80558492 0x192203ac6f30bb6 0x2234020407b8c9a 0x13ec38f845900f6) (w 0x45c407847304be 0x1141a6801d004a 0x40c083812d06aa 0x21404d809d0636)) (q (w 0x45408b880f00ea 0x4b203ec01d004a 0xd5c08a8047009a 0x7401281170156) (w 0x1ec3d380408117 0x740128117101e 0xd2442a808b0e46 0x11cc03e831f05ea))) (q (q (w 0x203c1ab80750156 0x740128115022e 0x119c0a683fe8083 0x111429a87cd079a) (w 0x210427b84f90886 0x178c0ef824901a2 0x1b9438486fb0e0a 0x104333862f0d3a)) (q (w 0x11cc1e8829900ea 0x203c08a832f04e6 0xd5c00e8025022e 0xd34454812c80f7) (w 0x27418d8103020e 0x7401281150136 0xed4148812880fb 0x2154088831f01ba)))))) (q (q (q (q (q (w 0x9cc01287d90792 0x235204fc01d065e 0x11c04580b185ea 0x9cc03e809f020a) (w 0x9408b80ab06ae 0xb9449e407d803a 0x13e43e6803911be 0x11cc12f84fd0ab6)) (q (w 0x18fc03a807d073e 0x4541b8827d00f6 0xd5c0128117101e 0xc400e832f0756) (w 0x137c09640398002 0x26c04e831b0206 0x1d600e8025022a 0xd2443b8291063d))) (q (q (w 0x9cc01280d9020a 0x178203dc01d065e 0x11cc23384610492 0x1d4411d80a080fb) (w 0x1a040e88232813f 0x19a42f28707013e 0x13e425787cd00fa 0xfbc0de825f0026)) (q (w 0xa643a7842d07f2 0x22c17a831f06aa 0xac446b807b0222 0xcbc13e827308e6) (w 0xd5c08b880f0156 0x1f600e8025022a 0x37c06e834b0f61 0xa4445280408117)))) (q (q (q (w 0x22c088884f00b2 0x2ac01c80750e66 0xeac1ab8025022e 0xc400e832f06e2) (w 0x8ba020c00104e6 0x210411f8235118e 0x1ec3d68949004a 0x1ccc02082b100fa)) (q (w 0xe403a8115101e 0xd5c01281170156 0x7419783710756 0x10600082730062) (w 0xd1c18f874f1195 0x1f3423383f907e2 0x178c12480d109f2 0x1d402086b30e12))) (q (q (w 0xd5c05580390e66 0xdc413984730756 0x454000832f0062 0xe600e8025022e) (w 0xec2020c12f01f5 0x400e832f0072 0x41c245831e8073 0xc401282d505b6)) (q (w 0xe4146801d065e 0x7419783b10002 0x6644c540018002 0x10ac1f9842702da) (w 0x63409c88e6803b 0x36c28340259122 0x60c422403181ae 0x16620582b28073))))) (q (q (q (q (w 0x1bf435a88e30d8d 0x238c258852480eb 0x1f600085c680f7 0x22e23b84790e01) (w 0x147204fc0011021 0x9043c640a18002 0x1cda055c0010172 0x81c29340b78002)) (q (w 0x376000872a81a3 0x1aca07dc0010b45 0x120c36241038906 0x41e407825e820b) (w 0x29e0408093014d 0x125a093c001090d 0xcbc3cf41298816 0x4c600083a6825b))) (q (q (w 0x1c220b8c0010b1d 0x23320bfc47d0906 0x60c09541818196 0x63600089168313) (w 0x3e20c7c2e10caa 0x1e9449d8001122e 0x65e000861481f3 0x4a20ccc18d0da9)) (q (w 0x429741298fae 0x40600081008343 0xd0a07fc00101fd 0x419f41bf8002) (w 0x84600082d083df 0x15da109c0010729 0x423a423f8002 0x93600085948483)))) (q (q (q (w 0x1662128c0010a19 0x42cb42538002 0x99e000856684c7 0x3f2139c0010d91) (w 0x431b40fd8002 0xa06000856084fb 0x1e0a12ac00104a9 0x439f428b8002)) (q (w 0xa460008592851f 0x161a14cc0010b39 0x43c642a98002 0xace00089128563) (w 0x135215bc0011025 0x411042b98002 0xb16000894a8443 0x14ca164c0010969))) (q (q (w 0x436942cb8002 0x60008564859b 0x2aa167c93304a5 0x2e415840ab86ce) (w 0x9e013815a8563 0x56e0d981690369 0x20940b4c70f01fd 0x19428242d18166)) (q (w 0x57c439406585f6 0x6a402f8035003e 0x135c08080ff0356 0x97c12e81dd0e9a) (w 0x1f34128401f8a02 0xb5e0b7822083bb 0x2173c23502e1 0xa5c2b140018906))))))) (q (q (q (q (q (q (w 0xbee0d4827c852f 0x1bea182c92b0ee5 0x6f413e430f8766 0xc560d8878e8623) (w 0x23da18bc8e70539 0x5ea004c00f0012 0xc541f9400f8296 0x253c2058305120e)) (q (w 0xe143cf828d05b6 0x17a41d583730702 0x1fb448a85a5107a 0x193a0bdc17f0e66) (w 0x19fa182c67f031a 0x120c38243158906 0x7860f0877a863b 0x23e2192c4830df5))) (q (q (w 0x120c28543298906 0x45424185e28657 0xcfe05c80c30fce 0xcaa1a1c52311c5) (w 0xd160058011002a 0x7e6333880f03f1 0x1fb21a3c2870421 0xca21a4c3450932)) (q (w 0xd360a1813d0282 0x199a1a7c3850ed9 0xd3c1a4436f8906 0xd263f6817f069a) (w 0x24521b8c4830de5 0xe061d583498692 0x8421c2c79911c5 0xfe41f3854f0a2a)))) (q (q (q (w 0xe1629183848423 0x71c019800f03f5 0x7e4285880f0392 0x21404d809d012e) (w 0xd241438289063e 0x1b941b7826505d6 0xf9c1fc81930e5e 0x153c272853d07da)) (q (w 0x120c15081df070a 0xd3c1b88059064a 0x5ec0bf87330fda 0xbb419c89150692) (w 0x5fc205801c801f 0xfb40b7875e803b 0x5440fd84e30a9a 0x274195882704fa))) (q (q (w 0xce1b780850136 0xa414a82110e9d 0xecc019831f050e 0x203c1b8801d064a) (w 0xcfc18a81170e66 0xd240bd87ed0762 0x3c19e80ad122a 0x412007c31d05d6)) (q (w 0xd240bf87ed0f16 0x99a007c00f003b 0x7241b740298542 0xf7c194824b062a) (w 0xfe423684271206 0x24541d983e70872 0x208c290854d02fe 0x3c15081ef0a3e))))) (q (q (q (q (w 0x1e7c345832506e2 0xd341a2817b06ae 0x4143f6817f122a 0xce1a487ed0756) (w 0xc941d987990051 0xd240bd873300b2 0x24543f6834f001e 0xcc21d810502fe)) (q (w 0xce400e400f86e2 0x1fb2007c31d001e 0x24a4192401d8702 0x1e7c082868b016a) (w 0x178c00e835706e6 0x1f9c0bd81190906 0xd341a283b1001e 0x5fc1a489150fda))) (q (q (w 0x3c1c4811a803b 0x5fc1a487ed0762 0xd243f683ab003a 0x193a007c17b0206) (w 0x763b286770572 0x5c2014c00f013d 0x40e11a8033801e 0x902082c16d07c1)) (q (w 0x127407f411b803e 0x5ee056816d84a6 0x9020bfc43704a1 0x3c12f41938c62) (w 0x77e2708262838f 0x7e63bb8383075d 0x98a108c35b0261 0x11e43c4425f8a9a)))) (q (q (q (w 0x9c0d9426787f6 0x45c3ce4027836a 0xa2600782b88367 0x37215cc07703a9) (w 0xe241d642ed801e 0x11b218ec119062b 0x7e2192c24b0c8a 0x7c41ee41f98232)) (q (w 0x826104873a83e3 0x2ba0efc2a103bd 0x2be07f8101011e 0x7b20eec1dd08cd) (w 0xd4c17882b5058e 0x21ba15ac37311aa 0xb1e25f88210056 0xa3448381b105b5))) (q (q (w 0x26c41387c88653 0xcae42b87d1013a 0x9219fc0531089 0xb6c16c833f008a) (w 0x96416832b00a6 0x1f22022c23b0bed 0x8d41c7433f8136 0xd7405582b10cd2)) (q (w 0x2ae32c86570b96 0x2ac063833f0fa1 0x1f240b7832b0c9e 0xa7c450882d030e) (w 0x14c16c83ef054e 0x1d4a055c02510a2 0x2e402242a7822a 0x3c15385cb067f)))))) (q (q (q (q (q (w 0x1f2445086570156 0x94428816f030e 0x14c416832b0c9e 0x2e416b8844804b) (w 0x195c007864f0476 0x215c04d81108157 0x2dc32740ab8156 0xdcc46a8669058e)) (q (w 0x36426280710222 0x94329800d0156 0x3c11d817080e3 0x209a05cc64f0157) (w 0x1c43e480b910ae 0x1c404e811080e3 0x172c022864e854f 0x21241a14045815a))) (q (q (w 0x195c0ef83f904a6 0x12fc06f82270cc2 0x9432a800f008a 0x6e40b782a7015a) (w 0xae2e580710056 0x246a022c0b90b95 0x92403d40b9837a 0x212203dc66906ce)) (q (w 0x205c47183eb07f2 0x982163c2a10a36 0x1162130c00f101e 0x199c407843b0b36) (w 0xd5c1b0836508de 0x75c007860d0ca2 0xfb41d9866485af 0x5bc150825f0657)))) (q (q (q (w 0x197c45c81b50cc2 0x1e7c1d48316868b 0x92c192846f084a 0x197441f81c10c8a) (w 0xea414e41c18ca6 0x6ec20981050f3e 0x6bc329865d0382 0x216a03dc66100f6)) (q (w 0xb41a2807b0e66 0x2b4002865502b2 0xd0a03dc657001e 0xcac122854f05ae) (w 0x15cc27b82a104c2 0x9240754105858e 0x6f440440eb86ce 0x19a432f81051286))) (q (q (w 0x198416384ad01d6 0x6dc25f816f044e 0x37c32b807b0372 0xac08788c5008a) (w 0x197403882a7015a 0xae2e580250caa 0x112038c0ab0b95 0x13402387c901ae)) (q (w 0x3c12940458056 0x11c44387c880f7 0x11401580eb809a 0x11600781968057) (w 0xac08b8105901e 0x454075810c8057 0x3c12640eb8056 0x13404e810e821b))))) (q (q (q (q (w 0xac08a80eb100e 0x196401284488057 0x102c0f640258056 0x3ae11e81dc8057) (w 0x64a0acc43d0521 0x27c3014197801e 0x9420dcc085001e 0x97c1f641c1801e)) (q (w 0x916103867e83bb 0x19620ccc1990cb1 0x724139424b831a 0x22243e1876884a3) (w 0x98648e824084bf 0x241a0b4c16904b9 0x22408041eb83d6 0x6d40b284be84e7))) (q (q (w 0x8141644165830a 0xcd419b87be836b 0xa760dd85788523 0x682153c80b0d99) (w 0x20f434241a18902 0x1df4036810e858f 0x23bc216406d80a6 0x4fe09f816a85af)) (q (w 0x106a0b5c37b0ed9 0x218209fc19d027e 0x1ee20cec27b05e2 0x121412e431781b6) (w 0x84623d82108657 0x67219ac48312cd 0x169424b419d8506 0x9a613487a08507)))) (q (q (q (w 0x97a004c1450011 0x4fc20c414588fa 0x1961328064827f 0x56212ec00f04b9) (w 0x11f4075415988ee 0x97e10385ec81d7 0x109a132c5470af1 0x22bc206842b128a)) (q (w 0x16a4107867e866f 0xd1624e83988687 0x15a14cc299116d 0x181a1a4c007001a) (w 0x914327434d84be 0x198c1038700848b 0xcde19b805886c3 0x1a02049c09300f1))) (q (q (w 0xd963fb85cd0492 0xa721b3c18d0e11 0xab4069429d837a 0xdbe48f813081a7) (w 0x6b633081ad0df5 0x1732050c0a111c5 0x13b433780b50f02 0xdc649c8656816b)) (q (w 0xd8200fc00f003d 0x96e007825b0656 0x3ec478835d10b1 0xaec16083e68657) (w 0x5840af83cc8577 0x19e41d9867682bf 0xdee433866082c3 0xa5e18182970509))))))))) (q (q (q (q (q (q (q (q (w 0x166205846b00b1 0xc0e37a82490bb5 0x71a132c7c704c9 0x2dc36b43818a02) (w 0xabc40143838ce2 0x140258038855f 0x83422a84028073 0x6342e543858416)) (q (w 0x68c1f943878bc6 0x27404d850a8347 0x1b3c05086a4871f 0xe4610085268143) (w 0xfa4447842f0895 0x127c159854d038a 0x8f413382ff0482 0x18ac1fd80eb057e))) (q (q (w 0x14042938203057e 0x8f413382ff0482 0x1a7431783fb01d6 0x1bec210808b0dca) (w 0x90428083910cfe 0x22e33f84210116 0x3ae33f82190065 0x6140d1827f04e9)) (q (w 0x1c1410386648347 0x240c12741c5808a 0x8f616084088433 0xb6a127c103045d) (w 0x3c20dbc1b705ae 0x81c0c940ef81de 0x14416e40f18be6 0x226a13ac2ab0526)))) (q (q (q (w 0x3c07e8193042e 0xd4c14f821a81fb 0x64e4af837f05d6 0x169a133c43d04cd) (w 0x236213fc5bf031a 0x9fa149c26f04d6 0xdcc1a842b38112 0xb061858716857f)) (q (w 0x178c4b282cf0c0d 0x142c07086c5019e 0x181a01cc00f0072 0x33e00780d702f6) (w 0x10e02187630a15 0x14428582e710b9 0x38600785f10956 0x23e40bdc19f004d))) (q (q (w 0x384067885d1076 0x248c0288134819f 0x8bc47c819f09de 0x33c070869f1076) (w 0x384067804281c3 0x33e0c2824e8087 0x2b4070c00f02d9 0x13430380cf02db)) (q (w 0x33c01d80730a16 0x2b40b486068077 0xec1158235019e 0x259201dc00f030a) (w 0x33c01d8073809a 0x77c172882a8077 0x1bec30980cf8d8a 0x33c37d4169801e))))) (q (q (q (q (w 0x5a403b88d5001e 0x6c4173816f0d66 0x142c01d805300e6 0x93c0078047009a) (w 0x33e1a4807380e6 0xa8c38488850189 0x4ac0ee82b50032 0x93c1d9816f0306)) (q (w 0x23a4056805f0de6 0xb8c27b849d0daa 0x71406e8253013e 0x1a7c317869d042a) (w 0xec35986070df6 0x3c03980cf0672 0x1b9c0fc82b28033 0x217c2f186670d3e))) (q (q (w 0x27c171849d0daa 0x181c00786c504a6 0x6600c86b300e6 0x20425c80af0bc5) (w 0x10d417582fd00f2 0xa1c1e781f50872 0x142c31786e50d3a 0x16fc042804b00a2)) (q (w 0x199c01c82d50112 0x1274126882306ee 0xfa415e829f04a6 0xecc0ee82630a9a) (w 0x181c02886f3038a 0x5bc01d86fb00e6 0x17e00780190086 0xd54362833d01fd)))) (q (q (q (w 0x17c0e180770872 0x774411849d053e 0x1bcc1d9824d04a6 0x1cc30386fb0072) (w 0x144285804302de 0xec0e280190096 0x1cc303809f001e 0xd340224019801e)) (q (w 0x19ec3aa81708073 0x3c167403b801e 0x27e007825880bf 0x19da057c41f0ded) (w 0x3ea062c67b0e32 0x3c19382090bf2 0x3760078130819f 0x116207dc00f08ad))) (q (q (w 0x3c2304131801e 0x5c6007842282d3 0x226a0cfc00f08c5 0x3c1a04209801e) (w 0x90600782408457 0x2092126c00f04c5 0x3c12a4253801e 0x966007828a84ab)) (q (w 0x1f2131c00f056d 0x3c0e6407d801e 0x8860078220839b 0xb12143c00f0919) (w 0x3c165428b801e 0x41e00781068547 0xb4200ec00f0039 0x3c12842b5801e)))))) (q (q (q (q (q (w 0x77600781dc84a3 0x5fa0efc00f03bd 0x3c195417f801e 0xaf6007833e856f) (w 0xdba130c00f04c1 0x3c0d642c5801e 0x46e007811a835b 0x3c2050c00f0141)) (q (w 0x1d5433d400f801e 0xb2e3c2810c81e3 0x1aca167c5130da9 0x1b1441786fb11c6) (w 0x2b403d818d0a46 0x178c39682ce85a3 0x13dc168818d020e 0x1340c084bf05da))) (q (q (w 0xb3e46680df004a 0x136026872d0209 0xc7c054830705ed 0x203c3e782b70642) (w 0x20b4026804503fe 0x1c04e8181005a 0xb616788cd01be 0xb442b818d12c9)) (q (w 0x7144aa81dc809b 0x134150875f02de 0x60601684eb100a 0x6043c888c70ebd) (w 0x1d7a0c0c04d005a 0xb40c08017030a 0x81c02a402d809a 0x60621e813080ab)))) (q (q (q (w 0x26c088818d00e5 0x209c012804d005a 0x61c422402d809a 0x2482002c005008e) (w 0x1ab4023c24d0766 0x16ac1f4404d8d56 0x1ce126854d03be 0x82204dc3d311d9)) (q (w 0x16ec33182050392 0x4b42a48658830f 0xaa2096c6530cba 0x199c09686690492) (w 0x1962096c5cb06ae 0x8fc140880f0662 0x77e33385cb0642 0x19a2000c80f0001))) (q (q (w 0x18940ef86630fde 0xcbc32f86670642 0x197424c833104fe 0xcb400041ff8ca6) (w 0x199c19086530cba 0xa063b687fc8413 0x19640ef86690412 0x972096c12d03fe)) (q (w 0x19740fc41df846a 0x8fc407812d0ca6 0x20ffc6670642 0x19a433383890642) (w 0x19a4484812d03fe 0x67a000c12d03fe 0x4120ffc4f90f9a 0x826329865d03f2))))) (q (q (q (q (w 0x212a075c0eb0439 0x7c422642a185c6 0x12f424a856b0a8a 0x1140f8c2010406) (w 0x4e40be80268407 0x53e0a78178804f 0x197406988470f91 0x4b41be82790e92)) (q (w 0x1f8407d40d3854a 0x117c19086670986 0x34c14b810d0e3e 0x34e331865d0ca6) (w 0x41a07dc0010ff1 0x194c17684f7065a 0xa0432c41798cba 0x5e4096838d0002))) (q (q (w 0x34c224412d8cd2 0xc84294865701f6 0x609680010cb2 0x7f2069c1e303a5) (w 0x83c02240fb8596 0x5e6103809e825b 0x1120f1c11704ed 0x50409e8143127e)) (q (w 0x5061fd8046827b 0x3520a1c3d70261 0xa243ca40d586ea 0x5de0bb81a883fb) (w 0xa1200ec4d70039 0x4f43cf4279827a 0xa1609e87ca8503 0x126214bc13d0f35)))) (q (q (q (w 0x4f430e42a5827a 0x4e09e80128597 0xde214dc13d0535 0x4f41c542cf827a) (w 0xb5609e881e85a3 0x9a216bc13d09d1 0x4f431c4269827a 0xb9e09e871085bb)) (q (w 0x2217bc13d09a5 0x4f40fc4009827a 0x6ce09e81b283f3 0x21d217ec13d1285) (w 0x4f414842ff827a 0xa7609e829c8523 0x1372183c13d066d 0x81c34e413d827a))) (q (q (w 0x87a185c651008a 0x8140e3421f8476 0x9e417882d48657 0x233c41d800884f3) (w 0x11c20b2c18502ca 0x14b40b442d58696 0x19a2108c35b0422 0x13dc12d432d831a)) (q (w 0x212c022425b85da 0x3e607c824c865f 0xcde331818d0e01 0x7b202cc0590665) (w 0x16418341ed8eae 0xc1e14486ee80b3 0x36606c816d0c05 0x1c04368871b0341))))))) (q (q (q (q (q (q (w 0xce62a283da8343 0x1b4219ec2bf1165 0xcfe19082a501ba 0xd5c19f8347063d) (w 0x12dc1aa8351053e 0x145406c86af002a 0x21bc176807b0a56 0x1dc003800d002a)) (q (w 0x34c2368428867f 0xd5414f83e707f2 0x7041d9854d1106 0x7140e186ef049a) (w 0x36419f80e30dee 0xafc08e40d380ee 0x16ec05280f504ae 0x198c3bd8167036a))) (q (q (w 0x2964a087d10c06 0xb3c0d0828d052d 0x5402a85df01aa 0xd5c06c84b7038a) (w 0x1c0c48782070bf6 0x294112846d0e02 0x198c2fd806b0386 0x12dc071813f03a2)) (q (w 0x1c006886f01b2 0x15600a807701a6 0x4e4250817d02f5 0x53a02ac0d300aa) (w 0xa1c0d481ab0402 0xbb427b86df008a 0x9f4185824d0f4a 0x16c07186f700aa)))) (q (q (q (w 0x15606c80770cc6 0xbb427b81df0ef5 0xbea035c0d303a2 0x614052c24d0f4a) (w 0x15446a806b02de 0x34c06c8077001a 0x356183827c80d7 0x38c13e89470149)) (q (w 0x3ea07ac0d905ea 0x14c0428891028e 0xbd4071800d0fa2 0x19ec0e480f501b2) (w 0x3d60dc80e3838a 0x74a07dc0890289 0x3ea069c0d303ce 0x1e404085bb040a))) (q (q (w 0x180c33d81c501ea 0x257c38180d301c6 0x19ea03cc0d905ea 0x180c03c85df056a) (w 0x65a03cc66301c6 0x364116823506c2 0x1e1a07ac07901c7 0x17ec07a805503a2)) (q (w 0x114a02ac2f500f2 0x3642fd830d067a 0x1ac03b80550d5e 0x69417d406b83a2) (w 0x1ae03580e280f3 0x9cc2dd40d381a6 0x198c03d849d0c06 0x24c040872481c7))))) (q (q (q (q (w 0x36403d849d01c6 0x180c03580550d5e 0x42a040c2f501a6 0x24402a809383c6) (w 0xea069c0d90102 0x45413b403b80d6 0x42c042818681c7 0x34c02a80d901c6)) (q (w 0x2040e2806b0cf6 0x1f44049403b8076 0x354331406b8122 0x1a43bf406b80d6) (w 0x49c368406980d6 0x31c33d85df00d2 0xc6003806b0062 0x13dc018832b0b75))) (q (q (w 0x29a018c66305da 0xa2034c1190662 0x180c03486630566 0x17c36040698062) (w 0x180c01d80690bbe 0xc2c13840318062 0x1a618584b88077 0x2f2035c30b0911)) (q (w 0xc2c0a540818616 0x24e185859a8123 0x2ea053c30b124d 0xc2c0e640bb8616) (w 0x7e185801e817b 0x46a063c30b0589 0xc2c1c240d38616 0xe185800281ab)))) (q (q (q (w 0x141a06cc30b126d 0x3dc05a404b8096 0x38e1b28032816b 0x17fa07ac2890d99) (w 0x7412040fb8512 0x1ccc3e0875f003b 0xf44b0827d001a 0x36156874b103a)) (q (w 0x4bc006892512ad 0x182201ec847001a 0x254407f410b8052 0x91c106848e822b) (w 0x13dc3d58033008a 0x7e4071411b85da 0x32404a850681c7 0x21c2dd88310226))) (q (q (w 0x29c035860300b6 0x19ec0788237091e 0x8aa043c6290dbe 0x73c06083590862) (w 0x129426c806b0076 0x174180807f0946 0x6e0ed80a30036 0x7ec00d87b5094d)) (q (w 0xd142be84e5080e 0x6e19380890592 0xee47f82ab0079 0x1f4c079806d09d5) (w 0x1760b780a4807b 0xcea035c2c70255 0x127426680ff015a 0x8ec110407f80f6)))))) (q (q (q (q (q (w 0xcec05680cd0a12 0x9b40b788370f2e 0x39204ac12b04d6 0x1aa051c7b706fe) (w 0x2b407f40a585c6 0x4ac04a807e814f 0x1f24068869e80ff 0x71204ac2ed09ee)) (q (w 0x5bc149801711f6 0x1fc126854d0f22 0x13d4035812b00ba 0x1ec24e876080d7) (w 0x254350849b0f2e 0x1ac3cb82bd0a12 0x1fc3c880a50d1a 0x1d9a035c16f0256))) (q (q (w 0xccc340407f9156 0x1c2204ac35706b6 0x1404120408b8116 0xd401b81dc814b) (w 0xde0be827c806b 0x3fa060c16504f9 0x63430340c9806a 0x9e0dd8026819b)) (q (w 0x69a068c24904b9 0x112072c1230242 0x8fc34040f38686 0x1ad208ec67f048a) (w 0xba43e74121816e 0xeec1de81708247 0x12e028804a8257 0x11442582e30f9d)))) (q (q (q (w 0x4e605b832c80a3 0xeaa01dc2850075 0x72410f413f8596 0x51633f86670bc6) (w 0xb7c0348323018d 0x31e05b870880d3 0x3840fc80b30bc9 0x99c33441478b82)) (q (w 0x81c045414b82f2 0x1ada045c04506c2 0x1cc02640a18142 0x1ce1b880e0809b) (w 0xae015827b0505 0x6fa0a7c18d0cfd 0x2d633780b511a2 0x2404c81e90105))) (q (q (w 0x6c0de81b10b52 0x146c05a80e9120e 0x193c122895909ee 0x19cc308867f0ce2) (w 0xabc46b84f30cde 0x1d1c14d829f0336 0x1dd4155876f0816 0xac200dc0510e66)) (q (w 0xaa041c35d0476 0xca416840998816 0x102c3a384f30132 0x195c04185cb0e66) (w 0x13cc0b7819b0cb2 0x1ccc3ba82ab053e 0xe941ab802a8133 0x30c11184f10a46))))) (q (q (q (q (w 0x102c14f84f302de 0xae0e487330eea 0x5340aa80bb0f45 0x1d9c111821d03ae) (w 0x6c43de87350012 0x256448384f7037a 0x186c35c86c50d7a 0x6c04c81c90056)) (q (w 0x235c3ba816f0556 0x144399819b09e6 0x6e3d982788013 0x634015c2610d89) (w 0x178a039c30500e6 0x258c1a940998156 0x2ae07f80ad0166 0x2d603d849d053e))) (q (q (w 0x7c41bf855d032d 0x5cc1fc8667028a 0x58c05a81dd07ce 0x7041bb8823093e) (w 0x1bec1d9810d0482 0x117c372862f0de6 0xbac10d40b58842 0x214000837b063e)) (q (w 0x2b40ce82690202 0x434411807b093a 0x28c03d849d01fe 0x6a000c66101ee) (w 0x28c0b58001053e 0x7040b1818d01ee 0x241828073016a 0x64c2ea400180a2)))) (q (q (q (w 0x2607f80ad0166 0x195a00dc0010eb5 0x6c015818d04c2 0x1ef439a807e8037) (w 0x1c2c15580aa8057 0x19fc36a807b093a 0x1ce000875880a3 0x53447480bf010d)) (q (w 0x3f42888239011e 0x198c1b0827d02f2 0x13dc35786ef01f2 0x1e1403d849d05da) (w 0x6c028818f021a 0x2282039c0730002 0x1c4c17480550096 0x400d873300e6))) (q (q (w 0x6c12580508097 0xcda025c04b0002 0x19c2000c00105d2 0x415386cf0012) (w 0x127441181630036 0x12c03d810d0382 0x14a419180bc8003 0x50c007400986b6)) (q (w 0x10f4034864f048a 0x19fc34086770cda 0x15cc29586730c22 0x482007c00105da) (w 0xe0c000800f05c6 0x31c33f400f8002 0xbb42c280088037 0x5641eb80d88013)))))))) (q (q (q (q (q (q (q (w 0x9141fc81790262 0x19bc15583f10c9e 0x1a0433b843d0012 0xf9439986730c22) (w 0x26176857309ee 0x12e03d849d0229 0xe0c00d81390011 0x2600784210002)) (q (w 0x15cc19180d50261 0x10f4176828f0aae 0x19ec340867707a6 0x102007c6110cfe) (w 0x2374389800d04ea 0x1c0c17086b50096 0x3c05b87330d42 0x41c180010012))) (q (q (w 0x3626c811a8013 0x91c19182bb0125 0x81c0bc811d0262 0x10d4033800d024a) (w 0x15cc41181630f56 0xbb408681c10a02 0x584120843d04b2 0x19fc33c86810cee)) (q (w 0x1c22006c6730c22 0x4004800d0272 0x4004800d016e 0x4f2000c0010706) (w 0x178c1c484710822 0x19fc34f82350476 0x85c07f40098066 0x8e424a856f089a)))) (q (q (q (w 0x208c03d849d046e 0x1b940af8033021a 0xecc08683770c5e 0x1c2400486fb008a) (w 0x2600086f30cfe 0xd940fc812d0b81 0xdcc09f400d8d42 0x3e0fc829902d6)) (q (w 0x3cc335807b093a 0x173c00740418002 0x1ec24e827f1212 0x11411d8001041e) (w 0x3e01980410012 0x340cb820f028d 0x400786810d42 0x65411e400d8012))) (q (q (w 0x3e105820d11be 0x1061768557008a 0x3433d86110ce6 0x12e1f286770012) (w 0x237c1fe80d308a1 0x155c103820b041a 0x114308867305da 0x58404d80c50046)) (q (w 0x19ec019804b0cf2 0xddc00680090cee 0x3c2db404b821a 0x83c2dd85b30b42) (w 0x176c148831c80a3 0x175c00740558d26 0x1a62007c0f10b8a 0x11c414883f911be))))) (q (q (q (q (w 0x3c1c48119062a 0x8d41f2805100aa 0xbb42ab823b008a 0x400680090066) (w 0x34c0ab400f8096 0x12ec38c8023098e 0x17142eb83b30136 0xddc07887fb0bba)) (q (w 0x24241068207021a 0x8dc11d820f04fe 0x3c01980450472 0x3400480010096) (w 0x1ba402086f4801f 0xcc1f287030c66 0x12e006800f0012 0x12ec263817702ad))) (q (q (w 0x90426b8207041a 0x8dc01186330dd2 0x26c02286810472 0x1bd437e83b30e32) (w 0xcc381810d06ee 0x34004800f0096 0x19ac07180f28013 0x2dc004800108be)) (q (w 0x7fc04f40018012 0x361b480928013 0x9f2000c0010389 0xf8c16c400f905e) (w 0x25a401d402390f2 0x12e0f583c08077 0xee155840b0075 0x90426b80e5003d)))) (q (q (q (w 0x15614f826280a3 0x1a6036800509d5 0x1ac135826f07ed 0x1b600a800b0022) (w 0x10e4175849303b9 0x1df2039c10d1046 0xe1a034c06901ce 0x61413e407f83f2)) (q (w 0x26e0d2818a810f 0x9f2051c18304f9 0x6c413e405380a6 0x2ce0d7827c8157) (w 0x9f205ac82704f9 0x1f4413e40bb90b6 0x2fe0d2819a817b 0x9f2061c15b04f9))) (q (q (w 0x208413e40c59086 0x3660d285b081ab 0x9f2012c02504f9 0x2e413e40e3921a) (w 0x39614e827c8173 0x9f2073c1a304f9 0x10c13e40198032 0x3a60db827c8087)) (q (w 0x9f2078c18904f9 0x1413e4027804e 0xb6016827c800b 0x172079c8e104f9) (w 0xf413e405d834a 0xae015827c807b 0x332034c06904f9 0x44c01e40cd8002)))))) (q (q (q (q (q (w 0xa24022889f007b 0x1b5437981270bc6 0x3de066818d0cfe 0x3de07b818d0e19) (w 0x253417e809501b9 0x14c4483803d0622 0xec337895909fe 0x2b405e403d80da)) (q (w 0x47c0df8097012b 0x19bc01e88d100d2 0x146c036803b0ce2 0xa7c279895909ee) (w 0x3dc39980bf0eea 0x21404a403d819a 0xf40e488890056 0x81c4ac84f70f7a))) (q (q (w 0x3dc39980bf00a6 0x3bc2f1402b819a 0x1b1408780bd0106 0xac33f86d5071e) (w 0x1b4205803b00a6 0x5bc3ba829f000a 0x3dc39980bf09e6 0x2ac088402b819a)) (q (w 0xee12880ad120e 0xea015c02b117d 0x5bc015818d071e 0x3dc05f84f3000a) (w 0x6c0e280cd0e66 0x6cc44f4005831a 0x181c002869f008a 0x19fc063818d0002)))) (q (q (q (w 0xee421a4005831a 0x14045401b877e 0x5e407582a28057 0x90424f82ed09ee) (w 0x126c01c403b8392 0x26201ec0f70002 0xac0a7803d031a 0x1bcc1d982028057)) (q (w 0x8e40c686fb0c5e 0xddc22f84210076 0x72408688230036 0x7140158005029e) (w 0x9043a680c8800b 0x31c00281388037 0xce2002c005029e 0xb0c032402b8be6))) (q (q (w 0x9601285ec8077 0x9201ec20900e1 0x96a012c0050002 0x199c32f80b70082) (w 0x193c306865b0cc6 0x92020c3e5000a 0x17b200ec041003a 0x412000c001000a)) (q (w 0x1440381090226 0x10412985ca8083 0xbb427b80050c9e 0x199c31088188083) (w 0x14000804105da 0x6ac0ba80908083 0x8dc11c805b00f2 0x104024825d0f92))))) (q (q (q (q (w 0xbb412084f709ae 0x197c32d864f0002 0x19a2020c025000a 0x97444a82350252) (w 0x12602782ed09ee 0x19843a488970505 0x58c02780490b7a 0x1432781c10082)) (q (w 0x6000801d004a 0x17b432d860d01a5 0x4002871c803b 0x6002864f007a) (w 0x29c2664005842a 0x2052012c0010ebe 0x634379403d90c6 0x71c09183608083))) (q (q (w 0x1c22024c2ed09ee 0x602027c6f30282 0x1bec37e80af106a 0x14e17685730cc2) (w 0x2352027c04f0e01 0x20ec11980b50572 0x504304405b8002 0x1a61d986f480cb)) (q (w 0x2036c1d10001 0x37c0004071810e 0x20e06d800080f3 0x2043c2290001) (w 0x35c000408b8196 0x25611780008123 0x204bc2310001 0x8cc0004099845a)))) (q (q (q (w 0xde01b8000815f 0x2051c0a30001 0x89c00040b7844a 0x2fe3ee8000817b) (w 0x2063c8570001 0x2d400040c98bf6 0x32e2678000816b 0x205dc0bb0001)) (q (w 0x140c8406f80de 0x34e4618000819b 0x206bc8f50001 0x78400040db862e) (w 0x37e3bd800081bb 0x2062c0c50001 0xc9400040d581aa 0x36606c800081d7))) (q (q (w 0x2071c0e30001 0x1d7c00040ef8d46 0x3e6207800081ef 0x2001c0050005) (w 0x93c000400581ce 0x3f641d800081cf 0x200cc0190001 0x3c400040438086)) (q (w 0x9e013800081e3 0x2016c02d0001 0x30400041098e2a 0x63bc80008183) (w 0x184031837b0871 0x15416c4061811a 0x15600c86f30df6 0xdec33484c30865))))))) (q (q (w 0x236081809880c7 0x13dc0e380ff0699 0x9043a6810f85da 0x44e0468111815a) (w 0xc2418f82d301d1 0x34c06488d501ca 0x3c4437807700da 0x2dc04380a30092)) (q (w 0x3c064c0710226 0x1b3c153807281a7 0xd5c054828a81d3 0x32c13283130636) (w 0x7540f2813b016e 0x21c051800711aa 0x2a603882ed0a56 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139100167577754),(1,16322417255883433553510406),(2,1135039063265132590),(4,563013732343971896),(6,20771641865699894035115444214281109538),(7,13892640814),(9,98967590600851),(11,1053922586415644778),(12,9597550638),(13,58830449008651),(14,10603642927),(15,1950113617387208735),(17,1135039612953682062),(18,10552303308969734127750),(19,16174653486),(20,253974),(21,309518863618569955962345816098),(22,1302574),(24,131956496031856),(25,60),(26,58830448975883),(27,11611234350),(28,1294366),(29,269901155141171480829934780422),(30,76473413581726354796544146),(31,1053962173465329862),(32,835639),(33,113810862964782),(34,56),(35,517973337956999210),(36,1966304),(37,9335137998015080857772),(38,70730204155676696490369066),(39,9298239943038598996010),(40,6711271455),(41,1135039063197114474),(42,8634008537597351411754),(44,9335137998015014060238),(45,8634062628075571724334),(46,1400879),(47,6107160605),(48,13651644520081872052243),(49,13651725650301744201782),(50,623969536612966538943433883678),(52,1134975283536683107),(53,94018043199622),(54,12148170899),(55,12617703571),(56,15771983918),(57,66194370739048437453832234),(58,856730678146176996341057290266),(60,14698143899),(61,428),(62,10603692062),(63,123708078497820),(64,14942272545964605792262),(65,10671579275),(67,12013887643),(69,10671595675),(70,1458330),(72,10671579283),(73,299613227610234533879222730786),(74,12617859226),(75,103366039781530),(76,12617924762),(77,1053936882281431087),(79,21475328056),(80,70730425570698803507068954),(81,11476754478),(82,321),(83,19194404895),(84,5131991909727364033064004121010222),(85,97318255845422),(87,11946770586),(88,8634062628074497925258),(89,97318256042030),(90,10335903790),(91,12685041835),(92,1085460428459401262),(93,8670987648019867975726),(94,12684976283),(95,87421577379930),(96,129202952192046),(97,128104917188654),(98,129205233991726),(99,87421577379894),(100,67707926446115865125503022),(102,30225396227355194209665034),(103,9334899244553942261785),(104,21475860509),(105,67707926504675305537650734),(106,129204562903086),(107,139100369076378),(108,1053945678844493871),(109,87421577379868),(110,12617982122),(111,12617941162),(112,253978),(113,129758144512046),(114,1085466478256726062),(115,1392794),(116,579423646311823909742333804586),(117,139104060088490),(118,9335133493863080427692),(119,14765744275),(120,873792345753042990),(121,132506721787950),(122,123151745212463),(123,11409768594),(124,132506923581613),(125,86865109966878),(126,12148097178),(127,19193389082),(128,19193389078),(129,189),(130,152),(131,2621592),(132,14698496147),(133,138549069316118),(134,420),(135,19194429466),(136,1294491),(137,1458334),(149,24696987749),(151,124804368777350),(152,1693419988130267192),(153,873791246241448070),(154,873793445264703622),(155,873797843311214726),(158,123709823746242),(160,4612203994514123972650),(165,96723363273182268005113916),(180,1711436585663037532),(182,1269791),(188,175929981108279),(191,63779392602162),(198,991287),(203,491576),(204,1835104),(207,1711436585663037500),(214,21476753514),(223,1558296054712582170),(226,114),(227,2621496),(229,3187027),(245,139104396075177),(246,9335043409777113260203),(247,1558296054712647754),(252,123708078530713),(254,810742502201417775),(260,15100780598),(264,4612208495364301086808),(265,1024029),(268,16980517037),(287,563016481593032760),(288,432),(294,424),(298,517972787932479526),(302,2621500),(303,86869539233822),(320,1139534415615557826),(321,16175169736),(324,6912663599),(330,113263121064070),(331,945868085222645907),(336,13825220665),(338,123709622419650),(340,563016481593065532),(345,83566574952471),(347,981897978934206552),(348,14161445043),(351,1139534415481421978),(352,72846525442438368597762253),(357,1013429226861772953),(358,9298167939323382202428),(362,9335115471219240435867),(363,98967590625448),(366,1013430327245922507),(371,1058469622054510795),(374,413),(375,1522266157712302098),(379,1013431426891710658),(383,8892285518812213018793),(385,138548934918205),(387,131948911976495),(391,1053908291220725859),(392,132503030800430),(407,1687630),(410,21475827753),(422,10603667486),(423,139104395993293),(432,16107044921),(435,16912449591),(438,1135030266030686301),(445,128650578780214),(448,3547192),(493,1621357445551800360),(506,1085496716705767594),(526,1135037413930541228),(590,3514655),(601,3383583),(609,68727329415222),(621,9298212923639857995875),(627,3547447),(633,1139543212648317098),(640,3547457),(653,3383643),(657,3514715),(678,3481963),(794,67707889381477186628796509),(911,3449209),(921,227),(924,12685041810),(934,3547423),(942,166033168457775),(954,1139543212648317130),(962,3449143),(969,1134987379708313724),(970,98967590600806),(978,3481903),(985,13893189833),(989,129207784136843),(996,80273610948662),(998,3416445),(999,15033172025),(1026,927821796849270862),(1031,1245241),(1041,3449203),(1050,128649974456375),(1061,13825065017),(1071,157236269932573),(1073,16443138194),(1074,1135037413930401964),(1079,873796744135131270),(1087,13892837511),(1088,1134993975368638494),(1093,13651153631026661179442),(1114,1008892086827352125),(1118,8053448743),(1120,139104060145844),(1124,138552290541665),(1130,8634062630277010899082),(1137,12765628834750780792858),(1138,9298140884736309698590),(1144,113260167438364),(1149,109412029908202684592807978),(1150,117111814414470),(1175,10469449756),(1176,927827293534691389),(1193,7969822201691778523286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576989 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1bd2065c30f0de5 0x2a4065843d09b6 0x4340bf88230872 0x3a406988d505d6) (w 0x5bc02480270192 0x21c0e180a300e2 0x3ca043c1c50226 0x2bc07280130186)) (q (w 0x44401380f701fa 0x198a009c0870092 0x19a2043c14b02f2 0x3c2054c65f0282) (w 0x1eec05d40af801e 0x32405a80ba8193 0x102c075804a8177 0x32025c07109e6))) (q (q (w 0x1c7c0b4813106d6 0x13ec12382430f9a 0x81c0e3800909f2 0x186c35e86c7087a) (w 0xb4c060400d8cae 0x6fc17580ad063e 0xa5a064c29f03de 0x3f407b82d30572)) (q (w 0x29c03880c101aa 0x12cc08080890b82 0xfd410381c709ee 0x214064408980e2) (w 0x16143a6851b0202 0x8440b483210b1a 0x19a2053c43d06b6 0xfe400680a70112)))) (q (q (q (w 0x12c39983f307ee 0x360388043004e 0x712044c0c30859 0x360098049001a) (w 0x5a42c6834d0701 0x1ccc1f9888107f2 0x9c025860900e2 0x12c00688e5038a)) (q (w 0x360098049004e 0x4c41b1835f0125 0x90c3e6871f02d2 0x2427c84fb048e) (w 0x10f41fc87cf038e 0x187c366873307e6 0x1adc013804b0dae 0x340e280710086))) (q (q (w 0x2ea004c0130092 0x4c004800d8e66 0xfe43d982828013 0x63402a4013853e) (w 0x634021402782de 0x4c1f64027804e 0x4e126854d07d2 0x71c10580cd0065)) (q (w 0x90428083350026 0x1984333837b0036 0x2401c80270cb6 0x25a004c1c50092) (w 0xa8402240138386 0x238a004c1990012 0xb4004401b86ba 0x9e10988f08013))))) (q (q (q (q (w 0x1bc11a82a90215 0xb6c18f8019010a 0xb741ab82f7051a 0xbd408480ef057e) (w 0x3c07380f10012 0x1c405880f08073 0x16c02b80c08087 0x10e01c80b50086)) (q (w 0x12e1b981ed06a5 0x70c039888b00d1 0x13c04382350132 0xbb427b816f00a6) (w 0xbac00482f10096 0x1c446a810d1046 0x1c01c80b501ee 0x2cc017404f8086))) (q (q (w 0xeac20e842b0156 0xc6c1898319009e 0x2354178804b006e 0x1c07b80b500e2) (w 0x71400480390086 0x11a417383aa805f 0x1407280888073 0xfdc07180fd0072)) (q (w 0x1c400680d5018a 0x2dc07640058e66 0x14006c08d00da 0xe60048037005e) (w 0x4f401f828d0501 0xe4057403f869e 0x240178005007e 0x203c14a82968073)))) (q (q (q (w 0xbfc04f827b05e6 0x35c11a82d70622 0xd3c17684f70132 0x1401b80f1001a) (w 0x23f417f403f8012 0x21bc16b80e5063e 0xa9401f806d00ee 0x14078800d069e)) (q (w 0x3605180370012 0xf604687390079 0x24bc42f81790cad 0x2e404f807d0032) (w 0x35c000823505ae 0xbb427b80370132 0xe02000c07b093a 0xfe40268661106a))) (q (q (w 0x439c886308da 0x9040068007007a 0x2401780050072 0x1802000c03702de) (w 0x1afa003c5ff00ca 0x3635e86c70282 0x40402f807f0565 0x1ec24e80530152)) (q (w 0x5bc0048031001a 0x5bc0788031000e 0xbc00480050002 0xb044324007801e) (w 0x1c01180ab0856 0xdc004802f000a 0x23ec36340078002 0x212c49783030426)))))) (q (q (q (q (q (w 0x71c01981ad03f2 0x153417684f7020e 0x5bc0008007049a 0x39c004802f000a) (w 0x3443344001838a 0x43a002c2090b96 0x1ec24e8001015a 0x1605280048003)) (q (w 0xb32000c02d0001 0x198a003c6d7116a 0x4ac0284009860e 0x3600082ed0aae) (w 0x342ff875d0bd9 0x36000824d0f4a 0x2600680090001 0x3e427981eb05ad))) (q (q (w 0x102006c0090e66 0x2302007c0010512 0x6602383f90206 0x3c306865b003d) (w 0x4a007c0010482 0x640fb823502de 0x180412f807d02a2 0x3c2ff85ed0c0e)) (q (w 0x4006810d0f0a 0x3e1448000801b 0x5e40ae802b0261 0x1bd43ca843d040e) (w 0x3c31186d90de6 0x108417684f70ae6 0x1ccc00480f9001a 0xbba009c001003a)))) (q (q (q (w 0x15042a181cb0102 0x4c40bf82f907b6 0x5240f981f5047e 0x23c21e82ed0ae6) (w 0xa407f80610356 0x9343d2807b093a 0x1bd4311810d1046 0x1084000800f0de6)) (q (w 0x67a00cc00101f6 0xc0ec82a90076 0x8412a400380ce 0x3fc01a800302a6) (w 0x161403d849d0052 0xbb40868823086a 0xdec33384c30cc2 0x197c2f680630cd2))) (q (q (w 0x208c00c860d0cb6 0x240008013021a 0x17407e4003801a 0x252001c0010006) (w 0x5b42ff400980ba 0x17b2006c00f0006 0xc056800d01c2 0x402e84f28007)) (q (w 0x2f416a400d8e66 0x164279840b0eea 0xcc11a8008801f 0x238c00b40098002) (w 0x1ec3c98523001e 0x201409786350426 0x20c05680bf01b6 0x3e03c80910116))))) (q (q (q (q (w 0x1c01989311191 0x2403c808b001a 0x16da003c0030092 0x6c330400d8512) (w 0x196432a85cb0cae 0x70c45e81f68027 0x65c11a80d9019e 0x904273880f001a)) (q (w 0x37c06e8952801b 0xadc11a832101b2 0x1404045800d04ba 0x26c04e80790482) (w 0x3c10c80f50106 0x22c03d85230026 0x282006c0ad00f2 0x341b68075004e))) (q (q (w 0x1e4045807b0a46 0x1240008007015a 0x7f2003c0030012 0x31c0998137026a) (w 0x2404880830002 0xc000c87f0006 0xb941b04007800e 0x9241b38004801b)) (q (w 0x1404022825d125e 0x3402240058482 0xd3c165400d865e 0x1c00181170762) (w 0x12006c105001a 0x24003800d0116 0x71400180010006 0x2001c00b0003)))) (q (q (w 0x5400040058022 0x14001806b000f 0x1ec24e80248013 0xc0028009000e) (w 0x1f2414486928013 0xc00380050002 0x9005a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h95 h96 h107 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2576989 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1395 32),Z2762,Z3976⟩,⟨Z486,(R u98 Z1740 98),(R u63 Z3270 63),Z4064⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R u34 Z2137 34),Z3619,(R Z4163 u124 124)⟩,⟨Z1058,Z2367,Z3866,Z1058⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1471 u31 31) u61 61),Z2859,Z4000⟩,⟨(R u4 Z567 4),Z1866,Z3341,Z4102⟩,⟨(R u18 (R u1 Z833 1) 18),Z2223,Z3738,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R Z2404 u43 43),Z3920,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1510,Z2969,Z4027⟩,⟨Z633,(R u40 (R u34 Z1917 34) 40),Z3493,Z4129⟩,⟨(R u82 Z912 82),(R Z2299 u61 61),Z3793,(R u82 Z912 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R u98 (R u82 Z2577 82) 98),Z3939,(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 (R (R Z1632 u16 16) u24 24) 32),(R Z3198 u61 61),(R Z4045 u91 91)⟩,⟨Z663,(R u40 Z2019 40),Z3575,Z4146⟩,⟨(R u18 Z985 18),Z2336,Z3833,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),(R (R Z2695 u115 115) u124 124),(R Z3958 u121 121),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1404,Z2778,Z3980⟩,⟨Z518,Z1765,Z3317,Z4084⟩,⟨(R Z772 u111 111),(R u98 Z2154 98),Z3637,(R Z4167 u124 124)⟩,⟨Z1070,Z2371,Z3875,Z1070⟩⟩,⟨⟨(R u65 Z127 65),Z1490,(R (R Z2907 u119 119) u128 128),Z4009⟩,⟨(R Z615 u68 68),Z1886,Z3434,Z4107⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2245 u36 36) u43 43),Z3756,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2474,Z3924,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z341,(R u32 Z1516 32),Z2978,(R Z4031 u121 121)⟩,⟨Z646,(R u98 Z1948 98),Z3517,Z4133⟩,⟨Z922,Z2309,Z3803,Z922⟩,⟨Z1248,Z2598,Z3943,Z1248⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u65 Z1689 65) 98),Z3223,(R Z4049 u91 91)⟩,⟨Z671,(R u40 (R u8 Z2031 8) 40),Z3589,Z4151⟩,⟨(R u82 Z1000 82),Z2341,Z3841,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R (R Z2722 u55 55) u61 61),Z3962,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1443 u91 91) u96 96) u124 124),Z2787,Z3985⟩,⟨Z539,(R u107 Z1781 107),Z3325,(R Z4091 u115 115)⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z2198 107),Z3644,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2380,Z3881,(R u18 Z1081 18)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R Z1498 u125 125),Z2922,(R Z4014 u124 124)⟩,⟨Z620,Z1898,Z3458,(R Z4111 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2256 107),Z3762,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1158,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3931,Z1158⟩⟩,⟨⟨Z345,(R Z1547 u96 96),(R (R Z3015 u121 121) u124 124),(R Z4036 u91 91)⟩,⟨Z651,(R (R Z1984 u7 7) u55 55),Z3538,Z4137⟩,⟨Z935,(R (R Z2325 u111 111) u125 125),Z3813,Z935⟩,⟨Z1267,Z2647,Z3949,Z1267⟩⟩,⟨⟨(R u65 Z447 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z3227 u125 125) u128 128),Z4056⟩,⟨Z701,(R u107 Z2091 107),Z3595,(R (R Z4155 u115 115) u121 121)⟩,⟨Z1027,Z2357,Z3854,Z1027⟩,⟨Z1343,(R (R Z2747 u119 119) u125 125),Z3967,Z1343⟩⟩⟩,⟨⟨⟨Z88,Z1455,Z2800,Z3994⟩,⟨(R u107 Z547 107),(R u98 Z1828 98),Z3333,Z4096⟩,⟨Z816,(R u123 (R u107 Z2210 107) 123),Z3729,Z816⟩,⟨(R u82 Z1103 82),(R u63 Z2392 63),Z3885,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1502 32),(R (R Z2938 u59 59) u61 61),Z4021⟩,⟨Z628,Z1905,Z3467,Z4125⟩,⟨(R u82 Z906 82),Z2276,Z3787,(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3935,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z349 u72 72),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z3093 u59 59),(R Z4041 u91 91)⟩,⟨Z657,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3553,(R Z4141 u115 115)⟩,⟨Z949,Z2331,Z3828,Z949⟩,⟨(R u18 Z1293 18),Z2665,Z3954,(R u18 Z1293 18)⟩⟩,⟨⟨Z455,(R u98 Z1735 98),(R u63 Z3266 63),Z4060⟩,⟨Z737,(R u34 Z2119 34),Z3615,(R Z4159 u121 121)⟩,⟨Z1039,Z2362,Z3861,Z1039⟩,⟨(R (R Z1364 u31 31) u59 59),Z2753,Z3972,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1399 32),Z2767,Z3977⟩,⟨Z497,(R u98 Z1742 98),(R u63 (R u32 Z3271 32) 63),Z4079⟩,⟨Z751,(R u98 Z2145 98),Z3620,Z4164⟩,⟨Z1063,Z2368,Z3868,Z1063⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1473 u31 31) u61 61),(R (R Z2881 u24 24) u55 55),(R Z4005 u115 115)⟩,⟨(R Z588 u16 16),Z1868,Z3412,Z4104⟩,⟨(R u18 (R u1 Z836 1) 18),Z2235,Z3739,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),Z2435,Z3921,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1513 32),Z2971,(R Z4028 u115 115)⟩,⟨Z634,(R u34 Z1922 34),Z3495,(R Z4130 u121 121)⟩,⟨(R u82 Z914 82),(R Z2300 u61 61),Z3799,(R u82 Z914 82)⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),Z3940,Z1235⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1663 1) 34),(R Z3199 u61 61),(R Z4046 u91 91)⟩,⟨Z664,(R u40 (R u8 Z2020 8) 40),Z3577,(R Z4148 u121 121)⟩,⟨(R u18 (R u4 Z986 4) 18),Z2337,Z3835,(R u18 (R u4 Z986 4) 18)⟩,⟨(R u82 Z1319 82),(R (R Z2697 u115 115) u124 124),(R Z3959 u124 124),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1407 32),Z2781,Z3982⟩,⟨Z520,(R (R Z1768 u36 36) u43 43),Z3318,Z4085⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2157 98),Z3639,(R (R Z773 u95 95) u111 111)⟩,⟨Z1072,Z2374,Z3876,Z1072⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1495 u95 95) u125 125),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4010⟩,⟨(R Z616 u68 68),Z1892,Z3445,(R Z4108 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2250 107),Z3758,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3927,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z342,Z1533,Z2989,(R Z4032 u124 124)⟩,⟨Z647,Z1958,Z3524,Z4134⟩,⟨Z924,Z2311,Z3805,Z924⟩,⟨Z1251,(R (R Z2615 u55 55) u59 59),(R Z3944 u91 91),Z1251⟩⟩,⟨⟨(R u65 Z440 65),(R u98 (R u65 Z1692 65) 98),(R (R Z3224 u125 125) u128 128),Z4052⟩,⟨(R (R Z695 u6 6) u16 16),Z2064,Z3591,Z4152⟩,⟨(R u82 Z1007 82),Z2343,Z3847,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R (R Z2724 u55 55) u61 61),Z3963,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1445 u91 91) u96 96) u124 124),Z2788,Z3986⟩,⟨(R u107 Z542 107),(R u107 Z1790 107),Z3327,(R Z4092 u115 115)⟩,⟨Z804,(R u123 (R u107 Z2199 107) 123),Z3651,Z804⟩,⟨(R u18 Z1083 18),Z2381,Z3882,(R u18 Z1083 18)⟩⟩,⟨⟨Z194,(R (R Z1499 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z4015⟩,⟨Z621,Z1900,Z3460,(R Z4112 u124 124)⟩,⟨(R u82 Z901 82),(R u107 Z2258 107),Z3763,(R u82 Z901 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,Z3932,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z346,(R Z1549 u96 96),(R Z3016 u121 121),(R Z4037 u91 91)⟩,⟨Z653,Z1997,Z3539,(R Z4138 u121 121)⟩,⟨Z936,(R (R Z2326 u111 111) u125 125),Z3816,Z936⟩,⟨(R (R Z1283 u91 91) u121 121),Z2652,Z3951,(R (R Z1283 u91 91) u121 121)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1730 98),(R u63 Z3235 63),Z4057⟩,⟨Z710,(R u107 Z2094 107),Z3596,(R (R Z4156 u115 115) u124 124)⟩,⟨Z1032,Z2358,Z3858,Z1032⟩,⟨Z1349,(R (R Z2748 u119 119) u125 125),Z3968,Z1349⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1464,Z2802,Z3997⟩,⟨(R u107 Z551 107),(R u98 Z1839 98),Z3335,(R Z4098 u121 121)⟩,⟨(R (R Z824 u72 72) u96 96),(R u123 (R u107 Z2212 107) 123),Z3733,(R (R Z824 u72 72) u96 96)⟩,⟨(R u82 Z1107 82),(R u63 Z2396 63),Z3886,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1503 32),Z2965,Z4022⟩,⟨Z630,(R u40 (R u34 Z1906 34) 40),Z3488,Z4126⟩,⟨(R u82 Z907 82),Z2280,Z3789,(R u82 Z907 82)⟩,⟨Z1212,(R u34 (R u18 Z2557 18) 34),Z3936,Z1212⟩⟩,⟨⟨Z406,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z3094 u59 59),(R Z4042 u91 91)⟩,⟨Z658,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3559,(R Z4142 u115 115)⟩,⟨(R (R Z967 u91 91) u115 115),Z2332,Z3829,(R (R Z967 u91 91) u115 115)⟩,⟨(R u18 Z1297 18),(R Z2670 u36 36),(R Z3955 u115 115),(R u18 Z1297 18)⟩⟩,⟨⟨Z460,(R u98 Z1736 98),(R u63 Z3267 63),Z4061⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u34 Z2122 34),Z3616,(R Z4160 u124 124)⟩,⟨Z1044,Z2363,Z3862,Z1044⟩,⟨(R (R Z1366 u31 31) u59 59),Z2755,Z3973,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1400 32),Z2768,(R Z3978 u121 121)⟩,⟨Z512,(R u98 (R Z1745 u66 66) 98),(R u63 (R u32 Z3273 32) 63),Z4080⟩,⟨Z752,(R u98 Z2148 98),Z3632,(R (R Z4165 u121 121) u124 124)⟩,⟨Z1064,Z2369,Z3873,Z1064⟩⟩,⟨⟨(R u65 Z125 65),Z1478,Z2898,(R Z4006 u115 115)⟩,⟨(R Z612 u68 68),Z1880,Z3417,Z4105⟩,⟨(R u18 (R u1 Z838 1) 18),Z2239,Z3741,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,(R u40 Z2437 40),Z3922,Z1129⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1514 32),Z2972,Z4029⟩,⟨Z643,(R u98 Z1936 98),Z3496,(R Z4131 u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2301 u61 61),Z3800,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1236,(R u98 (R u82 Z2586 82) 98),Z3941,Z1236⟩⟩,⟨⟨(R u1 Z424 1),(R u34 (R u1 Z1668 1) 34),(R Z3200 u61 61),(R (R Z4047 u91 91) u121 121)⟩,⟨Z665,(R u40 (R u8 Z2021 8) 40),Z3578,(R Z4149 u124 124)⟩,⟨(R u82 Z997 82),Z2338,Z3837,(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),Z2700,Z3960,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1412 32),Z2782,(R Z3983 u91 91)⟩,⟨Z524,(R u107 Z1777 107),Z3321,Z4086⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2160 98),Z3641,(R (R Z774 u95 95) u111 111)⟩,⟨Z1074,Z2375,Z3879,Z1074⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1496 u95 95) u125 125),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4012 u121 121)⟩,⟨Z618,Z1893,Z3451,Z4109⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2253 107),Z3759,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2484 u111 111) u128 128),Z3928,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z343,Z1535,Z2991,Z4033⟩,⟨Z648,(R u40 Z1960 40),Z3528,(R Z4135 u115 115)⟩,⟨Z926,Z2320,Z3806,Z926⟩,⟨Z1256,(R (R Z2616 u55 55) u59 59),Z3945,Z1256⟩⟩,⟨⟨(R u65 Z443 65),(R u98 (R u65 Z1694 65) 98),(R (R Z3225 u125 125) u128 128),Z4053⟩,⟨(R (R Z697 u6 6) u16 16),Z2083,Z3593,(R Z4153 u115 115)⟩,⟨(R u82 Z1009 82),Z2345,Z3848,(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),(R Z3964 u91 91),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,Z2793,Z3992⟩,⟨Z543,(R Z1795 u115 115),Z3328,Z4093⟩,⟨Z807,(R u123 (R u107 Z2204 107) 123),Z3686,Z807⟩,⟨(R u18 Z1094 18),(R u63 Z2385 63),Z3883,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1500,(R (R Z2934 u59 59) u61 61),Z4016⟩,⟨Z622,Z1901,Z3463,Z4113⟩,⟨(R u82 Z902 82),Z2262,Z3784,(R u82 Z902 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2538 u115 115) u121 121),Z3933,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z347 u72 72),(R Z1550 u96 96),Z3091,(R Z4038 u91 91)⟩,⟨Z654,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3540,(R Z4139 u124 124)⟩,⟨Z937,(R (R Z2328 u111 111) u125 125),Z3823,Z937⟩,⟨(R (R Z1285 u91 91) u121 121),Z2654,Z3952,(R (R Z1285 u91 91) u121 121)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1731 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4058⟩,⟨Z713,(R u107 Z2103 107),Z3613,(R Z4157 u115 115)⟩,⟨Z1037,Z2359,Z3859,Z1037⟩,⟨Z1355,(R (R Z2750 u119 119) u125 125),Z3969,Z1355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z1469 u31 31) u61 61),Z2804,Z3998⟩,⟨(R u107 Z556 107),(R (R Z1850 u68 68) u104 104),Z3337,(R Z4099 u124 124)⟩,⟨(R (R Z827 u72 72) u96 96),(R u123 (R u107 Z2216 107) 123),Z3735,(R (R Z827 u72 72) u96 96)⟩,⟨(R u82 Z1109 82),(R u63 Z2398 63),Z3918,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1504 32),Z2966,Z4024⟩,⟨Z631,(R u34 Z1911 34),Z3489,(R Z4127 u115 115)⟩,⟨(R u82 Z909 82),Z2294,Z3791,(R u82 Z909 82)⟩,⟨Z1215,(R u34 (R u18 Z2560 18) 34),(R Z3937 u121 121),Z1215⟩⟩,⟨⟨(R u1 Z414 1),(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),(R Z3096 u59 59),(R Z4043 u91 91)⟩,⟨Z659,(R (R Z2010 u111 111) u119 119),Z3572,Z4144⟩,⟨Z970,Z2333,Z3830,Z970⟩,⟨(R u18 Z1299 18),(R Z2673 u36 36),Z3956,(R u18 Z1299 18)⟩⟩,⟨⟨Z472,(R u98 Z1737 98),(R u63 (R u32 Z3268 32) 63),(R Z4062 u121 121)⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z2125 34),Z3617,Z4161⟩,⟨Z1051,Z2364,Z3863,Z1051⟩,⟨(R (R Z1367 u31 31) u59 59),Z2757,Z3974,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1401 32),Z2776,(R Z3979 u124 124)⟩,⟨Z515,Z1746,(R u63 (R u32 Z3274 32) 63),Z4083⟩,⟨Z755,(R u98 Z2152 98),Z3633,(R Z4166 u121 121)⟩,⟨Z1065,Z2370,Z3874,Z1065⟩⟩,⟨⟨(R u65 Z126 65),Z1481,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4008⟩,⟨(R Z613 u68 68),Z1881,Z3432,Z4106⟩,⟨(R u18 (R u1 Z840 1) 18),Z2242,Z3752,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2458 u16 16),(R Z3923 u91 91),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z340,(R u32 Z1515 32),Z2977,Z4030⟩,⟨Z645,(R u98 Z1937 98),Z3500,Z4132⟩,⟨Z917,Z2307,Z3801,Z917⟩,⟨Z1239,(R u98 (R u82 Z2587 82) 98),Z3942,Z1239⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),(R Z3201 u61 61),(R (R Z4048 u91 91) u124 124)⟩,⟨Z669,(R u40 (R u8 Z2027 8) 40),Z3579,(R Z4150 u124 124)⟩,⟨(R u82 Z998 82),Z2339,Z3840,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R (R Z2721 u55 55) u61 61),Z3961,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1413 32),Z2783,(R Z3984 u91 91)⟩,⟨Z529,Z1779,Z3323,Z4090⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2161 98),Z3642,(R (R Z775 u95 95) u111 111)⟩,⟨Z1075,Z2377,Z3880,Z1075⟩⟩,⟨⟨(R Z139 u68 68),(R (R Z1497 u95 95) u125 125),Z2921,(R Z4013 u124 124)⟩,⟨Z619,Z1894,Z3452,Z4110⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2254 107),Z3760,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1156,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3930,Z1156⟩⟩,⟨⟨Z344,Z1536,(R (R Z3013 u121 121) u124 124),(R Z4034 u91 91)⟩,⟨Z650,Z1969,Z3536,Z4136⟩,⟨Z934,(R (R Z2323 u111 111) u125 125),Z3808,Z934⟩,⟨Z1260,(R (R Z2620 u55 55) u59 59),Z3948,Z1260⟩⟩,⟨⟨(R u65 Z446 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3226 u125 125) u128 128),Z4055⟩,⟨Z700,(R Z2086 u43 43),Z3594,(R Z4154 u115 115)⟩,⟨Z1023,Z2356,Z3849,Z1023⟩,⟨Z1337,Z2736,Z3965,Z1337⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1453,Z2794,Z3993⟩,⟨(R u107 Z545 107),(R u98 Z1827 98),Z3331,Z4094⟩,⟨Z810,(R u107 Z2205 107),Z3697,Z810⟩,⟨(R (R Z1100 u6 6) u24 24),(R u63 Z2390 63),Z3884,(R (R Z1100 u6 6) u24 24)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1501 32),(R (R Z2935 u59 59) u61 61),(R Z4017 u91 91)⟩,⟨Z627,Z1903,Z3465,Z4124⟩,⟨(R u82 Z903 82),Z2267,Z3786,(R u82 Z903 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2541,(R Z3934 u115 115),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z348 u72 72),(R Z1552 u96 96),(R Z3092 u59 59),(R Z4040 u91 91)⟩,⟨Z656,(R (R Z2006 u104 104) u111 111),Z3543,Z4140⟩,⟨Z938,Z2329,Z3826,Z938⟩,⟨Z1288,Z2656,Z3953,Z1288⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1732 98),(R u63 Z3265 63),(R Z4059 u115 115)⟩,⟨Z724,(R Z2115 u121 121),Z3614,Z4158⟩,⟨Z1038,Z2361,Z3860,Z1038⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),Z3971,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1470 u31 31) u61 61),Z2805,Z3999⟩,⟨Z565,Z1852,Z3339,(R Z4100 u124 124)⟩,⟨(R (R Z829 u72 72) u96 96),(R (R u107 Z2218 107) u111 111),Z3737,(R (R Z829 u72 72) u96 96)⟩,⟨(R u82 Z1113 82),(R u63 Z2402 63),Z3919,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1507,Z2968,Z4025⟩,⟨Z632,(R u40 (R u34 Z1916 34) 40),Z3491,Z4128⟩,⟨(R u82 Z910 82),(R Z2297 u61 61),Z3792,(R u82 Z910 82)⟩,⟨(R (R Z1229 u72 72) u96 96),(R u34 (R u18 Z2561 18) 34),(R Z3938 u124 124),(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),Z3177,(R (R Z4044 u91 91) u115 115)⟩,⟨Z660,(R u40 Z2013 40),Z3574,Z4145⟩,⟨(R u18 Z972 18),Z2335,Z3832,(R u18 Z972 18)⟩,⟨(R u18 Z1308 18),Z2692,Z3957,(R u18 Z1308 18)⟩⟩,⟨⟨(R Z484 u2 2),(R u98 Z1739 98),(R u63 Z3269 63),(R Z4063 u124 124)⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u34 Z2134 34),Z3618,(R Z4162 u121 121)⟩,⟨Z1053,Z2365,Z3864,Z1053⟩,⟨Z1394,Z2761,(R Z3975 u115 115),Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
