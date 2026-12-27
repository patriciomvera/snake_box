import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s1968083 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213598867) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 1812111379) (lf 35738221977629) (lf 132506990543024) (lf 639011)) (node (lf 85231410240267290920763402) (lf 14564335817) (lf 3195139) (lf 16107724912)) (node (lf 7046832169) (lf 14564368595) (lf 3293509) (lf 7046832169))) (node (node (lf 13356032135) (lf 3691405335) (lf 127558517047462) (lf 10200793112)) (node (lf 86321931657363) (lf 1441187618913452080) (lf 133605831098546) (lf 133052584837166)) (node (lf 8117414155484147122316) (lf 1679437) (lf 3522841) (lf 15704342618)) (node (lf 129205167022219) (lf 1728711) (lf 3359067) (lf 129205167022219))) (node (node (lf 13624500363) (lf 35737953542169) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 12282159239) (lf 1859779) (lf 942135) (lf 105565599039546)) (node (lf 35736342732825) (lf 5436465227) (lf 3162407) (lf 131957099724906)) (node (lf 3154468903) (lf 136903762026649) (lf 3309923) (lf 3154468903))) (node (node (lf 5301854219) (lf 1414163272303001626) (lf 15906726093) (lf 12885426206)) (node (lf 7969822186296669536392) (lf 43435608825863) (lf 136905574121656) (lf 12885688384)) (node (lf 352291) (lf 131955422757008) (lf 3391803) (lf 352291)) (node (lf 16174686383) (lf 68725987057749) (lf 3539313) (lf 16174686383)))) (node (node (node (lf 1204363) (lf 3825639475) (lf 16309379299) (lf 100065222246416)) (node (lf 3422773267) (lf 106115557187741) (lf 7852679267) (lf 16643981347)) (node (lf 102264984453258) (lf 14564270217) (lf 3326211) (lf 16644595832)) (node (lf 10994520702000933650442) (lf 14832836821) (lf 3424585) (lf 10994520702000933650442))) (node (node (lf 110511187435657) (lf 101717107859607) (lf 66528037642313) (lf 105563317338136)) (node (lf 1237015) (lf 106115288670369) (lf 68727597867061) (lf 105565330604086)) (node (lf 1288047087694594070) (lf 7315529805) (lf 3522845) (lf 16912449626)) (node (lf 1400973) (lf 1777753) (lf 3539291) (lf 1400973))) (node (node (lf 9731940491) (lf 66524816023577) (lf 129758144315562) (lf 10469621788)) (node (lf 48932092846101) (lf 696397) (lf 8121131097) (lf 12482986042)) (node (lf 53328528744465) (lf 53331750412361) (lf 3244331) (lf 133057014022256)) (node (lf 11812593834) (lf 1558296054712647754) (lf 3391851) (lf 11812593834))) (node (node (lf 5301985287) (lf 103916399648923) (lf 16980484301) (lf 737310)) (node (lf 17044376608787) (lf 1646665) (lf 1711436585663037532) (lf 133053792796736)) (node (lf 827433) (lf 63228026183699) (lf 3350935) (lf 827433)) (node (lf 12953460881) (lf 139103053717661) (lf 3309943) (lf 12953460881)))) (node (node (node (lf 188423) (lf 4094074901) (lf 893029) (lf 9664413712)) (node (lf 12013707411) (lf 139100906021021) (lf 7718199347) (lf 11677491246)) (node (lf 85837127663781805736280084) (lf 58829979639883) (lf 3547567) (lf 827470)) (node (lf 11745452171) (lf 14832803989) (lf 3408207) (lf 11745452171))) (node (node (lf 221195) (lf 101167352037526) (lf 16712081641) (lf 10201333784)) (node (lf 30238247673863) (lf 106115221553312) (lf 139104664576213) (lf 12214550582)) (node (lf 35736342749213) (lf 14832738507) (lf 3490079) (lf 16241279072)) (node (lf 1941681) (lf 53332287234073) (lf 3408225) (lf 1941681))) (node (node (lf 112710479126669) (lf 136902151184537) (lf 68726792478797) (lf 131951865233436)) (node (lf 101715094462613) (lf 1646787) (lf 8120901689) (lf 131953878499386)) (node (lf 106113677893785) (lf 62127843434513) (lf 3408175) (lf 138554706460786)) (node (lf 35737416622121) (lf 1558295504352788506) (lf 3244397) (lf 35737416622121))) (node (node (lf 792721505079361672) (lf 103366643761306) (lf 1657386792527921232) (lf 16107044894)) (node (lf 50029725442067) (lf 4899528713) (lf 139104664527069) (lf 1597518)) (node (lf 10846928731713944436742) (lf 1089987672217763986) (lf 3473729) (lf 10846928731713944436742)) (node (lf 1080969475564880016) (lf 138553297895580) (lf 3219847) (lf 1080969475564880016)))) (node (node (node (lf 11208302727) (lf 3825655859) (lf 15637995687) (lf 133050571571216)) (node (lf 14161240211) (lf 16980091037) (lf 133605898215603) (lf 11677728814)) (node (lf 6936696433977169445004) (lf 99740291179273090748661770) (lf 3178773) (lf 16643981390)) (node (lf 15771984011) (lf 14564352199) (lf 3277139) (lf 15771984011))) (node (node (lf 11476770955) (lf 35737953558569) (lf 136355549880520) (lf 136349643374616)) (node (lf 10268893331) (lf 811075) (lf 138554908754132) (lf 131953610063926)) (node (lf 53328528793625) (lf 15906513101) (lf 3227941) (lf 16107044965)) (node (lf 1062952877965000844) (lf 14564368537) (lf 3514795) (lf 1062952877965000844))) (node (node (lf 3154370577) (lf 136352328261784) (lf 139104396091627) (lf 286750)) (node (lf 119309428072601) (lf 1745097) (lf 136905641238713) (lf 12885450816)) (node (lf 105563922071704) (lf 132505178579089) (lf 3309875) (lf 105563922071704)) (node (lf 62126769446953) (lf 68725987057755) (lf 3408241) (lf 62126769446953))) (node (node (lf 936845490254913672) (lf 35738222026781) (lf 132507057856721) (lf 11677319203)) (node (lf 50029859659787) (lf 14027399367) (lf 139104597278908) (lf 1597536)) (node (lf 12282290311) (lf 5704933397) (lf 3178821) (lf 12282290311)) (node (lf 92487031319405306755432466) (lf 1585320401323098192) (lf 3473789) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1138823) (lf 102266796662930) (lf 12986944727638820388896) (lf 85771570872336)) (node (lf 5570207763) (lf 68723839311925) (lf 132506722107568) (lf 15704342563)) (node (lf 102814874558611) (lf 15638077641) (lf 3227907) (lf 16241279043)) (node (lf 1400875) (lf 14832804051) (lf 3342661) (lf 1400875))) (node (node (lf 40133852209159) (lf 11437233557518980268054) (lf 15570878630) (lf 95667712540696)) (node (lf 117108525703317) (lf 1441187618913452064) (lf 2007157) (lf 136351119769646)) (node (lf 8117414157133615890572) (lf 5436448843) (lf 3244315) (lf 16107044954)) (node (lf 1053944579064422538) (lf 1728663) (lf 3391835) (lf 1053944579064422538))) (node (node (lf 909820593553113227) (lf 66524816023605) (lf 130307900334283) (lf 102265050841116)) (node (lf 819738705199775878) (lf 630857) (lf 205616728391734) (lf 12482797626)) (node (lf 53328528777241) (lf 1504246261309063238) (lf 3211559) (lf 133056611369066)) (node (lf 1360113478899417126) (lf 136903761928345) (lf 3342691) (lf 1360113478899417126))) (node (node (lf 5301985291) (lf 1414163272302936090) (lf 139104396091597) (lf 548894)) (node (lf 7969822190145161576584) (lf 1468213065706651654) (lf 136905573990584) (lf 12885729344)) (node (lf 417827) (lf 131955422724240) (lf 3473723) (lf 417827)) (node (lf 106114751783057) (lf 68725987057741) (lf 3309941) (lf 106114751783057)))) (node (node (node (lf 1597579) (lf 4094107701) (lf 133056612294850) (lf 102264245534736)) (node (lf 5570256915) (lf 139101174472891) (lf 7852679251) (lf 100067235512366)) (node (lf 1286173) (lf 15638012041) (lf 3350935) (lf 16913031292)) (node (lf 10994736874783047434250) (lf 16443449557) (lf 3162443) (lf 10994736874783047434250))) (node (node (lf 109960827576454) (lf 100617327796375) (lf 66528037642281) (lf 13087473688)) (node (lf 17044108140563) (lf 106115490054320) (lf 112434528969722038816768052) (lf 12214362166)) (node (lf 1318945) (lf 5436448781) (lf 3359007) (lf 827488)) (node (lf 1941675) (lf 66526963769429) (lf 3244381) (lf 1941675))) (node (node (lf 10537246859) (lf 106115288719513) (lf 129207784521898) (lf 10469720092)) (node (lf 84626873552489231146975240) (lf 827469) (lf 8121131065) (lf 12483035194)) (node (lf 53330676293657) (lf 62127843434569) (lf 3309867) (lf 136355548954736)) (node (lf 11812593830) (lf 12765561280206010400794) (lf 3457387) (lf 11812593830))) (node (node (lf 5301985311) (lf 102816351084699) (lf 1135039063399416012) (lf 786462)) (node (lf 17044376608779) (lf 5436416071) (lf 1711436585663037500) (lf 136352327729216)) (node (lf 827445) (lf 12470512450370236071954) (lf 3375425) (lf 827445)) (node (lf 16174817457) (lf 139103053652125) (lf 3424633) (lf 16174817457)))) (node (node (node (lf 319495) (lf 7852236853) (lf 958565) (lf 9664462864)) (node (lf 10403111059) (lf 12953559197) (lf 134706483716307) (lf 13087653934)) (node (lf 85837127663781805736280076) (lf 50033081278475) (lf 3383707) (lf 15704342606)) (node (lf 15772016811) (lf 16443416725) (lf 3457359) (lf 15772016811))) (node (node (lf 352267) (lf 100617260679318) (lf 16175145161) (lf 128653061865496)) (node (lf 30238650327059) (lf 581699) (lf 139104933028053) (lf 12214599734)) (node (lf 53328528793629) (lf 15906480331) (lf 3522847) (lf 16643981408)) (node (lf 1548429) (lf 66526963769369) (lf 3440993) (lf 1548429))) (node (node (lf 13758505101) (lf 105565532897432) (lf 68727060930637) (lf 133051376877596)) (node (lf 101715631349911) (lf 1679555) (lf 66528306077785) (lf 133053390143546)) (node (lf 106113677893777) (lf 62128917192781) (lf 3506479) (lf 138555109113976)) (node (lf 35737416622097) (lf 1810525) (lf 3342701) (lf 35737416622097))) (node (node (lf 936836693155217544) (lf 102816283967642) (lf 1657386792527921200) (lf 16241279006)) (node (lf 50029725442059) (lf 5973352521) (lf 139104664395965) (lf 737347)) (node (lf 100617059360903) (lf 1744981) (lf 3506497) (lf 100617059360903)) (node (lf 1466419) (lf 138553297830044) (lf 3375485) (lf 1466419)))) (node (node (node (lf 13355786375) (lf 3825655847) (lf 15235342503) (lf 136349106503696)) (node (lf 14161436819) (lf 1581121) (lf 134156727894226) (lf 11677769774)) (node (lf 8117288054694580748428) (lf 129206375243915) (lf 3277077) (lf 16912449614)) (node (lf 102816082649227) (lf 1777863) (lf 3293523) (lf 102816082649227))) (node (node (lf 13624254603) (lf 35737953558553) (lf 1630362445917470794) (lf 138548666662936)) (node (lf 10268893319) (lf 1630403) (lf 138555110105300) (lf 133053121708086)) (node (lf 35736342749201) (lf 15906611405) (lf 3260709) (lf 16241279077)) (node (lf 1433647) (lf 16711885001) (lf 3539297) (lf 1433647))) (node (node (lf 5301854225) (lf 1531963) (lf 16175177963) (lf 11677319198)) (node (lf 6789122479188201341064) (lf 1745101) (lf 136905641107641) (lf 13087801408)) (node (lf 105563922071696) (lf 132505178546321) (lf 3506487) (lf 105563922071696)) (node (lf 62126769446929) (lf 53332555816989) (lf 3457393) (lf 62126769446929))) (node (node (lf 7674638256168252833928) (lf 68723839311931) (lf 132506789224625) (lf 12214255651)) (node (lf 50031738740763) (lf 14564270279) (lf 139104060407996) (lf 1597541)) (node (lf 100067236438150) (lf 7852466261) (lf 3195205) (lf 100067236438150)) (node (lf 102816619585683) (lf 12986944727638820388896) (lf 3506557) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 133053122240658) (lf 1859683) (lf 9663922192)) (node (lf 3422740499) (lf 68723839311901) (lf 1085497268139327664) (lf 16107044899)) (node (lf 102814874558603) (lf 14027399305) (lf 3260675) (lf 16241942642)) (node (lf 58827831894059) (lf 16443416787) (lf 3211591) (lf 58827831894059))) (node (node (lf 9740205152083120300038) (lf 101717107957927) (lf 15168225446) (lf 100065759117336)) (node (lf 116558434312338) (lf 1441187618913386528) (lf 68727597867123) (lf 138550143057966)) (node (lf 2214846491) (lf 6241755211) (lf 3391773) (lf 16241279066)) (node (lf 1450155) (lf 1630359) (lf 3473755) (lf 1450155))) (node (node (lf 1207006482650996746) (lf 35737953443865) (lf 129758144512202) (lf 105563585773596)) (node (lf 1253401) (lf 696393) (lf 2039929) (lf 13087752250)) (node (lf 53328528777233) (lf 1712209) (lf 3309863) (lf 136355146301546)) (node (lf 96768768688294) (lf 1117012018828214424) (lf 3342697) (lf 96768768688294))) (node (node (lf 3154370567) (lf 1414162721943142426) (lf 16980517101) (lf 1597470)) (node (lf 7969822190145161560200) (lf 1646791) (lf 136904768684216) (lf 128655746220096)) (node (lf 811043) (lf 1728595) (lf 3506491) (lf 811043)) (node (lf 132504104607919) (lf 68725987057693) (lf 3342709) (lf 132504104607919)))) (node (node (node (lf 1597587) (lf 3825639445) (lf 827491) (lf 105562780467216)) (node (lf 5570453523) (lf 12685107357) (lf 7852679219) (lf 102266258800686)) (node (lf 51131384569883) (lf 1663051) (lf 3482023) (lf 737358)) (node (lf 10994736881380117200906) (lf 14564368533) (lf 3293515) (lf 10994736881380117200906))) (node (node (lf 109961364447366) (lf 101167352135846) (lf 62129453998121) (lf 10201186328)) (node (lf 17044108140551) (lf 106115490054304) (lf 139104933028083) (lf 13087719478)) (node (lf 18144022470681) (lf 7315628109) (lf 3408159) (lf 15704342624)) (node (lf 1548465) (lf 53332287332377) (lf 3318163) (lf 1548465))) (node (node (lf 13758472331) (lf 136902151184567) (lf 1941613) (lf 10469769244)) (node (lf 84628054252200188107210772) (lf 827477) (lf 8121032793) (lf 12483076154)) (node (lf 53330676293649) (lf 62128917192783) (lf 3326251) (lf 138554572243056)) (node (lf 11745444006) (lf 1558296054712647706) (lf 3506539) (lf 11745444006))) (node (node (lf 1187857) (lf 103366643826858) (lf 1974385) (lf 827422)) (node (lf 32437673631771) (lf 5973286983) (lf 1711436585662906428) (lf 138551351017536)) (node (lf 1315106070263562274) (lf 16309199059) (lf 3408193) (lf 1315106070263562274)) (node (lf 16174686353) (lf 138553297895628) (lf 3449251) (lf 16174686353)))) (node (node (node (lf 581639) (lf 7852171285) (lf 15638225095) (lf 128652524994576)) (node (lf 12013723795) (lf 16980123837) (lf 134706483716275) (lf 11677581358)) (node (lf 121506840682651) (lf 58829979607051) (lf 3326217) (lf 16107044942)) (node (lf 12550758539) (lf 9003002018649834406036) (lf 3539279) (lf 12550758539))) (node (node (lf 2885902347) (lf 1515577) (lf 16712016073) (lf 131951596797976)) (node (lf 10256632912558071889926) (lf 614467) (lf 138555110105330) (lf 12214640694)) (node (lf 18144022437905) (lf 13758980237) (lf 3178789) (lf 16912449632)) (node (lf 1941693) (lf 12691900403601361141784) (lf 3473761) (lf 1941693))) (node (node (lf 13758603405) (lf 136352328261814) (lf 13429788191944845590604) (lf 136349911810076)) (node (lf 119307817394325) (lf 1745091) (lf 13872496542763149099064) (lf 136351925076026)) (node (lf 106113677861009) (lf 62128917192777) (lf 3522863) (lf 106113677861009)) (node (lf 62126769446959) (lf 53332555817045) (lf 3285391) (lf 62126769446959))) (node (node (lf 936845489248239752) (lf 1548349) (lf 1657386792527724592) (lf 16643981342)) (node (lf 50031738724379) (lf 7047159881) (lf 139104597410012) (lf 1597530)) (node (lf 12282355879) (lf 5973385299) (lf 3522881) (lf 12282355879)) (node (lf 63225878437907) (lf 53332555800657) (lf 3391869) (lf 63225878437907)))) (node (node (node (lf 11208417415) (lf 3825655831) (lf 15571108038) (lf 138548129792016)) (node (lf 29138736029715) (lf 35738222010417) (lf 134156727894194) (lf 128654538260526)) (node (lf 8117414157133615939732) (lf 112163810721930) (lf 3277079) (lf 786522)) (node (lf 129205167055019) (lf 1777815) (lf 3342675) (lf 129205167055019))) (node (node (lf 11476885643) (lf 66524816023607) (lf 1630362445917470762) (lf 10469228572)) (node (lf 12282175639) (lf 1663171) (lf 991347) (lf 136351656640566)) (node (lf 53328528793617) (lf 14832738445) (lf 3309861) (lf 16643981413)) (node (lf 3288719403) (lf 14564270233) (lf 3162467) (lf 3288719403))) (node (node (lf 5301985297) (lf 33539064422427) (lf 139104127639757) (lf 12214255646)) (node (lf 7969714099905612644488) (lf 116561924391106) (lf 136904835801273) (lf 12885540928)) (node (lf 105563922038928) (lf 131955422757064) (lf 3522871) (lf 105563922038928)) (node (lf 12953460911) (lf 68725718605909) (lf 3482023) (lf 12953460911))) (node (node (lf 1204243) (lf 68723570860085) (lf 132506990739664) (lf 12482723875)) (node (lf 50031738707987) (lf 15638012103) (lf 3162371) (lf 15705071722)) (node (lf 3825541159) (lf 5973385237) (lf 3227973) (lf 3825541159)) (node (lf 133603213631667) (lf 1585320401323098144) (lf 3539325) (lf 133603213631667))))) (node (node (node (node (lf 1597575) (lf 133053390676114) (lf 13060808269526108487714) (lf 95667175669776)) (node (lf 5570224147) (lf 12953559227) (lf 1990771) (lf 16241279011)) (node (lf 85772310036618) (lf 15638143177) (lf 3293443) (lf 16643981379)) (node (lf 58827831861259) (lf 14295916693) (lf 3342663) (lf 58827831861259))) (node (node (lf 84122371432583) (lf 101717107957911) (lf 1908841) (lf 102264782405656)) (node (lf 116558702747794) (lf 1441187618644951072) (lf 68727597867093) (lf 102266795671606)) (node (lf 2080595991) (lf 7315497035) (lf 3490077) (lf 16643981402)) (node (lf 1548459) (lf 118761350283414) (lf 3490139) (lf 1548459))) (node (node (lf 86321394720907) (lf 66524816023593) (lf 129758144512170) (lf 10469531676)) (node (lf 31337759301653) (lf 827465) (lf 8121131113) (lf 12482887738)) (node (lf 53330676293661) (lf 53331750412365) (lf 3162411) (lf 138554169589866)) (node (lf 96768768688294) (lf 50033349713947) (lf 3359083) (lf 96768768688294))) (node (node (lf 5301854215) (lf 103916399648939) (lf 16175177933) (lf 639006)) (node (lf 1269787) (lf 1630343) (lf 2072701) (lf 131954281152576)) (node (lf 434217) (lf 63228026200147) (lf 3522875) (lf 434217)) (node (lf 132503030849681) (lf 105181121517887267174711324) (lf 3252619) (lf 132503030849681)))) (node (node (node (lf 106662426919046) (lf 7852204085) (lf 860261) (lf 9664315408)) (node (lf 10403094675) (lf 16980091067) (lf 7718330451) (lf 105564793733166)) (node (lf 85837127537679366701088780) (lf 50033081294923) (lf 3514795) (lf 786510)) (node (lf 12550791339) (lf 16443482325) (lf 3359055) (lf 12550791339))) (node (node (lf 106507) (lf 101167352135830) (lf 13282196222757233557544) (lf 10201284632)) (node (lf 30238650343447) (lf 106115489988768) (lf 136905641320661) (lf 12214452278)) (node (lf 18144022470673) (lf 14027432139) (lf 3473695) (lf 16107044960)) (node (lf 1450125) (lf 66526963769417) (lf 3375457) (lf 1450125))) (node (node (lf 10537279629) (lf 136901614297241) (lf 68727060930667) (lf 128653330300956)) (node (lf 84628054252200188107210760) (lf 11953940565911115726914) (lf 8121032761) (lf 128655343566906)) (node (lf 88521223381137) (lf 53331750412305) (lf 3359023) (lf 136355683172466)) (node (lf 1450033) (lf 1558296054712582170) (lf 3539307) (lf 1450033))) (node (node (lf 3288604689) (lf 103366643826842) (lf 62129722695729) (lf 15704342558)) (node (lf 50029859676187) (lf 7047028807) (lf 1711436585126035516) (lf 639043)) (node (lf 1368103) (lf 16309182611) (lf 3440961) (lf 1368103)) (node (lf 132504104607889) (lf 121510263619740) (lf 3187075) (lf 132504104607889)))) (node (node (node (lf 10134560903) (lf 1499191) (lf 15638225063) (lf 131951059927056)) (node (lf 12013756563) (lf 139101174472861) (lf 134706483585203) (lf 11677679662)) (node (lf 121508719763613) (lf 99739700883462732043010058) (lf 3244301) (lf 16241279054)) (node (lf 15772115115) (lf 1777875) (lf 3162451) (lf 15772115115))) (node (node (lf 10403029131) (lf 35737953558581) (lf 136905372803273) (lf 133051108442136)) (node (lf 100615582834835) (lf 680003) (lf 136355885498580) (lf 128655075131446)) (node (lf 35736342749209) (lf 14832771277) (lf 3195173) (lf 15704342629)) (node (lf 1941645) (lf 16711885013) (lf 3490145) (lf 1941645))) (node (node (lf 5301739527) (lf 136351858475160) (lf 13429788193594314358860) (lf 138548935098396)) (node (lf 101715631349897) (lf 1679561) (lf 136905641238745) (lf 138550948364346)) (node (lf 88521156264080) (lf 62128917192721) (lf 3162419) (lf 88521156264080)) (node (lf 62125695688721) (lf 53332555817037) (lf 3375473) (lf 62125695688721))) (node (node (lf 936845490254913676) (lf 35738222026805) (lf 1657386792259289136) (lf 16912449566)) (node (lf 50029859659795) (lf 99135754527527676485877768) (lf 139104597409980) (lf 786499)) (node (lf 11745419399) (lf 7852433491) (lf 3547567) (lf 11745419399)) (node (lf 92487031301390908245950482) (lf 53332287299617) (lf 3416479) (lf 92487031301390908245950482)))) (node (node (node (lf 13355901063) (lf 3691405351) (lf 15571108006) (lf 85772107743256)) (node (lf 10182981059645284720658) (lf 35738221944865) (lf 134156727763122) (lf 131953073193006)) (node (lf 8117414157133615939724) (lf 128656485138570) (lf 3424537) (lf 827482)) (node (lf 129204361715851) (lf 14564253847) (lf 3178841) (lf 129204361715851))) (node (node (lf 13624369291) (lf 66524279136281) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 12282159251) (lf 1728707) (lf 991287) (lf 138550679928886)) (node (lf 53330676293663) (lf 8707854109071898132620) (lf 3326245) (lf 16912449637)) (node (lf 3288719399) (lf 16711884953) (lf 3195235) (lf 3288719399))) (node (node (lf 3154370571) (lf 1414163272303001642) (lf 16980484331) (lf 12482723870)) (node (lf 7969822190145161576596) (lf 1630279) (lf 136905574121688) (lf 12885639232)) (node (lf 319523) (lf 114912656949392) (lf 3359035) (lf 319523)) (node (lf 11879702673) (lf 68725718605853) (lf 3506545) (lf 11879702673))) (node (node (lf 1543675923) (lf 68723570860061) (lf 132506990739632) (lf 12885426211)) (node (lf 50031738707979) (lf 13490512009) (lf 3187075) (lf 16107044931)) (node (lf 3825606697) (lf 7852433429) (lf 3260741) (lf 3825606697)) (node (lf 133602945163411) (lf 1585320401323032608) (lf 3383707) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3a22ac41108a9 0x18320ebc1d703b6 0x75e0eb860703aa 0xb723aac34d0685) (w 0x17fc29547578602 0x1d66094856b0a57 0x18d23adc5ff0ad5 0x1d763a5872f0766)) (q (w 0x15d23afc0fb0251 0x17b42f545758a22 0x1d86204841c8bd7 0x153a1dec3bd05b9) (w 0x4fc20047638bfe 0x1d9e29585ae8ecb 0x16bc2afc5ff0abd 0x16042d6853c8ed3))) (q (q (w 0x153a3b5c2cf02da 0x1db6153854f8eb6 0x175a3b7c235045d 0xcfc16e47718bfe) (w 0x14ce28885328ee7 0x9c23bac19d0399 0x75415347778306 0x1db63b681c28ef3)) (q (w 0x184a3bdc0a9045d 0x3a09dc13f0276 0x17bc2ab477d8402 0x155e0b681f70a6a) (w 0xb23bfc27b0541 0x78423f47818032 0x113422787230f07 0x1e1e0f081c88f0b)))) (q (q (q (w 0x6ac27b47898326 0x157c2b5478b834e 0x9ec151825f0f1b 0x116423e478f827e) (w 0x1e4e0ba841e8f23 0xefc27247958862 0x1e66256849e8f2f 0x1e6e2fa85f70b61)) (q (w 0x16e42db479d87fe 0xffc3d0c5730f3f 0x164a3d2c2a50f47 0x1d9c1ff45938bba) (w 0x17d42fb856c8f4f 0x1eae2ff85a08f53 0x143c2b247ad8b5e 0x1ec62fb85608f5f))) (q (q (w 0x3a3d7c7af0b4d 0x1eac2f947b38dea 0x1c2e385800e8f6b 0x3a3dbc6db001d) (w 0x175429d47b98df2 0x146e04f816d0a36 0x1eee15681ad0561 0xaba3dec1850cdd)) (q (w 0x1efe14a84fb0362 0x7121dec3b90779 0x1e8415247c182ea 0x1f160f982608f87) (w 0x1c643e3c4bf0d5d 0x1f2e356800e8f93 0x7222aac5110aa9 0x77415747cd8322))))) (q (q (q (q (w 0x8ca3e8c2950f9f 0x17dc2fa47d382ea 0x14c628785308fab 0x19aa3ebc3bf09c5) (w 0x1cca3d2c6610f4a 0x1f6635986e1047a 0x1f6e28785b707fd 0x19d23eec579059d)) (q (w 0x14fa3efc65d097e 0x732285c16d0a16 0x12b4271453f8336 0xaac0d2826c8fc3) (w 0xf413647e3850e 0x6740e247e584de 0x1fa60ce84488fcf 0x1fae35484bf0dd5))) (q (q (w 0x1acc3f6c4bf0e65 0x143c2db83ff0fdf 0x1fc6256849c8a1f 0x72a3f9c409088d) (w 0x1fde0f287f582ea 0x16bc3fcc5ff0b1d 0x1ff62fb85a28ff7 0x12023ffc4310e99)) (q (w 0x7ac157480188c6 0x20160ba84229007 0x195a403c1750399 0x1b4a404c27b04f2) (w 0x1a92405c65304f2 0x1092406c63f050a 0x3a407c2bb0582 0x1bc400748118d26)))) (q (q (q (w 0x1934077871c9027 0xfac14c8120902b 0x2dc0fd822e902f 0xc041838482816f) (w 0x206e28685da9033 0x2c01f84490815 0x1cd41ef871c903b 0x6d4224481f8c9a)) (q (w 0x17fc2e34821834e 0x9fc0c282629047 0x209e3b885c6904b 0x171a414c44d08fd) (w 0x20ae151875b8eb6 0xa8a416c1fb04dd 0x208c2f9482f8f52 0x20ce413843e9063))) (q (q (w 0xa8a41ac18f0391 0x1e3413048378ad6 0x17bc27e478d8546 0x5b400085351073) (w 0x13fc27e80009077 0x144c2e3843c89fb 0x144e3ea85d889ff 0x15862b085f70aa1)) (q (w 0x171e11d823d0c71 0x1766345823d0d1d 0x20c627688310881 0x17ca288c5110acd) (w 0xfc22545678abe 0x1dc42c7483d807a 0x176c28685708b1f 0x1dc62ee85ca8a1b)))))) (q (q (q (q (q (w 0x6c40e4483f8ac6 0x210e0d681c89083 0x211e27d8845834e 0x98a424c185087d) (w 0x17dc2e4483f907e 0x9d422684fa8b93 0x2136219847c9097 0x165a427c38f09f5)) (q (w 0x162a2cbc5790bde 0xb3c18b85790bde 0x162e14584f8862f 0x214634f81d30c2d) (w 0x2142429c1bb03aa 0x113c277485183ae 0x8fe11f86ea90ab 0xb7242bc44f08e9))) (q (q (w 0xf40e448598712 0x21760f9823290b7 0x137a42fc38305b9 0x128c26f48618972) (w 0x20e42bc4863884e 0xab241cc2cf0002 0x7f4119486584ae 0x21a60fe827290cf)) (q (w 0xff2435c38b09e9 0xb6c1f947c38f86 0x16e42ef43f187e2 0x7f40cb827287e7) (w 0x21be1c7849a90db 0x21c619b833d00e9 0xff2439c1e30391 0x128243ac1290ece)))) (q (q (q (w 0x17dc296487783fa 0xc3c189883890f3 0x21ee0da84f4861f 0x10ea43ec2850545) (w 0xbfc016487f889e 0x10c4241401b8036 0x22060a882ac85ff 0xf3c3af88790b45)) (q (w 0x3bc1e745a381f6 0x6c423e48798622 0x1692442c4831107 0x172e2e585dd8bba) (w 0x221e18884410792 0x22260bb8191001d 0x206423f846705b9 0x1d9e3b384009117))) (q (q (w 0xf3a446c0ed0251 0x1eb41fe488f87b2 0x16da449c3cd1123 0x76423943f387e6) (w 0x22560fe849c8b6f 0x12ea2dbc42b0b6d 0x116c21c489788be 0x226244dc4af1133)) (q (w 0x12741c0822509c6 0x226616e889b0936 0x3ec2ed85dd07a1 0x21b41a6868d08e2) (w 0x1a5c1b2865b0d32 0x176c44b849a8bb7 0xb6421984350d3e 0x1094213817b1132))))) (q (q (q (q (w 0x11342048693083a 0x176409582a28bb7 0xa2408d82750d1e 0x1a3431f886d04e2) (w 0x168444780fb01de 0x17cc2fb85ff0ada 0x1a941ec84e90bea 0x12c41c9838f0d46)) (q (w 0x1a6416e84a3095e 0xe84172865b0936 0x113434a86970bb6 0xc3418d803b007e) (w 0x1024349844b088e 0x10043fd83428b43 0x176e1db83a68bb3 0x11c22eec7670251))) (q (q (w 0x6642d045f5869a 0x17fe1d983fc8b43 0xff23b3c34d0d3d 0x6ac22547fb8b62) (w 0x1a2a44cc40910db 0x1a8c00781ff097e 0x110c24d84a1095e 0x110e2d088990d26)) (q (w 0xb3a2d0c2910c7d 0x8420f45838b06 0x102424d889b083a 0x1ea427744438886) (w 0x9ec0a582a31133 0x22761a283fe9137 0xffa44fc1a10ef9 0x15d443e47698ed2)))) (q (q (q (w 0x15dc2ae48a18b76 0x228e13f82608abb 0x229623883f307f1 0x1d54453c58f08e1) (w 0xea427248a9869a 0x1dc30348ab884e 0x1be037812b039e 0xb72456c34d08e9)) (q (w 0x110e349844308c2 0x15e2457c7ad07fd 0x15e616785bd0bde 0xb722dec87b09f1) (w 0x110c349846106da 0x15f62be82ce8887 0x21ee238851309d1 0x1072458c4cd0992))) (q (q (w 0x109c23848b38872 0x22de21884de916b 0x99245cc4ad09e9 0x9c03948bb81f6) (w 0x22fe07d83ce917b 0x126a2c0c581059d 0x168434648c18976 0xb3a2d0c0fb01de)) (q (w 0x16e42d345978b2e 0x230e05183948b4f 0xc72450c8a107f9 0x231622384450082) (w 0xf4c1ec84f50d49 0xb7c05483a6918f 0x104349831c9193 0x102422287f305b6))))))) (q (q (q (q (q (q (w 0x159c27648cb8886 0x1a34347827b04be 0x13640d281970556 0x23360f984a30306) (w 0x8400781ff02f5 0xf64466841d083e 0x126c27d86a51182 0x1fcc2508041034e)) (q (w 0xb7434b83310d32 0x102422286931196 0x10c423e48cb8886 0x233e11d82a6919b) (w 0x29a468c24d09c5 0xafc1b840a78122 0xc7615e831c86e3 0x214218fc2bd063d))) (q (q (w 0x5840c548518536 0xb8e15982e28317 0x63218cc2b50631 0x103c217418d82c2) (w 0x12ae20984aa885f 0x7da0fcc16303f1 0x104422b41f782c6 0xdae15b836a88af)) (q (w 0x5c20c4c1610311 0x594203415f82be 0x101e02a881682e3 0xc3a2abc1630aad) (w 0x141c00042b5856a 0x141e2848000861f 0x2280c5010001 0x141400045038a06)))) (q (q (q (w 0x141629a816c8003 0x5b2284c53702d9 0x14ec0b645358a72 0x5b629e816c8a6f) (w 0xb3a29cc57b059d 0x162417b42cf8afe 0x130e2f484c285ef 0x147a292c5f70a49)) (q (w 0x17b417b451f8bda 0x149e2dc852685ef 0x14a2290c5770a41 0x17bc2a045298aee) (w 0x14f62f785468a77 0x14022a0c5f10b7d 0x17c428445018be2 0x14e62f885388a13))) (q (q (w 0x14d2281c5e70a05 0x179c2be45358bce 0x62ea80008a8f 0xb3a29bc5d50a6d) (w 0x16b42c642cf8baa 0x15ee2d6859a8aef 0x1602187c5ad061d 0x15a428a457d8b5a)) (q (w 0x15362b4854c8a2b 0x5c2283c5690a0d 0x3a0b8c40d0572 0x199400745698582) (w 0x1606382800e8aff 0x3a2c4c701001d 0xf440e458d8dfa 0x16b60bc82028b37))))) (q (q (q (q (w 0x228a2dcc7fd0b21 0x89c10145bf81ea 0x179e19d84808bab 0x17a6137803d020d) (w 0x17b613981a704dd 0x97421f45ef8132 0x17c6187855884bb 0x12822fbc38310dd)) (q (w 0x13e2380c49d070a 0x1ed41e74817836a 0x9fc1ef80f509de 0x21be25788b6903b) (w 0xa8a451c293055d 0xf7c43c48d38492 0x235e202843a91ab 0x226415248d99046))) (q (q (w 0x236e25d849e9133 0x23760b885070b85 0x167246fc27509dd 0xd9424f48e18a0e) (w 0x13ea472c1f311c7 0x96411748e788d2 0x23ae07d865a91d3 0x1dba476c4311109)) (q (w 0x73c44c476f83e6 0x10c423e8483089a 0x23be2e4843a9133 0xad2478c2e71021) (w 0xb7c1a148f386d2 0x23de2ba82a291eb 0x164247cc4bd0d45 0x163c1a148ef91de)))) (q (q (q (w 0xe4c08e458f88e2 0x168407784f90c7e 0x113423848fb81ce 0x1dea47fc4f511fb) (w 0x73c23b490183e6 0x241614382ae9207 0x113c238490783d6 0x16fe28885be9213)) (q (w 0x138a485c4b30b79 0x11da486c2350946 0xf32487c2a70a1a 0x2202488c0ef07be) (w 0x205c46348818496 0xb74258891387a6 0x5447049158d26 0xf3c0c3808b06d6))) (q (q (w 0x11041a1868d0792 0x1a7420281fd0622 0xdb4465849b093e 0x1eac41184bf0d16) (w 0x24541fc85af0ff2 0x1a4c16e83730962 0x1a8435186790d22 0x17720c3c69f069a)) (q (w 0x23261a685d91192 0x188c14b824b0559 0x238609f81390d1e 0x13ec24985a11191) (w 0x101421d844d09ea 0xb7c2d788b31046 0x196c47085d90802 0x1a2c188869f069a)))))) (q (q (q (q (q (w 0xf4c1ed863f097e 0xdaa464c6970d46 0x161c2ce82e3058a 0x54018808b0a0e) (w 0x24563aa83c9079e 0xfe42d787f90f56 0x19e434883111192 0x1a5c34f834d0d42)) (q (w 0x22cc18d88f09193 0x232c204836f088a 0x1a84464869d0886 0x61e34a8697030e) (w 0xf3c464c5a10cb5 0x13ec14c863e91e3 0x10ea48bc3d307b6 0x113446b445788ae))) (q (q (w 0x246614c84fa91af 0xf6c31f83d308c6 0x52c12488f69237 0x10ec34786230b9e) (w 0x9d414b84050146 0x13e424d8395089a 0xb74258836d118e 0xf4c1ed863f1236)) (q (w 0x6b424043958d26 0x16bc3d588f091ef 0xd1447b48f187f2 0x21e432d48f191e2) (w 0xd3c1fd85af0f56 0x7b43478607028e 0xfac240863f03d6 0x118c47884fb066e)))) (q (q (q (w 0x23c427b43fb8622 0x165e2cb836a923b 0xfe40458349068e 0x169c3cf83c9079e) (w 0x2474226843b0b9a 0x12c41b6849b080a 0xe541fd82dd06e6 0x1a4434d86930622)) (q (w 0x23c427d43958d42 0x1024222830d0662 0x232c1b682dd122e 0x1a4c1ca869d0886) (w 0xf221cac6a10d46 0xe540c343fb8622 0x61e35286970d2a 0x1d541cac01505c5))) (q (q (w 0x24763cf83f891e3 0x1a8c34c84bd030d 0x542838586830f 0x23c41b48031123f) (w 0x24861e483cf0eaa 0x248e1f483eb05b9 0x1a3c14b892589f6 0x1a4c099813f0c7e)) (q (w 0x23ec1f4863e924f 0x7b430348fb90f2 0x24a61a2834f0902 0x249431f492b87fe) (w 0x168634980ef0b42 0xf22496c3cf0cb6 0xb7c3d583a706ca 0x11c42c780bd0bae))))) (q (q (q (q (w 0xc4425f84cd0d16 0x188c22684430d3a 0xf22497c34d0766 0x10241b28445061a) (w 0xc4449649319196 0x196a499c9310d3a 0x16c41ff8927924e 0x24bc49989358ffa)) (q (w 0xf3a497c697069a 0x10ec2e685a711f6 0xdb424d84050cb6 0x1a7416e83110962) (w 0x1a4c226844308c6 0x16c4493892a91f7 0x1a7c47d89330ffa 0x1a8c34b8695125e))) (q (q (w 0x23ee35288f90d42 0x23c2493c1ad09f5 0x1a7418884cd114e 0x245c1d7844d0886) (w 0x16141fa86a10d3e 0x1a4434d83d70a72 0x230a48bc3af0756 0xd0a461c4b106da)) (q (w 0x246c16e492b872a 0x18fc48b88c3125f 0x1a8447d83d307b6 0x61c1d9862311f2) (w 0x1a5435186990d26 0x141a0c3c6a50d2e 0x5447dc5870116 0xf241e78937806a)))) (q (q (q (w 0xc4421f88f10eaa 0x110c452869d0852 0xd3433c8691089a 0x1eac3fc89331273) (w 0x12f435085af1046 0x1a641d4834d07f2 0x24ee35286a30d3e 0x1704478817111dd)) (q (w 0x23be29c857d0b0a 0x1e7c20088e10cb5 0x23bc21484710bbe 0x1a7418884bf0d16) (w 0x1a4434d844d0886 0x1a7c1a686a50d46 0xc442ec48f18d42 0x23e44788918927b))) (q (q (w 0xf5c1ea83db0c7e 0x1a5434c893b07a6 0x21aa478c3a90d4a 0x1eac496486b8712) (w 0x24fe1fc893b8b5e 0x232c34e83111252 0x1a8423283a9072e 0x1a9434a869911f2)) (q (w 0x250634b818711e2 0x52c124882b0875 0xef424d8623080a 0x9d414b868f0d26) (w 0xc44258838109f2 0x110c231869d05ba 0x1a543518693089a 0x20ae35286a10d2e)))))))) (q (q (q (q (q (q (q (w 0x23e4415886b125d 0x25041e983db0c7e 0x1a64349818711e2 0xe520c3c6a50d2e) (w 0xfd429c83430b0a 0x52c1514395875e 0x23c63ea84e89057 0x1024497c3a11165)) (q (w 0x1a7425e86a11196 0x10cc20e49418d46 0x7bc157494385ca 0x251e172841c928b) (w 0x4ac09988e10c7d 0x1e7c1ff865b11c3 0x133434584710bbe 0x25261a6844d097e))) (q (q (w 0x61c499812b115d 0x252e47c86a10d4a 0xc4434e84091189 0xffc2d787ab0792) (w 0xe9c1b2865b11c2 0x2f44a582d705ca 0x1a944a484bf0d16 0x23e435083a90d26)) (q (w 0xd3435183b30c46 0xb5c46249498d3e 0x1a742048941129b 0x2524458844d089e) (w 0x23e435086a30d26 0x250a4a0c69f069a 0x22c1b549498812 0xbf417c847c929f)))) (q (q (q (w 0x1204181847e92a3 0x25564a4844292a7 0x5c41b5857b0b81 0x223c1e4843b0116) (w 0x13a42f987ab1046 0x255e23286a48af7 0x255434e83110af6 0x10924acc6a1089a)) (q (w 0xdbc40882e702f2 0x111446288cb0636 0x256e34984091292 0x73c0f782a70d1d) (w 0x1204303857512bb 0xd141fb834f0b52 0x1a84352894b1266 0x2504264895909a2))) (q (q (w 0x24ce47c86a30756 0x252e447894f0791 0xd3c240895d0c0d 0x164c495834507ee) (w 0x252c2d485a50aea 0x14e416785850b32 0x1a4434d857b08a2 0xa641f742cf8622)) (q (w 0xe9c24984f509ee 0xb5c16c89511286 0x1a7416786a51266 0x1a2c05e895912b6) (w 0xea425f84d10992 0x23e435083ab075e 0x250435183b30c46 0xfde0e782a68757))))) (q (q (q (q (w 0xf3c3aa89371255 0x1a74188843f0792 0xba417284270ec2 0x1a442268939114a) (w 0x24c22c9c34d0cf2 0x24ce3498409129a 0x24cc34e83111229 0x1fe43d588230b26)) (q (w 0x1a441a683f90b5e 0x23e435086a30cf2 0x7bc24145938756 0x13a423186a4922b) (w 0x1a4c1b9837705ba 0x25544ad4933889a 0x5404588dc926f 0xf3c1e4843b0062))) (q (q (w 0x1fe43d588230686 0x237618883f90b5e 0x21dc475c8eb0d19 0x17cc411843b080a) (w 0x22c1b285971266 0x1a4434d83cf0792 0x13a2499c44d0d42 0x17040c3857d094e)) (q (w 0x10ec1fe81710256 0x1eac3b885b10be6 0x1a6c49985a50ffa 0x24dc34e86a30d22) (w 0x2212499c44d0d42 0xd241a389330866 0x1a4422688dd068a 0x1a7418883ab0cf2)))) (q (q (q (w 0x1a8c25f868b126e 0x23e435085930d3e 0xdac162892a91bb 0x428085990b0a) (w 0xf2401880150116 0x1fe43d58343079e 0x24a4162c3f90b5e 0x24dc34e831111ba)) (q (w 0x164c34f84bf0d16 0x1a8c33c86910756 0x11121d5c8f90d42 0xc4434e85938812) (w 0x1a4434d8395061a 0x1a7246ec3d507ae 0xe54494c31108be 0x113423885d70ff2))) (q (q (w 0x1a6c1fa83d90d4a 0x24ce1ea83d70d22 0x245e1ec89170d49 0xd941e888c909f5) (w 0xc4448b82e5074e 0x1ff42eb847108aa 0x24cc46e85910ff2 0xf6435283d30d3e)) (q (w 0x174435083f50752 0x1a4434d83af0a8e 0x115a1fac3d507ae 0xc441ca85910b92) (w 0xfd423689370d3a 0x13340b8868b017a 0x188c2e885c1097e 0xebc1d985470afa)))))) (q (q (q (q (q (w 0x1a8435186910d36 0xf541ec83d711f2 0xdb424d43958756 0xf644ab43af8962) (w 0x18fc1e989190756 0xeac1ec86a507b6 0x1d842eb88b487eb 0x23bc495869d0ff2)) (q (w 0x14e42c2834d0d42 0xb9449486910d36 0x61a22bc44d05d2 0x177c3cf84010256) (w 0xc44477842908e2 0x113422b84430d3a 0x23e435086910d36 0xf6435283d507ae))) (q (q (w 0xd3435183950756 0x18fc48c83f50d3e 0xf4c1ec83db0d4a 0x54c15741878756) (w 0x151c2d583e6872b 0xf9e28585c48757 0x13b41fac79b07f9 0x115e3d083fc8853)) (q (w 0x61c34b45398546 0x16ae4368592830f 0xbf420f45c18812 0xa2c13842fd884a) (w 0x164c19888c48ba3 0x81413945df8812 0x1e9e3d3812884e7 0x1e4618083070f21)))) (q (q (q (w 0x68445ac10504e1 0x17ba46ec8111193 0x65c13845ef8136 0x61e0c3869891df) (w 0x179247cc1fd0459 0x18441d45e58a16 0xa040ec80ab015a 0x14cc15182a70252)) (q (w 0x73c41449178aea 0x21b643684449053 0x13b411a84a309c1 0x16c42ba87d50546) (w 0x22641a283ff0b76 0x93415548998862 0x24ce0d980769253 0x5ea49bc1ef0901))) (q (q (w 0x118c27a49398042 0x107c49c841c89eb 0x250610382329273 0xd7a4a5c3a909c5) (w 0x253623f847d03da 0xb724a7c43705b9 0x251a4a8c3bb076e 0xf0416e4947886a)) (q (w 0x94415849558786 0x25661c7886092af 0x1d5a4adc431116e 0x21823abc389066e) (w 0x21824aec2d9086e 0x6b423f495f886a 0x258622c843109f6 0x258e22f882109f5))))) (q (q (q (q (w 0x1a3a4b2c25109c9 0x254c0e782a703d6 0x9ec1514967846a 0x25ae13d82a492d3) (w 0x23fe21384d711fd 0x25b622f828f09f5 0x81613880970409 0xc0c430496f84da)) (q (w 0x109c20e497185b2 0x2046416881092e7 0x2fc416c1fb0465 0xb6c22d894c92eb) (w 0x61c218895d10c2 0x25de20c83a692bb 0x13942718231070a 0x11c24bcc24f017a))) (q (q (w 0x16d440d84e910c6 0x176a431c5b10faa 0x4a41e680a906ca 0x2fc13a88dc8bb7) (w 0x122c1d384ed0182 0x2376260868b06ca 0x3ec346828d11dd 0x176c07380ef0c7e)) (q (w 0x65c0dc45db882a 0x214434681cf009e 0x9d413d880d054e 0x8d412684ed0d1e) (w 0x176c26f84e50946 0xb722edc65b0d4a 0x1a4c46285db12be 0x1a322edc697030e)))) (q (q (q (w 0x3ec16f863f11ba 0xf241e7875501de 0x16bc3d587f907b2 0xe9a406c5b10faa) (w 0x4a41e680a906ca 0x3ec0cb868c90a3 0x1124222841510a2 0xb6c430880d061a)) (q (w 0x1f54431844d0bb6 0x16c42ba85330f56 0xf641ff85bb0b5e 0x1a7c1a684c10d16) (w 0x1a9434b865b030e 0x12e427145db8d42 0x4e4311824f12f2 0x2574260868b0bb6))) (q (q (w 0x61c35086990cb6 0x203622f89188bb7 0x5341ff87a112cd 0xd6c0f586070d1e) (w 0x13941a28337129a 0x10c423f847d07a6 0x61c34c845912c2 0xf6c406863e91bb)) (q (w 0x245c31f48ef87a6 0x1a4c16e85a107d6 0x13ec33c86910d36 0x245e2ba82a304ea) (w 0xb9449083c710a1 0x245c347495d85d2 0x13942598235049a 0x147420a80b509be))))))) (q (q (q (q (q (q (w 0x19c1868001088a 0x4a442883cf00c2 0x1a441b4895d0b42 0x1fe42dd85330cf2) (w 0xffc22f85af0f56 0x1a5c477865b11c2 0xd3435084c10d16 0x176c46e869f0d32)) (q (w 0x65c22440b5830e 0x3ec186868d0a3b 0x117c05a83cd0792 0x23841ff85af0f56) (w 0x23bc260868b0cb6 0x1a5c46e869f069a 0x2d62ed86990d42 0x175c244882310fd))) (q (q (w 0xd34227847110f6 0x61c21384310d3e 0xf6434e83110d42 0xd143ed44898d2e) (w 0x6c427484830bf6 0xffa2edc44d08d6 0xd3422787db90c6 0x52c2ed894d0d3e)) (q (w 0x93c12686230d1e 0x1a2c16c82db0946 0x130443084df09ca 0xf6434e86a1030e) (w 0x1a6435284890d2e 0x9c447545db816a 0x123c0c183d101ce 0x1eac411843b087e)))) (q (q (q (w 0xc4422684710bae 0x1a7c1a686a10d3a 0xf6c31f829909f6 0x123e218842707a6) (w 0xbb43fc87ab1241 0x22a423888a50bae 0x24b2176c34d0622 0x24b22c8c5910ffa)) (q (w 0x123c176844d126a 0x10c421a869f069a 0x1a8433c8691084e 0x1a5c05a869d0622) (w 0xbb60c385db0d32 0x11f420e834511e9 0x251c47382dc891f 0x18fc26f84b30532))) (q (q (w 0x102c34b83d307b6 0x176c34c8693016a 0x123a428c2ed030e 0x12cc16e84690b22) (w 0xffa247c69309be 0x123c34f834d1276 0x188c34784690296 0x251c127824d05ba)) (q (w 0x139425984c10d16 0x1a4c20586a109be 0x1a5c05a869d0622 0xbb40c385db0d32) (w 0xd9c47940b590a2 0x49c14e80ce85db 0xaac32d868f024a 0x122c17884ed04ea))))) (q (q (q (q (w 0x223c1e483431242 0x16ec29086790d22 0x1f542d787ab0ff2 0xf641a683f90b62) (w 0x105c11840cf839e 0xc341ce8445024f 0x113440d8477019e 0xd341fc88a50b6a)) (q (w 0x137424484310d3e 0x1a5c1ec83a9084e 0xefc31184c10d16 0x33e05a81870d42) (w 0x181c178c1ed0905 0xd141a6834f0d3e 0x9d446488108913 0x122c31f868d09da))) (q (q (w 0x5e407780fb01ce 0x196c44783c90816 0x1a4c1cd841d0846 0x1eac35084c10d16) (w 0xfe42d887d50b5e 0xbda247c3a907b2 0x14d401182e1085a 0x62c2a485030a8e)) (q (w 0xf1c276826504fa 0x122c1b383690922 0xc4433c86910d36 0x9ec3e140238626) (w 0x9c422688de85c3 0x113428e42f78892 0x122c01184e90d1a 0x8e188869d061a)))) (q (q (q (w 0x3ec346819705ed 0xd6417842f781ce 0x16c01186070d3e 0x1a7432d82f7079a) (w 0x1f54247830d0622 0x16c42d985110f56 0x12241fc85bb0b5e 0xefc1908623019e)) (q (w 0x1a5c34983d912a2 0x61c05a83a90d42 0xf4c19d893e8047 0x10042da881b11fe) (w 0xea4218869f069a 0x33e1dd869312a2 0xff4178c7ad079d 0x102c22e85a111de))) (q (q (w 0x196c47080cf083a 0x1a941d486970736 0x130434586990046 0x1a841dd869312a2) (w 0x49a067c0b5030e 0x1d5c03a412789ba 0x1e044b181a50352 0x16c30381270846)) (q (w 0x11241cd839d0cb6 0xc4434e845d088a 0xeec1df80cf061a 0x1a4c260868b12a2) (w 0x1a9405a86970d42 0x8e0c386990046 0x1ff41a685b107f1 0x110c21889310d3e)))))) (q (q (q (q (q (w 0xc1c1d483d9016b 0xe6446540cf8d2e 0x33c093c76105f6 0xffa067c1870046) (w 0x206c2d8847700de 0x16943fe8335065e 0x110c498834d118a 0x10c421a869f0b82)) (q (w 0x1a941ec86930812 0x1be0118187084e 0x9b217bc82f09d9 0x1a34189c1fd032e) (w 0x52c17b827504f6 0x934127868f0c46 0x102449c4367846a 0x137c27284a306ce))) (q (q (w 0x8c0c383d900de 0x1a6434b86a5019e 0x110c46380b480df 0x12b409383a9060e) (w 0x110c2ef88b8816b 0x2d426f8693086a 0x1d8205ac4ad0d32 0x137a067c2fb060e)) (q (w 0x2d434b4127886a 0x1be0c3802300de 0x1a4416284310ecd 0x113c45240b58cf2) (w 0x10c434f4367869a 0x61c21383670733 0xf1e1ec83a90d3a 0x19e434884890589)))) (q (q (q (w 0x1212162c023090e 0xc44162442d83da 0xf641d484438d3a 0x9ec44c43c7878e) (w 0x1bc1e386a4890b 0x244c05a43c78d32 0xa8c3d08400816b 0xa5c1a6868f0296)) (q (w 0x13e431f869f04ea 0x8d41e983db1236 0x188c05a84e1058a 0x121c3498951077e) (w 0x12b41d4869d0622 0x1bc1e38023030e 0x49432d40b58d32 0xffc2eb87ab079e))) (q (q (w 0xd34227886308e2 0x61c1cc83d90622 0xf22092c4270d3a 0x17cc2bd87ab06ea) (w 0x113c43184e907f2 0xb161ec8311069a 0xf1e35283d90885 0xeb42bd844d059d)) (q (w 0xc4401184870762 0x20a421d42cf87b2 0x16bc2ba8823054e 0xd1444244438b76) (w 0x196c09f844307fe 0x94449c868f080a 0xf1c1678623049e 0x139411a83d90622))))) (q (q (q (q (w 0x137c25182c50d3e 0x121c34e86a5024a 0x24b2092c1870046 0x16d43d5881b11fa) (w 0x1a3a162c34d0b5e 0xa6431f8295028e 0x175c46c85f6859f 0x113419d847105ba)) (q (w 0xffc16784f909ee 0x1a4c1a68435058a 0x12b426f84270622 0x1a741cc81870046) (w 0x8c09284ad09be 0x4942568913030e 0x1a640c38023016a 0x2bc094402380de))) (q (q (w 0x2d62bc817080df 0x22e2092c79f0b99 0x9ba0c3c4ad102e 0x8c34b42c583fa) (w 0xb3e1a689088047 0x13da1ccc04f00e1 0xa1c15543c788ca 0x139412789388887)) (q (w 0x123e48582dc8913 0x142a28ec2d907dd 0x178c255453583b2 0x14cc3af45478afa) (w 0x12ae2f284aa8a93 0x84e109837b0a8d 0x15e627784e906a6 0x15ee1b684af0935)))) (q (q (q (w 0x84e277821309d1 0x11643c8886b05b9 0x1646198885e8afb 0x1002011c0230d29) (w 0x176e23885a187e6 0x22ca2f1c38106e1 0x11da2f2c41d060e 0x1df4137460787e6)) (q (w 0x18fe3d782628c47 0x168a33cc1f30459 0x74061468d815e 0x1a660d884f68d27) (w 0x10e234dc38b0971 0x3d41e6469d860e 0x1a9620488b28d3f 0xb823b3c1770395))) (q (q (w 0x20c28d42e187b2 0x5fc064837d041a 0xa8c1528111079a 0x16bc2ba85290f56) (w 0x2282064c2790b76 0xf943e1451b87ca 0x92435e4791850a 0xf643d1896a8f5f)) (q (w 0x13f428c809e9023 0x14662868856813f 0x14e240bc06b0d5d 0x13b2414c3b30492) (w 0x83e14182a3041e 0x20be07b80f9061d 0xf2e1ff87ad0795 0x90613b82410545))))))))) (q (q (q (q (q (q (q (q (w 0x5b2400c3591001 0xf6c449485183a2 0x21ae202897290bf 0xe061c583810935) (w 0x722450c05b0d5d 0x67413848a583ce 0x3ec17883f89153 0x72c0d281cc918b)) (q (w 0x232609582ae918f 0xf22465c3d307f9 0xc7246cc3fd0f5a 0x237622584470666) (w 0x9ba46fc1e91145 0x23c09148e18402 0x6c427d408f823e 0x134c27448eb835a))) (q (q (w 0x9c404b826c89a7 0x46c0d9811c91df 0x23d607a882491e7 0x8ec3ec83bf0c61) (w 0x5160a2863c8fb3 0x9fc412856710a9 0x20964ac84de8acf 0x72241fc83f0881)) (q (w 0xcbc1af48fd8356 0x242610184a091ff 0x25aa139c19b04e5 0x8c228cc1db0a32) (w 0x5ec212490b82ea 0x1f663ec86b29227 0xb722b0c56104bd 0xfcc201491785ca)))) (q (q (q (w 0xcec1f7440390ae 0x248627c84f71237 0x233a496c3e50acd 0x153c0e148cf83aa) (w 0xae4206883a8a9f 0x10360f584428573 0x13b2498c05d0c25 0x5bc33c4935921a)) (q (w 0x155428881c304be 0x24ee218841e8cf3 0x225242ec16f10b9 0xa3c27b4895895a) (w 0x126c04d820308be 0x112a49fc4ad093a 0x197a4a6c4470666 0x2566363860b00b6))) (q (q (w 0x257602e806b0c09 0x257e33380590c1d 0x258e03a896192ba 0x176a1a8c35108ed) (w 0x1ac33545db869a 0x198409e860c92cf 0x3b432449738dc2 0x25f6363897b8cce)) (q (w 0x111a4bfc3e507f9 0x4ec4b9498188b6 0xc724c1c12b00f6 0x111c0da8271007e) (w 0x80c0cb894d0896 0x261624e849b0136 0x1b724c3c9610045 0x11c4239834d03aa))))) (q (q (q (q (w 0x262e0a3863c9313 0x263622381b504e1 0x1b744c7c06b0cc1 0x624187854a9323) (w 0x18640f186e89327 0x13dc1c784b6932b 0x127438084ba932f 0x266e42282709333)) (q (w 0x25b24cec22504a9 0x25b6147845f132e 0x12da4cbc28f12dd 0x6ac27d44b7909e) (w 0x267e22f8446909f 0x63c4cd49a18326 0x12d625b84b49337 0x12de1a783570e29))) (q (q (w 0x268e1ec83db0cad 0x269632a83b30c3d 0x269e39383b30c5d 0x5c23b9c3630ee5) (w 0xd0a4d4c50b0b86 0x77c30a49ab8622 0x5ce0b98232935b 0x268c32583e50e51)) (q (w 0x26c625684f6935f 0x23724d9c45109d1 0x128c47149b5833a 0x207e4d7881e91c7) (w 0xd724d7c44f0cdd 0x11e619c830308f2 0xf6c33b89190c79 0xcdc1f7491987b2)))) (q (q (q (w 0x20d24dbc38f1246 0x210c13649b98362 0x26ee0c989809087 0xd861b082d706c5) (w 0x7121b1c2db06bd 0xffa4dec1ab0362 0x73c46449bf869a 0x270614582aa9193)) (q (w 0x196a4e1c4651099 0x254c4e2c1e112c2 0x270e23289c306b6 0x26de27b89b709f5) (w 0x20c10c84910aad 0x444130817f041a 0x14a428888930546 0x1e942dd80c90aea))) (q (q (w 0x19641ed80f507fe 0x198433581470cda 0x326218847e8107 0x197c31e80830cd1) (w 0x9d41478299052a 0x11943328345136e 0x83623288f68107 0x20c24081ed1389)) (q (w 0x71a041c9c308ca 0x130432e47a5882e 0xf3a4e1c67311ef 0xd6c16e49c58622) (w 0x137626e869c938f 0x15640af816703ed 0x4c044830f0a8a 0x157c0e1825f04c6)))))) (q (q (q (q (q (w 0x614150856b0ec6 0x157c018826282cf 0xa840b3856b03ef 0x6140fb4167830a) (w 0x15160c2843c83ef 0x18f22acc3d90cd1 0x20740db81b50242 0x1f7a34ec677089a)) (q (w 0xb9c2bf49c983fe 0x15fa4e4c0411392 0x12844e5c2e706de 0x272620480411392) (w 0x197c4dc81fd1271 0x111c4c084390d3a 0x253416e87010bee 0x126c1c984090cca))) (q (q (w 0xc7401f836d075e 0x253417282dd0cd2 0x1024332830d1392 0x27360d585929393) (w 0x16ae20489c90b55 0x70c4b081cf00e9 0x840ff857e9393 0x1652010c41f1272)) (q (w 0x4843aa863d0b7e 0x15fc04b80910cd6 0x16560f9866705be 0x1400f82310405) (w 0x8420c84d90b2a 0x69c0cb81930cbe 0xcd433488cd0ce2 0xc3419783310666)))) (q (q (q (w 0x199416e894d139a 0x102425085ab095e 0x7e33b89cb05ca 0x102400f89cb0935) (w 0x117c3c587f2803f 0xe8424d4021895a 0x89427243318812 0xb7417d843505fa)) (q (w 0x6644a68331095e 0x16ac010801f0cca 0x26e449c43318812 0x111c4a682dd086a) (w 0x19942578203113e 0x7c00480030812 0x261419885ab0042 0x245a198c4090662))) (q (q (w 0xcc43808665129a 0x8400f81990812 0x16b42bf401f8b56 0x16a2198c09b0043) (w 0x641e489c90aaa 0xdbc335857f1232 0xb742c8832f0cd2 0x127438084bb086a)) (q (w 0x5bc33283650662 0x164c18681990306 0x64c32d81a90356 0x102421284e7032e) (w 0x244a198c01f0ec2 0x1094010800503fe 0xcce1e984fa8043 0x842c8c36f0941))))) (q (q (q (q (w 0x10240cb81990326 0x5e43ef4593803e 0x19dc25685930afe 0x8424e84a10662) (w 0x10940cc8193032e 0x267c198c01f0812 0x26e410145938812 0x258c32d459582ea)) (q (w 0xc2c25d849d0b2a 0x109421c82d90606 0x6dc0d8801f0ec2 0x102419884470b26) (w 0xb7425789848b57 0x253400f8761086a 0x16b633284090662 0x197c010803f0d39))) (q (q (w 0xe1c33485ad03fa 0x17dc380849b0b2a 0x16ac21a82dd095e 0x7c21287610cca) (w 0x112c186894d088e 0x26042c984090662 0x2602010c4090662 0x1a921c3c4090662)) (q (w 0xb72225c2d9095e 0x117c22588c1086a 0x1d84332809b0936 0xcc44a68447003e) (w 0x861c380210812 0x1c0416e8435112d 0x111c4a68021093a 0x102400f87610662)))) (q (q (q (w 0xfc084401f8cca 0xcc618184388043 0xe1e24b809b040d 0x784225c8fd08fd) (w 0x77414a82aa8b27 0x16ae42282aa8b2b 0x8c41168095040d 0x16b60c981c8840f)) (q (w 0x1f7a2dfc19f0391 0x7c339465b8862 0x1ba352c4bd0d3b 0x534335406f825a) (w 0x182209dc13b0c0a 0xd34200414d9142 0x102e160840a912f 0x5ca09dc13b12e5))) (q (q (w 0xee446141738182 0x1f6614d87d89143 0x165a15cc1650571 0x104c2a34597856e) (w 0x230e0b089928a8f 0x25e23c8c1470f21 0x10418e4917876e 0x2282020c445088e)) (q (w 0x2413943e987d2 0x20a60a5882884e7 0xaaa450c28505ed 0x1e7c1fe491984ae) (w 0x1c6c1a7861c92e7 0x2616188881c92f3 0x10e249ec34d1279 0xaba4c9c41f05fa))))))) (q (q (q (q (q (q (w 0x13c03b49c9908a 0xf9e1f3842e9397 0x11024e6c31107a1 0x63c3c349cf8622) (w 0x274e049810693a3 0x9ba4eac30b0059 0x2f411740938126 0x17bc0ca810693af)) (q (w 0x26624ecc26f04da 0x172c22049db83fa 0x7f44ec849e8b97 0x277623284fa93b3) (w 0x110a4efc1ab04d9 0xe1425c49e183ba 0x9c401f810693c7 0x1fa435b49e591de))) (q (q (w 0x141a3f4c44d089e 0x141a4f3c0eb01d2 0x144c42b49e9815a 0xa34138451390aa) (w 0x27b60fe826c93d7 0x7f447c801d045d 0xffc1f9885693df 0x7360c781cc93e3)) (q (w 0x25b225ac4b509ed 0x25b6143819713da 0x201a4f9c27504d9 0xb9c21149f58336) (w 0xc0c18084e493ef 0x27ee0fe84b893f3 0x8ba4fec1b10969 0x238c27649ff817e)))) (q (q (q (w 0x7c33748e3879a 0x138434d84e49403 0x5ec0f5844a9407 0x108c114801d04a6) (w 0x10c41ce83a509ca 0x17be2f7849e8897 0x192a502c18f11dd 0x10c42704a0781da)) (q (w 0xa540f582aa9413 0x283625684e09417 0x283e38783110e39 0x168a503c0fb140d) (w 0xa2c1364a118622 0x285614584f69427 0x11fa50bc4311271 0x13dc26c8a1983d6))) (q (q (w 0x282e23282951416 0x286e3a784c10d79 0x286c25e84bf0d75 0x3d407d863c9437) (w 0x1abc2608716943b 0x288602d870c943f 0x184a511c0ef0c85 0xa82512c1350272)) (q (w 0x65c4cf42a18a9e 0x267e035870e8a9f 0x712498c9310e1d 0x259c3874a27835a) (w 0x28ae0ea82a49453 0x28b611d81370545 0x13b41fe84a31295 0x214c0eb86e6945f))))) (q (q (q (q (w 0x214e004820283af 0x2302518c1e3055d 0x28ce16082bf05aa 0xaba51ac1fd093d) (w 0x18fc1e74a3783d2 0x28e60ba89bc8c7f 0x12fc13b824302cd 0x6c403b4243897a)) (q (w 0x15d44154a3b836e 0x28fe124882a947b 0x632520c2830a15 0x60c21f40338066) (w 0xce01981c2831b 0x290e1f183e10b05 0x81a2b0c5610385 0x12a44d44207890e))) (q (q (w 0x4c0af44a5894a 0xbd420040138386 0xfe20afc35508e2 0xd3418b44d389a6) (w 0xc5e1ec83e307c2 0xc5a1f0c19b1085 0x1e7c42a885702be 0x15c42b987d51036)) (q (w 0xc5e22782a50ada 0x4a1f1c30d117d 0x161a29dc5050a76 0x11bc21e49a98a6a) (w 0x29161ec83fe88df 0xb8e283858705c5 0x17ec523c4d112e5 0x14e2524c4ed05ee)))) (q (q (q (w 0x14e652484cb0992 0xd42524c1cf0391 0x60c52441db83b6 0x21ce0c1887286a3) (w 0x238e3ea87fd11c5 0x26fa525c1511145 0xdfc2a34a4d8b5e 0x444276832905e6)) (q (w 0xf941fe84ef07fe 0x151e0ee8a4a8653 0xb721abc3571489 0xd641ad895510de) (w 0x19c27e4a4585fe 0x20e617988389497 0xbc1bf807f0022 0xff41ff84ed0656))) (q (q (w 0x17cc08981110252 0x157c29385310f3e 0x3b41f282610aca 0x78c1ca437f84fe) (w 0x3ec1ec87a6872b 0x29463d182a6949f 0x119427d89531245 0xffc226833294a7)) (q (w 0x15cc40d879f08ea 0x88413043338ae2 0xf6c34f4a558abe 0x2966076826094af) (w 0x98252dc4ad09f1 0x144452ec2a30432 0x297e4df85bb0aea 0x97a15cc42b0571)))))) (q (q (q (q (q (w 0x1d8c2af81c3043e 0x86410d8560843f 0x9ec10f856b0efe 0x206419d82dc8433) (w 0xcf403b421b8902 0x10ae1ec84ec843f 0x24fa2b0c46305b9 0x25cc2e6477f8812)) (q (w 0x26e04d8202927f 0x25ce032805f061d 0x238a10dc3890435 0x3ec3e283d901f6) (w 0x15ac2b6855f14c3 0x299618888be94c7 0x299e0d281b10891 0x113c0fb8317087d))) (q (q (w 0xa942b58823030a 0x253a0fbc27b03aa 0xc5e240848308ce 0xc5c4a7c359138d) (w 0x271e054875e862f 0x982534c45b0191 0x14ac2af875f1202 0x240607d82a50ad6)) (q (w 0x201a535c1e10fe9 0xd6c4264a6d8326 0x10cc1ad848294df 0x134446584fa94e3) (w 0x15ac2a282a7089a 0x154c3b185c90f3e 0x150c0b880130aa2 0x61428585090b86)))) (q (q (q (w 0x11940644013890e 0x150e53789248a13 0x93c21a83c309c9 0x154e2e484408787) (w 0x1fd2424c3111091 0x17c40fc48cb83ce 0x1d4c1ec872683f3 0x22d60cd88b48be3)) (q (w 0x1c6a537c1df1069 0x6ac1384a7380d6 0x1d253bc1b514eb 0x16c3874a79868a) (w 0x129c017809e94f7 0xbdc08981110952 0x21f42b68525050a 0x14b43ea8a2e805f))) (q (q (w 0x8a04fc52b0b5e 0x73c0b781bf0396 0x58c04481f8837f 0x58e48580228113) (w 0x7220fcc4091299 0x8dc42844a783be 0x29f61428648945f 0x8a53fc06b0045)) (q (w 0x18f24cdc06b1336 0x10c435c4a8187ca 0x6d40d680c89507 0x2a1e4c88022950b) (w 0x185a53dca7b0cd5 0x2a2625b860f069a 0x1c5c545c05b0c31 0x21d60778874951b))))) (q (q (q (q (w 0x1c5a547c05b0e2d 0x1ac38c4a9180d6 0x45c08a826e9527 0x2a5e1c789fa952b) (w 0x1c5240bc8170cb9 0x1ebc3124a9980d6 0x8fc31447af8b8e 0x8d41fb423f8b8e)) (q (w 0x171e035862c87ef 0x1c6c54dc06b0ced 0x296c48d89b0953b 0x213e427826c9237) (w 0x1f9254fc19504e1 0xa3c4ef4aa1851e 0x21d61ed887493bf 0xfba551c2850a71))) (q (q (w 0x27b425881a510e2 0x277c4ec80d709f6 0x6ac10240d7851e 0x21c61478a74840b) (w 0x1de253ac28f13b9 0xcce0ea834d0666 0x22b2552c06b0ce1 0x22ac20048ad83aa)) (q (w 0x15cc40d879f08ee 0x7541a682a50ae2 0x7f443884b49157 0xfcc4df44b584de) (w 0x17d2553c8ad10e3 0x26421f9c9bf07e6 0x206c23b8aa983aa 0x2a941a689bf0b6a)))) (q (q (q (w 0xd3430389be9557 0x27c10e81288c0f 0x1b74324828505ee 0x2ab638d86670d5e) (w 0x1842557c415074d 0x2ab2558c61d07b2 0x1c34333864901de 0x2ace0ea8606955b)) (q (w 0x2aaa55ac393014d 0x8c0958aad0862 0x138c2518797084e 0x207c514814f077e) (w 0x2aae4c3814f0046 0xca22acc5590ced 0x1e7c2438111042a 0x15cc50f85250faa))) (q (q (w 0xa1443e82f70ada 0x1b74377864901de 0x1314386871b0cce 0x223c1a083fe842b) (w 0x15ac2b987ab0f3e 0x19dc334863d10fa 0x1d32194c99100d6 0xca21a0c651050a)) (q (w 0xd241ff452581ce 0x167c1bd879f076a 0x21f427e82f70ae6 0x18f407882850a36) (w 0x19dc32c86630cd2 0x266c03480630652 0xed63d087788653 0x1314194459f937e)))))))) (q (q (q (q (q (q (q (w 0x4ac01182150a4a 0x28a4011881f1322 0x2aac11a8987029e 0x294210ac023018a) (w 0xca60118a8903ae 0x19bc1a681d50a25 0x19cc44c801f0ce2 0x197431e82850982)) (q (w 0x2cc01745258cee 0x15ac295812900ca 0x192411e80ef10fa 0x1b7438c86ef0d02) (w 0x1c3438d86670d5e 0x19d4551863c805f 0x1fac035899b8cee 0x53c3f7881f005e))) (q (q (w 0x4ac062821512c2 0x8144ef402f8046 0x109c26f84ad042b 0x2aba555c44d08e6) (w 0x246c52d85f706da 0x34c14784ad09be 0xefc0a78a1f0fc2 0xf4c10a84fa9237)) (q (w 0x1e5c3f084271566 0x8561df8333046a 0xd66240835907dd 0xf1c23281ed0966) (w 0x8544c84aad94ea 0x246c1478aad154a 0x856514814f0256 0x119453a838f06b1)))) (q (q (q (w 0x1f7a1acc1ed078e 0x1ac3ef491b94fe 0x246e48d87c8955b 0x8c0178987042a) (w 0x245c1b88976805f 0x2f43cb81fd0462 0x93c05b89d7077e 0x2a8c38d4215805e)) (q (w 0x1c3c38c8aaf8c92 0x266c3354ab7903e 0x266e40f8ab700d6 0x1c5c0fe80d713ad) (w 0x35e0a78719097a 0xa3c19983591549 0xcce0fe89d7046a 0x19d419984bd0ce5))) (q (q (w 0x266c06b8a7f0cd6 0xbc10a80230256 0x8c4c88987029e 0x35e035865e805f) (w 0x20c33842158d8e 0x1b1a4cdc1d50667 0x35c0114ab980d6 0x7cc3bd888c81af)) (q (w 0x291438b477b813e 0x277614c89dc9577 0x98a55ec05b0c25 0x15cc2b282a5037a) (w 0x1fc1958838837b 0x1d7c1ff83fd06fa 0x14c43cf81110226 0x9e41ed81bd0a4e))))) (q (q (q (q (w 0x1c44386897b0c92 0x1ac02f86ef0d02 0x12fc32a407f80ca 0x1fc55c41138c82) (w 0x53c01780230256 0xcae011899f130e 0x19742928a5f0665 0x18f41ed8279143a)) (q (w 0x10c433843338cd2 0xccc12788ab0f2e 0xcce31e82790cce 0x7cc1308a470ac9) (w 0x1ef21bec23513ae 0x15ac2af82630d4a 0x19d43ef837d0546 0x287413c83db0666))) (q (q (w 0x19a44c3814f0c7a 0x4ac195866b0cbe 0x8c4c8802f0046 0xcae21884e4805f) (w 0xcce16082bb0839 0x1c21bec1ed1395 0x6540d2800f004e 0xa34027827111c2)) (q (w 0x4140ca89ea8a4f 0x20e61478a9e8f7b 0x41a455c04f023d 0x2a824bdc003000a) (w 0x1de41a049cb83fa 0x140844a478546 0x28c16e4a5f8006 0x12cc1e182dc953f)))) (q (q (q (w 0xf0e127895509c6 0x239e14c83eb11cd 0x22f440943c38786 0x149c3d38105068a) (w 0xb74417807d00a2 0x10d4257806512e6 0x1e5c271816d12c2 0x4fc11a8239043a)) (q (w 0x1bc438886810dde 0x1c5c386871b07b2 0x1461df86af0982 0x113c38981970fe5) (w 0x1bbc1a98213089a 0x1f617987170e22 0xd1403e837d0e29 0x1f543cf83fd07fe))) (q (q (w 0xa9c4b0856d0ae6 0xa0c32484c100a2 0x8c38d83d9050a 0x146357870d027e) (w 0x6c411a80770651 0x137c1e981b708f2 0x296c4d887e1116e 0x1442608717095a)) (q (w 0xefc09f802f04ea 0x1f438a40518d5e 0xf6444c87c307fe 0x15cc3cf856d0faa) (w 0x2aac4d8407d854a 0x12b445b828f0e2a 0x1c5c40d807d0e36 0x14415284c10ae2)))))) (q (q (q (q (q (w 0x1abc38683bf027e 0x1bc42608aba80a3 0x7540e987150c1e 0x8c3578051039e) (w 0x1f63de881280a3 0x2dc2718019156a 0x8c411780e301be 0xbc02880bd049e)) (q (w 0x146011806b077e 0x2a4a05bc3e905b9 0x1db2028c02300a2 0x275c0c1816f046a) (w 0x1c5c0fe89ed10ce 0x2f409f8275097a 0xa3c1468ab681c7 0xa840c189ed0473))) (q (q (w 0x219c4eb816f046a 0x131425e871703fa 0x12f438b42a1817a 0x4fc07182a08653) (w 0xa86529835881c7 0xa844098103156d 0x8e4378826f0fca 0x1c5c0fe886702f2)) (q (w 0x183c05e84c5097a 0x73c0ea81d30e2a 0x4fc25f86af01c6 0x29c42b0854281c7) (w 0xa861ec85388473 0x8c028806b01c5 0x38e035870c80a3 0xe1c4bb437d8046)))) (q (q (q (w 0x1e5c4eb84e30462 0x11e451d4527849e 0x1c5c25689b109be 0x9d413d871b0982) (w 0x28bc15145438d5e 0x2cc2b58973054a 0x6f4298875f14aa 0xefc2a180fb027e)) (q (w 0x1c4438c89610d5e 0x8c36386ef0d02 0x1ec42b58a5c8167 0x2ca2a1c52d0a56) (w 0xbc028837d00d6 0xa644d840b38046 0xefc293437d88be 0x2cc5498527817a))) (q (q (w 0x1f1a059c0510046 0xfa411c456180d6 0x15862b080228473 0x177a3b6cab90045) (w 0x1c4c406882f88be 0x85c1238013117b 0x1c5c37887110d02 0x21741324013897a)) (q (w 0x117c3f942478386 0x91c0c181850e26 0xa9c2b587630abe 0x9d425e87170026) (w 0x1c6c07d807f04ee 0x4e09f80bd04f6 0x1c5425e82390e2d 0x258400981cf03aa))))) (q (q (q (q (w 0x4fc378807f0e36 0x9ec01180e304ea 0x2cc2b0876d00d6 0x1c5a009c02300a2) (w 0x8d425e8167117a 0x1a0437782171202 0x29c405b42398de2 0x75438a88010e2e)) (q (w 0x1c6c4b08239039e 0x4fc15086f100fe 0x4c3b6806b097a 0x2cc2b0802301c6) (w 0x116c0dc401380a2 0x275a028c04f032e 0x93c48b84e313f6 0xc74224407f877e))) (q (q (w 0x239c0cb80b388be 0x8e6507872c816f 0x4e0118013133d 0x22c28185230201) (w 0x113c1a6887a8117 0x109c32d84a30ce2 0xefc333879709c6 0x196c16786708203)) (q (w 0x124c2444247884e 0xb9c1d3824709be 0x18f408181050afe 0x15d440d82a7028e) (w 0x39c44785a90b4a 0x19cc33386690622 0xa861df865d0982 0x19c422788331159)))) (q (q (q (w 0x29dc0c181a50192 0x91c211448984e2 0xe942d2817b1036 0x39c150888f0176) (w 0xc4408082350912 0x19dc3ef86670cd2 0x262a080c65f0ab2 0x19c421a8aa71246)) (q (w 0xf1c26f844d07a6 0xefc25689b114b6 0x40426087df0ce6 0x197433386650cde) (w 0xa86260869c8203 0xbb61e782ed0799 0x40632e82a10201 0x70c20285530aa1))) (q (q (w 0x60c4cc83c782de 0x19cc4f681fd10ce 0x197c03f8675097a 0x199c3348311017a) (w 0x275c1e18ab48913 0xefc12784e301be 0xf3a1e1c0bd0cca 0x70c1e985510ffa)) (q (w 0x277c0b780e709f6 0x7f4433818304de 0x19d425e867313da 0x19bc18884890786) (w 0x2f433386690cbe 0x148e35286748913 0xf0c291455380fe 0x197c08084890aa6))))))) (q (q (q (q (q (q (w 0x40601780130046 0x11fc0d5820504d9 0x8144378316840b 0x73c3ef865b077e) (w 0x18140ea86710cca 0x105c23f420583a6 0x7f443381ab1332 0x20c25e867313da)) (q (w 0x2f4041807f0cea 0x75432f8671040a 0x4c0118101039e 0x1c4c22787148203) (w 0xf0e3d089be840b 0x8f6357823d0e31 0x1492244c9bf0e95 0x18f40a383db051e))) (q (q (w 0x199c33487df051a 0x40400980230cbe 0x51c146863c8a47 0x19dc2ac86750a72) (w 0x4c147827500fe 0x4c32f85230202 0x28ec014892480ff 0x1922080c04f00e6)) (q (w 0x1bfc3b54523828e 0x1c82292c6850e72 0x111a2a9c74707b2 0x26c24e4561834e) (w 0x209c23b409b8936 0x1014213834d0882 0x22dc04d84df0ce2 0x181234ec4ad1336)))) (q (q (q (w 0x7540e98671148a 0x1a7433b8219039e 0x19bc33981850622 0x1f7c15084c1077e) (w 0x199c332825b0cba 0x3f415c42198cd2 0x175c132844108ee 0x15443b187b10b92)) (q (w 0x8c40f9816f0386 0xae60c280bd13ae 0xe9c03884930d31 0xcc417c8029083a) (w 0x40402783bd05ba 0x9e431e83e911ce 0xae411a816704ea 0xd34031895d00d2))) (q (q (w 0x266c12180830ce2 0x85c33186590cca 0x1a943378311017a 0x12f433986670cd2) (w 0x13b2031c2190cea 0x1dc42f98441094a 0x20c2034c5630abe 0x155c4cc84a9080a)) (q (w 0x744034825f03e6 0x1a613d8185042e 0x132c33c85fd09d9 0x3f40348167046a) (w 0x19dc2ac827b0c7e 0x19cc0c2831100c6 0x19d435284bd0cde 0x19a410c82170a4e))))) (q (q (q (q (w 0x1964331866d0cce 0xbc011807f04b6 0x125427b402f8026 0xbc335406384da) (w 0x2532009ca870026 0x4cc322402f913e 0x1fe0c288ba80d3 0x21d2080c44f10f5)) (q (w 0xf6c43c41678266 0x6142e588be83a3 0x3e418a83d08433 0x97e3da84e88487) (w 0x19ba15cc15512c1 0x1ac33742f9938a 0xfa603586688663 0x184a254c06b1385))) (q (q (w 0xcc438944cb94f6 0x149e1f4870c8663 0x4a2a8c36f074d 0x7a44b04563852a) (w 0x4c2b182af0b97 0x12fc35845638046 0xae42b146798e4e 0x180a2b1c0230026)) (q (w 0x1c52301c133027a 0x7bc4c34699954a 0x23d4393469d92ae 0x1b543a287530caa) (w 0xe8c1cb80de8ed7 0x1dac43c87c68edb 0x14443d585270662 0xffc3b5c5bb0b5e)))) (q (q (q (w 0x207c3ef81130266 0xa4c0da8481068a 0x4c34e81eb055e 0x4c15c85630046) (w 0x6b44ab469d8046 0x1e5e0098251055a 0x1b1a3d0c933055d 0x172c45140d781ae)) (q (w 0x44c3b587de8f8f 0xffc1a287a08ed7 0x1f7c08981330ed6 0x1dac1ff8a8903d2) (w 0x207c3ef81130266 0x8c00987970f8e 0x4c15c85630d3a 0x12fc3a945638046))) (q (q (w 0x172c482469d8d7e 0x158e2b180230026 0x19da3b5c5e110ad 0x158a3cbc66f048e) (w 0x158e01180130572 0x1e8635989570fd9 0xae43d081e91261 0x158e2b180230026)) (q (w 0x51630181450c09 0x158c12581550f75 0x158e01189610026 0x2232301c7bb0025) (w 0xa8432e47a18266 0x8c15c86028543 0x287a301c0130573 0x260420487df00d6)))))) (q (q (q (w 0x7bc1578251034e 0x180c011896102aa 0xd72301c0130ac6 0x1dc038832f0052) (w 0x55415788210366 0x261c00986030ac6 0x180e55e866a8ac7 0x1eee35384bf0da9)) (q (w 0x4c01185cb0ac5 0x4be097864c8ac7 0x4c2b1824b0571 0xae61438a368027) (w 0x1dea158c1e90561 0x1944368837f04fe 0x1d3434287390dfe 0x18d40a586e68ac7))) (q (q (w 0x4fc09c86288b97 0x4fc0a586208ef7 0x1ae425f874a8f8f 0x20060a98a368fdb) (w 0x4f409c81e90c01 0x20ce0f481569063 0xa54494885d855a 0x2174155488f849a)) (q (w 0xde4022810e913f 0x145c2cc836b0592 0x16402f85030002 0xff444985bb0a52) (w 0x8b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(9,1425561),(13,13355909257),(15,16309379102),(16,111612913737874),(17,1425454),(23,601709891823448838970495361158),(25,91284894117785883143168038),(32,129758144512204),(34,85313788947364616665468881311182413869590548358250502),(40,72846451448275597360603281),(49,76473524271219437389439146),(52,7084252339176946802719),(55,10551785325185745502233),(62,842259451780055118),(63,94904624852840169098043423),(65,16980516894),(68,282270278373146871828672757766),(69,1683603422718953213516427619811334),(71,8117414157133615882380),(73,846779546229465235),(77,1099011914909302966),(79,710652844971044110869247524896),(83,116560246309013),(89,1139539912032600202),(90,34458075653734221088358466),(91,1139539910891643018),(100,136905372827824),(103,133606435135689),(107,12483674170),(113,6040182815),(128,37783212016547851070570576),(137,136351656935452),(146,2974049),(147,136905573990601),(151,702614320642777105),(157,12886081569),(162,85771571437601),(166,100065222246431),(175,111234162421339913628229664),(177,101167351906350),(179,3579078226246335963158),(182,1819509228529057826),(184,23757471843),(185,100617260753031),(195,139104933011676),(196,1342104577880973322),(197,1342130966160039946),(198,1630397080600928330),(222,129357461045743320324898842),(223,401447),(230,12550791334),(232,104576031436796394391986205),(235,8855301942176215605295),(237,13577312602188029632529),(251,20771479611373918284407259527203119136),(252,133606435037354),(258,1080992561818869838),(259,837770698042949747),(262,139104395854013),(263,114859759342597481028821024),(265,517249969341432039186687935647780430217282),(266,12482723887),(268,264948790484262715057731133471),(269,8892326058356624605360),(271,8154397742013869195409),(284,15704260683),(286,1116992768381034553),(287,1116998270905163831),(288,11806208973589042167833),(289,12765628834200420605963),(291,911194295558210286089262456862),(302,109411771653769707727052827),(303,1562817797959811164),(313,8929066404873044705419),(336,15772074014),(344,106115221422225),(346,2028466290842674116885172300431366),(348,106115422748817),(354,1094478076094898330),(359,111225787599529900205940815),(368,309514329630174497402702397472),(369,21763284487978060213207046),(374,57491443542417847953778846112267059206),(376,1589821252104175642),(379,37783211921949166198521888),(380,104580716887273118481235994),(382,15168250022),(383,136905372598448),(391,14942159955973048975366),(393,1094503914685292727),(395,9187564032778806100113),(396,12175328513094859710474),(398,13691871370),(399,15705137290),(404,16241336398),(405,136905372663992),(408,15704342575),(409,1900739),(416,9298239962829606625341),(424,11744452651),(427,106390084321065885076029457),(428,9335137972173873053841),(432,16107839632),(433,117112015749264),(435,309519165923820841466545766479),(437,1522279351851835410),(440,133055135768722),(446,1139547611231772829),(447,20771215915279992755492794126762762269),(448,133605831155925),(451,134704335896755),(458,869298093920854161),(460,792721505884709000),(469,2515266406971510306941989988876316),(471,139104530219221),(474,13023910258534722691104),(478,119310703411353),(481,11843318655411913613344),(483,68612701957576669935296554),(485,240188176272891670371462545434),(496,102816284008587),(497,12766061180315008196639),(499,36271648855093902892662818),(500,6040444975),(504,16913244316),(505,34156139369260889183739936),(506,1715924790516842528),(507,1441253597462929440),(509,12765628834750780817487),(513,2535581007247682056356713288040480),(515,1139523416203935892),(517,16242262243),(518,132504104689848),(532,37783211944482009621430304),(533,14020088509750865256508),(534,1085497268139327633),(535,1621361843598065704),(545,106115422945456),(549,136905372139671),(554,1639378441399517260),(555,1445708812874612768),(567,109411956121227489735745578),(572,15906709713),(578,616566981956874076480680189984),(580,871584749912701461206173081632),(583,9335174018564219273410),(594,37783396501999138048901154),(595,11745443985),(596,133053121421359),(597,297140974715023048830643142690),(602,9335169497371264868506),(603,131947905556497),(609,222109402808374),(613,1179744),(617,7708187196958688130282974519984208),(622,131957033476281),(634,1139544862318362829),(638,14351864145614343323654),(639,1860046026913366058),(640,14499438098204019736582),(642,1747451634491129890),(643,15089733908562725388294),(644,139104932995248),(645,1842027226665910306),(646,3023169),(647,15828423408012115968032),(648,3547451),(649,37783101309053563100954672),(650,3350793),(652,309519165923712737481087778833),(653,37782510927659966457446429),(654,121509726724252),(655,3449113),(656,3547417),(657,702614873418768417),(658,72539681625894416395173928),(659,737327),(660,3547421),(661,3383583),(664,3514655),(665,3547423),(666,123616834470152191827386402),(667,1805998429646946338),(668,37783396411922745173442592),(669,6125535304633078786466832821059618),(670,3186987),(671,102816082608267),(672,3219811),(673,86742825904327642453377050),(674,13355929156955920621615),(675,106114617417881),(676,15975290227836303171606),(678,3350827),(679,139103993348283),(680,1094493469995614355),(681,1135035756072149085),(682,3547439),(683,34458075451054643992657938),(684,138544975421470),(686,3547447),(687,3383611),(688,129758144512189),(689,2810232856132924627894113990431679523796025375),(691,309519165923766777377276010522),(692,124804368777350),(698,3547457),(699,3318091),(700,34712057846538332384453968760861426198826306830402),(701,136905506963669),(702,9335137998014409965762),(703,80273610948638),(704,1089951383434608754),(705,15052993570294320398402),(708,1080944184179867760),(709,1139544860908855483),(710,1053922586415644778),(711,34156139369251542462447686),(712,133605830836371),(713,16175136943),(714,139101174431919),(715,34458075586179676921987090),(717,1090000867430719627),(719,279803768724178326555694850080),(720,1661881594719895584),(721,27808651491856696322809878),(723,3514715),(725,106115221553327),(726,15772025007),(731,13577348635934797078569),(732,2842959),(734,16980541660),(735,129204428857483),(736,16309379274),(739,83566038081560),(740,3416427),(741,8855301930079440609313),(744,1139516821147566234),(746,837771247530205330),(748,29319698112943136233275424),(749,34156139369260888915304480),(750,29319698112917294823981078),(751,1094504467595501762),(753,133055471313042),(754,1117024664151597254),(755,1085489020191482032),(756,6936818042713121456274),(757,3449209),(758,12550815898),(759,1099011912291991699),(760,1135043453593067613),(762,13577312604388730871887),(763,133605831188693),(767,12987052816778924392473),(769,9664462927),(771,34155991763780352463994912),(785,73449401725068866288173190),(799,27808651491857247890653210),(813,132506789003294),(828,16644489306),(838,227808473021290068920909422617),(841,819746951604134034),(844,16107044911),(845,138554908754137),(846,138555109589116),(847,12765561280206010277917),(850,15771574302),(896,133605831123122),(901,1134987379708313724),(938,12322934001327489499206),(939,121510599205058),(940,1445673074652561430),(941,2974017),(942,1117024659184681049),(943,10551947470165694996502),(944,133606435258566),(945,3383599),(946,12986944725439260139551),(947,11812593799),(948,1418687215110324256),(949,15938549891768062181424),(950,950360687183601812),(951,100615380738099),(952,3481963),(953,4868362679073686009366039065919628),(954,129205167055014),(955,103366643630123),(956,11806425149669892284448),(957,864774697848676383),(958,8965991420966902775942),(959,1139547611231772854),(960,109962371203209),(961,132506990739631),(962,8560077448862814265434),(963,16174669994),(964,16175161519),(965,16980541611),(966,19647258443769736931311642),(967,309514328670813196232205615135),(968,4612122915974116933661),(969,127558516924591),(970,1121528813534503087),(971,911200039874801269235077734430),(972,1139547611231568050),(973,3121505),(974,1715924790516776992),(975,3514721),(976,10551974491763392094230),(977,1445708812874547232),(978,1049463519559671978),(979,29319845686869884500394006),(980,3121473),(981,3383643),(982,2892123),(983,1116992773347090489),(984,3416379),(985,80273610948698),(986,3121499),(987,864771402066083904),(988,80273610948704),(989,136351925583930),(990,12550643851),(991,139102986444960),(992,100617126535338),(993,29319845722916825407553568),(994,1414228693312036890),(995,83569393803297),(996,16644489294),(997,819735405792378934),(998,11812593803),(999,106115489980576),(1000,139101174358176),(1001,100617260753046),(1002,3416445),(1003,136905573728409),(1004,977381181140508729),(1005,5050854819189338533401534304747552),(1006,14315123807345938333762),(1007,16644489246),(1008,1139547611231617208),(1009,106115422945458),(1010,103366643826827),(1011,1058448728581857446),(1012,500184299868763656465291255862),(1013,136352328237120),(1014,136355549462640),(1015,16644489312),(1016,1139547611231699122),(1017,133606502391978),(1018,12282364079),(1019,132504104657071),(1020,3383631),(1021,1873550777474809888),(1022,3416411),(1023,1135044010932404336),(1024,106115489833105),(1025,132504104698016),(1026,127556637876399),(1027,12282355882),(1028,1134992872366907451),(1029,8929061886975671803965),(1030,139103993299101),(1031,1597606),(1032,309514329630138468605683433504),(1033,80273610948686),(1034,85768349671451),(1035,12214255663),(1036,132505715417264),(1037,3481969),(1038,4612172457219889520669),(1039,16912711773),(1040,15772238013),(1041,3383659),(1042,9298280542513307295960),(1043,3023211),(1044,4464548965583463874585),(1045,11806353092076122865689),(1046,842273746773524627),(1047,1139544312159903938),(1048,7121240433155325042719),(1049,869292045667369112),(1050,12550799535),(1051,1855518784631537696),(1052,139100771532939),(1053,247607957051741242705001398278),(1054,129207784136843),(1055,32342381569829139229523994),(1056,15906234538),(1057,102816284008618),(1058,1548463),(1059,139104060407983),(1060,109411771653779054783848495),(1061,139102985756733),(1062,132506990543049),(1063,1139531664621789362),(1064,122105197422654854925770786),(1065,102266796662923),(1066,14020088508102268911676),(1067,13577366650333239574576),(1068,995414828352340162),(1069,96768768565387),(1070,7121289990348781879448),(1071,29319808829438021958082586),(1072,9298280542513307254996),(1073,874060931337305936670510252112),(1074,9150454358654328242328),(1075,1094477526070509718),(1076,1094477526070542490),(1077,13288415331),(1078,15772434634),(1079,1121529914053034197),(1080,13614206086488030568480),(1081,106114617319467),(1082,29319808829410534100279318),(1083,1094498968359362743),(1084,104576031414278396255133725),(1085,37783212016548400826384464),(1086,11806479192865420607517),(1087,13356005721448725102666),(1088,869298094457725081),(1089,132506722107569),(1090,16175136976),(1091,32342381650910976496230442),(1092,873794546454290578),(1093,8892375597952794116272),(1094,10551803340134145040406),(1095,9335174003719402651800),(1096,1562802403186245664),(1097,29319845736440270149648410),(1098,9335174031210079281335),(1099,12987016787981637378080),(1100,616566981956874076480680198176),(1101,309517654397557380915957006361),(1102,1585381974309830688),(1103,869298094524825752),(1104,37783211921949165929889821),(1106,132502896590993),(1107,1508768004824694864),(1108,1058449279075868826),(1109,8117414157133615939729),(1111,1562802403186180128),(1112,37783396483989137116569680),(1113,1117024664151457990),(1114,846779546028187787),(1115,136905574195416),(1116,1139547611231781084),(1119,12765561280205473407007),(1120,9298276039463033012434),(1121,19949416053143155257720838),(1122,240188176272918691969226989599),(1123,1433766),(1124,106115488948257),(1125,132503433502865),(1126,136905372827856),(1127,96718234826095207838384153),(1128,1121530462130938039),(1129,11806461178467179560985),(1130,104576695564619044209549341),(1131,1630433372470599754),(1132,29319845736440270149992480),(1133,9298276039462093471922),(1134,129207784259722),(1135,106113610784913),(1136,1094478076094660755),(1137,1032515441575152628765896966170),(1138,134156726722611),(1139,16980222109),(1140,9150449852305653301398),(1141,16980345009),(1142,16712081616),(1143,103366643761299),(1144,1878069771875745884),(1145,990879889489084564),(1147,12214755358),(1148,1094477526137757862),(1149,98832748210268439733944326),(1150,15906242735),(1151,114912589840528),(1153,1657421977235554384),(1155,132504104689824),(1156,8966135548799832473746),(1157,101167352111254),(1158,136903694131257),(1159,34155991687204313848217632),(1160,12765709898993713274909),(1161,1017922379652120710),(1162,1085495067505336465),(1164,9150454358654328373400),(1165,16644489390),(1166,1932097572630626384),(1167,12064490416065755627530),(1168,1139544860371943580),(1169,1139532215182966941),(1171,139104060407985),(1172,1121502422705299632),(1173,12323893258702270578760),(1174,309519165923789295375412863002),(1175,1117024664151548104),(1178,114857140314784724117061689),(1179,1085497266528592017),(1180,127558516916398),(1181,136905372745894),(1182,279806791223248859707182989344),(1183,1634859997224173600),(1184,8929061901822569136274),(1185,16175087817),(1186,1085473625686147217),(1187,16711958729),(1188,133606837936329),(1189,136905573728345),(1191,1085484072456175761),(1192,136903761952962),(1193,132506990485680),(1195,1121502421899804825),(1196,12483428410),(1197,9298280542513911275736),(1198,9664323631),(1199,9664315439),(1200,1179695),(1201,936845488912662575),(1202,1121523865061171353),(1203,6443098159),(1204,11806479192865622130720),(1205,11806479192865622065184),(1206,9335169523210190807223),(1207,1089974476467519658),(1208,9298280542512233455817),(1209,14942159963120948469778),(1210,102816619479187),(1212,1134986279256858705),(1213,10470252679),(1214,102265051004955),(1215,12987070831177165439005),(1217,62871226962395530910769183),(1218,37782916841612276182507549),(1219,1425552),(1220,111228259463236327041671215),(1222,1058470169796755610),(1223,105558418391087),(1224,12885426223),(1225,136355549823142),(1226,8929021365024385925136),(1227,1139543759182545066),(1228,1135043461848514738),(1230,1116998273120755879),(1231,6442835999),(1232,139103993348271),(1233,1134992874514653275),(1234,9150287705671201398812),(1235,1116976276981891161),(1236,98833855168052293745909794),(1237,12322906976431257542726),(1238,1053939631328673808),(1239,1053911039865626654),(1240,1139547611231781052),(1241,14020088509751536353357),(1242,1058470169796796554),(1243,9335115465721481019580),(1244,15906332847),(1245,132506923581615),(1246,15906234534),(1247,12987016787981905813536),(1248,1139516821147680944),(1249,16241836062),(1250,12765628834750780792858),(1251,10552217703737335218207),(1252,106114684674208),(1253,1139544308938367115),(1254,12765628834200420999194),(1255,13355924648408021327914),(1256,16174768303),(1257,85772310077578),(1258,128103306305670),(1260,9003105586046356086940),(1261,9298276039463032807607),(1262,139104395952285),(1264,106115422945455),(1265,138554908754131),(1266,914334090999971996),(1267,123615100178952994481725446),(1268,1012654900665982928595003260938),(1269,102815746990234),(1270,1094478076094898346),(1271,1094477526137757831),(1272,309519165923789313519569469472),(1273,102816283967549),(1274,102816619552907),(1275,15570616455),(1276,136903225057464),(1277,9298262511619103187123),(1278,1139547061408465073),(1279,101167352135827),(1280,16308322334),(1281,1135044011537268920),(1282,103366643802259),(1283,85765866643483),(1284,136905574195384),(1285,139104932995265),(1286,1139547611231748280),(1287,7181434955),(1288,264946977058585753522872246294),(1289,1139516821147631786),(1290,1139544861982597307),(1291,1121528813534494894),(1292,132506990739649),(1293,16644980918),(1294,85768014356507),(1296,6040051729),(1297,6862891406993494630427),(1298,79167052046361),(1299,103915594268838),(1300,786479),(1301,11806425149670160719904),(1302,11806208974138932191257),(1304,869298093920878737),(1305,138555110088899),(1306,1099011913835569335),(1308,15906300079),(1309,130306087846033),(1310,15975317252734481530905),(1311,11806461196059701379097),(1312,123617277192009961460531234),(1313,123315045737123898500644930),(1315,792357796324418850233786949664),(1316,11745443889),(1317,117570950840342602533978122),(1318,15200626076827052007456),(1319,309514329630138465305336471574),(1320,29319845686888028120154144),(1321,9335137975472475209885),(1323,12765583798204147130397),(1324,11584825526706189361181),(1325,1139547611231649980),(1327,12483518599),(1328,8458542304514273450104985848602655),(1329,794830952076878642830650073119),(1330,104576031414278396255363103),(1331,15772238001),(1332,136905372819632),(1333,16174735535),(1334,15772082351),(1335,12550791313),(1336,132504641470609),(1337,138546786983967),(1338,139104395952315),(1339,15906332826),(1340,792713258406576209),(1342,702630266581557309),(1343,11677589535),(1344,702630267856855070),(1345,1121524412534620214),(1346,16712081597),(1347,12886327360),(1348,131951059804241),(1349,1089950282311917599),(1350,133050571571231),(1351,133048557625361),(1352,133048557756447),(1353,136347495292959),(1354,995398333932773533),(1355,9298262516566905512115),(1356,131948911910943),(1357,138546787246127),(1358,16912449583),(1359,7527172408662136397973),(1360,139100771729547),(1361,37783396411922745173213213),(1362,131948912173103),(1363,279807093454708262015361998880),(1364,105560699969583),(1366,136351656304687),(1367,623968932371345594671308480544),(1368,1134986277444886544),(1369,279805884528888647386187292704),(1370,134702188167317),(1372,102258474082335),(1374,79171280298015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968083,get4 s1968083 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968083 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16609c81330c3d 0x16431081430c79 0x43e0f482aa80b3 0x101426a846f0385) (w 0x5bc2aa88230bd6 0xd9425081830946 0x219c2dd85af0b66 0x224c0fe89ed13b2)) (q (w 0xf6c38b80a907fa 0x1c4c38684bd10ea 0x1ac38a86490e32 0x241c1ac81568593) (w 0x18b41d9871886b3 0xb24237c06b06f3 0x12d44b680e706b2 0xb2611a81bb0026))) (q (q (w 0x12f405580ad0089 0x25f4386887507b6 0x1a0437786490e32 0x4c2e3806b008b) (w 0x11431640ad8376 0x2b2022c1bb0026 0x6ec00982c908de 0x4c44f40ad852a)) (q (w 0xa5405681bb0593 0x2b60dd8013111e 0x12d44b680e705f1 0x1a9417c4359852a) (w 0x1eac1ac865f01ea 0x19a41ed83fd0b5e 0x199c12686750766 0xa5416442f98c42)))) (q (q (q (w 0x4c056863d05f2 0x6ec00980590376 0xb264008960815b 0xecc36a42f9852e) (w 0x2b617c80ac86b3 0xd3c30d83b30c01 0xbe61fe83ff06f2 0x264225ac15312c1)) (q (w 0x200430240ad815a 0xd3c4008ab089ab 0x1d4a281c40107fa 0xcc228bc63b0766) (w 0x27142d9c6750d4a 0x16bc3d58a1d00d6 0x17ac02286668bd7 0x11640f83fd042a))) (q (q (w 0x16ca2f5c5eb0429 0x269440e831108de 0xd6431345b386f2 0xd1449b875c86b3) (w 0xbe41ff89bf089a 0xd641bc85eb0b66 0x4c28b81bb0026 0x116022881f0376)) (q (w 0x2a022d9c24d0592 0x1c6a2f5ca9b00d6 0x17ac40ec64907ca 0x16ce2d985268bd7) (w 0x50c0a484d50c79 0x4ac15788310c42 0x6ec00985b309ab 0xff41ec89788b67))))) (q (q (q (q (w 0xd3c308488f8802 0x12d4156489f8e1a 0x2a044df48a38b66 0x22b633b86670ce2) (w 0xab415588a31065 0x16ce0dd80130b66 0x145a087c10f12c1 0x100228bc2f907b2)) (q (w 0x20042f54833913e 0x4c4d383fd1066 0x17ae087824d0376 0x1c6a28bc517111d) (w 0xff44d183d90a06 0x25ec4ea80748a07 0x24542408a77036e 0xffc3ae81e9068a))) (q (q (w 0x20041bc89a3137e 0x4c2f585170a06 0x43c12685b30376 0xca619487188a07) (w 0x28d41b583730975 0xd9438c8329097a 0x244405585070b3a 0x1a04377837910ea)) (q (w 0x194324871b0c5a 0x6ec009806b00be 0x60c20289ce86e7 0x1a944f689db0cde) (w 0x199c33a84bd0ce6 0x1eac164852706e6 0x43c12685af1046 0x4c26a85b30a06)))) (q (q (q (w 0x214283410f8376 0x1e842c1805f00ca 0x192404f83ad06fe 0x18b434086ef0d8e) (w 0x26fc1a9871b0e22 0xbcc24088ad0ac6 0x4c1fe83ff068a 0xcc204fc9a30376)) (q (w 0xf3c0c2830d1042 0x1eac10a8a1d04c6 0x27c2dd85af0a22 0x6b40da85271346) (w 0x27e08782750526 0x11614980450a4d 0x43c143810f013e 0x9341438044813f))) (q (q (w 0x162022c10f013e 0x6ec00980450526 0xd343ae4045821e 0x27e1fe83ff06f2) (w 0x43e09e81490c41 0x43c30281390c01 0x1c6c10284ee821f 0x2b402289908293)) (q (w 0x47c1c880a4808b 0x7ac54440ad8232 0x54c4a2437383d2 0x8543af85268723) (w 0xaac0d7812089ab 0xec42cb45038526 0xf341fe808d075a 0x1ec43fe85af00fe)))))) (q (q (q (q (q (w 0x293c296852b0646 0xf6409c875f0b46 0x3ec394451781f6 0xcdc1f645638dae) (w 0x168e0a988de8b3b 0xf122d9c0fb0c15 0xd343a445eb85b6 0x20060db89628d4b)) (q (w 0x1cf43a9837f0ca9 0x1c1e36a87070d12 0x112419ca1d04c1 0x12f431c48758536) (w 0x19540998706911f 0x228e02d861a913f 0x22b6446875f0c95 0x1c8a45dc1e900ed))) (q (q (w 0xce451d48bd90aa 0xc14016446b88d6 0x200a182c07100ee 0x6ec0eb48038526) (w 0x24e04a809283af 0x14205bc7bd016d 0x20c43bd405183da 0xf9e20783e69063)) (q (w 0x17ba0b2c1650949 0x4cc1bf44a58402 0x17be204849a86ff 0x25c2028c28d00a1) (w 0x104c0b243018602 0xc5e0f6831682cb 0x294a28dc1470a35 0xb641b148df8532)))) (q (q (q (w 0x217e07a885e86c7 0x126a47ac44f0e59 0x3d42b34901857e 0x24160d282ae8acf) (w 0x3a483c28b13da 0x5d44c9491583f6 0x24963fa8022922f 0x19aa3fbc7f70045)) (q (w 0x4be0a28613025e 0x1f3a0a2c1dd0fe9 0x4b432647cf8526 0x24ce02d86149263) (w 0x1cca131c18304c5 0x239434f47078e0e 0x1a7e2af87ab04c2 0xa4c49bc1dd0555))) (q (q (w 0x253613f8a58928b 0x18f433483df0acd 0x159e338865f0cde 0x271a4aaca930ce9) (w 0x17dc460496d8a66 0x25de0f9807e92e3 0x27124bcc05b0c15 0x3d41ed89bf0f5a)) (q (w 0x260607a89c492fb 0xa2c157890713f9 0x24ce499866e920f 0x27fa4c5c1fb13fd) (w 0x6a4182499b83fe 0x1f1c33049a38392 0x2aa40e147c78ef6 0x1b040a58626934b))))) (q (q (q (q (w 0xf641fa842a938f 0x275e1a689aa87eb 0x11da4ecc5750ef1 0x133c4ec45a18b42) (w 0x75420085a10b76 0x11dc28687788b43 0x13460ea84cd09a2 0x11da034c0690cc1)) (q (w 0x127a267c2a7099e 0x53c08c450d86da 0x51c09f863c93b3 0x4fc333406980d2) (w 0x273436e49db8dba 0x15fa4efc6e50dbe 0x20a23dbc7b7027e 0x1a7c2b549fd84f2))) (q (q (w 0x16e62dc89aa8d3f 0x3724ffc3930241 0x9ec29c4a1f82b6 0x1dc4b04a2f87b2) (w 0x2642504a3782b2 0x27143334099812e 0x17dc1f64a3b8cde 0x1ec413d8a60948b)) (q (w 0xa8c3b7826094a7 0x190a3b7c5730aca 0x12c42864a55850a 0x1f360ee87cc8a1b) (w 0x22ca0ffc1ff0b21 0x11ca2c8c2d10576 0x2bc319447383aa 0x60c4f984ea94b3)))) (q (q (q (w 0x27ce12984e289d7 0x10c452ec25309c9 0xafc006890894f7 0x16e44e24a818582) (w 0x8fe11f86a88b73 0x1d1c38d89c50e51 0x22f645e87209527 0x1f543fe8a93079a)) (q (w 0x16640bf85369537 0xdac4b5820f0826 0x14de15184ed06ee 0x1b74376844f1309) (w 0x1b9c32286df0dca 0x2360468536930b 0x16344098a110f65 0x15fe05480c10afe))) (q (q (w 0x1842554c41b0395 0x12fc3a24aab80b6 0x2aee07d83cc956f 0x182255fc3630b39) (w 0x2adc35b4ac1897e 0x283c346866a956f 0x1a36359872d0c62 0x24cc18888bf0cb5)) (q (w 0x1a3417c85af0f56 0xbe4555866885f3 0x18c4512866a85f3 0x2bc508410f821e) (w 0x1c3c527870c9267 0x2844527872c944b 0x276e4ed870e9587 0x2b16396813f0dc9))))))) (q (q (q (q (q (q (w 0x16e2563c13f0dbd 0x2142ab45b981f6 0x9840bf8209043a 0x14444b582a30ebe) (w 0x5242fe85750a66 0x1c3436e80fb04f6 0x2152104c6670e22 0x19ac13d88bf0f6a)) (q (w 0x1cbc38e872d141e 0x169c3b745578dc2 0x2b1c3344ac98152 0x2b2e562866e958f) (w 0x1ac21f88730045 0x169402d87710c26 0x283c335844f117e 0x184e397871d0e5a))) (q (q (w 0x1fb2439c7ab1389 0x2b363d585f310aa 0x2b3e1888a1d0c7d 0x1914314812d0cc1) (w 0x2b4609b861e825b 0x2b4e07a827f0c7d 0xd342014ad58622 0x12aa170c2e10dce)) (q (w 0x5fc342873906ee 0x83c4b488550856 0x113c12e4ad784f6 0xb8456b86e710aa) (w 0x15d44e283110792 0x16bc41187ab0b76 0xb861fe85b10faa 0x2b5e36f827b1179)))) (q (q (q (w 0xd3448ec91d0bf5 0x82256cc72315ae 0x1982104c71b13b6 0xc4417088bf145e) (w 0x2b6e1fe85af0f56 0x2aec13d80870a6d 0x19bc34186e50ebe 0x14cc3d587d515b6)) (q (w 0x16ec2d785b10aea 0x247442a453787fa 0x9ec09f8671069a 0x19841a688c4923b) (w 0x2b2c188891d0dce 0x100a29bcad90a6e 0x9d415781cf06e6 0xff42d887d50292))) (q (q (w 0xdce38987150e36 0x2bc0e789290d5d 0x18b440d8a2508ea 0x5442da8a89078a) (w 0xdcc1fe811702a6 0xb5c1f883a907a6 0x1c6c102838907da 0x168c30743738e2a)) (q (w 0xfc43338373027a 0x1c8c532867086e7 0xc4412e89c4918b 0x2aaa12ec8230f56) (w 0x12fc353491d82a6 0x1f2e25f87ca944b 0x1d62555c18515a9 0x8a3acca2d015e))))) (q (q (q (q (w 0x1f14471495f92be 0xb5c16c83ec8f8b 0x1c3c29c871891c7 0x1fbc29c88a295ab) (w 0x1f7c3f5827b15aa 0x8e445f48a38276 0x15b432d87ab14a6 0x228a11cc96b0ad6)) (q (w 0x228e55f83d311da 0x228c4b08a6b0045 0x294c2b689689147 0x1d1211ec70f047a) (w 0x1fbc29c85f310e6 0x120407d844d09de 0x8e43ef823d039e 0x9ec1e9888511da))) (q (q (w 0x98428785648473 0x127c3ef81f301f6 0xfb41c1838f10de 0xf4c11c8345066e) (w 0x28bc33a423984f6 0x1ac56a423d8cd6 0x8a11ec27b047a 0x8f611e850f9196)) (q (w 0x8f22b2c3d311da 0x159419b83ed10de 0x8e6451823907a6 0x1c7429c84850e4d) (w 0x8e61e9827b0472 0x113427484c90425 0xd1c1a481e70902 0xffc1fe8023068a)))) (q (q (q (w 0x1eac2d785f300d6 0x198437280fb138a 0x1b7c36e86d90dc2 0x121c1e982390dc6) (w 0x196c44242399146 0xfb443787de847b 0x79c3fa823d066e 0x228c33587c70026)) (q (w 0xe0c1f6423d8472 0x1134240849f066e 0x13bc0f381f30946 0x17cc011826109da) (w 0x16a43d581850a22 0x3ec18889c50c7e 0x228c11e83d3158a 0x8f613d823913b6))) (q (q (w 0x1faa2b2c86f062d 0x2a1c0f385650fea 0x1c7211ec8a3047a 0x8e611c823d158e) (w 0x177c204833b1489 0x15b42af87c4847b 0xcdc2f345658ad6 0x8e611e82388bcf)) (q (w 0x1fbc5088ac91389 0x1fda31fc0fb0e5a 0x19ac3ef86d990ea 0x1f1620289708dc7) (w 0x1676476886f0b39 0x1fba371c2390dc6 0x1fde387806b0fee 0x1c6425f86d90d5d)))))) (q (q (q (q (q (w 0xe4430448858fee 0x168c30d43918526 0x12fc36c83909147 0x1fdc442805b1146) (w 0x7944af439187e2 0x16741c846d983de 0x1a7211cc2390dc6 0x8c0f3859d0fea)) (q (w 0x19dc02d861d00d6 0x82211cc2390e36 0x2b345324391890e 0x22c2371c7df156e) (w 0x19c433a844f069a 0x16c424447f78cde 0x1fdc529813f0a72 0x9ec1c885570a6e))) (q (q (w 0x14da1c8c3d3090e 0x1b941a6844f1162 0x1b7437086e70dd6 0xe4624383d30722) (w 0x17e440d84cd059d 0x2b5c393872115b2 0xe4438e870d0e46 0x8a1c8c23907a6)) (q (w 0x1f24244c875028a 0x232442b44cd8e1e 0x9742d785d707fe 0x1b8c1a6844f04ea) (w 0x1b8e3f787ed156e 0xfe2442c4890e5d 0x1eac3cf88bf0fee 0xd9a3fbc5f30bf6)))) (q (q (q (w 0x1fdc27484c70992 0x22142278613069a 0xd9e26683110dc6 0x215c0c082ef07cd) (w 0x215440d827d059e 0x22fc2dc87f70b4a 0x19d4344874b069a 0x133418883670e66)) (q (w 0xd9c244872c86cf 0x8e41e984cd0dc6 0x122433c43678722 0x8f41c883670e3a) (w 0xbd617a83e686cf 0x144454d808d04c1 0x1e6c4df85bb0b62 0xd242cb408d937e))) (q (q (w 0x1e7c1e483ff0693 0xe462b585730f56 0x25ac107817f0955 0xb841bd839112d2) (w 0x13bc27684510622 0xdd41a3834882ff 0x1eac3cf83c907fe 0xb840bf85f30bf6)) (q (w 0x60417a417f8622 0x175c42b83f9059e 0x113c12e834d0b5e 0x1b7437386e50dc2) (w 0x60613d827d0cfe 0x5fc288808504c1 0x4fc2d4852d0ebe 0x19c446280fb14a6))))) (q (q (q (q (w 0x1b9c24386850e72 0x4fc2b2808c810b 0x1d04372866f01f6 0x21aa046c4870d06) (w 0x26ac21d82cf05be 0x17e43fc88231036 0x2154227834d0be6 0x234042817f8622)) (q (w 0x8f40c085570412 0x131411c848707a6 0x2542ea408586ce 0x113c12f89c4811b) (w 0x21543da89c48303 0x83e3d88a608413 0x126a10fc337043d 0x145a12fc4df082a))) (q (q (w 0x1c4c31686af015e 0x9f638787110cce 0x113c4248827048d 0xb86338866b0cde) (w 0x101428889770939 0xc444e282190b52 0x2bc561421981f6 0x18cc35b834d0272)) (q (w 0xb8410c87410e5a 0x138c26f825104fa 0x22ec4b04219890e 0xb860ee81ca84fb) (w 0x86404d8023082e 0x86612d88d109be 0x183c3cf813d06ad 0x81427485a30bf6)))) (q (q (q (w 0xbd638787150cce 0x18521a4c9af0ce1 0xd2407d805b138a 0x16c43d587d509d2) (w 0x184c54483ff0b5e 0x8a1abc12b02a6 0xbd41ab87cf04fa 0xe3c1f68337067a)) (q (w 0xfc411e82190946 0xd9c042823907a6 0x866468809a810b 0x17ec3cf8ac7137d) (w 0xf4c38e823d15ae 0x21411c87230e1a 0xbd61f4802284fb 0xab433482511061))) (q (q (w 0x218c4df812b055e 0x8f41498721089e 0xfc41b3827d07a6 0x1c8c386871d069a) (w 0x22fa042c239010a 0x19dc13ec13f115e 0x8f41a687470622 0xc4413e42ad8e6a)) (q (w 0x1c6c1e982ac86af 0x2143a686ed0e52 0x1f3c01142ad8472 0x16bc4df806b0256) (w 0x8f438d8a930f56 0xfc439a867701f6 0x214394874d055a 0x2b42042c3d30472)))))))) (q (q (q (q (q (q (q (w 0x14dc2ab42398262 0xd9e47a872e855b 0x199c4ed8a530ff5 0xdee387870d0dba) (w 0xdca1c8c3fb0cdd 0x2bc35789290db2 0x1444530812904ea 0xff42dd85b10a66)) (q (w 0x18b4333813901f6 0x1c8a1b9c3a907a6 0x86a1f4c70d069a 0xf4c1bd82ad03c2) (w 0x4c3ab83a9090e 0x2141c488e3078a 0xf140098547047a 0x2141c488e307e2))) (q (q (w 0x121c156837a87f7 0x1c3c1b9870c855b 0xdee462874086e7 0x24ca228c31110fd) (w 0x1d0433886b90272 0x9740bf44898c6a 0x185212ec66f0692 0x3ec02d89c50b46)) (q (w 0xfe42d787ab04ba 0x9763098489069a 0x974126804502c5 0x22f212ec29b0c26) (w 0x73c3ea82af04ea 0xff420185b1123a 0x19a43918139069a 0xf4c317871d0e42)))) (q (q (q (w 0xdcc1f8839d04ba 0xea43ab88ed055a 0x2141fd83bf07a6 0x224445f425d847a) (w 0xc4433b82ad827e 0x1cd4394871b0e8e 0xea41e9823d0dda 0x4a1b9c25d010a)) (q (w 0xfc41e283fb8a8e 0xdcc042838911c6 0x22fc09c889086e7 0x1d1c18883d30cee) (w 0x18ec1d4871b0e52 0x1cd41b9823d077e 0x2ada042c08504ba 0x1eac33c81131302))) (q (q (w 0x2adc4be87ee84bb 0x16821b9c7ed0226 0x25f4373440389a2 0x1922244c6e50c8a) (w 0x12ae387870d14ae 0x9743d78279106d 0x18fa263c1130fd6 0x1b84326866b04f2)) (q (w 0x1d144fe86328993 0x16bc3d589c50c9e 0x4c433544cd813e 0x4c603486e10c9a) (w 0x24921c8cabb0721 0x132438744d183aa 0x18b453580128993 0x19243e482791052))))) (q (q (q (q (w 0x1dba28bc6dd0e32 0x20a42d38621017a 0x19bc3ef8279138a 0x287431e86610cea) (w 0x2b3c1a882a48a6f 0x131c13c856b0026 0x44c3f58ab704ba 0x18cc465801284bb)) (q (w 0x1d1430a82791052 0xfdc0e543518c9e 0x8c485857502ea 0x271403580a90b52) (w 0x287402d83511422 0x1834022850e86a3 0x14dc02d825d06a2 0x9761e984c90a2e))) (q (q (w 0x12541a8c69f0545 0x242c48b8233046a 0x18b400980bd02ea 0x19243e482791052) (w 0xfde50e86dd0e32 0x28e43c58a2709ed 0x245c1198495098f 0x13de00980bd02ea)) (q (w 0xdcc27b84cd0911 0xf4c12e84c907ee 0x29c212eca1d010a 0x7b430243f783ce) (w 0x16ec4b683a68913 0x3ec44983fd06ca 0x13dc21988048993 0xb9426483790026)))) (q (q (q (w 0x1c3c33387c91246 0x1264212437987a6 0xb941d381750466 0x284403580a90046) (w 0x1fbc396866b1246 0xecc49f44cd87a6 0x4c0c286210882 0x250c40284050046)) (q (w 0x248c18882e50866 0xf4c33a866f0fbe 0x250c46b884c8a1f 0x16941a287711246) (w 0x2adc18889c504fa 0x145e07d83d30fd6 0x10cc29bc80514fd 0x1334287851705ca))) (q (q (w 0x133c4d4892a8a1f 0x15d43fc881b0482 0x16ec2d785b50c42 0xc441a689bf09ee) (w 0x196433786710fbe 0x133e33086750cda 0x1fac55b834d06ad 0x1cdc15a43578fda)) (q (w 0x19c1ba80870d06 0x1e9c55d89c5117e 0x1d742d7834d0f56 0x13241ab84f7013e) (w 0xb9428784cf01f6 0x13341e9892305d2 0x21e042825d06f2 0x18c427b83f70025)))))) (q (q (q (q (q (w 0x1b843358923026e 0xad6098813b0fde 0xfdc27b83570fbd 0xad43e389230026) (w 0x21c4ed813b0262 0x13da043c08507a6 0x18bc33c80131196 0x9e402d88290c22)) (q (w 0x19a438e87270c96 0xd5e0e78924856b 0x269c1a686070b42 0x109c21984f70e46) (w 0x248c33c82e50a6e 0x1c743348ac7056a 0x21c38687270dbe 0x254a043c08507a6))) (q (q (w 0xebc1f7437988b2 0xfde2ef84090676 0x20bc0424433810a 0xb5c28e4087810e) (w 0x199c1a686708993 0x133e2fa8722899b 0x248a287c4f10135 0x9e41a84517886a)) (q (w 0x1c74370864d143a 0x2343cc43518262 0x714009408d8746 0x248412981ad0f16) (w 0x105c20a83a70706 0x97c1d3409b8136 0x12ac1c886de84bf 0x16bc2ba87ab0546)))) (q (q (q (w 0x87c54483ff0b76 0xfbc4908275035a 0x56412f83650706 0x10c41a8809b049e) (w 0x8d425684df07a6 0x4c412d87e1011a 0x21c25684df0a2e 0x1eac526421f810a)) (q (w 0x87c28b83f686a3 0x21404384ad09be 0x87e0c28886810f 0x80c04a8aa9074d) (w 0x179c1f785f70a1a 0x2ab43e444ab83ca 0x96c255891a8a2f 0x4bc00982f88957))) (q (q (w 0x11f40f786d903ca 0xfbc19b833b0bce 0x21c1e984ab0706 0xbe604283f7010a) (w 0x1f243ef813306e5 0x11f633c87ef0226 0x237a17cc2f90866 0x21404382f903ca)) (q (w 0x28c408744ab9236 0x155e04f851d8256 0x16bc2ab81510fa1 0x1f7c18888bf0f56) (w 0xa5c3f78ab70f92 0x12d625a88648acb 0xa5c2b280230026 0xbe41e984ab0cf2))))) (q (q (q (q (w 0xde217cc085010e 0x1024287437983d6 0xbe4042825b0bbe 0x12ae125859485f3) (w 0x51401180451451 0xbe404381458536 0xde61bc892285f3 0x3fc07e891f1255)) (q (w 0x19bc51d83111356 0xd341c882b70cb2 0xe461ca84ca856f 0xe9a287c409122d) (w 0x105416e8383011a 0xa544d8833b086a 0x12b43f084df0432 0x21412d808705f2))) (q (q (w 0x86629186dc810f 0x250c0e783c70845 0x248c10d830705f6 0x1f240c283110eae) (w 0x8a17cc023156e 0x1fbc40283c792ce 0xc1c17d85238e1e 0x58422045659246)) (q (w 0x3f42a0850102e2 0xacc00a858501fe 0x208c3aa892b138a 0xfe42d787f90f56) (w 0x1f243f68311069a 0xed401140ff956e 0x52c124880507fa 0x1b7438c87150c5a)))) (q (q (q (w 0x8c402867882c3 0xfdc12e43b58b3e 0x1b7a12ec131010a 0xf4c12e870d056a) (w 0xc1c291425d810a 0x1d5c441821a856b 0x140640280228883 0x5841bd8537056d)) (q (w 0xba4243844101fe 0x16bc3d587f9060e 0xad41d487c707fa 0x97449183eb077a) (w 0xf4c04280870736 0x21412e8923019e 0xed43914161810e 0x15d415381cf0436))) (q (q (w 0x18bc1fe82490b76 0x1c9c36f871d158e 0xef418381610e1a 0x1d5c12e83eb1246) (w 0xea404283d30736 0x12ac0094161810e 0xe2426483c50fde 0x1594042808702c2)) (q (w 0x86a12ec085010e 0xf140b0801303ca 0xe241f783370992 0x12ac23e421b810e) (w 0x13241e2821b0026 0x5840438389010a 0x8c02282f88437 0x97414d881903ca))))))) (q (q (q (q (q (q (w 0x86c04281611246 0x121c07f42b5810e 0x3fc022850081ff 0xba418382fb056a) (w 0xea41e9821b1246 0x2140b0829b010e 0x86e21980ff84ba 0x3fc10d80cf1245)) (q (w 0x19e2067c087010a 0x13241e280130956 0x21404381610712 0x14dc33c40ff819e) (w 0x248c18382fb0cd2 0x214043870d01fe 0xe5c24f40cf819e 0x144413081f301ff))) (q (q (w 0x193407a89c50b52 0x586256870f0e5a 0xfbc19d83371199 0x86e04380cf0712) (w 0xfe410c834d0b95 0x23941e6421987fa 0x16ec2888a1d1066 0x86212ec5af0f56)) (q (w 0xefc1d4825d119a 0x5841f7833b066e 0x12b41c4892104ea 0xf4c0428087019e) (w 0x12b41c48921052a 0x58604380cf010a 0x1ac410d84d10e45 0x16ec2ba882b0476)))) (q (q (q (w 0x1b7c3e183fd039e 0x248413a83a907a6 0x50c04284ad0712 0x1c741df862f0c96) (w 0xa5404380cf02c2 0x12b404383891242 0x2144918085019e 0x10cc04380cf0776)) (q (w 0x21c06783bb1246 0xb541f74085810a 0xb541f6408785a6 0xea415640cf85a6) (w 0x1b6c3db857f074e 0x2c15d82bf000e 0xc4437c8665001a 0x58637886f50dfa))) (q (q (w 0x60c2ab81e50f81 0x21d444082650046 0x1eac0b085110b5e 0x111437e89c50b52) (w 0x13c427984ad0df2 0x199407d8087019e 0x2a04250849b03e6 0xafc15e86f50de2)) (q (w 0xf4c12d80850582 0x18840a0863c810b 0x1c6a043c12d0472 0x21e433b412d94fa) (w 0x50638d86570e8e 0x199a037c0ef00dd 0x19ba0b0c6491222 0x584188864f1222))))) (q (q (q (q (w 0x1ea451542198792 0x8e610284e88437 0x238c1c488ed0789 0xade0c78270856b) (w 0x45e4ac8115022e 0x22a169c8b50c45 0xf244e2803100ae 0xd3c1ff85af0f56)) (q (w 0x179c4a840578622 0x1a9c25f86d50b3a 0x16c30581e71196 0x22e04286c70cbe) (w 0x198c32c80570c09 0x2b0430d40578cde 0x132c3e4805700b6 0x2141f8810b07a6))) (q (q (w 0x23e405e825880af 0x42e0fe81750466 0x2afc476808b00ae 0xbe6081800e80af) (w 0xa3416942fb820a 0x79c3b3830785f6 0xfc40458057076b 0x15c1da813a80af)) (q (w 0x19e202bc3f10116 0x1b2455f88ed0216 0x15c36483b5010a 0x35c02bc3f1010a) (w 0x1df42f6408b810a 0x15e02b891a8217 0xed60bc80c110cd 0x27b4162803d05f1)))) (q (q (q (w 0xfe61da828d0777 0x15e04583f100ae 0xefc1f683370569 0x15c045c59d0712) (w 0x168c08b87ce80af 0x21d45124117810a 0x15c08b80230d96 0x21436a808507e2)) (q (w 0x4541628256856b 0x4c0f588030886 0x15c08b82b50512 0x59202bc08b07e2) (w 0x17cc22884e90b6e 0x16943d5881b0ee2 0x22e22783110792 0x175c2f984d3059d))) (q (q (w 0x113c2e688230f3e 0x1f142284117869a 0x22c1b286cb022e 0x1b5c36086d10daa) (w 0x22e1e986c70d9e 0x45e0bb843913ed 0xb4c0b2c1030ad1 0xa3408b82b5916a)) (q (w 0x24bc46041178116 0x238c48d81170bee 0xfe404283f100ae 0x2141f880570116) (w 0x26fc14f88568117 0x1734411879f0bae 0x21cc2eb4117869a 0x14d40c48857006a)))))) (q (q (q (q (q (w 0x10fc0b885c30a9a 0xd34141811710fe 0x1b2c188817f089e 0x1b3436b86c10da2) (w 0x6ec33e86c70d9e 0x5c60bb81cc806b 0x5c60b8828d0569 0x1c6c38982050879)) (q (w 0x121c0b880348313 0x5dc212417187a6 0xbe4169429f85ce 0xa7c18342b5916a) (w 0x121c1e9803502e2 0xd61f88057010a 0x7541a681170a25 0x1b44365802308a2))) (q (q (w 0x1b1c36786d70d82 0x52c22b88ce82e3 0x1b7438a86af0c5a 0x1d6c3bc42c58e1e) (w 0x1b8439787d908a2 0x18ca169c7350e5a 0x1b9435b8741119e 0x15d441182f9939e)) (q (w 0xb4c1fe85bb0b5e 0x9c405681830256 0xea42028569020a 0x5960828164860f) (w 0x25821fcc349154d 0x10f608a843380e6 0xb12220c3670e69 0xe412f83070752)))) (q (q (q (w 0x15a40618499092a 0x594470826f04e2 0xcf421940398776 0x12541f68a95066e) (w 0x5c12984e3071e 0x5c41da82e7074e 0x4c0118085080a 0x124c4f9401787a6)) (q (w 0x5c41da8013002e 0x5e1e98085080a 0x19ac318813705a5 0x1ac51d42d38dc2) (w 0x9c40c182f8860f 0x1eac411830701ce 0xff42dd85af0aea 0xea416282d30f8e))) (q (q (w 0x8c01c83b5002e 0xd420281710026 0x21402b83f10116 0x276c515401787a6) (w 0x1a540a485fd0aea 0x1d3201cc6dd0e2a 0x5a0a4c6ed1456 0xf4c2028171051a)) (q (w 0xd41f88057010a 0x2a9c00989c6802f 0x1b443658023089e 0x1b1c36786d70d82) (w 0x414081881282e3 0x86e10d88548207 0x9bc13881950ef9 0xbec085426f85f6))))) (q (q (q (q (w 0x125c21e85ec85a7 0x27cc00e8019074e 0x5c417383b5084a 0x1ef4169802307a6) (w 0x5c419e83370026 0x1eb418342d387a6 0x39c4b387c707fa 0x1e5a17cc3a9058a)) (q (w 0xbee0b7842100d6 0x2a9417d87771349 0x16ec2da85551036 0x2b4095896707fa) (w 0xed401182c505f2 0xf4c137800505ce 0x2b61df83a9067a 0x2a9451588550dc9))) (q (q (w 0x16c42ba87d50292 0x259c3e383fd0b76 0xe41df83a90046 0x5c416980ad04ea) (w 0xd400b85f707da 0xfc404283d30116 0x2b1c438401780ae 0x5dc21184270bea)) (q (w 0x113c14682b505ce 0x2a9a01ac7230e42 0x1c7401a8697158e 0x1b7c3908723089e) (w 0x5c38687290d92 0x15c1f8808507a6 0x197c1ca8978802f 0x1b2c06b817f04ea)))) (q (q (q (w 0x1b1c36786d70da2 0xadc08a87ce806b 0xa2416440398512 0xf4c01a80390046) (w 0x1b2401c82f4806b 0x21400b80350e1a 0x28d200bc05707e2 0x5a01ac383071e)) (q (w 0x8ec2cf4017847a 0xe3c4f940398296 0x9d411d8a3c80af 0xff449086270b76) (w 0xf4c1d48389077e 0x22e3658643028e 0x1f8426f808d0135 0x12b436086a70116))) (q (q (w 0x2364a881268117 0x22c04dc3eb1246 0x21400b87bb095a 0x2b604287ba8117) (w 0x197c0e88133115d 0x1b3c36483d30c86 0x5c50586d1069a 0x12b404d80850d8e)) (q (w 0x1b2c00b808b015a 0x1dfc056408b810a 0x2292045c0170116 0xfbc286877d0336) (w 0x26e0f387670bce 0x1f7c351805b0c36 0x22c00b8517097e 0x12fc39340ad8f92))))))))) (q (q (q (q (q (q (q (q (w 0x26fc3d681d081af 0x2adc3f681130fbe 0x4c43e480d70fde 0x1a2a056c3d3015a) (w 0x16c03586090136 0x21e432e409b8cba 0x1ae44df85af0f56 0x1adc35481470136)) (q (w 0x1ac435786410d66 0x22c00b83d3015a 0x2b61fb80168137 0x2924153409b8136) (w 0x1ccc09f867481af 0x1acc09f865c824f 0x63c4de80628293 0xa4415a8177053e))) (q (q (w 0x22c04d891b00c7 0x17a4509409b802e 0xdbc24b814b8516 0x78c12b89c082e3) (w 0xa2c43281571236 0x55e00b808b0136 0x4c11ec1dd1069 0x55e045809b02ae)) (q (w 0x18e00b808b00c6 0x55c03184b50045 0x5c045809b0516 0x18e04d815707f6) (w 0x248202bc38900ad 0x15e2568057051e 0xa3c0c788411361 0x18c04580570026)))) (q (q (q (w 0x25ec0614057802e 0x23bc490838304be 0x1f8412881ab0ba2 0xa2c50a833b12a2) (w 0x18c256808b00ae 0x41408c4057802e 0xfac256808c8117 0x5c03180571246)) (q (w 0x26fc46586d080af 0x21e401187ab0b5e 0x1b3c32f8959042a 0x1b0432181470d8e) (w 0x1b2402b83d30d96 0x232c53f4063810a 0x23632f805b0c16 0xf24030806711f5))) (q (q (w 0x1fe43d5892b138a 0x1b441a689bf0b5e 0x19f432f813f011a 0x1b3c18886c10d86) (w 0x18c49182e90d96 0x2141e986c90d8e 0x3a031c057002e 0x4c55082591336)) (q (w 0x7f42f383b503c2 0x26e0fe88e8811b 0x42c04d80bf020d 0x2341da84f71396) (w 0x18c01a801707de 0x4c12c408d80ae 0xeec0b989ef0137 0x18c0fe808d0522))))) (q (q (q (q (w 0x2b4046c057002e 0xd6421385da8217 0x13dc3b0844d0da2 0x5c17285df1292) (w 0x21436586c700ae 0x197c09f810b1246 0x5c04286c10d96 0xa44189410b811a)) (q (w 0x5c046810b015a 0xa5c1ca408d80ae 0x16bc3d581d10c86 0x189c1ac813907fa) (w 0x16c011860b0956 0xf4c365865f008a 0x1b3a056c6c70536 0x5c36480ad07ee))) (q (q (w 0x42e0428057011a 0x8c08583790a1d 0x2b436786cb008a 0x5c14d80850d92) (w 0xe9a056c057011a 0x92c20d810b878a 0x262c05f81ff105a 0x2484264814b02e2)) (q (w 0xd6145803503fa 0x23401a8a95120d 0x15c05681fd002e 0x2360d58480806b) (w 0xd4031837d07ed 0x272c2b44063802e 0x28d41b78895076a 0xa544d840ad895a)))) (q (q (q (w 0x18c46889510676 0x15c01a84ad015a 0x21dc3e54017802e 0xafc003800b001a) (w 0x126c25687090582 0xb0415f86c5019e 0x1d3a003c085002e 0x3a00bc4bf0982)) (q (w 0x1c1c33a4035817e 0x18e0e6802280af 0x17602e81c90045 0x2b4a042c2c11201) (w 0x71c4c340ad87be 0x1bc40358664817f 0x4a43af8a22819f 0x55e51086108297))) (q (q (w 0x11da0b8ca8d0ce5 0x3bc392417387ce 0x2bc38b834d0f4e 0x1cc44e186530c6e) (w 0x4ac10b815302aa 0x85c2548716838f 0x5c0ee8956839b 0x186402d89c283ff)) (q (w 0x8c0ff81550497 0x73638b8217039a 0x14cc152810d0251 0x243c2f0821d0aea) (w 0x4361a684770c0e 0x13b20ffc3db0e49 0x3a4525425f850a 0x8dc094850501d6)))))) (q (q (q (q (q (w 0x63c0dc40e9843a 0x3a415182751016 0x1d4425982dd00a6 0x1f54238844d04be) (w 0x16c42ba85331036 0x7fc4df85bb0b6a 0xd3408681cf03b2 0x53c4e186530e62)) (q (w 0x1c0c39d870502e2 0x73437487170d0e 0x128c19587490256 0x139421a842709c6) (w 0x3a610b8017077e 0x2234110821d0f19 0x194c40580ed0a86 0x53c12540eb8da6))) (q (q (w 0x1d22086c717042e 0x2a14398881f137e 0x1e7c0c7899712de 0x3ac0c780d70ae6) (w 0x85c0e686e90e2e 0x4343398171802e 0x3a609580e9046a 0x85c07484a90d41)) (q (w 0xe4c25c40e98e2e 0x4361df80df0fae 0x374091804f0055 0xb641c9827505ce) (w 0x12e417b8825074e 0x139c25184d913c6 0x8de00b83bf046a 0x15d44b488350da5)))) (q (q (q (w 0x26fc30385bb039e 0x22dc26f8749084e 0x43411a8171046e 0x1c5c009872507b2) (w 0x7343748017077e 0x85c4e184e701d2 0xa8c1e18748821b 0x5c638b80171132)) (q (w 0x22a11bc3d90e49 0x9ec32986d30096 0x8dc0b88275050a 0x734374823501a2) (w 0x2ec05c858101d2 0x22d4369408b821a 0x9d4142827b0ca6 0x73c2df874281a3))) (q (q (w 0x15d43ea82a510aa 0x3444df85bb0b62 0xcac3a4806b0046 0x160404587171386) (w 0x1ba408680bb0172 0x85c00b83bf039a 0x1a92045c731046e 0x1b4c186827d0f12)) (q (w 0x13240c980b70892 0x270c27880130e4a 0x251c21a840b09be 0x85c0e686e90e2e) (w 0xefc04587510e62 0x265a05dc3d3002e 0x270c07580d1831e 0x85c0e686e90026))))) (q (q (q (q (w 0x2ec491808b0ea2 0x2ee382808b0ea2 0x13ec14c828f01d5 0x1d4405d81cd0dd2) (w 0x6ac420408b8116 0x1c5c03580230116 0x4fc398408b8ce6 0x734374808b1386)) (q (w 0x254453d408b842e 0x79c06484830672 0xa6c00b87050862 0x270c54880230116) (w 0x27406540bb842e 0x145429a8507004a 0x19c1d683b10b06 0x147c3cf876500c2))) (q (q (w 0x8ec057856f0ae6 0x2760ec834d026e 0x3a61d683b10b05 0x19c10880811075) (w 0x16ec29080cd00c2 0x33605785dd0802 0xa043a888e70ca5 0x33407485351482)) (q (w 0x1cec0ec809d145a 0x4dc11d86870e06 0x1cc41a6808b0c6e 0xeaa075c3210e2e) (w 0x279c28384e701ee 0xeb41d880e910c2 0x4a44df87650752 0x15cc213852b0f3e)))) (q (q (q (w 0x243c03080670ad6 0xb6c19080eb054e 0x5c34387030e76 0x18dc09b823b015e) (w 0x1c5c398834d0116 0x243c2138a5c81d7 0x4361a681370536 0x9dc369818f12dd)) (q (w 0x3a4516853504ea 0x2a440118687013a 0x1c140758951021a 0x22c31b823b0e62) (w 0x1c0c10b80170e2e 0x114c3ed409d8e76 0x17d20b8ca411486 0x1fe440d892b064e))) (q (q (w 0x7361a685af0b6a 0xc9419688a71255 0x171421781cd137e 0x1b4a0e6c34d0b0e) (w 0x5c43a8827701a2 0xd345488023145a 0x4dc0ec81cd0a6a 0x1c144a8810d0d0e)) (q (w 0x18dc11d87310e92 0x5c25f87170116 0x34639d8703042e 0x141c01280810195) (w 0x147c094806100ce 0x3442b5856f0a56 0xec404e81cd0a2a 0x76409b80af0d0e))))))) (q (q (q (q (q (q (w 0x1c140758951021a 0x22c31b823b0e62 0x85c00b84bf0e2e 0x28b2012c7490e06) (w 0x100406685bb0aea 0x254408681d9004a 0x2ec3a4834d01d6 0x1c0c39d870500da)) (q (w 0x8ec38b80170d0e 0x1cc40458637026e 0x1c5c54582171386 0x285a012c2171386) (w 0x6ac22d840b114a 0x2a3c30c81ef0192 0x268a00bc217002e 0x8c4ca806d8ece))) (q (q (w 0x194a040c61900d6 0x54c0e3873103fe 0x9437480170e92 0x1c5c04082171386) (w 0x85c4e180250116 0x270c38b805b0c32 0x2241114017842e 0xa9c0948283037e)) (q (w 0x14cc2ae8a2d12d2 0x9611d80af0aea 0x2061528a2b06ad 0x2263fa81a5100d) (w 0x242a00bc0170d76 0x13c0ac408b84b2 0xdd42cb409d80ea 0x32e47382dc8177)))) (q (q (q (w 0x3361a383d707fd 0x141a068c32f06b9 0x5f40e140eb8156 0x5c54886a0821b) (w 0x27403c40178ce6 0x6144b58454813b 0x5c6082883882a7 0x1ea086c10d0a75)) (q (w 0x29203dc0dd0eae 0x28aa06ac38d01aa 0x7543e140dd850a 0x5d4212417d87b6) (w 0x71e02286e0837f 0xcca031c06b00c5 0x1ebc11f41cd8862 0x7fe03382ec83df))) (q (q (w 0x52e456814b0d91 0x1acc31888150eb1 0x4dc3ac42118dc2 0x8fe0c984a6846f) (w 0x92e22687f30409 0x173c2fe84eb0311 0x20212cc71b040a 0x72453f40818aea)) (q (w 0x9f6144839484df 0x1e92140c1770ee9 0x9c03c428388f6 0xa5e1ec83fc80f3) (w 0x1de2162ca6f0025 0x25f433742c98ad6 0x197c33586710cd2 0xada169c63d0cce))))) (q (q (q (q (w 0x87413a812901ce 0x15d429982a7054a 0xbb61ed83ce856f 0xbd6504869b0655) (w 0x2372176c0f505d9 0x9f400942f98812 0x185c32886350dce 0x4f40998139027e)) (q (w 0x159c33b413d8e5e 0x192c45f864284fb 0x1dec37042fb8c7a 0x37c1848858860f) (w 0x8ac40740db81b6 0x562184c1fb001e 0x9c427d8073022a 0x2740d281b1035e))) (q (q (w 0x7a44e04115851e 0x4dc1834115822a 0x1f1c318866b060f 0x4ac08782b10627) (w 0xa943d4842a8563 0xc260608308864b 0x199c33882cf0ced 0x102c49d43278cde)) (q (w 0xcaa196c22b03fa 0x1164224831b0afa 0xc24005832d0342 0x89c0fe82f5044e) (w 0x2a5c4ff89fa865b 0x1cbc22084728677 0x27d4184433d8dc2 0xd5e1c28370868f)))) (q (q (q (w 0xac21a3c3470045 0x292158c227017a 0x108a1acc1210026 0xe7c16d892109ae) (w 0x258a1b8c00b12a2 0xb740d881b70616 0x138c259800b08d2 0x5c41b884e508f2)) (q (w 0x89c1158309068e 0x181c335430b89f6 0x4521bac06b0ce2 0x89c0f880bd13aa) (w 0x73c1ba870f10ea 0xdc1f783370372 0x12cc158800304e2 0x13c41e984e5084e))) (q (q (w 0xc2c115837109c6 0xcb41a381bb02e2 0x20e208ac309044e 0x456184811504d6) (w 0x138a0b8c1950371 0x4541138a97073a 0x47c06a84e284d7 0x3560fd833b0242)) (q (w 0x2622185c3a50849 0x81443a852f1036 0x1c5438d870f0252 0x11ac0eb433b8cce) (w 0x73c155817102b2 0xdc40f833b06ea 0x2a405e827101ce 0x75e5018195084e)))))) (q (q (q (q (q (w 0x75c082804b01a9 0xcb418481fd04d6 0x4541588347044e 0x27604e896081ab) (w 0x4c53389d50556 0xfc22484790376 0x280c06a81a104e2 0xc2400181fd022a)) (q (w 0x1b7201fc347044e 0x1c54324871b01ba 0x1d340ea86ec81ab 0x178c1ab84e281bb) (w 0x6b40d98a36820b 0xb6416d835d050e 0x138c009883913f6 0xd1c0dd803f04d2))) (q (q (w 0x4561138309065a 0x199c3358ab30cc1 0x59c39141d78ce2 0x267a135c72f0ca2) (w 0x9ac4c881d50f86 0x9d4054813103ae 0xfc40f81150752 0x280c213832d068e)) (q (w 0xfc143822703fa 0x1c3c0b3870c844f 0x19a2135c06b0c92 0x19ac330863d02fa) (w 0xa2c098826b0ce2 0x2a408a83a9044e 0xcb41a3803f04ea 0x19ac2ac81d6822b)))) (q (q (q (w 0x9a44f5811482fb 0x19aa01fc03f04ce 0x75419241158ab2 0x1c6c38786dd0e1a) (w 0xc0c06841d78e2a 0x19dc08a83f881a3 0x19c4333866b0cc2 0x4ac038813a844f)) (q (w 0x68441e898c84d7 0xc02483048343 0xac60f689608517 0x134021826902e1) (w 0xa2c1af88ff08ce 0x65418082b102b2 0x93c12680230f7a 0x2002021c1fd05ea))) (q (q (w 0xc241848113aa 0x8c02182b1049e 0x1e1a021c1fd05ea 0x1c3a021c0430336) (w 0x1ac38d86490f22 0xe9c1d48a9903aa 0x109c0e3817d020a 0xfc0fd81310046)) (q (w 0x261a082c1fd1406 0x1064082844303d2 0x1ef40fe82251406 0x1ca082c04313ea) (w 0xffc1a28a890092 0x15cc40d879f067a 0x56440f8a470ae2 0xc21389d5038e))))) (q (q (q (q (w 0x263a024c7bd010e 0x107a0b8c0d5148e 0x12611a840b0092 0x25720b8c08702e1) (w 0x2084186834314f2 0x1c20d9c1b3035a 0xdc533895d02b2 0x6540d9827113ca)) (q (w 0x1c600d82df0f7a 0x1c340eb848b02c1 0x5f20b0c71b025a 0x1c4211842700c6) (w 0x1eac00b81c702c2 0x1240b8856b0ff2 0x93c12680870046 0x1ef40828231046a))) (q (q (w 0xfc0fe804313ea 0x1260ce84468087 0x2a22031c1dd0b55 0x1d32038c3450902) (w 0x2b2043c71b069a 0x111c2228183061a 0x1c3c555864c815b 0x1b2c38e872d0e6a)) (q (w 0x113c3724105903e 0x11dc23880dd03aa 0x1f4c1f089d281bb 0x28241e0825282c3) (w 0x5c618b84af10de 0x16c0118a6f0c11 0xbbc238419d80d6 0x20744f841b385d6)))) (q (q (q (w 0xfc11841fb8e36 0x12b424d403f845a 0x9360628306845b 0x5c2024c9b90091) (w 0x1a3438e4171839a 0x9609b802484d3 0x3920bfc3d902fd 0xa3c27c40e582b6)) (q (w 0xbae0ee89c88563 0x18c201ac0c10069 0x19d2060c0591262 0x22e217ac66b0bfe) (w 0x16bc17a830188ca 0x96c17682d30f56 0xf6c333866f0622 0x96e334866b0c7a))) (q (q (w 0x26fc17a83010ce1 0x60c43442f58cd6 0xc0621f80e70fbe 0x280451d82d30622) (w 0x18f41ed8667003e 0x208c3d586690cd6 0x19840a2865c8607 0x13ec13a8a3f097e)) (q (w 0xc44180865e860f 0x1164337825b1476 0x19d4183844d0606 0x15d43d58823030e) (w 0x199c17a85bb0b5e 0x19a4335863d07b6 0x514551866084b7 0xbd61ed86750fbe)))))))) (q (q (q (q (q (q (w 0x9741cb8a350cbd 0xfd411a84a309c6 0x19ac1ed82970a36 0x51433082850cd2) (w 0x243412f425d8c7a 0x16c42ba87d510fa 0x226433843018b76 0x9741d48301137e)) (q (w 0x199c0a28661050a 0x96c33b82f507b6 0x19ac31e8059000e 0x137a12ec6210cd2) (w 0x26fc25186710cb6 0xa1411d830105ee 0x7ac17f43018cba 0x26fc1ff8671068a))) (q (q (w 0xf6c12e83010cc2 0x96c33b82f50cce 0x19ac31e8059000e 0x26ca180c6210cd2) (w 0x3c426f80bb0946 0x19bc51d8219048e 0x1eac40d87d50542 0xc042d785b50b62)) (q (w 0x19b424383a90762 0x19dc17a83db0cce 0x18f402c800704b6 0x97431086690cd6) (w 0xd2450c86608603 0x97e274825f089a 0x40b780b10445 0x8d40f985990846)))) (q (q (q (w 0x138424f836b0736 0x97c251837709be 0x86407880f306ca 0x206c3ea89c5048e) (w 0x16c4337855d0f56 0xa842dd85af0b6a 0x97432e8301052e 0xf6c12d867705ea)) (q (w 0x19a4335863d00b2 0x198c32c86670c42 0x1ada000c007090e 0x2c643c816714b2) (w 0x8c36f81e31069 0x19c012814b0c22 0x2bc02d806b00c2 0x2c4379862f0d62))) (q (q (w 0x16bc3d585bb0a66 0x226445e402587fa 0x16c43ea86df050a 0x31e063811081e3) (w 0x18cc37282850a36 0x3c443c80ef02ce 0x14a42438025028a 0xff42d787ab0b76)) (q (w 0x502012c0010182 0x3c62d787ab030e 0x254421384f5099d 0x20ac11a84e3141a) (w 0x22e452d844d04ea 0x3c4394862f0dbe 0x15d40428007028a 0x3c62da881b0b76))))) (q (q (q (q (w 0x52c516858b0dbd 0x1ac452d80af04ea 0x3c405887290c5e 0x14cc2ba8007004a) (w 0xff42d787ab0b76 0x230a012c0010182 0x10144e7806b00ce 0x3dc07c83650936)) (q (w 0xc444e288bf11b2 0x94323864f0c96 0xff42d788230f56 0x130a012c0010182) (w 0x440558315061e 0x1bc0778167079e 0x1c34340862d0c92 0x121c01287130dde))) (q (q (w 0x1eac2dd8533098a 0x406083fd0b5e 0x67c42087f28023 0x10241b7829f001e) (w 0x2662012c0850bde 0x1244d082f910a6 0x10244dd89170326 0x9ec531896a8163)) (q (w 0xd1404681c881e3 0x2360f085b107fe 0x3ce16d845b0081 0x8c0a2801b0139) (w 0x68405882030026 0xd7418e81b10012 0xb6407988b30b82 0xb6c020857b0e02)))) (q (q (q (w 0x197c124889a8037 0x19ac33b81150cea 0x7844c940418c42 0x4c2bd81750396) (w 0x14e44048a548163 0x207c02b87eb0d3a 0x37c015812b029e 0x254463899d01c2)) (q (w 0x4c14f80b11212 0x1c040f9838105b2 0xdb424d83930af6 0x275c3f640e1875e) (w 0x16bc3fc87c9156e 0x1a72079c679013e 0x48207cc67907b2 0x228413a8113009e))) (q (q (w 0x1f1c3f5869d05ee 0x44a088c0f903de 0x23cc3f5869d1142 0x26407c811102ba) (w 0x15ec003890903de 0xdb424d83930946 0x44607087c7075e 0x59e33b85631525)) (q (w 0x22a0cfca7f0001 0x2552045c1750616 0x71c10a827b0a72 0x22c3e38023153a) (w 0x44407083af0af6 0x9240c2878e8343 0x2a741ec862f0d92 0x78e2a98115038e)))))) (q (q (q (q (w 0x17c40f1808b0045 0xebc07081110342 0x6c38081f30af6 0x7240d389188117) (w 0x10a2070c1dd028a 0x30434e827508de 0x7ac28182ab0002 0x8c12b817b1326)) (q (w 0x15ec00380f901c2 0xebc24d83930946 0x5144848099000a 0xbaa070c36d0116) (w 0xdcc353411182aa 0x11fc33c87c9097e 0xb840e484190356 0x514088812f00ae))) (q (q (w 0x4c2a3801303ba 0x242404a83a701c2 0xebc1c0808b028a 0xdb438081f30af6) (w 0x5143f7408b8036 0x18c412688d281c3 0x1fbc2af80b10ad6 0x384370827b04c2)) (q (w 0x1c74365873301f6 0x7cc045866b0e6a 0x22e1d7857b0e02 0x22c0fe857b0fdd) (w 0x1ef408940b18e02 0x10ac2f987ab11aa 0x38655b87df0f92 0x77408982850fd5)))) (q (w 0x38413a81c9056a 0x1df40cd81fd0d3a 0x15ec16a829f0cf2 0x6c1b6849b0946) (w 0xebc380808b03fa 0x1b8162 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133601133002782),(3,1990877),(8,5050924179499314521597346040217688),(9,1425561),(11,1982578),(13,133605831123119),(15,16309379102),(16,111612913737874),(17,1425454),(18,134156727967919),(23,601709891823448838970495361158),(25,91284894117785883143168038),(26,106664910053514),(28,279803768724178326555627741209),(31,1121499123901980838),(32,76171477058535298767003678),(33,9298280512273448853643),(34,100611824025647),(36,129207784399023),(40,1085496715363197073),(43,76171477058537498595442720),(44,85772108308513),(46,96768432398353),(49,12953518255),(52,105563586043937),(54,792729752423301265),(55,10551947467966604615705),(56,1062946278747152465),(60,7674638256168789745799),(61,36723858606824665919647665611294736520),(62,842259451780055118),(63,94904624852840169098043423),(64,15975704588691050037280),(65,16980516894),(66,16376553667),(67,1135039055814991953),(68,1499311),(69,133605831123130),(70,15348776533050320977952),(71,8117414157133615882380),(73,103366643605651),(76,133605830647955),(77,136352328261806),(78,7674710322558853513263),(79,106394622792095407274688544),(83,116560246309013),(86,71335294344860006166781981),(88,133605831123040),(89,1139539912032600202),(90,34458075653734221088358466),(91,139103993028765),(93,34458075608697675058839570),(95,96768433111184),(96,85772107784223),(99,5760432126540293277546574053056535),(100,136905372827824),(101,1139527267380641949),(102,12986944727088460570656),(103,1597487),(104,131957033410763),(106,792357796324581029849627746336),(107,11806704430571753766944),(109,547231159739103878495264227476),(110,7464550728467797665528642026471471),(113,6040182815),(114,534848132199730245746365169800),(116,123314123386405014953541657),(117,1012654900665982928595003195398),(120,4928935048016985983930494062166047),(121,5030631863653346994569982744510496),(124,1135043457753817181),(127,134156727820466),(128,37783212016547851070570576),(129,842259452384034894),(130,9298212957727469862959),(133,74961223181460147881050262),(134,6125535305539846956169048141152290),(135,10201727009),(137,136351656935452),(138,16912195614),(139,7362824205291480153206371719323709),(146,2974049),(147,136347495440417),(150,1134992873239355453),(151,10470162465),(152,12886179873),(157,12886081569),(158,1080966722422579231),(160,104581381609606656260014171),(162,1581239),(164,100059920646177),(165,10552375365456609140758),(166,100065222246431),(169,60486364449180741304786930597185806368),(171,9664413727),(175,111234162421339913628229664),(176,6899906540167461306523),(177,101167351906350),(178,1022419930287661190),(179,12766281934768450797660),(182,1819509228529057826),(184,9187573055920845275281),(185,7464223873908349414731395671326754),(190,76171181937625324805423134),(191,37783101309056312618377276),(192,309520072839559989372977274906),(195,139104933011676),(196,109417084915129649931599914),(197,1342130966160039946),(198,1630397080600928330),(206,842273191178453023),(207,1094470377432875087),(217,1657386792527667271),(222,129357461045743320324898842),(223,124258102993071),(227,105565397712943),(230,16712081603),(232,104576031436796394391986205),(235,623994322433080721045864177696),(237,13577312602188029632529),(247,1116998272919207993),(251,20771479611373918284407259527203119136),(252,133606435037354),(253,5111553491568580429718673435263008),(255,57491443542417847953778846112267100186),(258,1080992561818869838),(259,837770698042949747),(260,309519165923766794971609792538),(262,139104395854013),(263,1032515439619671655611281924127),(264,475423986966447242110038179871),(265,517249969341432039186687935647780430217282),(266,12482723887),(268,104580717175522187203534930),(269,309519165923766780676683456544),(271,264948790484262719457119920175),(275,76171182126824887666606110),(278,1139547611231699154),(283,2398346975798534291481),(284,114856808354456192248676430),(286,12953542831),(287,15772016785),(288,11806208973589042167833),(289,12765628834200420605963),(291,911194295558210286089262456862),(293,8966198577200288866382),(300,8762624943101504550179002905280590),(305,1414224295265525786),(308,70728875746898563090047008),(309,864787894874734625),(311,96768432398367),(313,8929066404873044705419),(318,76171182126821596446711838),(320,129205167054983),(321,8892380107049778143402),(325,792721505549164683),(331,12987070831177367224352),(335,15168036999),(342,240188176272918688670088126495),(344,139104597278907),(346,73449401725068867697614982),(347,1072112597759859491990472491039),(348,106115422748817),(354,12550611089),(356,15200626059232449781792),(359,111225787599529900205940815),(361,8855491099958440099870),(368,12953444518),(369,21763284487978060213207046),(373,12953444512),(374,12765583798203610259485),(376,1589821252104175642),(379,37783211921949166198521888),(380,133606434750602),(381,12765984654305782218780),(382,15168250022),(383,136905372598448),(386,6493974573458757091462),(389,15167963287),(391,14942159955973048975366),(393,12886147105),(395,1121528812595069073),(396,12175328513094859710474),(398,13691871370),(399,15705137290),(403,111230473644551594096467998),(404,16644980814),(405,136905372663992),(408,15704342575),(409,1900739),(416,9298239962829606625341),(420,1080992561818869790),(424,12802549347244810297376),(428,544757697290766380673826701452),(432,16107839632),(433,14295900304),(435,1080992561818869856),(442,72539386514019681718100000),(445,104580938887724695827374139),(447,2535548817783202240660741470543901),(448,133605831155925),(451,134704335896755),(456,869298093920854112),(458,869298093920854161),(460,792721505884709000),(471,139104530219221),(474,133603213631623),(478,119310703411353),(483,11677728847),(485,240188176272891670371462545434),(496,102816284008587),(497,12766061180315008196639),(500,131947905630289),(505,34156139369260889183739936),(506,37783211944481459865616416),(513,36574175444396339576037408),(515,1139523416203935892),(517,16242262243),(518,132504104689848),(532,37783211944482009621430304),(533,14020088509750865256508),(534,1085497268139327633),(545,106115422945456),(549,136905372139671),(552,109412398870107956041179215),(572,15906709713),(578,616566981956874076480680189984),(580,132503029661712),(583,9335174018564219273410),(594,134156727574675),(603,131947905556497),(611,1139544858425680038),(613,1179744),(614,131947905556510),(616,824255496415879217),(618,10552375305533225426966),(622,131957033476281),(638,14351864145614343323654),(639,1860046026913366058),(640,127556637876270),(641,8117436688325892325524),(642,1747451634491129890),(644,139104932995248),(645,1842027226665910306),(648,3547451),(651,16644489263),(652,309519165923712737481087778833),(654,869298093920813089),(658,72539681625894416395173928),(659,737327),(660,3547421),(661,3383583),(664,3514655),(665,3547423),(668,37783396411922745173442592),(670,3186987),(671,102816082608267),(674,13355929156955920621615),(675,106114617417881),(676,15975290227836303171606),(679,139103993348283),(680,1094493469995614355),(681,1135035756072149085),(682,3547439),(684,138544975421470),(687,3383611),(688,129758144512189),(689,1135009369000501275),(692,124804368777350),(698,3547457),(699,3318091),(700,34712057846538332384453968760861426198826306830402),(701,136905506963669),(708,1080944184179867760),(710,1053922586415644778),(711,34156139369251542462447686),(712,136355549823171),(713,16175136943),(717,1090000867430719627),(719,279803768724178326555694850080),(721,12953297041),(723,3514715),(726,15772025007),(729,6862837363796154212368),(734,16980541660),(736,16309379274),(739,83566038081560),(740,3416427),(748,29319698112943136233275424),(750,29319698112917294823981078),(754,1117024664151597254),(757,1117012018358452376),(758,12550815898),(762,13577312604388730871887),(769,9664462927),(771,34155991763780352463994912),(813,132506789003294),(828,16644489306),(841,819746951604134034),(844,16107044911),(846,138555109589116),(896,133605831123122),(901,1134987379708313724),(943,10551947470165694996502),(945,3383599),(946,12986944725439260139551),(947,11812593799),(948,1418687215110324256),(949,15938549891768062181424),(950,950360687183601812),(951,1059731987518848873676346228762),(952,3481963),(953,4868362679073686009366039065919628),(956,11806425149669892284448),(958,8965991420966902775942),(960,109962371203209),(961,132506990739631),(962,8560077448862814265434),(964,16175161519),(966,19647258443769736931311642),(969,127558516924591),(970,1121528813534503087),(974,1715924790516776992),(975,3514721),(976,10551974491763392094230),(977,1445708812874547232),(979,29319845686869884500394006),(981,3383643),(984,3416379),(985,80273610948698),(986,3121499),(987,7084207325725359611937),(988,80273610948704),(990,12550643851),(991,139102986444960),(992,100617126535338),(995,105563317608481),(996,16644489294),(998,12953444491),(999,106114617442461),(1001,100617260753046),(1002,3416445),(1006,14315123807345938333762),(1007,16644489246),(1009,106115422945458),(1010,103366643826827),(1011,1058448728581857446),(1012,500184299868763656465291255862),(1013,136352328237120),(1014,136355549462640),(1015,16644489312),(1016,1139547611231699122),(1017,133606502391978),(1018,12282364079),(1020,3383631),(1022,3416411),(1023,1135044010932404336),(1028,1134992872366907451),(1030,139103993299101),(1032,309514329630138468605683433504),(1033,80273610948686),(1034,85768349671451),(1035,12214255663),(1037,3481969),(1039,16912711773),(1041,3383659),(1044,4464548965583463874585),(1045,11806353092076122865689),(1050,12550799535),(1054,129207784136843),(1055,32342381569829139229523994),(1056,15906234538),(1057,102816284008618),(1058,1548463),(1059,139104060407983),(1061,139102985756733),(1063,1139531664621789362),(1064,122105197422654854925770786),(1069,96768768565387),(1070,7121289990348781879448),(1071,29319808829438023770046493),(1074,9150454358654328242328),(1078,15772434634),(1079,1121529914053034197),(1085,37783212016548400826384464),(1087,13356005721448725102666),(1092,873794546454290578),(1093,8892375597952794116272),(1094,10551803340134145040406),(1095,136349643333656),(1099,12987016787981637378080),(1100,616566981956874076480680198176),(1101,309517654397557380915957006361),(1102,1585381974309830688),(1103,623996740063539188497021026335),(1108,1058449279075868826),(1109,8117414157133615939729),(1113,1117024664151457990),(1114,846779546028187787),(1115,136905574195416),(1120,9298276039463033012434),(1121,19949416053143155257720838),(1123,1433766),(1130,104576695564619044209549341),(1132,29319845736440270149992480),(1133,9298276039462093471922),(1139,16980222109),(1141,16980345009),(1142,16712081616),(1144,1878069771875745884),(1147,12214755358),(1150,15906242735),(1153,1657421977235554384),(1154,106115489947808),(1156,8966135548799832473746),(1157,101167352111254),(1159,34155991687204313848217632),(1160,12765709898993713274909),(1161,1017922379652120710),(1162,7158178974346951868550),(1165,16644489390),(1169,1139532215182966941),(1170,12282363950),(1171,139104060407985),(1174,309519165923789295375412863002),(1177,2170445636063934492872013892542489),(1178,114857140314784724117061689),(1179,106115490054319),(1180,127558516916398),(1182,279806791223248859707182989344),(1184,8929061901822569136274),(1185,16175087817),(1186,106115221545117),(1187,16711958729),(1189,136905573728345),(1190,11585118260681968443421),(1191,1085484072456175761),(1192,136903761952962),(1197,9298280542513911275736),(1200,1179695),(1201,936845488912662575),(1202,1121523865061171353),(1204,11806479192865622130720),(1207,1089974476467519658),(1209,14942159963120948469778),(1210,102816619479187),(1213,10470252679),(1214,279806791223248854758038175773),(1215,12987070831177165439005),(1217,62871226962395530910769183),(1218,76171182126824894981734459),(1219,1425552),(1221,102816686727315),(1224,12885426223),(1225,136355549823142),(1227,1139543759182545066),(1228,1135043461848514738),(1230,1116998273120755879),(1231,6442835999),(1234,11142698173774585741350),(1237,12322906976431257542726),(1238,1053939631328673808),(1242,1058470169796796554),(1243,9335115465721481019580),(1247,12987016787981905813536),(1250,12765628834750780792858),(1254,12765628834200420999194),(1255,13355924648408021327914),(1256,16174768303),(1257,85772310077578),(1258,128103306305670),(1260,56825306493165181198278796),(1261,12885540897),(1262,139104395952285),(1263,12766200846878434131994),(1264,106115422945455),(1265,138554908754131),(1268,1012654900665982928595003260938),(1269,102815746990234),(1276,136903225057464),(1280,16308322334),(1281,1135044011537268920),(1282,103366643802259),(1283,85765866643483),(1284,136905574195384),(1285,139104932995265),(1287,7181434955),(1288,264946977058585753522872246294),(1291,1121528813534494894),(1293,16644980918),(1295,534848131166699065170480726152),(1300,786479),(1301,11806425149670160719904),(1305,138555110088899),(1308,15906300079),(1309,12766200791903456444442),(1319,309514329630138465305336471574),(1320,29319845686888028120154144),(1321,1032515439619671655611617468447),(1325,1139547611231649980),(1326,9187523502581048852632),(1327,12483518599),(1332,136905372819632),(1334,15772082351),(1335,12550791313),(1337,138546786983967),(1338,139104395952315),(1339,15906332826),(1343,11677589535),(1344,133603750527158),(1345,1121524412534620214),(1346,16712081597),(1348,131951059804241),(1358,16912449583),(1359,7527172408662136397973),(1362,131948912173103),(1367,623968932371345594671308480544),(1368,1134986277444886544),(1370,134702188167317),(1371,136355146809450),(1372,102258474082335),(1373,12765561280206010277919),(1374,79171280298015),(1378,1053947873034772511),(1379,105559626563617),(1381,128655746220065),(1387,940906974040006873023993561147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968083 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c02c828910c9 0x14e431440e18256 0x1faa088c63b0c72 0xbdc37541559052) (w 0x7bc08881550ea6 0x24e420684388223 0x4b20aac01304ae 0x66e3de899100d6)) (q (w 0xb9c212801d074d 0x3e40cd81108343 0x1ef400081fd01c2 0x8c0aa81a10efa) (w 0x7f4058801b0026 0x15ec24d84a30116 0xdb41c083af0e02 0x50200dc2d905aa))) (q (q (w 0x27c2d787ab0432 0x1ef440f867913a2 0xd941d08913004a 0x28cc46084bb0efa) (w 0x960fe80e10036 0x63c147884109f5 0xbc53a80f28117 0xb7c15d82e505ba)) (q (w 0x6c003808b1226 0x27e01281fd01c2 0x125c17285e5074d 0x2c600385bd05ba) (w 0x3ce31c84bf0c49 0x1adc358893d0d71 0x3e61d984bf0d5e 0xf6c32a82910569)))) (q (q (q (w 0x145c01180f90e4e 0xb5c45982df01e6 0x8040fe80c30162 0x6c003854f14ea) (w 0x27c01281fd01c2 0xafc15d810a804b 0x30c00d802505a2 0xe9a012c20103fa)) (q (w 0xccc042809f89ae 0x126a042c2bf0576 0x125c271409f813e 0x94c07cc09f072e) (w 0x30c20e8913047a 0x2582085c20103fa 0xd140fd41118516 0x7c41ba80730e26))) (q (q (w 0x1a6440f8111039e 0x4460ac80590046 0x110a0a0c06b03ad 0x14fc088828710ba) (w 0x109c218841909b2 0x24e411e8a5c8223 0xe8424d822d0222 0xbc026810b0736)) (q (w 0x2143be82dd0f7a 0x30c0128947005a 0x9610081fd0036 0x29bc017c02b143d) (w 0x1df41d287bd156a 0x4c199841d12ca 0x392026c3bf128e 0x1ef45378ab50056))))) (q (q (q (q (w 0x21ea015c01313c2 0x1624227834d07b2 0x16343d988130e16 0x13421384d90056) (w 0x80424d822d0946 0x274402483bf128e 0xba015c0250026 0x8f43de8a6f014e)) (q (w 0xac15f83a30efa 0x4c00d8947077e 0x22c460402b804a 0x29c0ad899d0eda) (w 0x1ef429f8a6f047a 0xbe009801b000e 0xaec5198a751165 0x1c017877d05a2))) (q (q (w 0x180a012c02b004a 0x94387801314de 0x1b8411d80d68057 0x14ac2b58a7f047a) (w 0x65440a80c10252 0x8043dc870f0f7a 0x1acc0158631015e 0x96012866b03fa)) (q (w 0x88c3e4823501f1 0xa34090402b83e6 0x258432480e7009e 0x156c298806f0252) (w 0x2bc035870d0056 0x5bc20e81fd000e 0x1aba015c139084a 0x171c0fe802b033a)))) (q (q (q (w 0x74100801b014a 0x8c17384251452 0xae012829f0026 0x1f7c32d8a5b064d) (w 0x1eac1e4402f884e 0x296c2eb8365022a 0xc443ef802f013e 0x400f8a01051a)) (q (w 0x28a401586670cd2 0x8c20e8425003a 0x9414f82e70026 0x19da00ec00703fa) (w 0x206c12387df0fe2 0x280418883d10b4a 0x7e33386690cd6 0xffc5588a6f0045))) (q (q (w 0xd3409f81db01ba 0x9621387ff0dda 0x1541a2831f067d 0xd0422683cb0fca) (w 0x13a4373813d04ea 0x941ec82cf0856 0xf443d585af0be6 0x17b407384270622)) (q (w 0x1ca41678722804b 0xf32012c427004a 0x154c562874106a2 0x17b407380250e42) (w 0xf343da8238804b 0xae386871b07b2 0x8c017c18f01ad 0x4a40ce806b043a)))))) (q (q (q (q (q (w 0x14cc3d589df027e 0x942f085d70aea 0x136416e87e30056 0x1c4a387f10862) (w 0x7c24e84a3057e 0xe8420e85ed01ce 0x213a012c4a106ca 0x65c17c4049851e)) (q (w 0x634136404d907a 0x207c2d2828d0ee2 0x1cb4188818107a2 0x1c3c39a872f06ce) (w 0x8bc012406f8e3a 0x10c426c804d00de 0x17b407380490976 0xe8c1d084a3083a))) (q (q (w 0x74250849d06ca 0xcfa00ec01b000e 0x7240ef81b106c2 0x4244898191006e) (w 0x1842010ca5f0042 0x182c306861d1022 0x7c02d802a804b 0x19dc4088660806f)) (q (w 0x1b72026c6690cbe 0x16c38686c71022 0x9401b804d0ac6 0x73c0ef813b1512) (w 0x1b1a01bc7cd0392 0x1be333870d01f6 0x107400180371225 0x7c035802a8007)))) (q (q (q (w 0x40200fc7f10862 0x19dc08a8671099a 0x1fc4218806b1402 0xc007402b884e) (w 0x128c1b2829f1112 0x127426c822f0fe2 0x109420e84310746 0x128415f836f0742)) (q (w 0xac0374003803a 0xd940018023003e 0x127426c822f0946 0x12841d0841d0746) (w 0x6404e4003803a 0x3c00980230556 0xc6c0c981a5034e 0xc2e081f9065e))) (q (q (w 0x251c16e849d09b2 0xe84212841d0036 0xe25082bf06de 0x64c0d383590c99) (w 0x7e423080ad066a 0xd2c05a40198b82 0x206c3b8847108a2 0x6041e883dd0b4a)) (q (w 0x641b3872d141e 0x1b2c39a872f01f6 0x1cac37b871d0e1e 0xc8401080030cd6) (w 0x10c426c82dd045e 0x1c24389470fe2 0xd9415f801d0036 0x1274251836f0746))))) (q (q (q (q (w 0x12841d0841d084e 0x1f4c04d822e8007 0x3ec4e64019828a 0x8341a283ca803f) (w 0x13ec1ed813301de 0x864ee84650226 0x206c44489030391 0xf2403585a50046)) (q (w 0x3dc461402b8622 0xf4421f806700d6 0x1eac4118243003e 0x17d42c785d70566) (w 0x44c14c84fb089a 0x1fb41a6802b07b6 0x2adc3e483110042 0xafc3f787df0cf2))) (q (q (w 0x109400c842706ca 0x661d183a1083a 0x6422f856109f5 0x12841b780031332) (w 0x11e44b14003800e 0x66401d87f30362 0x1d40ae40198b82 0x207c29c401f8246)) (q (w 0x4140cf8057025a 0x1044c18a9d003e 0x11340d881b708f2 0x8c0e38013000e) (w 0x2abc44f401f828a 0x4140cf81310002 0x8c0e38013103e 0x3c43634021828a)))) (q (q (q (w 0x1ac015c70d0e1e 0x2a740e781ed02fa 0xf4095815d0372 0x1c00f81210246) (w 0x8c0e38013084e 0x7e010804b028a 0x1c6431683d91051 0x2a74035870d0e1e)) (q (w 0x19d441486208043 0x9d4010866b022a 0x71c1cb84e3003e 0x6c05289d50032) (w 0xafc0bc8225001e 0x5d400983870046 0xdbc1018145084a 0xc0f983a1083a))) (q (q (w 0x1c1c385bd003a 0x2c200cc003003a 0x11a44c9822b0b22 0xf6c414401f88ca) (w 0x1c3c38c86490c5a 0x8c0cf81c70e1a 0x1f04010c1450026 0x9d414c81a7035a)) (q (w 0x1c256801f09f6 0x13641d28230803f 0x139201bc41f084a 0x107201dc39b0832) (w 0x89401d803d813e 0xde24d80370456 0x6c01b801f0975 0x7e00c849b0006))))))) (q (q (q (q (q (q (w 0x69c0d6894f017d 0x11a44c984fb041a 0x2a0417e82dd095a 0x7400f801b000e) (w 0x5ea01bc0190936 0xb7423184fb108a 0x11a442340419286 0xdc020817b0162)) (q (w 0x126c00d8007095a 0x242404a80051502 0xc00e8019003e 0x190c0778180806f) (w 0x1b2436b86cf0da2 0x1da413240418d8e 0x40208a0704d2 0xcfc0908345103e))) (q (q (w 0x1c0e481830352 0x211428e88fd063e 0x12e0bd825303ba 0x281c4c288090f19) (w 0x207c09882d30082 0x154422812080af 0x1c025896500ae 0xbe2025c23502f6)) (q (w 0x119c3c140578326 0x106401d80570096 0x192201dc39b02f6 0x1ac389871b125a) (w 0x4140208699140e 0x89a025c81f04fa 0x48413a812b0282 0x12c02a811b0a06)))) (q (q (q (w 0x12e00388c70046 0x8c155802d0139 0x3440d281a70026 0x12c2e082f900ae) (w 0xec20f843109b2 0x23044a382dd007a 0x2640488095006e 0x2a0448480050012)) (q (w 0x6424d84a3003e 0x6c00e800303e6 0x1618289608007 0x1c6c4ed81f70e29) (w 0x1bbc388870f0e26 0xaaa00cc06b042a 0x9440ee81c5034e 0x4c087401b8026))) (q (q (w 0x4ac08f8130803b 0xb609386ea803f 0x246a01bc06b0f91 0x45c43f403b83fa) (w 0x2adc1ec831102fe 0x1fb433c869d0f92 0x1024202803d8fd6 0x8f44e881df0996)) (q (w 0xac40fe803b106a 0xee0038003092a 0x454025c05b1561 0x15c17883fe80af) (w 0xadc3b540578622 0x1ca435887230dbe 0x1d609d80570cd2 0x1d4337805b1359))))) (q (q (q (q (w 0x178203ac1cf03fa 0x1c5436e8475056e 0x199c357871b0496 0x7f42658a8900ea) (w 0x10240ef813b039e 0xac441a823d13a2 0x39c0038003092a 0x1024001407584e2)) (q (w 0x16bc1098296810b 0xd4c296852b0faa 0x2bc3d3812906aa 0x92c38a862d07b2) (w 0x1c3438886af0e36 0x22e24386670dde 0x1ac11385a30001 0x22e4b084c50116))) (q (q (w 0x22c09582b90f8d 0x222a045ca2912c2 0x10c41db825303d6 0x21404588b71412) (w 0xec03a80130046 0x7f4160827101ce 0x1c00184950562 0x273c09283fe8077)) (q (w 0x19e43e48ab707b2 0x1fbc1a280e10d3a 0x62203ac0c90902 0xaac01e408b954a) (w 0x62204cc2570fde 0x57c2bc409b80d6 0x175c2f983ff052e 0xf642e688230f3e)))) (q (q (q (w 0x1c6c38a82050312 0x1ac377870d0e22 0x26fa04ec4c5090e 0x45433889cf024a) (w 0x27433386691402 0x1f1c15c810e813b 0x264514809d0256 0x694009802300ea)) (q (w 0x60c0cb818f0356 0xac40fe84050076 0xee0038003092a 0xf403ac94b0021) (w 0x101412980010422 0xf60018131103e 0xf404cc8450025 0x1254158827503fa))) (q (q (w 0xec143828d000e 0xdc000403d8006 0x11fc14180130046 0x7f401e80c90902) (w 0xa340da81ad04ce 0xc20480030076 0x6a40d28004806f 0x128c0a0827504da)) (q (w 0x94c0ac800100ea 0x207c04280130046 0x17b44bd80070092 0x63c4214005806e) (w 0x2972002c037000a 0xd8c00981a51116 0x23b40b889d104da 0x1c8a01dca850862)))))) (q (q (q (q (q (w 0x206c12c89cf01ba 0x14bc29985530b92 0xd1409487a70a5a 0xb741d3833f0152) (w 0x10d42518493095e 0x1c52e84e3084e 0xf611384050582 0x155441189a50115)) (q (w 0x108c2dd85af02de 0x127c1a284d70802 0xea44a88397067e 0x4c0118253007a) (w 0x60c0c781ab0352 0x59418f826d05ce 0xec00287bd051a 0x17b407384050582))) (q (q (w 0x21400380370092 0x136c07f40058006 0x10d42d187728077 0x127c26f810706da) (w 0xb042f68007094a 0x6a40d587e5063e 0x1f8c01d828704da 0x108c0498692807b)) (q (w 0x208c04d4075874e 0x41a283ff0b5e 0xb740b2833f103e 0x136403a82e505ce) (w 0xec01e8493095e 0x6ac0d481a50192 0x1f94136831f0306 0x1f8c14380230026)))) (q (q (q (w 0x10141608005047a 0x1c01b80490bda 0x9b2002c003010a 0x4ea01ec287120a) (w 0x4ac01e87c7058a 0xe9c1c584ba807b 0x7141b7841b093e 0xa340d6810713a6)) (q (w 0xc0c783e104da 0x246c2f680070092 0x1601b803d000a 0x82201ec3c70e1d) (w 0x1cbc13a828d103e 0xf40c789d104da 0x1c3c38e85ed01ce 0x1cb400380490e6a))) (q (q (w 0x160428037000a 0x86c38c88990e29 0x1c6c316812d1052 0x71c4cf806b0e26) (w 0x58400980230002 0xed40b2881f0262 0x1242f68005028a 0xc0428007006e)) (q (w 0x6244df837a800b 0x14ac3fe85c90b5e 0x104054814b0a5a 0x137c1b784a3074e) (w 0x106c00781830b26 0x7243e68767082e 0x24dc12b803b05c2 0x101416088450002))))) (q (q (q (q (w 0xc0ee8005028a 0x105c2724037903e 0x6e1df801b04a2 0x1f3400780d30aa1) (w 0x18c00182c105d6 0xee001841b02ee 0x1061cb83b911b5 0x1040ee803b0395)) (q (w 0xde00180370036 0x208c4e7818300b9 0x18141a783ff0b5e 0x199c3348a01022a) (w 0x1854499860a8077 0x12c02d86090c02 0xd1447684b68083 0x183c1ec80af0f4e))) (q (q (w 0x1abc38d806f0c5a 0x95c01d81570082 0xa4c1ca8547128a 0x5140028405006e) (w 0xe4201bc00303ba 0x6c3f740418526 0x1b2c020881f04d2 0xc0ee85ad006e)) (q (w 0x1f2200dc005028a 0x11340c481eb0192 0x6140a28545139e 0x18b405784d4806f) (w 0x2ea020c6670d5e 0xffc06680fd05e6 0x45451d8297043e 0x104035866d0cee)))) (q (q (q (w 0x173429985a70f3e 0x28a40a280370b9e 0x149c24382150662 0x8c2048037880a) (w 0xc00d80418026 0x1f3c00e401b800a 0xaba00ec12b0b46 0x7409781e90132)) (q (w 0x2024c01b0256 0x74024804b8182 0xbac009401b8036 0x126095801d0096) (w 0x95c00882690d95 0x106c1d383a901b2 0xbac42282e1126e 0x126424a81dd0b5a))) (q (q (w 0x1410180950006 0x207c024801b028a 0x12400280030082 0x8c22480368023) (w 0x6dc02a81c9063a 0x140c0a882a90352 0x44149811d0242 0x2404b80910092)) (q (w 0xc003801b0406 0xe9a008c145000a 0x95c06c82e501a6 0x124c25882ab05ba) (w 0x13e452d84690362 0x4414a87bf09f6 0xc1608007028a 0x6e47e84fa8023)))))))) (q (q (q (q (q (q (q (w 0x23ac0038013108a 0xac36e4037800e 0x92015c6670e36 0x4ec0158a8900b6) (w 0x1b9407d8056804b 0xae09d86c10dbe 0x1ca42b180570e8d 0x9601284ca8083)) (q (w 0x9433584cd0099 0x73c0f081df0276 0xee01d866a804b 0x146439180c90cf1) (w 0x1c8436486df0c22 0x1b1c52986dc8093 0x16c2d980568097 0x13452986ce809b))) (q (q (w 0xffc2d8804b0056 0x1c6a015c04907b2 0x132c038802b0082 0x60c41f402b8076) (w 0xc4413d80fb0392 0x1cd4365872d0dc2 0x22aa01dc71d0e1e 0xc4417d80e7029e)) (q (w 0x1b92020c8d5138a 0x12c02086cf14a6 0xffc2d785b10f56 0x1f5456b404187b2) (w 0xffc33c85b10192 0x47c42d85688093 0x1360a7804f011e 0x59c02080490d91)))) (q (q (q (w 0x1061ff85af0f56 0x1944508822106fd 0x1bfc39c86850e82 0x1261a686d10d72) (w 0x14b4446821d12d1 0x1b7402586490ada 0x21c02486af0d8e 0x1041a2848107d2)) (q (w 0x207c012802b0076 0xb4c0b887de8083 0xac3b3804d0082 0x132020c025080a) (w 0x12609d81310ece 0x1f2455b83110875 0x23f4020404d8cf2 0xdc01280070092))) (q (q (w 0xc00280110026 0xc2048013108a 0x16b447e802a806f 0x261c0878405004a) (w 0x4401b80050006 0x188411d889a8057 0x19dc08a865f0cc2 0x19dc1a4866b0cba)) (q (w 0x208c228804a8083 0x8da024c5af0b62 0x1b1c36e862d04f6 0x13fa025c6af00de) (w 0x293c2b587210f0a 0x9ec11d80af1056 0x18cc0bf862e80ab 0x1ac40bf86b680af))))) (q (q (q (q (w 0xd3413d805700aa 0xf6402489be80ab 0x293a024c6c90d9e 0x1aa436f8629015e) (w 0x12c1a6804900aa 0x2bc2a485ce80ab 0x1b5c3a3863b139e 0x15e38d87290d7e)) (q (w 0x1d0405783d91421 0x1b4435c86350e46 0xec02b804b00aa 0x105c0c185930082) (w 0x4420281cb0392 0x77c2d68005006e 0x12a01dc0030056 0x19c2020ca7300d6))) (q (q (w 0x18843ef803902e2 0x199c32e81150cc2 0xec0118a290082 0xdc18980050056) (w 0x61c48d402b8022 0x11340264039800e 0x9d429684fb0b92 0x3ec05782370ebe)) (q (w 0xee33c86d50d7a 0x44c0ef82990035 0xab402d83db0c12 0xec1d984bf0d4e) (w 0x19e455b87eb0622 0x1f24202840901e6 0x61c3ef80390626 0x4401b802b0006)))) (q (q (q (w 0x61c3f78007000a 0x249a00dc0070056 0x8c015c7f51472 0xac53f40379452) (w 0x192201dc0070073 0xb22010c02104f2 0x11342a288230492 0x277414c871509f6)) (q (w 0x1c4c36e80230042 0x1014204803b0056 0x8600381870626 0x61c01080390e31) (w 0xe43634021800e 0x8a010c0070042 0xac26686710806 0x1984000867513ba))) (q (q (w 0xdc0c383130042 0xec3164001800e 0x19d2000c0010c42 0x5fc4148671090a) (w 0x19843108a0104f6 0x19ac33b81150cbe 0x1e18986670cd2 0x83c035808d0045)) (q (w 0x9ec24287270e32 0x73c00c89248043 0x2042fe401981e2 0x8400c8ad70e46) (w 0x940e5401984f6 0x96011802182ea 0x21ba00cc019038e 0x29fa015c317076e)))))) (q (q (q (q (q (w 0x641ec870d0042 0x1b44015860a8033 0x1b1c36a804900b6 0x102420282c10032) (w 0x6454e80248033 0x14e41ec80e28033 0x71c54e8ab904f6 0xc4c00c80210046)) (q (w 0x28a40124007800e 0x4a000c001000e 0x6c00080078112 0x600180050022) (w 0xe38683d90e35 0x1b72002c0270731 0x7c2008c64904f2 0xbfa00cc1af00e6))) (q (q (w 0xb8a00dc0c90672 0xf2400a803106d2 0x1fe43d58343138a 0x400b40158622) (w 0x3a2010c4c10003 0x13741d3402581d6 0x2243474027882a 0x24d44b4402b828a)) (q (w 0xf5c3ee403184f6 0x71c015403787aa 0x1ac04480228057 0x7600e80588073) (w 0x1aba01dc1df0275 0x121c20540418982 0x12e243859a8093 0x2502026c48712b5)))) (q (q (q (w 0x170400b4055890e 0x166243827280af 0x286a02ec4870651 0x2a0400b4063890e) (w 0x1c6243896e802f 0x280a039c48713c5 0x121c4cb4075890e 0x5417789aa8103)) (q (w 0x113c2d783f30ff2 0x1ae435b86bf07fe 0x19ec35986af0d62 0x47a00ac4c10d56) (w 0x1762042c08f0212 0x63c0404087869a 0x1eac48886b08103 0x25fc21485af0916))) (q (q (w 0x20435f828507ca 0xefc06086410752 0x22e03186b30cba 0x22e045823d0d51) (w 0x22c046c8170045 0x19041ed86b08117 0x3b406387a0811f 0x14cc29482a30cba)) (q (w 0x23c1fe85bb0aea 0x51c03183bf0c4a 0x1a9c32082790752 0x18a047c6b30116) (w 0x17aa049c6ad12a2 0x79450b409585ae 0x25f4357409b8036 0x12404d86b90d62))))) (q (q (q (q (w 0x50c04586a70d6e 0x1ab44a886410d66 0x23e04786a900c6 0xbb40c1830d0891) (w 0x16bc28887ab04ca 0xf6c24883fd0b76 0x117435880f510be 0x50c04586a70752)) (q (w 0x18c4a886410d66 0x1972047c08f0d5a 0x10a4288848d129a 0x9fc4bf83e50b76) (w 0xea40a1808f0d7e 0x1acc04586a70c82 0x23e1df80628117 0x8a045c08b0c4a))) (q (q (w 0x1ae41868a2b0fd2 0x1aa4245889911b2 0x9d414483f509de 0x16ec2ba806307b2) (w 0x26e14b85b10faa 0x1972029c05300ed 0x27632086b30266 0x1da04fc1490d51)) (q (w 0x168c35440a5866e 0x27409587ce814f 0x29a04fc013013e 0x189404e865d026e) (w 0x4d432e409d813e 0x27c312809d0c12 0x10dc1ad842c813b 0x27c49189dc813f)))) (q (q (q (w 0xa040b2409f88ca 0x2a0a053c9b51152 0x12420e8427059e 0x22d440d80a70d6e) (w 0x27414b809b0b6a 0x1afa04dc6b10d5e 0xea41cd809b0102 0x20604686b30116)) (q (w 0x252045c1e70035 0x20604780930102 0x12440d9884b04c1 0x16ec28883d1010e) (w 0x16d440d85af0f56 0x9d41314087912e 0x1adc22e84fb0892 0x1afc043830d0622))) (q (q (w 0x1ad41e983d9006e 0x16ec28886a70d56 0x992043c09d112e 0x2aec4e284910316) (w 0x13f4187854b010e 0x16bc05585110f56 0xd3444b85dd0b76 0x19c030808b0d72)) (q (w 0x1aac33d86af029a 0xefc31280fb013a 0x6ec32e80810d4e 0x2341d486b30126) (w 0x272040c0630d62 0x1ac37740878982 0x224348408b8cc6 0x22601086ab0116))))))) (q (q (q (q (q (q (w 0x86010802b0d51 0x22e04480ab13d1 0x1664da883d00b1 0x2361ec87a312d1) (w 0x13f2047c089061d 0x2244b940938112 0x26e04480e8812b 0x9201bc089006d)) (q (w 0x4fc33840258112 0x51401540898dce 0xffc1eb809a8057 0x4fc32f409b8eca) (w 0x4fc37640a78d82 0x93c06f40ad8cee 0xb404e83bf017a 0x15c09584bd0982))) (q (q (w 0x1f1c05182091596 0xc7405683d900d2 0x82016c2db0012 0x2b4053802d04f6) (w 0x1e402387b6805b 0x1a43e3812b00ee 0x5c00740698276 0x6fc43681a2802f)) (q (w 0xaec2b484c10d5a 0x68a03bc00f057a 0x1dc00b81bf00ae 0x3c15e82bb0ad2) (w 0x6fc0678022802f 0x15e2b4800f0576 0x5c15d818f1225 0x5e02b8569001e)))) (q (q (q (w 0x15e1e984fb0229 0x199c1a784890999 0x10c4041807480ef 0x26ac0e0803280eb) (w 0x5cc16182ef02a6 0x142c28285d30a7a 0x4340098621048a 0x82c32c866d0376)) (q (w 0xe740b18475054a 0x19c4303842709ca 0x425e867500ea 0x15542ba86670cd2) (w 0x206c2d787f90b76 0x85c33583ff0b6a 0xce11a81450cc2 0xcc03ac2a70055))) (q (q (w 0xffc2dd857511ee 0x73c335800100ee 0x6b40d8805680ef 0xa6431e407780ee) (w 0x26fc22683db00ae 0x15cc40d879f08ea 0x1e633586690ae2 0x2760248947091d)) (q (w 0x15c1e9845f08d2 0xa9415382750066 0x23dc25e867500f2 0x40418671099a) (w 0xce33586670cca 0x15e330814511ed 0x2019c0010066 0x1fd447b405780ae))))) (q (q (q (q (w 0x433881d50046 0x20c03b803300ae 0x15e03b87f48067 0xd14251879d09d1) (w 0x32417f88b7089a 0x12f433a8317076e 0x15c01181d30c0a 0x156403b86650002)) (q (w 0x198401986770cd6 0x13443384057828a 0x1dc0a2866100ae 0x6c4a888b680af) (w 0x402b88f680f3 0x1134478856c80af 0x1e406482a70946 0x199400088f70056))) (q (q (w 0x19dc335855900ee 0x20e11a80570066 0x16ec47b857500e9 0x8d40418671137e) (w 0x12f433a80570cce 0x433580330ab2 0x9d402187e480eb 0xfc1528179001e)) (q (w 0x16ec32f85751316 0x19a433283ff1022 0x19dc25e867500ae 0x1d433580330ab2) (w 0x3e00088f70056 0x3c1a282ff0999 0x19ac03b84bd0cea 0x105c3f3400f8002)))) (q (q (q (w 0x2544195403380b2 0x9c200dc1cd0036 0x1aba021c1a5035a 0x124260805d0f2a) (w 0x131a02bc0010f12 0x14fc48a405982ea 0xc102889b0d8e 0x136431680590e36)) (q (w 0x242c3e98235049e 0x12414f87930616 0x5d402e870f0de2 0x426086af0056) (w 0x426086af14da 0x81c29f803480eb 0x1d203bc0010462 0x60c059405780ae))) (q (q (w 0x1fc13284070e26 0x7cc00480970122 0x1b1c386823300aa 0x11241e983e280ab) (w 0x614389845f101a 0x1540b781c30306 0x15ac3b1855f0f56 0x21440b68245054e)) (q (w 0x4413d82770e36 0x1140a286810e22 0x1b1c03784c10d5e 0x3c38680130c5a) (w 0x1c3c02b80230002 0x2aec1aa803680eb 0x98447684910e2a 0x1c44152856b0abe)))))) (q (q (q (q (q (w 0x1c5201bc34500ba 0x20e0e781d505fe 0x1e7c04d8345006e 0x24c03a876f0b4e) (w 0x2a4055808b012a 0x11402e86810e22 0x1b1c03784c10d5e 0x438680130c5a)) (q (w 0x3c02f80650e1e 0x1de201bc0570046 0x112c38a8207046a 0x15ac29687b100aa) (w 0x1c6c0a280110a56 0x4a429881bd04f6 0x13043578045006e 0x4c363806f00ba))) (q (q (w 0x3c38780570046 0x10d406540558002 0x8a427184e50966 0xf5c18c408b873a) (w 0x7d455d83d100fe 0x1d42bb809506d2 0x9ec38d80550116 0x1ec43fe81bd0022)) (q (w 0xdc094852d0a62 0x17434086f100be 0x13043578045028a 0x3c38686c700de) (w 0x1c3c02b80230002 0xd9400183cc8023 0x1242188027016e 0x89417384250846)))) (q (q (q (w 0x27ac13680e70206 0xa34387870d0002 0xe37887bd006a 0x10944ba82e7002d) (w 0x65c0e1804902de 0x43de80030306 0x5e3d587630046 0xf3c09483230049)) (q (w 0xf6c07783fd07fe 0x1e7c2b587ab0a56 0x60c4f540258ae6 0x5bc0bc81c30206) (w 0x1d8c0118017007e 0x3240d58002802f 0x73c0ea87150036 0x1eac0128649002e))) (q (q (w 0x1a04388870d0ad6 0x11400880130c5a 0x3c02f80650e1e 0x40a001c0570046) (w 0x1cc1c58a770342 0x253c06480790092 0x20c38a8051013e 0x8d41538779039e)) (q (w 0x11400886f10002 0x15c01189610e1e 0x5e403e40178006 0x4400b803f1316) (w 0x1e044db8018802f 0x10c06a804b128e 0xa2c0d681b103da 0x4401186f10002))))) (q (q (q (q (w 0x204c02b801302b2 0x4401f898b02f2 0x15c0118961028a 0x1c52008c0170006) (w 0x1de40e7812d0a12 0x4411a82a70546 0x8c0228003002e 0x402e870f00ae)) (q (w 0x272001c0010082 0x46000880d11ce 0x5e0018039001d 0x1a9a00cca8314b9) (w 0x73c2608969106a 0x2ac047401b854e 0x9043af816d00ce 0x73c0ec88350d4e))) (q (q (w 0x8d43bc82a70046 0x9603084c10cf6 0x1ab44db81a704dd 0xa7400d402793f2) (w 0x8c01386bf09da 0x11e423b81cf03aa 0x138c27284a3084e 0x14cc40d87d5004a)) (q (w 0x16ec2da85b10aea 0x1304040806307fe 0x44320401b869a 0xf4c1ec83db0d7e) (w 0xc007801b004b 0x20414d80190d5a 0x4260801700c6 0xa6c129401b818a)))) (q (q (q (w 0x1a9a013c0c5002e 0x1f5401180310066 0x16c40e781d50aea 0xffc30380150b76) (w 0x20403186bf07b2 0x109c1a6846d0982 0x5340e780528063 0x19040ac83db0c0e)) (q (w 0xc425982dd11ce 0x138c2728427086a 0xa6c00c801b004e 0x18c0628003001e) (w 0x130400b80810d5a 0x8fc01140198002 0x5400dc06b029a 0x1afc1ec846d069a))) (q (q (w 0x72449c40158982 0x32453481ab0092 0x5435c8a8303d6 0x1304031800f0006) (w 0x248c00840278002 0x8f4353897d0c82 0x12435b894714fe 0x1ae4000800f0d5a)) (q (w 0x9c00d80031416 0x5c03180190042 0x42608003001e 0x16426c80768033) (w 0x1ac200dc1750f26 0x6400084c1002e 0x5d401f8206802f 0x3c53f80198002))))))))) (q (q (q (q (q (w 0x12f439e80218006 0x400b84c10d6a 0xc035800e804f 0xd340e7890e8063) (w 0x1e240c987390f82 0xc4011801b0092 0x103c0018027046a 0x12f439e802b0df6)) (q (w 0x400b84c10d6a 0x1e7c44e88ec8037 0x13a41f985fb0a4a 0x1cf400d873f07b2) (w 0x5ac16382cd0e3e 0x103c20882cb02d2 0x425e80170826 0x93c00c40178006))) (q (q (w 0x73c52840198026 0xd1427d80c907a6 0xac4768a8508ca 0x140200dc021046a) (w 0x248c2cf82e5086a 0xac001801107a6 0x18d401082350c56 0x9e00c80170036)) (q (w 0x8c30081df00d9 0x187c1ed859f00b6 0x6c31a802702b2 0xac0a28003001e) (w 0x5c01082350c5e 0x15d4017401b8032 0x2342dd80230c4e 0xf641a689bf0b3e)))) (q (q (q (w 0x189c4e88a7e8047 0xf640118635090a 0x8411a801b0c76 0x3c01580190c5e) (w 0x444780170006 0x1892003c007002e 0x1ab4012401b8982 0x403184c10d62)) (q (w 0x53411f86b68043 0x2dc353402383a2 0x251c0ff804901f6 0x1904008892305d2) (w 0x1ad433d80130046 0x130403186b10d5a 0x841ff85b10ffa 0x3c00180170036))) (q (q (w 0x164a008c0070002 0x18c00a86b91506 0x4c00884c10d62 0xc00b80070036) (w 0x1ae2008c001001e 0x4c0f3806305fe 0x182400080170036 0xd3435c8345069e)) (q (w 0x130400380030022 0x1fd435940078002 0x4600380010982 0xc00881df1579) (w 0x1c01e8007001e 0xc4c0a280868007 0x1acc00c8732800f 0xc00384c1097a))))) (q (q (q (q (w 0x77409d40078002 0x2814009400f83be 0x1edc0ef80048023 0x4c09581310276) (w 0x5144828070800b 0xc000812b000a 0x4ba008c011000e 0x4445a81310572)) (q (w 0x4600980030256 0x3e095800f055d 0x5600180130076 0x3c09d804f0261) (w 0x95200bc0030026 0xb404487d3009a 0x41de83ed01b6 0x25c07389db158e))) (q (q (w 0x1ec014892313b2 0x4ec05080150172 0x4ac0088017010a 0x3c0988005001a) (w 0x29400180070026 0x4c40958017010a 0x44009800f0276 0x2a7a000c0150006)) (q (w 0x46400f83370052 0x11c42d806904d6 0x54000800b0012 0x4ac00781310276) (w 0x26400980070006 0x400e83128003 0x3000e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h59 h79 h86 h90 h95 h107 h111 h115 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have good : Claims4 f s1968083 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1280,(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨(R u1 Z411 1),Z1512,(R (R Z2909 u119 119) u128 128),(R Z3993 u103 103)⟩,⟨Z639,(R u98 Z1836 98),Z3319,Z4096⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),Z3639,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u59 Z1357 59),(R (R u115 Z2644 115) u123 123),(R Z3919 u79 79)⟩,⟨Z486,(R (R Z1628 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z4031⟩,⟨Z722,Z1905,Z3439,(R Z4128 u109 109)⟩,⟨Z1069,(R u111 (R u107 Z2207 107) 111),Z3733,Z1069⟩⟩,⟨⟨(R u65 Z239 65),Z1406,(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R u107 Z558 107),(R u98 (R u65 Z1695 65) 98),(R u63 (R u59 Z3031 59) 63),Z4050⟩,⟨Z789,(R u7 Z1962 7),Z3498,Z4158⟩,⟨(R u7 Z1141 7),Z2265,Z3773,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1470 u31 31) u61 61),(R u86 Z2789 86),(R Z3966 u79 79)⟩,⟨Z615,Z1753,(R (R Z3119 u123 123) u128 128),(R Z4070 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2061 u103 103) u112 112),Z3591,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u86 Z1212 86),Z2341,Z3832,(R u86 Z1212 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1290 18),(R u115 Z2525 115),Z3901⟩,⟨(R u1 Z423 1),Z1529,(R u59 Z2914 59),Z4013⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1840 98),Z3327,Z4100⟩,⟨(R Z1044 u22 22),(R u98 Z2154 98),Z3654,(R Z1044 u22 22)⟩⟩,⟨⟨Z185,Z1375,Z2664,Z3925⟩,⟨Z512,Z1649,Z2978,Z4035⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1917 34),Z3458,(R Z4132 u109 109)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2223,Z3741,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1413,(R (R Z2750 u119 119) u125 125),(R Z3949 u103 103)⟩,⟨Z581,(R u34 Z1723 34),(R u59 Z3074 59),(R Z4055 u109 109)⟩,⟨Z795,Z2016,Z3521,Z4162⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3803,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z319 7),Z1479,(R u86 Z2799 86),(R (R Z3971 u79 79) u109 109)⟩,⟨Z619,Z1799,(R (R Z3198 u61 61) u64 64),Z4076⟩,⟨(R u18 Z893 18),Z2083,Z3613,(R u18 Z893 18)⟩,⟨(R u86 Z1222 86),Z2374,Z3856,(R u86 Z1222 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u18 Z1305 18),(R u34 (R u18 Z2560 18) 34),(R Z3908 u109 109)⟩,⟨(R u65 Z440 65),Z1536,(R u59 Z2928 59),Z4020⟩,⟨Z694,Z1866,Z3339,(R Z4106 u103 103)⟩,⟨(R u86 Z1052 86),(R u98 Z2161 98),Z3682,(R u86 Z1052 86)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1392 u95 95) u123 123),(R u115 Z2678 115),(R Z3931 u112 112)⟩,⟨Z520,(R (R Z1657 u95 95) u128 128),Z2997,(R Z4040 u109 109)⟩,⟨Z780,(R u98 Z1936 98),Z3465,(R Z4138 u112 112)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2241,Z3759,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z288,Z1439,Z2761,Z3957⟩,⟨Z594,(R u98 Z1730 98),(R u59 Z3081 59),Z4061⟩,⟨Z815,Z2021,Z3538,Z4166⟩,⟨Z1187,(R (R Z2302 u47 47) u61 61),Z3813,Z1187⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1497 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨Z625,(R u34 Z1803 34),Z3220,(R Z4080 u103 103)⟩,⟨(R Z941 u51 51),(R Z2115 u109 109),Z3617,(R Z941 u51 51)⟩,⟨(R Z1233 u84 84),(R (R Z2378 u109 109) u112 112),Z3868,(R Z1233 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u59 Z1345 59),(R u115 Z2630 115),Z3915⟩,⟨(R u65 Z450 65),(R u86 Z1546 86),Z2958,(R Z4025 u112 112)⟩,⟨Z718,Z1875,Z3412,(R Z4112 u103 103)⟩,⟨(R u86 Z1059 86),(R u107 Z2198 107),Z3703,(R u86 Z1059 86)⟩⟩,⟨⟨(R u65 Z226 65),Z1399,(R (R Z2699 u84 84) u114 114),Z3938⟩,⟨(R u107 Z542 107),(R u34 (R u1 Z1669 1) 34),(R (R Z3016 u90 90) u114 114),Z4046⟩,⟨Z784,(R u98 Z1943 98),Z3491,Z4145⟩,⟨(R u86 Z1126 86),(R u107 Z2253 107),Z3763,(R u86 Z1126 86)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1446 u84 84) u90 90),Z2781,(R Z3961 u79 79)⟩,⟨Z610,(R u98 Z1736 98),Z3112,Z4065⟩,⟨(R (R Z826 u79 79) u112 112),Z2053,Z3560,(R (R Z826 u79 79) u112 112)⟩,⟨Z1200,Z2332,Z3827,Z1200⟩⟩,⟨⟨(R Z404 u71 71),Z1503,Z2897,Z3981⟩,⟨Z633,(R u98 Z1826 98),(R (R Z3226 u125 125) u128 128),(R Z4086 u112 112)⟩,⟨(R u115 Z963 115),(R u34 Z2126 34),Z3632,(R u115 Z963 115)⟩,⟨Z1260,(R (R Z2456 u47 47) u64 64),Z3877,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1282 u81 81) u90 90),(R Z2461 u64 64),Z3896⟩,⟨(R u1 Z415 1),Z1513,(R (R Z2910 u119 119) u128 128),Z4007⟩,⟨Z650,(R u98 Z1837 98),Z3321,Z4097⟩,⟨Z1023,(R u98 Z2148 98),Z3641,Z1023⟩⟩,⟨⟨Z150,(R Z1362 u31 31),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3922⟩,⟨Z498,(R (R Z1629 u31 31) u64 64),Z2965,Z4032⟩,⟨Z723,(R u34 Z1906 34),Z3445,(R Z4129 u109 109)⟩,⟨(R Z1075 u81 81),(R u111 (R u107 Z2209 107) 111),Z3735,(R Z1075 u81 81)⟩⟩,⟨⟨(R Z244 u71 71),Z1407,Z2732,Z3945⟩,⟨(R Z559 u79 79),(R u34 Z1719 34),(R u59 (R (R Z3042 u43 43) u51 51) 59),Z4051⟩,⟨Z790,(R (R Z1979 u47 47) u55 55),Z3500,Z4159⟩,⟨(R (R Z1151 u31 31) u55 55),Z2269,Z3774,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1471 u31 31) u61 61),Z2793,(R Z3967 u79 79)⟩,⟨Z616,(R (R Z1770 u43 43) u51 51),(R (R Z3120 u123 123) u128 128),Z4071⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2062 u103 103) u112 112),Z3594,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1216,Z2343,Z3848,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1299 18),(R (R Z2539 u81 81) u114 114),Z3902⟩,⟨(R u1 Z424 1),Z1530,(R u59 Z2915 59),Z4017⟩,⟨Z671,(R u98 Z1841 98),Z3328,Z4102⟩,⟨(R Z1046 u22 22),(R u98 Z2157 98),Z3661,(R Z1046 u22 22)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1381,Z2665,Z3927⟩,⟨Z513,(R (R Z1654 u95 95) u128 128),Z2989,Z4036⟩,⟨Z777,(R u34 Z1918 34),Z3460,(R Z4133 u112 112)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2235,Z3745,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1426,(R (R Z2752 u119 119) u125 125),(R Z3951 u109 109)⟩,⟨Z586,(R u34 Z1724 34),(R u59 Z3075 59),(R Z4056 u112 112)⟩,⟨Z796,Z2017,Z3524,Z4163⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2298 u47 47),Z3806,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z320 7),Z1490,(R Z2800 u114 114),(R (R Z3972 u79 79) u112 112)⟩,⟨Z620,(R u34 Z1800 34),(R (R Z3199 u61 61) u64 64),Z4077⟩,⟨(R u18 Z898 18),(R Z2088 u43 43),Z3614,(R u18 Z898 18)⟩,⟨(R u86 Z1223 86),Z2375,Z3860,(R u86 Z1223 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),(R Z3909 u112 112)⟩,⟨(R u65 Z443 65),(R u86 Z1540 86),Z2946,Z4021⟩,⟨Z695,Z1867,Z3341,(R Z4109 u103 103)⟩,⟨(R u86 Z1053 86),(R u98 Z2163 98),Z3684,(R u86 Z1053 86)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1393 u95 95) u123 123),(R u115 Z2679 115),Z3935⟩,⟨Z524,(R u34 (R u1 Z1663 1) 34),Z3003,(R Z4041 u112 112)⟩,⟨Z781,(R u98 Z1937 98),Z3467,(R Z4139 u112 112)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2242,Z3760,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1441 u84 84) u90 90),Z2767,Z3958⟩,⟨Z597,(R u98 Z1731 98),Z3085,Z4062⟩,⟨Z817,Z2025,Z3542,Z4167⟩,⟨Z1190,Z2329,Z3817,Z1190⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1499 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),(R Z3978 u79 79)⟩,⟨Z627,(R u34 Z1810 34),Z3222,(R Z4083 u109 109)⟩,⟨Z960,Z2117,Z3618,Z960⟩,⟨Z1235,(R (R Z2379 u109 109) u112 112),Z3873,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u59 Z1350 59),(R u115 Z2636 115),Z3916⟩,⟨(R u65 Z452 65),Z1606,(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨Z719,Z1888,Z3417,(R Z4113 u103 103)⟩,⟨Z1063,(R u111 (R u107 Z2201 107) 111),Z3704,Z1063⟩⟩,⟨⟨(R u65 Z227 65),Z1400,(R (R Z2721 u55 55) u61 61),Z3939⟩,⟨(R u107 Z547 107),(R u98 (R u65 Z1689 65) 98),(R (R Z3017 u90 90) u114 114),Z4047⟩,⟨Z785,(R u98 Z1948 98),Z3493,Z4147⟩,⟨Z1129,(R u107 Z2257 107),Z3764,Z1129⟩⟩,⟨⟨(R u7 Z309 7),Z1447,(R u86 Z2783 86),(R Z3963 u79 79)⟩,⟨Z612,(R u98 Z1739 98),Z3113,Z4066⟩,⟨(R (R Z827 u79 79) u112 112),Z2056,Z3578,(R (R Z827 u79 79) u112 112)⟩,⟨Z1202,Z2333,Z3829,Z1202⟩⟩,⟨⟨Z405,Z1504,Z2904,Z3983⟩,⟨Z634,(R u98 Z1827 98),(R (R Z3227 u125 125) u128 128),Z4089⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2131 34),Z3633,(R (R Z964 u81 81) u84 84)⟩,⟨Z1273,(R Z2457 u47 47),Z3878,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1285 u81 81) u90 90),Z2488,(R Z3897 u79 79)⟩,⟨(R u1 Z420 1),Z1516,(R Z2911 u128 128),Z4009⟩,⟨Z652,(R u98 Z1838 98),Z3323,Z4098⟩,⟨Z1038,(R u98 Z2151 98),Z3644,Z1038⟩⟩,⟨⟨(R Z164 u2 2),Z1369,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3923⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1630 u31 31) u64 64),Z2966,Z4033⟩,⟨(R u7 Z726 7),(R u34 Z1910 34),Z3452,(R Z4130 u109 109)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u111 (R u107 Z2214 107) 111),Z3738,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1411,(R (R Z2747 u119 119) u125 125),Z3946⟩,⟨Z565,(R u34 Z1720 34),Z3071,Z4052⟩,⟨Z792,Z2011,Z3505,Z4160⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2275 u112 112),Z3800,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1473 u31 31) u61 61),(R u86 Z2794 86),(R Z3968 u79 79)⟩,⟨Z617,(R u115 (R u107 Z1780 107) 115),(R (R Z3122 u123 123) u128 128),Z4074⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3595,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1217,Z2345,Z3849,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1302 18),(R u34 (R u18 Z2551 18) 34),Z3903⟩,⟨(R u1 Z426 1),(R u86 Z1534 86),(R u59 Z2916 59),Z4018⟩,⟨Z681,Z1852,Z3335,(R (R Z4104 u103 103) u109 109)⟩,⟨(R Z1048 u22 22),(R u98 Z2158 98),Z3668,(R Z1048 u22 22)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1389 u95 95) u123 123),Z2666,(R Z3928 u103 103)⟩,⟨Z517,(R (R Z1655 u95 95) u128 128),Z2992,Z4037⟩,⟨Z778,(R u34 Z1922 34),Z3462,(R Z4136 u112 112)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2236,Z3756,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u86 Z283 86),Z1427,Z2753,(R Z3952 u112 112)⟩,⟨Z588,(R u34 Z1726 34),(R u59 Z3079 59),Z4057⟩,⟨Z797,Z2019,Z3525,Z4164⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3808,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z353,(R (R Z1495 u95 95) u125 125),Z2859,(R Z3973 u79 79)⟩,⟨Z621,(R u34 Z1801 34),(R (R Z3200 u61 61) u64 64),Z4078⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u107 Z2093 107),Z3615,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R u86 Z1224 86),(R (R Z2376 u109 109) u112 112),Z3861,(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u18 Z1308 18),(R u115 Z2623 115),Z3913⟩,⟨(R u65 Z446 65),(R u86 Z1541 86),Z2947,(R Z4022 u103 103)⟩,⟨Z701,Z1872,Z3359,(R Z4110 u103 103)⟩,⟨(R u86 Z1057 86),Z2166,Z3688,(R u86 Z1057 86)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R u115 Z2681 115),Z3936⟩,⟨(R Z536 u43 43),(R u34 (R u1 Z1666 1) 34),(R (R Z3013 u90 90) u114 114),Z4042⟩,⟨Z782,(R u98 Z1938 98),Z3488,(R Z4140 u112 112)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2247 u43 43),Z3761,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1442 u84 84) u90 90),(R Z2778 u22 22),Z3959⟩,⟨Z604,(R u98 Z1732 98),(R Z3097 u64 64),Z4063⟩,⟨Z820,Z2028,Z3543,Z820⟩,⟨Z1191,Z2330,Z3823,Z1191⟩⟩,⟨⟨(R Z402 u71 71),Z1500,(R (R Z2883 u55 55) u64 64),(R Z3979 u79 79)⟩,⟨Z628,(R u34 Z1813 34),(R (R Z3224 u125 125) u128 128),(R Z4084 u109 109)⟩,⟨(R u115 Z961 115),(R u34 Z2119 34),Z3619,(R u115 Z961 115)⟩,⟨Z1254,Z2446,Z3874,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u59 Z1351 59),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3917⟩,⟨Z462,Z1617,(R (R Z2960 u123 123) u125 125),Z4029⟩,⟨Z720,(R (R Z1900 u103 103) u109 109),Z3427,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1064,(R u111 (R u107 Z2203 107) 111),Z3706,Z1064⟩⟩,⟨⟨(R u65 Z237 65),Z1401,(R (R Z2722 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨(R u107 Z548 107),(R u98 (R u65 Z1692 65) 98),(R u63 (R u59 Z3019 59) 63),Z4048⟩,⟨Z786,(R u98 Z1949 98),Z3495,Z4149⟩,⟨(R u7 Z1132 7),(R u107 Z2258 107),Z3765,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z310 7),Z1455,Z2787,(R Z3964 u79 79)⟩,⟨Z613,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3117,(R Z4067 u103 103)⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z2058 u103 103) u112 112),Z3579,(R (R Z828 u79 79) u112 112)⟩,⟨(R u86 Z1210 86),Z2335,Z3830,(R u86 Z1210 86)⟩⟩,⟨⟨Z406,Z1507,(R (R Z2906 u119 119) u128 128),Z3985⟩,⟨Z637,(R u98 Z1828 98),Z3317,Z4094⟩,⟨(R u18 Z972 18),(R u34 Z2132 34),Z3635,(R u18 Z972 18)⟩,⟨Z1274,(R (R Z2458 u47 47) u64 64),Z3879,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1286 u81 81) u90 90),(R Z2512 u51 51),Z3900⟩,⟨(R u1 Z421 1),(R u86 Z1528 86),Z2912,Z4011⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1839 98),Z3325,Z4099⟩,⟨Z1043,(R u98 Z2152 98),Z3651,Z1043⟩⟩,⟨⟨Z172,Z1370,Z2647,Z3924⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1631 u31 31) u64 64),Z2977,Z4034⟩,⟨(R u7 Z735 7),(R u34 Z1911 34),Z3456,(R Z4131 u109 109)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R u107 Z2220 107) u123 123),Z3739,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z275,Z1412,(R (R Z2748 u119 119) u125 125),Z3947⟩,⟨Z568,(R u34 Z1721 34),(R u59 Z3073 59),(R Z4053 u103 103)⟩,⟨Z793,Z2013,Z3517,Z4161⟩,⟨(R (R Z1178 u71 71) u119 119),Z2294,Z3801,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u7 Z318 7),Z1478,(R u86 Z2795 86),(R (R Z3969 u79 79) u103 103)⟩,⟨Z618,(R u115 (R u107 Z1792 107) 115),Z3177,Z4075⟩,⟨(R u18 Z891 18),Z2070,Z3596,(R u18 Z891 18)⟩,⟨Z1218,Z2354,Z3854,Z1218⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),(R Z3906 u103 103)⟩,⟨(R u65 Z437 65),(R u86 Z1535 86),(R u59 Z2926 59),Z4019⟩,⟨Z693,Z1854,Z3337,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u86 Z1051 86),(R u98 Z2160 98),Z3680,(R u86 Z1051 86)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1390 u95 95) u123 123),(R Z2671 u51 51),(R Z3930 u109 109)⟩,⟨Z518,(R (R Z1656 u95 95) u128 128),Z2994,(R Z4038 u103 103)⟩,⟨Z779,(R u98 Z1932 98),Z3464,(R Z4137 u112 112)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2240,Z3758,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),Z1430,Z2755,Z3956⟩,⟨Z590,(R u34 (R Z1729 u2 2) 34),(R u59 Z3080 59),Z4060⟩,⟨Z814,Z2020,Z3536,Z4165⟩,⟨Z1182,(R (R Z2300 u47 47) u61 61),Z3809,Z1182⟩⟩,⟨⟨(R u7 Z361 7),(R (R Z1496 u95 95) u125 125),Z2872,(R Z3976 u79 79)⟩,⟨Z622,(R u34 Z1802 34),(R (R Z3201 u61 61) u64 64),(R Z4079 u103 103)⟩,⟨Z917,(R u107 Z2106 107),Z3616,Z917⟩,⟨Z1228,(R (R Z2377 u109 109) u112 112),Z3866,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1341,(R u115 Z2624 115),Z3914⟩,⟨(R u65 Z449 65),Z1542,Z2948,(R Z4024 u109 109)⟩,⟨Z713,Z1874,Z3375,(R Z4111 u103 103)⟩,⟨(R u86 Z1058 86),(R u111 (R u107 Z2197 107) 111),Z3697,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z225 65),Z1395,Z2690,Z3937⟩,⟨Z541,(R u34 (R u1 Z1668 1) 34),(R (R Z3015 u90 90) u114 114),Z4045⟩,⟨Z783,(R u98 Z1942 98),Z3489,Z4143⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u107 Z2252 107),Z3762,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z1444 u84 84) u90 90),(R Z2779 u22 22),Z3960⟩,⟨Z608,(R u98 Z1735 98),Z3111,Z4064⟩,⟨(R (R Z825 u79 79) u112 112),Z2031,Z3553,(R (R Z825 u79 79) u112 112)⟩,⟨Z1192,Z2331,Z3826,Z1192⟩⟩,⟨⟨(R Z403 u71 71),Z1501,(R (R Z2884 u55 55) u64 64),(R Z3980 u79 79)⟩,⟨Z631,Z1824,(R (R Z3225 u125 125) u128 128),(R Z4085 u112 112)⟩,⟨(R u115 Z962 115),(R u34 Z2125 34),Z3620,(R u115 Z962 115)⟩,⟨Z1259,Z2453,Z3875,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u59 Z1356 59),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3918⟩,⟨(R Z483 u2 2),Z1620,(R (R Z2961 u123 123) u125 125),Z4030⟩,⟨Z721,(R (R Z1904 u103 103) u109 109),Z3434,(R Z4125 u109 109)⟩,⟨Z1065,(R u107 Z2205 107),Z3725,Z1065⟩⟩,⟨⟨(R u65 Z238 65),Z1404,(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R u107 Z554 107),(R u98 (R u65 Z1694 65) 98),(R u63 (R u59 Z3025 59) 63),Z4049⟩,⟨Z787,Z1955,Z3496,Z4151⟩,⟨(R u7 Z1135 7),(R u107 Z2259 107),Z3767,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1469 u31 31) u61 61),(R u86 Z2788 86),(R Z3965 u79 79)⟩,⟨Z614,Z1746,(R (R Z3118 u123 123) u128 128),(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2059 u103 103) u112 112),Z3589,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u86 Z1211 86),Z2339,Z3831,(R u86 Z1211 86)⟩⟩,⟨⟨(R u1 Z408 1),Z1510,(R (R Z2907 u119 119) u128 128),Z3987⟩,⟨Z638,(R u98 Z1829 98),Z3318,Z4095⟩,⟨(R u18 Z981 18),(R u34 Z2137 34),Z3637,(R u18 Z981 18)⟩,⟨Z1277,(R (R Z2459 u47 47) u64 64),Z3881,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
