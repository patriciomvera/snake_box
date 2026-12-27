import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2203804 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879653521) (lf 121510733455517) (lf 3244381)) (node (lf 113259295359110) (lf 33539064504349) (lf 132506789159081) (lf 83572547584016)) (node (lf 6107127819) (lf 99739700883462732043010058) (lf 112434676557187076642734132) (lf 548910)) (node (lf 98967590600866) (lf 1744981) (lf 3408159) (lf 15704342629))) (node (node (lf 4764917767) (lf 133052988022946) (lf 12987084341976450695248) (lf 3539303)) (node (lf 3422773267) (lf 1548465) (lf 1941613) (lf 10939990040)) (node (lf 121506572230797) (lf 44535523139655) (lf 1693423836756607032) (lf 827446)) (node (lf 7046766601) (lf 1843413) (lf 3522863) (lf 138554706460786))) (node (node (lf 2885804043) (lf 12685058197) (lf 860261) (lf 3457393)) (node (lf 99516339658901) (lf 12027736542807803314182) (lf 13577380161132188991568) (lf 10469425180)) (node (lf 1288081172219478030) (lf 62128917192781) (lf 1139544861982818492) (lf 16643981370)) (node (lf 90068884532266470469812234) (lf 1117015867118911640) (lf 3473723) (lf 90068884532266470469812234))) (node (node (lf 86321394720907) (lf 11511025036863824265240) (lf 66528037642343) (lf 3449251)) (node (lf 10330428900450345598996) (lf 7047028745) (lf 1666395641519816754) (lf 13825064995)) (node (lf 319523) (lf 1080987069898621072) (lf 3350935) (lf 123159932829786)) (node (lf 15906349229) (lf 120410617757850) (lf 3162443) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 1080961228892078224) (lf 139103322218653) (lf 3440993)) (node (lf 97316510998665) (lf 68723570860061) (lf 1925227) (lf 9664151568)) (node (lf 120407060603019) (lf 120410416439435) (lf 139104664576181) (lf 827438)) (node (lf 56628540203047) (lf 6241820693) (lf 3522847) (lf 131956831289446))) (node (node (lf 10134610055) (lf 4094074931) (lf 123709890896033) (lf 3342697)) (node (lf 10403094675) (lf 103366442483872) (lf 68727060930605) (lf 10201096216)) (node (lf 8117288054694580748428) (lf 12322848423588720590862) (lf 68727329235005) (lf 16241279030)) (node (lf 15637815465) (lf 2040033) (lf 3359031) (lf 15637815465))) (node (node (lf 5033517067) (lf 31339772796951) (lf 57731273482311) (lf 3391859)) (node (lf 954862087519248530) (lf 15503794375) (lf 132507057856721) (lf 123155772080156)) (node (lf 6509830173) (lf 62128917192721) (lf 8658067569) (lf 15435874371)) (node (lf 3288703019) (lf 12765570287955625001034) (lf 3244349) (lf 3288703019))) (node (node (lf 1171471) (lf 12416524441) (lf 66527500754985) (lf 3219847)) (node (lf 101715094462601) (lf 13490512009) (lf 134706483716275) (lf 15033172003)) (node (lf 1368227) (lf 63228026183699) (lf 3547567) (lf 131956025983066)) (node (lf 1360113478899417126) (lf 68725987057755) (lf 3408207) (lf 1360113478899417126)))) (node (node (node (lf 89070240874630) (lf 63225878454323) (lf 6510338139) (lf 3162467)) (node (lf 7674638256168252850316) (lf 16980091061) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 119857170497674) (lf 128656686538890) (lf 1135043461982863572) (lf 16241279022)) (node (lf 88859811120682653817520134) (lf 16443416787) (lf 3326245) (lf 131957099724906))) (node (node (lf 13355901063) (lf 7852236853) (lf 106993846205060452603936802) (lf 3506539)) (node (lf 12013723795) (lf 811075) (lf 139104396091565) (lf 10201374744)) (node (lf 2214813719) (lf 114363102478478) (lf 14020102025498287898684) (lf 13825065018)) (node (lf 1400875) (lf 2039961) (lf 3506487) (lf 1400875))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 1612345298024710182) (lf 3539315)) (node (lf 3691192343) (lf 127007486173319) (lf 132506990739632) (lf 133051376877596)) (node (lf 53328528777241) (lf 132506252353743) (lf 8657969249) (lf 123159127523406)) (node (lf 7315267629) (lf 121510733439179) (lf 3178821) (lf 7315267629))) (node (node (lf 3154239499) (lf 33539064487963) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 6789122479188201341064) (lf 1646729) (lf 133605831098546) (lf 16107462768)) (node (lf 368681) (lf 16309199059) (lf 3277077) (lf 15033213024)) (node (lf 1450033) (lf 68725987057741) (lf 3162451) (lf 1450033)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 778331) (lf 3408231)) (node (lf 1812111379) (lf 139100905971869) (lf 129758144512202) (lf 136349106503696)) (node (lf 85837127663781805736280084) (lf 7315497035) (lf 1135043461982617780) (lf 548918)) (node (lf 3825541159) (lf 16443482325) (lf 3408175) (lf 133057014022256))) (node (node (lf 110512261177481) (lf 16443154611) (lf 128658297348258) (lf 3342701)) (node (lf 1220629) (lf 1745097) (lf 1974385) (lf 133051108442136)) (node (lf 1288047087359016974) (lf 53331750412365) (lf 139104597410012) (lf 15435874362)) (node (lf 32438747488267) (lf 16711950537) (lf 3309881) (lf 32438747488267))) (node (node (lf 13624369291) (lf 66524279136309) (lf 1044962122311188646) (lf 3252619)) (node (lf 10268893319) (lf 5436416071) (lf 1990771) (lf 442403)) (node (lf 10805780625) (lf 123709085524113) (lf 3227907) (lf 131955220676686)) (node (lf 12685025453) (lf 990912328639266970) (lf 3293509) (lf 12685025453))) (node (node (lf 5301985295) (lf 1414163272303001626) (lf 132506789404841) (lf 3441023)) (node (lf 50031738724379) (lf 58829174317131) (lf 66528306159669) (lf 16912449571)) (node (lf 1482915) (lf 14698569875) (lf 3522841) (lf 133055940280416)) (node (lf 11216124826914660876304) (lf 123709890978005) (lf 3391835) (lf 11216124826914660876304))))) (node (node (node (node (lf 9518817198302440800262) (lf 16174686377) (lf 139103053766813) (lf 3318163)) (node (lf 1187857) (lf 68723570860085) (lf 1080992019110232232) (lf 85771570872336)) (node (lf 6107389979) (lf 99740291179273090748661770) (lf 139104933028083) (lf 13825065006)) (node (lf 1368103) (lf 6241820755) (lf 3440927) (lf 16241279077))) (node (node (lf 4765048839) (lf 133052920774802) (lf 12987084341976450695200) (lf 3178857)) (node (lf 5570256915) (lf 1548449) (lf 68727060930667) (lf 10200924184)) (node (lf 103914386137229) (lf 44535523139599) (lf 1693423836756508728) (lf 15435874358)) (node (lf 11879653543) (lf 2040021) (lf 3178801) (lf 138555109113976))) (node (node (lf 5033287691) (lf 16443220149) (lf 893029) (lf 3482023)) (node (lf 117108525703317) (lf 13893181639) (lf 13577380161132188991536) (lf 10469457948)) (node (lf 1318945) (lf 53331750395921) (lf 1056863) (lf 16912449594)) (node (lf 94569476931722) (lf 1794139) (lf 3506491) (lf 94569476931722))) (node (node (lf 95118293082253) (lf 11511308765289616048152) (lf 62129454243913) (lf 3506553)) (node (lf 10330428900450345598984) (lf 14027399367) (lf 1666395641519685682) (lf 13825761358)) (node (lf 352291) (lf 1728595) (lf 3449251) (lf 14630559834)) (node (lf 15906218125) (lf 1810525) (lf 3244363) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 1466419) (lf 139103053717661) (lf 3490145)) (node (lf 6493974569610265067656) (lf 11658617006051033448476) (lf 59930565173323) (lf 113259361976336)) (node (lf 85772310036618) (lf 129206509461643) (lf 139104933028053) (lf 15435874350)) (node (lf 56628003266567) (lf 7852433429) (lf 3178789) (lf 133056342933606))) (node (node (lf 11208351879) (lf 7852171315) (lf 123709823778976) (lf 3391851)) (node (lf 12013707411) (lf 581699) (lf 110016824881924623227781164) (lf 113259898847256)) (node (lf 8117414157133615939732) (lf 12322848423038629232654) (lf 14020102025498824900700) (lf 16643981366)) (node (lf 12416524425) (lf 1843353) (lf 3408183) (lf 12416524425))) (node (node (lf 9597722763) (lf 30239992635415) (lf 1612345848116297798) (lf 3424627)) (node (lf 1237015) (lf 13490512007) (lf 132507057856689) (lf 126454307012636)) (node (lf 2214797329) (lf 123709085573321) (lf 8658067553) (lf 15704342595)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3309885) (lf 4094009387))) (node (node (lf 3154255887) (lf 16711622825) (lf 66528037642313) (lf 3375485)) (node (lf 101715094446217) (lf 1712329) (lf 134156727894226) (lf 15033720928)) (node (lf 1400995) (lf 12470404363979179180050) (lf 3383707) (lf 133055537627226)) (node (lf 1360113478899417102) (lf 53332555816989) (lf 3457359) (lf 1360113478899417102)))) (node (node (node (lf 1105927) (lf 63225475784723) (lf 6510338127) (lf 3309923)) (node (lf 7674638256168252850312) (lf 12684992669) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 1286173) (lf 128657491845258) (lf 1135043461982863540) (lf 16643981358)) (node (lf 92370185240710) (lf 1810645) (lf 3162407) (lf 133056611369066))) (node (node (lf 13356032135) (lf 12416622771) (lf 106994141352965631956762658) (lf 3539307)) (node (lf 12013756563) (lf 696393) (lf 131957302050988) (lf 126454038577176)) (node (lf 2214813711) (lf 114363102445710) (lf 139104664527069) (lf 14630469690)) (node (lf 32438747504683) (lf 16711950549) (lf 3522871) (lf 32438747504683))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 128108608643271) (lf 3277173)) (node (lf 3691175955) (lf 15503777927) (lf 132506990543024) (lf 136349911810076)) (node (lf 10805813401) (lf 123709085573265) (lf 3162371) (lf 13825253454)) (node (lf 7315365933) (lf 121510733439131) (lf 3195205) (lf 7315365933))) (node (node (lf 5301723147) (lf 33539064422427) (lf 108807751488355205353373736) (lf 3359103)) (node (lf 1269787) (lf 15638012041) (lf 2007157) (lf 16241279011)) (node (lf 434217) (lf 14295916691) (lf 3375385) (lf 126458870415456)) (node (lf 62125695688749) (lf 53332555702301) (lf 3277139) (lf 62125695688749)))) (node (node (node (lf 2617368583) (lf 92487031301390908245950482) (lf 778319) (lf 3424615)) (node (lf 3422724115) (lf 139100905906333) (lf 129758144512170) (lf 138548129792016)) (node (lf 86322065875085) (lf 6241787981) (lf 2039929) (lf 13825065014)) (node (lf 3825606697) (lf 14832803989) (lf 3440943) (lf 136355548954736))) (node (node (lf 900812294652502150) (lf 12685090997) (lf 133056343859362) (lf 3285391)) (node (lf 10182981059645553156114) (lf 1736904) (lf 70926084186217) (lf 136349643374616)) (node (lf 1288081172622163990) (lf 53331750412361) (lf 139104597409980) (lf 15704342586)) (node (lf 58827831894059) (lf 15101141145) (lf 3359035) (lf 58827831894059))) (node (node (lf 13624500363) (lf 31339772715033) (lf 127558852591782) (lf 3375481)) (node (lf 83573018345606) (lf 7047028807) (lf 64329148555347) (lf 1335350)) (node (lf 123705863905425) (lf 132505178546321) (lf 3260675) (lf 133054732320846)) (node (lf 11879686285) (lf 120960977617050) (lf 3342661) (lf 11879686285))) (node (node (lf 113809185431691) (lf 1414163272302936090) (lf 136904835915945) (lf 3473791)) (node (lf 3959644179) (lf 58829979639883) (lf 68727597867093) (lf 16912769148)) (node (lf 1417385) (lf 16309182611) (lf 3244315) (lf 136354475212896)) (node (lf 11879686289) (lf 139103322218715) (lf 3473755) (lf 11879686289))))) (node (node (node (node (lf 1138823) (lf 132503030800529) (lf 139103322218709) (lf 3375457)) (node (lf 82209907429036952849072140) (lf 33539064438813) (lf 1117020816129196200) (lf 9664053264)) (node (lf 85232590957988797898440714) (lf 99740291233316286277107722) (lf 136905641320629) (lf 14630469678)) (node (lf 30239724216359) (lf 7852433491) (lf 3473695) (lf 16912449637))) (node (node (lf 10134560903) (lf 1482805) (lf 106390194929471084095471648) (lf 3211625)) (node (lf 5570453523) (lf 1515697) (lf 68726792478765) (lf 10200989720)) (node (lf 121508719730837) (lf 12322848423588720623686) (lf 136905574121656) (lf 15704342582)) (node (lf 12416524455) (lf 1745049) (lf 3162419) (lf 12416524455))) (node (node (lf 2885902347) (lf 16443154581) (lf 958565) (lf 3506545)) (node (lf 117110136348821) (lf 127007486189767) (lf 13577380161132188794928) (lf 113260167282716)) (node (lf 2214830105) (lf 62128917192777) (lf 25636634718) (lf 13825065027)) (node (lf 1053936882281627786) (lf 51133398278219) (lf 3522875) (lf 1053936882281627786))) (node (node (lf 94567664820362) (lf 12416622745) (lf 62129454243881) (lf 3539321)) (node (lf 84122774184073) (lf 1646791) (lf 1666395090623021106) (lf 14630469667)) (node (lf 417827) (lf 63228026200147) (lf 3482023) (lf 126458467762266)) (node (lf 26941189349391) (lf 53332555817045) (lf 3342667) (lf 26941189349391)))) (node (node (node (lf 1335435) (lf 32439284441139) (lf 1135030266232520916) (lf 3514795)) (node (lf 7674566190327676371080) (lf 11658900734476825231388) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 119857237680274) (lf 129207314768011) (lf 139104933028021) (lf 15704342574)) (node (lf 88858040197222780681601030) (lf 1745107) (lf 3195173) (lf 136354877866086))) (node (node (lf 13355835527) (lf 4094107701) (lf 1859683) (lf 3441003)) (node (lf 14161191059) (lf 614467) (lf 139104396091627) (lf 119856968712216)) (node (lf 8117414157133615939724) (lf 114363102478534) (lf 14020102025498824900668) (lf 16912449590)) (node (lf 15637881001) (lf 2040009) (lf 3424567) (lf 15637881001))) (node (node (lf 10403029131) (lf 1396146674501828646) (lf 1612345848116297766) (lf 3473779)) (node (lf 1677910035) (lf 15503843527) (lf 132507057660081) (lf 128653330300956)) (node (lf 6509830169) (lf 132505178595529) (lf 8658034801) (lf 16241279043)) (node (lf 7315234859) (lf 12765570287955624935450) (lf 3350935) (lf 7315234859))) (node (node (lf 5301739535) (lf 16711622809) (lf 66528037642281) (lf 3391869)) (node (lf 12416393365) (lf 15638077641) (lf 134156727894194) (lf 15704342563)) (node (lf 1466531) (lf 12470512450370236071954) (lf 3490065) (lf 136354072559706)) (node (lf 1360113478899384334) (lf 68725987057749) (lf 3490127) (lf 1360113478899384334)))) (node (node (node (lf 1006706695) (lf 32439284424723) (lf 794719) (lf 3342691)) (node (lf 7674638256168252833928) (lf 16980091053) (lf 130307900334283) (lf 131951059927056)) (node (lf 51129237069845) (lf 5436448843) (lf 1117027414004367540) (lf 16912449582)) (node (lf 1384489) (lf 2007253) (lf 3211559) (lf 136355146301546))) (node (node (lf 92919001391241) (lf 12685058227) (lf 106994141370980030466244642) (lf 3178861)) (node (lf 14161240211) (lf 696397) (lf 138554371817644) (lf 128653061865496)) (node (lf 2214780943) (lf 113813011087502) (lf 139104664527037) (lf 15033172026)) (node (lf 58827026571307) (lf 15101239449) (lf 3178809) (lf 58827026571307))) (node (node (lf 13624270987) (lf 1515577) (lf 127558852821190) (lf 3309941)) (node (lf 3691175943) (lf 1035941177416278150) (lf 132506722107568) (lf 376867)) (node (lf 10805813393) (lf 132505178595473) (lf 3187075) (lf 126457662455886)) (node (lf 12684992683) (lf 120410684874907) (lf 3227973) (lf 12684992683))) (node (node (lf 3154239495) (lf 32439015923739) (lf 136905372803303) (lf 3383707)) (node (lf 3959660571) (lf 1663051) (lf 68727597867123) (lf 16241680498)) (node (lf 10773348927599370633250) (lf 133605361361107) (lf 3424537) (lf 128657893703776)) (node (lf 62125695688745) (lf 68725987057693) (lf 3342675) (lf 62125695688745)))) (node (node (node (lf 4764852231) (lf 92487031319405306755432466) (lf 1843297) (lf 3457383)) (node (lf 3422740499) (lf 1135011022027194524) (lf 129758144315562) (lf 85772107743256)) (node (lf 103914386186389) (lf 7315628109) (lf 1693423836756607080) (lf 14630469686)) (node (lf 7046832169) (lf 1728711) (lf 3457327) (lf 138554572243056))) (node (node (lf 1138699) (lf 12416622741) (lf 133056612294818) (lf 3375473)) (node (lf 86321931657363) (lf 1630279) (lf 62129722695761) (lf 138548666662936)) (node (lf 1288081172622163982) (lf 62128917192783) (lf 139104597278908) (lf 16107044922)) (node (lf 58827026554891) (lf 16711950489) (lf 3391803) (lf 58827026554891))) (node (node (lf 7453250302387237781643) (lf 66524279136297) (lf 127008761233574) (lf 3408249)) (node (lf 1253401) (lf 7047094345) (lf 64329148424243) (lf 475171)) (node (lf 15100813465) (lf 132506252353681) (lf 3293443) (lf 136353267253326)) (node (lf 15906250925) (lf 120960977551514) (lf 3211591) (lf 15906250925))) (node (node (lf 113809185431687) (lf 1414162721943142426) (lf 136905372803273) (lf 3506559)) (node (lf 6107127827) (lf 50033081278475) (lf 68727597867061) (lf 442414)) (node (lf 1482921) (lf 133605361344659) (lf 3391773) (lf 138553498501216)) (node (lf 16174686381) (lf 123709890977949) (lf 3490139) (lf 16174686381))))) (node (node (node (node (lf 1204359) (lf 16174686353) (lf 123709890928797) (lf 3408225)) (node (lf 97316511015053) (lf 68723570860077) (lf 1117024664621220008) (lf 9664118800)) (node (lf 120407060603027) (lf 129207314800843) (lf 139104664576213) (lf 15033172014)) (node (lf 30239724199943) (lf 7852499029) (lf 3490079) (lf 128658296356966))) (node (node (lf 13355786375) (lf 3825639475) (lf 12987084341976450596896) (lf 3309929)) (node (lf 10134659219) (lf 1450145) (lf 68727060930637) (lf 10201022488)) (node (lf 6936696433977169445004) (lf 12322848423588720623630) (lf 2072701) (lf 16107044918)) (node (lf 15637749927) (lf 1843401) (lf 3309875) (lf 15637749927))) (node (node (lf 5033385995) (lf 9002857885867424759956) (lf 1892455) (lf 3359091)) (node (lf 954862087250813074) (lf 113812943986823) (lf 13577380161131920359472) (lf 119857237147676)) (node (lf 2214830097) (lf 53331750363153) (lf 8658067577) (lf 14630469699)) (node (lf 1417261) (lf 51133398212635) (lf 3178813) (lf 1417261))) (node (node (lf 94568470126730) (lf 16711622837) (lf 66527500755017) (lf 3187075)) (node (lf 101715094462613) (lf 15638012103) (lf 134706483716307) (lf 14631067738)) (node (lf 811043) (lf 63227623530515) (lf 3514795) (lf 128657491050586)) (node (lf 25841409253391) (lf 53332555817037) (lf 3359055) (lf 25841409253391)))) (node (node (node (lf 1335443) (lf 63225610018867) (lf 1008927827197329564) (lf 3539297)) (node (lf 7674638247921714299016) (lf 12685058205) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 119857237680266) (lf 119860593516682) (lf 139104664330421) (lf 16107044910)) (node (lf 88859811084653856798556166) (lf 14832804051) (lf 3309861) (lf 138553901154406))) (node (node (lf 11208417415) (lf 7852204085) (lf 63229100089443) (lf 3457387)) (node (lf 10403111059) (lf 680003) (lf 139104127639725) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 936862535504150670) (lf 14020102025498824769596) (lf 548922)) (node (lf 15637749897) (lf 1646745) (lf 3473719) (lf 15637749897))) (node (node (lf 13624254603) (lf 1396146674501828630) (lf 1612345848116068390) (lf 3506547)) (node (lf 1677910023) (lf 13893165191) (lf 132506990739664) (lf 131951865233436)) (node (lf 6509830161) (lf 114912858284177) (lf 8658034785) (lf 119860592590926)) (node (lf 4094042157) (lf 12765570287405265141786) (lf 3547567) (lf 4094042157))) (node (node (lf 43433863553039) (lf 1116994424494424216) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 12416393353) (lf 1908937) (lf 134156727763122) (lf 15704809578)) (node (lf 1859747) (lf 14698586323) (lf 3178773) (lf 138553095848026)) (node (lf 1360112928808026126) (lf 53332555767837) (lf 3539279) (lf 1360112928808026126)))) (node (node (node (lf 2617319431) (lf 63225878470707) (lf 6376087631) (lf 3359079)) (node (lf 1204243) (lf 16980091037) (lf 130307900137643) (lf 133050571571216)) (node (lf 51131384569877) (lf 6241755211) (lf 1135041812513849524) (lf 475190)) (node (lf 3288670247) (lf 1745045) (lf 3309867) (lf 138554169589866))) (node (node (lf 110511187435657) (lf 12148170901) (lf 133606435250403) (lf 3244397)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 138554573168812) (lf 131951596797976)) (node (lf 1812127759) (lf 1712209) (lf 139104127525053) (lf 827450)) (node (lf 58827831877675) (lf 16711852185) (lf 3211577) (lf 58827831877675))) (node (node (lf 11476885643) (lf 31339772813337) (lf 127558852821158) (lf 3342709)) (node (lf 10268893331) (lf 1646665) (lf 1085497268139327664) (lf 1335342)) (node (lf 15100813469) (lf 132506252353737) (lf 3195139) (lf 128656685744206)) (node (lf 15906218155) (lf 120960977617098) (lf 3260741) (lf 15906218155))) (node (node (lf 5301723143) (lf 1414163272303001642) (lf 132506789404873) (lf 3408255)) (node (lf 6107144219) (lf 50033081294923) (lf 66528306159701) (lf 16644333688)) (node (lf 1384611) (lf 16309248211) (lf 3490073) (lf 131956428636256)) (node (lf 62125695688721) (lf 105181121517887267174711324) (lf 3359067) (lf 62125695688721)))) (node (node (node (lf 2617434119) (lf 98968060313746) (lf 53332555735073) (lf 3506535)) (node (lf 5570224147) (lf 1548473) (lf 129207784521898) (lf 10200834072)) (node (lf 103914386186381) (lf 1695823) (lf 13872528070710125199416) (lf 15033172022)) (node (lf 7046897705) (lf 14094483606) (lf 3506479) (lf 136355683172466))) (node (node (lf 1812062219) (lf 16443187381) (lf 827491) (lf 3441009)) (node (lf 99516339626131) (lf 12027628456416746422278) (lf 62129722695729) (lf 10469359644)) (node (lf 1288081172622131214) (lf 53331750412305) (lf 139104060407996) (lf 16241279034)) (node (lf 58827831861259) (lf 16711753881) (lf 3440955) (lf 58827831861259))) (node (node (lf 1155085) (lf 66524279136281) (lf 1908841) (lf 3424633)) (node (lf 31338296188951) (lf 5436416009) (lf 1666395641519816786) (lf 1335354)) (node (lf 15100813457) (lf 1008921229322158224) (lf 3326211) (lf 138552290541646)) (node (lf 12684992653) (lf 990912328639266970) (lf 3342663) (lf 12684992653))) (node (node (lf 79174434898054) (lf 1548349) (lf 136905372803241) (lf 3539327)) (node (lf 3959644171) (lf 58829174300683) (lf 112434676543674628493180980) (lf 475182)) (node (lf 1482925) (lf 1089990970819895442) (lf 3359007) (lf 15435874405)) (node (lf 132503030833297) (lf 139103053766869) (lf 3539291) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9634781f70e0d 0x1e9e19e84130649 0xcc23d4c2eb0575 0x7aa3d5c33505c6) (w 0x19d430b47ad80d6 0x15fe33a857e8c2f 0x186c3d7c6610b35 0x1ece081813a8f63)) (q (w 0x18fa3dac6610cbd 0x1cd231fc65f0cc2 0xbac1e047b78206 0x1eee1d782ba8f73) (w 0x18223dec57f0cb5 0x197e213865f0cc2 0x1ce23dfc4610a39 0x18123e0c7650206))) (q (q (w 0x19cc2a247c38afe 0x19d432d456b8ad6 0x1f1e33a86048f8b 0x18143e4c6750ce5) (w 0x1f3621387cb8a8a 0x16ea3e7c6170cb5 0x180c2c745bb8cea 0x1f4615b81750bb2)) (q (w 0x11443e9c5650c39 0x1f263e4865a8fab 0x1f142d447d78a8a 0x1f6618383d68f8b) (w 0xf5a3edc1a7090d 0x1ea419947dd86ee 0x1f861a782ba8fbf 0x16223f1c0b309e1)))) (q (q (q (w 0x18342b647e58ad2 0x1f9e0c481e88adb 0x19fa33ec67d0a89 0x16262c485450ad2) (w 0x1fa62ce86430b09 0x1d823f5c1030279 0x7aa3f6c4150832 0x199c2d247ef8376)) (q (w 0x5d410d858b0b4b 0x13f4141852c8fe3 0xb8c15d47f38a8e 0x1fde3f4813c8feb) (w 0x1fe60a680d1027d 0x133a3fdc233043d 0xa5c09647fd895a 0x10ac1c687a88fff))) (q (q (w 0x140c277480187b6 0x2016306860a9007 0x17b22f5c6430bd5 0x201e2cf85ed8c1a) (w 0x17da2b1c5630b59 0x16f22fbc6050cea 0x202e2c088098cde 0x42373c6e70021)) (q (w 0x1b7c008480d8dd6 0x203e166832c8dbf 0xaea33cc6790a89 0xaea408c3bb076a) (w 0xe943dd4813880a 0x20562b2859c8f77 0x436087800b0219 0x942087c6750b51))))) (q (q (q (q (w 0x82c13c48178f8a 0x9442b385b09033 0x158c2c1481b8b0e 0x1b6e36d8010903b) (w 0x15142ce86430cf5 0x168240fc1ed0b3b 0x19bc33645a18ad2 0x159e2b385869043)) (q (w 0x6022c3c5d1056d 0x15842c846fb8df6 0xc241ee456182ea 0x208e28184ec8b23) (w 0x179a412c4370935 0x17e22f3c6050cea 0x207409c48278cde 0x20a616183328273))) (q (q (w 0x20ae2a585470ef5 0x20b62a685510ef5 0x20be38f854f0e55 0x3222d6c7af0b59) (w 0x326120839b024a 0xccc196805500fd 0x90618483d6824b 0x423d7c461089d)) (q (w 0x1b8c00848318dae 0x20ce20a87728dc7 0x10543bc842f0ee9 0x1bae20a86ea906b) (w 0x20de3b9854f0f19 0x20e60f687e9027d 0x12123fac7f509a9 0x20ee26984d105da)))) (q (q (q (w 0x20f639c80f50d95 0x1e6a41fc589027d 0x20b641687770a9e 0x210617582ef09a9) (w 0x1272421c5650c81 0xd82422c1d503c2 0x18fc29143618572 0x6ec13d48478982)) (q (w 0x5fc13748498512 0x1984325484b82f6 0x191a427c5bf109b 0xb3c19946478cea) (w 0x1c740c4876490a3 0x21561b782ba90a7 0x197242bc3370665 0x197628f852b1042))) (q (q (w 0x154a42cc5ad03dd 0xc2c5885b8cce 0x6d40de885d82ea 0x217e27b8520837b) (w 0x7ba430c66f0c91 0x97c35748638376 0x15542a9800290cb 0x155640486188aa7)) (q (w 0x148a433c4f509c5 0x16623e2c2510f8a 0x16f62de88698cde 0x21ae3a081bb0e25) (w 0x9f2436c34d0575 0x15a42e2486f842e 0x171612f85208ad3 0x19aa21dc16f0875)))))) (q (q (q (q (q (w 0x15942d745bb8b76 0x21c618383348acb 0x21ce0298055093d 0x126a43ac4610a45) (w 0x106c3a84877895a 0x1fb41838879882a 0x21f6279853890f7 0x1aba43fc4ad0a71)) (q (w 0x105438f4881882a 0x221610b84e49107 0xf5c443c3ff0575 0x1bae37580109113) (w 0x93a445c3950a29 0x4e612f80d10272 0x5d42f886670b15 0x19264348648911b))) (q (q (w 0x21f626f84a110f9 0x14f2447c4150e0d 0x10543ba489189e6 0x2256321862e9127) (w 0x21bc24988978b82 0x21be3bc87350376 0x226629f82430a71 0x9e22b2c5650c39)) (q (w 0x6ec248461d842e 0x2276337862a9137 0x804045489f8b56 0x228e26684b29143) (w 0x192e32586610c59 0x133a452c56904ed 0x60c22c48a788ee 0x18ae434862a9153)))) (q (q (q (w 0x133a434c49303d6 0xe6429f48ab8942 0x17c633385f0915b 0x199c2f048af8ba2) (w 0xadc18085d10bc3 0x22ce27a875e9163 0x148a45ac30707c1 0x142c29e48b788be)) (q (w 0x21d62a188749173 0x186a45dc37707c1 0xb3419a461b8cc2 0x22fe0288330917b) (w 0x23060178033073d 0xbac461c3930575 0x231e161832c918b 0xb52464c3a70575))) (q (q (w 0xbac19942d585ca 0x134c0d484849197 0xe5415d48cd899e 0x23261d088c8919f) (w 0xf6a468c2cf073d 0x7a2469c2bb0726 0xd4426945ad8b5a 0x235e1dc82ba91ab)) (q (w 0xaea46cc2e50575 0xfe415d48db871e 0x21f643e848c87f3 0x1596227856504a1) (w 0x421a5c34b0575 0x216c2e846a18d42 0x21722e8c2b70006 0x4242dc20d042a))))) (q (q (q (q (w 0xd5c15d417782ee 0x237e22f852491bb 0x94a470c3950a71 0xe415d45ad8b5a) (w 0x1c0c20987068073 0x23961a4842691c7 0xcb2322c60d0c89 0xfec29e48e7860e)) (q (w 0x23ae172839e91d3 0x23b637e806b0d0d 0x1602477c0b30215 0x1f2429048f18cde) (w 0x23ce27a87c98a8a 0x19da47ac7cb0845 0x15141e488f7904e 0xbdc17e85d091f3))) (q (q (w 0x23ee0f0853885ef 0xf6c1eb80590621 0x93c40e813e91fb 0x240610184d091ff) (w 0xea481c4a30919 0x1352013c02705d2 0x23c42fc490588ea 0x235e1d988d68bf3)) (q (w 0x135426781dd0969 0x18bc32185fa91e3 0x18be3e184268bf7 0x1b419f87c3827a) (w 0x241e07a813a80db 0x242634081470d39 0xf32485c2cd073d 0xac092490d87d2)))) (q (q (q (w 0x16445f490f8666 0xf2c2fb8422917f 0x157c2e685e48bef 0x182a488c0030606) (w 0xd14260460b8c8a 0x179c192464588c6 0x20741274913884e 0x1c3c2568714922b)) (q (w 0x4ea48bc54d0a8e 0xcec21349198c5e 0x24760a686a29237 0x108a48fc5890f65) (w 0x19dc2a246078c0e 0x248e1fa88f49243 0x19da492c3e911e9 0x19b62a2866d0cde))) (q (q (w 0x176c15b46778a56 0x249e335852c8bb7 0x148a494c5890275 0x1c3c230844b0f9e) (w 0x1f1c2d447cf8e16 0x3440a6824f0846 0x1f3c256871507d2 0x1044105839f057a)) (q (w 0x2c406d45a984be 0x1bf41d286a30b52 0xe54275842d09de 0x16a638283a30e26) (w 0x190c33dc67b0a89 0x1f1e46487068c87 0xcf442345a98b52 0x15a433f47cf88c2))))))) (q (q (q (q (q (q (w 0x24ae2a2827d108f 0x16a4496c39307ad 0x24be1ca84ea8b53 0x16a62d48931892a) (w 0x19fc2d9c5cf0b65 0x23d2499c545049e 0x1c1c35183e9029a 0x1c1c20888c9074a)) (q (w 0xb419649359192 0x24d438249378662 0xb3c0148334926b 0x97c37e493991a2) (w 0x1a8c38987cf1277 0xe941d187030e0e 0x12b438789391192 0x1c2c25089350e2a))) (q (q (w 0x24c449689310b52 0x16a421b892e8b53 0x1f3e2d982528b53 0x1c3c2a888d70e0d) (w 0x152c1d98706925b 0x1c4c49684ad0e2a 0x10821d9c5a9122e 0x151433986750c0a)) (q (w 0x245e3eb87be8b53 0xaea1d9c3b30575 0x190c320492d86e2 0xeca321c4c10c83) (w 0x180c32a43b3925a 0x24b615b84ff0bb2 0x14742918341045e 0x18f432d86450982)))) (q (q (q (w 0xada498c4610aa2 0xcf42d445d58baa 0x11543ed845c8b53 0x24d628185388fb7) (w 0x1b5c00880d71239 0x6c417a849c8daf 0x24fe081827c927b 0xada4a0c1030799)) (q (w 0x8e428c45d98bb2 0x148a4a1c4eb09e2 0x40c37f47d78fae 0x22be45782b6928b) (w 0x17f24a3c2070d09 0xe8c15d45fd8c1a 0x211e42385449293 0x252e38589170e1d))) (q (q (w 0x53449287d90e09 0xcf4466870e929b 0x19d43028427066e 0x1c0c0a685450ce6) (w 0x1eec38386a3129a 0x14e438a89490742 0xecc46782bb0726 0xf8402b88ee8ce7)) (q (w 0x1f641838401093a 0x238e1d088e28ceb 0x1c1420883a10e0d 0x13bc33988e30cea) (w 0x19ce15d83b3119e 0x126c24c805b061d 0x211e42382788ceb 0x141c471c4050a71))))) (q (q (q (q (w 0x151c2a787150e0e 0xfa429c871491df 0x23bc339494d87c6 0xecc15d89490e26) (w 0x151447b83ca8ce7 0x23de1c9842a91df 0x19cc21b892f0575 0x10e60b784388ce7)) (q (w 0x10f20c9c1690325 0x5ac0e1443d82de 0x5ae0b581c48387 0x8820e2c16d0445) (w 0x5b410f422182da 0x88e0b687fa843f 0x11ba3dfc54d0f7d 0x111427f446f8882))) (q (q (w 0xb0615582c089ff 0xc0a182c2ad0609 0xab41804303855a 0x7060b181c08603) (w 0x11ca238c44108e1 0x111428044738882 0x8760b2821c8a03 0x63210dc1650435)) (q (w 0x110c255418d82c2 0xdae157836a8957 0x6421b6c2af06d9 0x5840c7419182c2) (w 0xafe15582be831f 0x10c2219c1670865 0x59c21a443182ce 0x1fe620a87f8886b)))) (q (q (q (w 0x1eca2e2c54f0b89 0x104448647b38832 0x23962a888e48ff7 0x24423f8c1650fe1) (w 0x58c0de490d855a 0xbde15682f6837b 0x1b2488c4131225 0x1044492406d8836)) (q (w 0x246620a89189227 0xa2fbc4110bed 0x157c001455d8aba 0x155e2ab80028abf) (w 0xa2acc5590005 0x162c0ba40038ab6 0x162e2c681748ab7 0xada0bac58f02e9))) (q (q (w 0x175c15b458d8ba6 0x151633f8544856f 0x15d22bec66f0af9 0x18342bb45758cc2) (w 0x15e62e785788aef 0x164a2c7c6670c21 0x19a42ab45938cce 0x162e334858a8aaf)) (q (w 0x15622c6c6690b19 0x19642ea45598cb2 0xe31d80028b9f 0x157215bc63b056d) (w 0x180c2ec455d8c06 0x157e2e6855e8ba7 0x420b4c1690021 0x5bc008417982f2)))))) (q (q (q (q (q (w 0x5b60b6801082df 0x422e6c6f50021 0x1bdc00845d58de2 0x4637780108baf) (w 0x602004c0090301 0x3c0c0400d801a 0x6061588432801f 0x10d2218c2b10861)) (q (w 0x10fc0c044338562 0x10c621f84308303 0x1b2219c43f0865 0x152c489406d829e) (w 0x176615e832c886b 0x17a2301c17f043d 0x121426a45e9904e 0x233425a81dd02f6))) (q (q (w 0x34004816c890b 0x119c23487d08c1b 0x18ee32084c48c23 0x13c232cc55d0b4d) (w 0xc4a330c4ed0722 0xccc196831380aa 0x240c44a867a8ccf 0x12ca334c70d0e1e)) (q (w 0x238c337c53d03c2 0x1bbe487845a8cff 0x20c2378c94709a9 0x1bd6006800f0012) (w 0x18ea37bc36309dd 0x133c387463b8946 0x240e1b183da91c7 0x14f217bc36905ed)))) (q (q (q (w 0x73c3e8490f8722 0x14b43f9846b08da 0x18f433584c1098a 0x189e2e986269227) (w 0x20c2492c5890279 0x24be1ea88bf126e 0x129e25484a70fa1 0x1452337c66f0a71)) (q (w 0x2a406347d18486 0xe7a054c12f025a 0x117c2674937805a 0x14fa4a7c51d128f) (w 0xb023e8c5390fa2 0x742c689518bba 0x14743d3832708d6 0x19e433e87b50bda))) (q (q (w 0xa5c35f4953867a 0xf8c1f5853d12ab 0xcf433e88050842 0x73425549578e1e) (w 0x14fa4acc493091a 0x22bc1b6495b852e 0x23e617d88f892bb 0x1e9c4afc01d0581)) (q (w 0x9ea3d3c33d064e 0x5d437f827f0392 0x1c2427984f90a7a 0x137a4b0c3e30daa) (w 0xf1c2188961078a 0x177430987a705f6 0x11b4235858d0ba6 0x1c2426084c508c2))))) (q (q (q (q (w 0xcf41f283e70e02 0x19e442685450ad2 0x15ac31e867d0bda 0x10403b85d0878b) (w 0xaf4192832b0676 0x136c28e845f08aa 0x1c2c4a283cf06d2 0x12842468491085e)) (q (w 0xbec36a87010e12 0xda626c8489087a 0x11ba3d3c4ad0e1a 0x1f2428e846f833e) (w 0x1ed421784db12c3 0x189431b89590cf2 0x23e41b2858d0b9e 0x136e490889d05f6))) (q (q (w 0x1c3417d842f0919 0xaea4acc4a1095a 0xa5c29f89638816 0xf224b2c1490d7e) (w 0x10dc1b1849905ea 0x16a438349678ce6 0x158431c49698e1e 0x1c4c1e287068c73)) (q (w 0x1f424b5c7030e1e 0x12844a6896d872a 0xf8c38384d912d6 0x24c4279895292d7) (w 0x1c04384856b12ae 0x1c3417d870f0e2a 0x1c4438984a10766 0x9ec0d888249263)))) (q (q (q (w 0x15a417d83c70e1a 0x1c04384854512a6 0x252c22383e507ce 0x14fc37f84f304fe) (w 0x25ac3888931129a 0x25a41f183e707ca 0x1c0c38987070e1e 0xce41b448258e2a)) (q (w 0x20143da889d0842 0x19e449085ed0bfa 0xaec38683810cfa 0xda63898715095a) (w 0xcfc342820709a5 0x19f44028421066e 0x23861c988e09263 0xda638383691261))) (q (q (w 0x20144a5c14d0845 0x10b4351848d0c62 0x141c1c684eb0f76 0xecc38682bb05f6) (w 0x259c466494d8942 0x255e4b288f492a7 0x7fe10281ff0de9 0xda4388894d12ad)) (q (w 0x209438a87030e0e 0x22743d343698e0a 0x24842f685fd0f6a 0x1f423d3c67d0cf2) (w 0x13643d3894d91c2 0xa5c29e47a78e26 0x1c4415d850712af 0xfac35f87a70e2a)))))))) (q (q (q (q (q (q (q (w 0xda41f183e707ca 0x1c143818707104a 0xce426d43698e2a 0x147a26dc4210676) (w 0x147e23684c70336 0xda23d3c3e90b51 0x1e9c1e1841d063e 0x1f4425083c4904b)) (q (w 0xf8c41282b909b2 0x1c4c3d387150b52 0xb2423b8454878b 0x1c5425689308f4f) (w 0x14ac22f88aa904b 0x1ed441284f50a3a 0xcdc49088210cf2 0x209633e88050842))) (q (q (w 0x8b40cf84a502e9 0x174c28e852b0a5e 0x136c1b284f511e6 0xce4412870d11f2) (w 0x1ed441084210676 0x19f433c8921100a 0x1c4c36a87010e12 0xda2252c3c50e1e)) (q (w 0x256421e870b0f4e 0xf0c20e831f095a 0x1f4226dc71509b2 0x107418f83690572) (w 0x13641e184db0e2a 0xfa41f18921113a 0xf161e2870f094a 0x129621b82c908a9)))) (q (q (q (w 0x1e9a26dc2fb0e19 0x28c1b64825886e 0x134c17684d09263 0x259641283b292b3) (w 0xf263fd89310791 0x24c6193895f0649 0x117c4afc20709a9 0xf2421983210896)) (q (w 0x174c34285f30c26 0xcdc19c833f056e 0x2014295842109f6 0x19f430d88271042) (w 0x1c2c16b86791242 0x12b44b283b30e2a 0x1c4438087090912 0xe0415d43c98942))) (q (q (w 0x5341d786a28a57 0xcec19c895d0a56 0x20141e684210146 0x248433e88f5104e) (w 0xf2438682fb11f2 0x254a1d7c7010e12 0x209c4028421066e 0x1c4c1d789210cfa)) (q (w 0x16a438783c50e22 0xcdc17784ce8793 0xf2433e88050842 0xf142d4870f075e) (w 0xe144a743c98e26 0xcdc19d833912ba 0x20141e684210146 0x248433e87b5104e))))) (q (q (q (q (w 0x1c3417d88f90cf2 0x1c0438483af0792 0x16a438783c50e26 0xebe21b84988147) (w 0xbec38684a50765 0x11ac2c685dd1262 0x1c2425084c108be 0x19d21d9c70b0e02)) (q (w 0x24c426d831f086e 0xf0c389870b0766 0x16342ee870f067a 0x13fa1d9c7010e12) (w 0x1efc1e4c523045e 0xadc32983b308c2 0x17b4421836905ae 0x19e433e867b0f6a))) (q (q (w 0xc7c38087090e1e 0xf9c1e1841d0e26 0x1c4405183e907ca 0xdc42754369878a) (w 0xaec26dc3950767 0xbec246842d0f4e 0x256c25089650e1a 0x1afc1f18921113a)) (q (w 0x1c441f4871507d6 0x14ae0518369078a 0x14721d9c5070765 0x13cc4ab43c98792) (w 0xaa233ac7150f92 0x55410388f9852e 0xcfc342867504aa 0x194c1e48449064a)))) (q (q (q (w 0xecc15d82d7056e 0x1c3421c82fb091a 0x1c0438484a1095a 0xf941f383e30e22) (w 0xfa438a83eb0d7e 0x248444e86790f6a 0x256c385867d0bda 0xf8c38983690a56)) (q (w 0xfa438a83eb0d7e 0x13b2051c3c50146 0x7fc1af43698a12 0x1f4415c84cf09a2) (w 0x13cc121851d08be 0x7fe389853f0a72 0x189433c87b512c1 0x11bc29042438b1a))) (q (q (w 0x73c29643c58a3a 0x89c0ba84a9098a 0x174c309843109c2 0x23cc28f851d08d6) (w 0x19e43da884d09ea 0x19ec42189211042 0x8b40e7828a88df 0x13d4479852d1226)) (q (w 0x173c30083f68517 0x137c052836a87ef 0x209433940a589c2 0x230422d451f86ee) (w 0xc34083883105a6 0x21fa295c3d707b6 0x14aa29cc4ad12da 0x424418452b90aa)))))) (q (q (q (q (q (w 0x18061eb83dd06f2 0x1802312c28f0019 0x14ac21e845505a6 0x117c16d832505ea) (w 0x90c28e82d70676 0x1c0438484d909ea 0x19f42f686790f6a 0xe7a295c4470972)) (q (w 0x147c47e465381b2 0xc7c295871106ee 0x28c38283e30e26 0xfd435f83ed07e2) (w 0xcdc19f86f08a3f 0xc9402183048a57 0x294224842f0652 0x161c2f185f10a56))) (q (q (w 0x147422f84670b9e 0x2134380870909ea 0x19f42f686790f6a 0x1a8a224c3ed07e2) (w 0x157c066852b8f76 0x176c09e813b00e6 0x1c04384833b083e 0x4c1f683f10daa)) (q (w 0xaf432986a28027 0x4c2138325029a 0x3cc02c81071062 0xddc1eb83db05ea) (w 0x4e1fa86bf07c6 0xcf412184490e1d 0xfc438087090676 0x1c2a121c4f507da)))) (q (q (q (w 0x1c44389851f0892 0x19f42f688050026 0x28c38285450fca 0x172414584c48893) (w 0x11ac23785cf0946 0x90c224870f0f7e 0x4c38884f50a3a 0x1c241fa83f107da)) (q (w 0x1c1438986d50e02 0x15143f2856b0146 0x248441086790f6a 0x210c33e88050bda) (w 0xc8c09e40138cf6 0xfdc0798149084e 0x13dc17a82f907ba 0x1c2c21784df091a))) (q (q (w 0xdbc15d82d70f4e 0x1c3421e88fd06c6 0x1c240ff84a1095a 0x1074389831f0e02) (w 0x21342a287e507c6 0x248444e86790f6a 0x4c38a867d100a 0x7fe26c80a30e0a)) (q (w 0x90e26281f111f1 0x52435f83f7063a 0x1f2428e825508d6 0x19e43da87010e12) (w 0x50c38a867b1086 0xa2e33e8805084e 0x13cc29e814912a9 0x109c38a83e30516))))) (q (q (q (q (w 0xa2e33e8805067a 0x1afc12a84a10485 0xe041f7885f0fa2 0xcf421381430516) (w 0x1c4c26c81ff0e1e 0x201433c87b507c6 0x1c5433d88430cfa 0x23f20ffc0a30026)) (q (w 0xf24121c45f0ffa 0x1c0438485d30caa 0xa2e38a870507c6 0xa2c1c382430a39) (w 0xcec19e83390e1e 0xf8c389831f066e 0x1c1438883770e2a 0x1b5c06c891c8487))) (q (q (w 0x109c19282bd073e 0xf6c17a80590486 0x7fc388837707ae 0x1ed42f688050026) (w 0x1c141f186790cfa 0x81c15440138146 0x7fe0a6852a8147 0x4e009824391ea)) (q (w 0xf72145c2c9110d 0xb9c22b42c9861a 0xbbc3fe42f988ba 0x2374215432585d6) (w 0x11dc47844498742 0x147e49d86a288df 0x204a009c0130f8d 0x100415d43a7874e)))) (q (q (q (w 0x17261d682ba8a57 0x1f322f8c7cb0849 0xcf42134653867a 0xce01981928ceb) (w 0xf741b182f510f9 0xcc22a46d587b6 0x81c268403388ae 0x1bc61d689488daf)) (q (w 0x15c0e140138026 0xefc1db82ba8f8f 0x12bc422853e876f 0xefc3e3849e877f) (w 0x41c1ed43bf87ba 0x1f46250895a8f8f 0x209633c884d09bd 0x14fa422c45f089d))) (q (q (w 0x1bd2257c4af0536 0xbda37ac2990536 0x12bc35f42f786ca 0x4ea1b2c3e307d6) (w 0x12c429d44af81a2 0x176617a85d890fb 0x22c247cc2cd08a9 0xe343ec40498092)) (q (w 0x244e034813c9163 0x20c248ec1d70385 0x244a498c07d00f6 0x32c09f493b81e6) (w 0x1c1a4a7c0691293 0xe4c45842438486 0xdcc4a4890a9163 0xdce03489310576))))))) (q (q (q (q (q (q (w 0x2526183893b07b9 0xf74497c0b5125d 0x64a4a9c3070fb2 0x255e19989558056) (w 0x23e4166845d034e 0xb344ab495d887a 0x13d42974957834e 0x16362c685dc92c3)) (q (w 0x1f7a4b2c2f50661 0xc2c198494f929e 0x25a6498883112cf 0xaec1a6847d11e1) (w 0x231e1a688c688fb 0x12b419288e10575 0x203c189833292d7 0x32c3d94313859a))) (q (q (w 0xb0c333496d9216 0x25c611a821e92df 0x244a4b9c4791201 0xecc15d4945928a) (w 0x25de256895892eb 0x109a4bcc5d30ca9 0x255c19b84c10c16 0xb3447c845d08be)) (q (w 0x123c32280488983 0x19ec334889d1086 0x1c04384842f1242 0x1c3438784a30026) (w 0x182e23a88f88093 0x112c322c45f11e1 0x197a334c333057a 0x252232fc51d066e)))) (q (q (q (w 0xb3c30783350fca 0xc1c19b8601084e 0xfd435f83e312a6 0x1c1c12183e90e0a) (w 0x1c2a300c0130e06 0x10f402484a30982 0x4c38186010e1a 0x90c1f483f107da)) (q (w 0x1c5438787110e0e 0x1f641a688548093 0xfa438283e312a6 0x4c38187070486) (w 0x255c27a865e8983 0x182c22e845f0e26 0x11f2300c2cd11f2 0x4f407983db06de))) (q (q (w 0x22ba23ec66900d2 0x13d428e80a505ba 0x109c19b847d0e26 0x196c2b388610c36) (w 0x19f449086790c0a 0x1804385842f0ad6 0xfb41f187010e12 0x90c1f4870507e2)) (q (w 0x1c0c38687150e0e 0x124260843d0026 0x124a024c7150e22 0x215c48c447d837e) (w 0x234401480cb0983 0x3cc0838831059e 0xf8c1bb824107b6 0x4c38183f50d7e))))) (q (q (q (q (w 0x1c541f487050092 0x1f1a024c7070486 0xe341bf437d86fa 0x182e4b686fe8c03) (w 0x183c3f287df071a 0x1fac37f465f859a 0xb344a283328cd3 0xaea37fc0130e06)) (q (w 0xbac32f837306c2 0x1c0c30787e50dfe 0x19a21b0c7050026 0xcdc19980690b12) (w 0x1c0c1668361084e 0xd8638387050026 0x11e426881a308b5 0xdce256853f0dea))) (q (q (w 0x132415d83950a81 0x1e9c0d386f512ba 0xdcc21e845d08aa 0x1afc02483e306c2) (w 0x1c1c121870507d6 0xd860098703059a 0xdce05a80af1215 0x15064b4893110a1)) (q (w 0x118429187bb0a3d 0xb0c15d83a30e26 0x4c38189450666 0x19f42b3865b0e16) (w 0x15ac3028427066e 0x70a28fc7070e1e 0xd9424c849b0616 0x244c198430b895a)))) (q (q (q (w 0x128424682f5078e 0xaf4225845f099e 0x186c21383370cce 0x19e43028567113a) (w 0x10bc2b5867d1242 0x10ec28f830b0e1a 0x1c1438883610e16 0x1c0c12180490e0e)) (q (w 0xbbc3ed43618026 0x18bc4a4436588aa 0x254c1838337066a 0xb3412183e30e0e) (w 0x64a1e3c0130e06 0x69c17688551182 0x10f447c845d12ae 0x1c0c1b082cd078e))) (q (q (w 0x68c0c942ed8026 0x117c25e88e2878f 0xccc25082bd0896 0x109c49d848d066e) (w 0x18142b3889d0c36 0x15ac33e89210cf2 0x1f6417a870d085e 0xf8c38383d707b6)) (q (w 0xd8400987030486 0x12f638882ed0e16 0x24ba1dfc307077d 0x218421386d5066e) (w 0x15ac4908605113a 0x1c1c1df870d085e 0xd84024824307c6 0x1c2c21d80130e06)))))) (q (q (q (q (q (w 0xbb625e871105da 0xae4161894f11d5 0x139c43f43618ce6 0x1a141a4870f0616) (w 0xf8c1b0837b0a82 0x18142b38427066e 0x4c381856b0cfa 0x12417687070486)) (q (w 0x1f44246430b8e0a 0x163c198818105ea 0xcdc1a28587128a 0x159c402889d084e) (w 0x1c24387867d1242 0xf8c00987030e02 0xf9c02482ed09b2 0x90c1f586bf07ca))) (q (q (w 0x182a1b0c70d0e0e 0xaec30783710fca 0xc4c19b834d084e 0x111c1b080130e06) (w 0x1c1c38282ed0616 0xdc616182ba86c3 0xbb44a283330766 0xcdc00987030092)) (q (w 0x159c4028707084e 0xc2c1b084390cfa 0xa4260430b8e0a 0x242c1b980cb1062) (w 0x17121b0c0f3059a 0x32c37e813b0f7a 0xf0427982c3073e 0xd8421c83b309d6)))) (q (q (q (w 0x1c4c07987bb0d46 0x1bc412083db0fb2 0x90c1f1870706ee 0x1c0c185804905da) (w 0xb1c19940138026 0x1c1c0ff80128093 0x7fe14781268027 0x199a009c8c90025)) (q (w 0xaea121c2e5064a 0xbb61c982c785de 0x1c1c2a786f10e25 0x10ac1dc88128617) (w 0xefe06888fe86c3 0x14ea25ec5090a79 0x232418544c18a12 0xe8446e40138026))) (q (q (w 0x147e2f686308617 0x23f22a0c56904f5 0x14ea305c2bb071a 0xe5428b462f83ba) (w 0x6a424345178a4a 0x3e41e5465f85de 0x19ce1c687de8cd3 0x129a342c8d1059e)) (q (w 0x157a236c46b08da 0x1572253c0fb01fe 0xaea35fc0fd0202 0x102c45c4407880e) (w 0x3c00686da8dab 0xf1e01583c68deb 0x136a37ac0090de9 0x8d429e46ff886e))))) (q (q (q (q (w 0xf7405a83d68e07 0x1c1e2f383268e0b 0x1bd21e4c9790791 0x14fa384c293051e) (w 0x1b6a385c1d903ba 0x192386c07d00f6 0x77e094812b03be 0x1c3e13282690de9)) (q (w 0xbd441a886f111d 0xe54382889309de 0x3cc15d83931162 0xb0c1b988330166) (w 0x1fb41bc80af073e 0x1baa389c88310f2 0xcca38ac3d9015e 0xf6a3dec2cf00fa))) (q (q (w 0x24e438a47c7910e 0xf6238ac7ed10f2 0xcb419a88c500a2 0x231438a47d18612) (w 0x1f6e46382ba8e2b 0x20c63ec88c511cd 0x117422f81830f89 0x196c45b47c588aa)) (q (w 0x93c460810f08b6 0x13bc10580b102da 0x1dec12f87c5087a 0xe941ca83a31102) (w 0x220c06588310a86 0x1fb420a82cd0fa2 0x205a3e2c8791216 0x116c12f85210306)))) (q (q (q (w 0xaec37882ef0ef6 0x32c2a184ef09e6 0x35c44080b11106 0x1f143ef80290dd6) (w 0x1fb420a82cd0fa2 0x115240bc8791216 0x1f1440b843d058e 0x1fb443c82cd1062)) (q (w 0xe7c38a832c858f 0x1c5643c87ed0fa2 0x1f161288189111d 0x117c29186650b66) (w 0x10543bd88330a86 0xb1c3e288328ccb 0x1bc43bd825f0196 0x1eec440839f1106))) (q (q (w 0x23843be4817882a 0x123429084a109ea 0x16bc08788950cb6 0x224c40b84150a86) (w 0x1bc43bd825f05ea 0x1c543dd88811106 0x105441888350ef2 0xb1c41988790fda)) (q (w 0x12842678776902f 0x225432d848d10ea 0x1ea43e285af021e 0x20cc41a8665102e) (w 0x32c4188893058e 0x1bc43bd825f05ea 0x1eec440839f1106 0x10543f688790e2a))))))))) (q (q (q (q (q (q (q (q (w 0x2c4014816c821f 0x43c26d84f10fbe 0x20c41cf84390fa2 0x43e16387ed10f2) (w 0xb0c15d88b10fd9 0x136a0b6c879021e 0xb1c15d816d0872 0x5b643c810f0586)) (q (w 0x1fb41c9871307b5 0x43c16786eb082a 0xa2436444cf90f2 0x19961f184010a5e) (w 0x3d41ec84010d91 0x11a444643d981e6 0x112c05281b70422 0x185c323827b04f2))) (q (q (w 0x19c433582890ad2 0x150c20086650d92 0x1ba43b887ed0786 0x90427a8381082a) (w 0x1cd41ec83a30ef6 0x133c18488890efa 0x20cc3f68893106a 0x43c16182bd058e)) (q (w 0x10540b6877910f2 0xaec43c87ed1162 0x43e43c810f0586 0x21e41ea87a90659) (w 0x43c1ce87ed06de 0x1fb443d83dc82db 0xe7437883648483 0x21e2163c4b9021e)))) (q (q (q (w 0xe8e0b687ed0b22 0x1fb4087836f0f51 0x21a40dd873487b3 0x21e41ec832d05ea) (w 0x20d4449888f073a 0xddc21e82c71066 0x5b412087ed021e 0x1bac03e84150f4a)) (q (w 0x43c1bc88790746 0x21e43ef80690fda 0x43c1ce87ed06de 0x5b6455848c80fb) (w 0x1df442082a10a79 0x213426f84f309ea 0x1dec3bc83630c5a 0x1e9c41988350de2))) (q (q (w 0x1f43bb836f0576 0x43c1bb8415087a 0x20d40b6887b0fda 0xaec3d382ef1066) (w 0x21ec3d48893087a 0x1f43bb837705ea 0x43c20a87ed06de 0x21e403e87770fb6)) (q (w 0x1fb4087836f082a 0xdbc1b8832c80fb 0x43c03e83d110f2 0xf7203ec3d90fda) (w 0x1f8a087c3e111b6 0xb541cf416d86f6 0xb1e1bb84f08483 0xddc275823909e1))))) (q (q (q (q (w 0xe8e0e5885c85ab 0xddc16a821f09e1 0x11740d3819285ab 0xe3446843d188aa) (w 0x133e216849287b3 0x9da2a1c8eb11a5 0x247424c45918b7a 0xec435545bd893e)) (q (w 0x191e166845c8c2f 0x43a332c2bd08a1 0x19c619a833105c6 0x1a22375c2cd07a1) (w 0x163415f471383ee 0x2184271458d8556 0x1c562d081e889c7 0x242a3e2c2170499))) (q (q (w 0x1f7a339c2cd0ce6 0x21723e8c38d073a 0x116a3edc2b1087e 0x62421847e3859a) (w 0x186644e86188fdb 0x11722c8c59103dd 0x25ba015c02b005a 0x210415d402d85d6)) (q (w 0x20c60c48772902f 0xd3447882e70665 0xffc48787c6869b 0xa0c13b48338572) (w 0x1ac3454835841a 0x1e441f484180f2 0x20c6418871e90a3 0x154419e8707084d)))) (q (q (q (w 0x1cc407a86c48e0f 0x1cf407a86ce90bb 0x21be19e832690d3 0x173243ac8a50a89) (w 0x1b7a43cc00d0012 0x21ee007800d0012 0xf4e1e9838f06fd 0x115a440c4b509a1)) (q (w 0x22b428a4883886e 0x237426a45138a26 0x9061bd8240911b 0x1d6a188c31107c1) (w 0x10bc391488f9166 0x1bde27986f69127 0xaea452c4b30a75 0x221c207435986b2))) (q (q (w 0x22ae1cc89631026 0x11ba456c4610985 0xaa2237c2b911ba 0x14fa457c1a50346) (w 0x1342455c53b1156 0xfac47a48b388ea 0x22e642684e4916f 0xaea460c2fb0799)) (q (w 0x128c32148c786b6 0x6ec24746438a92 0x129617784a491a7 0x1e8a46dc05b0385) (w 0x20ae415877d0a9e 0x1f5621787d50cf5 0x210c263846d0989 0x13403248e18cf6)))))) (q (q (q (q (q (w 0x2102471c12b025e 0x205a47fc35106ba 0x2202487c525072a 0x514257491388fe) (w 0x80c0fe86f4895f 0x1c940d8849c923b 0x24c609686c0925f 0x24c249dc0f301ea)) (q (w 0x17c07980f507c6 0x2014042813d084a 0x19f402fc56d0ace 0x23b43438349010b) (w 0x80437a456d8a9a 0x7c42b6493183f6 0x15b6498891d0e4e 0x1b044a2c3fd1001))) (q (q (w 0x1fac07980f50e3a 0x1c7c2c48949827a 0x1c5c15082a70ada 0x1cac48e87270a9a) (w 0x15b649888ed0de2 0x52c38f83ab0d49 0x24c4343856d029e 0x1f6464807c8adb)) (q (w 0x247646e83590411 0x91a498c0790e35 0x14bc05c820b09e6 0x2024410811904f2) (w 0x108a05cc2890afa 0x1c7c1f1811980fa 0x108e37888c9105e 0x1a403c88290e35)))) (q (q (q (w 0x1f2c211457d827a 0x1bc4464882f00fa 0x1f2e3dd86a48847 0x232438f8423029a) (w 0x4bc06282ba8847 0x1b438d88bf00ca 0x10ac38f817f0d0e 0x1c42af40c581e6)) (q (w 0x334067813d0bb6 0x24a43f2831b068a 0x5342a288f50f9a 0x3041e040cd8702) (w 0x33439348bf872e 0x1eec10386a50782 0x22fc09580f3018a 0xa8439086d90e32))) (q (q (w 0x1c7c03e856d0dfa 0xa9c211842b105e 0x2e430340c58de2 0x14f439680b987ea) (w 0x15b415082a5048a 0x3d4378882f00fa 0x10ac38f81490e2e 0x2e2066c2a70846)) (q (w 0xaea05cc14901ea 0x1cb4303c53d0a1e 0xa9406286c10172 0x1f42b687170542) (w 0x108c215882f0e3e 0x1bf205cc6f1054e 0x52407a80b90afa 0xa9c03e842b0e3e))))) (q (q (q (q (w 0x1f42c487170846 0xa9c211842b105e 0xcf43e140c58de2 0x534414871b00f2) (w 0x21c3dd87270d4a 0x3cc0268065040e 0x314360812b025e 0x15b40bf86fd0542)) (q (w 0x10ac417871f00fa 0x2e437882a70846 0x181433a8726818b 0x4f4343857f040e) (w 0x2492036c07900da 0x1b438d882900d2 0x1bc405c882f0dfa 0x1b0406086a5029a))) (q (q (w 0x31403e856d019a 0xa9c211842b0e3e 0x1c6c03c870680db 0x81c04387270092) (w 0xbd4027817900ca 0x40c096871d07ba 0x1a940a6806d01e6 0x33436080c1017e)) (q (w 0x10ac38f80b9018a 0x5fc38b86fd0542 0x108c153807d0ada 0x6ec17a892e8093) (w 0x13140f583270942 0x1b642188150bd6 0x2e60bf8607096d 0x1c9c2a6806d0cf5)))) (q (q (q (w 0x1cac38b81f1040e 0x12419b807d0de2 0x2472036c6fd00f2 0x52c38f86a5076a) (w 0x15b40bf817d029e 0x19205fc04900fa 0x40c49d871d0592 0x19603e892501e6)) (q (w 0x159c02f89490e3d 0x1c940dd81eb0b3e 0x1cb42a380bf00ca 0x1a1c10484cd0a7e) (w 0xa840f8807900da 0x1bc439587170dfa 0x1f42b6817f02fa 0x12419b8423054e))) (q (q (w 0x1c7c417808480bf 0x1a1c10480bf06a2 0x1bc438b82a103e2 0x1f42b6817f02fa) (w 0x1c6c0248337054e 0x2384396406580be 0xaec417853f0702 0xd3c1a987270172)) (q (w 0x1c64032806d840e 0xa840f887210db2 0x15b411286f10e56 0x12419b842300fa) (w 0x23b2032c05f0e36 0x17c38d806500da 0x8942118049066e 0x1bc4395807d0ada))))))) (q (q (q (q (q (q (w 0x1c8436c87190542 0x233c29e404983e2 0x228a02fc2eb118a 0x2d41e9406583ba) (w 0x21620c894080db 0x258205ac00f0c19 0x10643f540bf8a8e 0x3361758242818b)) (q (w 0x244a0bcc1670fb5 0x153448b41dd82f6 0x90e2a388f28413 0x11b2150c5510b51) (w 0x110430842c98882 0xe06209886e869f 0x13b2150c4130541 0x24da1e9c6610a32))) (q (q (w 0x10bc226446d8052 0x14661838670899b 0x125c02d81d702d5 0x115c17c848680b7) (w 0x162c2db826082d7 0x126c46d849883af 0x121e25b849a84c3 0x125e3c584610f3d)) (q (w 0x24006800f0bad 0xee179803a8adb 0x21f2179c5fb0925 0x5ba289c4b10a26) (w 0x15f6004800d001e 0x230a2c4c4f50e55 0x16de1cf85a985ca 0x19b405f45d78a7a)))) (q (q (q (w 0x1bdc29745fb8a8e 0x80c46a452f8796 0x9ac23d85168c1b 0x184613585248a2f) (w 0x15f2336c217049d 0x1846292861104ce 0x1a8233ac49f0d69 0x1bde004800d001e)) (q (w 0x4237ec8fb0a79 0x46007800d0012 0x3c00680090dc5 0x1d540c4871a8dc7) (w 0xc641c2858c8e0f 0x3d436347c385b6 0x1f6e09e80c50d8f 0x10bc469864b09c1))) (q (q (w 0x11d4019464b842e 0x138432481e88fd7 0x6ec07a86cc8c93 0x1604404827704f2) (w 0xbec3b048438fb6 0x40c363486f8ea2 0x234c44f824c8d8f 0x21f610b842f0312)) (q (w 0x11cc18c83850c4d 0x139427082db033a 0x7a422684510926 0x205421781bb10fa) (w 0x21842d788950fa6 0x62410b824d0b56 0x15960c485648c4f 0x21f638b81bb0e49))))) (q (q (q (q (w 0x3400780091019 0x228e2a787cc913f 0x22fe0a5814d0d1d 0x23560f587e90189) (w 0xc9a43cc00f10f1 0x1242403c1eb100e 0x238625088db85ea 0x135238ac7150a89)) (q (w 0xddc2a148f386aa 0xddc17683da91f7 0x244e2a4867a85db 0x7b40f480410745) (w 0x245e07a84ae8747 0x11140cc822f02e9 0x249603c8750923b 0x1fbc39281890f0d))) (q (q (w 0x128c469492f83da 0x18262ba8608926f 0x24ee081806b0279 0x176a4a0c3ed0ba5) (w 0x25024a4c3f107da 0x184c0c0494187e2 0x7e00f818e929f 0x254e23081890899)) (q (w 0x123a4abc06912c9 0x68c019495d912a 0x1ec18483308067 0x259607f855292c3) (w 0x244a4b4c4750a49 0xcca4b6c4a312ba 0x25be1a884d508a6 0x112a2a0c5410a89)))) (q (q (q (w 0x209c29743218642 0x3542a9452f9042 0x25e64ac88869043 0x10aa334c3eb0cd1) (w 0xe14280405f80be 0x10ac1da83588a03 0x25ee281853c876b 0x113422882db08e5)) (q (w 0x25f625088d288e7 0x9324bfc20711e5 0x94a4c0c25d030a 0x25924c1c1ef026e) (w 0x6142ad896581f6 0x20d44c18287030e 0x16cc2d0892b04ee 0x208241ac5450ad2))) (q (q (w 0x61442d482181a6 0x26160d981b9030e 0x139243ac1bb10e9 0x195c21884e10a02) (w 0x14062ad85610b1e 0x5d421884f909c1 0x1c42ae45618c26 0x141c29e465780ea)) (q (w 0x130c16e8470930f 0x11c60e781d3098a 0x205a261c4ad09a5 0x102440048178726) (w 0x262e3f481ea9313 0x14be1f481030a5d 0x127c43980570ce1 0x40c40c852e80af)))))) (q (q (q (q (q (w 0x14be1778482893f 0x135231cc6390955 0xcba1adc47706b6 0x1e4062481985ea) (w 0x263e24082ba931b 0x124244dc2fb1135 0x56c1da495792ae 0xed6031812e82b7)) (q (w 0x1db232cc6590439 0x4124c8c7a307d2 0x7ba082c5590af6 0x19622bdc13f0fd2) (w 0x22ca32cc1650142 0x1dda3f4c1e103b2 0x81426a48b38a92 0x4fa102c35508fe))) (q (q (w 0x1904263447f80f2 0x19060c4881e898f 0x207e1f983ef0bb5 0xf324c9c43d08ad) (w 0x24842f88827062a 0x18c096499587ce 0x266601a808a932f 0x1c5a4cdc2390169)) (q (w 0xa6c4cb499d8206 0x30414c812a932f 0x21ae43587948533 0x23242cc85904a5) (w 0x85c423499f80c2 0x268e01a80f09343 0xf2a4d2c33b0841 0x4a217bc3cd05ee)))) (q (q (q (w 0x3c2ea4129918a 0x22022eac00d0012 0xa32268c4d103c2 0x141429249a78ff6) (w 0x1394427827c8a0b 0x24fe0dd893e909f 0xbce0dd82f30109 0x144a4d4c1890999)) (q (w 0x1bc43ca4513852a 0xa54148857c9357 0x1a0a4d7c47b135b 0x22924d8c149029e) (w 0x4f24d9c17f0522 0x3d442449b58fca 0x26de3a087a30da6 0x26e62a8854b0f39))) (q (q (w 0x26ee39e81bb0f21 0x1cc24dec0c50e85 0x6ec2c849bf80f2 0x1c4e389873c8b23) (w 0x1b22483c149120d 0x2437349c1828e 0x1a72004c00f001a 0x25ca006c14d0292)) (q (w 0x40c3a049c3895a 0x53434049c58eda 0x7ec15449c7829e 0xa3c43c49c982aa) (w 0x273618385bc9397 0xf224e7c0b51045 0x5fc28943c9870e 0x274625682608a27))))) (q (q (q (q (w 0x120a4a1c4db1285 0x26f43b74483875a 0x272614989c8937b 0x274e3a181030edd) (w 0x1ac34681030d11 0x18924eac13f0276 0x26dc3ca46258526 0x1d6c19f8696936f)) (q (w 0xd96166836493af 0x27663a181bb0f2d 0x1e44df81030e9d 0x22924edc13f0276) (w 0xb941e0462f8c5e 0x11843eb49dd873e 0x278616687de93bf 0x22024f1c1550255))) (q (q (w 0x5ec101888188f2 0xd041a283c893cb 0x228c47a82090cb6 0xaa21e4c4610ad6) (w 0x1cca312c1530c4a 0x131a07bc6c301ee 0x1fdc0f544c788c2 0xee0d7803a8d87)) (q (w 0x24723fbc1e300cd 0x104433448a382c2 0x105620a89068cd3 0x145a289c6f10a25) (w 0x104c48d451782fa 0x22b62a688ac920f 0x19fa48dc54f1349 0x5944c2467f880a)))) (q (q (q (w 0x18e62218638923b 0x216a0b8c17108e1 0x106c428447182ca 0x127e208849e8837) (w 0x241a208c411116d 0x104c48d48518a9e 0x216e20b88c08827 0x24ea33fc5070cfd)) (q (w 0x152431d44198832 0xbde20b82f68c77 0xc9a20bc54b093d 0xae41af449f867e) (w 0x181e4438606916f 0x1a4a036c06d0b6d 0x23060dd89bb03ee 0x1b3a0a5c14b0d05))) (q (q (w 0xa3c44f4683828a 0x246e14782a8920f 0x52e48481450295 0x10aa243c1e1090d) (w 0x18fc3df490987f6 0x2704347463f915a 0x1a0c35b48ad9362 0x1134011858c8d07)) (q (w 0x5160a286c88047 0x64249dc5df057d 0x162c3f885950002 0x110c469400182ca) (w 0x8a40cb8001087e 0x24fc13d81ef039e 0x227440a81bb0fde 0x40c2c085851012)))))))) (q (q (q (q (q (q (q (w 0x646409853e8003 0x26320cbc20b127d 0x2392221c0790002 0x804154458b829e) (w 0x23961cc84ee8fe3 0xf6a4b3c07b12cd 0xb6422749858806 0x21dc0ea89d085b3)) (q (w 0x14de29b897883ab 0x222a381c2390e05 0xd544b04245848a 0x16f4168843a92c3) (w 0xb46002830710e2 0x1c1ec837f11a1 0xd4433f834a86ff 0xf661ba88fc8697))) (q (q (w 0x23404981db00cd 0x1b04424871683b7 0x68c0ee48498e4a 0x68e3f5847508ae) (w 0x219a063c0ad018d 0x151c3ce44759206 0x15243cd47eb8a9a 0x40c1e549038a8e)) (q (w 0x6ec46a43cb80fa 0x80c0f880110012 0x271c45f86ae8013 0x235603e88f48023) (w 0x7ba4bcc5f910b5 0x167603e81890b3a 0x1f43a8894b0d55 0x105e40484169297)))) (q (q (q (w 0x10b42b4819709d9 0xbec42d82f30bfe 0x1fac3d141978206 0x23241c9840c85e7) (w 0x17fe251889a881b 0x23d4150814d0d6d 0x26343b047a380fa 0x15ae03e856a8fd7)) (q (w 0x269603e88f50ec1 0x21be3ba886f0109 0x206e03e881b0275 0x1dd43b081970ea1) (w 0x1d740cb89aa9363 0x26c42a7876d0a9e 0x26c6405827c832f 0x26ee3ca854d0f21))) (q (q (w 0x27063b6854d0ed1 0x271e3a8854f0eb9 0x274644f854f0ad9 0x1dd24f3c20303fa) (w 0x4c0dd886b0a9e 0x153c3b049e980fa 0x7f426b49eb8eda 0x1e342a6878893db)) (q (w 0x1e406881408f1b 0x1f438f86af0206 0x133e0dd84ce93df 0x103a4f8c1fd09a5) (w 0x103e2068393074e 0x27ba4f9c25f0e3d 0x4c3a8886f0bf2 0x12c44f645f980fa))))) (q (q (q (q (w 0x10241f185f890df 0x17e6206840f0f76 0x1abc3b989f313bd 0x103c4b187bb094a) (w 0x1dec4b5882d0eee 0x1f420685f9074e 0x23d44af8010881f 0xf0417787b907c6)) (q (w 0x17e603e841d0726 0x14cc284800909ad 0x1aec0cb814d00f2 0x21bc2fc854f138e) (w 0xf8c1e087b905de 0x4c207841d0726 0x263dd807d081a 0x19f440287a31295))) (q (q (w 0x65e03e841d105a 0x103c1f187bb0012 0x25ac3dd81968013 0x10341f1840f0012) (w 0x153c0a689a48013 0x1eec356876d0ec2 0x2420683a707c6 0x65e23d86108013)) (q (w 0x1bc400443938872 0xbce48182f28013 0xf0634881890d0d 0x2392207c17b1101) (w 0x25e409e44d7871e 0x152c3af45f980fa 0x10b42de47a38ea2 0x1e240c487268f73)))) (q (q (q (w 0x26e4459877c90df 0x10361d3840c9103 0x23d4459c14d0d4d 0x1f43a0854f0f76) (w 0x24206873507c6 0x39c09340098de2 0x19e603e8678881b 0x23ba252c4a50575)) (q (w 0x15f44e748e580fa 0x223e447875c91df 0x16ee13c85bb017d 0x4fa09dc07d0275) (w 0x1f4213413f80fa 0x4f603e813c884f 0xf320a0c07d0281 0x1f421243cd80fa))) (q (q (w 0x108603e8420884b 0xc9a1e7c07d079d 0x1f4194432780fa 0xcae03e832a8653) (w 0x20e241fc07d107d 0x1f4121483980fa 0x23d603e89328487 0x15123e4c07d0f91)) (q (w 0x1f4490454580fa 0x19f603e867c9207 0x24aa33dc07d0cf5 0x1f4494492180fa) (w 0x4e03e80129253 0x190a3e6c07d0f99 0x1f43ea464380fa 0x209603e88248fab)))))) (q (q (q (q (q (w 0x8222f8c07d0be1 0x1f4257420980fa 0x201e03e8806895f 0x1f6a33bc07d0ced) (w 0x1f42fd47db80fa 0x211e03e88468bf7 0x244a48bc07d122d 0x1f4421491380fa)) (q (w 0x24ae03e896c9087 0x18ea43ac07d10e9 0x1f441a463b80fa 0x1c5603e8714906b) (w 0x2652320c07d0c81 0x1f42a0493380fa 0x252e03e89b48a83 0x26821dfc07d077d))) (q (q (w 0x1f41e4496d80fa 0x1b0e03e86c28793 0x127a2bdc07d0af5 0x1f44ea449f80fa) (w 0x1f5e03e87d692f3 0x248a4cac07d13b5 0x1f4329492380fa 0x131e03e84c68ca7)) (q (w 0x11fa48fc07d123d 0x1f42c5447f80fa 0x162e0c4885880fb 0x150a4d0c06b027d) (w 0x3cc065876b10aa 0x215609e813f018a 0x18f4212831d0989 0xca218ec3410c0a)))) (q (q (q (w 0x3d409e49a580f2 0x1ac4c5813e936b 0xe2404c85d09317 0xe261bc890a8133) (w 0x21e22e8c5e70849 0xa4c147811f1142 0x98c0ce87149143 0xafc3df81bb089e)) (q (w 0xad41598385121a 0x16e42ee85f306da 0x83432b85570006 0x6241298251042a) (w 0x1d43ad88bd0f16 0x1f4c0a083cd00f2 0x159c2fe85b30cb6 0x19f42a2856b0cf6))) (q (q (w 0x1bcc3a6872911ca 0xe2a880f30196 0x22c4e4820110f1 0x39607280e70182) (w 0xc14783e3025d 0x81c100879910f2 0xe35c80e503f6 0x22c01a80e90c49)) (q (w 0x1cfc3b587110006 0x184028810900b2 0xe34b86b9007a 0x4ba045c26510f1) (w 0x236072808d118a 0x128422d863f0f15 0x13cc1ca8511129a 0x1e7c32f81c5048e))))) (q (q (q (q (w 0x1e6443c8265076e 0x22840f882070402 0x1b4408d812100c6 0x22e134808a81cf) (w 0x23403180e70552 0xbc01280311142 0x2bc00185cd0052 0xe36886970d72)) (q (w 0x364012c0d70b99 0x2662018c6d100c2 0xa4c14788790402 0x1b4401880e5024e) (w 0x1dac44a85fe8063 0x12741ee89130f26 0x1e6425b87110eb6 0x231c03d805300aa))) (q (q (w 0x29c06180c90b9a 0x1e8401480950252 0x14c025802480a7 0xa3c14b8879006a) (w 0x22c01482a90e7e 0x21e406081fe804b 0x9601280870402 0x18c149840d1391)) (q (w 0x1b440018031004a 0x53c0a486b90d2e 0x252001c143029a 0xe6c07580258f52) (w 0xa4c4e4812d024e 0x92014c1fb00c6 0x30443c8201006a 0x272a012c0290186)))) (q (q (q (w 0x940788127006a 0x21e2012c0290116 0x22c06081230fe2 0x22448d88788063) (w 0x9401880f1006a 0x1b44012c0290116 0x50c0a781490d2e 0x22407840298006)) (q (w 0xc608f811b0552 0x4bc07788c50129 0x18c14989c901da 0x268c43c403583f6) (w 0x14e045828f023a 0x3c409780371185 0xaa410088790182 0xd4045803100a6))) (q (q (w 0x53c0a486970da2 0xe01480030286 0xe001814d0d71 0x1512014c0f30281) (w 0xd60a080318fca 0xe00188c90ef1 0x7b201bc91d04a1 0x102402f4053923a)) (q (w 0x1ee03d899e80bf 0xca2043c1bb1241 0x22619e84270bce 0x22e17582e511cd) (w 0x1e7a046c1f70f59 0x3062a780a78de2 0x642064c5e9064d 0x14f2072c4ad12ee))))))) (q (q (q (q (q (q (w 0x252c2f740e78476 0x23c02787f681d3 0x33440940eb8662 0x62410b8648819b) (w 0x74c0e6827a81df 0x47615e88a88237 0xcaa074c0e9064d 0x1ac09e411f85ea)) (q (w 0x1ce432087168243 0x202c13d4123925e 0x4a625688aa824f 0x1d7a096c3e30849) (w 0x138c48141918a92 0x74e03c8140839b 0x4620ffc35509a5 0x11e426a423b87d2))) (q (q (w 0xace1338504848f 0x249a15ac8950cf5 0xdb625185490ad6 0xe6e0bf850d1149) (w 0x204c20284771119 0x10162f6867c876f 0xf1e22c83c70665 0x7b40f788c10e25)) (q (w 0xc5618a83008813 0x19da206c8170855 0xd5c1fc442589ea 0xd0c1a3858688b3) (w 0x12761d482f28687 0x12de19985a90855 0x1cf215ac2b50925 0x1512271c7690206)))) (q (q (q (w 0x85c49045058f9e 0x2440ac803a8a1b 0x81c047c8f3011e 0xccc1678331009e) (w 0xe9401d8092809f 0x78c03382bb02aa 0x81c26a81ff011e 0x13c19982c3059e)) (q (w 0x186c3d780a68077 0x1ca40c482bd0cf2 0x1e2c009803b0f32 0x1de2027c333059a) (w 0x15342a8879f0752 0xee01d8799009e 0x4c03581f70c81 0xd243e6404f8e52))) (q (q (w 0xc1d487790aa2 0x13a047c03b0d2e 0x1e2c047879f0a9a 0xccc01d82cd0d2e) (w 0x23e0f1853e809f 0x1daa048c00311a9 0x29e07981030a32 0x31201dc3550075)) (q (w 0x32c33940c58062 0xc6018813c83c7 0x7bc0c182f910a9 0x16742d087e50f16) (w 0x6ec03c80030a8a 0x17a167c489087a 0x1242288c29702ae 0x14fc23884a105fe))))) (q (q (q (q (w 0x9fc1428185030e 0x205413d827d03de 0x16042c28809113a 0x144436880f5027a) (w 0x1e400187830e9a 0xb3c06087790376 0x1e7a2d4c7290026 0x17362a385b98752)) (q (w 0xfec07a85f90ed5 0x14442d486d107c6 0x3043bc85cd0f42 0x1e43948003059e) (w 0xc9440942cf8026 0x15341dc879e87f7 0xee640983fb0f32 0xfee3cc854d0b71))) (q (q (w 0xee41fd86f10a71 0x3d409e85670cfa 0x1e400185110da2 0xb3e16787930026) (w 0xee606887bb0d71 0xb3c3bc80c10836 0xb3e00987290006 0x54c01289d7084d)) (q (w 0x4f407980f50da2 0x34430287e50d72 0x106c2b585450196 0xc7c39480030a96) (w 0xb3c3d0801300f2 0x20041fe86d08a73 0x5743b580f301ea 0x1f9435c898d027a)))) (q (q (q (w 0x173420d854501a2 0xb3c3d085390ef2 0x4c394800300f2 0x40c4a2876a859f) (w 0x204435c43fd81e6 0xff409d80d10a73 0x245c29c43fd8006 0x15143f287290e7e)) (q (w 0x1b440ab83fc8a73 0x1ca42a287e50a72 0x25f43c943fd8e7e 0x1b0c0f880e509a6) (w 0x11c42c780710302 0x9ec13f82850ab6 0x6240c28187123a 0x97c1278251041a))) (q (q (w 0x1d3437883510f3e 0x4c00186f30f06 0x227440480f501a2 0x245c2c185630b02) (w 0xb3c3ad88110d72 0xfec28886d10e52 0x1cfc1fe85cd0f42 0x2461f1809081cb)) (q (w 0x1a433983c90f15 0x105407a80cb027a 0x1d6c00187830e9a 0xa163cf85450fca) (w 0x13c44582eb0171 0x1b4414b853d0a7e 0x1e6404886f1050a 0x1d6c07287790182)))))) (q (q (q (q (q (w 0x1a43d0873f059e 0x3cc122812a8173 0x1ae40a980b9027a 0xa5c29e84f30b8a) (w 0x1bc43cf82850da2 0x1ca400187a10122 0x15ac32d873f059e 0x3043cc85450fca)) (q (w 0x1a5a048c0e50ef2 0x1b440a9802500fa 0x32c07980f50d72 0xc41f813d0ff2) (w 0x1f942b586050e52 0x236a012c0c10a8a 0x1e4c33881bb0946 0x3cc08180a70ed6))) (q (q (w 0xcdc321843280fb 0x125c3098189089a 0x195c3c5804f0de2 0x1f449480d303c6) (w 0x186c048802500d2 0x1e644818679113a 0x1ca400186f30e9a 0x1cfc167875b0026)) (q (w 0x9607287790182 0x1a4035803b0d2d 0x1cfc167875b0026 0xee441f4025804a) (w 0x1de406080250006 0x19a001c72901ca 0x9604980950096 0xe0201dc30700ad)))) (q (q (q (w 0x6a43fe404b80f2 0x1ac361404f8986 0x19e4bb812880af 0x1f607882f11185) (w 0x246292850b11b1 0x20e204ac0790655 0x67c0bc40a780d6 0x1e9400880a68173)) (q (w 0x153c39a40a78d1e 0x271a060c86b13d2 0x409e40e58de2 0x140c31740018206) (w 0xd4c47b82ba81e3 0x6443ac412982be 0x15b42a386fa8323 0x1a3c2a786988353))) (q (q (w 0x15e07a805683c7 0xd4448480cd0855 0x9162a3875c819b 0x16da142c98f1119) (w 0xdbc3e342cf816e 0xdd427742b98572 0x9a415442f18a0e 0x140c27543758402)) (q (w 0xdd60ac83748773 0xc7211dc54b0475 0x152c491431d8aa2 0xfee2a684c68793) (w 0x1092044c5510111 0x154432943fd8a8e 0x125e3f087bc884b 0x130e375802b13c1))))) (q (q (q (q (w 0x7ba263c7ab0575 0x1d02285c4910c56 0x21a42a686d301ea 0x1a642a686948a23) (w 0x1db42a3876e8a73 0x1a6c2a386988adb 0x12f614884bc8b53 0x16de3a085470e85)) (q (w 0x1b3a064c0c90799 0x1d022dcc6d30a9a 0x43a2e6c73d0a9a 0x1aba087c05100aa) (w 0x2d20a2c00d028a 0x34438e45e78e06 0x34447a45e98d5a 0x17e6357877b04be))) (q (q (w 0x444086804d025d 0x43612f87c8809b 0x4463a781030e61 0x1f6a2fcc5f90e3d) (w 0x4f22ffc6c7024e 0x24a2312c7db01ee 0x18fe38f86af01a2 0x190e0a7833f0be1)) (q (w 0x135446382e306bd 0x25ec0f0893485c7 0x147e28f83268c93 0x1d7a202c4050701) (w 0x134095465387d2 0x4ae329874e809b 0x2522329c2bd089d 0x197e08c84270676)))) (q (q (q (w 0x197233bc0b10389 0x1354269845f0942 0x1a5e17d83268cbb 0x1b3207bc6c701ed) (w 0x9234cc693028e 0x1502012c2010072 0x80c12340398376 0x1b0e4ce871c8d73)) (q (w 0x1b02011c0230895 0x8fc073444b84be 0x906003824081cf 0x1132225c44b0d39) (w 0x261a368c19f0332 0xc4c004440b8816 0x1cec21787388de7 0x1c4e44987248e23))) (q (q (w 0xaea394c1bb0fcd 0x262045c8b10116 0x165c0e0473f85be 0x165e1bb846c8383) (w 0x12921ddc3bb07f1 0x40c1e744a58dfe 0x1bfe0358694879f 0xaea3a6c86d0ccd)) (q (w 0x153c4d5475b91d6 0x115c0d6816a8ed7 0x1e0e2e985608ef3 0x253a243c4870935) (w 0x6ec3f787e70cae 0x195c2ce81808f17 0x7d42ad81750b1e 0x6ec49b878b03e6)))))))))) (q (w 0x163e4d786108303 0x1bca019c03308ad 0x132c032845b0516 0x2554017868480cb) (w 0x25c2017c6470dd6 0x140c1dc84ed06f6 0x517 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,1982578),(4,133605495619790),(6,85772108308513),(7,98967590600851),(8,123155504037921),(9,46),(15,10847144907794660253719),(17,7261360160768999016160686343028808),(18,64080743059822064811868305),(19,109412682498185),(20,157240564826126),(21,127008760782983),(22,128657491878089),(23,127008761307304),(24,70370891874318),(25,127558852821169),(26,70370489188366),(27,51509613241051774149857492653679403030),(28,4722848401019082498074),(29,1058470171944542347),(36,1450038),(37,12322934001327489499183),(38,66498963705985443386523794),(39,1139543212648169641),(41,50180385245266858240042181398203031566),(43,17833426938439130822189073),(45,15906463915),(47,1139534413400637597),(50,5132051341429490754513922883461286),(51,1139543212648005808),(54,133055739289750),(61,62871780292669494613074056),(62,8154289630882257092756),(66,1558296054712582203),(67,4722848400468722704410),(68,4169401053257620783118),(69,15772377295),(70,1360149213027319825),(71,1139531664621674637),(72,1139547610493280440),(74,1504245711217672239),(76,16617236399593237087901235419493253126),(81,1085470876638642321),(82,111838108835827811588194388),(83,554643082094166971829402779670),(84,544757697290793403921059741836),(90,98968060395688),(92,259997331267128355574866067462),(95,14020088512500852293692),(96,1117021365481775147),(98,576510784042172430),(99,954879131560116373),(100,27808651518889292021841934),(102,1139543211977072800),(114,123159127793742),(115,139102986379445),(116,2951834876848168452110),(117,586846450401634976841080094856),(119,2353044271366085089298874074783786),(120,76473745663680669208248497),(123,14631010331),(130,1825580289944514897476308764278790),(134,576527280541982745),(135,120409946185867),(136,119860592492571),(140,1585337444088905760),(141,1414190210337841178),(142,1044962122310148135),(143,1504313881274138638),(144,1288055334098911249),(145,91282533493029285021474830),(146,936862535235272838),(147,1292566082363932698),(148,123708951298193),(149,9298140911124588765262),(150,12987503193784427610144),(156,36572035410388215885144078),(157,157232310468630),(158,157232310468622),(159,157232310435854),(160,157231907782670),(162,123155772538913),(165,85772108693537),(173,123709823328401),(180,91819019944070),(181,9150666051479267508390),(182,133605830647955),(183,124804368777350),(184,911232676960712175905661231149),(186,14905419600110310195234),(187,92918531571846),(188,29922832695026112912244742),(192,2219279538096384770845379163306883088590256057274513768466),(198,10846928735012546469894),(199,10847144907794660253702),(200,1135039061318180942),(201,11275657350),(203,9187577554025263235241),(209,9298280541963685781730),(212,9298276004824792498305),(222,2170465435547780508135207559380998),(224,14905446625006609326090),(225,11544125578),(226,16241811602),(230,576524531696025650),(233,1288072927291588630),(234,1139543212648317117),(235,247605237042488134778759692312),(237,62870046280705570134638728),(238,9298280541963685331113),(239,66496823744058005491155082),(241,1117015862554927120),(255,1085497266461343889),(258,1121528812259319953),(260,66528239034471),(269,11289920813158069854226),(270,11289920815357093109778),(271,12081062034),(272,16241819827),(273,12416606354),(285,1585335794821455904),(288,1094501167113879699),(289,68727597850680),(290,1117005965943611470),(291,1085494517749383337),(304,129758144512172),(322,1085491219482935465),(325,1139547611231699133),(332,76472675473257231524511897),(336,62128917282895),(345,136905507012789),(346,576519582752784426),(347,14794739153262386675778),(348,139102919499930),(351,1468216364308684806),(352,1468229558448218118),(355,133605831172274),(356,2535600816102142132265419658395682),(359,121508048584851),(360,8929282597998270988423),(362,133605831172242),(364,13208337187767570735142),(369,72846340929954487597588656),(374,133606300934298),(376,1139544311086096562),(377,138555110064257),(379,57491443542417847953778846112267059206),(380,127008761258150),(384,12175256455500821782538),(385,12175328513094859710474),(386,12175328519691929477130),(389,16175079633),(392,8634062630277010899082),(393,1053969321029140687),(394,12175256457150223441930),(398,15200626076826045120544),(400,108202698242201285848326219),(402,139104396075209),(403,1504246261309063182),(404,1504246261309030414),(405,1504245711217672206),(417,117269494288329120636485649),(421,9335147004664445804751),(422,9298244509316563935374),(423,2454431560583041301546289728946210),(428,123709286916241),(429,1085494517279621265),(432,1139547610023592096),(434,1117024664487215311),(436,1139544311555596466),(437,1522266157712302098),(438,563013732679901244),(440,14228775111),(441,127007485812883),(442,103365435662481),(446,1094495670428213395),(447,1089990970483851399),(448,12322934001327489499150),(452,1040451924338589843),(457,9187577555674530676905),(461,9335174029561348718773),(465,3367548648892260790728930442054176270729756678),(467,16980386013),(471,1094504467595583690),(473,139104530219221),(474,66497856833787026402869393),(475,9335137995815923720368),(476,1139547611231699154),(477,123709890977945),(479,2066283061724913541134),(480,1035907082286850064),(482,931039717589282765553613455432),(483,70126220951338424833982641),(484,68725986557981),(485,1558296054712647739),(486,1558296054712582170),(487,1558295504352788539),(488,127008761233542),(489,9298276039463032750258),(492,8966171583096624423118),(507,2515266406971510306941989988876316),(508,123709890977992),(509,544997684231667760),(510,563016481593196636),(514,4722875442959154233358),(515,123709890822301),(516,91282754871981364071415822),(517,1139544310683238557),(518,1085491219214500000),(519,9298244509318174343337),(520,576514084724539421),(521,12987052816778924777545),(522,1288082823701569558),(523,126039482375448200147861563),(524,10551947470166701637649),(525,576504186167099414),(528,1585337444088905808),(529,1810486),(530,62128917176352),(531,1585337444088807456),(536,194620672491619),(537,194621209395299),(538,68725987041312),(540,15705358563),(541,16242229475),(542,16242262243),(545,2312459644815663563120083932143648),(548,132506252443808),(549,702645112874147868),(556,1085491220087267537),(566,14094033031),(567,9298244509318174744777),(568,2028404386284037923462673126735878),(569,891425031574052344718489354278),(570,916142128071627735384957280306),(574,13355924648406880313355),(575,1288072927291637782),(577,1121528264248836264),(578,76171477306278366437572808),(579,9298240006267967348906),(587,116562125267079),(590,138554573070465),(591,12322861933837510909966),(594,16309379303),(595,15089733922307694616582),(597,13429788193594314162220),(599,1288059731944095769),(603,1013424279260496014),(606,139104530170037),(608,1139544312226742453),(609,127008761348303),(611,116562125734030),(614,13208386729564038815782),(615,13356465085309967097903),(616,9298244509318241558704),(619,133605495578802),(621,16309305557),(625,131956025983003),(639,13724936101522781667380),(640,4125806661722910743014263376384913609589063714),(642,576490992228941846),(645,32644945066118975328665614),(646,4722884429266077171738),(648,1117024659453255707),(649,139104463233197),(651,1135044011537260713),(652,1058466322848104590),(655,1634850650502807566),(661,121510733349021),(663,131957033582760),(667,9335137990317962666160),(668,1117024658647949328),(672,576493741612023834),(673,120410617364630),(674,3539072),(681,14351864145614343323654),(682,2941243),(683,14499438098204019736582),(684,14647012050793696149510),(685,14315123789751604543522),(686,14942159955973048975366),(687,15089733908562725388294),(688,549957784193497929607120731413282958934050),(689,3449143),(690,31435871654542306642878486),(691,3514655),(692,3547451),(693,3383424),(694,1135043460169998426),(698,3449113),(699,3514649),(700,3547417),(701,1734183115005916004366),(702,124806650757288),(703,3383583),(707,14315123807345938333762),(708,1116961434917298230),(709,31131869222130632009891854),(710,30226244894692669781499910),(711,76473745668179320563540140),(712,32340979549720044529565710),(713,3186983),(715,133605360787591),(718,4722830383870988599310),(720,3547439),(722,3186995),(724,1135043455203942416),(726,16624574910307145563291670),(729,3547447),(731,138555109154874),(732,1117024659453255708),(733,309521584070553912365539541018),(734,129207784521866),(738,13872496542762679066649),(740,2040020),(742,136355549028410),(743,14647165200672710262850),(744,12359895043470191624224),(745,14942313105852063088706),(746,1080962878159519856),(747,1139544860237725846),(748,114363101438023),(749,15052993570294320398402),(752,3187019),(755,1139531664017686696),(756,119856968712215),(757,3481935),(758,3514703),(760,576514084792041504),(763,38689205310399632243949594),(764,9150593950447943024690),(765,563016481593065532),(766,3514715),(767,65892212823396703455674382),(768,133055538421906),(769,12013904018),(771,1139531115671290037),(772,2892057),(773,1053963273782280392),(774,1085497267669557417),(779,136903022723096),(780,2974055),(781,3449191),(782,11585073225236054728730),(786,1288149350664634382),(787,163354646046384696539016463816118745096239),(789,2973999),(791,9335151511563211866289),(796,307042983687456028022492430370),(797,563012083009585200),(799,8264825962540426330138),(800,4722830383871055749134),(801,576514084792033297),(802,1135039612953690217),(803,127008761307302),(804,1139547611231649965),(805,287236849716500806075570118703),(809,1612398074985766950),(811,14942159963120948363279),(812,282270278373146871828672757766),(814,4888575750733854282908680588066872),(815,8276094666767776804783862839787552),(816,133605831123122),(818,1612398074918617126),(819,1053962173532463302),(820,12765583798204147130397),(822,11437499272096421175318),(823,1139544862251368668),(824,986402131404865678),(825,127007485771918),(826,8338838141910135947288),(827,16241811607),(828,3440768),(829,3473536),(830,3506304),(831,9335147007963584798933),(833,1080949682677350433),(843,12322906976431257542670),(844,1053928084376207393),(848,684627416971264024),(860,132506654998697),(863,14942272563556993163270),(865,14630174747),(867,119857236893723),(872,1612345298024603689),(874,1139547609218121885),(875,132506990739601),(877,80273610948662),(879,80273610948666),(881,927840490828922958),(883,981864992377716826),(887,8560329696078256980112),(888,249),(889,8966171589144072634576),(890,98967590600758),(891,810742502202212376),(893,1135006073687965820),(894,139104597278893),(895,1080943082922696719),(897,139102986346675),(898,120960977551507),(899,1035941169227751463),(900,103915124400182),(901,139102986313901),(902,932325396946477110),(903,101716369547318),(904,1053968764360220730),(905,1053968764360220726),(906,576487143736950822),(916,91277847448039477437923375),(927,136128400686889749762659555718424179056646),(934,8892384605701804777670),(941,14228799638),(949,128651518361697),(956,9150666051479267647654),(961,276877924064535709366595673838073737355698426647740450),(966,1117024664419311718),(977,1135030265225158734),(979,132506655146185),(980,1736913),(983,13208413754460270542886),(984,2941231),(985,1288079525166710806),(986,3449209),(987,123151745507355),(988,129206173384803),(989,153),(991,1693419988130340967),(992,126458467762203),(993,2373311826293802140042169214885894),(994,11437499272096421175334),(996,70376865300536),(997,442392),(998,70375254392864),(1000,14161666190),(1001,3481959),(1002,4722884455657577693222),(1003,70376865202232),(1004,1058466873409683663),(1006,133605428519114),(1007,116562125701262),(1008,116562259992721),(1009,127558852665510),(1010,3547423),(1011,11142297321521979711530),(1012,1121528813870096557),(1013,708169410360348741612343779360),(1014,13060772240176380764199),(1015,11142315338119512449038),(1017,14020088512500382261301),(1018,1085495067773821104),(1020,1288082823433101326),(1021,12765709902292852490266),(1023,9335043381186522202252),(1025,1139547611231568050),(1026,3514721),(1027,24181431311148993462222862),(1028,3416379),(1030,1008886590141939808),(1031,127007553347786),(1032,1843353),(1033,139103322218696),(1034,3481903),(1035,16175046832),(1036,936862535235256395),(1037,2066283055127843782678),(1038,2547999),(1039,123314123386407213708361757),(1040,14351864157160289263626),(1041,1139547611231699122),(1042,576524531696156754),(1043,3416411),(1044,114363102470286),(1045,138555109933185),(1046,136355549806721),(1047,136354475286582),(1048,1035951066040360999),(1049,1139531116543705242),(1050,21270183481367067735327128900281384994),(1051,1117019166458519654),(1052,1771099121151471960078),(1053,9150670557827942449320),(1054,126454307012635),(1055,70370891841550),(1056,113259361722383),(1057,4746623636261940145002764738756622),(1058,1612416766616059942),(1059,576493741612089370),(1060,94909310618605151255388186),(1061,136351858401432),(1062,3449203),(1063,34760233245086644238106650),(1064,12987052816778052313120),(1065,1035947767102824487),(1067,113812742193233),(1068,16624574905800796888285198),(1069,12765628834750780792858),(1070,113260167282715),(1071,13872528070710057934904),(1072,3416435),(1073,11142315338119445266446),(1074,8264825958692135837751),(1075,13651153631026661179442),(1077,136355146301483),(1078,132505379938511),(1079,1080990361922691111),(1080,1058466322848465038),(1081,129207784038539),(1082,4722848401019082522671),(1083,1139543212648317098),(1085,98967590600762),(1086,128646484713515),(1087,1139544862318485724),(1088,138554573062273),(1089,1094503917638443174),(1090,13651108582383788974135),(1091,139103053766856),(1092,1139531116342493384),(1095,9298276038911934242894),(1096,139102986403957),(1098,3481963),(1099,2974011),(1100,139104060407989),(1101,109411771653779054783848495),(1102,3416427),(1103,1008905284121591904),(1105,1819518574713471015),(1106,9335151511563211866284),(1107,1085497268072218825),(1109,139104060244156),(1110,123155772473377),(1111,103365435777184),(1112,129207314849999),(1113,83569393745953),(1114,1058466323049865370),(1115,1008923428546789520),(1116,1896078671618916402),(1117,133605361270938),(1118,127007486197902),(1119,123154966257689),(1120,72544182901655031775617067),(1121,1810632),(1123,132505379938449),(1124,225),(1125,113812943978638),(1126,9150670557827942711496),(1127,2007240),(1128,115462613680263),(1129,13355929156955920621615),(1130,70375254491168),(1131,2040033),(1134,132506252378321),(1135,136905573728361),(1136,1630433370859986986),(1137,66497856829283426775498896),(1138,576511335945879578),(1139,1058466322915647686),(1140,1139544861244612796),(1141,14094508182),(1142,9664118799),(1143,9335174031206992150696),(1144,1135039612953886928),(1146,576491542320398358),(1148,127558852821199),(1149,133605360877718),(1150,1053963273782313166),(1151,1085491219280551951),(1152,132506990739625),(1153,3408000),(1154,1121528813870252208),(1155,8264992619920727711840),(1157,127007687565462),(1158,262466865186225991416331452422),(1159,1121528813937164464),(1160,38689205256349839109177376),(1162,1292563883072307222),(1163,1288061932712206361),(1164,4722803376016112959510),(1166,247607957310063223079140941863),(1167,576510784042172438),(1170,1008919572671488015),(1172,70370891874326),(1173,563012083009732650),(1174,2515308503280075497729613917339700),(1176,113253321924623),(1177,4722803382066446860314),(1180,115462614106247),(1181,1837511533753065478),(1182,129758143275051),(1183,11585037213481465954351),(1184,122408351372412926619615298),(1185,1135043461848514770),(1186,1013430323420307610),(1187,132506990542953),(1190,1139547061408858332),(1191,222109000056931),(1192,1765467133854670854),(1193,108203325476538538166509615),(1195,109415461452963107158966287),(1196,132506990485680),(1197,139104060407965),(1198,1914089222441812010),(1199,132506722107537),(1200,1085487920612253835),(1201,139103053611165),(1202,14351864159359312551942),(1203,1058460275534078091),(1204,1121530463808970936),(1205,16980517099),(1206,4722884429816101527578),(1207,72846304049984285953097870),(1208,12685041810),(1209,132506990731433),(1210,139104530219208),(1211,1139543212648112304),(1212,10552519474048621871126),(1213,1139547611231649980),(1215,132506722099345),(1216,11437526291494759424041),(1217,767614100285683728870908674075),(1218,1139531116342124698),(1220,9335065931620453425306),(1221,1771099123350495215633),(1222,10551947481162623344672),(1224,9298276025712023183453),(1225,1089999768255258790),(1226,10552519508133482332182),(1227,76472675437228434505547921),(1229,134702188298408),(1232,1288055334098878481),(1233,55616823422429918951276689),(1234,1504246261309030447),(1235,57495520299320238845096499909224529946),(1236,108203104088588605979025455),(1238,139103456174248),(1240,1292565532004139034),(1241,1139544862251368629),(1242,1288061931168702478),(1243,94909975115782900746747951),(1245,1117024664687747178),(1246,10552672637123050078222),(1247,113253590360079),(1248,1117024663614005338),(1249,1139543212648358057),(1250,136354072559643),(1252,101166680875153),(1254,1058470171944542346),(1256,9150593965844059193473),(1257,138553095847963),(1260,1135035757279698987),(1262,9150593983438795243670),(1265,8117414155484147122321),(1266,1135039612953878697),(1267,9150670551227517247617),(1269,1117015867520983130),(1272,132506990543021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2203804,get4 s2203804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2203804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ea22dc0d10f65 0x2c41cf428b8516 0x184627584ef08a6 0x344257825f1229) (w 0x1a160a38120895f 0x161440a805300ad 0xec4e64053936a 0x20fc44a89568077)) (q (w 0x174419346eb8cf6 0xf841ed82f507c6 0x181409683d68ba3 0x4f4074857f05ea) (w 0x1fea074c5d101e6 0xde445a412d85ea 0x1746081814086f3 0x173c109836709c9))) (q (q (w 0x18e431a86370aa6 0x7440ce84bf0956 0x1c5416d8043003a 0x15142d084cd03de) (w 0x240c430867b0fa6 0x10e21782b50632 0xf2a109c4f506d9 0xf9c2c3436787c6)) (q (w 0x100c3ff436d87ca 0x173e0dd88348957 0xc3402e81b11069 0x1aa435885cf0d6a) (w 0x22e433c405d8d3e 0x1ad402e8873085a 0x12ac35e854b0b9e 0x150c0018363042e)))) (q (q (q (w 0x18408480db11f6 0x1aa434f80050016 0x1a9c35186a50d62 0x17637886ba800b) (w 0x36e236836310ce 0x36c35083790101 0xaec1d686ba8103 0x1af41b1836f10ce)) (q (w 0x36e35386a5042e 0xc361c0895f0d6d 0x14ac20087a905de 0x36c1f083db05ea) (w 0x146435586a300f2 0x19f42f680050102 0xc10b8679109a 0x1a9435e854b0d4e))) (q (q (w 0xaf408f83d68103 0x32c475839f0a56 0xb443558079006a 0x139206dc6a308da) (w 0x36c1b183d50f72 0x20407981070d42 0x19f433c85ed109a 0x1a9c3528003042e)) (q (w 0x20635e854b000a 0x94c01a82750b39 0xe7c35580cb00f2 0x62422882bd10e2) (w 0xb5421684370d66 0x1a9c35280070b2e 0x1f4c2a285b306ee 0x1e418640db8cf6))))) (q (q (q (q (w 0x14ac17a86ab05d6 0xdf445d82ed116a 0x17b406d86a1020e 0xddc35e854b0cfa) (w 0x20600286a30102 0xd6c17a852b0fb9 0xb1c21684390926 0x225410582170006)) (q (w 0x6ec103867b0b9e 0x83410a818081b7 0x173c2d08895042e 0x202083c5450cf6) (w 0xb5421c849512b6 0x41c35b411f86fa 0x23c42a586b50303 0xbac17786bd0102))) (q (q (w 0x1a7c08f852b0806 0x1a8c35286b10d52 0x173c35a411f8d4e 0x1a7c35e80810a96) (w 0x1a8c35286b10d52 0x154420242d18d4e 0x21dc35586b700f2 0x13cc32586b5060e)) (q (w 0x14fc29e84a100b6 0x85c1688403052e 0xbd408f80030876 0x1a8c35986a70d4a) (w 0x6ec217884e80b7 0x10ec10b85bd0d6a 0x1f741b180f30006 0x1a9c35183d707ba)))) (q (q (q (w 0xb1c001411f8d66 0x10e41058217060f 0x47c201808105a2 0x1435386a500b6) (w 0x1ad406d818080b7 0x1a7c35e80810a96 0x1a8c35286b10d52 0x143400140818d4e)) (q (w 0xbd41ee87dd01e6 0x36e33d88950922 0x36a02ec54f00b9 0x12c35540db8376) (w 0x10b42de803b05ea 0x19e42f6884d09c2 0xc10b86a30cfa 0x1ad425686b7094a))) (q (q (w 0x1284279805d01b6 0x100c14b853f0a7a 0x44002805b0102 0x1abc35186a7028a) (w 0xa002c1430d4a 0x2324357404b882e 0x154441880a680b7 0x21bc42c40818026)) (q (w 0x4c04086ff0e4e 0x1c9c2a8871e8103 0x17602e86ae814f 0x36e3b485510ec1) (w 0x30208fc54f084d 0x26243b340c18de2 0x3d408181430d9a 0x6060a0813f01e6)))))) (q (q (q (q (q (w 0x57c1b080cd1375 0x1ac3ab869306a6 0xdc25740cd80f2 0x25ea01bc0f504be) (w 0x14040608003074e 0x21840c4851b13b2 0x1604404827904fe 0x156c4b281e70282)) (q (w 0x61c0b181b3030a 0x6ec3a58781123a 0x1dd20a0c01310fa 0x5042a582d18752) (w 0xb420a0c0130376 0xe9c22442d18ed6 0x160c2b18036861b 0x55c366891701a2))) (q (q (w 0x1dd43a587810e4a 0x1dac3ba830d0ed6 0xdc40886b4806f 0xb44435854713b2) (w 0x1e443b587750e76 0x50612b8140806f 0x3440298839077e 0x1b3434988c1019a)) (q (w 0x5740ab815f0d6a 0x1d2c3c087250286 0x26ec2a487970e76 0x1dac3ba80370972) (w 0x102433f835880a7 0x1c9410b891d0006 0xd8439d874b0f02 0x1e5c25c89bb00a6)))) (q (q (q (w 0x1dac3ba80370a92 0x94c0a0824e80a7 0x16142b1881500a6 0x33406881810b06) (w 0x15243cb873b0e4a 0x1dd401b84b91376 0x26ec1de86b50ed6 0x1dac3ba80370972)) (q (w 0x3041d485b6806f 0x302029c0370376 0xc342e640cd8752 0x6ec0608053019a) (w 0x9143af4053806e 0x1a6c2a48694819b 0x86410781bc8283 0x9441278185030e))) (q (q (w 0x227c2a586fa8303 0x1c9c2a6872a848b 0x30446b85cc84af 0x21ea1adc0370376) (w 0x14f42588507050a 0xa8c1db84bd0a7e 0x6240018739054e 0x160c2b182510302)) (q (w 0x16dc035825f027e 0xea4353868910d6 0x1cbc060815d02be 0x50c01b81bb0e6e) (w 0x1e3a0c0c35b00a6 0x1aea1adc7730a96 0x20ac0ae86bd0a8e 0x1a6c2a5868e86c3))))) (q (q (q (q (w 0x3040ae86a686f3 0x14c38b818101a2 0x1dd201bc0370376 0x1ec44d440538ed6) (w 0x152c39640c18fce 0x237c06041818e3e 0xec4068805c86fb 0x166c2b18253074f)) (q (w 0xd6c0c087e70312 0x914133823912d2 0x80c0f8820b1056 0x1f402e426783fa) (w 0x80c15385e701a2 0x32c378882f03fa 0x8cc01b8267046e 0x80c0fe86f113a2))) (q (q (w 0x132c032899280fb 0x62441b85e70a76 0x8e403e85ad0306 0x99c378882f13a2) (w 0x80c0f8820b006e 0xa9c186406583fa 0x151c395407d80ca 0x16a44c580d10e5a)) (q (w 0x8de0a183a906c2 0x26dc22583bf0d39 0x15b440889450296 0x9f407980f50206) (w 0x1ac0f585991012 0xdc11b85a90b6e 0x19403e80490752 0x1960f8820b040e)))) (q (q (q (w 0x1f617983a91101 0x15c29c423780ca 0x50c0ab815f0b72 0x14e4100816a80af) (w 0x1f9c34281830f1a 0x170c40a856703d2 0x16e4288827d0b82 0x13a441685cd00be)) (q (w 0x18bc11c822101e2 0x19411b82a70092 0x196105803703e2 0x60c0c487790f19) (w 0x9f42df8563049a 0xaa402f82550a22 0x1e6a02fc2570b9a 0x7dc03586b70272))) (q (q (w 0x57c02b85110a72 0x17c0a1815d02ae 0x266a02bc5cd04ae 0x237426984b1050a) (w 0x82c274850700ae 0x123c44b893e80af 0xedc2e689bb1382 0x14f421684390942)) (q (w 0x15c47484eb0a76 0xdc110821f016e 0x2202bc0650416 0x17e40982e70cce) (w 0x3c607b89b10c49 0x17c0e28677059d 0xaa4474842909aa 0x8cc11c8703114a))))))) (q (q (q (q (q (q (w 0x1bc4032805702fe 0x25ec05882ce80af 0x20b41cd8221043e 0x2dc05885d680bf) (w 0x141c3ad4139843e 0x87c05b80b10272 0x4e440b87028273 0x15e02b805f00ca)) (q (w 0x71433b82cf0e05 0x206202bc0570442 0xd6c2b28491057a 0x2254482845f0942) (w 0x16bc1aa897f03fe 0x1ac12787a306f2 0xefc068806900f2 0x17e0c0882b1102))) (q (q (w 0x22fc0a2881713c5 0x2cc055805d00be 0xdc12a822304da 0x220441580530416) (w 0x10f202fc06500ae 0x4e60d1896909d2 0x162a0aec3b100b9 0x17c09c835b074e)) (q (w 0x20ac440820b006e 0x124202fc0570302 0xbd40c4844f0c32 0x128422f835b057a) (w 0x25fc48283330662 0x1e8c1bc835503fe 0x17c034807900d6 0x2204029882b0302)))) (q (q (q (w 0x17e02b8065006e 0x1e4066834d0909 0x4e603488ff0752 0xccc0d5826d004d) (w 0x57c1a980930552 0x1e403581910282 0xba013c06905e6 0x241403c80cd12de)) (q (w 0x9c47f813913ca 0x1c301402780d2 0x114c0948125096a 0x279426a84d3005e) (w 0x57c206412588de 0x20440a580f08253 0x3c209cc3f9080e 0x10ac0a181570c16))) (q (q (w 0x82c23781250272 0x1212092c1290b6e 0x49626a812505de 0x1b1c06482fb0d31) (w 0x1164203856d01e2 0xd5c19b85b707c6 0x3261a880cd06ba 0x2c05981df0295)) (q (w 0xaa41118811072e 0xe5c47141298286 0x55c40882a91096 0xf6405b81c48273) (w 0x4a409c80f111fa 0xd441ae88dd0192 0xea410585b7024a 0x15c02f8027093a))))) (q (q (q (q (w 0x12da013c03700ca 0xd6401240578696 0x1a402b8841004b 0x17340a385fe80bf) (w 0xc441d485390b72 0x17c012807f00ae 0xa5c14a867f016a 0x2c05980b7093a)) (q (w 0xa8c4b88221000e 0x9c11a827f006e 0xf442748610804b 0xd4406689a5057a) (w 0x20ec26884d3066e 0x2dc13b85c10bd6 0x25c411085b7000e 0x82c01b81a903c2))) (q (q (w 0x94013823504fe 0x2dc4a140078752 0x9c4f2843912e2 0x8841d48025000e) (w 0x6a2003c027046a 0x1c0ec82030752 0x1e0128027046a 0x90202bc203001d)) (q (w 0x10e427585350c1a 0x15c05a830b048e 0x8844b880b70162 0x8d40038295004a) (w 0x12044ba4007804e 0x15c123843909aa 0x1bc44b8822113a2 0x1c0138235052a)))) (q (q (q (w 0x7fc0f08244804b 0x1e8c1bc8207040a 0x15e415807900d6 0x1ac072835503c5) (w 0x15c378802500f2 0x960038027046a 0x15e39a854f0e81 0x9c13f88fb1085)) (q (w 0x9a44d1405f8416 0x17c0a18145115a 0x2c405980ab00ae 0x1bc44b8822113a2) (w 0x9c11a8297052a 0xd6a02fc025000e 0x164414e81890fd2 0x1960c0882b04fe))) (q (q (w 0x2ae39a854b0e85 0xa4c1ad89e50489 0x2ac2c880650312 0x82c012805f0302) (w 0x14c013823504fe 0x65c2be4025800e 0x2dc28183b90872 0x220414a89710442)) (q (w 0x1c0128235105a 0x260c13e4007804e 0x962d085b30ad2 0xcc2013c6f11055) (w 0x13c4001405f86a2 0x9e464802680cb 0xaec148850f0a79 0x2ae37884b113a2)))))) (q (q (q (q (q (w 0x134c44c81d913a1 0xf1a05ac6f10a7e 0xb1425e84d5087a 0x12c405589d108ee) (w 0x2de37886b9016a 0x12f4247842f0005 0x7f405a89d10942 0x142a05ac6f10406)) (q (w 0x117c250844f0bb2 0x186c05a84d509a6 0x7bc2cc859b113a 0xdc05b88370312) (w 0x9c378882f00a6 0x274205ac8c901ca 0x144c48080c99132 0x26a4247845f0942))) (q (q (w 0x186c1d98003085e 0x7bc2cc859b113a 0xdc21c88370312 0x78c035882f00a6) (w 0x33646480270de2 0x32637889730191 0x4414b80c311c5 0x23e2061c143115a)) (q (w 0x10f428980c90992 0x1ac05a886d019a 0x39401386f103c6 0x30c2ff40cd9192) (w 0x14f437e827f052e 0x334283805705e2 0x1c01b80b510da 0x9c37881e300d6)))) (q (q (q (w 0x322061c8c901ca 0x2dc41b40c98156 0x14f400184f30c96 0xd544178053097a) (w 0x81c0ff80570942 0xa4437888c901ca 0x3aa05bc0c3004e 0x2d4034809302aa)) (q (w 0x12c405b89d1035e 0x81c4bf81ff06aa 0x39401386f10186 0x155413b40b59192) (w 0x274205bc217099a 0x25fa061c2950522 0x78c4d480cd88be 0x162c012806b0c42))) (q (q (w 0x3ae41782170312 0x138427284410f85 0x26a4228848f0926 0x35431086330ca2) (w 0x62421780eb004a 0x20bc10b802f106e 0x10f402b80e50de2 0x1bc4029803709b2)) (q (w 0x27c44e840259192 0xda4436853301d7 0x3c6378866109da 0x11dc162897f0ddd) (w 0x13bc1c782bb10da 0x142443680ea824b 0x10e409285330732 0x1c012800301e2))))) (q (q (q (q (w 0x9c37888c901ca 0x14cc0924025816a 0x14cc26940eb92e6 0x10e426b84ed10da) (w 0x15a075c20301d6 0x22ac0c4827f016e 0x25cc4ac845f106e 0x80c378882f1202)) (q (w 0x3c623c88f8816f 0x117c4bf806b03c5 0x168430d81ef1352 0x10bc24786330c5a) (w 0x128407888370312 0xc378882f00a6 0x2d401280eb087a 0x1c01388c901ca))) (q (q (w 0x3ac00180b7006e 0x14c07280b5004a 0x9c00380371192 0x2d64ac88aa804b) (w 0x22ec4f540e58406 0xc9c34b80f305ea 0x167c40485ed04f6 0x78c03781ef0b32)) (q (w 0x20bc0c48337118e 0x134c05b80030cc2 0x20dc072827f00ae 0x1c01b89730872) (w 0x14c01280270de2 0xb1c4f5406f8406 0x1e428580b785f6 0x14c0128007006e)))) (q (q (q (w 0x20bc0c4806f0942 0x39622384390de2 0x1ea2075c51f0921 0x3ac17d89eb05e2) (w 0x94003803700f2 0xcdc03784a100a6 0x1bc40728837048e 0xca2072c203004e)) (q (w 0xcdc03c8591023a 0x10bc41b8479048e 0x17042f58895091e 0x9fc02b821704ee) (w 0x3c610186f1105e 0xe44068802907bd 0xdd429e87e500ba 0xca445b83ff0bde))) (q (q (w 0x20bc18f82bd05c6 0x123a014c2030de2 0x62421781ef0c56 0xbec01489ea823b) (w 0xcdc37880eb05ea 0x20dc23c824708aa 0x10f40788079023a 0x1bc25080e50006)) (q (w 0x14c01280370406 0xa601386f1105e 0x30c45588870155 0xbec4f582eb0de2) (w 0x9401b833701d6 0x9c01486f100a6 0x142c05b800280df 0x10e441b8189023a)))))))) (q (q (q (q (q (q (q (w 0x14c0128007006e 0x1e9a05bc6f1105e 0x166444e848f085a 0x11dc26a81f103d6) (w 0x2dc0378053006e 0xcac15e845c81cb 0x142c31881830bda 0x322075c2fb0922)) (q (w 0x3ac4f588870a26 0x9401b84d9087a 0xa401386f100a6 0xaea064c0b701ca) (w 0x221c37940eb8cc2 0x7ac0f884d30156 0x10b424786330b42 0x394064800301d6))) (q (q (w 0x1c01b806f016e 0x1be013802900a6 0x216c36480f900ad 0x27ac29f83e312c6) (w 0xbec24f86f10c0e 0x14c453860713d6 0x7f44e8820703c6 0x302055c6f10186)) (q (w 0x14c0558837128e 0x17b42cc8827105e 0xdc0f881eb0b3e 0x7f44e884c10006) (w 0x9403c806f0942 0x9c37880290186 0x138410b80568157 0x201c245853b09e6)))) (q (q (q (w 0x130400180ab066e 0x7ac4e8859910c2 0x14c01b81f103fa 0x1e403784a1105e) (w 0x1bc401280290186 0x1bc25080b5004e 0x1bc401480c300f2 0x964648025004e)) (q (w 0x9e39e85510e69 0xa636785510d91 0x227a029c47104ed 0xe6a037c5d50aa2) (w 0x154437f40ab8522 0x1ba05ac06b0d1e 0xdf205bc1fb0402 0x189c077825509e6))) (q (q (w 0x124c24782ad0976 0x3042cc8441113a 0x30628d87e7085e 0x3263b985510f11) (w 0x15ec0c182f90575 0x1b540aa80b50102 0x2060a18025006e 0xa448b80f51361)) (q (w 0xdc06e80d10102 0x9c0018217087a 0x26c44da4081804a 0x56401480b501ea) (w 0x50c040805d02a6 0x9c0018217006e 0x100c0144081804a 0x24fc38580f501b6))))) (q (q (q (q (w 0x11ec404806f04fa 0x3240f580330b32 0x7c405b80c1016a 0x85c21e80ab006e) (w 0xce01280270006 0x36c201808f0955 0x9f449f802901e6 0x16ac2b38809122e)) (q (w 0x174068866d0b62 0x954135826d00de 0x85c04080330552 0x9c05580370006) (w 0xe3c2e44033804a 0x1c019880312f6 0x29a019c2d10752 0xcc02ec0250752))) (q (q (w 0x140c1c988ee8067 0x245c0ae406f9046 0x85c13b85c30ace 0x9c014806f0006) (w 0x9fc0128007006e 0xcc14b8291052a 0x26ca003c8d700ba 0x232441640278a12)) (q (w 0x1f2003c025000e 0x9e2003c007004a 0x42012c2810422 0x7fa014c1430146) (w 0x1e42e84033840e 0x14fc19288c2806f 0x20b44e180c3095a 0x2324378882b000e)))) (q (q (q (w 0x19c0fe826080bb 0x20ac416806f895a 0x75400388c90de2 0x1bc4415882d000e) (w 0x153c369407d9192 0x20637888c90d92 0x3e413d893d0799 0x15c1f1853713d6)) (q (w 0x18842b4820304fe 0x117c226861f0bfa 0x1c25689ad1202 0x10b44178189105a) (w 0x20402e883700fa 0x2324378882b052e 0x231c436835e80af 0x25dc02b887f0a0e))) (q (q (w 0x20ac4d68203009e 0x2324378882d000e 0x13e02e807d0876 0x13c03384c113cd) (w 0x12b402e807d0876 0x2324378882d1056 0xc2003c013000e 0x1412018c00700f2)) (q (w 0x1c286821703ce 0x15e0688616809f 0x18a42ad817104ed 0x25940cc818903ce) (w 0x13c3368253094e 0x1d4c370875900ae 0x89403c80750e8a 0x18f449882170a36)))))) (q (q (q (q (q (w 0x19e42b189bf0ad6 0x81c00385450ad2 0xa02ec8410006 0x13b4001407d86ee) (w 0x23e27780028103 0x1452051c4370005 0x136421e40a789b2 0x2d627380028157)) (q (w 0x46205bc007084d 0x140c00140c1800e 0x32600385208187 0x147206dc0070a45) (w 0xdec00140dd800e 0x3ae00384c481cb 0x14b2077c0070a61 0x1c21040f1800e))) (q (q (w 0x466003883e81f3 0x10ea08ec8bb0005 0x1c42f412589b2 0x4e600388d48253) (w 0x23d20a0c0071221 0x1c48c414b800e 0x57600385f682af 0x15aa0afc3b30005)) (q (w 0x1c3e4416b800e 0x5fe00383c482e3 0x19e20c0c0070a89 0x1c4814183800e) (w 0x65e003867c8323 0x24a20ccc0070cf5 0xebc00141a3800e 0x6be26c894c8353)))) (q (q (q (w 0xa0e2c4db0005 0x1c3e641d985aa 0x78600387d483bf 0xa0f1c0071049) (w 0xf4c00141e99046 0x80e00385f083fb 0x211a102c4d90a2d 0xbb4001421f800e)) (q (w 0x88e47d80028443 0xa11ac00710e9 0x1c41a423792f6 0x90600387148473) (w 0x106a122c0070c81 0x1c4994247800e 0x99e003854084af 0x1f5a134c00712d9))) (q (q (w 0x1c48f426d800e 0x9f626c837e84f3 0xa0b6c16d0005 0x1c2ce40098012) (w 0xa163ee80028503 0x223a149c00711c9 0x1c091429589b2 0xa76003850c8247)) (q (w 0xa151c8830005 0x1c15a42a78566 0xad600384108567 0x180201ac0070069) (w 0x1c0e642c589b2 0x1b626c806c839b 0x1972163c6490005 0x1c04342cf800e))))) (q (q (q (q (w 0x436003810c810f 0x312168c0070bf1 0x1c32f40c5800e 0xb8e003863e85ab) (w 0xa145c28b0005 0x1c01c42e78816 0xbb625280028073 0x1baa178c0070c85)) (q (w 0x1c07442f3800e 0x10e003804281d3 0x41a17cc0070b9d 0x9c0014007800e) (w 0x9e26c805c8007 0x257202ec3bb02b5 0x1ce2083c199085e 0x1b4a0adc73b03c2))) (q (q (w 0x133217dc77b0cd2 0x1a442b430b88c2 0x1ce44d48716861b 0x85c0a543118e76) (w 0xca610b8086864b 0xd2e14b83b50e1d 0x17f4402841305ed 0x5441e442f7832e)) (q (w 0xb343868332869b 0x10941a4871b0d0e 0xd3c1904351866e 0x6fc0db84f9062a) (w 0x1c4c08380a5091a 0x213430d86d90e46 0x17cc0cc88950306 0x1c842c385e1056e)))) (q (q (q (w 0x1c9a052c4890e32 0x1e9c0dbc71b084a 0x122405580a511f2 0x29617782d703be) (w 0x1c944b588e7036d 0x77c19b82e5014a 0x25ac0db40a58e3a 0x1ae438941b79162)) (q (w 0x6dc392866f091a 0x222414882f50dea 0xe541b7853d0dfa 0x6bc25080a50576) (w 0xfcc1f783370e3a 0x225439683e307d6 0x6641a6813903be 0x1c7c0a887170e56))) (q (q (w 0x1f2c37886c11192 0x12602482a8814b 0x1cb20a8c0cb13b9 0x2fe13f8297017e) (w 0x67c143828303ad 0x162412185fb01ba 0x6be39586d90e42 0x1cb402480ed0695)) (q (w 0x53c35281af0d0e 0x29409c80bf029a 0x196c39588c90e3e 0x5c205fc16b0cd6) (w 0xa5c02482551122 0x12a41088782829f 0xb24104821308d6 0x3c425089010e4e))))))) (q (q (q (q (q (q (w 0x1c84024827f0e12 0x67c22f87190db2 0xfc41f680dd04aa 0x53c39685890486) (w 0x232438f80a5017e 0x5ac335865b0e56 0x108c38b8183109a 0x2fe105808e8093)) (q (w 0x1a94464814d0e3d 0x1ac122419f8f76 0x6de3e98198835f 0x9320dfc2fb0ed9) (w 0x1c7200fc24f003e 0x20320ebc717018a 0x22bc0c940d981b2 0x13e02780348327))) (q (q (w 0x156c0c281f503d9 0x7aa0f6c1351042 0x9cc116828d039e 0x10c445184e08413) (w 0x82413b82350366 0x61c2ae86130b96 0x3fc09980fb0312 0x85c027814b04a6)) (q (w 0x6042b485b30b42 0x1382104c183109a 0x8b411887c50fda 0x6e42ae81ed0c26) (w 0x21c134829d0366 0x82406a80d30262 0x60c2d085b3109a 0x88a098c2170302)))) (q (q (q (w 0x764183816d0162 0xcf446687268163 0x1c7c3788141066e 0x1c6c21c88c9092a) (w 0x234415e82cb05a6 0x2c403e819f073e 0x68a0a0c28505ea 0x3cc0a080cb033e)) (q (w 0x233a0a0c07d07b6 0x2cc1cf808f05ca 0x1640a086db015e 0x16603e828507b6) (w 0x162057c4f3017d 0x191406e40598846 0x149c378872b0b12 0x77a059c1830f6a))) (q (q (w 0x1c7c0cf80bf866e 0x69c01741419192 0x23e2017c8f90c8e 0x374045845f0156) (w 0x1c6c21a85890e3a 0x1ed4464871f033e 0x376378872b0306 0x33c080855306d9)) (q (w 0x22c08c813d0e3a 0x1a94055809700d2 0x1eec1b283510666 0x1bc42b38345059a) (w 0x4e40cb81df0282 0x67c38c86d90e42 0x1c9c38d88c90e3e 0x25ac055802e812f))))) (q (q (q (q (w 0x1c6c06e80970e5a 0x106400d818c805f 0x1c5c0eb846903c2 0x1c943338023057a) (w 0x164c4b587230e26 0xd0c393871b005e 0x1a1c1a4833f068e 0x1c64390814f02aa)) (q (w 0xf8c0a081df014a 0x186c09c83e707ca 0x1cac0cb85670306 0x1c7c21a872d0de2) (w 0x8e0cf871d1192 0xfdc1c3838303c5 0xbc04587130166 0xcfc1a387270e36))) (q (q (w 0x1240aa86870692 0x29408987190e42 0x1bc40a080230786 0x1c7c09c81df0636) (w 0x602011c19f1192 0x126129802f8b66 0x41a04bc9910ef5 0x7dc0d740a58946)) (q (w 0x33e4d086928167 0x1d0206ec1bf0e81 0xbc12841418f5e 0x38439f80e2805f) (w 0x6ec159414f8636 0x1cbc15882ad0026 0x6361d288c682db 0x69e15782b11109)))) (q (q (q (w 0x6be0b682ed0e95 0x6fe15782ad079d 0x17ac04a808b0e89 0xab415587010c9a) (w 0x193c2fe81bf0e8e 0x5b43a581af034e 0x6dc228416d8e5e 0x5b43a487010312)) (q (w 0x88a0b6c2b10556 0x71426141a78196 0xe843ef41af8146 0x5b438c41b7859a) (w 0x1cc080813c82db 0x1abc06881a2837f 0xf74382810a83b3 0x49e093813a8217))) (q (q (w 0x5b41f383e51259 0xc4022882083c7 0xec435b41f782da 0x84e21c80b08413) (w 0xcec0df882106d9 0x65c0ef81390ace 0xcec4a8423182da 0x354193832b0aae)) (q (w 0x5b40cb81190bda 0x93c40e813a8487 0xa463f0896684ef 0x51c3bb805d0d29) (w 0x17636786830292 0x78a0a3c0310025 0x30411d822b05ba 0x1ed430280c901b6)))))) (q (q (q (q (q (w 0x55c13b85830afe 0x5b40de40c98276 0xaae0b68558837b 0x157a156c16d0ab9) (w 0x5b41fb42af82da 0xade0b682b68563 0x161a164c16d0ba5 0x5b42ed42cb82da)) (q (w 0xb5e0b6855285a7 0x1afa172c16d0aad 0x5b425342ef82da 0xc1e0b6894085f7) (w 0x8e218ac16d0745 0x5b432b423982da 0xcae0b688208643 0x259219dc16d08e1))) (q (q (w 0x5b448e434382da 0xd1e0b6881e868b 0x1962082c16d0209 0x5b404c434982da) (w 0xb560b682d48133 0x10a003c16d000d 0x5b4029404382da 0xd2e0b6836c80a7)) (q (w 0x7b217cc16d05f1 0x5b409841ed82da 0x53e0b6814e8263 0x2be0b880af0295) (w 0x242a0a4c1490569 0xcdc31d416d858a 0xad6184867082e3 0xb0e44382c31195)))) (q (q (q (w 0xe3c1b882eb065d 0x43a162c3dd07c2 0xad4184832d05d6 0x43e18483e1073a) (w 0x14418488b1098d 0x78434842b5821e 0x159c09086930782 0x22b415e80b1032e)) (q (w 0xc244b0833500be 0x43c028810901e6 0x17e00982b50872 0x23b434983290d11) (w 0x65c2b3813d0242 0xad410942eb8026 0x9fc161853e865b 0x234c13d872d0942))) (q (q (w 0x1c9443e88490e2e 0x14408480f30e26 0x64444e81810ad2 0x9ee00982b5021e) (w 0xabc231893b03c1 0x1ce436e83110312 0x1e520f0c3290e7a 0x79418a89810762)) (q (w 0xa7410b8269004a 0x1cec36686b50312 0x78437687810f0e 0x6413d80d301a2) (w 0x16cc2b4861b027a 0x60c0d185670b42 0xc7c19681970302 0x4c08480f3007a))))) (q (q (q (q (w 0x6608782b500be 0x6240f0821904a5 0xd439c873b00ea 0x186c0c085b3009e) (w 0x940f6427b8306 0x1e0439d86cd03e6 0x4d40f081230dda 0x186c13d80d301aa)) (q (w 0x6040c185a10ad2 0x640cf805d065a 0xf418f82b500be 0x43c08480f30026) (w 0xc240878051117a 0x9603e83da8033 0x4a410c82d70595 0x119c16c403d849e))) (q (q (w 0x17617f847c80a3 0x17e143811b01dd 0xb7c00a83e70131 0x38c07080c1016e) (w 0xfc2d88577100a 0x5341df824f04ee 0x4040a7409981a2 0x1fe406080b7002a)) (q (w 0x159c40280e30276 0x56068814d0aee 0x4041f384dd02b9 0x169416b82b7043a) (w 0xe2c05d856f0ae2 0x38417080170136 0x26e115814d01c6 0xf9c16e803d0691)))) (q (q (q (w 0x30405b81010036 0x15fc307813b0ff2 0x8ac04d85730af2 0x16c42e280db04a2) (w 0x34404c80150cc6 0x97c3554015829a 0xb5c2ad403d8eba 0xbf404f80d504ba)) (q (w 0xf2c13687f300be 0x12840818085006e 0x135426988b308be 0xcfc34082070026) (w 0x15a433580f9066e 0x5ac2b385fd100a 0xa8435b81970302 0x67c35d869f0d62))) (q (q (w 0x17e35e86ad07d2 0x18e031829b025d 0x41a04dc33d01d1 0xcac1a540438086) (w 0x159c40281bf10a2 0x27e1f486f90f0a 0xce419383170405 0x362074c1970bda)) (q (w 0x37c12940d781ae 0x3662d982170f8a 0x168414181b903d9 0x13c0c08269053a) (w 0x9a2027c19f0262 0x67c098804f050e 0x64206fc103009f 0xa5c35386bd0096))))))))) (q (q (q (q (q (q (q (q (w 0x212c4e4404b84fe 0x80402582a881df 0xe14149404b8d5a 0x742c681330f7e) (w 0x14420f833d0682 0x11841fd844f048a 0x186c0b5865b0312 0x5c4189401d8306)) (q (w 0x6bc35a80030d7a 0x6a435a40518d6e 0x3ac34b82f50942 0x1aac03c833d0702) (w 0x17b400e86b300a2 0x1ac40b581970c7a 0xaa400981f10d5a 0x1bdc14780290d6e))) (q (q (w 0x140cf86bb0096 0x4437880ef0286 0x760a6841d001a 0x70c18780b50ce9) (w 0x128403089dd1136 0x14fc29e80a90196 0x1aac004803701ce 0x4c17380ef0d5a)) (q (w 0xd201bc6a7052e 0x5dc03480e502a2 0x1f840d5807b0126 0x23c1b182928097) (w 0x8fc073823307c6 0xdc24b804b04de 0x65c0cc8567112a 0xb9c3538103054a)))) (q (q (q (w 0x143568143052e 0x1bc4006841d0022 0x23a01bc01d029a 0x254a028c23f0466) (w 0x71435b86b3085a 0x6b4025897f0fc6 0x24e40c980510dee 0xf2c15282f506c6)) (q (w 0x3bc3538103010a 0xfa400e8011001a 0x1435680370d7a 0x65c2fe8013083a) (w 0x1aec0a181830c36 0x12e0cf814d0de2 0x1bc4025805f0d55 0x10740a68005006e))) (q (q (w 0x16ea00ec01d053e 0x1af4081821707d2 0xde13f82970d4e 0x1ac417b80d50649) (w 0x12e08186bb0d3e 0x22ca02fc04f0025 0xa435b801301be 0x44c20e869f0d62)) (q (w 0xa60cf800d006e 0x44c34f86b100bd 0x1ab4081801d001a 0x17e0a6841d000a) (w 0x12c16783550d55 0x19c35e83e909ea 0x81c00983290d6a 0x44081805f0d6e))))) (q (q (q (q (w 0x9540cf800d006e 0x1bc435d801d0052 0x53420e80050d5a 0x11142ad40059166) (w 0x6cc0dc84e105ae 0x360bc8163042e 0x13200ec83104a1 0x39403e876106ce)) (q (w 0x65c02885fd06c6 0xa611e8735064a 0xaa200ec0a30039 0x97c44f828f0052) (w 0x16c068877b01de 0xaa44e489068053 0x50c3788028806f 0x14a014c19f000a))) (q (q (w 0x1740f581d104e2 0x1d44492848f03a6 0x61c22b87e3085a 0x15a444a82511062) (w 0x6642b385a10b66 0x6ec16881970302 0x16c06887710e6a 0x69413580130eea)) (q (w 0x12e0ca8255035a 0x1ddc0fe840f0871 0x1ba416880070416 0x1df43ba817d0ee2) (w 0x774003877680a3 0x1dd43b886e9033e 0x85c02840538efa 0x1cd414b805305a2)))) (q (q (q (w 0x67c0a1804b0552 0x12e0148013000a 0x85c2d9801d03f9 0xb440c0825f0416) (w 0x5d200ec0d10ef6 0x12fc25482450642 0x14943bb84f301e2 0x1dc4374845f121e)) (q (w 0x13cc07840518efa 0x14e13080810942 0x1dcc41880510899 0x186c029842d0146) (w 0x1df40b581830cd6 0x82c10b8215041a 0x122028c19502f6 0x81417640499062))) (q (q (w 0x4c00e80510092 0x67c002805b01a2 0xaa414b827f02fa 0xa400287350286) (w 0x20c4017401d8096 0x1cd419282a3005f 0x7412a81ad034a 0x67c06880290096)) (q (w 0x2324009800500b6 0xa60178012803b 0xc017c0070ef9 0xe6c01740038eea) (w 0x1ddc3b886e90eea 0xd0c0d9855a805f 0x4c410b804f0472 0xbb4241404b833e)))))) (q (q (q (q (q (w 0x61c06c404f854e 0xbc027804b0302 0x67c12f825b0ef6 0x1ddc3b886e900b6) (w 0x1439a82250026 0x1dc43748002805f 0xa417687350eee 0xa3c39a802f064a)) (q (w 0x7ec464889f01a2 0x44c00e82070402 0x4c002805b033e 0xc46481448007) (w 0xc46480108007 0x1617285dc8007 0x3a001c7bb0005 0x132007c0bd00c6))) (q (q (w 0xaa4132800f01da 0x634269400f852e 0x7618381748023 0x72014c7d1073d) (w 0xd8c0e6401d89fa 0x12e03b82fa805f 0x26408182170191 0x1e0437680d1002a)) (q (w 0x1e54392825f0006 0x563dd86b50de2 0xb7418d85290561 0x171406d80c1070e) (w 0x15fc09387b50c0a 0x206c09d83450b06 0x34412f815704ee 0x1bc40868794809b)))) (q (q (q (w 0x13e3dd86b50e4a 0x2ec070816b0ae5 0x1bb403a83430ade 0x1e5412f80130006) (w 0x1ad439280d10de2 0x53a028c0fb0f76 0x94408f80c1002e 0x15d42b1860501c6)) (q (w 0x5e12f85830afe 0x13c27e84fb00a1 0x3fc00b813f0f2e 0x1e540098015009a) (w 0x34437687810de2 0xc3dd86b50e4a 0x20cc06389e2809f 0x13c14b89850806))) (q (q (w 0x3cc07f8017019e 0xc3c086ed009a 0x1b3437887950026 0x1c9406880150ece) (w 0x5639d87bb0d6a 0x2ec0a580a104cd 0x7429485710366 0xe1c0d082b1056e)) (q (w 0x171406d82df0636 0x384071811f0182 0x97c2b986050cb6 0x1e0437683c302d6) (w 0x1bc43ca80130006 0x89439287bb0d6a 0x15fc22d4017802a 0x1c943dd86b50006))))) (q (q (q (q (w 0x78a00ec0170ece 0x171406d82e1064a 0x196c071823b0182 0x1d9c00e85730c0a) (w 0x97c0018781002e 0x1ad437887950e4a 0x1cec00a82250f76 0x1eec35a872501a2)) (q (w 0x1ad40688724802b 0x8ac0a540178f76 0x76164865509fe 0xb8405b860901c5) (w 0x97c136801d05ba 0x1ad43788795002e 0x1e0400187250f76 0x541fa83f307de))) (q (q (w 0x1ad43788795021a 0xc09c87250f76 0x1360018138803b 0x38408a81170c39) (w 0x16c42d585771012 0x74026873b0cda 0x1e5412f8015002e 0x1c943dd86b50de2)) (q (w 0x3f40d140158006 0x11402382b2802f 0x11e21a86bc803b 0xd2026c7b70ec1) (w 0x1654172807301fe 0x19b4129825d031e 0xd60c085b3042e 0x13e3aa84250f11)))) (q (q (q (w 0x1460b1816103dd 0x1852029c22f01e1 0x17e219805d855e 0x18636081490e39) (w 0x18e10183230799 0x1c5a030c0610e3d 0x1cb2033c7370462 0x18c04b83e9013e)) (q (w 0x65c2b3813d0346 0x1ee033873480c7 0x20610d83210b4d 0x202042c1690c8d) (w 0x77a047c229013a 0x3cc0124093867e 0x9609c81a307c6 0x25e03e890b0196))) (q (q (w 0x68a04cc0d5027d 0xaba025c1190096 0x12e02580d501a6 0x40c1a187630ab5) (w 0x1ce039813c813f 0x65c2fe810300c5 0xf8c138847480c7 0x3cc27a83fd01e2)) (q (w 0x1f8441482ba8143 0x57c1b8874c8147 0x28a054c96b0872 0x34435980b5874a) (w 0x1dea05bc7230d22 0x26204dc79b0136 0x754037407780ee 0x25617a809480df))))))) (q (q (q (q (q (q (w 0x4a04cc3b10d4d 0xb1c2c740bb8886 0x2f6061828b046e 0x262060c9950025) (w 0x159c060409981a2 0x11c35740c1832e 0x11e06883b10bd2 0x232400480bd0182)) (q (w 0x30e1238012817b 0x1ca063c7eb0025 0x1dbc16a804b05f6 0x181403186e50ec6) (w 0x12e0cb856702d6 0xa5c0aa8375001d 0x18942f4868d03e2 0x4c03c898d0fde))) (q (q (w 0x31c00a80930096 0x65c2b380d505da 0x253a007c1810b42 0x128400988d30642) (w 0x1b143af82970a7e 0x1d5c0a480c5086a 0x3c3a787510dc2 0x2405e88c9088e)) (q (w 0x64444e80d305da 0x1ec39840098182 0x30400486dd0e66 0x111c05d40099192) (w 0x3c1768014801f 0x1c5c38d871d0e3e 0x4a004c8c90012 0x3e0cb8567131a)))) (q (q (q (w 0x185c00783b10bd1 0x30a025c0c101a2 0x1cd439987310462 0x232402587370dba) (w 0x1b9400d80348097 0x94c4e2811101f6 0x4640d18279132a 0x60c2b181970ace)) (q (w 0xca400f4035842e 0xa340b982590ac2 0x1d4c3a88149086a 0x171c2ca800f0eba) (w 0x10419582e5055a 0xa7413481630396 0x158c2238103018a 0x34c10b8183109a))) (q (q (w 0x2240bf400f81aa 0x18a416982c109ee 0xc407482fb0bbe 0x1d3c428801300f2) (w 0x1db437287630ec2 0x111c01a80d5001e 0x5ac32d86051192 0x4e2004c04b0012)) (q (w 0x1ec00b82d70696 0x1cc44288077037e 0x1b743a087350e66 0x159c02580090e6e) (w 0x23240b581970c0a 0x1b0c0a3871a8013 0x1eec16840098012 0x3e4648735042e))))) (q (q (q (q (w 0x6140e7842503f1 0xc1411a88630fde 0x3fc2f285a30486 0xc407482fb0686) (w 0x1684009807900a2 0x111c10b81810126 0x5e06a80d30786 0x5c00fc7bb0d4d)) (q (w 0x30c0688009001e 0x10c40dc805c801f 0xa5417c823909c2 0x85c37087530ebe) (w 0x158200bc183109a 0x4f419481b30642 0x21340cb8567053a 0x85c0c185631302))) (q (q (w 0x14f414c80a6806b 0xae414b81530806 0x5c01a80f310ba 0x35406886ab0026) (w 0x1d74004844701a6 0x3c37087310ea6 0xdd414c86e2806b 0x5c42082970806)) (q (w 0x156c2ca81c7031e 0x6c16b82e502a6 0x217412e8259007a 0x94c01f80f301f6) (w 0xd408c81a30296 0x1b8410b81830ac6 0x3c3ae87530e62 0x51a007c009088e)))) (q (q (q (w 0x3c004822301e6 0x1eec35540178196 0x5e06880170037 0x943a840358186) (w 0x23240078017006a 0x8c007c6f10012 0x26004800f00b2 0x137c14b84f51379)) (q (w 0x130c03f842d13c6 0x2324026813907c6 0x213409e8625138a 0x2c1b980ad0ace) (w 0x5b413e81970306 0x1a4485838d06c6 0x2e00480cb0ce6 0x2aa007c16f0109))) (q (q (w 0xe24007802b0116 0x32c339800b0032 0x2fc026400b8012 0x1a416681b70666) (w 0x24007c1190346 0xd541b240178016 0x6dc199868f0156 0xb34034806b10e2)) (q (w 0xc340ef40258232 0x4c01280358232 0xd2012c009059a 0x9400b4035859a) (w 0x4a005c6f10016 0x1c7439280690002 0x32c02c82ed0ce6 0x1c5c0058009088e)))))) (q (q (q (q (q (w 0x16413c871c8003 0x638b800b0002 0x1dec06b8865015d 0x232400c8001012e) (w 0x2c03e890b0196 0x133c00940178012 0x15406286e70056 0x203c03480e505ea)) (q (w 0xcdc339890b002a 0x77c44e80cb05da 0x5c0058191006a 0x3143b040258012) (w 0x19cc02d80690756 0x9400780cb01a2 0x600480170002 0x77c17683370ccd))) (q (q (w 0x5c004800b059a 0x2446487348013 0x600186f10002 0x1c9c43e892b0e59) (w 0x1dd2004c7130e4a 0xbe43c7400b802a 0x260c0b081890efe 0x6ec00482170652)) (q (w 0x6042d081830ac6 0x3e201895a8013 0x1f840ed82e9065d 0x26d41ff888700d2) (w 0x1a1c00786c10216 0x124c04684a105ea 0x1c8c3898727020e 0x16840cb85670376)))) (q (q (q (w 0x240c8889d0302 0x12ca00ac0190002 0x100c0078691132e 0x21bc0c486cb011a) (w 0xca44c180f301ea 0x158c0dd8015042e 0x240c085a10306 0x1b416240158002)) (q (w 0x26d444380cb00d2 0x3c360810b082a 0x41c24984a105ea 0x6ec39187130e3e) (w 0x64444e81970ace 0x2c00c80010012 0x2340aa8690802f 0x3d443781890d96))) (q (q (w 0x5c10b83291306 0x158c00581bb002a 0x40c085a10306 0x128400786c0802b) (w 0x1c8c4988107136a 0x62402740178376 0x85c19489831062 0x159c0dd8015002e)) (q (w 0x16840c18563032e 0x400580090302 0xa3415685ca802b 0x1d4038809d0422) (w 0x9e449f80390236 0x1b0c0eb81070226 0x1c8c36c80610e3a 0xc0c085690376))))) (q (q (q (q (w 0x214c4c140178002 0x5c10b8329127e 0x242938003002a 0x6042b185a10ad2) (w 0x2c0dd80010306 0x1dfc003878e8013 0x3c47083dc802b 0x7cc19d400f8806)) (q (w 0x4109401783ea 0x9600980090033 0x9e4043808f0071 0x1b0c38e86d903ae) (w 0x9400980090016 0x1b943b180068057 0x1e08184e313a6 0x5c220843f0899))) (q (q (w 0x5940c1861b002a 0x1da200ac1bb0482 0x543bb879d086a 0x4f406a824b00e2) (w 0x159c00381a3010e 0x1d400b4007832e 0x62414087631306 0x40c07f84e30e52)) (q (w 0x60c2b181bb0f82 0xcea00ac1810b42 0x37406d8441033a 0xd8c0e7828d0226) (w 0x7a403282410b96 0x92c12480710642 0x3540b2820b041a 0x21c01c813d01a6)))) (q (q (q (w 0x1c29380150346 0x65c32d85670bfa 0x421c802b02d6 0x4c004800b0376) (w 0xdaa003c003004a 0x2627284e1070a 0x563b284350f1d 0x1d42012c0590d85)) (q (w 0x822015c0690a32 0xbec2f283050702 0x34402b805101d2 0x65c2f6813701aa) (w 0xd607f81810b42 0xf6123870704a5 0x8bc3ae802f0135 0x6cc0cd817904b2))) (q (q (w 0x62414082450f8a 0x18542fa80090862 0x4dc02882fb006a 0x213424480ff01f6) (w 0x3541e181810b42 0x1c092803b007a 0x4c0c18563042e 0x9c3ae402f8002)) (q (w 0x156c0fd89810dc6 0xdd412a822d0552 0x6cc19587c502b2 0x1aac345807104fe) (w 0xa7437087530e0e 0xc4090813d04d2 0xec01e80d1005e 0x65c2b38013000e)))))))) (q (q (q (q (q (w 0x409281830ac6 0xa5c2434027842e 0x56412281f10552 0x4dc2f481b104aa) (w 0x94c4c187c50d1a 0x138c07b88530166 0x158c00981030f82 0x4940c085a10306)) (q (w 0xa2017c2170002 0x15c0ca852f0122 0x428d8263008e 0xd612a80d10196) (w 0x1d4c3ae89810ab5 0x52418189a68083 0x12e3cd876d063a 0xd402589810019))) (q (q (w 0x16d42e385e3045a 0x79416b82ab0f8a 0x1c40b181b303ce 0xa7406980d500d2) (w 0xc40d1813d04d2 0x122410b8027005e 0x159c0b58013000e 0x21342b181970bfa)) (q (w 0x5c3f3400d8306 0x1d4c3ac801784ea 0x1d428c803d0eaa 0x69c08c824700d2) (w 0x60c2b180f301fe 0x6a013c1810b42 0x1f409c83e30fb2 0x9c01881a301a2)))) (q (q (q (w 0x9641d889c48037 0x6cc0fa824d013e 0x17a4140824504ea 0x60c2b1813701aa) (w 0x1b9400088530f82 0x1d400b402f8206 0x1d8c017811904a6 0x3fc3e084e310a6)) (q (w 0x16840c185630206 0x17a00bc0010302 0x11843ae402f82ce 0x1d643838617089a) (w 0xc40c1861b0eaa 0xa40c48664806b 0x1c40178035016e 0x34c06a80d100d2))) (q (q (w 0x4840d1813d0196 0x1224006801b002e 0x65c2b38013000e 0x3600081830c36) (w 0x12406887bb00b5 0x340008013042e 0x401380168037 0x9e03480b4802f)) (q (w 0xc409e82e30ea2 0x2cc347801b002e 0x159c00687730eee 0x40098007032e) (w 0xa5c17380a2800f 0x1c6c03488ed0e5a 0xc403080c5086a 0x16438e871f0026))))) (q (q (q (q (w 0x1c0118025001b 0x3c3c740078006 0x6243bf883d05f2 0x40c4c1816110a6) (w 0x6ec194821701e6 0x6042d081830ac6 0x5e0008191113a 0x4dc0d382810ec9)) (q (w 0x2c44bc401b81e6 0x6ec21c81030036 0x5c00081970ace 0x21143fa40238026) (w 0xa40f883a5057a 0x34403482410d02 0x92c348868b0196 0xc409081a3027a))) (q (q (w 0x159c0dd8023010e 0x40c1861b032e 0x2c408840238026 0x6c0cb856708fe) (w 0x40dd80170206 0x7fc25082f2806b 0x40c00d803506aa 0x81c00b80010376)) (q (w 0x52421a828c806b 0x113c15e80288097 0x67402587650e9e 0x168c2e381cf03f2) (w 0x1c419582410162 0x83412580cb00d2 0xe40d1813d02ca 0x20c01a80870062)))) (w 0x159c30d80170046 0x10e425c81970306 0x8e00981bb0002 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,33),(2,1472695771055865862),(3,16107962427),(4,111838108831314865574789138),(5,15705309290),(6,8264654787818616520730),(7,109417121713999877736587306),(8,1085497264380780689),(9,46),(10,9298194960917522554912),(11,517972784979566639),(12,15705268338),(13,569486875777795600473642983447),(14,58830448975883),(15,475160),(17,72846414189946394248667168),(18,7650852891),(19,113809722318863),(20,113812742258830),(21,71032657030077473125679119),(22,128657491878089),(23,4206335084793312657414),(24,43433863675930),(25,132506990534801),(27,554652754681563242751472050272),(28,481918149437284378),(29,129207784661199),(30,767592345191869895453788340246),(32,528169746076680797363115113617915411529762),(33,20605366676720917908702815054700265506),(35,76171514123196512352862231),(36,69521499201562003577888790),(38,123159932829723),(40,166029410197518),(41,14020088505350335438901),(43,1121509562147856407),(51,29319808788892431306457111),(55,139104396075234),(62,14698569842),(64,282266651374322593258453221391),(67,481917599077490714),(74,1504313881274138671),(76,136893090422807),(80,7708231791210006797421539622346779),(82,4612203994514123972650),(84,9335137995265698029682),(88,15168397426),(89,508963386433069073),(90,113809722318990),(92,259997331267128355574866067462),(102,132505043869801),(114,14161174642),(130,222846737750257574251306500102),(131,517973337956999210),(136,119860592492571),(140,2147663886),(142,120410080493682),(144,1288055334098911249),(146,15436898419),(149,9298140911124588765262),(150,12766061198457352970266),(156,6510313504),(158,157232310468622),(160,108208010949533258513596454),(173,8634112117636982063142),(181,413),(186,14905419600110310195234),(192,432),(193,420),(200,416),(203,428),(209,2147696662),(211,120406858940439),(222,264949393471234821048244518918),(224,14905446625006609326090),(230,63779392602162),(236,8264825944945488822298),(239,6510215200),(251,963141228878316783730038145047),(271,32989308665882),(272,128107802738802),(280,247617327665864945761863860247),(284,309515235143798960622326333474),(290,463901001410535438),(291,43433863675926),(299,436899196801646618),(308,517946946456313882),(320,463901001343385614),(322,120960977551474),(328,1058462474557333643),(334,517946396431958042),(342,1823976541990764550),(343,1841990940500246534),(345,58830449360938),(351,1468216364308684806),(362,123323420671525002857275424),(373,1053921485359677466),(375,1824007879146037254),(376,53332488609809),(381,1842004685469474822),(384,12175256455500821782538),(389,108203325485551235583762470),(392,108207494967626950399967279),(405,1751930493898776586),(419,15052993577442286829597),(420,34456525915544701768908806),(437,1522266157712302098),(442,103365435662481),(536,194620672491619),(540,15705358563),(569,891425031574052344718489354278),(587,116562125267079),(614,13208386729564038815782),(652,1058466322848104590),(685,14315123789751604543522),(689,3449143),(691,3514655),(720,3547439),(758,3514703),(766,3514715),(781,3449191),(809,1612398074985766950),(865,14630174747),(872,1612345298024603689),(875,132506990739601),(879,80273610948666),(888,249),(904,1053968764360220730),(905,1053968764360220726),(989,153),(992,126458467762203),(994,11437499272096421175334),(1021,12765709902292852490266),(1048,1035951066040360999),(1056,113259361722383),(1062,3449203),(1065,1035947767102824487),(1073,11142315338119445266446),(1102,3416427),(1124,225),(1126,9150670557827942711496),(1141,14094508182),(1142,9664118799),(1158,262466865186225991416331452422),(1170,1008919572671488015),(1176,113253321924623),(1215,132506722099345),(1247,113253590360079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2203804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x133449880cd11d9 0x1cb201ac01310c6 0x1794007830105aa 0x3fc36182fb0d82) (w 0x1c8407980f50206 0xc640b586050db2 0x22740dd8723020e 0x1c6a007c0010322)) (q (w 0x3c01882eb0066 0x186c2d080350316 0x60c0c082b30942 0x4c0dd8713020e) (w 0x3e00080230e46 0xce00780230049 0x27411480810279 0x21c01c81a30ace))) (q (q (w 0x1b640078033032e 0x1c00580130046 0xdac1c18138801f 0x66c0ba822f039a) (w 0xa0412287c50366 0x2421f84310312 0xbec15686150bea 0x85c06a813700a2)) (q (w 0x158c07d80ff0206 0x6042d08183109a 0x94c01d88528013 0x158c0048013007a) (w 0x4c24481030306 0x15a004c217024a 0x2401880470076 0x3c009812500de)))) (q (q (q (w 0x1142011c001000e 0x5415e844f0172 0x8b4020803b0052 0xcac03481e70f8a) (w 0x58c0dc81b3027a 0x9a42b385630c36 0x4940cb8183053a 0x32c0098031042e)) (q (w 0x1bc01180d501a6 0x3c0048007024a 0x3c00481a30002 0x96423940098002) (w 0x186c12686d102ea 0x6cc31181830ac6 0xcac156802f04ea 0x1b943b287630036))) (q (q (w 0x40c07f81a710a6 0x6e06a80d301e6 0xcdc14284951199 0x23ac09c81df07c6) (w 0x4e2011c0b100fa 0x114415e80290256 0x186c01880150312 0x159c09e80690306)) (q (w 0x81c0084015832e 0x12b405488410d56 0xbc3788023002a 0x65c2b3813d00e2) (w 0x35406980cb0912 0x4c000803101a2 0x12e4000801b0023 0x210200ac0130912))))) (q (q (q (q (w 0x146411084950dae 0x6e03480b1023a 0x214c34680cd0899 0xbc00d87c10222) (w 0x46430d807500d6 0x91c24480010306 0x40c07f80fb01e6 0x3c00480150026)) (q (w 0x3c00a81a3000e 0x1262004c009000e 0xbec2508021012a 0x1caa00ac2d50142) (w 0x1c6c12380150de2 0x1b6439086c30076 0x1cb40b5866b0c0a 0x65c2f6812500de))) (q (q (w 0x560098183109a 0xd5438e812d0661 0x1c6c34380690076 0x540188121027a) (w 0x65c39685670bfa 0x56009812500de 0x40038009004a 0x54006401b801e)) (q (w 0x3c00080070012 0x5c00940098036 0x14a005c71f0016 0x66c24d855b0942) (w 0x6c413981b30f8a 0x8e43358563048a 0x5ac0c189250656 0xec02488310efa)))) (q (q (q (w 0x3fc026801300de 0x4943b986e90ee2 0x2c38f82170002 0xda006c0070012) (w 0x9540a9820706ea 0x4843e286c90d1e 0x159c2b1827f0512 0x65c0c1821f03b2)) (q (w 0x4c03788310efa 0x49410b800b001a 0x4004871f000e 0x1c00c804c800f) (w 0xac08c400b8012 0x69c0058013048e 0x1c00480f3009a 0x4f4013868e800f))) (q (q (w 0x7643a885670242 0x1c0098031032e 0x1e00180090e3e 0x1ccc36e80670e61) (w 0x34c00282be8013 0x294021400581aa 0x86410781bc8017 0x158c08c825300ea)) (q (w 0x1d0400580990306 0xc440ad830b08ca 0x186c39d86dd0e6e 0x1ce438b81890306) (w 0x34400f400b8002 0xd22006c0070e2e 0x1d4038800f844e 0x68c08c825304a2)))))) (q (q (q (q (q (w 0x624005800d002b 0x158c38b87390026 0x1c39e80010306 0xb415d400b8006) (w 0x10e40588008801b 0x2c41d2800c802f 0x1cd406880170d4e 0x1c00087170872)) (q (w 0x1c5c39c8189002a 0x400381830ac6 0x3e0078250801b 0xbaa006c00d0025) (w 0xc7c4bf80050202 0x1cc200ac7170dba 0x1b7439b80150462 0xb6c22f800b0e6a))) (q (q (w 0x1ce438b818902b6 0x340c1861b0622 0xbaa00ac0070002 0xc7c4bf8005003a) (w 0x117c388873b0dba 0x1c5c0c4815b05b6 0x60c30d83110e72 0xd1c17840058002)) (q (w 0x41415785a303f2 0x740da81f7033a 0x26fc0188281048a 0xb6c00a80050e62) (w 0x1cdc0c4831102b6 0x1cec39a87390dba 0x2c25c81830c36 0x354000800d0e22)))) (q (q (q (w 0x4c003871701a6 0x117c4bf8688800b 0x418889bf00d6 0x3400281190026) (w 0x2c00381830c36 0xec40a040058006 0x1b7a005c39f057a 0x3940048291092e)) (q (w 0x2cc344800b00fa 0x186c39e87390312 0x34435383a50306 0x1cd400980cb0e2e) (w 0x260008007000a 0x62403a800f04a5 0x464005c013007e 0x60c2b180090346))) (q (q (w 0x1c38b80010e72 0x72417781c08013 0xa041228733008a 0x440798137034e) (w 0x1ce436e80d50026 0x1c39a87170002 0x2600480050912 0x68c08c85630015)) (q (w 0x1c5c00087390306 0x260018009000e 0x1140e482ad0381 0x35409b8281048a) (w 0x2d44df400b81a6 0x1a24005813d00d2 0x122439c86dd0166 0x65c2b3873d000a))))) (q (q (q (w 0x1c5c06886a70002 0x1d02006c013000e 0x1eec353825f0de2 0x1ce4009818904a2) (w 0x340c185630e2e 0x360018001000e 0x95c3fd80711219 0x2c3998743027a)) (q (w 0xc7c009803b00de 0x122439a87390dba 0x340048125000a 0x40cb85fd0ace) (w 0x1c38b80d301aa 0x4c00580308013 0x1ce436e80090e62 0x122400387170002))) (q (w 0x194c1994005800a 0x1a244bf835508be 0x4c0c489bf00d6 0x186c002811900d2) (w 0x1c5c00087390306 0x2324001800d000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h15 h55 h59 h61 h95 h96 h97 h102 h107 h108 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2203804 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1225 96),Z2362,Z3745⟩,⟨(R (R Z352 u79 79) u87 87),Z1506,Z2692,Z3895⟩,⟨(R u15 Z633 15),Z1874,Z2991,(R Z4020 u87 87)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2117,Z3462,Z4143⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1283 u91 91) u93 93),(R Z2456 u44 44),Z3792⟩,⟨(R u1 Z423 1),(R u96 (R u95 Z1634 95) 96),Z2753,Z3921⟩,⟨Z706,Z1959,(R (R Z3094 u44 44) u59 59),(R Z4042 u91 91)⟩,⟨(R u18 Z986 18),(R u108 (R u107 Z2250 107) 108),Z3543,Z4166⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z497,(R Z1770 u43 43),(R Z2880 u55 55),(R Z3944 u91 91)⟩,⟨(R (R u15 Z750 15) u31 31),Z2025,(R Z3229 u128 128),(R Z4063 u93 93)⟩,⟨Z1048,(R u108 Z2275 108),Z3594,Z1048⟩⟩,⟨⟨Z275,(R Z1415 u32 32),Z2652,Z3861⟩,⟨(R Z588 u44 44),(R u34 Z1815 34),(R (R Z2934 u59 59) u61 61),Z3993⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2063 u102 102),Z3328,Z4124⟩,⟨(R u82 Z1120 82),(R (R Z2328 u111 111) u125 125),Z3661,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1231 u87 87),Z2371,Z3760⟩,⟨Z391,Z1510,Z2700,(R Z3902 u93 93)⟩,⟨Z653,Z1893,Z2998,(R Z4026 u87 87)⟩,⟨Z935,(R u34 Z2135 34),Z3467,Z4154⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1293 18),Z2476,Z3800⟩,⟨(R u65 Z437 65),(R (R u96 Z1658 96) u128 128),Z2768,Z3926⟩,⟨Z719,(R Z1983 u55 55),Z3196,(R Z4047 u91 91)⟩,⟨(R u82 Z1009 82),(R u108 (R u107 Z2255 107) 108),Z3572,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1344,Z2597,Z3835⟩,⟨(R Z510 u66 66),(R u107 Z1780 107),Z2897,Z3952⟩,⟨(R u15 Z781 15),Z2031,(R u63 Z3266 63),Z4091⟩,⟨(R u18 Z1077 18),(R Z2297 u61 61),Z3601,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,(R u96 Z1437 96),Z2656,Z3868⟩,⟨Z599,(R u98 Z1829 98),Z2947,Z3999⟩,⟨(R u82 (R u65 Z859 65) 82),Z2083,Z3339,Z4129⟩,⟨(R (R Z1151 u31 31) u55 55),Z2332,Z3682,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1242,(R u63 Z2385 63),Z3765⟩,⟨Z403,(R u96 Z1539 96),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z1901 u97 97) u102 102),(R Z3012 u114 114),(R Z4031 u87 87)⟩,⟨Z941,(R u98 Z2151 98),Z3496,Z4158⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1306 18),Z2511,Z3808⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z2794,Z3932⟩,⟨(R u15 Z725 15),(R (R Z2008 u111 111) u119 119),(R Z3201 u61 61),(R Z4053 u93 93)⟩,⟨Z1023,(R u108 (R u107 Z2259 107) 108),Z3578,Z1023⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u15 Z518 15),Z1791,(R (R Z2907 u119 119) u128 128),Z3958⟩,⟨Z790,Z2045,(R u63 Z3272 63),Z4105⟩,⟨(R u18 Z1089 18),Z2307,Z3632,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1453,Z2671,Z3879⟩,⟨Z612,(R u108 (R u98 Z1840 98) 108),(R (R Z2964 u123 123) u125 125),Z4010⟩,⟨(R u18 Z890 18),(R u107 Z2093 107),Z3417,Z4133⟩,⟨Z1182,Z2343,Z3697,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R u63 (R u15 Z2398 15) 63),Z3786⟩,⟨(R u1 Z411 1),Z1545,(R (R Z2747 u119 119) u125 125),Z3916⟩,⟨Z694,(R u34 Z1911 34),(R Z3017 u114 114),(R Z4036 u91 91)⟩,⟨(R u18 Z972 18),(R u98 Z2160 98),Z3538,Z4162⟩⟩,⟨⟨Z186,(R u82 Z1323 82),(R (R Z2537 u97 97) u114 114),Z3817⟩,⟨Z459,(R u98 Z1736 98),Z2859,Z3937⟩,⟨(R (R u15 Z745 15) u31 31),Z2013,(R (R Z3224 u125 125) u128 128),(R Z4059 u93 93)⟩,⟨Z1037,(R u108 Z2266 108),Z3586,Z1037⟩⟩,⟨⟨(R u65 Z238 65),Z1398,(R Z2643 u119 119),Z3854⟩,⟨(R u107 Z547 107),(R u34 Z1800 34),Z2912,(R Z3983 u91 91)⟩,⟨(R u96 Z820 96),Z2055,Z3321,Z4110⟩,⟨(R u82 Z1113 82),(R Z2324 u111 111),Z3639,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1470 u31 31) u61 61),Z2680,Z3883⟩,⟨Z628,Z1855,Z2969,Z4015⟩,⟨(R u82 Z903 82),(R u107 Z2103 107),Z3439,Z4138⟩,⟨(R Z1208 u32 32),Z2356,Z3735,(R Z1208 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1226 96),Z2365,Z3756⟩,⟨Z353,Z1507,(R Z2696 u114 114),Z3896⟩,⟨(R u15 Z634 15),Z1875,Z2992,(R Z4022 u87 87)⟩,⟨Z917,(R u34 Z2122 34),Z3463,Z4147⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1287 u91 91) u93 93),(R Z2458 u44 44),Z3793⟩,⟨(R u1 Z424 1),(R u96 (R u95 Z1635 95) 96),Z2755,(R Z3922 u87 87)⟩,⟨Z714,Z1962,(R (R Z3096 u44 44) u59 59),(R Z4044 u91 91)⟩,⟨(R u82 Z997 82),(R u108 (R u107 Z2252 107) 108),Z3545,Z4167⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z498,(R u107 Z1777 107),(R Z2881 u55 55),(R Z3945 u93 93)⟩,⟨Z777,Z2026,(R u63 Z3235 63),(R Z4064 u93 93)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2276,Z3595,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z287,(R Z1420 u32 32),Z2653,Z3863⟩,⟨(R Z590 u44 44),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z3994⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3333,Z4125⟩,⟨(R u82 Z1121 82),Z2329,Z3665,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2374,Z3762⟩,⟨Z400,(R Z1521 u32 32),Z2706,Z3906⟩,⟨(R (R Z665 u79 79) u93 93),Z1894,Z3003,(R Z4028 u87 87)⟩,⟨Z936,(R u34 Z2137 34),Z3488,Z4155⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1297 18),(R (R Z2485 u111 111) u128 128),Z3803⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1663 1) 34),Z2779,Z3928⟩,⟨Z720,(R Z1984 u55 55),(R Z3198 u61 61),(R Z4048 u91 91)⟩,⟨(R u82 Z1010 82),(R u108 (R u107 Z2256 107) 108),Z3574,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1355,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z512,(R u107 Z1781 107),Z2898,Z3955⟩,⟨(R u15 Z782 15),Z2042,(R u63 Z3267 63),Z4093⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3603,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u96 Z1438 96),Z2664,Z3873⟩,⟨Z605,(R u108 (R u98 Z1836 98) 108),(R (R Z2959 u123 123) u125 125),Z4000⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2086 u43 43),Z3341,Z4130⟩,⟨(R (R Z1153 u31 31) u55 55),Z2333,Z3684,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1245,(R u63 Z2390 63),Z3773⟩,⟨Z404,(R u96 Z1540 96),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨Z671,(R (R Z1903 u97 97) u102 102),(R Z3013 u114 114),(R Z4032 u87 87)⟩,⟨(R (R Z964 u87 87) u91 91),(R u108 (R u98 Z2154 98) 108),Z3498,Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2512,Z3809⟩,⟨(R u65 Z449 65),(R u34 Z1720 34),(R (R Z2802 u102 102) u114 114),Z3934⟩,⟨(R u15 Z726 15),(R (R Z2009 u111 111) u119 119),Z3220,(R Z4055 u93 93)⟩,⟨Z1025,(R u108 Z2261 108),Z3579,Z1025⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),Z2623,Z3847⟩,⟨(R u15 Z524 15),(R u107 Z1792 107),(R (R Z2909 u119 119) u128 128),Z3959⟩,⟨(R u96 Z815 96),Z2046,Z3317,Z4106⟩,⟨(R u18 Z1094 18),Z2309,Z3633,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z315 15),Z1455,Z2673,Z3880⟩,⟨Z618,(R u98 Z1841 98),Z2965,Z4011⟩,⟨(R u18 Z891 18),(R u107 Z2094 107),Z3432,Z4135⟩,⟨Z1186,Z2344,Z3703,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1259,(R u63 (R u15 Z2402 15) 63),Z3787⟩,⟨(R u1 Z414 1),Z1546,(R (R Z2748 u119 119) u125 125),Z3917⟩,⟨Z702,(R u34 Z1916 34),Z3071,(R Z4038 u91 91)⟩,⟨(R u18 Z981 18),(R u98 Z2161 98),Z3539,Z4163⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1325 82),(R (R Z2538 u97 97) u114 114),Z3823⟩,⟨(R Z484 u2 2),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2870,Z3938⟩,⟨(R (R u15 Z747 15) u31 31),Z2016,(R (R Z3225 u125 125) u128 128),(R Z4060 u93 93)⟩,⟨Z1038,(R u108 Z2267 108),Z3589,Z1038⟩⟩,⟨⟨(R u65 Z239 65),Z1402,(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨(R (R Z559 u79 79) u91 91),(R u34 Z1802 34),Z2920,(R Z3984 u91 91)⟩,⟨Z821,Z2056,Z3323,Z4111⟩,⟨(R u82 Z1114 82),(R (R Z2325 u111 111) u125 125),Z3641,(R u82 Z1114 82)⟩⟩,⟨⟨Z330,(R (R Z1471 u31 31) u61 61),Z2682,Z3884⟩,⟨(R u15 Z630 15),Z1866,Z2977,Z4016⟩,⟨(R u82 Z906 82),(R u107 Z2106 107),Z3445,Z4139⟩,⟨(R u96 Z1222 96),Z2358,Z3738,(R u96 Z1222 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1227,Z2367,Z3758⟩,⟨Z377,Z1508,(R Z2697 u114 114),(R Z3900 u87 87)⟩,⟨Z643,Z1877,Z2995,(R Z4024 u87 87)⟩,⟨Z922,(R u34 Z2125 34),Z3464,Z4151⟩⟩,⟨⟨(R u65 Z116 65),Z1288,Z2459,Z3794⟩,⟨(R u1 Z426 1),(R u96 (R u95 Z1637 95) 96),Z2762,(R Z3923 u91 91)⟩,⟨Z716,(R Z1979 u55 55),(R (R Z3119 u123 123) u128 128),(R Z4045 u91 91)⟩,⟨(R u82 Z998 82),(R u108 (R u107 Z2253 107) 108),Z3553,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨Z504,Z1778,(R Z2883 u55 55),Z3949⟩,⟨(R u15 Z778 15),Z2028,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4079⟩,⟨(R Z1074 u93 93),Z2281,Z3596,(R Z1074 u93 93)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R u96 Z1432 96),Z2654,Z3864⟩,⟨Z593,(R u108 (R u98 Z1827 98) 108),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨(R u18 (R u1 Z838 1) 18),Z2070,Z3335,Z4127⟩,⟨Z1132,Z2330,Z3670,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1236,(R Z2376 u102 102),Z3763⟩,⟨Z401,(R Z1526 u32 32),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R (R Z667 u79 79) u93 93),Z1898,Z3004,(R Z4029 u87 87)⟩,⟨Z938,(R u108 (R u98 Z2145 98) 108),Z3489,Z4156⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1299 18),Z2488,Z3805⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1666 1) 34),Z2781,Z3930⟩,⟨Z721,(R (R Z2005 u111 111) u119 119),(R Z3199 u61 61),(R Z4049 u91 91)⟩,⟨(R u82 Z1011 82),(R u108 (R u107 Z2257 107) 108),Z3575,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1363 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R u15 Z513 15),(R u107 Z1789 107),Z2901,Z3956⟩,⟨(R u15 Z784 15),Z2043,(R u63 Z3269 63),Z4097⟩,⟨(R u18 Z1083 18),(R Z2300 u61 61),Z3613,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z309 15),(R u96 Z1439 96),Z2665,Z3874⟩,⟨(R u108 Z607 108),(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2088 u43 43),Z3397,Z4131⟩,⟨(R (R Z1154 u31 31) u55 55),Z2341,Z3686,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1247,(R u63 (R u15 Z2392 15) 63),Z3774⟩,⟨Z405,(R u96 Z1541 96),Z2732,Z3914⟩,⟨Z678,(R u34 Z1906 34),(R Z3015 u114 114),(R Z4033 u87 87)⟩,⟨Z970,(R u108 (R u98 Z2157 98) 108),Z3500,Z4160⟩⟩,⟨⟨Z184,(R u82 Z1319 82),Z2513,Z3810⟩,⟨(R u65 Z450 65),(R u34 Z1723 34),(R (R Z2804 u102 102) u114 114),Z3935⟩,⟨(R u15 Z729 15),(R (R Z2010 u111 111) u119 119),Z3221,(R Z4056 u93 93)⟩,⟨Z1027,(R u108 Z2262 108),Z3581,Z1027⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨(R u15 Z529 15),(R Z1795 u97 97),(R (R Z2910 u119 119) u128 128),(R Z3981 u87 87)⟩,⟨(R u96 Z817 96),Z2047,Z3318,Z4108⟩,⟨(R u82 Z1107 82),Z2320,Z3635,(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1464,Z2678,Z3881⟩,⟨(R u15 Z621 15),Z1852,Z2966,Z4012⟩,⟨(R u18 (R Z900 u2 2) 18),Z2096,Z3434,Z4136⟩,⟨Z1189,Z2345,Z3706,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1260,Z2435,Z3789⟩,⟨(R u1 Z420 1),(R Z1551 u93 93),(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨Z703,(R u34 Z1922 34),(R (R Z3092 u44 44) u59 59),(R Z4040 u91 91)⟩,⟨(R u18 Z983 18),(R u108 (R u107 Z2198 107) 108),Z3540,Z4164⟩⟩,⟨⟨Z194,(R u82 Z1328 82),(R (R Z2539 u97 97) u114 114),Z3826⟩,⟨Z486,Z1746,Z2871,Z3939⟩,⟨(R (R u15 Z748 15) u31 31),Z2019,(R (R Z3226 u125 125) u128 128),(R Z4061 u93 93)⟩,⟨Z1039,(R u108 Z2268 108),Z3591,Z1039⟩⟩,⟨⟨Z244,Z1403,(R (R Z2646 u119 119) u123 123),Z3859⟩,⟨Z565,(R u34 Z1811 34),Z2922,(R Z3985 u93 93)⟩,⟨(R u96 Z822 96),Z2057,Z3325,Z4112⟩,⟨(R u82 Z1115 82),(R (R Z2326 u111 111) u125 125),Z3644,(R u82 Z1115 82)⟩⟩,⟨⟨Z333,(R (R Z1473 u31 31) u61 61),Z2690,Z3885⟩,⟨(R u15 Z631 15),Z1867,Z2978,(R (R Z4017 u87 87) u91 91)⟩,⟨(R u82 Z907 82),Z2109,Z3452,Z4140⟩,⟨(R u96 Z1223 96),Z2359,Z3739,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1228 96),Z2368,Z3759⟩,⟨Z382,Z1509,(R Z2699 u114 114),(R Z3901 u91 91)⟩,⟨Z651,Z1892,Z2997,(R Z4025 u87 87)⟩,⟨Z934,(R u34 Z2134 34),Z3465,Z4153⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1290 18),(R Z2460 u44 44),Z3799⟩,⟨(R u65 Z434 65),(R u96 (R u95 Z1640 95) 96),Z2767,(R Z3924 u93 93)⟩,⟨Z718,(R Z1982 u55 55),Z3177,(R Z4046 u91 91)⟩,⟨(R u82 Z1000 82),(R u108 (R u107 Z2254 107) 108),Z3560,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1337,Z2594,Z3833⟩,⟨(R Z509 u66 66),Z1779,(R Z2884 u55 55),Z3951⟩,⟨(R u15 Z779 15),Z2029,(R u63 Z3265 63),Z4083⟩,⟨Z1076,Z2285,Z3598,Z1076⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u96 Z1433 96),Z2655,Z3866⟩,⟨Z594,(R u98 Z1828 98),Z2946,Z3998⟩,⟨(R u18 (R u1 Z840 1) 18),Z2074,Z3337,Z4128⟩,⟨Z1141,Z2331,Z3680,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1239,(R Z2377 u102 102),Z3764⟩,⟨Z402,(R u96 Z1538 96),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R (R Z668 u79 79) u93 93),(R (R Z1900 u97 97) u102 102),Z3010,(R Z4030 u87 87)⟩,⟨Z940,(R u98 Z2148 98),Z3495,Z4157⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1303 18),Z2499,Z3806⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),Z2788,Z3931⟩,⟨Z723,(R Z2006 u111 111),(R Z3200 u61 61),(R Z4051 u93 93)⟩,⟨(R u82 Z1012 82),(R u108 (R u107 Z2258 107) 108),Z3577,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1364 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R u15 Z517 15),(R u107 Z1790 107),(R (R Z2906 u119 119) u128 128),Z3957⟩,⟨(R u15 Z786 15),Z2044,(R u63 Z3270 63),Z4104⟩,⟨(R u18 Z1087 18),(R Z2302 u61 61),Z3620,(R u18 Z1087 18)⟩⟩,⟨⟨Z310,(R Z1444 u91 91),Z2670,Z3875⟩,⟨(R u108 Z611 108),(R u108 (R u98 Z1839 98) 108),(R (R Z2961 u123 123) u125 125),Z4008⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2091 107),Z3412,Z4132⟩,⟨(R (R Z1155 u31 31) u55 55),Z2342,Z3688,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1248,(R u63 Z2396 63),Z3784⟩,⟨Z406,(R u96 Z1542 96),Z2736,Z3915⟩,⟨Z690,(R u34 Z1910 34),(R Z3016 u114 114),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u18 Z971 18),(R u108 (R u98 Z2158 98) 108),Z3524,Z4161⟩⟩,⟨⟨Z185,(R u82 Z1322 82),Z2525,Z3813⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2805 u102 102) u114 114),Z3936⟩,⟨(R u15 Z735 15),Z2011,Z3223,(R Z4057 u93 93)⟩,⟨Z1032,(R u108 Z2265 108),Z3582,Z1032⟩⟩,⟨⟨(R u65 Z237 65),Z1397,(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨(R u107 Z542 107),Z1799,(R Z2911 u128 128),(R Z3982 u87 87)⟩,⟨(R u96 Z819 96),Z2054,Z3319,Z4109⟩,⟨(R u82 Z1109 82),(R (R Z2323 u111 111) u125 125),Z3637,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1469 u31 31) u61 61),Z2679,Z3882⟩,⟨(R u15 Z622 15),Z1854,Z2968,Z4014⟩,⟨(R u82 Z901 82),(R u107 Z2102 107),Z3437,Z4137⟩,⟨Z1192,Z2354,Z3733,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1282 u91 91) u93 93),Z2450,Z3791⟩,⟨(R u1 Z421 1),(R u96 (R u95 Z1633 95) 96),(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨Z705,Z1958,(R Z3093 u59 59),(R Z4041 u91 91)⟩,⟨(R u18 Z985 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3542,Z4165⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3828⟩,⟨Z491,(R Z1768 u43 43),Z2872,(R Z3943 u87 87)⟩,⟨(R (R u15 Z749 15) u31 31),Z2020,(R (R Z3227 u125 125) u128 128),(R Z4062 u93 93)⟩,⟨Z1043,(R u108 Z2269 108),Z3593,Z1043⟩⟩,⟨⟨Z247,Z1404,Z2647,Z3860⟩,⟨Z571,(R u34 Z1812 34),(R (R Z2933 u59 59) u61 61),(R Z3986 u93 93)⟩,⟨(R u96 Z823 96),(R Z2059 u102 102),Z3327,Z4113⟩,⟨(R u82 Z1119 82),(R Z2327 u125 125),Z3651,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1500,Z2691,Z3886⟩,⟨(R u15 Z632 15),Z1868,Z2990,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z910 82),(R Z2115 u97 97),Z3460,Z4141⟩,⟨Z1224,Z2361,Z3741,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
