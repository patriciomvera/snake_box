import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2476105 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 1499191) (lf 127008761233574) (lf 12885540928)) (node (lf 1253401) (lf 9298023808194401697964) (lf 1693419988130267192) (lf 1253401)) (node (lf 53330676293657) (lf 7584096335) (lf 3522875) (lf 53330676293657)) (node (lf 7315234859) (lf 9150593986187843240136) (lf 105562780467216) (lf 7315234859))) (node (node (lf 112711552868493) (lf 35737953558553) (lf 1941613) (lf 15435874382)) (node (lf 120407194837147) (lf 811075) (lf 16980353213) (lf 120407194837147)) (node (lf 123705863938193) (lf 14698602707) (lf 3359063) (lf 123705863938193)) (node (lf 3288719403) (lf 68725718605901) (lf 136349643374616) (lf 3288719403))) (node (node (lf 97316510998665) (lf 106115288604825) (lf 925805) (lf 126458870415456)) (node (lf 8117414157133615939724) (lf 860233) (lf 3449251) (lf 8117414157133615939724)) (node (lf 1368103) (lf 1540279456911474710) (lf 3539297) (lf 1368103)) (node (lf 62126769446929) (lf 139103053717661) (lf 128653464518686) (lf 62126769446929))) (node (node (lf 30238650343447) (lf 68723839311931) (lf 66528306159669) (lf 138554169589866)) (node (lf 35736342749213) (lf 761933) (lf 3309861) (lf 35736342749213)) (node (lf 12416589993) (lf 53332287332377) (lf 3424633) (lf 12416589993)) (node (lf 133603213631667) (lf 133056343867619) (lf 117659958689846) (lf 133603213631667)))) (node (node (node (lf 2617434119) (lf 1396146124410372118) (lf 136904835915945) (lf 15369502784)) (node (lf 7969822190145161576596) (lf 35738222010417) (lf 16712114393) (lf 7969822190145161576596)) (node (lf 106113677910173) (lf 12396716463577138528272) (lf 3440961) (lf 106113677910173)) (node (lf 7315365933) (lf 1558296054712582170) (lf 9664593936) (lf 7315365933))) (node (node (lf 17043571204107) (lf 35737953542169) (lf 1135037413527748780) (lf 16643981390)) (node (lf 12550660251) (lf 1876169) (lf 2072801) (lf 12550660251)) (node (lf 8265006124671490523280) (lf 7852433491) (lf 3539287) (lf 8265006124671490523280)) (node (lf 96218744414351) (lf 68725987057693) (lf 105563585773596) (lf 96218744414351))) (node (node (lf 1466517) (lf 1414163272303001642) (lf 7584194609) (lf 138553498501216)) (node (lf 1288047087694594070) (lf 15638143177) (lf 3244303) (lf 1288047087694594070)) (node (lf 127005875314855) (lf 118761685926086) (lf 3244397) (lf 127005875314855)) (node (lf 97318524493969) (lf 9298154428528259072156) (lf 639011) (lf 97318524493969))) (node (node (lf 47830836371463) (lf 68723839311901) (lf 139104933028083) (lf 138555109113976)) (node (lf 53328528793625) (lf 14832738507) (lf 3244331) (lf 53328528793625)) (node (lf 15637881001) (lf 119311441764505) (lf 3187075) (lf 15637881001)) (node (lf 7852171315) (lf 893029) (lf 12214730806) (lf 7852171315)))) (node (node (node (lf 109962438246537) (lf 101167352135846) (lf 7181459531) (lf 138551351017536)) (node (lf 32437673631771) (lf 1441187618644951072) (lf 2072701) (lf 32437673631771)) (node (lf 123705863954585) (lf 12470512451469814947906) (lf 3178821) (lf 123705863954585)) (node (lf 11611234445) (lf 120960977551514) (lf 100065759117336) (lf 11611234445))) (node (node (lf 25840603750411) (lf 101717107974297) (lf 925743) (lf 14362214486)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 1843393) (lf 85837127663781805736280076)) (node (lf 434221) (lf 14564368595) (lf 3490139) (lf 434221)) (node (lf 96218677297294) (lf 139103053766869) (lf 128653330300956) (lf 96218677297294))) (node (node (lf 1466523) (lf 103366643826858) (lf 1666395641519685682) (lf 16643981413)) (node (lf 720663361889681550) (lf 99740291179273090748661770) (lf 3359007) (lf 720663361889681550)) (node (lf 3288670247) (lf 1777753) (lf 3424627) (lf 3288670247)) (node (lf 1466419) (lf 15101305049) (lf 105564793733166) (lf 1466419))) (node (node (lf 14429659287) (lf 103916399665309) (lf 139104664576181) (lf 14429659287)) (node (lf 18143888220177) (lf 14832738445) (lf 3408183) (lf 18143888220177)) (node (lf 102816082665643) (lf 136903762043081) (lf 3416479) (lf 102816082665643)) (node (lf 12416622771) (lf 1941733) (lf 105565599039546) (lf 12416622771)))) (node (node (node (lf 2885902347) (lf 1515577) (lf 129758144512202) (lf 14630469710)) (node (lf 50029859659787) (lf 12953526433) (lf 1711436585126035516) (lf 50029859659787)) (node (lf 88521223381137) (lf 133605361361107) (lf 3342667) (lf 88521223381137)) (node (lf 12684992653) (lf 53332555817037) (lf 119856968712216) (lf 12684992653))) (node (node (lf 81605370723237347941498886) (lf 101717107875993) (lf 843855) (lf 14630649946)) (node (lf 121508719730829) (lf 1646665) (lf 3227907) (lf 121508719730829)) (node (lf 1876137) (lf 16443449557) (lf 3408225) (lf 1876137)) (node (lf 62126769446959) (lf 139103053766813) (lf 105563719991326) (lf 62126769446959))) (node (node (lf 10537345173) (lf 1548349) (lf 134156727763122) (lf 128658296356966)) (node (lf 87421510402190) (lf 1679437) (lf 3522847) (lf 87421510402190)) (node (lf 11879653543) (lf 53332287348761) (lf 3342709) (lf 11879653543)) (node (lf 12550840499) (lf 1859683) (lf 11677859886) (lf 12550840499))) (node (node (lf 12282224791) (lf 139100906021021) (lf 9298262528114529304756) (lf 12282224791)) (node (lf 53328528777233) (lf 5302214727) (lf 3359035) (lf 53328528777233)) (node (lf 102266259734699) (lf 136903762026649) (lf 85771570872336) (lf 102266259734699)) (node (lf 16443187381) (lf 127008828350631) (lf 123157785346106) (lf 16443187381))))) (node (node (node (node (lf 1543626759) (lf 1396146674501828646) (lf 1908841) (lf 117660629778496)) (node (lf 119309428007049) (lf 9298010295745849426076) (lf 1693419988130136120) (lf 119309428007049)) (node (lf 53330676293649) (lf 6510206993) (lf 3350935) (lf 53330676293649)) (node (lf 4094042157) (lf 9150593986187708924056) (lf 9664315408) (lf 4094042157))) (node (node (lf 112711552966797) (lf 66524816023607) (lf 110016382146554406048989228) (lf 15704342606)) (node (lf 12550643867) (lf 11953940565911115726914) (lf 139104664395965) (lf 12550643867)) (node (lf 123708011454621) (lf 16309215443) (lf 3408215) (lf 123708011454621)) (node (lf 26941189316623) (lf 68725718605853) (lf 86871887822876) (lf 26941189316623))) (node (node (lf 792721505079361672) (lf 136902151184537) (lf 925801) (lf 128657893703776)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 3514795) (lf 8117414155484147122316)) (node (lf 88859811084653856798556166) (lf 1540279456911376406) (lf 3162467) (lf 88859811084653856798556166)) (node (lf 91882494582086001678942224) (lf 139103053652125) (lf 10604118046) (lf 91882494582086001678942224))) (node (node (lf 47830836387863) (lf 68723570860077) (lf 112434528969722038816768052) (lf 16241279088)) (node (lf 53328528793629) (lf 893005) (lf 3326245) (lf 53328528793629)) (node (lf 11879653513) (lf 53332287234073) (lf 3449251) (lf 11879653513)) (node (lf 16308953267) (lf 133056612303075) (lf 119858981978166) (lf 16308953267)))) (node (node (node (lf 4765048839) (lf 101717107957927) (lf 1117020815994978472) (lf 128655746220096)) (node (lf 7969822186296669536392) (lf 1441187618913452080) (lf 16712016057) (lf 7969822186296669536392)) (node (lf 123705863954589) (lf 1728595) (lf 3506497) (lf 123705863954589)) (node (lf 7315234829) (lf 1558295504352788506) (lf 85772107743256) (lf 7315234829))) (node (node (lf 17043571204103) (lf 35737953443865) (lf 925803) (lf 16912449614)) (node (lf 14698143899) (lf 1745101) (lf 2072769) (lf 14698143899)) (node (lf 319523) (lf 7852466261) (lf 3359067) (lf 319523)) (node (lf 96768768688294) (lf 123709890977997) (lf 10469621788) (lf 96768768688294))) (node (node (lf 1269911) (lf 1414163272303001626) (lf 1990771) (lf 917605)) (node (lf 1288047087694594062) (lf 14564270217) (lf 3391773) (lf 1288047087694594062)) (node (lf 127005875364007) (lf 118761685926038) (lf 3309933) (lf 127005875364007)) (node (lf 106114751783057) (lf 9298167940976408625308) (lf 917539) (lf 106114751783057))) (node (node (lf 47832447049751) (lf 106115557187765) (lf 136905641320661) (lf 47832447049751)) (node (lf 35736342749201) (lf 15906480331) (lf 3326251) (lf 35736342749201)) (node (lf 15637749897) (lf 123709622509769) (lf 3219847) (lf 15637749897)) (node (lf 3825639445) (lf 958565) (lf 133053121708086) (lf 3825639445)))) (node (node (node (lf 1006739467) (lf 101167352135830) (lf 7181262891) (lf 639043)) (node (lf 50029859676187) (lf 11806208974138999439392) (lf 1711436585663037532) (lf 50029859676187)) (node (lf 106113677910161) (lf 120410953392339) (lf 3227973) (lf 106113677910161)) (node (lf 15906218155) (lf 120410617757850) (lf 105563317338136) (lf 15906218155))) (node (node (lf 43432789794827) (lf 136901614297269) (lf 876647) (lf 136353804124246)) (node (lf 121508719730843) (lf 127008023060679) (lf 138555109933248) (lf 121508719730843)) (node (lf 10773348927599370633250) (lf 14832804051) (lf 3539291) (lf 10773348927599370633250)) (node (lf 1450033) (lf 121510733455517) (lf 10469900316) (lf 1450033))) (node (node (lf 1728667) (lf 103366643826842) (lf 1666395090623021106) (lf 16644874360)) (node (lf 87971601793174) (lf 129207314784459) (lf 3408159) (lf 87971601793174)) (node (lf 3825541159) (lf 53332287348821) (lf 3506547) (lf 3825541159)) (node (lf 63225878470707) (lf 15101304993) (lf 11677581358) (lf 63225878470707))) (node (node (lf 100615985504407) (lf 139100906021045) (lf 134706483601589) (lf 100615985504407)) (node (lf 35736342732825) (lf 647243) (lf 3424567) (lf 35736342732825)) (node (lf 129204361732267) (lf 119311441666201) (lf 3539325) (lf 129204361732267)) (node (lf 12685058227) (lf 2007269) (lf 12482887738) (lf 12685058227)))) (node (node (node (lf 5033517067) (lf 35737953558581) (lf 129758144512170) (lf 15033172046)) (node (lf 50031738740763) (lf 869298094524989600) (lf 16980549853) (lf 50031738740763)) (node (lf 106113677893785) (lf 14698586323) (lf 3244369) (lf 106113677893785)) (node (lf 15906349229) (lf 68725987057755) (lf 123155503644696) (lf 15906349229))) (node (node (lf 96217938927759) (lf 136901614297257) (lf 843823) (lf 136354072559706)) (node (lf 6936696433977169445004) (lf 598087) (lf 3293443) (lf 6936696433977169445004)) (node (lf 1482925) (lf 16443482325) (lf 3440993) (lf 1482925)) (node (lf 62125695688721) (lf 123709890928797) (lf 10603839518) (lf 62125695688721))) (node (node (lf 99516339658901) (lf 35738222026805) (lf 133605831098546) (lf 15435956326)) (node (lf 1318945) (lf 630859) (lf 3178789) (lf 1318945)) (node (lf 12416524455) (lf 66526426882121) (lf 3252619) (lf 12416524455)) (node (lf 133603213615283) (lf 106993846205060452603936802) (lf 102266795671606) (lf 133603213615283))) (node (node (lf 14429708439) (lf 106115557138589) (lf 9298276040562678857908) (lf 14429708439)) (node (lf 53330676293661) (lf 5302214671) (lf 3391803) (lf 53330676293661)) (node (lf 128655344107691) (lf 123709622395033) (lf 86871082516496) (lf 128655344107691)) (node (lf 16443220149) (lf 127558852821190) (lf 12483166266) (lf 16443220149))))) (node (node (node (node (lf 2617368583) (lf 1396146674501828630) (lf 108807456308923179341512744) (lf 119859653066816)) (node (lf 6789122479188201341064) (lf 9298023808193998979228) (lf 1693419987324829752) (lf 6789122479188201341064)) (node (lf 88521357631641) (lf 7583948817) (lf 3375425) (lf 88521357631641)) (node (lf 3288702989) (lf 1558296054712647754) (lf 123154966773776) (lf 3288702989))) (node (node (lf 112161729937549) (lf 66524279136297) (lf 139104127639757) (lf 917582)) (node (lf 14698127515) (lf 1679561) (lf 1139544861982818492) (lf 14698127515)) (node (lf 106113677861009) (lf 16309248211) (lf 3424599) (lf 106113677861009)) (node (lf 3288719375) (lf 68725987057749) (lf 100066027552796) (lf 3288719375))) (node (node (lf 1237141) (lf 9150449853405433594024) (lf 925745) (lf 15033303136)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 3547567) (lf 8117414157133615890572)) (node (lf 100617059377319) (lf 1540278906820018198) (lf 3342691) (lf 100617059377319)) (node (lf 97318524526737) (lf 9298167940976811344076) (lf 136350046027806) (lf 97318524526737))) (node (node (lf 47832447000599) (lf 68723570860061) (lf 112434676543674628493180980) (lf 16643981424)) (node (lf 18144022437905) (lf 630797) (lf 3162407) (lf 18144022437905)) (node (lf 15637815465) (lf 66526963769369) (lf 3506553) (lf 15637815465)) (node (lf 16308986035) (lf 827491) (lf 123157516910646) (lf 16308986035)))) (node (node (node (lf 92919001391241) (lf 101717107957911) (lf 1925227) (lf 12885819456)) (node (lf 7969822190145161560200) (lf 1441187618913452064) (lf 16711884985) (lf 7969822190145161560200)) (node (lf 88521357598865) (lf 63227757764691) (lf 3522881) (lf 88521357598865)) (node (lf 11879686315) (lf 120960977617098) (lf 86871619387416) (lf 11879686315))) (node (node (lf 25840603766799) (lf 66524816023577) (lf 925799) (lf 123159664394326)) (node (lf 14698373275) (lf 125358554317000) (lf 2040033) (lf 14698373275)) (node (lf 352291) (lf 5973385237) (lf 3391835) (lf 352291)) (node (lf 96768768688270) (lf 139103322218715) (lf 119857237147676) (lf 96768768688270))) (node (node (lf 1466519) (lf 1414163272302936090) (lf 1666395641519816786) (lf 1876080)) (node (lf 1288047087694561294) (lf 1663051) (lf 3490077) (lf 1288047087694561294)) (node (lf 100067236446375) (lf 118761685827734) (lf 3359091) (lf 100067236446375)) (node (lf 106114751766673) (lf 1843297) (lf 16912449571) (lf 106114751766673))) (node (node (lf 10671562903) (lf 106115557187757) (lf 136905641320629) (lf 10671562903)) (node (lf 53328528793617) (lf 13758980237) (lf 3211569) (lf 53328528793617)) (node (lf 1400875) (lf 136904298930391) (lf 3375485) (lf 1400875)) (node (lf 7852204085) (lf 1876195) (lf 136351656640566) (lf 7852204085)))) (node (node (node (lf 1812062219) (lf 101167352037526) (lf 130307900137643) (lf 917571)) (node (lf 50031738724379) (lf 12953559225) (lf 1711436585663037500) (lf 50031738724379)) (node (lf 123705863954577) (lf 133605092925651) (lf 3293509) (lf 123705863954577)) (node (lf 12685025453) (lf 1810525) (lf 10201186328) (lf 12685025453))) (node (node (lf 25840603750407) (lf 106115288719529) (lf 876623) (lf 123159932829786)) (node (lf 121508719763613) (lf 14362935495) (lf 3162371) (lf 121508719763613)) (node (lf 1417385) (lf 16443416787) (lf 3318163) (lf 1417385)) (node (lf 35737416622125) (lf 139103053766861) (lf 138548935098396) (lf 35737416622125))) (node (node (lf 1728691) (lf 103366643761306) (lf 134156727894226) (lf 16912449637)) (node (lf 87971601793166) (lf 14631403723) (lf 3440927) (lf 87971601793166)) (node (lf 3825606697) (lf 53332287348809) (lf 3539315) (lf 3825606697)) (node (lf 102816619602099) (lf 15101272225) (lf 126455514972206) (lf 102816619602099))) (node (node (lf 118208171548823) (lf 103916399599773) (lf 9298276040563618513108) (lf 118208171548823)) (node (lf 53328528777241) (lf 647239) (lf 3506487) (lf 53328528777241)) (node (lf 129205167038635) (lf 136903762043033) (lf 3383707) (lf 129205167038635)) (node (lf 16443154611) (lf 1892455) (lf 117660227125306) (lf 16443154611)))) (node (node (node (lf 95118293082253) (lf 66524279136309) (lf 129758144315562) (lf 827470)) (node (lf 10671595675) (lf 614467) (lf 16980549821) (lf 10671595675)) (node (lf 123705863938201) (lf 16309199059) (lf 3162451) (lf 123705863938201)) (node (lf 8707709976289488486540) (lf 53332555816989) (lf 15369175064) (lf 8707709976289488486540))) (node (node (lf 10604380303) (lf 136901614297241) (lf 647215) (lf 138553095848026)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 3326211) (lf 8117288054694580748428)) (node (lf 1876149) (lf 1761367) (lf 3490145) (lf 1876149)) (node (lf 62126769446957) (lf 123709890863261) (lf 119857371365406) (lf 62126769446957))) (node (node (lf 1237015) (lf 35738222026797) (lf 2007157) (lf 15704391786)) (node (lf 18144022470681) (lf 6241755211) (lf 3195173) (lf 18144022470681)) (node (lf 11342766217) (lf 66526426882073) (lf 3375481) (lf 11342766217)) (node (lf 16308936883) (lf 133606435250403) (lf 105565330604086) (lf 16308936883))) (node (node (lf 14429905047) (lf 106115557073053) (lf 2039929) (lf 14429905047)) (node (lf 35736342700049) (lf 6510207053) (lf 3440955) (lf 35736342700049)) (node (lf 3288703019) (lf 136904298930329) (lf 95667175669776) (lf 3288703019)) (node (lf 16443154581) (lf 127558852821158) (lf 136351925076026) (lf 16443154581))))) (node (node (node (node (lf 4764852231) (lf 1396146674501730326) (lf 136904835915977) (lf 123158187999296)) (node (lf 7969714099905612644488) (lf 1581121) (lf 16712114409) (lf 7969714099905612644488)) (node (lf 88521357631633) (lf 7584096273) (lf 3408193) (lf 88521357631633)) (node (lf 7315267629) (lf 1558296054712647706) (lf 15369109520) (lf 7315267629))) (node (node (lf 1171471) (lf 66524279136281) (lf 139104127639725) (lf 16241279054)) (node (lf 120409073885339) (lf 1745097) (lf 2072825) (lf 120409073885339)) (node (lf 123705863905425) (lf 1744981) (lf 3490135) (lf 123705863905425)) (node (lf 3154468879) (lf 68725987057741) (lf 102265050841116) (lf 3154468879))) (node (node (lf 1269909) (lf 9150449853405299277976) (lf 62129722695729) (lf 136354475212896)) (node (lf 1302559) (lf 13490512009) (lf 3383707) (lf 1302559)) (node (lf 127005338443943) (lf 118211661586583) (lf 3211625) (lf 127005338443943)) (node (lf 106114751783081) (lf 8265136760400524181660) (lf 138549069316126) (lf 106114751783081))) (node (node (lf 30238650327047) (lf 68723839311925) (lf 112434676557187076642734132) (lf 16912449648)) (node (lf 35736342749209) (lf 7315496973) (lf 3309863) (lf 35736342749209)) (node (lf 12416524425) (lf 123709622509781) (lf 3539321) (lf 12416524425)) (node (lf 1089973376620331187) (lf 860261) (lf 15369420854) (lf 1089973376620331187)))) (node (node (node (lf 110511187435657) (lf 101717107859607) (lf 7315742795) (lf 136352327729216)) (node (lf 1269787) (lf 1441187618913386528) (lf 1121530463204868280) (lf 1269787)) (node (lf 106113677910169) (lf 63228026216531) (lf 3547567) (lf 106113677910169)) (node (lf 12684992683) (lf 120960977617050) (lf 95667712540696) (lf 12684992683))) (node (node (lf 43432789811215) (lf 106115288719541) (lf 925775) (lf 15369683030)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 2040001) (lf 85837127663781805736280084)) (node (lf 811043) (lf 7852433429) (lf 3440987) (lf 811043)) (node (lf 96768768655502) (lf 123709890977949) (lf 123155772080156) (lf 96768768655502))) (node (node (lf 1728663) (lf 1414162721943142426) (lf 1666395641519816754) (lf 16242221170)) (node (lf 1288046537603203086) (lf 58829979639883) (lf 3522845) (lf 1288046537603203086)) (node (lf 126455515512999) (lf 118211594469526) (lf 3391859) (lf 126455515512999)) (node (lf 106114751733905) (lf 1585320401323098144) (lf 100067235512366) (lf 106114751733905))) (node (node (lf 12282175639) (lf 106115557187741) (lf 139104664576213) (lf 12282175639)) (node (lf 53330676293663) (lf 15906611405) (lf 3359031) (lf 53330676293663)) (node (lf 90068884478223274941366282) (lf 123709622509721) (lf 3391869) (lf 90068884478223274941366282)) (node (lf 7852236853) (lf 1908965) (lf 138550679928886) (lf 7852236853)))) (node (node (node (lf 5033287691) (lf 100617260679318) (lf 129207851638955) (lf 14362001486)) (node (lf 32437673615371) (lf 12953526449) (lf 1711436585662906428) (lf 32437673615371)) (node (lf 123708011454623) (lf 14430150867) (lf 3342661) (lf 123708011454623)) (node (lf 11879686285) (lf 53332555817045) (lf 117657945423896) (lf 11879686285))) (node (node (lf 43433863667727) (lf 106115288719513) (lf 876591) (lf 128657491050586)) (node (lf 121506572181645) (lf 15436677319) (lf 3187075) (lf 121506572181645)) (node (lf 1482921) (lf 14832836821) (lf 3375457) (lf 1482921)) (node (lf 35737416622097) (lf 121510733389981) (lf 100066161770526) (lf 35737416622097))) (node (node (lf 945853788618670228) (lf 102816283967642) (lf 134156727894194) (lf 16913309820)) (node (lf 87971601760398) (lf 15705145547) (lf 3490079) (lf 87971601760398)) (node (lf 7046832169) (lf 66526963769431) (lf 3309941) (lf 7046832169)) (node (lf 12282405043) (lf 123709823844512) (lf 128654538260526) (lf 12282405043))) (node (node (lf 118209782161559) (lf 139100906021037) (lf 9150688575524852891828) (lf 118209782161559)) (node (lf 35736342732817) (lf 647183) (lf 3522871) (lf 35736342732817)) (node (lf 129205167055019) (lf 123709622493337) (lf 83572547584016) (lf 129205167055019)) (node (lf 12685090997) (lf 128108608643239) (lf 119859250413626) (lf 12685090997)))) (node (node (node (lf 112710479126669) (lf 35737953558569) (lf 129207784521898) (lf 1876046)) (node (lf 102815008792731) (lf 680003) (lf 16980484317) (lf 102815008792731)) (node (lf 106113677893777) (lf 133605361377491) (lf 3342675) (lf 106113677893777)) (node (lf 1433647) (lf 68725718605909) (lf 10201464856) (lf 1433647))) (node (node (lf 11678122127) (lf 106115288703129) (lf 7584194665) (lf 15369764960)) (node (lf 8117414157133615939732) (lf 729161) (lf 3350935) (lf 8117414157133615939732)) (node (lf 125356406571176) (lf 1540279456911474758) (lf 3514795) (lf 125356406571176)) (node (lf 62126769446953) (lf 139103322218653) (lf 123155906297886) (lf 62126769446953))) (node (node (lf 17044108140551) (lf 35738222026781) (lf 68727597867123) (lf 136355146301546)) (node (lf 18144022470673) (lf 7315497035) (lf 3227941) (lf 18144022470673)) (node (lf 15637749927) (lf 66526963769429) (lf 3408249) (lf 15637749927)) (node (lf 12550856883) (lf 128658297356515) (lf 12214452278) (lf 12550856883))) (node (node (lf 118209782210711) (lf 139101174472861) (lf 1693419988130267224) (lf 118209782210711)) (node (lf 53328528744465) (lf 6510207049) (lf 3506491) (lf 53328528744465)) (node (lf 4094009387) (lf 136903761928345) (lf 100065222246416) (lf 4094009387)) (node (lf 9002857885867424759956) (lf 127558852591782) (lf 138550948364346) (lf 9002857885867424759956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1742335c31f0691 0x16020ddc1bb0382 0x6ee0dd857d0372 0x199432383010c51) (w 0x10b421786208afb 0x196c21885d48ba3 0x10b421d85d88bab 0x15d4268443b8baa)) (q (w 0x324336c5050bab 0x19c6038834a8cdf 0x199432283650b3d 0x19d604d80c88ce7) (w 0x143233bc04b04a5 0x130c285450d898a 0x158233cc4d70522 0x19f6284867b8ac6))) (q (q (w 0x190233fc3dd07f5 0xdcc1564641885a 0x14ee2b1853a8d03 0x13422d45618ac2) (w 0x1a162ea85368d07 0x138227cc57509f1 0x138609985150a6a 0x84a320c6410c89)) (q (w 0x78c10946878432 0x27406a468980de 0x136626284d88d17 0x16ca346c1770361) (w 0x16ca347c639073a 0x12c06a469184be 0x10cc32d469381ae 0x2ac1c746958856)))) (q (q (q (w 0x1a6604d80ca8d2f 0x1a6e07780eb0b09 0x36234ec11501ad 0x88c101407f80fe) (w 0x1a860fc847a8d3f 0x1a8e07480610199 0x35a352c4f90a09 0x52c1fe46a7822e)) (q (w 0x11a623484588d53 0x14e62b785710a71 0x15b2355c07501ad 0x14fc29e46ad898e) (w 0x13ca357c50b0a7b 0x1ab426844c18982 0x15bc2b8850689a3 0x14aa356c28f09e7))) (q (q (w 0x1ace29b86b18aea 0x13ea35ac4c309fd 0x1ade26984fb8ae2 0x15b235ac6b50a61) (w 0xda434046b98d62 0x13be2ba84ee8d03 0x141235dc67d0905 0x74412546bd89de)) (q (w 0x1b0626184f48d7f 0x1492361c4d7040e 0x1b1e26a86c58ac6 0x15d429046c98686) (w 0x1352365c55d0a43 0x1b0410446cd8982 0x52c10b46cf89ae 0x1b4e1da82ac8da3))))) (q (q (q (q (w 0x2322b7c5710add 0x130c26b46d58486 0x135e25485ee8987 0xa8a317c62f027d) (w 0x10bc2dd46d78a22 0x10bc30046d98b86 0x12fc27146db8c1a 0x7ac27044bf8266)) (q (w 0x1b406941eb8546 0x115a271c0a909c3 0x1abc14746dd87e6 0x1b860bb841c8dbf) (w 0x14b2371c3dd0835 0x52c1ff46e58ae2 0x1ba60a581b08dcf 0x1bae130825f0b69))) (q (q (w 0x1152376c6790199 0xd2a377c3ed07e6 0x197218bc369062e 0x1762219c433085a) (w 0x175a21bc65d086e 0x10de21b84310856 0x16bc32483a30c69 0x15462b185508baf)) (q (w 0x15d42a6456389fa 0x15d608280d28a9b 0x1bc624b84f30519 0x7dc12946f384d2) (w 0x15bc2af46f583e2 0xa34352824a8abf 0x1be62b484b48def 0x153a37dc45f0b89)))) (q (q (q (w 0xb2c008454f8ae2 0x1bee37d85c68dfb 0x12d625b84b50001 0x5ea25bc45f08a1) (w 0x88c2d0417b831a 0x1a9412646ff8442 0x131626285008e03 0x15b21f0c3ed07c1)) (q (w 0xc1c2c1450189f2 0x1c1618386248e07 0x16e2383c1770359 0xec436947098446) (w 0x186c38186248763 0x1c2e02780d28da7 0x6b2386c0ad071d 0x6b2387c18f032a))) (q (q (w 0x74c125471182b2 0x14442b4851c8e27 0x1c5608b80d28a3b 0x162238bc45f0c55) (w 0x6ee0dd85d9036e 0x34a38cc2270c1d 0x56c109471b87aa 0xeac1c8414f829e)) (q (w 0x1c7e1d582ac8e3b 0x16a2390c3ab0719 0xcdc156472384ca 0x1c9e161834a8e4b) (w 0x1ca619c82cb0559 0xd9e1b3836b0559 0xab2395c135048d 0xd74241472d8666)))))) (q (q (q (q (q (w 0x1cc60a683fc8e5f 0x12620a7c14f042d 0x1442263c4c70ada 0x144615180010df2) (w 0x1a9a37cc1e1042d 0x95a353c0d50096 0xfb41ef473383c2 0x1cd616182b487bf)) (q (w 0xd2a36fc6df079d 0xb4c1c84737863e 0xcec22a43b5876a 0xc6618c838f0e73) (w 0xd3a271c11109c5 0x1a141e747278e4e 0xe3a39dc0c90d0b 0x32239ec39305d2))) (q (q (w 0x78422d473f80c6 0x1d0e1fc83e08e83 0x134a3a2c1d70425 0xdb41a547478ae2) (w 0x81436680cc86db 0x1d2e134828c8e93 0x14aa35dc6bb0519 0x95a263c385098e)) (q (w 0x1d1c296452b882e 0xdec1bb82ac8a5b 0xb3c049838886ef 0xdee04880c8859f) (w 0x1d1e32484a70c8d 0x1cfc03183590d91 0xab418982d48e9b 0x1d3e1cd83888627)))) (q (q (q (w 0xf3a388c7110361 0x1462359c3870d66 0x416884bd0a06 0x1d4e21284188ea3) (w 0x3523aac10d01ad 0x43406847578142 0x1b0636085268eb3 0xf3a3adc6cd0409)) (q (w 0x332292c5250a76 0x32229dc3410d8e 0xa8a364c06b0d92 0x13cc24c45178a2e) (w 0x149e29f85268ebb 0xf5a27bc50f09ed 0x9941254127824e 0x1d8615b83488ebf))) (q (q (w 0x131a3b1c06b0191 0x14d42ab44c7859a 0x119615184650a2a 0xa8a3b2c05508ad) (w 0xad41fd45138a26 0x1c8616987208ecf 0x11ea28ac5150545 0x7d622a845b03ea)) (q (w 0x14c2151c51d0545 0x1ac102451d8a7e 0x1da616a84188a63 0x125a3b5c67d0519) (w 0x8b435d476d8a02 0x11d61f984748edf 0x11e223bc3f308ed 0xfcc350447987e6))))) (q (q (q (q (w 0x11ee1f9847a8d43 0x10a2205c3ef0815 0xa1c0dd442987e2 0xfce1f987288377) (w 0x10120b7c12d02dd 0xa74168440587ce 0x119e1f5846685a3 0x108a231c3eb08c5)) (q (w 0xa7c188442387d2 0x4ae09581428623 0xc5a097c12f07b5 0xa743a8414380e2) (w 0xc5e25d8000853b 0x21edc4bd0001 0x136c09940018972 0x12ee26e81328973))) (q (q (w 0x132a099c4df0265 0x14fc26644bd8ae2 0x133628784ce8997 0x1392267c5690a85) (w 0x15ac25d44db8ad2 0x62ad80008977 0x144a099c55b0265 0x14d418b44dd8ab6)) (q (w 0x137e29a8514862f 0xf6a272c50309d5 0xa8409743db8a06 0xfb41f1412f87ca) (w 0xf8e074874c8543 0xa321f2c0950ebd 0x14b406544eb84be 0x120c36583408a07)))) (q (q (q (w 0x144e04987628a1f 0x116a28ac3330e71 0xe2a19ac457066a 0xe8c167452d8a5a) (w 0xa4433e8484859f 0x14fe18584588a6b 0xe1a2a1c1d10d0d 0x194287455b8d72)) (q (w 0x2542ad84968a1f 0x19b4146455b84ca 0x9a435684968ad3 0x15ae07b845f0746) (w 0x107c2b8c1930851 0x143e113850e8cfb 0x62421184df0a95 0x12ec2a384048313))) (q (q (w 0x151e21785d8880b 0x156a2ecc2df0539 0xe8c1c3455b8746 0x154429746878126) (w 0x1ca607d86de8d5b 0xcfa151c2a30621 0x1ce629786c505ea 0xc3c39c82f30709)) (q (w 0x1d3603a834a8e73 0xf061e083c30559 0x1d461a6804f0691 0xfea2a4c5490845) (w 0xf740fa475f8566 0x1dce1ee84188ee3 0x11be237831508a9 0x115a3bac2b307fd))))))) (q (q (q (q (q (q (w 0x139c095477788e2 0x100416283fc89cf 0x1ca612f87288ef3 0xf743b982e90ed1) (w 0x1df60f282568ef7 0xe4202bc05900ad 0xb4c390877f80a6 0x14410943ab8756)) (q (w 0x9b40ba82548e43 0x1d4615987508f03 0xab23c1c1e10421 0x15c21d9c3b70766) (w 0x106620c841f05de 0x13a609984e902dd 0xab22b8c4070ebd 0xe321bcc37f06f2))) (q (q (w 0x984146438d8efe 0x1dfe052838e8ebf 0x1d4a3c2c261051d 0x14412a475385a6) (w 0x77c10b478784a2 0x7ee0fd84788f13 0x3223c5c32508b5 0x784129478d80c2)) (q (w 0x1d963b284548f1f 0x13b22b8c3dd0ae1 0x2ea0e1c1c30976 0x151c2e944bb803a) (w 0x151e1d9839089db 0x125a29cc539092d 0x15841e745d388be 0x1e4615383c68ac3)))) (q (q (q (w 0x110c249855f08fd 0x3322afc45f0882 0x155c231479380d6 0xcae0f7832b09be) (w 0x1e56191807d0695 0x124a235c46b08a9 0xe02195c4990656 0x1cb21c0c2a50556)) (q (w 0xc6c1c7472d85d2 0x1dfe185877e8f2f 0xcfa3ccc30f0681 0x12405f433f861e) (w 0x117c35d479b84a6 0x28c0f282528f3b 0x1e8603c80d28f3f 0x8423d1c6b50499))) (q (q (w 0x140c16747a583a2 0x1e9e1768024859f 0x15fa3d4c095070d 0xc042ef47ab860e) (w 0xb9419681ea8f5b 0x2c40578155030a 0x7ae18285e8830b 0xd32196c09d09c1)) (q (w 0xc1c2f447af86de 0x17ae22c85ea8f63 0x10c42f447b388ba 0x15fc0f585de8f6b) (w 0x7ae3da85cf0076 0x1bc23dac22d0bd9 0x5dc12b47b38f66 0x1ee61ee841e8f6f))))) (q (q (q (q (w 0x17923ddc1cb035d 0x135e1ce83a309ae 0x173c126816d0359 0x23c26285e90372) (w 0x16942ed825f0366 0x35c08985dd020e 0x173e2bf81eb0096 0x17bc22483a90931)) (q (w 0x1a742f284a70bd2 0x41c2d285db04be 0x12c06b81130bba 0x173c2b9857f03d6) (w 0x11241b285ec8893 0x2a42e78541079e 0x36c05585e309ae 0x4342c8869d0bca))) (q (q (w 0x12c06b81070b4a 0x1782224c57f03d6 0x1ca41a883590696 0x14c2f185db09ae) (w 0x1a742f280ab0152 0x4342c881130bba 0x12c06b81070b4a 0x1126224857f03d6)) (q (w 0x11222e7c7ad0bd1 0x1d743c247298f62 0x15ac11687b28ebb 0x14402981110b22) (w 0x169426b82690d26 0x12b42f681eb013a 0x17a40e084a90bde 0x179425885dd0892)))) (q (q (q (w 0x135e05585e30e52 0x3e42ee84b10bc9 0x135c04e85a501ee 0x117c2f544498892) (w 0x1eac2f444d788ba 0x35425881130bca 0x120a2b5c1eb0892 0xd74027804d09ae)) (q (w 0x142433d80d90bc2 0x12b42f6822d0526 0x17a40e081110b22 0x9a406d81150afe) (w 0x15ac2ee84a90bde 0x112406a810b0b4a 0x112406c807b03d6 0x173c2f241c183d6))) (q (q (w 0x125a0e0c1c103d7 0x7b6133828d03da 0x99e13087010f09 0xa4e1de83bb0559) (w 0xeee12d82290519 0x112612a81f304ad 0x17a226bc5e7027d 0xe743594509885e)) (q (w 0xce419884548ad7 0x142628485de8663 0xcc22bfc17704a9 0x112c3a145a587ba) (w 0x179e19b871e8bc3 0x5ee0d7817b0361 0xff229cc45f0a71 0x9843ce45eb828e)))))) (q (q (q (q (q (w 0x27c08580d48bdb 0x106c17582d48e03 0x11c062471f883e 0xf7433e40c18182) (w 0x51c0d5467d8ee6 0x2fc0cc80248e53 0x3e42d14743817a 0x1eb61d8838e8f57)) (q (w 0x1ec61568337071d 0xa123d9c45d091d 0x1efe0ca87bd83e6 0xd3c1a582c3056d) (w 0x1f0e18285848f83 0x1ec23e2c31f08b5 0x52c10a47b18e7a 0x10040af814c8f8f))) (q (q (w 0x4042cc414d87f6 0x166603d80d287f7 0xab23e4c2c907fd 0x74c22847cb8566) (w 0xb34210841c88a3 0x1f360e98202859b 0xb1616482c50699 0x1f3e28284ef0405)) (q (w 0x1ec20fdc4a303f5 0x128e1a7834b0566 0x8423d8c2b30699 0x1f4e10a87d1809a) (w 0x107a3eac04f08b1 0x180220fc41b05d6 0x1f6630387d78602 0xd023edc3010c0d)))) (q (q (q (w 0x1f64306434180d6 0x16e407685808fb3 0xc042df47dd8c0e 0xb4c38e47df8b76) (w 0x170c04885b28e3b 0x1f7c2e147e18bf6 0x1f8e03587488fbf 0x1f962e183010b75)) (q (w 0x154a270c0ab09c1 0x5c43c347e78a7a 0x1fae304813e8fd3 0x1a8622b83350d41) (w 0x3623f6c3030c0d 0x120a3f7c06d0152 0x1de415a45618ac2 0x85c02887a08fe3))) (q (q (w 0x1fd61ee84008fe7 0x9423fbc3dd07f9 0x56c0d547f983ee 0x9dc3c347fb82c2) (w 0x6c40b9817a8ffb 0x109e213841a82f7 0x1c3c12a47ff82e6 0x7c43fc470f82e2)) (q (w 0x1c1618187048ff3 0x16d61cd839d0b69 0x18e2010c0210085 0x1662400c6190602) (w 0x2a42cc4803813a 0x1f5e3eb860c8b33 0xb5a402c3010b11 0x18f216bc3930e7a))))) (q (q (q (q (w 0x16b62da85ad0752 0x1e622dac7170c4d 0x5dc38f45258a4a 0x14fe22e853e8c7b) (w 0x186c38bc7c30c89 0x1f0e18186448e3f 0x1c1638288050b05 0x16b42eb471f8e3e)) (q (w 0x175e00780868b5b 0x19fa053c0a7071d 0xff2164c2c90586 0x10c42e144098812) (w 0x5cc2058730900b 0xd742874807826a 0x85624582148a1f 0x20261ab835d0b35))) (q (q (w 0x20242d083590c8d 0x18b41b285968b43 0x1fce03c87f28b2f 0x16862d085970c65) (w 0x18ce2ca83590c2d 0x16b206ec0dd0f19 0x14623c6c395071e 0x40c2df44e589ca)) (q (w 0x179a28cc69b0af6 0xcec0fd436b86d6 0x146628c87dc83f7 0x7d22cbc8090b2d) (w 0xa7c15141f58dde 0x42648038853f 0xcd423d84568003 0x8d4117813e8073)))) (q (q (q (w 0x132604e87a08547 0x179e03c81e3042d 0x102a34dc0f50b51 0x1e82377c3fd0ef2) (w 0x34a390c0790e42 0x5e420d407380e6 0x1a7601d869c82f3 0x10a23bcc2650ba5)) (q (w 0x4fa3eec41b083e 0x1fc420048098ca6 0x18d43cc862c8803 0x1fc608587ec8c5b) (w 0x125a405c4b10c89 0xd9a35cc6870d72 0xfb41514367877a 0x193c22f86568547))) (q (q (w 0x4fa327c13f0ca6 0x75409f465387da 0x199c22f866283ab 0x17e02f83da8caf) (w 0x95c12a827503a9 0x203e0258256901b 0xd2c1a782c30e49 0x204e1ae87989023)) (q (w 0x84240ac07d0425 0x14fc24b48178296 0x14e41e7453f870e 0x20660e387288a73) (w 0x74c102481b82ee 0x1fe43fd8652903b 0x207e21785948ff3 0x4fa410c61f027d)))))))) (q (q (q (q (q (q (q (w 0x20441c7463f8c7e 0x81a18fc31f0e7a 0x24406e482380d6 0x209603586ce81bb) (w 0x1dda413c04d0695 0x5d4213482983b6 0x6e60dc828e884f 0x20ae11080e70519)) (q (w 0x20b60f187d50425 0x11d23eac04d0fa9 0x7c1e244758672 0x1bb2417c0bf0176) (w 0x11420dbc1b7005a 0xe8c35c4451861e 0x78422c46b984d2 0x20ce02a88269063))) (q (q (w 0xe22395c13b0e55 0x152c21147a38f46 0x1a4e01d8692906b 0x106c3ee819b0f0d) (w 0xe9428b419b82ee 0x52c3e943a5874e 0x18c42178616874f 0x20de3e887c68fbb)) (q (w 0x94a41cc39507ad 0x5a441b483b83b2 0x1aa6354814b0dde 0x12fa004c0090255) (w 0x1f42095c225043a 0x8560a582150916 0x35210ec2590f0d 0x1f9c22742258076)))) (q (q (q (w 0x52c10c87a48917 0xf740a38408897f 0x4ce09985488813 0x14fe2b786e50a7d) (w 0x12d22a4c027035d 0xafc288406780ce 0xb94009832f0006 0x32c06483cf092e)) (q (w 0x14f42b680b1015e 0x13fc27c84cb0986 0x99404883a90496 0x2be0cb80ba8027) (w 0x65e04486fd0109 0x12e2194c32908cd 0x13e4389432f89b6 0xca422944678a0a))) (q (q (w 0x15142ac812f089e 0xe6c04d853e8653 0x14461ee84008997 0x132e04d86bf0995) (w 0x1566013816d0dd1 0x1e2a35fc00f0115 0x5143e946fd83c6 0x1a542198658828b)) (q (w 0x19a41cd863a8867 0x95c0c782848cb3 0x6bc276466984a6 0x9c0a081a30d2b) (w 0x1d6c3b141a38366 0x10ac31c475b80d6 0x10d421586248f17 0x1cee049873a8f4b))))) (q (q (q (q (w 0x5c43f3c1c50359 0x1bfc3da8590906f 0x1bfc38c85928b23 0x144c1ce86848dff) (w 0x9dc139863e8a27 0xb96172829c8d0b 0x1e4a38cc39d0e75 0x10c4312473b8d8e)) (q (w 0x199a41ec43d0f6b 0x18e241fc5b304d2 0xa3a420c5b30126 0x13ec282824d0342) (w 0x1f4a0d0c4d30baa 0x69c13348438292 0x26c0d08699034a 0xf9c23f41a184c2))) (q (q (w 0xb8c0c4426787d6 0x10da0c4c493092e 0x2f2171c43b07ba 0xbfc1d243eb803e) (w 0x3ec0818578874b 0x76e0ed82528927 0x21162ef82230c51 0x135e26b82231011)) (q (w 0x114a423c0fb0b55 0x2f2424c1d3061e 0x16a2425c2810332 0x1f6c306484d81c6) (w 0x6360c6813e8fb7 0x213e07180ed0af1 0x1eae42787ab0af5 0x16ba427c0e306f5)))) (q (q (q (w 0x38c28940df81be 0x167c080860c8a27 0x3bc074859290a3 0x3bc080858c90a7) (w 0x3a4071858a90ab 0x163407a85a290af 0x193409f485790ae 0x16541b2862890b3)) (q (w 0x216e339830106cb 0x1dca2c3c587027d 0x18aa0c9c7b90326 0x216242ec5ab0752) (w 0x44c382485f839a 0x167c07a85b290c3 0x27e04f825490c7 0x47e08f81cd0535))) (q (q (w 0x19d2432c3010ccd 0x47a433c7990d8e 0xaac1c1411f84fa 0xd3c161838290d3) (w 0x10c42cf43838696 0x1d16037874490d7 0x14e61d482650a71 0x5260a4816507f9)) (q (w 0x21b62cf83590c61 0x1ad61f286b50f51 0xcb23d4c0ab0f41 0x73c42f486f820a) (w 0x19de026867690bf 0x6da099c3e90265 0x38c00941b781d6 0xfa61ee84548027)))))) (q (q (q (q (q (w 0x1c62353c1170d4d 0x77c129471981c6 0x18c432b872e90e3 0x15aa439c59f0cca) (w 0x1543e0456b812a 0x10c432248758426 0x6060c0824890ef 0x1bba0d3c1a70499)) (q (w 0xd5c2fc46ef8296 0x10e431245f58bea 0x16fa2e8c5d10cb6 0x37e3d5858501be) (w 0x92a3d5c39b079d 0x21ee13288798122 0x1de243ec42f0c35 0xd5c31f47798746))) (q (q (w 0x1912317c62f1012 0x21fe332863106ae 0x13b22fac5f50bf9 0x5c409f4881907a) (w 0x221613e813e9107 0x197a40ac1e31029 0xe9c440465f8856 0xce41c148878ba2)) (q (w 0x1e540f1807d08b2 0x1e342b048898646 0x1f5405d845d10ae 0x1684027804b008a) (w 0x78c44487f3042e 0xa6410c84b10956 0xa840c88295046e 0x52c0d582a302e6)))) (q (q (q (w 0x22042e886ef052e 0x1992022c887046a 0x5cc02281918cbe 0x52c37781ab0546) (w 0x8d414b88810ba2 0x12c43208045910e 0x5cc2158642846f 0x18fc11b814b0356)) (q (w 0xa5c11a80450c8a 0x12c44408887045e 0x214c42a85b8808b 0x8de07f8580845f) (w 0x1d5214cc1070f41 0x15410b42a38076 0x18fe01d81288857 0x21211bc2370b25))) (q (q (w 0x1f72320c0590232 0x197e1a883570696 0x2ea377c84d0b71 0x77c12b47558232) (w 0x110c29a478d82ee 0x3bc2d14535888a 0x16ea377c6ef01f6 0xe3a426c60101de)) (q (w 0x9e443848578772 0xc260148308910f 0x22e16182c70115 0x2226028805308b5) (w 0x40e08181010aed 0x1602445c5150789 0x124e24985a901f2 0x13fc14685430495))))) (q (q (q (q (w 0x39c2ca45438a16 0x6c40b08882911b 0xc8c22d4883835e 0x2ac3cb488f83c6) (w 0x158e2b187128f2f 0x14540fa872d0831 0x224607b85768e5b 0x1652449c0750545)) (q (w 0x3f42bc489586ba 0x22442c5457981e6 0x162407e859e8b17 0x1a5e19286969123) (w 0x225e134845f0de1 0x1f32335c7cb0cd5 0x15e42c547cb8282 0x162e37f85dc8af3))) (q (q (w 0x1bfe3d2842f0cb9 0x186a44cc09b070d 0x3bc305484d909a 0x18122e0c5c10c86) (w 0xc0442843fb87f6 0x17e618085f89137 0xf7417785150791 0x18433743c98ef6)) (q (w 0xa9c1e2482b9056 0x3f42c2489d854a 0x182a081c1030b36 0x18da305c601086a) (w 0xbbc44546378f16 0x19823c5c77b07ba 0x188a445c62b086a 0x18d2311c7a50dfe)))) (q (q (q (w 0xc2c26346359002 0x108428a81f50832 0xe542e8877b07ba 0x131e30082610833) (w 0x106421782610c19 0x174220cc623098e 0xfb401c44c78f16 0x12c420c413d827a)) (q (w 0x186220cc623098e 0x1064263c639085e 0x1e2c1f882928833 0x188c3bd85710792) (w 0x132a1f8c5d10832 0x10bc315441989f6 0xfc61f884cb8cce 0x1cc228ac42f0ccd))) (q (q (w 0x4e61f6813907de 0x181c2d780e10b7d 0x1a0c1a545718dde 0x186c21a86428d07) (w 0x1b0e36180c88c87 0x1bbe02c8071010d 0xf1a24fc49f0ef5 0x1dec1ee82ef08de)) (q (w 0x1e4615287908ef7 0xfc4311849f0ba1 0x40c11b860687e3 0xf74159814c846f) (w 0x127e4238600829b 0x1912348c6910c19 0x1644148484790fa 0x188c1e485d090fb))))))) (q (q (q (q (q (q (w 0x16ac34385ba8793 0x170c42082ce8d0f 0x17e42fd42cf8cba 0x10bc2fd45f98be6) (w 0xfc61f8865d8be6 0x1d8244fc43d09d9 0xa32199c333066e 0x2cc3be421d843a)) (q (w 0x188c0bb83c90f3e 0xbbc17486e08167 0x2ce05983f08dc3 0xf7409c814d0e59) (w 0x4e605986230ba2 0x78409e83670f29 0x4e61f883c90272 0x4e43c580b30875))) (q (q (w 0x10ea059c4ad0c46 0xf141f881398dc2 0x2274311878b0666 0x4f625480b38166) (w 0x53605984a90ef5 0xf1a1e2c49f0c35 0x4f43c883330272 0x4e61f88623029a)) (q (w 0xfc405982790f3d 0x44c38b40b38272 0x44c36981130e0a 0x34c31f80d88227) (w 0x4f62da86288273 0x5363bc850107c9 0xcce12585010ba5 0x14cc26c82f70195)))) (q (q (q (w 0x1bda1e3c2f30712 0x1f1c10b821903a2 0x42c2d443c98296 0x1d94236813e87e3) (w 0xd1636383448877 0x185c2ef87e30b75 0x134c3728386893f 0x186418786868a03)) (q (w 0x13b22dac6170c56 0xa3410c83a7874e 0x5cc15041b98372 0x18fe0e281ab0802) (w 0x512343c0910195 0x2e402146c782c2 0x198c21786268173 0x198e34984ec8c4f))) (q (q (w 0x208a369c10f01a5 0x1812370c4d50982 0x66402146f78f32 0x1cb60ef880e8e2f) (w 0x1d86056804f05ad 0x204c22f86cb0e5d 0x181c1d183f088bf 0x1b041a143f18736)) (q (w 0x1d96187838a8d97 0x114238bc1950e2d 0x74c2fd45638ac6 0x162e2c8858a8ef3) (w 0x9322c8c30f070d 0xec43cb477b8d6e 0x39c41543b1855a 0x8760bb821c8f17))))) (q (q (q (q (w 0x5ba3c8c8450c01 0x6c16e82d109ca 0x92c44c838b02fe 0x154c262851d049e) (w 0x5be04d84530aaa 0x5fe31183dd0ba1 0x1f9a127c3a30a7d 0x39c39f42d182e6)) (q (w 0x131607085aa85bb 0xfaa10ec21d09d9 0x19e406544e5877a 0x5c413687868a7f) (w 0x154e1ce838884db 0x4fa0abc1570809 0x154a202c27504e2 0x3842754553812a))) (q (q (w 0x1cfe0a585d08cf3 0x6ac3fd819510b1 0x12bc022479783ee 0x8c411c8858808b) (w 0x1cfe39f87888f33 0x9642b4479f80f2 0x220c0138677019a 0x39c10c805d0c9a)) (q (w 0x18342cf879f0b86 0x216439f820f046a 0x19dc39f42358f32 0xa3211ac23503ee) (w 0x1e5c12845698cde 0x83c106823502e2 0x1cb439f420d8e7e 0x13c1ef8740841f)))) (q (q (q (w 0x8d60bb87830296 0x1cfc10681a90fa1 0x7540a4843287bf 0x5c432681af0422) (w 0x1cfc10682350542 0x52610783df02ee 0x5dc0a4814b0865 0x9843d14149841e)) (q (w 0x19841d185b083ab 0x83e1bb83d6841b 0x84631c809b0bf5 0x13b211ac8530c0d) (w 0x1adc43d43df8f6e 0x3760e980dd0867 0xd0c2d8c6c11039 0x1d7a330c35d00ca))) (q (q (w 0x175a337c81d0d7a 0x56434645d78232 0x27a0d6c177035a 0xf8431e409f84f2) (w 0x9e60bb81c90e52 0x21404482cb0e49 0x1b0605180ba8597 0x18e2392c67701b1)) (q (w 0x39c11a42cf859e 0x8be117859b0b7e 0x191211ac6f70c05 0x10c4276460390da) (w 0x183441f828e8def 0x1d0629286388e7f 0x16cc2e18037059d 0x4fa167c6250cce)))))) (q (q (q (q (q (w 0xd0a3cbc15b0dea 0xdea3cfc35900ca 0x1e5c10b437b8866 0x63c0f087d5105a) (w 0x20c4029878f0e66 0x52c3da84ec8867 0x1ed644685ba8f47 0x1aea3d1c7a30ba1)) (q (w 0x117430b80e706ba 0x1e4219807d0b76 0x96402286010c3e 0x8ec2ca86290cee) (w 0x1cb40c788210472 0x1e0c10c867703ee 0x1b7211cc7a30df2 0x1ccc0c787970ca6))) (q (q (w 0x1e3c0fb815b03c2 0x7860f08213042e 0xa6a219c357079d 0x73e09281cf0482) (w 0xa62118c2310e89 0x4842724299813a 0x13a609684e889cb 0x19820abc3e702ad)) (q (w 0x2842ba43e7844e 0x9dc13986528aeb 0x198638485b68c2f 0x1a7a357c6af0865) (w 0x6cc2a4469f8d7a 0x1aee04983c68a93 0x2fa281c503070d 0x59439446dd9096)))) (q (q (q (w 0x20dc27645eb8bd6 0x186404d85f28df3 0x79422d45bb8b76 0x19842e247098646) (w 0x183411186648cc3 0xce423d472d8bd2 0x1d16111875e8673 0x19023c1c2610f15)) (q (w 0xe6c315478f80e2 0x170c01b86248f47 0x169c13485fe8fa3 0x1e8c30c45a78dd6) (w 0x1bae130875c8c33 0x199a3aec1d10da1 0x226c1e747a38956 0x181c07b85848fab))) (q (q (w 0xd2a07bc4930b5e 0xe941e7449386ea 0x640be84e8874b 0x61200cc24b0492) (w 0x74c0a64185857e 0x1f8e187850e8b0b 0x1802280c5010191 0x16ca3f3c5ab04be)) (q (w 0x1802407c5c301c2 0xbd41a147b58f6a 0x20ae26a86c51047 0xa3c1468185079d) (w 0x175425e85050a6e 0x22220c2c25f09a6 0xcc4413482d87ba 0x16ba18ac315066a))))) (q (q (q (q (w 0x1db4126433181e6 0xcd60f287b6849b 0x170a0edc26b03b5 0x16be306858901d6) (w 0xb262d282c90559 0x170a385c09d0e15 0x167a016c589005a 0x1db62e1821105ba)) (q (w 0x209e3af866d0ce9 0x16aa2cbc5970edd 0x12343ca476f885e 0x1fa4276448d902a) (w 0x20c627c8248902b 0x15fa3b7c76f0b65 0x16aa3dec7b70f7a 0x77422d4837886a))) (q (q (w 0x126c0fa4845864a 0xc9418c8455071e 0x34c2b841f59112 0x1bd4334445581b6) (w 0xa2c22384948937 0x19a603a86d2888f 0x1c7a244c48907d1 0x1ec06b46f5895a)) (q (w 0x35e38f803b020e 0x117a425c27b1109 0x42c264445f845a 0x1ce088807290a7) (w 0x81a084c1091005 0x1adc3434883844e 0x8f4109468790f6 0x221617b80cc90f7)))) (q (q (q (w 0x7c4368488d9056 0x22860a587889133 0x5660b2815907fd 0x205c12881950ff1) (w 0x1b6a128c14b0356 0x10bc2cf43ff808a 0x21ac2c748a38b2a 0x1fd4313458f8d26)) (q (w 0x7561cd81d48d27 0x1fd61cb83990dad 0x40c2cd858f10a9 0xc042cf458f81b6) (w 0x1f14313459b8b2a 0x106620c86268f8b 0x21562cf80650bd1 0x191442a868f0e81))) (q (q (w 0x21ae03088a28e83 0x189a452c3ad071d 0x11a4313445b88b6 0x95413b880888d3) (w 0x10bc33248a78892 0x189a455c6291153 0x197c1e7477d8efa 0x22be2568570915b)) (q (w 0x1b6a262c4c50c01 0x22c636c876f01c2 0x164a459c05d0f8d 0x1db4306458f8b1e) (w 0x15ec07385768edb 0x3f4075858c8aef 0x98412540eb8aee 0x11cc1f440fd8136))))))))) (q (q (q (q (q (q (q (q (w 0x86c00c45778ee2 0x22322bdc15503a6 0x1c7a2c6c06306b2 0x1b8c31348b58962) (w 0x4f442e85608dc7 0x7760ee862690bb 0x189a236c46d0c4d 0x11c4313447388e6)) (q (w 0x115e22b862688e3 0x189a22cc4590c4d 0x112c23b43dd87ba 0x11e6225847888ef) (w 0xa820f2c1e50c4d 0xc7431342a18896 0xc961928626863b 0x79a191c3230c4d))) (q (q (w 0x78c31341e78896 0xf8622583e083c7 0x189a18cc3190c4d 0x11bc31347718ee2) (w 0x19fe33f862688df 0x189a3b9c7730c4d 0x169431347958f2a 0x19f633e86268b4b)) (q (w 0x189a0fdc44b03f5 0xe431346a18d42 0x195e22586568073 0x189a327c44b0c9d) (w 0x1cdc31347778eee 0xc7e18f86268e6f 0x189a414c8290c4d 0x1a2431347b98f72)))) (q (q (q (w 0x102620486268d13 0x189a171c2e30c4d 0x112c43941938326 0xfa61f4862690e7) (w 0x189a447c88f0c4d 0x222431346fd8dfa 0x2ce05986269113 0x189a341c6830c4d)) (q (w 0x112c09e466b8cd6 0x1a5e34b8626827b 0x189a399c7330c4d 0x112c31f443b8876) (w 0x9e622582788c7f 0x189a3fbc7f70c4d 0x112c23a42398472 0x93e127862688eb))) (q (q (w 0x189a0f0c1e10c4d 0x1c24313446b88d6 0x76e0ed86268e13 0x189a422c8450c4d) (w 0xb24313482d905a 0xcd619a86268593 0x189a18ac3150c4d 0x7d4313448d891a)) (q (w 0x1226244862683eb 0x189a2f3c5e70c4d 0x5fc31345118a22 0x15de2bb862682ff) (w 0xa3a225c44b10b9 0x1a442fd462782fa 0xdfe1bf86be90bb 0xcd235fc42f0c89))))) (q (q (q (q (w 0x9b4329881b07c2 0xcd60bb80a90892 0xec1a5871b0e3d 0x2a412b805501b2) (w 0x5dc31148b780f6 0x88c44b48b7916e 0x2ac19084a2912f 0x180438d87ec9173)) (q (w 0xd2c06c803b0b02 0x1ad43f885a88e37 0x1c6c185832303a6 0x34c01d83f10b02) (w 0x22dc2f8861101b2 0x1eac30343f18c02 0x13fc307853d06da 0xd2c1f2858506a2))) (q (q (w 0x20b402985a903a6 0x22e430283f1013a 0x22dc2f886110c12 0x200a1f2c60b00f6) (w 0x14c1a543f181b6 0x1414277881c8c13 0x1b3e36780ce8c1f 0x21a22dbc1c10b6d)) (q (w 0xec0d7471b854a 0xdda3f6c1470392 0x2dc1eb44e589ca 0x9160fb8244816f) (w 0x3c149801f041d 0xddc05b8086841f 0xf740cd40b7803e 0x21a623384ea8fe3)))) (q (q (q (w 0x1dae111876b0901 0x2610280090405 0x163a101c2c30f91 0x40431642c38956) (w 0xd743a34235846a 0x1f74161849106b2 0xbcc3004359877e 0x4041fd830f070a)) (q (w 0x8d429186e5108e 0xee43ee82c306b2 0x8d61df84ab072a 0xd66080889b0c01) (w 0x274068803b113d 0xd6430381030c36 0xb0c06d823500ba 0x3461df84ab045e))) (q (q (w 0xefc06d8803045d 0xcc2068c4ab01a2 0x1a6c30341018202 0x12a4080c58f0202) (w 0xc7a068c4ab01a2 0x40e3e28889009a 0x1d9a11ac1f303cd 0x18a2154c2a907de)) (q (w 0xbd419f42c38896 0x1ce2198c52f0d8a 0xcc41c343598736 0x15ac2d94331861e) (w 0xfb4154435d8bf6 0xe1601d87588553 0x191a1dfc6330c35 0x2a43c643ed8cb2)))))) (q (q (q (q (q (w 0xfbe25386a90542 0x4e415a87f90115 0x134024861702b2 0x1edc2bf81ab013e) (w 0x2a420082a102ee 0x22e27684a90956 0x135c42c80fb0a69 0x1dbc342862f0fd6)) (q (w 0x27c3c38449114e 0x2a425584a70952 0x216429a8808813f 0x162c13980db0fd6) (w 0x1fbc39280d50b42 0x12a4054809f0352 0x22c0a384ab094e 0x1c92045c4ed07de))) (q (q (w 0x27e05487870352 0x112207dc2230519 0xc1442c41398152 0x22d2139c8210b0e) (w 0x218432143058396 0x1c1c35380a901aa 0xa842004305860a 0x9cc40d814707df)) (q (w 0x9ce182826b0076 0x1e1a19ac3350541 0x9cc19a84010352 0x5dc1f74273860a) (w 0xa9c23c848e860b 0x42c39a82b50966 0x194c069816502b2 0x1edc22487bd009a)))) (q (q (q (w 0x100415080a90ff2 0xc14139808b0356 0x8341d1883682b3 0x4e409f41659116) (w 0x51c0d482a90273 0x1c1c311415982b2 0x182c05487bc841b 0x5943b08636860b)) (q (w 0xa3c283856f0ba6 0xc143db81911116 0x9c40f9820d0366 0x35406d80d904b2) (w 0x165c2ce41658152 0x1fac3278809027e 0x6440d686228323 0x5941428701020a))) (q (q (w 0x96405480d501b6 0x188c04f868c81ab 0x22c139815901aa 0x27e086871e8117) (w 0x188c0bb81ad0271 0x35627681590552 0x4162d387230c21 0x1d3209cc6af01f5)) (q (w 0xebc053416586de 0x1934217861e814f 0x88c1ab85348323 0x836253866683e7) (w 0x9ce33a809b0a59 0x17c2142c0ef0c19 0xe32082c1050b4e 0x64415642a985a6))))) (q (q (q (q (w 0xc160c88680855b 0xdda189c1910625 0x6443b843358322 0x4fe0c8813e86ef) (w 0xde21d9c1910765 0x6441e043798322 0xfee0c887ac8783 0x2032225c1910945)) (q (w 0x64440844a38322 0xc7e0c8831e89af 0x19aa296c1910a8d 0x6441b3452f8322) (w 0xa4e0c8829286cf 0xec221dc1910875 0x64420243b18322 0x6360c8818c880b))) (q (q (w 0x1e5a165c1910595 0x64416445478322 0x15ae0c8884a8593 0x22e22bbc1910aed) (w 0x64427245878322 0x83e0c8820e89cb 0x40a05bc191016d 0x6441b541038322)) (q (w 0xdae03288828323 0x2fa223c4470901 0x1e12240c3b3014a 0x165e130875f0af6) (w 0x20a421385eb027d 0x109e1ee87f102ee 0x167630a842f0c25 0x8922d3c3dd0df9)))) (q (q (q (w 0x97c43c45d3820e 0xb4c189838e84bf 0xc4e29683b305a7 0x136414885490199) (w 0x1743ae45498a1a 0xa9416a867c8be3 0x57c25684a90816 0x1ee20afc6930cfe)) (q (w 0x181e1ee841f05aa 0x12b41bb83230569 0xf743b482a50c23 0x1da2309c4a902be) (w 0x184e1ee86130556 0x105425482ab0cf9 0x57a155c6070c26 0x57e15584a90c22))) (q (q (w 0x105425482a50cf9 0x57e0af86070c26 0xce01980990195 0x20ea02fc59d00bd) (w 0x5242fd409984e2 0x120c230815684e3 0x112409f4157890a 0xaae0bb81ad0e1e)) (q (w 0x32220ac4ab0e59 0x3942dc44618ef6 0x39607585930b02 0x1192075c09b08c1) (w 0xe662ce8399072e 0xb22230c0f309d5 0x11961ee87370ea6 0xb2615682c90f61))))))) (q (q (q (q (q (q (w 0x4fa2c9c3230695 0x5e64038179028e 0x22b2303c2a5100d 0x1594400853d073a) (w 0x1dbc423857d08fe 0x21406d849d0186 0x181c09f816b02d2 0x11740bc87f70806)) (q (w 0x116c1f481dd0092 0x22241918709111e 0x129c2c9871b06a2 0x10943b982ed05d2) (w 0xb240af82a5083e 0x30e1ee846f08ca 0xf74191831506ed 0x19943a285fa82d3))) (q (q (w 0x5ae333860d0bd2 0x5a42c983230911 0x118c0c440c38186 0x14dc3d582bf06a6) (w 0xe6c26985d50ade 0x11c41f441798b3a 0xbd43cf41898aee 0xaaa152c4d50d8a)) (q (w 0x1e4c3b18027011e 0xb26088871e857f 0xbb610286cd0191 0xe541d684330c89) (w 0xb161628774862b 0x175429b87ab0419 0x1bbc0b38088873b 0x59e02c836f023a)))) (q (q (q (w 0x5d613a81750f0d 0x9e60d682790079 0x20fc06584d10931 0x100e33385c3101e) (w 0x2c40f682e70265 0x20fc2e584030267 0x554269856f097a 0x1cfc2d986670e96)) (q (w 0x170c06585d50a0a 0x1cfc2018187050e 0xa1c06585d50a0a 0xc5c41a41878b86) (w 0xc16f80170316 0x3241c480b10932 0x175435884bd0ade 0x16741d185050a0e))) (q (q (w 0xe8c2ec83888317 0x13342b6813283db 0xe8c0f685330d62 0x2c417283888267) (w 0x15cc2b684cd0d62 0xc41d181330932 0x13b40da8037006a 0x1cfc0aa81b30e0e)) (q (w 0x61c013818b0e96 0x172c333883f0746 0x16cc2e1840d050e 0x12a432240318c72) (w 0x2c636884ec806b 0x4ce306885d0f15 0x170c09980dd0f45 0x202a06ec5fb0b66))))) (q (q (q (q (w 0x172c25586670026 0x74c2d985c30c96 0x2ac05680a50bf6 0x124c39641338b3a) (w 0x14143b186790c62 0x97c27f84f90986 0x167c099860d101e 0x14c025808f01ba)) (q (w 0x2942d980ab0b86 0x17a405685fb03a6 0x38c40588b08267 0x188a0aac5b30b86) (w 0x4ca0dac5d1105a 0x1744028804b0da2 0x1582099c1b51102 0x1994322822701d2))) (q (q (w 0xe541a883710322 0x3a41d786448323 0x17420f6c5c302aa 0xcec15681910a5e) (w 0x170c2cf845908ba 0xc7c03d8071009a 0xc94099838f0e7a 0xfa4243867e85bf)) (q (w 0x1832172c5d10c46 0xabc17242e7895e 0xf3c29b85210686 0xe3c1ca885510da) (w 0xb7c31883250266 0x15d41e542af8bd2 0xb9415a82a7094e 0xa9e036838f0e7a)))) (q (q (q (w 0x191415785e905be 0x189215ac3250266 0xb962e1879305ee 0x16cc3f0818505cd) (w 0x17ec1ca864b0b96 0x18320c2c59d0c8a 0x23410c82430ebe 0x16408c8667001e)) (q (w 0x14140c288570766 0xde42fd838f0baa 0xb9419281330e7a 0x18920c2c2df0c62) (w 0xad40c285890606 0x12b42f48645055e 0x12bc1538850830b 0x12b432283250266))) (q (q (w 0xa9e0c285e905be 0x1624306800f0da9 0xde402c80ed01de 0xecc1d7859f0c8a) (w 0xa9c2e1815503da 0xe3c39e818501b6 0x11620c2c3250266 0x215c33341ed8672)) (q (w 0x4e442b885c854f 0x14342f4860d02d6 0x4e633284330a82 0x6140b5c17f03e9) (w 0x6140bf86fc830b 0x794295845a830b 0x4cc1928393030a 0x616099832505ae)))))) (q (q (q (q (q (w 0x3bc318858d0b3d 0xf242e842af8c8a 0x55442e87e1056b 0xb7e022860d0bf6) (w 0x82c3cc863f0ba1 0x46436e83b70596 0x1140268049030a 0x154099885703ae)) (q (w 0x17440a5817a8417 0x1e6442185d082f7 0x82c01e817b10b2 0x22040eb804d05be) (w 0x1ea4039809e82f7 0x1f0a039c13302f6 0xbc3438667114a 0x17ec2d982c90b86))) (q (q (w 0x27e06d85890c4a 0x65c04f811d0f85 0x27e31281330b12 0x36c08c837b0b65) (w 0x16cc0aa837a82f7 0x21400784810417 0x13402481d102f6 0x49409c417b8b86)) (q (w 0x55432283950596 0x12a439e838f06fe 0x5ec33383fb10ae 0x27c15185c300d6) (w 0x13402481d10266 0x8d42f485fb00aa 0x6140f381f1026e 0x1ce31880731102)))) (q (q (q (w 0x12bc33282f507cd 0x167c31886250bf6 0x191430187d4813f 0xe5423085b3075e) (w 0x13bc1c7853d0a0a 0x1834110820509ea 0x4cc2f48855013e 0x6142fd805503a2)) (q (w 0x1cc2cf86310c4a 0x91c0e286f4813f 0x105c3fd81ab10b2 0x1f1c0a583930802) (w 0x11431286ff0ba2 0x1cc02a804d0266 0x1ce440809f03ae 0x13404fc44b0f81))) (q (q (w 0x1ca09cc055024b 0x1540268133013e 0x154099812480e7 0x49610585c2813f) (w 0x19120bdc0e70b3d 0x170c0aa80ef014e 0x22020ebc0db01a6 0x15416b81e782ee)) (q (w 0x206c1f041f18266 0x10a40f888810836 0x7640c2878110b2 0x4cc02a82d70e7a) (w 0x8643e7828c83e3 0x12b41e58337091e 0x6ac332814107ee 0x7442d987bf112e))))) (q (q (q (q (w 0x183433385e9072a 0x170a102c3e104b2 0x1fe40ac82cb055e 0x8140538175016a) (w 0xaac2bf819b07c2 0x18340eb873d033e 0x1c3402481851102 0x7c416b862503be)) (q (w 0x13402a8073013e 0x15416b81e70266 0x15fa04fc0730266 0x1c3404f88810942) (w 0x1cc099805505ae 0x1bfc21e83de813f 0x2d632b8664814f 0x19ba0acc4ad0c89))) (q (q (w 0x8840ebc06101ce 0x3763f080dc83cf 0x11da0f8c07109ad 0x1c3419d8479094e) (w 0x76404f8055030a 0xe3a0ecc13304a6 0x4cc053420583f6 0x81404f40a78c4a)) (q (w 0x4cc0ec80a700aa 0x29e039809f830a 0x7662e8883d0161 0x159c45284ad10e5) (w 0x52c40b82190a92 0x167c073863100c6 0x1b4402780450c1a 0x4cc21e84ed0ba2)))) (q (q (q (w 0x29c2e181850c4a 0x82e36885d0840b 0x2da11ac06f014e 0x8d444040b7841e) (w 0x1e9c1c84205840a 0x2fc05e8199016e 0x66602c811d075e 0x494107c4a90ccd)) (q (w 0x664027838e824b 0x17ec0998125075e 0x12b43324125813e 0x1cb40eb86668333) (w 0x12c425684a90c1a 0x1ac092859f0bd2 0x17ec10285e903a6 0x18c42e18185013e))) (q (q (w 0xa9417b86a2824b 0xabc30680450bd2 0x18c42e186250b3e 0x1adc3c941d78c8a) (w 0x54c10d81a30032 0x199c3af82610f0a 0xab200cc64b094e 0xecc1c782a90636)) (q (w 0x213c35b825e840b 0x8643d9844e846b 0x199c282866f0a9a 0x81420384a70032) (w 0x183407782350b66 0x21fc20083d9095e 0x74c322813306a2 0x1ac0c2809f0bf6)))))))) (q (q (q (q (q (q (q (w 0x188c3d285d10c62 0x221200cc141107a 0x8d6035882b01de 0xbd417b873b0685) (w 0x8fc42c425380d6 0x80c04642a58482 0x164102811b001e 0x6ac0b982a502aa)) (q (w 0x94c07685890396 0x50400c82350c1a 0x18c42e186250266 0x174409281d70c8a) (w 0x6641e84ed0c46 0x183433380ef0b2d 0x208c43f84af094e 0x13bc29384fb0a0a))) (q (q (w 0x6410484f509e2 0x74c03587a5107a 0x170c2fd86250c96 0x27c09286450c62) (w 0x1bc0ec4019830a 0x4940eb80190bd2 0x2d40c84019814e 0xecc159834906e2)) (q (w 0x167c2f480dd10ae 0x1cf422581f100fa 0x6419085d1071e 0x170c04f81850266) (w 0x21542c386308033 0x29e2e8801900ba 0xae40ab810b0ce5 0x21f41d8828d0306)))) (q (q (q (w 0x199c25383b50cca 0x4cc2e580db0cde 0x6431284390c46 0x141423085b30aba) (w 0x204053881d09de 0x17ec2f48221030a 0x19bc15340dd813e 0x8940698891009e)) (q (w 0x141423085b301ba 0x884053881d09de 0x17ec0c281330102 0x6441e84ed013e) (w 0x183c27540dd8bd2 0x13841c282c8824b 0x4cc06e859f00da 0x183400c883d09da))) (q (q (w 0x1e403981d881bb 0x18c2039c019013e 0x1c542c386031046 0x13d429386250266) (w 0x27c2fd80a7103a 0x12bc332859f044e 0x61400c85d101ba 0xc520aac0730bd2)) (q (w 0xe3c318887301a2 0x15740aa804f00f6 0x207427a84ef0a7a 0x4cc2cf80a7044e) (w 0x17a404f85fb030a 0x1cc06e84af0cca 0x1b4369409f8032 0x6403980dd013e))))) (q (q (q (q (w 0xb2406940738266 0x27e03688810546 0x1b404f805103b1 0x1a3c01a8666814f) (w 0x16cc03986390746 0x83a01ac09f013a 0x74c31c830f0d6a 0x3440b2863081a3)) (q (w 0x14c2e88623105a 0x16cc03980a90bf6 0x29c2f4809f013a 0x90c04440d1806a) (w 0x6d206ec35110fe 0x18e419e80dd0662 0x1e8a06ec625011e 0x14e4332413384ca))) (q (q (w 0xd441ba866701f2 0xa8c1a584ab0b12 0x18c40da883d09da 0x11c036810f01ba) (w 0x1cc05485fb00a6 0xd404f809d0b66 0x154a01ac0d10c8a 0x1c4c27f851d05e6)) (q (w 0xd442e81b501bb 0x17a406886450c4a 0x2742fd85b3014e 0x18e404f808f0152) (w 0x52c2f3403580e6 0x29e03d80c2813f 0x13dc236836b0cc9 0x1e7c0ee852908ae)))) (q (q (q (w 0x1fb43188141027e 0x29c200803b05a2 0x188c0bf871f05ea 0x17a401a859f0c4a) (w 0x188a068c3cd013e 0x344322810f82be 0x93c28340d180e6 0x217404a84eb0cce)) (q (w 0x52413881e30952 0x18342d980730c72 0x34606885d082ab 0x60e3478863079d) (w 0x1c7a068c0d11101 0xf3441e84ed0ba6 0x195c2874191813a 0x6d625684a90cca))) (q (q (w 0x1e842f4859f0c62 0x644322809d0216 0x18c40398639061e 0x17a204ec03501a2) (w 0x167c3d08191836a 0x18e4068830f006a 0x220208ac11500e6 0x45402581b58d3a)) (q (w 0x1740ef81d8822b 0x218c292835d0e82 0x45432286030d1e 0x344318830f006a) (w 0x45604e80730c72 0x2a402281290f41 0x1914301835d0e82 0x1cc31c8631061e)))))) (q (q (q (q (q (w 0xd42cf858901e2 0x126c10941298b66 0x7c602281df0952 0x2542e883c9007d) (w 0x3640f885fb10ba 0x18e402280790c1a 0x167c2c480f100e6 0x45409485b3006a)) (q (w 0x64201fc0d1013a 0xfc0c840d9861e 0x18c418780350b3e 0x45409480730c72) (w 0x36201fc0d1013a 0x7642f440d98402 0xfc025805101b2 0x18c404e81150252))) (q (q (w 0xd42cf80730c72 0x534333403f81a2 0x42c33284a90b66 0x1e8401d871f06da) (w 0x14402a827100fe 0x20f40ec84ed03a2 0x1ec06880730c72 0x254434407f807e)) (q (w 0x18342d9885d0442 0x17ec06d81170216 0x12a42c28666813b 0x16cc029836d0cca) (w 0x18e404e880301a6 0x34401a859f00e6 0xfc45b85fb00f6 0x20f4276807f0bd2)))) (q (q (q (w 0x374099885c813b 0x17ec31c85b3012a 0x27432280d701bb 0x189441e84ed116e) (w 0x17a401f80d100e6 0x36431c403f80fe 0xc8c1b7834a80ff 0x1e4a04ec63100e2)) (q (w 0x174206bc0fb0cda 0x456039810f821e 0xc8c42c81f908b1 0x85c318815b0e56) (w 0x170c02e80630426 0x167c0f18045007e 0x17ec1088782822f 0x183403e82b48253))) (q (q (w 0xfc2e18211008a 0xcfa099c5fb00e6 0x21ec158866506b6 0x1b7425a80510dae) (w 0xe541cf83a1002e 0x1a402c811d0462 0x1db434c85910eca 0x130c293851d0cea)) (q (w 0x124432585cb0a86 0x68427683c90cb6 0x18e401f85c30422 0x17ec1308073022a) (w 0x18c42ce80450c1a 0x170c0d084ed0266 0x9840398639007e 0x1a6022860d0bf6))))) (q (q (q (q (w 0x8a4282862709d1 0x175400d84130456 0x3ac2b482730b3e 0x1a402e806f0192) (w 0x192c0998631061e 0x9840d084ed022a 0x17ec01f85c30422 0x1cc31c80450c1a)) (q (w 0x12b422f86648037 0x18e402e806f0b3e 0x45403980450c1a 0x84c13a854680d3) (w 0x77c05188710f12 0x1a600d806901d7 0x1a4318807d01d5 0x28c443401b8036))) (q (q (w 0x6ec016853e80d3 0x83a016c5c309da 0x20c38b401b8036 0x28c1408213024e) (w 0x16405e80c100a2 0x36c03780b70952 0x170c073859f0462 0x11400d85af0c1a)) (q (w 0xf442eb40bd807e 0x1642d780bd0526 0x6c073859f00de 0x114306803f0b86) (w 0x17ec2a784508037 0x199405185230cae 0xd441be84e50682 0x6c2f4803f0b86)))) (q (q (q (w 0x45418784a900b2 0xf5a05ec0730c72 0x3404681610172 0x2e608e827510b2) (w 0x16433b80b70d81 0x28c04c80b9023a 0x20e4199409980b2 0x17ec108826103a6)) (q (w 0xfc2e180730132 0x1994333801b0bd2 0x454254811d095a 0x18c204cc4b10c1a) (w 0x26604c836f017a 0xbc01484110539 0x212406787650056 0x18e42e585fb0422))) (q (q (w 0x1cb4241402b80d6 0x12a405f865704de 0x153c2ae802b0146 0x148c29084d90dca) (w 0xef418783410a52 0xcd4318866505b2 0x18e41a8836f06fa 0x17a401f85c300e6)) (q (w 0x47402c81150036 0xf5a015c0990b12 0x94360402f877a 0x1bc427682590fd2) (w 0x1cb42d78657036e 0x12b425886650c1a 0x6c08a803f0b86 0xe5425486670b12))))))) (q (q (q (q (q (q (w 0x164015802f0e86 0x1ac08e80a30132 0xfc2e1801b0bd2 0x16bc3378666804b) (w 0x12b4254860d0e5a 0x1ac01285fb0962 0x17a408a803f0b86 0x1eba012c0990036)) (q (w 0x1bbc0b38011058e 0x943188071005f 0x9608e80990056 0xae41987b70c45) (w 0xd9c3ce82590f35 0x364318409986a2 0x454039807e816f 0x942cf801b0bd2))) (q (q (w 0x264015888080ff 0x39c33381290146 0x183439684a90cca 0x1fc31884b1095a) (w 0x17a4039803f0b86 0x942cf81150036 0x4a4051802a80ff 0x1cc25483d50cce)) (q (w 0x167c11081b709da 0x9443581230c1a 0x4842c4801b0bd2 0xae01f85c300fe) (w 0x17ec10881d305d9 0x167c01580b680ff 0x45400d85e9004a 0x66200dc0730c72)))) (q (q (q (w 0x195c37940258cae 0x18343968665101e 0x199c1d184b1095a 0x6c2d986390952) (w 0xae01f820100e6 0x52401882cf09d9 0x203c03985c31082 0xc601f80450c1a)) (q (w 0x1d7c1e4821910e9 0x61c3e8818b09da 0x203c2e188410b96 0x114306883f007e) (w 0x1cc31c86670746 0x189421a807d0b66 0x17a400d80310bf6 0x9435c40318056))) (q (q (w 0x199c0188631061e 0x1cc2e185b30c72 0xac2f480450c1a 0x96254803f0036) (w 0x17a2015c06b0ad1 0x8b43c58569022e 0x1cc2e188410102 0x199401f80251162)) (q (w 0x6c254883f095a 0xb8a018c4b10c1a 0x1bc11880390da2 0x1cb4015403983c6) (w 0x53a015c60d0bd2 0x1a2401c821902aa 0x27401581e300de 0x22c441f80310b3e))))) (q (q (q (q (w 0x12c425684a90c1a 0x1cc00d8841004a 0x17ea00dc03f0b86 0x13b401b8239034e) (w 0x13e406585d10da2 0x86414685050baa 0x183407781e30426 0x191401f85c3008a)) (q (w 0x2222012c06f0036 0x7405d803185c6 0x1834077802d0232 0x191401f85c3008a) (w 0x9412c80590036 0x82c34487990432 0xc2016c06f03c6 0xb442e81e10292))) (q (q (w 0x96022806f004a 0x18c430180630e31 0xe0a016c59f0c8a 0x147c1888327091a) (w 0x32c1c4801700be 0x150429b84d90d62 0xd440c187190d66 0xcf4191807d0f2a)) (q (w 0x172c2d9868f005a 0x183407780730c72 0x191401f85c3008a 0x5e012859f0036) (w 0x17442d286d1086d 0x1f43ca848d0706 0x9400d81e30646 0x121415e8398805b)))) (q (q (q (w 0x1994116872f07c6 0xf3c26a867b0c96 0xb742ea85370f56 0xeec25380ef0c62) (w 0x1eac33380690bf6 0xb742ea85050a6e 0x5c01686310c06 0x183407780250b3e)) (q (w 0x170c0398639008a 0x5e00d8645007e 0x9631c839b0419 0x155c211813102f1) (w 0xcac26f840f0a96 0x129c333874f05b6 0x941e7835506a6 0x1754372856f0a6e))) (q (q (w 0x18e4325876309a6 0x167423e86310c8a 0x9407782e6804b 0x17a400d864500e6) (w 0x9601f85c3002e 0x234027804d03d9 0x73c006827f0c82 0xb609b811b00b2)) (q (w 0x175429b87ab0f45 0xc62c480ed0ec6 0x1904044838107e5 0x11c4239882f0096) (w 0x15ac42c81dd03fe 0x46c02c8031005a 0x9443f85130b66 0x1cc31c801b0c8a)))))) (q (q (q (q (q (w 0x170c31880170bd2 0x12c0574031807e 0x47c13e81970536 0x46c02c8031026a) (w 0x9443f85130b66 0x1cc31c801b0c8a 0x170c31880170bd2 0x7a41cc4031807e)) (q (w 0x14dc24183cf0f56 0x13542ea82bb0cf6 0xde3b186c90eb6 0x3c19d83c108f5) (w 0x144029804308b2 0x73400e80c50176 0x15ac01b80ed0b12 0x864120823f054a))) (q (q (w 0x1994325811b0062 0x21fc28985b300b2 0x18e400d8645004a 0x18c400b85e900e6) (w 0xda018c03f0b86 0x192c306872d01de 0xda01cc6650bd2 0xc42cf80e9044e)) (q (w 0x94332887f0072 0x1cc31c864b0c62 0x6c322803f0b86 0xe62012c0170bd2) (w 0xf3c3d581e90582 0x19ec29b8483090a 0x32417684d50baa 0x7bc12585fa8063)))) (q (q (q (w 0x11641cc81d103ca 0x120c242845d0582 0x134c26a84fb0cf6 0x199401283230c96) (w 0x18e400d86450736 0xcc184403780e6 0x1fd426e80670a36 0x189201cc59d072e)) (q (w 0x192c2e5803905fe 0xdc06582d90c72 0xc8c02e834b060a 0x199401880610b3e) (w 0x1cc31c801b0c8a 0x17a401f85c30c96 0x1892018c025002e 0xfc2e18639078e))) (q (q (w 0x1054333403780e6 0x18e401b839b0062 0x5c00d864500e6 0x1cc05980c08063) (w 0xc140768589003e 0x9419180710696 0x38c2d980e90b3e 0x6c322803f0b86)) (q (w 0xb201bc03101b6 0xdc13e856b054a 0x18342cf85890b66 0x3bc07480ed01c6) (w 0x191401f85c30062 0x19c4339402d8036 0xc8c00d802d06a2 0xb6c1c4402d804a))))) (q (q (q (q (w 0x1404269829f0dca 0xd841b1839b0192 0x11a42cf866701d2 0xd2c02e804d00e2) (w 0x170c31c864b06a2 0xcf400d8645007e 0xb403980250646 0x1841ce80c88063)) (q (w 0xdd4338403781d2 0xb401880370b3e 0x5c2f480250646 0xfc2e180730c72) (w 0xc5a00bc01b0c8a 0x16741ed40258b3a 0xc62ce84de805b 0x4a01bc59d0a2d))) (q (q (w 0x167403340138b3a 0x62ce80008073 0x1fd202fc59d0749 0x109c31140638b3a) (w 0x38c35d40678ba2 0x1be45b808a80d3 0x20603583450ec5 0xf5a045c0830c11)) (q (w 0x10bc0bd408d866a 0x276233828e8133 0x1fe110806100fd 0xc2c0ea836d108d) (w 0xbec016838b0652 0xc0e984390066 0x1894064805d0196 0x147431c85cb02fa)))) (q (q (q (w 0x1f7407d84fd0aa2 0xa1c100872d0ec6 0x13e4282828d0436 0x27438984ff0986) (w 0xe2001c2110bf6 0xc25c81c30052 0xa340d2821f0436 0x130c28280cb0192)) (q (w 0x1c4c04e84ff09f2 0x8442fd85cb0c96 0x18a411385948007 0xb601d85828053) (w 0x2be2c1842f0b11 0xec34540b781fe 0x3d43b780b701b6 0x13b205bc0e90db2))) (q (q (w 0x10c401f40b9900a 0x2dc05c84ed017b 0x21bc45140b781d2 0x3b405740b9816e) (w 0x1dba05cc0b90db2 0x2be05c80af01f2 0x20f4276806d0545 0xf3405b858f015e)) (q (w 0x32614285c28173 0x77402884bb027d 0x2dc2e982c2819f 0x11f4217861b0e3e) (w 0x1ec2c340d9844e 0x4f421780b481cf 0x3ae3bc85e8816b 0x98404d83c70c01)))))))))) (q (q (q (w 0x3d603082ec81db 0x131c1cd85150c31 0x3d611380f481ff 0x3d208ac8990f8d) (w 0x1a9407d40f583a6 0xe403141178e26 0x1954261803305fe 0x13b2019c39b0b9a)) (q (w 0x2dc2cd40398dce 0x2de258884680c7 0x9043c7406380c6 0x10a08dc063001a) (w 0x4fc00e87550116 0xa6c11f807100b2 0x15ac08d80db00c6 0x11d4059401d8236))) (w 0x2ec1e1805103fe 0xdd418284810182 0x1e3c044800f0082 0x10611f805b00e2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23575750736071234615853062),(1,36225235698085299616916780016313040927),(4,767611684168065468537604784168),(9,309515236545769524621889232925),(11,7651328026),(12,14698135664),(13,1843312),(14,7932969243190750224417),(16,7563957798873827778696),(18,222653386407942),(20,1116976275706552375),(21,5030513005690957106148773049131034),(22,788217355561451536),(23,557138307605500927637458174096),(24,1824012830304206920),(25,71284962681374712409746537798017736727),(26,10671562864),(27,1837523629186318408),(28,1044962120432017454),(31,1302640),(32,4361195966466465338402129669464209),(34,1581239),(43,7748434238013682426006),(47,1010265462141132823407404638240),(49,12953255969),(51,12550791282),(52,3579082731498452017181),(55,614088081851501869255638278190),(57,1794160),(63,4422025842051427991240077463511065),(64,26297162157928485549760538),(70,1013430876128936089),(76,684590578431959071),(78,284745856294081232413839851546),(79,1040432130981879922),(83,1058472920454783090),(87,9664471073),(88,1040432131183132718),(90,138555109056627),(91,1581152),(92,105563787370529),(94,1302575),(97,1058472920454709362),(100,864777997390716961),(103,465519560400557409046023512178),(104,10671243376),(106,69823362131476081516896302),(107,299607786041985620508739362830),(108,343041847790003340935166671212243501637657),(110,539798077934940006646331072567),(111,1008893188419747873),(114,864778000075456545),(115,127008291610783),(117,837769593967476787),(118,475406757412059753390685814815),(122,299616248301339463385859964953),(123,1008911880117420065),(125,11806461178467179749408),(126,94905288935630121780789279),(127,138553095626845),(128,1008911880117485601),(129,124259512541298),(130,1135012671697158205),(132,118210453299357),(135,15101280370),(137,123158255640735),(138,1040432131384664214),(139,299616248522722925113529073690),(146,284745856257174233466464870422),(149,123617129618052973334986786),(151,194620672491619),(156,120410953113754),(158,1135043453391888462),(159,12081004712),(161,14430150809),(162,101167352111273),(171,511804786755282129721090455014657052999714),(172,16711024736),(175,1058472921126355058),(178,1013428127752511641),(180,9298276035065322070130),(181,16644792434),(183,19109802617489906538005272892369387551),(186,129205167038621),(191,1859698),(192,11585046203638290464813),(194,14697775216),(195,41873886874213373051508871978371203086),(196,9150643533480057020530),(198,98967926169768),(201,1058472919582482546),(203,55616786528941771532173456),(205,1135036313881764015),(208,37782289463144991374442527),(209,3288653839),(214,1058448728514699406),(218,123705729663121),(220,96722588789153246367678496),(224,12215115830),(235,1008923974879608944),(237,869297544567668850),(243,37783174906860529969782809),(245,15033876534),(249,36574175444400187866800160),(250,136354610241650),(253,134705007009907),(258,1058466322378367130),(263,15100510320),(264,981886980864598043),(266,1121524415823536303),(270,96722736381093845670412320),(274,788217906391629969),(279,1008911880251703329),(283,1008911879848984609),(284,102816619053134),(290,9150449855604658192552),(294,37783211921946417352228890),(296,69823841746828046554751146),(297,3247018813574862864415),(303,11584848044704326213661),(307,206716307021912),(310,106115422871725),(313,27506087995559712257204246),(316,71032435525044950306898035),(329,123709890822301),(332,100615985537169),(336,15705333875),(337,788217356233130129),(341,1058448728514576526),(342,14228750536),(351,708172733763010338040922243103),(354,1040449724912812182),(357,66800678634040638034854036),(358,129204025663563),(361,71032509456158425735561370),(363,128657559011482),(374,16926990841650492131721238),(386,119311441690777),(393,8670956121172806443162),(396,1017933926604423282),(398,14295916658),(402,14698569842),(406,87971601817753),(407,10884029392041627942946),(428,37783175050993312446734415),(434,1116976276981882958),(443,76171477279255118197964914),(454,14765744330),(467,127005942538286),(469,129207717552333),(473,121510733349021),(479,1008923974476439630),(480,139103053611165),(482,1008911880116879393),(483,3394610780561505247258),(484,4685689757393953241241532473016346),(494,129208120270962),(495,1058448728715903022),(498,5111739213405217934749683587407904),(501,66498483964537087903039633),(502,9298276029017134923869),(503,1053969320760361075),(504,118208171581473),(511,1499200),(512,127008761364646),(514,103916399558813),(516,9187537021625127215218),(517,136355079848104),(524,1032479775902164654429017956383),(533,116010759012502),(537,12987052816778924843040),(541,1121520563573293170),(547,63145956778113885530151118148204986424),(548,102816485294234),(549,8523382168583801094294),(552,111829918476942290041921591),(554,8265006121922577219617),(565,1121520566325100658),(571,1117027411990839411),(581,1589834447854518322),(591,529893348768457662137108791310),(593,6899906535768945041562),(603,13651153631026661179442),(604,14315123789751604543522),(607,1040432130981044275),(608,3449143),(609,3514655),(610,864776895596863519),(611,1785946),(612,100616052662429),(613,2064508),(615,3187043),(620,3547423),(621,3186983),(624,120407261962393),(625,123707608785049),(627,14905428604010761609222),(630,1425454),(631,3383607),(633,3121473),(635,3547447),(636,3383611),(637,3416379),(641,27808651527870649867649038),(644,1490998),(646,3547457),(648,1058472920387731570),(650,16912449615),(652,1008911880251637793),(662,986399382491603098),(664,11437373169657520209951),(666,4464621020978478514208),(668,309521584070576445756839034909),(669,26599578134303431016497166),(671,19647110820264355939172366),(678,3383667),(679,3416435),(684,1040432130980929551),(685,4612208486017445355549),(687,4612231017211802386520),(689,287236849089221411937397956634),(693,106115557032093),(695,3416445),(696,1008911880251736097),(700,702645114417717281),(701,427413762655321143917864083924467887513646),(702,16644833400),(703,1058449279075868826),(706,37783396492986988307603485),(709,1116998272919207993),(712,12765664863547799822362),(716,118210050654367),(720,1117015867252736089),(723,1058472920723415154),(726,1135030266030686301),(728,12654984380961251581974),(730,856730677555863145197710762062),(731,12214255646),(733,981886983951990811),(736,8634085138376321482785),(743,12214607926),(744,230),(746,3383583),(747,65289410557456870878118033),(752,124807925784691),(757,1040455770481967273),(758,309521584070535900715809177632),(760,1040432130980995095),(762,9150593984536695742522),(764,15033909306),(773,15705047104),(779,1139535512979595432),(780,1135026959375114318),(785,234),(794,15034171482),(798,1058470171877269679),(799,69823362077433436214272115),(800,6789108968389319205000),(801,15705309280),(809,124806650757288),(814,1523770),(815,945838393240854617),(816,9150449851754554531870),(817,87971601719342),(820,968380033428308121),(823,309519768837001462063827255318),(824,118761685926041),(826,10551947470165694996502),(829,3449209),(833,1017932277471658098),(840,864776897878794299),(841,1058472919313989746),(842,96768164479022),(843,120960977199218),(844,10551947470165694996494),(847,11843354666614263267366),(848,9298276030114432434290),(850,2629947),(852,1117019716348993711),(853,968361891486441614),(854,3039579),(856,3383643),(858,37782326473739374294351901),(862,2629943),(863,15033172047),(865,16926990787607296603275286),(866,3449175),(867,100617193644201),(869,1400667868462891030),(871,16624574865262352122691598),(876,1294366),(877,1572928),(879,29319845722916825407553568),(880,10588822942266880737311),(881,1062978720179241074),(884,1040432130981970062),(885,37782916774043986778521632),(886,19647110820264355939139598),(887,7969961801733878521992),(888,37783211921949166198521888),(890,2039952),(891,1425521),(892,842268247806033966),(893,9298275992726473170974),(895,1917007),(897,79172421296206),(898,1179745),(899,1058448728581857422),(901,116009215451293),(903,842269349196808334),(904,96218677321870),(910,1058469622188712090),(911,1835152),(912,101167351988383),(915,118211594494102),(916,1040428282691272873),(918,1116998272918880313),(920,8560329705972183711912),(921,842273747041992818),(926,120410617782426),(930,96718677800160054364004384),(932,16926990841650492131688462),(936,127008090284233),(939,986376289995956366),(941,26296202859679909463449626),(945,10551929453568162258970),(949,36574286156377732552253472),(951,1277980),(955,1139534962686836850),(958,102815746965618),(959,120960977182803),(962,11806479192865622065184),(963,12617998506),(966,1058448729051619482),(968,1116998272918601785),(969,10551929453568162258958),(972,833266547921461360),(978,107),(981,12987070831177367224352),(986,864778000074915873),(989,869290946491195534),(991,9298023808193931911324),(995,1040432681274695830),(997,11437733490063571353655),(998,11437499272096421175334),(999,1445686270402904102),(1001,12349530278),(1003,12885696576),(1004,15033958464),(1005,123158187860032),(1006,1753174),(1007,15033679902),(1009,36574286205931623916429337),(1010,10603995166),(1011,864776895597092923),(1014,1040427732532715665),(1017,100616455323807),(1020,8375664084311025746090),(1021,101716571013289),(1022,139100771688618),(1023,1139539913509036205),(1024,14630527066),(1025,118208238706845),(1026,10603585566),(1033,103367622207080622914215958),(1034,103366643785774),(1035,1040432681274720431),(1036,1040437628540108969),(1038,11437499272096421175318),(1039,10201473048),(1040,98967590600782),(1042,10588822941716789379103),(1043,309512515282083774287235506198),(1046,129208119681138),(1048,1860019635412680746),(1054,47),(1058,124259512262770),(1059,1835104),(1062,1008911880251097121),(1065,123707340349597),(1066,819738702582046743),(1069,1117015863091535961),(1071,869293696008462448),(1074,138546787393615),(1075,284753715345052498618726211606),(1077,83566574952471),(1079,10671595673),(1083,15033172015),(1087,1117015867252408409),(1088,174),(1094,3247018813573319352342),(1097,968370137823649937),(1098,684613669787197518),(1102,1135030266232520905),(1103,1425487),(1104,1040434330542137494),(1105,1245208),(1108,16643981391),(1109,2031736),(1111,1121501870935998497),(1112,105563720744993),(1113,1040432681274695703),(1115,118210050777247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476105,get4 s2476105 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476105 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x104021c43110bd 0x72c27680db00c6 0x9ec0214041803a 0x740e584ed0082) (w 0x12c40718846803b 0x10400e876e8083 0x1c40cb401d8db2 0x16c11f8041826e)) (q (w 0x7406f80db00c6 0x1c403140438962 0x57401e81ae80a3 0x36c0cb8085038e) (w 0x16e028801d00c6 0x14c01183050695 0xa5405f80c5027e 0x36c028805b0482))) (q (q (w 0x12c400e80df00c6 0x58c14d40238086 0x21da045c241010a 0x8c059c4ed015e) (w 0xd32011c4b1003a 0xdcc0288087058e 0x37c03180db0766 0x30601184b1003a)) (q (w 0x2ca08dc4ab1139 0x46c008824100b6 0x8c258801d00c6 0x5cc31140118182) (w 0x2cc021813f033a 0xc1417882ef0482 0x21414a8023010e 0x7406d80510022)))) (q (q (q (w 0x21414b80630962 0x18c06d80510022 0x7406f806300b2 0x12c405940118962) (w 0xc0407c802c803b 0x21bc01a88470ede 0x4425886ab003a 0x194a00ec06301b6)) (q (w 0xa8c15b87310042 0x102c1828083003a 0x14c393834b069e 0x12bc3348241052e) (w 0x18c008804500ea 0xa8c440401d81b6 0x1d402381970043 0xa0c04540238cd2))) (q (q (w 0x4d42cc886f008e 0x74011866900ea 0x36c03180110956 0x11c0108040803b) (w 0x36c03a801d047e 0x4603180110cd2 0x761c386ad096d 0x16a2010c05301a5)) (q (w 0x8e2bc858101e2 0x6bc0d881610319 0x13b421e83c4806b 0x40403a80f70546) (w 0x228a020c3f10022 0x592011c0110046 0x36c01180750042 0x6d2010c04107e2))))) (q (q (q (q (w 0x86010804100f6 0x10bc011c0c90c89 0x14c1f540418022 0x1640a1834b055a) (w 0x10742e0404380e2 0x7dc09f818f086a 0x22400680530176 0x1c406d86ef0696)) (q (w 0x84008884d00b2 0xdd400884b2801b 0x7c17782e9001a 0x50c14983c1055a) (w 0x11e1b985d6801b 0x10c1b780411099 0x4406d8047001a 0x3602c80710042))) (q (q (w 0x3428c836f005d 0x1c4010801101b6 0x1dbc07086d8801b 0x4400688b0805f) (w 0x10bc00d400d8042 0x3411787b50083 0x200a006c0110042 0x141044011820e)) (q (w 0x1ac2ea84ef0f26 0x11e0e982088043 0x13b2028c26d09d9 0x1c3c276405b82e2) (w 0x1d60d684ec80c7 0x26c13982f90101 0x1ee31d8629061e 0x13b2040c2bf09d9)))) (q (q (q (w 0xa242bd40838556 0x11e0358046810f 0x17cc2fa83590bfd 0x170a044c7dd0bee) (w 0x16e42e286610a6a 0x618380008117 0x1ee035807b0bf9 0x1f1a059c2610ac5)) (q (w 0x106426940bb806a 0x10cc31440c184c2 0xcbc00440f18602 0x41e370879281f3) (w 0x2ea08dc2670ca1 0xf2205dc14b022a 0x10ac32f411d80ba 0x12fc07e407780ee))) (q (q (w 0x19d426984fb104e 0x1f340a880f881fb 0xcc28584f50522 0x45c176825d04b6) (w 0x19542f781d30446 0x10f41e3839b0b9a 0x98408b40338136 0xcc32485e501f3)) (q (w 0x47407e40338136 0x1f7207ec09b04c2 0x47602e806b0186 0x18a42ef87450c55) (w 0xd9208fc6010be6 0x13b203bc62900ee 0x45207ec1a101fa 0x1f405d412180ba)))))) (q (q (q (q (q (w 0xbfc0ab853e8247 0x19ec12e82190cbe 0x13541e487c70856 0x48c013869900fa) (w 0x172c0a5809b07ea 0x22343cc88b28247 0x1f7431f887f03ae 0x52c18086650246)) (q (w 0x1f1a091c89f018e 0x1dc29a821900fa 0x219a03ec14b0c52 0xc3c1ab816f0be2) (w 0xf643d2807d0fba 0x18a4312819f0d52 0x1c7c42381231102 0x10a03ec5f90c6a))) (q (q (w 0x11da021c1190ea2 0x7c25280c503fa 0x10c1828369084a 0xe5418185890232) (w 0x96434887dd078e 0x45c311875b0b3e 0x17a439680eb00fe 0xcc18088a90136)) (q (w 0x1c0a00fc3f51152 0xd443a883c10086 0x16543f387dd0c56 0x45c0f980f90a6a) (w 0x18a42ef879101ea 0x17e404d801f0c4a 0x7e31a884700fa 0xce07e842f041d)))) (q (q (q (w 0x3f4021c4a90c55 0xce00f865d0066 0x26c2f480f9041d 0x10bc00f80330cba) (w 0x3e4021407d9152 0x26c03e86290bbe 0x131c00f80330cba 0x3bc00d8644803f)) (q (w 0x10bc4264033803e 0xcc00f80c70087 0x1fe21785f280fb 0x15742b68219088d) (w 0x15542a688170a1a 0x5bc226826103a2 0x12a41ec813d0c56 0x1e9427686290d52))) (q (q (w 0xc3c03f8431085e 0xcc00f800d0fba 0x18aa062c4c700fa 0x10bc254813d0166) (w 0x343ee807f0136 0x1f40628509098e 0x7e36d801f0066 0xce276817f0d51)) (q (w 0x5e00f8211002d 0x5a019c4310065 0x504349407d885e 0x30c34186c3068e) (w 0xd44311817f023a 0x1e440f985350fba 0x16ec314861b0bbe 0x5c01980c700fa))))) (q (q (q (q (w 0x5e00f810f003e 0x1b6a03ec1f30fb9 0x1afc4264017802e 0x188c07780c702be) (w 0x5e36d8017003e 0x14b200fc03d0175 0xacc189407f85a6 0xc0403980168167)) (q (w 0x30e10c87d28177 0x18a41ab80770fb9 0x1dc061853480ef 0x1de31486250296) (w 0xb141dc80a500fd 0x97c0a0805d0b56 0x13bc27c87cd103a 0x1dfc229407f83a6))) (q (q (w 0x4bc00484f10a9e 0x12e41dc84cf09b6 0x6f40df825b0fce 0x1fc282829101f6) (w 0x1e440e981f30fba 0x20f427680770bbe 0x189430e85c90c52 0x5c20683f50176)) (q (w 0x13b2004c4b30bf2 0x24423407f8d52 0x2ee05d86be8013 0x2405d80330c49) (w 0x177c081807c8067 0x18a430d86250066 0x5c00483dd0176 0xce21885fa8013)))) (q (q (q (w 0x1f6203ec06b0cdd 0x156412640098012 0x10bc05a81870cce 0x244063843d09da) (w 0x13cc24b40918ede 0x189409e862b0372 0xebc1d681050122 0x19741c68017072a)) (q (w 0x24600b8009081a 0x208205dc0410011 0x1b1c0e286ed0242 0x6ac013803d0366) (w 0x52c20b80c30dd2 0x189437b80c70d52 0x1452048c0910176 0xc841a540bb8cde))) (q (q (w 0x2ec02e886b06de 0x5c00485090446 0x1dac21f84948187 0x18ac28382610ade) (w 0x18942ef811f027a 0x2432e84a90186 0x22061c0911156 0x88c05d40c58952)) (q (w 0x18aa05dc50900d6 0x2ec2ef879100fa 0x30c3ee865d018a 0xc6203ec0911156) (w 0xdda048c3dd105a 0x1f404884a9064a 0x2636d8009002e 0x31c42680ef0d7d))))))) (q (q (q (q (q (q (w 0x264004407d8012 0x2361d7808c8123 0x36c04680910f69 0xeac06380e10ede) (w 0x1b6c03e80170012 0x10cc07886648013 0x1f60048622802f 0xbfc01b835f00bd)) (q (w 0x139c023403785fa 0x25c2778021004a 0x74c147809d0a0a 0x9603e85d08043) (w 0x126202bc07100ad 0x51202fc389059a 0x5400040718476 0x56416838e8003))) (q (q (w 0x173a03ec7ab1001 0xc4273408d808a 0xc3415d800b05c2 0x14ec08d8343079e) (w 0x1b1429b804702a6 0x13542ea867b0982 0x74c03587930e92 0x1c36582088017)) (q (w 0x4f423f4005800a 0x1354221867b0956 0x172431280010ec6 0xfd4005800504a6) (w 0xf342be806b03a6 0xd5c4554001907a 0x63ee808d0002 0x17cc2ed85f504a5)))) (q (q (q (w 0x1f7402283cd0002 0x1644a86288003 0x1f2a000c001016d 0x1c7c2b387bb09ee) (w 0x15a003c3cd0906 0x2e19080a50272 0x165429c80318ede 0x5ac00084ab0c56)) (q (w 0x142403083cd0afa 0x4bc2454057808a 0x1ca01bc545006e 0x15e02b8061885e) (w 0x1d24005c00b0051 0x9c0058006811b 0x18ac29c876f011a 0x20f427684ab016a))) (q (q (w 0x11428481d30002 0x15c1e6857d02d6 0x98c0c08494800f 0x134c09584fb0ade) (w 0xdc17b80cd0e92 0x10bc2e5864b0cce 0xfd42be8057000e 0x12ac05a87a5079a)) (q (w 0x5ac022850903a6 0xd940098030800f 0x12ac30e85c90c56 0x184022850903a6) (w 0x19740b58001000e 0x1142844001816e 0x18942af862a800f 0x15f425580ff078e))))) (q (q (q (q (w 0x4263809b079a 0x4e1ab807a8017 0xd9400e830b0ce1 0x3fc1e386290c56) (w 0xd4400987dd0956 0x1c04d81d30016 0x2e32e8001098e 0x1d8c2dd842f0421)) (q (w 0x1f7400b854109b2 0x31c31180ff02d2 0x400580070956 0x43c4234001816e) (w 0x62578000800f 0x1902005c3a30d69 0xe3c05f804f052a 0x3c315855f072a))) (q (q (w 0xd5c10284ab00b2 0x18a42d580a50b2a 0x38c0748019085e 0x31c4238623015e) (w 0x400687dd01b6 0x1ab42c8400f895e 0x12ac05a80ff08a2 0x1f7402285090136)) (q (w 0x12bc42384c7001a 0x12c4000800f0cba 0x1a8402480ce801f 0x14440a3856b0536) (w 0x72c25784ab0ede 0x20f407180af09da 0x36c0bf88470c46 0x12c40078001001a)))) (q (q (q (w 0x3e3ef80018ba2 0x1ca009c0010fc9 0x15f200ec4e1103e 0x1cc00e85a101b2) (w 0x20f427684e10156 0x12bc00984ab01ce 0x18a2009c8470ba2 0x10bc3b7862b0b0a)) (q (w 0x131c32e803f0212 0x400984ab0fca 0xd5c03e8864803b 0x5e00b861907da) (w 0x153426380b508a1 0x1f7404480170a6e 0x12bc00984ab003a 0xc843384013908e))) (q (q (w 0x13dc0148206802f 0x5042a0805d00da 0x100421780f101a6 0x29c068882d0fba) (w 0x5fc0b584ab01fe 0x12bc00785d1108e 0x1142db86230026 0x44c00740018002)) (q (w 0x72c27640018002 0x760b984ec8027 0x13b2014c17709d9 0x6c427640318356) (w 0x13e0a584ec806f 0x13b201dc03b09d9 0x51c27640578352 0x1860e484ec80b3)))))) (q (q (q (q (q (w 0x13b203dc71109d9 0x1fec276407d8e52 0x23631e84ec8113 0x13b2048c6e909d9) (w 0x102427640978ff2 0x2ae3c684ec8133 0x13b205bc22509d9 0x18fc27640bb8afe)) (q (w 0x30e3ff84ec817f 0x13b2062c89309d9 0x17ac27640c78e0e 0x3660cd84ec819f) (w 0x13b2070c8a109d9 0x1fb427640e384a2 0x3ae1f284ec81d3 0x13b2078c8b709d9))) (q (q (w 0x9e4276406f80de 0x27e04f84ec81eb 0x13b2033c06709d9 0x20642764035806a) (w 0x40e08a84ec81f3 0x13b2016c02d09d9 0x7c2764109842a 0x1c603884ec803f)) (q (w 0x1f7203bc07709d9 0x198c057400d801a 0x3c00080db107a 0x1f64000c4b1108e) (w 0x2be08684e0801f 0x272086c11109c1 0x1104375409d888a 0xec3ab410f888a)))) (q (q (q (w 0x36c27082370202 0x11c0d187848227 0x130c26085050f26 0x11e27f84fd09f2) (w 0x45611080650cdd 0x46614686bd0a61 0x17142df83570115 0x174400487de8117)) (q (w 0x4438f411b8002 0x47e42d88468023 0x189204ac095022d 0x31408f853501ba) (w 0x4445582230e3e 0x46c07387d9108e 0xfa008c5d10002 0x22c42388ab03e6))) (q (q (w 0x400487dd0fb2 0x4600882010ba2 0x174400080090db1 0x37608588028117) (w 0x131c45585850995 0x12a432e80dd0ede 0x442e8808b01ce 0x284385838e81bb)) (q (w 0x1652050c10b075e 0x17403280d30222 0x16ac08b8125011e 0x104032c2230fce) (w 0x45e3ee80a11156 0x142f684a90995 0x16c440940059156 0x14217859f10aa))))) (q (q (q (q (w 0x42c45584c7065a 0x2542d940058402 0x131c032842f0d22 0x22aa002c0051156) (w 0x1b6c08b80050446 0x44000808b0cba 0xa2a002c0dd0fba 0x5b40d982490d4a)) (q (w 0x211a008c0370d2a 0x22c00080658172 0x1f8c4514095800a 0x28426384a9016a) (w 0x228a050c8ab065a 0x3763b7810d01e6 0x2d4265855b0edd 0x374263830f0952))) (q (q (w 0x25432e86db0142 0x3406d80010116 0x2f44024005800a 0x17440048005001b) (w 0x2e443b40058002 0x62402a87768117 0x30c2008059027e 0x29c36c405987ba)) (q (w 0x174400280010012 0x16600285d100b2 0x16400080090019 0x7d40af40098ba2) (w 0x174400283dd0966 0x129c002c0010012 0x36057871e8013 0x21c32583010c39)))) (q (q (q (w 0x92410f812d0042 0x103407780470232 0x228a010c26103a6 0x1b640898115001a) (w 0x132c32e86db0042 0x241fa8001108e 0x3641e87dd0ba2 0x79c4518375002d)) (q (w 0x132c32e86db0db2 0x1744002800101ce 0x272006c00d0012 0x3fc07680030136) (w 0x211c26586db0db2 0x17e42068001098e 0x21bc3b740038012 0x2e08a800b1146))) (q (q (w 0x4414681410f9d 0x31401d88a30442 0x3ac26582610e3e 0x2c265401183a6) (w 0x1f743ec84c7061e 0x17e400181d30022 0xe00485d10002 0x1b62005c0010db5)) (q (w 0x194005884701de 0xe00680010006 0x199c31c81a10b85 0x401984310c1a) (w 0x8a004c0bd0012 0x2404580010862 0x12b400680030002 0xc742354003800a)))))))) (q (q (q (q (q (q (w 0x1bac22281848013 0x741ca86e30842 0xc94422813f002a 0x1f6404c83dd0996) (w 0xc00284a70cba 0x19d2005c0010ba2 0x1c26384cb0182 0x129c00087d90016)) (q (w 0x1b6432e811d000a 0x1e41e85d10006 0x111436f886f077d 0x1a5c39e83950796) (w 0x211c217882d064a 0x1b8a005c4cb04c2 0x64c00e82d505d6 0x344004800b0876))) (q (q (w 0x2642fc87d9014e 0x141ee84a70002 0x1e00380030ba2 0x1a004c0010fad) (w 0x1e00284ad107a 0x1c00087db1099 0x2c07788468017 0x8da005c0070db2)) (q (w 0x20b405b80d300da 0xc2e880010016 0x14256800701b6 0xea40874003907a) (w 0xe0018622800b 0x8cc1d340078382 0x1c40488695031a 0x4241fe400b809e)))) (q (q (q (w 0x943ef400d8542 0x5625380118002 0xe200bc0030a11 0x7608480a50166) (w 0x7c08180bf027d 0x9c005401f809e 0x7400f805d019a 0x6e43b785050baa)) (q (w 0x131c1308071000a 0x174432e86d901fa 0x174407e84c700e6 0x132c32e86d9108e) (w 0x540088017001e 0x4600181ea800b 0x174407e85a7098d 0x3c265865d0db2))) (q (q (w 0x20f400a80050022 0x10b431040058c46 0xc04004801100ee 0x173a004c005007e) (w 0xc1c016400f8006 0x142e8842f0016 0x1401f800f0012 0x1b62002c83d108e)) (q (w 0x1972004c001004a 0x4140dc85051062 0x91c044816d0952 0x2c4081811103a2) (w 0x41d380790fe6 0x174442983ff009e 0xfc0028009000e 0x20f400284ad0012))))) (q (q (q (q (w 0x36c02787f2800b 0x142400485d1107a 0x562003c003000a 0x1400380430192) (w 0x2600384ad0002 0x402005c23d0e41 0x2e06d800b0532 0x400584c901ed)) (q (w 0x12b4001850901b6 0x600280070012 0xa4000400384d6 0x1e0568000800b) (w 0x2004c0a90001 0x954000400b8146 0x4612b8000801f 0x200ac05b0001))) (q (q (w 0x9d4000401784ee 0x7e2718000803b 0x2010c77d0001 0x23400040238f0e) (w 0xa60318000804b 0x2016c4a30001 0x25c0004033902a 0xfe37c80008073)) (q (w 0x2021c0ab0001 0x2ec00040478e66 0x16e1ef800080b3 0x202ec4050001) (w 0x874000406380ea 0x146028800080cb 0x2036c2390001 0x31c00040738c2e)))) (q (q (q (w 0x1de3fe800080eb 0x203cc1db0001 0x384000408781b2 0x23607180008117) (w 0x2048c4490001 0x1bc000409581e2 0x25e06a800080df 0x204cc1df0001)) (q (w 0x20400040838106 0x26e0ba80008103 0x204ec0f50001 0x1ec09f400180ce) (w 0x16e2014c0910052 0x136414785dd0ec6 0x2c06f40678a1a 0x4fc11987d280f7))) (q (q (w 0x15e038801500ae 0x5e09f80170065 0xc2019c22300c9 0x188a032c16302ba) (w 0x1431140a180b6 0x21604280e48147 0x3e40488051027d 0x29e05180a58ba2)) (q (w 0x5c03e80610079 0x28c04880830ba2 0x1b3c0498604802f 0x127a035c0d700d6) (w 0xb2c2c580a9885e 0x2ae38e838f07a6 0x1b643ee806b0a11 0xd3c259801b0156)))))) (q (q (q (q (q (w 0x1dbc018814107f2 0x91409f809b032a 0x20c01388ab03a2 0x24402a805904b2) (w 0x5c043804d0092 0x174405080a3014e 0x6e030807c802f 0x1744041803d002e)) (q (w 0x24409f40178146 0x5c311406b80ee 0x13140208570802f 0x24432986d90136) (w 0xba020c06b010e 0x24409f860b003a 0x29c0518041001e 0x134042402f802e))) (q (q (w 0x22403280610092 0x5c06d802f00fa 0x28c05085d1014e 0x168c1d186f0802f) (w 0x19842de85c70df6 0x88c083402f8b72 0x12600380168083 0x1f4030803d00c5)) (q (w 0x1b6c34f803280c3 0xce0a085091156 0x12401280730045 0x18e2e880a300c2) (w 0xe02880030ca5 0x141428480fb0db5 0x9c45580cb0baa 0x14c1a74037806e)))) (q (q (q (w 0x23c01b85e10096 0x17440308003005e 0x5c051800b004a 0x14e031804904b2) (w 0x22ac28480410db5 0x16d2020c7dd004e 0x6cc0338533085e 0xdc0a0804100ea)) (q (w 0xbc02987dd0056 0x9404782590006 0x28c030800b0092 0x8c03185d1002e) (w 0x1ea012c6230146 0xc14d80130962 0x3e402880870072 0xe06d85d10956))) (q (q (w 0x5c001800b1161 0x431180250146 0x1404c808c8007 0x1744001807f0542) (w 0xf7437f806c8027 0x1744001807f0026 0x123c10c80a88007 0x2fc1e583f7066e)) (q (w 0x21c00d813f00ba 0x112c0fd82d7007a 0x154013838f0e7a 0x12b4026801903a2) (w 0x244008800f0052 0x28c2e88003094e 0x4e00e800e8023 0x202007c05d001d))))) (q (q (q (q (w 0x24c2814017904a 0x5e00b85e3061e 0x188c04d809d027d 0x5c3ef40198022) (w 0x5042f0834f0fba 0x9c3df85ad0062 0x15402684ad0ede 0x16c041805903a2)) (q (w 0xc25384af010e 0x188c00c80110146 0x17a008c0a30122 0x141428386b10ade) (w 0x9a43128445051e 0x131c265884700d2 0x16b404787d90fbe 0x129c25784ad0ede))) (q (q (w 0x44003800b0c46 0x4fa003c0a30006 0x115428c809b0036 0x12bc02d804d095a) (w 0x12b425785708023 0x4415080cf001e 0x174400180a3000e 0x12bc00588ae801f)) (q (w 0x3c00180070017 0x1c00580a30122 0x1efa003c0010006 0x11402d8059005a) (w 0x129c0388031001a 0x8cc01a8057008e 0x1744001804f0fa6 0x12c0454003800e)))) (q (q (q (w 0xe2e880070006 0x3a425887050c85 0x17440028015027e 0x1e2002c0a50006) (w 0x1744002813b00de 0x1bc00040058006 0x1e00185d1002a 0x6540e880330061)) (q (w 0x25404b802300b6 0x17440018005000e 0x15e4305400b8c46 0x3dc026805b003e) (w 0x2c06d80b701a6 0x1404a80970026 0x8400185d1000e 0x240014005800e))) (q (w 0xc0048004800f 0x2601d803e800b 0x25c00486f50009 0x42e88003012a) (w 0x1c02183ee8003 0x40278003012a 0xc000809f0ba2 0x83d0ba2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h67 h69 h73 h95 h103 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2476105 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1341,(R (R Z2646 u119 119) u123 123),(R Z4067 u103 103)⟩,⟨Z565,Z1548,(R (R Z3093 u59 59) u64 64),Z565⟩,⟨Z796,(R u40 Z2019 40),Z3596,Z796⟩,⟨(R u18 Z1083 18),Z2270,Z3903,(R u18 Z1083 18)⟩⟩,⟨⟨Z289,Z1400,Z2753,(R Z4108 u103 103)⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),(R u128 Z3219 128),Z648⟩,⟨Z818,(R u73 Z2103 73),Z3716,Z818⟩,⟨(R u55 Z1133 55),Z2337,Z3938,(R u55 Z1133 55)⟩⟩,⟨⟨Z391,Z1437,(R u55 (R u40 Z2862 40) 55),Z4135⟩,⟨Z721,(R u40 (R u34 Z1811 34) 40),Z3333,Z721⟩,⟨Z917,(R (R Z2193 u47 47) u59 59),Z3764,Z917⟩,⟨Z1202,Z2374,Z3976,Z1202⟩⟩,⟨⟨Z518,Z1504,Z2969,Z4161⟩,⟨Z780,(R u40 (R u34 Z1916 34) 40),Z3495,Z780⟩,⟨(R u82 Z1007 82),Z2236,Z3860,(R u82 Z1007 82)⟩,⟨Z1274,(R (R Z2538 u81 81) u97 97),Z4039,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1367 u31 31) u59 59),Z2682,Z4072⟩,⟨Z614,Z1617,(R u128 Z3109 128),Z614⟩,⟨Z806,(R u40 Z2034 40),Z3616,Z806⟩,⟨(R u18 Z1094 18),(R (R Z2300 u47 47) u61 61),(R Z3914 u120 120),(R u18 Z1094 18)⟩⟩,⟨⟨Z302,Z1406,(R Z2805 u120 120),(R Z4112 u103 103)⟩,⟨(R u73 Z656 73),(R u98 Z1737 98),(R u128 (R u127 Z3293 127) 128),(R u73 Z656 73)⟩,⟨Z829,(R u34 Z2125 34),Z3724,Z829⟩,⟨Z1167,Z2345,Z3946,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1469 u31 31) u61 61),(R u40 Z2875 40),Z4140⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1839 98),Z3385,(R (R Z747 u31 31) u47 47)⟩,⟨Z952,(R (R Z2217 u111 111) u123 123),Z3813,Z952⟩,⟨Z1214,Z2380,(R Z3993 u103 103),Z1214⟩⟩,⟨⟨Z530,Z1516,Z2992,Z4167⟩,⟨Z784,(R u98 Z1936 98),Z3521,Z784⟩,⟨(R u82 Z1011 82),Z2253,Z3866,(R u82 Z1011 82)⟩,⟨(R u18 Z1297 18),(R u34 (R u18 Z2560 18) 34),(R Z4046 u120 120),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1389 u95 95) u123 123),(R u55 Z2712 55),Z4078⟩,⟨Z621,(R (R Z1631 u31 31) u64 64),Z3177,Z621⟩,⟨Z810,(R Z2088 u9 9),Z3632,Z810⟩,⟨(R u82 Z1108 82),(R (R Z2326 u111 111) u125 125),Z3923,(R u82 Z1108 82)⟩⟩,⟨⟨Z314,Z1423,(R u63 (R u55 Z2815 55) 63),(R Z4120 u120 120)⟩,⟨Z695,Z1754,(R u128 (R u127 Z3300 127) 128),Z695⟩,⟨(R u18 Z894 18),(R u98 Z2145 98),Z3739,(R u18 Z894 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2361,Z3956,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1495 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z4149⟩,⟨(R Z771 u95 95),Z1875,Z3460,(R Z771 u95 95)⟩,⟨(R u18 Z971 18),Z2223,Z3837,(R u18 Z971 18)⟩,⟨Z1235,(R u128 Z2473 128),Z4019,Z1235⟩⟩,⟨⟨(R u73 Z542 73),Z1532,Z2998,(R u73 Z542 73)⟩,⟨Z788,(R u98 Z1949 98),Z3574,Z788⟩,⟨Z1051,Z2257,Z3875,Z1051⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2586 82) 98),Z4050,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1394,(R (R Z2747 u119 119) u125 125),(R Z4104 u103 103)⟩,⟨Z633,(R u128 Z1651 128),(R (R Z3201 u61 61) u64 64),Z633⟩,⟨Z814,Z2096,Z3670,Z814⟩,⟨(R u82 Z1119 82),Z2331,Z3930,(R u82 Z1119 82)⟩⟩,⟨⟨Z323,Z1428,(R u63 (R u55 Z2823 55) 63),(R Z4129 u120 120)⟩,⟨Z717,Z1799,Z3321,Z717⟩,⟨(R u82 Z909 82),(R u98 Z2157 98),Z3759,(R u82 Z909 82)⟩,⟨Z1191,Z2365,Z3966,Z1191⟩⟩,⟨⟨(R u73 Z486 73),Z1500,(R (R Z2961 u123 123) u125 125),Z4153⟩,⟨(R (R Z776 u95 95) u111 111),Z1905,Z3467,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z997 82),Z2230,Z3849,(R u82 Z997 82)⟩,⟨(R u73 Z1267 73),Z2488,(R Z4030 u120 120),(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 Z550 73),Z1536,Z3016,(R u73 Z550 73)⟩,⟨Z792,(R u55 Z1970 55),Z3589,Z792⟩,⟨(R (R Z1070 u69 69) u81 81),Z2265,Z3896,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),Z2636,Z4056,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1363 u31 31) u59 59),Z2647,Z4068⟩,⟨Z611,Z1551,(R (R Z3094 u59 59) u64 64),Z611⟩,⟨Z797,(R u40 Z2020 40),Z3613,Z797⟩,⟨(R u18 Z1087 18),Z2275,(R Z3906 u103 103),(R u18 Z1087 18)⟩⟩,⟨⟨Z293,Z1401,Z2776,(R Z4109 u103 103)⟩,⟨(R u73 Z650 73),(R u34 (R Z1729 u2 2) 34),Z3222,(R u73 Z650 73)⟩,⟨Z819,(R u73 Z2106 73),Z3718,Z819⟩,⟨Z1135,Z2339,Z3940,Z1135⟩⟩,⟨⟨(R Z405 u104 104),Z1439,(R u55 (R u40 Z2865 40) 55),Z4136⟩,⟨Z722,(R u98 Z1827 98),Z3337,Z722⟩,⟨Z940,(R (R Z2195 u47 47) u59 59),Z3765,Z940⟩,⟨Z1205,Z2375,(R Z3977 u120 120),Z1205⟩⟩,⟨⟨Z519,Z1509,Z2989,(R Z4162 u120 120)⟩,⟨Z781,(R u40 (R u34 Z1917 34) 40),Z3496,Z781⟩,⟨(R u82 Z1008 82),Z2241,Z3861,(R u82 Z1008 82)⟩,⟨(R u73 Z1277 73),(R (R Z2539 u81 81) u97 97),Z4040,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1369,(R Z2699 u120 120),Z4074⟩,⟨Z615,(R (R Z1628 u31 31) u64 64),(R u128 Z3115 128),Z615⟩,⟨Z807,Z2064,Z3618,Z807⟩,⟨(R u18 Z1095 18),(R (R Z2302 u47 47) u61 61),Z3918,(R u18 Z1095 18)⟩⟩,⟨⟨Z305,Z1411,(R u63 (R u55 Z2808 55) 63),(R Z4113 u103 103)⟩,⟨(R u73 Z657 73),(R u98 Z1739 98),(R u128 (R u127 Z3294 127) 128),(R u73 Z657 73)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2131 34),Z3733,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2357,(R Z3949 u103 103),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1470 u31 31) u61 61),Z2912,(R Z4145 u120 120)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1840 98),Z3452,(R (R Z748 u31 31) u47 47)⟩,⟨Z961,(R (R Z2219 u111 111) u123 123),Z3816,Z961⟩,⟨Z1216,Z2381,(R Z4009 u120 120),Z1216⟩⟩,⟨⟨Z531,Z1527,Z2994,Z531⟩,⟨Z785,(R u98 Z1937 98),Z3525,Z785⟩,⟨(R u82 Z1012 82),Z2254,Z3868,(R u82 Z1012 82)⟩,⟨(R u18 Z1302 18),(R u34 (R u18 Z2561 18) 34),Z4047,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z1390 u95 95) u123 123),(R u55 Z2716 55),(R Z4079 u103 103)⟩,⟨Z622,(R Z1632 u64 64),(R (R Z3198 u61 61) u64 64),Z622⟩,⟨Z811,Z2091,Z3635,Z811⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3925,(R u82 Z1109 82)⟩⟩,⟨⟨Z315,Z1424,(R u63 (R u55 Z2817 55) 63),Z4122⟩,⟨Z707,Z1780,(R u128 (R Z3316 u120 120) 128),Z707⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2148 98),Z3741,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2362,(R Z3957 u120 120),Z1182⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1496 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z4150⟩,⟨(R (R Z773 u95 95) u111 111),Z1886,Z3462,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z972 18),Z2224,Z3840,(R u18 Z972 18)⟩,⟨Z1248,(R u128 Z2477 128),(R Z4022 u103 103),Z1248⟩⟩,⟨⟨Z544,Z1533,Z3001,Z544⟩,⟨Z789,(R u55 (R u40 Z1961 40) 55),Z3575,Z789⟩,⟨Z1053,Z2258,Z3879,Z1053⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),(R Z4053 u103 103),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1395,(R (R Z2748 u119 119) u125 125),(R Z4105 u103 103)⟩,⟨Z634,(R Z1653 u95 95),(R u128 Z3215 128),Z634⟩,⟨Z815,(R u73 Z2097 73),Z3691,Z815⟩,⟨(R u82 Z1120 82),Z2332,Z3931,(R u82 Z1120 82)⟩⟩,⟨⟨Z334,Z1429,(R u63 (R u55 Z2824 55) 63),Z4131⟩,⟨Z718,(R u40 (R u34 Z1800 34) 40),Z3325,Z718⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3760,(R u82 Z910 82)⟩,⟨Z1192,Z2368,(R Z3969 u103 103),Z1192⟩⟩,⟨⟨Z497,Z1501,(R (R Z2964 u123 123) u125 125),(R Z4154 u120 120)⟩,⟨Z777,(R u40 (R u34 Z1906 34) 40),Z3488,Z777⟩,⟨(R u82 Z998 82),Z2231,Z3854,(R u82 Z998 82)⟩,⟨Z1268,Z2511,Z4034,Z1268⟩⟩,⟨⟨(R u73 Z551 73),Z1538,Z3017,(R u73 Z551 73)⟩,⟨Z793,(R u55 Z1974 55),Z3591,Z793⟩,⟨(R (R Z1074 u69 69) u81 81),Z2267,Z3897,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1332 82),(R (R Z2641 u119 119) u123 123),(R Z4061 u120 120),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1364 u31 31) u59 59),Z2670,Z4069⟩,⟨Z612,Z1552,(R (R Z3096 u59 59) u64 64),Z612⟩,⟨Z804,(R u40 Z2021 40),Z3614,Z804⟩,⟨(R u18 Z1088 18),(R (R Z2297 u47 47) u61 61),Z3909,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1403,Z2787,(R (R Z4110 u103 103) u120 120)⟩,⟨(R u73 Z651 73),(R u98 Z1735 98),(R Z3228 u125 125),(R u73 Z651 73)⟩,⟨Z820,(R u73 Z2109 73),Z3719,Z820⟩,⟨(R u55 Z1139 55),Z2341,Z3944,(R u55 Z1139 55)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1442,(R u55 (R u40 Z2869 40) 55),(R Z4137 u120 120)⟩,⟨Z723,(R u98 Z1828 98),Z3339,Z723⟩,⟨Z948,(R (R Z2196 u47 47) u59 59),Z3774,Z948⟩,⟨Z1211,Z2376,Z3979,Z1211⟩⟩,⟨⟨Z522,Z1510,Z2990,(R Z4163 u120 120)⟩,⟨Z782,(R u40 (R u34 Z1918 34) 40),Z3498,Z782⟩,⟨(R u82 Z1009 82),Z2242,Z3863,(R u82 Z1009 82)⟩,⟨(R u73 Z1280 73),(R u34 (R u18 Z2551 18) 34),Z4041,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨Z184,Z1370,Z2700,(R Z4075 u120 120)⟩,⟨Z617,(R (R Z1629 u31 31) u64 64),(R u128 Z3116 128),Z617⟩,⟨Z808,Z2067,Z3619,Z808⟩,⟨(R u82 Z1103 82),(R (R Z2323 u111 111) u125 125),Z3919,(R u82 Z1103 82)⟩⟩,⟨⟨Z308,Z1413,(R u63 (R u55 Z2811 55) 63),Z4115⟩,⟨(R u73 Z663 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 (R u127 Z3296 127) 128),(R u73 Z663 73)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2132 34),Z3735,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2358,Z3951,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1471 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),(R Z4146 u120 120)⟩,⟨(R (R Z749 u31 31) u47 47),Z1852,Z3456,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2221 u111 111) u123 123),Z3833,(R (R Z964 u67 67) u81 81)⟩,⟨Z1222,Z2435,Z4015,Z1222⟩⟩,⟨⟨(R u73 Z539 73),Z1528,Z2995,(R u73 Z539 73)⟩,⟨Z786,(R u98 Z1938 98),Z3546,Z786⟩,⟨Z1023,Z2255,Z3873,Z1023⟩,⟨(R u18 Z1303 18),(R u98 (R u82 Z2577 82) 98),Z4048,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1392 u95 95) u123 123),Z2736,(R Z4095 u120 120)⟩,⟨Z628,(R u128 Z1645 128),(R (R Z3199 u61 61) u64 64),Z628⟩,⟨Z812,Z2093,Z3639,Z812⟩,⟨(R u82 Z1113 82),Z2329,(R Z3928 u103 103),(R u82 Z1113 82)⟩⟩,⟨⟨Z317,Z1425,(R u63 (R u55 Z2820 55) 63),Z4124⟩,⟨Z713,(R (R (R Z1794 u67 67) u97 97) u103 103),Z3317,Z713⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3756,(R u82 Z906 82)⟩,⟨Z1184,Z2363,Z3960,Z1184⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1497 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4151⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R Z1900 u69 69) u97 97) u103 103),Z3463,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z981 18),Z2228,Z3841,(R u18 Z981 18)⟩,⟨Z1262,(R u128 Z2480 128),Z4028,Z1262⟩⟩,⟨⟨Z545,Z1534,Z3012,Z545⟩,⟨Z790,(R u55 (R u40 Z1964 40) 55),Z3578,Z790⟩,⟨Z1058,Z2259,Z3881,Z1058⟩,⟨(R u82 Z1323 82),Z2594,Z4054,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z287,Z1398,(R (R Z2750 u119 119) u125 125),(R Z4106 u103 103)⟩,⟨(R u73 Z645 73),(R u34 (R u1 Z1666 1) 34),(R u128 Z3216 128),(R u73 Z645 73)⟩,⟨Z816,(R u73 Z2100 73),Z3697,Z816⟩,⟨Z1126,Z2333,Z3933,Z1126⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z1430,(R u63 (R u55 Z2826 55) 63),Z4132⟩,⟨Z719,(R u34 Z1802 34),Z3327,Z719⟩,⟨(R u82 Z914 82),Z2170,Z3762,(R u82 Z914 82)⟩,⟨Z1197,Z2370,Z3971,Z1197⟩⟩,⟨⟨Z512,Z1502,Z2965,(R Z4158 u120 120)⟩,⟨Z778,(R u34 Z1910 34),Z3489,Z778⟩,⟨(R u82 Z999 82),Z2233,Z3858,(R u82 Z999 82)⟩,⟨(R u73 Z1271 73),Z2525,Z4035,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 Z554 73),Z1540,Z3071,(R u73 Z554 73)⟩,⟨Z794,(R u40 Z2013 40),Z3593,Z794⟩,⟨(R u18 Z1077 18),Z2268,Z3900,(R u18 Z1077 18)⟩,⟨(R u82 Z1334 82),(R (R Z2642 u119 119) u123 123),Z4063,(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1366 u31 31) u59 59),Z2681,Z4070⟩,⟨Z613,Z1606,(R u128 Z3108 128),Z613⟩,⟨Z805,(R u40 Z2031 40),Z3615,Z805⟩,⟨(R u18 Z1089 18),(R (R Z2299 u47 47) u61 61),Z3911,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1404,Z2788,(R Z4111 u103 103)⟩,⟨Z654,(R u98 Z1736 98),(R u128 (R u127 Z3291 127) 128),Z654⟩,⟨Z821,Z2117,Z3722,Z821⟩,⟨(R u55 Z1145 55),Z2343,Z3945,(R u55 Z1145 55)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1446,Z2872,Z4139⟩,⟨Z724,(R u98 Z1829 98),Z3341,Z724⟩,⟨Z950,Z2211,Z3794,Z950⟩,⟨Z1213,Z2377,Z3980,Z1213⟩⟩,⟨⟨Z529,Z1513,Z2991,(R Z4164 u120 120)⟩,⟨Z783,(R u34 Z1924 34),Z3505,Z783⟩,⟨(R u82 Z1010 82),Z2250,Z3864,(R u82 Z1010 82)⟩,⟨(R Z1283 u81 81),(R u34 (R u18 Z2557 18) 34),Z4043,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨Z185,Z1375,(R u55 Z2703 55),Z4077⟩,⟨Z618,(R (R Z1630 u31 31) u64 64),(R Z3121 u123 123),Z618⟩,⟨Z809,Z2076,Z3620,Z809⟩,⟨(R u82 Z1107 82),(R (R Z2325 u111 111) u125 125),Z3922,(R u82 Z1107 82)⟩⟩,⟨⟨Z309,Z1421,(R u63 (R u55 Z2814 55) 63),Z4117⟩,⟨Z694,Z1746,(R u128 (R u127 Z3297 127) 128),Z694⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2137 34),Z3737,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2359,Z3952,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1473 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z4148⟩,⟨(R (R Z750 u31 31) u47 47),Z1866,Z3458,(R (R Z750 u31 31) u47 47)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2222 u111 111) u123 123),Z3835,(R (R Z966 u67 67) u81 81)⟩,⟨Z1225,(R (R Z2458 u47 47) u64 64),Z4017,Z1225⟩⟩,⟨⟨(R u73 Z541 73),Z1529,Z2997,(R u73 Z541 73)⟩,⟨Z787,(R u98 Z1948 98),Z3572,Z787⟩,⟨Z1046,Z2256,Z3874,Z1046⟩,⟨(R u18 Z1306 18),(R u98 (R u82 Z2583 82) 98),Z4049,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),Z2745,(R Z4103 u103 103)⟩,⟨Z632,(R u128 Z1650 128),(R (R Z3200 u61 61) u64 64),Z632⟩,⟨Z813,(R u73 Z2094 73),Z3641,Z813⟩,⟨(R u82 Z1114 82),Z2330,Z3929,(R u82 Z1114 82)⟩⟩,⟨⟨Z320,Z1426,(R u63 (R u55 Z2821 55) 63),Z4128⟩,⟨Z715,(R (R (R Z1795 u67 67) u97 97) u103 103),Z3318,Z715⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3758,(R u82 Z907 82)⟩,⟨Z1190,Z2364,Z3964,Z1190⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1499 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4152⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z1901 u69 69) u97 97) u103 103),Z3465,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z983 18),Z2229,Z3848,(R u18 Z983 18)⟩,⟨(R u73 Z1264 73),(R (R Z2483 u104 104) u111 111),Z4029,(R u73 Z1264 73)⟩⟩,⟨⟨Z548,Z1535,Z3015,Z548⟩,⟨Z791,(R u55 (R u40 Z1968 40) 55),Z3579,Z791⟩,⟨Z1064,Z2262,Z3895,Z1064⟩,⟨(R u82 Z1325 82),Z2624,Z4055,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z288,Z1399,(R (R Z2752 u119 119) u125 125),(R Z4107 u103 103)⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),(R u128 Z3217 128),Z647⟩,⟨Z817,Z2102,Z3706,Z817⟩,⟨Z1129,Z2335,(R Z3936 u120 120),Z1129⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z1432,(R u55 Z2860 55),Z4134⟩,⟨Z720,(R u40 (R u34 Z1810 34) 40),Z3328,Z720⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2191 u47 47) u59 59),Z3763,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1200,Z2371,Z3972,Z1200⟩⟩,⟨⟨Z517,Z1503,Z2966,Z4160⟩,⟨Z779,(R u34 Z1911 34),Z3491,Z779⟩,⟨(R u82 Z1000 82),Z2235,Z3859,(R u82 Z1000 82)⟩,⟨(R u73 Z1273 73),(R (R Z2537 u81 81) u97 97),(R Z4038 u103 103),(R u73 Z1273 73)⟩⟩,⟨⟨Z557,Z1542,(R (R Z3092 u59 59) u64 64),Z557⟩,⟨Z795,(R u40 Z2016 40),Z3595,Z795⟩,⟨(R u18 Z1081 18),Z2269,Z3901,(R u18 Z1081 18)⟩,⟨Z1337,(R (R Z2645 u119 119) u123 123),Z4064,Z1337⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
