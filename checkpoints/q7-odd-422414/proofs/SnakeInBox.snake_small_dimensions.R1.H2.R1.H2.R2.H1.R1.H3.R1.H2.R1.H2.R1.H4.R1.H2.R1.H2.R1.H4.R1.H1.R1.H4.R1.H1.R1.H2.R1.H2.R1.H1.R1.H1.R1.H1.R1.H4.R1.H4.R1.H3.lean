import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113260301500446) (lf 90119) (lf 90119)) (lf 106113677910169) (lf 56630151028807) (lf 1990771)) (node (node (lf 25840603766799) (lf 113262583201856) (lf 25840603766799) (lf 25840603766799)) (lf 15637749897) (lf 114912858300615) (lf 3293443)) (node (lf 10403111059) (lf 106114751766673) (lf 1540279456911474758) (lf 3178821)) (node (lf 102814874558611) (lf 66524816023577) (lf 1876195) (lf 3449251))) (node (node (node (lf 2617434119) (lf 1335363) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 1035945575462789254) (lf 1099011914909499570)) (node (node (lf 96217938927759) (lf 15369617486) (lf 96217938927759) (lf 96217938927759)) (lf 7315234859) (lf 7583965201) (lf 3490073)) (node (lf 47832447000599) (lf 63225610002451) (lf 5973401625) (lf 3539279)) (node (lf 10478164982626875818004) (lf 1531963) (lf 1044962122311188646) (lf 95667175669776))) (node (node (node (lf 110510650499207) (lf 105564793733166) (lf 110510650499207) (lf 110510650499207)) (lf 30239724199943) (lf 14027399305) (lf 1990887)) (node (node (lf 26939175854093) (lf 16242221170) (lf 26939175854093) (lf 26939175854093)) (lf 1360113478899384334) (lf 63227757748243) (lf 3162407)) (node (lf 118209782161559) (lf 3825639445) (lf 977398781112287384) (lf 3514795)) (node (lf 1288046537603203086) (lf 1532061) (lf 9150634525732254580904) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 15369420854) (lf 10403045515) (lf 10403045515)) (lf 8486322024707295297670) (lf 7315497035) (lf 16712114361)) (node (lf 7674638256168252850312) (lf 62125695688721) (lf 7852499029) (lf 3408183)) (node (lf 7969714099905612644488) (lf 1396146674501828630) (lf 14832803997) (lf 3244397)) (node (lf 35736342749209) (lf 12953460897) (lf 1941677) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 56630687883271) (lf 64329148424243)) (node (node (lf 43432789794827) (lf 126456722931776) (lf 43432789794827) (lf 43432789794827)) (lf 32438747488267) (lf 114363102478478) (lf 3482023)) (node (lf 14161436819) (lf 132504104607913) (lf 14564384979) (lf 3293509)) (node (lf 12550643867) (lf 106115288719513) (lf 1892455) (lf 3187075))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 1384611) (lf 5973286983) (lf 13724904574675183108148)) (node (node (lf 113810124955787) (lf 136353267253326) (lf 113810124955787) (lf 113810124955787)) (lf 11879686315) (lf 114912858284177) (lf 3522845)) (node (lf 30238650327047) (lf 133603213615283) (lf 5973385241) (lf 3424599)) (node (lf 10537361549) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 9664225296))) (node (node (node (lf 92919001391241) (lf 11677769774) (lf 92919001391241) (lf 92919001391241)) (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 1892535)) (node (node (lf 114908697059469) (lf 133056342933606) (lf 114908697059469) (lf 114908697059469)) (lf 96768768688294) (lf 16309199059) (lf 3309867)) (node (lf 100615985488007) (lf 12148170901) (lf 14161633435) (lf 3260771)) (node (lf 87421577519247) (lf 1581229) (lf 15235375275) (lf 113259898847256))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 3825606697) (lf 14027432139) (lf 942139)) (node (lf 3422724115) (lf 35737416572945) (lf 14832804051) (lf 3522871)) (node (lf 7969822190145161560200) (lf 12282388647) (lf 193520221224992) (lf 3441009)) (node (lf 4362346527) (lf 680003) (lf 62129454063665) (lf 15369207836)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 864779649611399312) (lf 127007486189767) (lf 13651113095330339110962)) (node (node (lf 43433863536647) (lf 13825065027) (lf 43433863536647) (lf 43433863536647)) (lf 12550774955) (lf 5436465229) (lf 3178761)) (node (lf 99516071190675) (lf 8855301943827497320616) (lf 118211661586583) (lf 3162443)) (node (lf 10671579275) (lf 136902151184565) (lf 1612345298024710182) (lf 3309947))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 1482921) (lf 7047159881) (lf 16712114389)) (node (node (lf 113811198697607) (lf 131955757547606) (lf 113811198697607) (lf 113811198697607)) (lf 11879686285) (lf 1080978823360118984) (lf 3473695)) (node (lf 87421443301523) (lf 133602945163411) (lf 103972048106303450790821912) (lf 3211609)) (node (lf 14832345237) (lf 12953542837) (lf 132506789404841) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 133052584837166) (lf 1138699) (lf 1138699)) (lf 100616656707719) (lf 13893214411) (lf 66528306077785)) (node (node (lf 114909770817679) (lf 136355683172466) (lf 114909770817679) (lf 114909770817679)) (lf 1450033) (lf 16309182611) (lf 3457327)) (node (lf 7895918115861830975622) (lf 1482901) (lf 14094516378) (lf 3424615)) (node (lf 87971601793166) (lf 864793395117523100) (lf 129757540335786) (lf 131951596797976))) (node (node (node (lf 86321394720907) (lf 117660227125306) (lf 86321394720907) (lf 86321394720907)) (lf 12416524455) (lf 15906513101) (lf 2007261)) (node (lf 5570224147) (lf 97318524526737) (lf 16443449557) (lf 3350935)) (node (lf 32437673631771) (lf 66524279136309) (lf 1859683) (lf 3539313)) (node (lf 4362346525) (lf 1679561) (lf 1657386792259289136) (lf 136349911810076)))) (node (node (node (node (lf 4764803079) (lf 12482723875) (lf 4764803079) (lf 4764803079)) (lf 417827) (lf 127008023109831) (lf 134706483585203)) (node (node (lf 113809185431691) (lf 16241279043) (lf 113809185431691) (lf 113809185431691)) (lf 12550758539) (lf 5436465169) (lf 3391763)) (node (lf 1237015) (lf 32439284441139) (lf 1777753) (lf 3359055)) (node (lf 6862900449933387776138) (lf 136901614182553) (lf 15638257863) (lf 83572547584016))) (node (node (node (lf 7305658333200028598407) (lf 16643981347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631073954) (lf 15638012103) (lf 2040051)) (node (node (lf 7600842263877932630150) (lf 15436914790) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1433647) (lf 1080978823225868432) (lf 3195173)) (node (lf 100615985504407) (lf 8929061900174174208146) (lf 119311441666201) (lf 3375457)) (node (lf 17044242358287) (lf 12550840477) (lf 132506789159081) (lf 85772107743256))) (node (node (node (lf 5033287691) (lf 12214362166) (lf 5033287691) (lf 5033287691)) (lf 127005338427527) (lf 13893197963) (lf 1693419988130267192)) (node (lf 6493974569610265067656) (lf 35737416622121) (lf 6241820755) (lf 3277107)) (node (lf 84628054252200188107210772) (lf 31339772796951) (lf 1567303803253391388) (lf 3178857)) (node (lf 18144022470681) (lf 175926222979104) (lf 1974509) (lf 10940022812))) (node (node (node (lf 918828892453707914) (lf 131953878499386) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653513) (lf 1504246261309063238) (lf 3187075)) (node (lf 10134659219) (lf 132503030849705) (lf 16443416725) (lf 3473729)) (node (lf 87421711769747) (lf 66524279136297) (lf 827491) (lf 3342709)) (node (lf 88521357631641) (lf 1876181) (lf 132506990739632) (lf 100066161770526))))) (node (node (node (node (node (lf 155659) (lf 117658348077086) (lf 155659) (lf 155659)) (lf 106113677910161) (lf 56630687948871) (lf 7852679267)) (node (node (lf 43432789811215) (lf 117660629778496) (lf 43432789811215) (lf 43432789811215)) (lf 8560118009301034123400) (lf 114912858300559) (lf 3326211)) (node (lf 12013723795) (lf 132504104607917) (lf 1540279456911474710) (lf 3195205)) (node (lf 10537361555) (lf 106115288719541) (lf 1908965) (lf 3506553))) (node (node (node (lf 4764917767) (lf 13825064995) (lf 4764917767) (lf 4764917767)) (lf 1859747) (lf 1035945575865442438) (lf 2007157)) (node (node (lf 113810124972175) (lf 126457662455886) (lf 113810124972175) (lf 113810124972175)) (lf 3288702989) (lf 132505178595533) (lf 3522841)) (node (lf 30238650327059) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3293523)) (node (lf 10478164982626875817996) (lf 3959840811) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 92919001325703) (lf 11677491246) (lf 92919001325703) (lf 92919001325703)) (lf 56628540203047) (lf 15638143177) (lf 1990871)) (node (node (lf 44531361898509) (lf 16643981413) (lf 44531361898509) (lf 44531361898509)) (lf 1360112928808026126) (lf 12470512451469814947906) (lf 3211559)) (node (lf 100615985488019) (lf 7852204085) (lf 14832787659) (lf 3539297)) (node (lf 88521357615255) (lf 12953493661) (lf 9150666052578913616040) (lf 102264782405656))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 6241787981) (lf 16712016057)) (node (lf 7674638256168252833928) (lf 35737416605713) (lf 6241820693) (lf 3424567)) (node (lf 7969822190145161576596) (lf 1396146674501730326) (lf 14832738461) (lf 3342701)) (node (lf 2214846489) (lf 106115221553312) (lf 16175177933) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 131951999451166) (lf 1335431) (lf 1335431)) (lf 725166411895472272) (lf 98531217785703672605851654) (lf 7718330451)) (node (node (lf 43433863536651) (lf 131954281152576) (lf 43433863536651) (lf 43433863536651)) (lf 10994520700901422022666) (lf 114363102445710) (lf 3514795)) (node (lf 7748434236364146507923) (lf 132503030800529) (lf 14564384967) (lf 3342661)) (node (lf 102815008776339) (lf 101717107875993) (lf 1612345848116297798) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 4899528713) (lf 16712114419)) (node (node (lf 113811198697611) (lf 14362124374) (lf 113811198697611) (lf 113811198697611)) (lf 1417387) (lf 132505178595473) (lf 3359007)) (node (lf 47830836371463) (lf 133602810945683) (lf 8120901705) (lf 3473751)) (node (lf 10805813397) (lf 12550824107) (lf 108807751456828358694338600) (lf 113259361976336))) (node (node (node (lf 110511187435657) (lf 15369355310) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 1663051) (lf 1761463)) (node (node (lf 88520417992841) (lf 136354877866086) (lf 88520417992841) (lf 88520417992841)) (lf 96768768688270) (lf 14295916691) (lf 3359023)) (node (lf 118208171532423) (lf 16443154611) (lf 14765670602) (lf 3309923)) (node (lf 720663361889681550) (lf 1581213) (lf 15839543498) (lf 117657945423896))) (node (node (node (lf 13624500363) (lf 105565599039546) (lf 13624500363) (lf 13624500363)) (lf 7046832169) (lf 14832738507) (lf 25368084538)) (node (lf 5570207763) (lf 62126769446953) (lf 16443416787) (lf 3359035)) (node (lf 1269787) (lf 828762948696850582) (lf 193520221159456) (lf 3457393)) (node (lf 2214830105) (lf 811075) (lf 1657386792527921232) (lf 126454307012636)))) (node (node (node (node (lf 89070240874630) (lf 11678277678) (lf 89070240874630) (lf 89070240874630)) (lf 1335331) (lf 113812943986823) (lf 16443662563)) (node (node (lf 43433863667727) (lf 14362001475) (lf 43433863667727) (lf 43433863667727)) (lf 102816082649227) (lf 62127843434573) (lf 3326217)) (node (lf 99516339658901) (lf 8855234388183685070992) (lf 14430134423) (lf 3244363)) (node (lf 12550660251) (lf 136901614280857) (lf 15638257891) (lf 3342715))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 1876137) (lf 5973286921) (lf 16712114357)) (node (node (lf 113811198828687) (lf 133055269191766) (lf 113811198828687) (lf 113811198828687)) (lf 1417357) (lf 941365585509941392) (lf 3490079)) (node (lf 100615582834835) (lf 133603213598867) (lf 136903762043093) (lf 3277145)) (node (lf 8117288054694580748428) (lf 12953542829) (lf 136904835915977) (lf 131951059927056))) (node (node (node (lf 1006739467) (lf 136351119769646) (lf 1006739467) (lf 1006739467)) (lf 127004935774343) (lf 1679563) (lf 66528306077753)) (node (lf 114910844559503) (lf 35737416622125) (lf 1089988771796639890) (lf 3506479)) (node (lf 7896026202252887867526) (lf 2007221) (lf 1810525) (lf 3457383)) (node (lf 87971601760398) (lf 1581121) (lf 15168258218) (lf 133051108442136))) (node (node (node (lf 95118293082253) (lf 12483076154) (lf 95118293082253) (lf 95118293082253)) (lf 11342766217) (lf 14027432077) (lf 1941725)) (node (lf 3422773267) (lf 132503030849709) (lf 14564368533) (lf 3375425)) (node (lf 32437673615379) (lf 35737953558569) (lf 13060808269526108487714) (lf 3359091)) (node (lf 2214797329) (lf 1745097) (lf 132507057660081) (lf 10603487262)))) (node (node (node (node (lf 1543626759) (lf 12483584058) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 118211393151111) (lf 16309313747)) (node (node (lf 87420906365063) (lf 16643981379) (lf 87420906365063) (lf 87420906365063)) (lf 6862972516324592599178) (lf 62127843434513) (lf 3326229)) (node (lf 17044108140563) (lf 63225610018867) (lf 5973401685) (lf 3440975)) (node (lf 1286173) (lf 9150449853405433594008) (lf 15504007367) (lf 85771570872336))) (node (node (node (lf 9740205152083657170950) (lf 16644333688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1368103) (lf 13490512009) (lf 2040039)) (node (node (lf 7600842271574581174410) (lf 16107044965) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 25841409253391) (lf 1728595) (lf 3260709)) (node (lf 118208171548823) (lf 1482805) (lf 136903762026649) (lf 3440993)) (node (lf 1288047087694594070) (lf 1532085) (lf 136904835670185) (lf 86871619387416))) (node (node (node (lf 2885902347) (lf 113261912113206) (lf 2885902347) (lf 2885902347)) (lf 8486322024707362447522) (lf 1663115) (lf 1693419988130136120)) (node (lf 7674566190327676371080) (lf 62125695688745) (lf 7852433491) (lf 3309875)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 1810645) (lf 3211625)) (node (lf 18144022470673) (lf 175926222913568) (lf 16175177933) (lf 95667980976156))) (node (node (node (lf 1171471) (lf 133053390143546) (lf 1171471) (lf 1171471)) (lf 15637815465) (lf 1504246261309063182) (lf 3195139)) (node (lf 10403094675) (lf 106114751783057) (lf 9003002018649834406036) (lf 3506497)) (node (lf 87421711769739) (lf 66524279136281) (lf 860261) (lf 3252619)) (node (lf 88521357631633) (lf 125358554317000) (lf 132506990543024) (lf 102265185058846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10604027934) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521223381137) (lf 47834057990151) (lf 7852679251)) (node (node (lf 43433863553039) (lf 12885729344) (lf 43433863553039) (lf 43433863553039)) (lf 1400875) (lf 114363102478534) (lf 3350935)) (node (lf 14161207443) (lf 132503030833297) (lf 1540279456911376406) (lf 3227973)) (node (lf 102814874558603) (lf 101717107974297) (lf 1941733) (lf 3539321))) (node (node (node (lf 9597689991) (lf 13825761358) (lf 9597689991) (lf 9597689991)) (lf 434221) (lf 1646665) (lf 66528306159701)) (node (node (lf 113811198713999) (lf 131955220676686) (lf 113811198713999) (lf 113811198713999)) (lf 7315267629) (lf 114912858316945) (lf 3244315)) (node (lf 47830836371475) (lf 102816619602099) (lf 66526426882073) (lf 3342675)) (node (lf 10805813403) (lf 3959840795) (lf 66528037642343) (lf 102264245534736))) (node (node (node (lf 110511187370119) (lf 113261375242286) (lf 110511187370119) (lf 110511187370119)) (lf 56628003266567) (lf 14564270217) (lf 1990839)) (node (node (lf 82209907429036952849072140) (lf 16644874360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524510351) (lf 12470512450370236071954) (lf 3309863)) (node (lf 118208171532435) (lf 7852171285) (lf 14832787611) (lf 3162467)) (node (lf 88521357615247) (lf 1581237) (lf 15906660555) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 131953610063926) (lf 13624270987) (lf 13624270987)) (lf 3825541159) (lf 5436448781) (lf 16711884985)) (node (lf 1204243) (lf 62126769446957) (lf 7852433429) (lf 3473719)) (node (lf 7969822186296669536392) (lf 1396146124410372118) (lf 6241853473) (lf 3285391)) (node (lf 35736342749201) (lf 581699) (lf 16175177901) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 133051511095326) (lf 1204363) (lf 1204363)) (lf 864779649745649816) (lf 98531217821732469624815622) (lf 7718330419)) (node (node (lf 25840603750407) (lf 133053792796736) (lf 25840603750407) (lf 25840603750407)) (lf 102816082665643) (lf 113813011087502) (lf 3547567)) (node (lf 10182981059645284720658) (lf 132504104607889) (lf 14564384919) (lf 3162439)) (node (lf 10671579283) (lf 136901614297257) (lf 1612345848116297766) (lf 3244411))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 1482915) (lf 5973352521) (lf 16443662549)) (node (node (lf 96217938911367) (lf 15369683030) (lf 96217938911367) (lf 96217938911367)) (lf 15906218155) (lf 132505178579089) (lf 3408159)) (node (lf 47832447049751) (lf 102816619585683) (lf 5973286937) (lf 3490135)) (node (lf 10805813389) (lf 12550758555) (lf 108807751488355205353373736) (lf 117657408552976))) (node (node (node (lf 110512261177481) (lf 126455514972206) (lf 110512261177481) (lf 110512261177481)) (lf 96218610196615) (lf 1486229663507824650) (lf 1117025763931635894)) (node (node (lf 97316511015049) (lf 133057014022256) (lf 97316511015049) (lf 97316511015049)) (lf 96768768655502) (lf 16309215443) (lf 3408175)) (node (lf 118209782210711) (lf 1515701) (lf 14765670554) (lf 3342691)) (node (lf 720663361889681550) (lf 1482909) (lf 15839543466) (lf 15369175064))) (node (node (node (lf 15944059559947) (lf 12482797626) (lf 15944059559947) (lf 15944059559947)) (lf 7046897705) (lf 15906480331) (lf 16443613405)) (node (lf 1812127763) (lf 62126769446929) (lf 14295916693) (lf 3391803)) (node (lf 17044376608787) (lf 1515577) (lf 193519952724000) (lf 3482023)) (node (lf 35736342732817) (lf 696397) (lf 1657386792527921200) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 319523) (lf 118210990497927) (lf 16443662547)) (node (node (lf 87420906365067) (lf 15435874371) (lf 87420906365067) (lf 87420906365067)) (lf 12550791339) (lf 5436465225) (lf 3457297)) (node (lf 117108525703317) (lf 8855301943827363070096) (lf 14430036119) (lf 3293515)) (node (lf 12550627475) (lf 106115288604825) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 1876141) (lf 14027399367) (lf 16443416757)) (node (node (lf 6420178585566483398790) (lf 136353804124246) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1941677) (lf 1080978823360118928) (lf 3522847)) (node (lf 118207768879251) (lf 6863008549520194945170) (lf 119311441764505) (lf 3244381)) (node (lf 1302559) (lf 12953542813) (lf 136905372803273) (lf 133050571571216))) (node (node (node (lf 1812062219) (lf 102266795671606) (lf 1812062219) (lf 1812062219)) (lf 100617059360903) (lf 1695947) (lf 66527500640313)) (node (lf 97317584773257) (lf 26941189365777) (lf 1744981) (lf 3522863)) (node (lf 7896026205551422750854) (lf 16443154581) (lf 6241820701) (lf 3506535)) (node (lf 87421510402190) (lf 1441187618644951072) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 112710479126669) (lf 15369453626) (lf 112710479126669) (lf 112710479126669)) (lf 15637749927) (lf 15906480269) (lf 16376496348)) (node (lf 5570453523) (lf 106114751783081) (lf 16443482325) (lf 3408193)) (node (lf 32437673615371) (lf 35737953558553) (lf 16309346531) (lf 3277173)) (node (lf 4362346521) (lf 1876169) (lf 132506789224625) (lf 10940039198)))) (node (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 127007486173319) (lf 16309313715)) (node (node (lf 96216999387271) (lf 117661569302606) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 7583965261) (lf 3162391)) (node (lf 30238650343447) (lf 32439284424723) (lf 5973401673) (lf 3457359)) (node (lf 51129237069837) (lf 9150449853405433495704) (lf 15504007335) (lf 86871082516496))) (node (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 14564335817) (lf 2040023)) (node (node (lf 7600842271574581174406) (lf 16108003440) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1360113478899417126) (lf 63227757764691) (lf 3309861)) (node (lf 100615582834823) (lf 3825639475) (lf 136903761928345) (lf 3473761)) (node (lf 1288047087694594062) (lf 12550774941) (lf 9150666052579048063144) (lf 10939990040))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 8486285992611741450374) (lf 5436448843) (lf 1693419987324829752)) (node (lf 7674638247921714299016) (lf 35737416622097) (lf 6241853525) (lf 3326259)) (node (lf 101715631349911) (lf 30239992635415) (lf 1810637) (lf 3309929)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 16175177901) (lf 100066027552796))) (node (node (node (lf 17043571204107) (lf 136351925076026) (lf 17043571204107) (lf 17043571204107)) (lf 12416524425) (lf 1504246261309030414) (lf 3227907)) (node (lf 12013707411) (lf 132504104607919) (lf 1761367) (lf 3522881)) (node (lf 102815008792731) (lf 66524816023605) (lf 893029) (lf 3375481)) (node (lf 106113677910173) (lf 1630279) (lf 132506722107568) (lf 105563719991326))))) (node (node (node (node (node (lf 1138823) (lf 15369224222) (lf 1138823) (lf 1138823)) (lf 106113677893785) (lf 56630151012359) (lf 7852679219)) (node (node (lf 25840603750411) (lf 15369502784) (lf 25840603750411) (lf 25840603750411)) (lf 32438747504683) (lf 936862535504150670) (lf 3449251)) (node (lf 14161240211) (lf 106114751733905) (lf 1540278906820018198) (lf 3260741)) (node (lf 10537361547) (lf 106115288719529) (lf 2007269) (lf 3162491))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 10773348927599370633250) (lf 5436416071) (lf 66528306159669)) (node (node (lf 96217938911371) (lf 133054732320846) (lf 96217938911371) (lf 96217938911371)) (lf 7315234829) (lf 132505178595529) (lf 3391773)) (node (lf 47832446984211) (lf 102816485367955) (lf 8120901717) (lf 3359063)) (node (lf 10537361557) (lf 3959775259) (lf 66528037642281) (lf 105562780467216))) (node (node (node (lf 110512261111943) (lf 117659421818926) (lf 110512261111943) (lf 110512261111943)) (lf 88858040197222780681601030) (lf 15638012041) (lf 1892567)) (node (node (lf 82209907429036952849072136) (lf 131956831289446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 792729753094504590) (lf 14430150867) (lf 3162411)) (node (lf 118209782145171) (lf 1482931) (lf 14832722075) (lf 3228003)) (node (lf 88521357582479) (lf 12953428125) (lf 15906463915) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 133053121708086) (lf 11476885643) (lf 11476885643)) (lf 2751782921) (lf 7315628109) (lf 1121530463204868280)) (node (lf 1812111379) (lf 62125695672337) (lf 14564368595) (lf 3506487)) (node (lf 7969822190145161576584) (lf 100617327796375) (lf 193520221225040) (lf 3375473)) (node (lf 2214846481) (lf 614467) (lf 1974385) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 136350046027806) (lf 1335435) (lf 1335435)) (lf 864779649745649808) (lf 118211393167559) (lf 7718199347)) (node (node (lf 43432789794823) (lf 136352327729216) (lf 43432789794823) (lf 43432789794823)) (lf 11745468587) (lf 1712209) (lf 3383707)) (node (lf 86321931657363) (lf 7084346957107568115856) (lf 14430134471) (lf 3211591)) (node (lf 102815008776331) (lf 106115288703129) (lf 1612345848116068390) (lf 3277179))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 1417385) (lf 5436416009) (lf 16443662517)) (node (node (lf 113810124955783) (lf 126458199326806) (lf 113810124955783) (lf 113810124955783)) (lf 1450157) (lf 132505178546321) (lf 3440927)) (node (lf 84023517438318590189256710) (lf 133603213631667) (lf 8120901657) (lf 3539287)) (node (lf 14832378013) (lf 102816283967642) (lf 132506789404873) (lf 15369109520))) (node (node (node (lf 110512261243017) (lf 131953073193006) (lf 110512261243017) (lf 110512261243017)) (lf 127005338443943) (lf 13893214411) (lf 2039929)) (node (node (lf 97317584773263) (lf 136355548954736) (lf 97317584773263) (lf 97317584773263)) (lf 96218677297294) (lf 14430134419) (lf 3440943)) (node (lf 118209782145159) (lf 12416622741) (lf 14765605018) (lf 3359079)) (node (lf 87971601793174) (lf 1417373) (lf 15839346858) (lf 126454038577176))) (node (node (node (lf 24740957921293) (lf 113262180548666) (lf 24740957921293) (lf 24740957921293)) (lf 11879653543) (lf 14832771277) (lf 2007277)) (node (lf 3422740499) (lf 106114751783085) (lf 14832836821) (lf 3522875)) (node (lf 17044376608779) (lf 35737953558581) (lf 1585317652275527712) (lf 3506545)) (node (lf 2214830097) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 133051376877596)))) (node (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (lf 352291) (lf 127007083520135) (lf 134706483716307)) (node (node (lf 96216999387275) (lf 16107044931) (lf 96216999387275) (lf 96216999387275)) (lf 11745452171) (lf 7583965263) (lf 3490065)) (node (lf 954862087519248530) (lf 1466419) (lf 972895731106496662) (lf 3342667)) (node (lf 12550627467) (lf 136902151184553) (lf 128108608643239) (lf 3383707))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 1876149) (lf 14564270279) (lf 9150688575524852891828)) (node (node (lf 7600770206283894702214) (lf 15435874405) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906218125) (lf 1080978823360086160) (lf 3178789)) (node (lf 87421443301511) (lf 8929043885775664726162) (lf 136903762043081) (lf 3318163)) (node (lf 18144022454287) (lf 1581243) (lf 136905372803241) (lf 136349106503696))) (node (node (node (lf 2885804043) (lf 105565330604086) (lf 2885804043) (lf 2885804043)) (lf 127005875364007) (lf 13893197963) (lf 1693419988130267224)) (node (lf 114910844690577) (lf 62125695688749) (lf 5973385299) (lf 3162419)) (node (lf 1253401) (lf 1499191) (lf 6241755165) (lf 3539303)) (node (lf 1318945) (lf 175926222979120) (lf 1639370194458083372) (lf 86871887822876))) (node (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416589993) (lf 1695823) (lf 3162371)) (node (lf 82814444134824463330082835) (lf 97318524493969) (lf 14832803989) (lf 3440961)) (node (lf 10404224881745549475850) (lf 66524816023607) (lf 1089997568963535010) (lf 3309941)) (node (lf 4362346513) (lf 1745101) (lf 132506990739664) (lf 95668115193886)))) (node (node (node (node (lf 4764852231) (lf 12886237248) (lf 4764852231) (lf 4764852231)) (lf 1400995) (lf 1035941177416278150) (lf 133605898215603)) (node (node (lf 113809185431687) (lf 13825253454) (lf 113809185431687) (lf 113809185431687)) (lf 3288703019) (lf 7583965257) (lf 3293463)) (node (lf 47830836387863) (lf 63225878470707) (lf 8120901719) (lf 3490127)) (node (lf 10477894764999764770828) (lf 9150449853405299277976) (lf 15503777959) (lf 10939924496))) (node (node (node (lf 92918464454791) (lf 102266258800686) (lf 92918464454791) (lf 92918464454791)) (lf 56628540153895) (lf 15638077641) (lf 2039991)) (node (node (lf 7600842271574514024582) (lf 16241279077) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1360113478899417102) (lf 47834460741651) (lf 3326245)) (node (lf 118207768879239) (lf 7852171315) (lf 1117012018962530504) (lf 3490145)) (node (lf 1288047087694561294) (lf 1532077) (lf 8855486620552901755048) (lf 95667712540696))) (node (node (node (lf 9597722763) (lf 12214640694) (lf 9597722763) (lf 9597722763)) (lf 8486322021408760414342) (lf 6241755211) (lf 16712114393)) (node (lf 7674638256168252850316) (lf 62126769446959) (lf 5973385237) (lf 3359031)) (node (lf 6789122479188201341064) (lf 1396146674501828646) (lf 1810589) (lf 3342697)) (node (lf 2214846493) (lf 12953526449) (lf 1941709) (lf 102265050841116))) (node (node (node (lf 25839664226315) (lf 12885450816) (lf 25839664226315) (lf 25839664226315)) (lf 15637881001) (lf 1504245711217672206) (lf 3285391)) (node (lf 14161191059) (lf 132503030849681) (lf 48934106587159) (lf 3547567)) (node (lf 10671595675) (lf 66524816023593) (lf 958565) (lf 3424633)) (node (lf 88521357598865) (lf 47834058006599) (lf 1085497268139327664) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2102469c57d0bad 0x1e9a46ac2e105da 0x235646a87a105be 0x162a46bc49708f1) (w 0x163246cc3e507d6 0xfea46dc2150436 0x10d424448dd887a 0x23542f848df891a)) (q (w 0x238e04082be91c3 0x1aaa472c7970e9d 0x239e37986ab8f2e 0x1e0436748e98376) (w 0x23b629787ce91d7 0x1e5c37948ef8b4a 0x233c29787d091e3 0x23d6252848891e7))) (q (q (w 0xf7437ec68d0df9 0x1d443c086ae91ef 0x23b647688ca91f3 0x1acc1ee868b0df5) (w 0x23f63c0877e91f7 0x240632c88ff8dee 0x14e41fd490387ba 0x24163cb86ca8a73)) (q (w 0x241e3bf87810e75 0x242e32d89098ada 0x195a486c1e90ad9 0x1aac39c490f8b4a) (w 0x1df2489c1bf1223 0x1e5c39c49158f2e 0x2466472877c922f 0x1ec2375c7970dd5)))) (q (q (q (w 0x1e7248dc8c70942 0x1af248ec80b0942 0x247e11387090e6e 0x1d4a490c7810ded) (w 0x23c436549238d12 0x249648a86de91e3 0x152a493c4550a95 0x1e5c3b34929899a)) (q (w 0x129425483fa9257 0x1ad634686b4894b 0x175c382877b0ec1 0x1d0434b45d787de) (w 0xb3a3b0c76f0d2f 0x90c15e492d852a 0x24c630b85ca925f 0xf72499c9050ecd))) (q (q (w 0x1db4358493585be 0xff424649378da2 0x24ee09b81d29273 0x24f625081f30ad9) (w 0x17c2470c5a511c1 0x1d9c1ee856d0caa 0x4a49fc6f30e72 0x1b5a4a0c2210666)) (q (w 0x5340ea46d78f12 0x25161bb835e9287 0x17ac3a7c92b0e9d 0xb2c03285ce928f) (w 0x252e49b81bc9293 0x1a3c4a6c6f307b1 0x4740df468f8d96 0x17642fb46cb83c6))))) (q (q (q (q (w 0x25462ec85ca929f 0x254e1ed88e7037d 0x25561e583c110d5 0x73a4abc13b03a5) (w 0x25663fb88470276 0x4a4adc0b303a1 0x2cc42d495d9052 0x29c009495f907a)) (q (w 0x57a4b0c83d102e 0x1d0439f49638716 0x15ac4b3c6fb12cb 0x1c763b6871c92d3) (w 0x1c7a4b5c30907c5 0x25b6369871f8e82 0x15aa4b7c6870dc5 0x61c00949719222))) (q (q (w 0x1e5437649738306 0x62440d89728ddb 0x25a64b483da92e7 0x4a40fc81f0025) (w 0x5e40bd881b9036 0x25de20c848492eb 0x25e62ae844f0a9d 0xf6a29ac5350a71)) (q (w 0x1a24368453992ce 0x25ee37c82c10da3 0x1b7a415c82b0025 0x23fc32d497d8f2e) (w 0x26064be86f292ff 0x1a2c373498386c6 0x261e3598363130b 0x26262c285870ce9)))) (q (q (q (w 0x1abc394c7810e51 0x1c9a4c6c5051317 0x263e3be87278f2e 0x1dc24c8c96f0d5d) (w 0xd924c9c5f10d1a 0x4a4cac6b3130a 0x4e40af4997902e 0x1a3436a49998712)) (q (w 0x1c6a4cec2c11337 0xddc45a499f8e52 0xfea4d0c88310ba 0x147c43449a38aba) (w 0x1c9c39c49a590ba 0x1a2e34586b2934f 0xb2a359c0a903a1 0x63c00949a98166))) (q (q (w 0xc8c33f86d89357 0x20a411c467f8d76 0x1c041f746d9915a 0x89c34286be935b) (w 0xfbc1a0891e8d0b 0x1afe22b854e8683 0x74248fc1050a99 0x4c40e749af814e)) (q (w 0x26aa4d9c18b1363 0x8044cc48299052 0x205c4d980129333 0x64c0ea481790aa) (w 0x26d6054881e9357 0x7524dbc2950591 0x22024dcc18f014e 0xa542e749b5936a)))))) (q (q (q (q (q (w 0x26f605981d49377 0xf6a4dfc5750b99 0x6340e749c192f6 0x27160c680129387) (w 0x1ce44e3c7970e31 0x163a4e5c47d1393 0x1c7435849cd8ea2 0x27324e8c47d139f)) (q (w 0x248c39546878d0e 0x23ae47586e2939b 0xd4427b81b1022d 0x21144e881be8363) (w 0x26340df49d18fee 0x275607c81b093a7 0x163a4ebc7810e35 0x23ec0df49d98b4a))) (q (q (w 0x2776409801293b7 0x45a412c8250025 0xa4c16543498692 0xb0449b81be93bf) (w 0x97610e825c93c3 0x17ec2fc843f0b81 0x92c17a82cc93c7 0x20240b887ea93cb)) (q (w 0x1a243b549e790ee 0x211c28f885293d3 0xaac15a85ce93d7 0xfcc1fb84b893db) (w 0x27c620e848a93df 0xe6e1ce82310735 0x17b21cec2dd07b9 0x1e5c3b949f39266)))) (q (q (q (w 0x1e5e0fc81ce8ee7 0x9dc18749f58276 0x27e6138825a93ef 0x12324fdc4c707f5) (w 0x241c2b749fd8836 0x52c0a2801293ff 0x280e247848a9403 0x281632386431191)) (q (w 0x281e45786411165 0x23ac1614a05940a 0x28263c4867691d7 0x282e11380050d6e) (w 0x196a506c5a30cb1 0x14bc32d4a0f8c4a 0x13ce27981169423 0x284e31d863d115d))) (q (q (w 0x22ca50ac6f307b5 0x22d250bc6390c7a 0x285c4688a198c86 0x217432288b29437) (w 0x192c3218866943b 0x23c41ed4a1d943a 0x19dc0024a1f857e 0x10d421046778cf2)) (q (w 0x123424486490cf3 0x1c006845702a6 0x5fc0fe81d09443 0x288651081d483fb) (w 0x752511c0350915 0x288248fc18d123e 0x249432e4a218322 0x19e42444a2586c6))))) (q (q (q (q (w 0x87c1674679891a 0xddc3ea4a27843a 0x87412d4a2986ea 0x28ae1bb884084b7) (w 0x64c2a64a2d907a 0x28c625383fa945f 0x196a346c68d0ddd 0x18f445446ef86f6)) (q (w 0x11542e54a33913a 0x28461bd8a10946b 0x7524ffc52f13fe 0x90c2c84a378232) (w 0x88c2c085769473 0x28f605781d29477 0x174a51fc6890dc9 0x1732520c06700d2))) (q (q (w 0x29161428a438baa 0x12ca523c4550919 0x29262fc85fb087e 0x292e03180650ba5) (w 0x15be2b789070cb9 0x293625082e10be1 0x1732527c5a50cb9 0x24ac38c4a518bb2)) (q (w 0x1a2634486f89257 0xb32529c6230ce9 0x1a243b54a55806e 0x1dae2ec86748d13) (w 0x217252bc3770ff9 0x172a52cc63f0c7a 0x18c0e84a5b8ce6 0x18e42bb4a5d80ce)))) (q (q (q (w 0x19242bb4a5f8c76 0x156c4d14a618c8a 0xafa531c54b1347 0x133c2a849f393e6) (w 0x4c533c19514cb 0x18c052809f0536 0xf644c0836094d3 0x14d409a851694d7)) (q (w 0x29be2ea8a5294db 0x268a538c1950a99 0x29ce246854b081e 0xb2a53ac3530ce9) (w 0xb2a53bc2ab055e 0xcc12f4a7984de 0x29ee16582cf04de 0x1d4a53ec50f14e5))) (q (q (w 0x154c5374753947e 0xdec10087ca947f 0x152a53fc3571342 0x134a540c55b0992) (w 0x93c2d04a8389d6 0x2a1e25489a2950b 0xafa544c5af0bed 0x24841ec4a8b9266)) (q (w 0x64c1d746e38dc6 0x12842d2856e9243 0x1c463c487108adf 0x2a3605780b313b9) (w 0x2a3442280ad1049 0x74c0e78061031a 0x2a4622a8550951f 0x1eca49dc0af1275))))))) (q (q (q (q (q (q (w 0xae416f884f05ba 0x2a561bd888e9527 0x154254bc54903a9 0x1e043a84a99899a) (w 0x2a7620c848c9537 0x26d254fc0b30911 0x1c624dac881015e 0x6340ea4719922a)) (q (w 0x17ec13d85c0922b 0xabc1e845c18bee 0x2a8e27483fa9543 0xd8a552c317075d) (w 0xb3a553c58f0ea6 0x116c2a84aa9852e 0x2a2e54585ee9557 0x1b52556c0b30919))) (q (q (w 0x1ef400946d59326 0x264e1a683e28f7b 0xfbc0028a090e01 0xc6418e8a0a8e03) (w 0x8a611480129413 0xeba557c09503a1 0xabc1f14ab1865e 0x2ad627886749567)) (q (w 0x2ade119804d07f5 0x15b255cc5390ad1 0x1d043b74abb8942 0x1574229854e957b) (w 0x2b0622a8484957f 0x89a561c5210ad1 0xcfc303867f8cfe 0x6ec4c58502958b)))) (q (q (q (w 0x2b264888568958f 0x2b2e2a8846b0a99 0x15da566c11f0375 0x6fa2bbc6430c8e) (w 0x18da567c3611322 0xf621a5c34b0c32 0x17241d7461992fe 0x2b460c9855112ff)) (q (w 0x159a569c3090bf1 0x125c23d8ad59392 0x2b664d3856c95af 0x168c2fe4adb8a0a) (w 0xe041ee865d05a2 0x2b7e488856c95bb 0x20c24c8ae1837a 0x2b960b881ba95c7))) (q (q (w 0x169429789090cb9 0x29e653c82ce9213 0x2b9e03480610911 0x1144574c5df0b95) (w 0x2bb60ff81d295d7 0x74239fcabd0e7d 0x18b41fd4abd82fe 0x2bc622d85d295df)) (q (w 0x2bce04a81ff0395 0x2bd62b689c908f1 0xd824c2c9850e59 0x2bde0dd89919322) (w 0x17aa57ccadf0375 0x26340dd4afb892e 0x12542b6498d825a 0x2bfe137825c95fb))))) (q (q (q (q (w 0x1f6a580c1df0fb5 0x1c2c1f74b038782 0x62458081ba8e17 0x5043df4b0182d6) (w 0x1b7e48b86de960b 0x2b6a48bc9470b15 0x245a4a3c12103ea 0x1cb2583c5a5092e)) (q (w 0x1bfc374472d8e82 0x122401884848dd3 0x17ac39f85669613 0x2c3613f83e29617) (w 0x2c3e46b892b0bd5 0x2c4e2d28b11892e 0x18e442985d5109e 0x190c42388450806))) (q (q (w 0x2a0422584550bb2 0x1fda540c641109a 0x108258ac7a10146 0x17ba58bc4851612) (w 0x177c1fd4b19892e 0x6ea540c84b1502 0x1cdc3bb4b1b825a 0x2c761f786290e12)) (q (w 0x140a58fc5a50b15 0xfba590c73b0e52 0x18ac33a47058e0a 0x2c962298a629647) (w 0x2c9e28289a70acd 0x294a384c70907dd 0xa942eb4b298aa6 0x2cb648386569657)))) (q (q (q (w 0x2c560f481f71629 0x74c0bc809b0025 0x1f6c3d0817b1402 0x7c40fb89590fee) (w 0x13f440981d703d2 0x11ec4e4856a9027 0x15b2597c0831403 0xf6c42049cb9396)) (q (w 0x2cce0cb85509663 0xd8256acad511ad 0x1c644874b35825a 0x156c33a471991ae) (w 0x213458f884e966f 0x28b41c08b049673 0x23fc1ec4b059082 0x275c3a84b3b8cba))) (q (q (w 0x275e22585ca8ea3 0x2114201849715a9 0x153422584550aa6 0x2a0459b4ad58aa2) (w 0xfec4258b24967b 0x11e2592c84b167a 0x100c46b4b3d8806 0x21142288aee967f)) (q (w 0x1dfc3c0871b167e 0x112c311884b121e 0x17042348aee8eff 0x172c4f5877f109e) (w 0x2a044258b250c26 0x18e44298847109a 0xaac14d477f8c86 0x123c2b647818756)))))) (q (q (q (q (q (w 0x1dfe320877e95df 0x2c960e7806103a5 0x6f25a0c98f0a01 0xdd41ee4b438106) (w 0xd2607e8348968b 0x98219cc2210671 0x161c31b4261843a 0xcde11083368c6f)) (q (w 0x97a14dc21f0535 0x88419a425f843a 0x16f62c185bc866b 0x170a2dfc5830b7d) (w 0x2a454645c38b06 0x27e610e89f8951b 0x298252fc22314bd 0x161c1a54a618446))) (q (q (w 0x15de11185768697 0x16a23c0c2210f01 0x15fc31445a98af6 0x10361f2840c8c53) (w 0xa2a226c3e70899 0x15ec2d5428b842e 0x16b62bd85ac8b57 0x91a191c2190645)) (q (w 0xfa42624247842a 0x130e1f484c2898b 0x102a124c2150491 0x86c2b9440b87ca) (w 0x2aa60538aa88ae7 0x29ea53fca7f1169 0x20ec4e24a27944e 0x28860548a20938b)))) (q (q (q (w 0x29a253dc57f1589 0x14844a34a69843e 0x1a063408004928f 0x12341c6830009) (w 0x19f4002467b8cf6 0x3de34c80f6800b 0x89a33ec6b7044d 0x1aec11346998d72)) (q (w 0x89e35e82268d6f 0xfba35cc70307dd 0x1e3433543ef8e0e 0x1af63c7866a8d77) (w 0x19aa381c7910cd5 0x1e1c33547078f26 0x1a9e3ca86a68cd7 0x1a5207bc79501ed))) (q (q (w 0x1d0435046958eda 0x1a8e37f86a28d43 0x1d12354c6ff0d51 0x1e2438646ff8f12) (w 0x1a763c4869c8e1b 0x1b1a360c7890d81 0x1e2433546c78f12 0x19ee3c5867a8cd7)) (q (w 0x1ae234cc78b0d31 0x1dec3a346b98f16 0x163bd80048e83 0x1d22382c77b0e09) (w 0x1d9435b47458eca 0xfbe3b283ee8d6f 0x1c5234fc7370d3d 0x1cdc39147158e6e))))) (q (q (q (q (w 0x1a0639b86808e47 0x1a4a384c7370e11 0x1bc434d46938de2 0x1b7637886dc8d37) (w 0x4a341c6f10d05 0x8b4009421d843a 0x88e1118012845b 0x4a109c2130025)) (q (w 0x884009421f843e 0x8ae11580128443 0x4a378c8210025 0x20bc00947378fea) (w 0x1d2641b80128e8f 0x4a3b2c8330025 0x20ec009476d8fb2 0x4e3cf80128ef7))) (q (q (w 0x8e2005c00b0471 0x4411c400f801e 0x15e41f585728023 0xd2e275834a8473) (w 0x2b8a2b9c21914f5 0x2d04487478783ce 0x3c00582208f13 0x1e3637e83da8f17)) (q (w 0xf6c3c7c6890bdd 0x1e4e34086da8f23 0x1e5632d898f0a05 0x6f2227c44f162d) (w 0x1f6623f879f939e 0x1d323fac1bd0fed 0x23fc32e48218d06 0xb442d1882f87ba)))) (q (q (q (w 0x2772419c5fb0bee 0x20de00780110016 0x126c3cfc79f08f5 0x12ec2a6483b8106) (w 0x263e08f8ac691ff 0x1e5253dc1190a0d 0xe5c41b47958242 0x172a562c84b0722)) (q (w 0x4842814ae38baa 0x19d42ea85ea9683 0x100c280872b13d2 0xbc10e4b478b4a) (w 0x1e561bd87949693 0x21323aec7090eb9 0xf625a5c83d0c92 0x2d3e3978b4d8dfa))) (q (q (w 0x1d6e34c875b0b51 0x74a5a8c11d1079 0x64c2a74b538136 0x2b9c58489dc96ab) (w 0x4fc4ee4b578a92 0x4640e94b5994da 0x2d7616885f096b7 0x194e1b6865307c6)) (q (w 0xc4e1f182af0625 0x1d9c3be86530cb9 0x2772329c77d0cae 0x15325afc191031a) (w 0x5ac2a74b6182d6 0x19d25b2c44b16c7 0x112c2a54b678c62 0xeb414d4b698976)))))))) (q (q (q (q (q (q (q (w 0x2db62ee85f896d7 0x2dbe1ee86890be1 0x2dc633a83530c6d 0x2dce0f483cb1081) (w 0x2ae241bc84b106d 0xabc41b4b7583e2 0x2de600f840c96ef 0x20da5bdc08f0e01)) (q (w 0x158c1fd4b7d95a6 0xe5441b45618ac2 0xf242b1c3c507c6 0x17c440982d11082) (w 0x2dfe24b85a50ad6 0x2dc455ac4ef1569 0x2e0e0fa83d89703 0x169c2f882690cb1))) (q (q (w 0x204e40987be970b 0x21045c3c3cb0fb5 0x204a5c4c1f503d6 0x2dcc3ed481383ea) (w 0xe3c41b4b7383be 0x10d42fb4b8b872a 0x10fc2fc4b8d8872 0x2de423c4b8f8bf6)) (q (w 0x6c23f4b7988f6 0x18a25c8c4050a0a 0x2e4e32b865d0686 0x2e56231845f08f1) (w 0x11e402c801b0d05 0xc342b14b9788fa 0x7c40f788410f42 0x158e5c487bf03ae)))) (q (q (q (w 0x3c42628b970e49 0x1dfa078c5010a0a 0x2e2642583fb0992 0x19404d810513b9) (w 0x7442a6854f039e 0xf1418388369733 0x1e845cdc3c907c6 0x75c0f881ef1082)) (q (w 0x1c1439a8558973b 0x176c22985ca8ab3 0x11e402c844c8bb7 0x2e2c3df473588fa) (w 0x7c40f58b9d1082 0x17c42338b2a9717 0x1532595c5a50bd6 0x13ac155845b16d6))) (q (q (w 0x1dac5b885cb0b9a 0x2124595884f0bb2 0x28ec2a988531086 0xf145be4b9d8b12) (w 0xb441578ab91082 0x1d7e342875e96fb 0x1dac4a785af1345 0x2e864b38568973f)) (q (w 0xaac14d4ba387b2 0x145a5d2c54d075a 0x268c5c68b5996b2 0x2dc25d3c84b174a) (w 0x116c5d384c70a86 0x28ec2e585cd08a6 0x1f6a5d3c5d90c8e 0x2243414ba99716))))) (q (q (q (q (w 0xffc35a870b037a 0x2be457a8743024a 0x155c0ef80150ada 0x1f6c3fb89dd0aaa) (w 0x5ac0c48193032a 0x152c2a6844b08b6 0x204442188490aa6 0x2aae0cb8aaa9757)) (q (w 0x153a5d6c669107e 0x2ec60cb8baf88b6 0x14045d9c605121d 0x1ce439d872711fa) (w 0x20dc31a8b70976b 0x16bc2d883051346 0x2ee61db8840976f 0x2e5c38b4bbb921a))) (q (q (w 0x2edc2fd4bbd8e6a 0x1e842ec8b9f129e 0x123c24b8499109e 0x158c30c4b9f9096) (w 0xedc3ed8841145a 0x2ede52983bf0782 0x12bc3d081ef16f9 0x16bc5c787db129e)) (q (w 0x2edc2a989a30abe 0x27722d7c84b0bb2 0x26cc0e881cf005a 0x2eec0eb87f70326) (w 0x112c23d4b7d8ada 0x64c0ea854f00f6 0x46409687f7176f 0x64c58087f69777)))) (q (q (q (w 0x2eec28184bb0a9a 0x1ce435a89c70e4e 0x7d45dc4bbb8e86 0x2eec2b68b7d0f7e) (w 0x4c44ee4b7d9762 0x2b5c03d81d5026e 0x2eee0c985510896 0x2e141b286c50491)) (q (w 0x181430784050d02 0x140c282816f02da 0x210c09681df1636 0x2eb45dd4b859022) (w 0x2e25ddc669107e 0x4144d981d503fe 0x2eec2698009001a 0x19a441f819308ee))) (q (q (w 0x18142814bbb90a2 0x1efc0908a11177f 0x23f45c287f71776 0x1ad4374872713d2) (w 0x1d0c39c873d0e76 0x156c2af85670fb6 0x16bc4278b7d0aa6 0x1624324883d173e)) (q (w 0x20fc4f5884710a6 0x20da5bec8510cd2 0x17ec18583050776 0x126442787a10bb2) (w 0x2e925c2c48f092e 0x1dac2e68b7109d6 0x188c3c44b9f8bb2 0x159c5d584bb168e)))))) (q (q (q (q (q (w 0x2ec45cf884f176a 0x100c51d89eb10a6 0x2df45c28847109a 0x2d1e4288669107e) (w 0x213c23c85d913ad 0x1ce45da89c713af 0x2e145a385530ace 0x2df44268a3b0806)) (q (w 0x214c4288669107e 0x6ea5a3c9eb108e 0x2c842b44b7d8d6a 0x2e163208b469643) (w 0x1dac5d286130b99 0x2e962a5845b0bb2 0x2c3a5d5c5d50ce9 0x125c2d2871914de))) (q (q (w 0x152c2258ba5109e 0x16e45bb4719909a 0x1dac4a78b8f0c5e 0x123c24b884f0bb2) (w 0x2e962d2865296ef 0x2e1442684030e31 0x214c42389eb168e 0x140426d890e8e33)) (q (w 0x271c39388fd01e2 0x125c2b387390e76 0xf1441b4bb58806 0x210418183091777) (w 0x17645c782d116ea 0xc0e4d1855f0fb6 0x154c5da884f1096 0x18045c2884d0e32)))) (q (q (q (w 0x214c42389eb168e 0x11e238cc8431022 0x2afc2258b8916ee 0x1daa5bbc4030a9e) (w 0x1cd2498c5d91262 0x8e45ca874b0e2a 0x213c59c8497176a 0x210c5bb85491262)) (q (w 0x248c38e86011022 0x100c25d85010e56 0x2243804b77909a 0x2f0657185ea9713) (w 0x2f0e2e085b90bed 0x1c645a38b7710a5 0x1c664238b8513d6 0x154c5da8303109d))) (q (q (w 0x18045c2884d0e32 0x2044421884b168e 0xc0e4f5884710a6 0x1c664258577173d) (w 0x14d43258b510f7d 0x2be41fe81190a2e 0x1f6c3fb81df15ea 0x6240c9844b08a6)) (q (w 0x212c2a6854b02d6 0xf045d4856c968f 0x17842f5876f12ca 0x169424b8b710baa) (w 0x191c429884f109a 0x213c24b8b47098e 0x19a441f8bb10e32 0x15aa5a3c30310a2))))) (q (q (q (q (w 0x271c39e8767173a 0x145c1fe84790e3a 0x1fdc4ee81df027e 0x654225884d0fb6) (w 0x152c32381890326 0x1c6442784970a9a 0xd1c19b4b519762 0x171c5c2c3af16ef)) (q (w 0x155c3804b9d8a9e 0x15962b281bd0112 0x48c2b281df0ad5 0x5ac0c48b010fb6) (w 0x20f45db87f7173a 0x1ad44e389650c96 0x17ac3b887670ede 0x204442188490baa))) (q (q (w 0x2ec44ee8015092e 0x2dc44288669107e 0x4fc323884d0b4a 0x2d4426784c713ba) (w 0x14ac293852f0f7e 0x1c644278b470a32 0x2144334883f1762 0xc0c321830310a6)) (q (w 0x234c1f68b928acb 0xd0c34287630ef2 0x243c32e82a504d2 0x1cec4f488fd0be2) (w 0x16942b38b0b0e7a 0x1c664b881ba8687 0x2d1e334864310a1 0x210458285631065)))) (q (q (q (w 0x110c18683050a2e 0x123c24c894f0f42 0x2c162ec8b8d171e 0x110e21e8443129d) (w 0x27fc1bd860706c1 0x192c41e85170232 0x28ec2e682910ac6 0x159c3a186e90c8e)) (q (w 0x110c2ec8b8d160a 0x191c51d456390a2 0x154c2b185430b96 0x1f6c4298b47107e) (w 0x2e9c3df85d90abe 0x212c2b289a30886 0x2e9c3df852f0606 0x268c18188530886))) (q (q (w 0x91a2b1c84b0aca 0x19f436083b71456 0x16341528269080e 0x17c42f5865d1672) (w 0x243c2d286030c4e 0x20444248647109a 0x27a447e884f092e 0x1ce439e873b11ca)) (q (w 0x213c24b86c18ace 0x28ae4258b5893ff 0x1d9c2b581d716fd 0x235c38e89c70e7a) (w 0x27740ca85510896 0x213451583fd082a 0x146429787bf0c8e 0x213c24b8bad13fe))))))) (q (q (q (q (q (q (w 0x21442a986c093ff 0x2562360c84f092e 0x2f024acc1d703be 0x191c4268a3b0b4a) (w 0x25642b5873d13d2 0x14bc3df855309fa 0x27fc2a185450d82 0x1f6c2b1884f092e)) (q (w 0x21444d1855d0abe 0x2d1c41f85531096 0x190c42983030aca 0x24041ec43038606) (w 0x42e087810a8ac7 0x15962a7810709a5 0x1402360c4030a01 0x27540b449018976))) (q (q (w 0x112c2a7495982ce 0x5a407c811693ab 0x12ec53d40f982ce 0xf8a4ffc54d039e) (w 0xb445984a2b861a 0x20dc2da8b8f15a6 0x18cc22982ab07f6 0x1dac2e585cd0c62)) (q (w 0x26b253dc84b0bb2 0xa6a582c7350e22 0x116c1558b8b1606 0x2c0e2ec85cb0b9a) (w 0x213c598c5b5129d 0x2e6259cc48f092e 0x1efa5a3c17f03f6 0x51409888470a42)))) (q (q (q (w 0x744016809513ba 0xf244204b51839e 0x1daa5accb8b03e2 0x213c1fd8b7f89d6) (w 0x2e2e42584971672 0x18f44e38b3d108d 0x18ec4268a7b0de6 0x23541ed4b3d8606)) (q (w 0x27fc10081ff1082 0x148437e87290f7e 0x2cfc57a87210e36 0x153c2258b3d109e) (w 0x100c55f854d1716 0x2cf6181863b109a 0x75c38d872913fd 0x211c2018b3d08f2))) (q (q (w 0x153c2258b8b0c7a 0x21340c98abf0a9a 0x27fe181863b1476 0x2b56201890115a9) (w 0x1efc0ea813109a5 0x112c290807b0aa2 0x100c59f8ad508fa 0x2b5639389c7108e)) (q (w 0x211c56a840313ad 0x21340c989c70c7a 0x19a441f863b1476 0x212c4d18b390ab6) (w 0x2d443d049d790a2 0x15ac2b381d703de 0x2ce43ed89d70e72 0x27fc2a989a30abe))))) (q (q (q (q (w 0x1fdc334883f0326 0x275e42883031096 0x130626081250a0d 0x12f424a84911711) (w 0x1304280847908fe 0xfea25ec4031722 0xfea299c5370a66 0x27fe29e853b8a76)) (q (w 0x2b5625d8b611635 0x11fc28d808916f5 0x125420184c1097a 0x1c5c22644bd8922) (w 0x13bc23788dc967b 0x15962b2854a91bb 0x153253dcb0314f5 0x12f423c4b038306))) (q (q (w 0x12f6201872d0e3e 0xc0a5a8c45315d1 0x112c25e4b618c76 0x176453d85cb0df6) (w 0xc0c40888431092 0x1efc4a3883c897b 0x2b141cc838d1082 0xf0403c80dc871b)) (q (w 0x29ee2dd827b0962 0x1ca458088ff0a0d 0x2cfc390871b0d6a 0x199c31885650896) (w 0x1e843df804914f6 0x2b6c03d80830a42 0x2d4441e812d13a2 0x6d423b863f1762)))) (q (q (q (w 0x12f44278497071a 0x213420188511476 0xeec41b884716c2 0x1f6a47fc303077e) (w 0x23fc0ef81e912aa 0x19a4181863d107e 0x17ac42748ff90a2 0x20da4e8c5a30b6a)) (q (w 0x1784333838d069a 0x11844e885cb0cda 0x23c34187170e6a 0x11f4260844b0112) (w 0x2044421840308f2 0x1c9c4e38b61109a 0x15ac39e89e90e72 0x2ce42af87db03be))) (q (q (w 0x154c181884b1346 0xe3431e8846871b 0x275c5b08a3b11fe 0x2b6a1c6c30310a2) (w 0x14ea260c1e3023e 0x13043df853d16a2 0x100c25e884f092e 0x211c5b0884d1476)) (q (w 0x146418188511096 0x213225ec3030c7a 0x211c26084030c76 0x2ce429e85370f7e) (w 0xe3428c84bd1346 0xe36181884b13ae 0x59a25ec44b15c5 0x168c4a745378092)))))) (q (q (q (q (q (w 0x14f624785fa8a77 0x6ea41bc9670ad9 0x175458548ff823a 0x275e23783fa93a3) (w 0x36253dc55316c5 0x6240e8407380e6 0x7c40f487db0fee 0x18e41c64ac583ae)) (q (w 0x1bfc33e43038606 0x742571c239071b 0x742580c0a303f6 0x1f6c3d0817f0146) (w 0x78c0f581f30fee 0x10dc58b4b3983ae 0x139c4934b61890a 0x1ec54687f496f7))) (q (q (w 0x5ac5af87f49713 0x1ec28084bb0aa2 0x12142448b0907fa 0x2d7e156829a8feb) (w 0x2e2e04f809913b9 0x2e462ec8a3b0b95 0x13d627a84eb124d 0xfea5a0c5211681)) (q (w 0x2b125b3c9a316ce 0xac0b24ac5962a 0x159258ac421006a 0x172c58b83f30ce6) (w 0x1cfc2f74b9988aa 0x153a5cfc56b173b 0x2eb64d18ba9875a 0x1e8446a81f7173d)))) (q (q (q (w 0xedc4208bad0952 0x21444278669107e 0x172c24785d30baa 0x297c181884508aa) (w 0x15842a74b9f9096 0x2e642ec8b9e975b 0xc0c42284550b96 0x212c52f863d0c76)) (q (w 0x2a360988a8c9733 0x2e7e1fd85df16e1 0x11642e980630911 0x110c55a853e976b) (w 0x139c5cf4bb78bb2 0x2f1621e88dd124e 0x12125bdc4ef16f5 0x2e2c49c4bc78822))) (q (q (w 0x12ec08389ef0a02 0x268c493854f173e 0x1daa5cfc4551096 0x27725e4c4f51346) (w 0x2ed4584829b14ce 0x11542e585d3055a 0x153c0838b5693bb 0x24e25abc455124e)) (q (w 0x5ac08385011712 0x1154493854f0976 0x241e48385689273 0x27742e5848f13a1) (w 0x211442785a508aa 0x2eea5c4c84d0606 0x176451a4bb58792 0xc0c4228b89146b))))) (q (q (q (q (w 0x212c2bb8b9910a6 0x8245cd4b898c8e 0x2eee1ca8bb49737 0xbac3424bcb9736) (w 0x204c5dc4bcd85ca 0x17ac3b789650ad6 0x27742e5848f0baa 0x1694334883f08aa)) (q (w 0x15dc1818845109e 0x2e9c323884d1096 0x2e2428c852f0f7e 0x204e5cc885310a2) (w 0xd824eec1ef170d 0xdec5a086098c12 0x1c9c3a186e90242 0x4b40df4b878e72))) (q (q (w 0x1ec10087f71713 0x1044220848d12b2 0x11543fa8939173e 0x2f2c3d089dd0883) (w 0x20f4429836d145a 0x2eec22049598c92 0xc0c42283dd1082 0x2f2c4ee87a0974f)) (q (w 0x14ee247853a93bb 0x2e6e1b68b9b1459 0x2d2e508890f1695 0x2e1c41e8a6114b5) (w 0x211422a884b1696 0x2d2e39d88fd0606 0x192441e84411459 0x196c487836d109a)))) (q (q (q (w 0x2f1439d88fd109e 0x1c9c42984550fea 0x21143a186b50e72 0x1a62220c84b0606) (w 0x2e9c38785a705ce 0x2564205883d0cba 0x204442485890c92 0x1cec47e86fd109e)) (q (w 0x1e84212884b178a 0x11543fa8b9f0952 0x1d0c35a87390e4e 0x11043138303108a) (w 0x172a173c85310a2 0x213451d85a513a2 0x1404281802305ce 0x2d2c3df84410c0a))) (q (q (w 0x214c3fa8939091e 0x2e6440989eb108e 0xc0c422885108aa 0x1c9c3a186b5109e) (w 0x277442042e78e72 0x102e59c87bf158a 0x20fc181884505ce 0x15a2173c8510cd2)) (q (w 0xc0c42282e70816 0x20fc5cc881313d6 0x253a173c8510cd2 0x29842d7440b891e) (w 0xb9c2ec85cb1476 0x27ac334883f08aa 0x21445cc88531026 0xb9e18188451096))))))))) (q (q (q (q (q (q (q (q (w 0x77c3ed855f1605 0x2e2c05184d10fee 0x74c5b987f68883 0x12122d3c1d70232) (w 0x116424445af8872 0x13440ca85508d33 0x114622888f48e1f 0x113a251c4a31461)) (q (w 0x2ad41fd444f87e2 0x1d0a221c5d90886 0x16c456947f591ee 0x20fe19983ae9027) (w 0x19d42e5846b1545 0x1dfc54086150c36 0x2e6c3df446b9096 0x14123bfc83d06f6))) (q (q (w 0x110424585a707fa 0x1e0c39389650ad2 0x1e843bf865d0efa 0xc0c422848f0942) (w 0x190c4f588470c8a 0x1904426884f0b4a 0x213c1a1863910a6 0x213430088111092)) (q (w 0x214c32189eb0c82 0x129c56043438c72 0xd0c2ec846b171a 0xb9e1738303108a) (w 0x15b21a1c7090eed 0x11ae2f584418e7e 0x280a2d3c51f0ad9 0x1c9c49c477f87fa)))) (q (q (q (w 0x15b43a187390d6a 0xb9c2a98b57091e 0x1532408c303108a 0x134458148498996) (w 0x2136596856c9097 0x23d61fb85e316e1 0x211c408863b13d5 0x29045b548f78c8e)) (q (w 0x11544f6854f0ba6 0x28ec18188450aa6 0xfea47bc2e711ee 0x1f433b447188e2) (w 0x256632188f69273 0x20464ac8811108d 0x2aec4e8c73f0be1 0x18e44f549dd8942))) (q (q (w 0x204647b89591022 0x5fc0fe8a8d039d 0x7dc0f388410fee 0x7f659c87bf03ae) (w 0x17c247bc1790399 0x2f2c42049598b4a 0x1efc5a387f703d2 0x1f6c18188451672)) (q (w 0xb9c2a9881116b2 0xb9c0fe87a085cf 0xc0c4228b590fb6 0x50c0e741fd9022) (w 0xc0e08e8ace85cf 0x2aea3d0c6e906c5 0x74a3dfc4a1173a 0x33418947db8272))))) (q (q (q (q (w 0x3360b381d304f2 0xd02189c6030471 0x9a4151846509be 0x265a0d0c1a30342) (w 0xe0443442a382f2 0x119614a83ae8683 0x174a26fc067043d 0xbec16648118aea)) (q (w 0xa8e0bd82a293d7 0xeba501c1ef0fb9 0xe045d14a2d8532 0x23c415f4a318a5e) (w 0xb4c16c867c9503 0xb4c16c8226951b 0xb660c98550844f 0x2692551c347075d))) (q (q (w 0x265a562c8670c72 0x2c0e4308011001e 0x2c0a596c4990f45 0x2741664b038016) (w 0x2d1e51d85d29673 0x7525a5c2f30595 0xb3a5abc18d0262 0xb3a5acca7904be)) (q (w 0x41c2a54b6b806e 0x47c4e94b738a9e 0x2e1e17f82cc93a7 0x2e6627784e70a99) (w 0x265a5cdc0b30915 0x11ea5cec18f0316 0xd0c5c94b9f9392 0x2c0e4308b028687)))) (q (q (q (w 0xc1c5c9c39507c5 0x18ec32389a4974f 0x148452c88689773 0x2941664bbb8a5e) (w 0xb7c2d2882e978b 0x2f2e2cf825e905f 0x246632e89190b1d 0x2f3e01a851502a5)) (q (w 0x243a5e8c27504bd 0x80c1f14bd391fa 0x2f5e12782c897ab 0x20f44af80a11659) (w 0x6cc159807692bf 0xe3c1ca8b0280ef 0x185427586368567 0xcfc3bb8628965b))) (q (q (w 0x11e423085ea8eef 0x1d9c3aa871f0926 0x7bc3eb449391ca 0x2f6e4d1854c97b3) (w 0x16325eec4a70909 0xbcc4f1474f8e9e 0x266c15f4bdf845e 0x1b541604be1850a)) (q (w 0x2f8e23484b28dab 0xf725f2c1451229 0x40c11049839306 0x153c27489d68207) (w 0x2f9e21a89d78aa2 0x2e124e1c1451385 0x8741674be98526 0xdd44c14beb843e)))))) (q (q (q (q (q (w 0x2fb60a581d29307 0x172a5f7c1ed07b5 0x73a5afc5d316be 0x2f9c2444bf1828a) (w 0x6440e84be7891a 0x2fd622a85d297e7 0x173a5fbc2e10f49 0xa145524bf98baa)) (q (w 0x19f25fdc2bd06ca 0x11bc25c4bfd8d8e 0x300618f835e97ff 0xaf25a2c2df1689) (w 0x25f41af48f191e2 0x4140ea4c038de6 0x157c2a74c05831a 0xa145fc4c0782fe))) (q (q (w 0x134c274854e9813 0x340a94b339666 0x13a42694153800e 0xfec2648bda9817) (w 0x303e11d82bc981b 0x1082608c07b03a9 0xd1c19c4c138872 0x1b40378a0a982b)) (q (w 0x1be2da85f680db 0x1e724f9c2df13e5 0x1eaa505c0850126 0x282e50588010102) (w 0x11aa60bc40308f9 0x2e7c2b6446b892e 0x278260cc497173f 0x4b42814c1b825a)))) (q (q (q (w 0x1ff40f387a6983b 0x20040b887e4983f 0x4744ed4c2190de 0x17762ee85cc9847) (w 0x11ea612c12d159d 0x100c23f4c27892e 0x2202614c8a5118e 0x1a1c38d4c2b85be)) (q (w 0x30b62018b3f0d0f 0x30be44080930ff9 0x1404305c60b0b15 0x30c6201872711ca) (w 0x30ce3da82fb1119 0x2304007800b0e91 0xbd4177800a986b 0xbd4177878a986f))) (q (q (w 0x3c005881a9873 0x2b40e94c3b90ea 0x26c261fc137187b 0x8741644c41831a) (w 0x310e007800b043e 0xb2c16480611691 0x30ee0088c3a9693 0x1cda621c0111885)) (q (w 0x44403800b001e 0x4440f4c45900e 0x311e443800b001e 0x145a624c0ad103d) (w 0x62c0ea4c4b899e 0x29c6244c4d8262 0x241e483865a9893 0x207a627c51f1105))))) (q (q (q (q (w 0x220a628c18b031e 0x190c629c8890806 0x9c41644c558c82 0x7fc5a9427184ee) (w 0x31664e4856c98af 0xb3a15ac2b50ce9 0x17945ef4c5b851e 0x317e2f085cc98bb)) (q (w 0x12844524c61851e 0x7ac3ef4c638932 0x7cc250890898cb 0x31a64e3847a98cf) (w 0x2fc2635c5d90bf1 0x29c0094bf182f2 0x752636c0ad0142 0x11fa637c14b015a))) (q (q (w 0x2e40ea4c71938e 0x31d6201885a98e7 0x364070847300f1 0x59c279815e88e7) (w 0x57a279c1370086 0xa542e94c7784f2 0x31ee2908b2698f3 0x1efa63ec39707c5)) (q (w 0xb3263fc52f03e6 0x93459c4c8184b2 0x27404b87369907 0x93404e82c6990b) (w 0xb32644c2f7190f 0x3112645c02d0066 0x153a646c2f905e6 0xea647c45b030e)))) (q (q (q (w 0x12da00bc433002e 0x12ca25ac4b507e2 0x27c39b44b787ee 0x125c2b54c918132) (w 0x32562d285ec9927 0xc2c6224c9785be 0x12c0b04c99860a 0x14044cf84789937)) (q (w 0x327e29c856c993b 0x11f421980190075 0xee24c80c70ada 0x199a650c3530ed5) (w 0x17dc2fe866d04ee 0x23744a74ca38b6e 0x2672652c5b7100e 0x15ac25187431416))) (q (q (w 0x199c0fb82430c62 0x9dc3ce87f70ffa 0xb4464c8c8d0612 0x123c3fc85b7100e) (w 0x20246528ca318d6 0x16dc2a9863f0c76 0x26762db8c6a8fef 0x3e420189470f75)) (q (w 0x128c1e08801041e 0x199c318894f091e 0xc2413b82790ffa 0x16dc403899d1932) (w 0x18f4401863f0ff2 0x1daa651c63b1012 0x31143fb8ca30cbe 0x19a440647f78776))))))) (q (q (q (q (q (q (w 0x1fdc3fd86391947 0x329625783fa8fef 0xb02653c1890a99 0x14943ca4ca992da) (w 0x32ae22a84888f2b 0x32b643e85250f85 0x32be3e0864b0f95 0x32c643485250f81)) (q (w 0x1dea2e1c43f0b85 0x1f52659c7bd0a4a 0x1f2a65ac51f0a42 0x14bc3dd4cb78a5e) (w 0xbd41c383e29973 0x6340c8821c9977 0x32d465b88b4997b 0x3306325895c997f))) (q (q (w 0xb22661c5210fa5 0x313c4474cc580c6 0x200a627c63f0c96 0x18fc325880f0a3e) (w 0x252614b8948998f 0x2032662ccc50599 0x9d41664cc98c82 0x76447f4ccb84f6)) (q (w 0x23fe2018ada83b3 0x33360f481f70f39 0x333e432849710b5 0xc0618083071605) (w 0x1f72668c09310b5 0x7c44b44cd38abe 0x4c409b899699ab 0x297e2c08a5e99af)))) (q (q (q (w 0x15da530c58114c1 0x2945c545778b02 0xace1c482b29717 0x2e9a60fcccd183d) (w 0xdc5e54ba78412 0x2ee63248bb89797 0x5a65bc51f196d 0x28c648401784ce)) (q (w 0x324609c8cd684cf 0x1e2a59bc62d166d 0x181c3bb478b8022 0x3336253806e8eef) (w 0x317262bc13718ad 0xa3c5a54c5d846a 0x130629084c09697 0x2f2279c23109e5))) (q (q (w 0x2f7a05dc0bb000e 0x345f440bd846a 0x13ce00484f297bf 0x11f2518c1f51461) (w 0x2fa62018499010a 0x66261dc8751875 0x28da66bc0070012 0x154c2a64a3780f6)) (q (w 0x336e22a8be699b3 0x163a66ec8e50b1d 0x168c66e4cdf8806 0x160c2c285f899bb) (w 0x8c4324825c99c3 0xdac3228c1499c7 0xb9a60ac009005a 0x7ac3f04ce582f2))))) (q (q (q (q (w 0x100c24b847c99cf 0x33ae056822099d3 0x3112676c3c90db1 0x4e40e74cef878a) (w 0x172c035829a99e3 0x1d7c2d5406b8b9a 0x2c405587368b57 0x33ce0588a228ebf)) (q (w 0x33d646485a511a1 0x1dea67bc01117d5 0x2314005800f0022 0x1c22c867899f3) (w 0x33f622b8be699f7 0x172a23ac47500f1 0x31a67fc5fb0906 0x4411147618ec2))) (q (q (w 0x34062c0800b001e 0x872681c3250f15 0x126c4534d058022 0x29542464d078f6a) (w 0x32c442e4a558162 0x16fc21f85ae9963 0x16be2d28658887f 0x5b60b7816d0d05)) (q (w 0xb2a684c1890a9d 0x2741674d0b85fe 0x343e5e6870a9a1b 0x1c22688c255059d) (w 0x292c4964d1388be 0x336625d8cd89a2b 0x2d2268bc2f517ad 0x100c4004d19832a)))) (q (q (q (w 0x3c620180f09a37 0x289268bc2951a2d 0x28961bd85250242 0x1ef268ec31f06c1) (w 0x2c3e6800f0022 0x2c10f4d1f8f9a 0x2c4124d218022 0x348e4508011001e)) (q (w 0x216a692c24d0591 0x30ea693c8a30486 0x30d41db8d298cd2 0x1fdc0408c1a9a57) (w 0xf1431c8d2a9837 0x310460d4d2d8792 0x2ed42a0824303de 0xc341f082fd0f5e))) (q (q (w 0x22e43f4866705a2 0x161c1fc858319c2 0x2c0c696801107ea 0x18f431f863b0db2) (w 0xfd61e283cb0792 0x26722a0c75d0b59 0xfea1fac3f50612 0x4469545ad895a)) (q (w 0xe5c1c885850bca 0x17e21c8c63907ea 0xfd4331839107be 0xf7e6708c428723) (w 0x23221fac085114d 0x219a331c8770cd2 0x1f2a3aec8550cd2 0x2a9a4cec12d023a)))))) (q (q (q (q (q (w 0x7ac3cc4aa78486 0x47c4384bb583de 0x217260dc7c30ff6 0x26764ce87c1023e) (w 0x1d1a695c00f0025 0x22e400780110016 0x30d60088c349a5b 0x34be15f896d08f5)) (q (w 0x34c643482431195 0x2152699c4ab0bf9 0x190c3228871025a 0x324c04989129a6b) (w 0x34e6049847e9a6f 0x4b41b14d3b8806 0x180e301858c9a7b 0xa4462f4d3f8cb2))) (q (q (w 0x1d4e3a9858c98bf 0xf6a6a0c02d039d 0x7841ec4d4385be 0xc741b24d4586ea) (w 0x87a6a4c0ed1a8f 0x27826a5c135027e 0x2044ed4d4d8126 0x1b743bc4d4f85ba)) (q (w 0x2a4c46a888a8dbb 0xc4613b83109aa3 0x17ea685c0a11a15 0xb326a9c5d9061a) (w 0x2044014d55849a 0x356622a889c9aaf 0x25725c1c3811705 0x15aa6adc1d102f6)))) (q (q (q (w 0x15c1454d5d9656 0xbc417b86d880af 0xaf402b82c09abf 0x2bf62958afc80af) (w 0x1a126b0c9a107b1 0x2c02342c37906e2 0x2dcc4ae4b0182fa 0x26c60bc89b09ac7)) (q (w 0x1eb46b2c0a51955 0x125c250889d1acf 0x27c4f84d69891e 0x35b605081d09ad7) (w 0xb2a2ebc4670bad 0x25c4ef4d6f852e 0x35c605582ca93bf 0x309a6b9c45516e5))) (q (q (w 0x9541664d758896 0x5ec5574d778162 0x35ee22a8b089af3 0x15426bec0ad12b9) (w 0x35fe26886210b92 0x360617c82f30db1 0x25726c1c5711485 0x4c447b4d8580ce)) (q (w 0x362611d83649b0f 0x4041658c8b1b09 0xf1c1ca86d89b0b 0x362e10383c307c6) (w 0xf0c17a82ef0db1 0x78c3f387cb1b16 0x2843d64d8b83be 0x363e31c89a09b1b))))) (q (q (q (q (w 0x1b626c8c1290ced 0xf626c9c3cd079e 0x31aa6cac8831b1e 0x119c2ac4d978b62) (w 0x2aec2f784dd0a56 0x259425088b50ad6 0x1bec458863913d2 0x364c1ed82f90df2)) (q (w 0xb440cd88ab1126 0x28326cdc8831b33 0x22d44d08d9d8c46 0x176459186750bf2) (w 0x10c426e85589b3f 0x17bc2f8856b08ce 0x22c417684a11576 0x23f44f489651b3e))) (q (q (w 0x365437b86f90df6 0x66c4558893035e 0x8143d68d9b1106 0x366e2d28a04835f) (w 0x19444864da18cb2 0x25946d084a10be2 0x1be437d88fd13d2 0x22d44d08d950dee)) (q (w 0xbdc45886390f5a 0x200c4418d9305f2 0x2da328c2d10c02 0x14fc25681671916) (w 0x18b466284a307f6 0x9fc13a8ccb0502 0x17e45c786751646 0xa062ec88ad0bf6)))) (q (q (q (w 0xa042b08673171d 0x3682140cd93115a 0x26841ec86f711fa 0x19d45918623116a) (w 0x17aa6cac8830c02 0x1be44f48d691b36 0x180445a89a107b2 0x366e2ea86391106)) (q (w 0xa046cac8b11b2a 0x6be2af81af0ca2 0x83a140c49d1a1d 0x35a4486465185fe) (w 0x4640b28d0f8a32 0x1bec355896515ca 0xc5406a83db0de6 0xd341a886511162))) (q (q (w 0x220c15783d10462 0xb4443888030fce 0x30c66a4651835e 0xf6c37a86a70346) (w 0x30c2a98ca08187 0xf6c37986ab037a 0x1eb4168887102e2 0x58a061c80305fe)) (q (w 0x1aac57281191a1e 0xf6c37d89650de6 0xd341a880c31162 0x194416882af07a2) (w 0x220c40181af0fce 0x366c33a40c390e2 0x357445746519162 0x27a44b289bf1ad2)))))))) (q (q (q (q (q (q (q (w 0x14ac29386f90df6 0xf4430c83d90556 0x18bc33788b51342 0x22ac44986230c56) (w 0x35a466a462f9106 0x6f402981a2937f 0x4a435a86a90cee 0x15ac38c87430246)) (q (w 0xbac172867d1ad2 0x209c4558893137e 0x14e42e833b02e2 0x2f424dfcb8f1345) (w 0x26fc6504bd1805e 0x1ec53b83d10bb2 0xf6437986ab037a 0x1f9c0b888ad1b1e))) (q (q (w 0x97a687c88310e2 0x29dc164802f0c82 0x14c1e8822f0556 0x22c431786510aa6) (w 0x21c43f388831a1e 0x14e0618803035e 0x364c17b8d990f59 0x1bcc35581d88187)) (q (w 0x30c3f3817107aa 0x21741ba880305a2 0x157c6cf8d94835f 0x220c1ec86f711fa) (w 0x217444187cb06ea 0x220c02987cb035e 0x1bcc6a241af90e2 0x5c40ec83d58d56)))) (q (q (q (w 0x14c3e581af0fce 0x200c441885d10e2 0x6be33488b280a7 0x14e029862f90e2) (w 0x14a328c639035d 0x14e441880303d2 0x2af461f806512b9 0x14c0fc8c071882)) (q (w 0x1dac2d288b09a1f 0x286c65f86150cba 0x5fc31c854d140a 0xf6437b88fd1166) (w 0xc7c68787cb06ea 0x14c441885d10e2 0x6bc0618882863f 0x35f416640c390e2))) (q (q (w 0xd7c11d8aa91096 0x25f406181af10ba 0x1f2c1ba83d90de6 0x2174438831f1a1e) (w 0x2af2061c0531106 0x75c0fb87ad0142 0x30e02988830186 0x74218fc6230ed5)) (q (w 0xc52687c1d31b0a 0xf4411883530ed6 0x22c417f80c3055e 0x22bc2ea88b5192a) (w 0x27a432086750c72 0xb4444183db0df2 0xabc06183d106a6 0x7c443886691166))))) (q (q (q (q (w 0x357606187e71106 0x27a42f885a51435 0x128417683db0df2 0x317465083d09afb) (w 0x22bc6be88b10c72 0x220c06186010c82 0x6bc02981ff0f5a 0x35746cf4d7d90e2)) (q (w 0x35a44848a1a9b0b 0x294c32c4d938c02 0x294e64a85a50baa 0x22bc6c28d931161) (w 0xf6437b88fd0c82 0x21746be87cb06ea 0x35f643881af1106 0x1e1431c86fd1ac1))) (q (q (w 0x294a6b0c8831b0a 0x28450d87ad05da 0x190445786011a1e 0x1bdc37c88fd13d2) (w 0x22c431c89a107b2 0x357444180531ac2 0x7c443881af1afa 0x30e06187e71106)) (q (w 0x2e6c5c685990b81 0x123c24c85f7113a 0x286a529c8ad19aa 0x1bf41ec866906ee) (w 0x123c0f8856b0e86 0x2e6e3f385530bf6 0x1eb405981ff1a1d 0x15ac64984a1113a)))) (q (q (q (w 0xf643e586fb12ca 0x220c45a89a11462 0x35863348a169abb 0x294a6bec55f0185) (w 0x30c2a988830bb2 0xbfc3d68d6100a6 0xb444388d7d0fce 0x12242a381d094a7)) (q (w 0x7fc6b08cbe9b0b 0x1eb444e80a11b0a 0x294c45884a1092e 0x14c66a8b75091e) (w 0x35f43f380c30aa6 0x294e168888310e2 0x357445885d91735 0x154c029885d03e2))) (q (q (w 0x21c46be87e70186 0x21c2029ca531106 0x1b62029c0531ac2 0x30e17782f5078a) (w 0x294e46f8bff0911 0x14a503c669140d 0x9fc63540c38186 0x2ffe1e580529737)) (q (w 0x11a424180d11491 0x2b4c2fd854b1996 0xf8c3b5866f165a 0x11a61e486d91736) (w 0x2e9c4d689390f59 0x4a42ab85550a56 0x15ac2b68123133a 0x1ad44b281bb037a)))))) (q (q (q (q (q (w 0x22ac44987710ede 0x1eb2241c85d104e 0x112c44e8ba71076 0x21342a58927197e) (w 0x175433a8623165a 0x35a42d284830bd6 0xf2436c8669140a 0x22d46c58171078a)) (q (w 0x1f9c1e284691162 0x21c402980c317fe 0x19bc29e890a88d3 0x29fc65f876b0c46) (w 0x2e6c1f181d70402 0xf141e486d9116a 0x281229ec85d00a6 0x1f2c63389398cd2))) (q (q (w 0x80453f8bff8f5a 0x2ffa6aec8b50406 0x343c1b683950142 0x22d442e8d5d07c6) (w 0x2ffe45883c90db2 0x24225c9c2011725 0x14f45ff4d0f892e 0x11a440183c510e2)) (q (w 0x26fa234c0530186 0x3043d6453d915a 0x1aa45d381bd0346 0x17c43a1899d0d6a) (w 0x1694241856b0e32 0x5c43348a051ad2 0x14f445888b51b16 0xf2c33986d90fce)))) (q (q (q (w 0x30c43883c50792 0x30602984690aa6 0x2b4c45885a5140d 0x1cec47e865d0b46) (w 0x32fc1bd81eb0ad2 0x1b643f38b930f96 0xf141e483cb0ce6 0x30440188b50aa6)) (q (w 0x30c029885d10e2 0x14e4388d6108d2 0x2d7c0c88a4b17cd 0x8e42c840c188aa) (w 0x1bfc34e812f0046 0x300418c831d151a 0x30e121835f06c6 0x34ca234c8fd1419))) (q (q (w 0x19c5f34483861a 0x9ac2c6453d9496 0x19dc3a6867d0472 0xb0c043808d0d06) (w 0x364234ec243057a 0x4dc3e546ff8246 0x6441b1895d06f6 0x74c0e881190202)) (q (w 0xb4403d82c08e33 0x1a7416982bc940f 0x251418c831d0746 0x1bcc482897d11ca) (w 0x90c0f483d90cd2 0x28442ec8b288d3b 0xb7c06188b11462 0x25f447288fd057a))))) (q (q (q (q (w 0x90c37986f7120a 0x22ac41388930d3a 0x2e3c55f8c0c8187 0x22c43f385d902fe) (w 0xf6416882df03e2 0x2512506c8ad07ae 0x1bcc061897d0746 0x200c33488b3141a)) (q (w 0x224c45a89a10d3a 0x90c44188271156 0x14c423865110ba 0x24e443840c390e2) (w 0x18c425140c38186 0x5c45c988028d3b 0xf241e586d90fce 0x7544014939878a))) (q (q (w 0x1ec0b581190372 0x2a361e28cec941b 0x17ec5c78b370b59 0xb5445887ad0bb2) (w 0xb5616888ad05ae 0x200c3d682030e31 0x1fe03d808700fe 0xb6c45885d913c5)) (q (w 0xb5403f8a0904c6 0xb0c15e801b05a2 0x209c45688ab1126 0x6e1218589116a) (w 0x1694458830918d5 0x8c41045ad8b46 0x20862c6858f0472 0x18a22d6c5ad1519)))) (q (q (q (w 0x8e429387450eea 0x1d162c686590cba 0xd8a3bac8fd1536 0x1d1200dc2430036) (w 0x1b944be89230efa 0x22d43ba86cf0036 0x6e18c82431166 0x2344018a7f0e31)) (q (w 0x1ec03f82d51412 0x22ac44982c3057a 0x1dd645a8379104e 0x70444e80c11005) (w 0x7e456801f080e 0x310454684f312b9 0x7044018a7f0796 0x7c340805100fe))) (q (q (w 0x163c2b882390e96 0x1b4c54d868b0b1a 0x209c44987750d9e 0xdb41d2831d0486) (w 0x6c1bd87cb06b2 0x19a445985ad0746 0x21c402988470186 0x2b8a03fc85d116a)) (q (w 0x248c15e858d05aa 0xde403f86e50da2 0x22ac18c83a30036 0x211c42e8243104e) (w 0x19a445985ad00a6 0x6e06188b510e2 0xea415e82d11271 0x73c2a485d280ff))))))) (q (q (q (q (q (q (w 0xcd440186210402 0x46441080e50246 0x15c445988271126 0x211c42e82430b1a) (w 0x3dc34040c180a6 0xa241d380c1003e 0x1c8c261807f050a 0x149c19d83450e96)) (q (w 0x15c411c8623197e 0x163c32c865d0e8a 0x1a2c376877d0b1a 0x1b844be86d11246) (w 0x224c1af86e50dce 0x211c42e8243104e 0x21c433485ad00a6 0x7e00d80c3116a))) (q (q (w 0x1a341b28a0d0751 0x8e42c687570dd2 0xaf416a86850e9a 0x22cc41388ab0586) (w 0x1a7c097407f8486 0x8e4410874b02ea 0x16342c78d490046 0x25bc54d83a906ca)) (q (w 0x1fc36686cf0dda 0xdec12188271126 0x1c6450383e28047 0xd9437f880314fe) (w 0x16343ab899b0dd2 0x1a1433e874d0472 0xde40118289050e 0x6c00f836d06e2)))) (q (q (q (w 0x22ac44982430b5a 0x14c423885d104e 0x21c433488b50186 0x6e4388669140a) (w 0x7e04680870d01 0x6e43886510035 0x200a011c5d90bf5 0x14f42e94053933a)) (q (w 0x1ae4398853080ff 0x30e2568ca48183 0x287207bc2f91735 0xd5c097c8710cd2) (w 0x176c5b342878036 0xb56099895c8513 0x2a2218cc5530ed5 0x12b45b3431d895e))) (q (q (w 0xd161bb83d8866b 0xc8a1acc3770fb9 0x244c2b644078f26 0x1435281768987) (w 0x14f649b82c282ef 0x123c06e45ad837e 0x2782346c2d10ca3 0xfa4283469f8102)) (q (w 0xb340fe46a587ca 0x86407984068d73 0x1b360588c80880f 0x254a370c0ab14f1) (w 0x100c51c46e58102 0x1c6602481648ddb 0x5da398c2f71aa9 0x34323a2c089011e))))) (q (q (q (q (w 0x8ec4964775852a 0x147424a8ada8f27 0x2c416743ff87fe 0x244e4b78d889043) (w 0x1aba372c2dd0dc9 0x125c3d949139226 0x233a49bcc630f56 0x15ac2b484a10a3e)) (q (w 0x1b7e36f83609273 0x27861ba812114d5 0x1fe2503c2f10595 0xd043e04a0d99a2) (w 0x2a543e243419452 0x4843dd4a7f9452 0x1772546c4fd133a 0x24c0df45dd8522))) (q (q (w 0xb32569c11f152b 0x3482571c2f70496 0xe640b24b29801e 0x1e2a5ffc0491737) (w 0x30d2600c3050616 0x125c64f4c359182 0x21450f4c6385be 0xb7c58c4c8185ba)) (q (w 0x327e22d85ce9633 0x2bea652c30b1b2d 0x30ba39fcc930e7e 0x13e408b4cd185be) (w 0x27446494ced81f6 0x259c49a49d1892e 0x119c2264d0d9926 0x348658c8c271926)))) (q (q (q (w 0x34ce2ab85550e15 0x305a6a4c5530ad5 0x2e8a654c2431952 0x23325d1c51f06ee) (w 0x15ec32b4d5d8bb2 0x260469e457f8afe 0x35860f483dd1303 0x3a6b4c4ab0045)) (q (w 0x6544124d7d8776 0x338445e4d85832e 0x2c0088d2a9b13 0x362e33488a69a57) (w 0x57a6c8c07b01b1 0x190445141138226 0x14de1c5853682bf 0x1e6a475c8eb06c9))) (q (q (w 0x1cda6c9c1f103ee 0x1c9c0784d958266 0x90c66f4d99938e 0xddc28f865c99bf) (w 0x13bc27b81609b37 0x368620185909b3f 0x368e09b809b0395 0xd643f84da58eca)) (q (w 0x216c1bb88a886b3 0x2c0c1bb8cf89b4f 0x36ae08a81689b53 0x3c00580110ed9) (w 0xf3c1e68c3a9b5b 0x2bce0bd8af29b5f 0x3c00580110ec9 0x36ce0f887e49b63)))))) (q (q (q (q (q (w 0x222a6dac9550fc1 0x77c3f04db78046 0x36ee334886a9b73 0x2ca26dec185103d) (w 0x77c3ef4dbf8552 0x200460b88089b83 0x37160b881bc9b87 0x34026e3c5a519bd)) (q (w 0xc246e4c3c9078a 0x77c0f3879a9b97 0x6f46e188029b9b 0x1d0c39c86b5138e) (w 0x28ae1048a2a9b87 0x2f666e68bd90f39 0x373e43780930ff5 0x22a25fbcbf710f1))) (q (q (w 0x2b926e8c56d0a3e 0x1a4c01d4dd383be 0x1614035403b9a66 0xa142ea8a8a9bab) (w 0x375e22d82289517 0x37663e881f51115 0x376e0f481e30f89 0x37760f481f50f75)) (q (w 0x377e0f181df0f71 0x377c3dd81eb0fad 0x37862ec88129bbf 0x2b7a6d8c8bd1b61) (w 0x57a569cad3092e 0x2b0c2aa83430b4a 0x19a447e8739114e 0x1abc355849f093a)))) (q (q (q (w 0x22a46108dd315f2 0x21bc44f88910fca 0x2b820afc11f15a6 0x1f0c049849702e2) (w 0x2b4e3dc87d10f92 0x378e43c86691199 0x231a0afcad302be 0x370c2b64ad38806)) (q (w 0x22a26f2c093092e 0x1fea6f3c7c90a5e 0x14bc43e4de99946 0x37b62d289dc9bd7) (w 0x37be3e581f30f59 0x1e6a695c7af1a55 0x2ed65da87b903e6 0x37c668f81eb1b59))) (q (q (w 0x1f0a6f9c5a51111 0x125c4794deb9bd6 0x23ce2b4856b1bce 0x37d60f381f30f75) (w 0x37d43ce81e30f31 0x25ae1c3896a9beb 0x37de3e481eb0fc9 0x37e63e881eb0fd9)) (q (w 0x37c468f81eb0fd1 0x229463388a29a3f 0x37c63e488a90f56 0x28ec6fdc5d900d5) (w 0x57a6fec6490792 0x55c15c8dfd0796 0x191431f852103c6 0x37fe5258cfa82bf))))) (q (q (q (q (w 0x1924530845516be 0xedc0af84fd0572 0x25de247897682bf 0x380645384990f69) (w 0x130a701c0931831 0x381604984c3892e 0x31a639c849918d1 0x3412703c2990ba5)) (q (w 0xce2682c00f0016 0x34a461a4e09878a 0x3836325862e9c17 0x3832707c66911a1) (w 0x4ba0afc64502be 0x57a097c3570c96 0x1914651415f876e 0x57e0af8ca38ff6))) (q (q (w 0x125c2b68c310e71 0x57e1db815e9863 0x17c2526c5a51499 0x19a43e94e0d8ece) (w 0x57e0af87c30c8a 0x11543258cfb16bd 0x147c62c4e118c92 0x385617089dc9c27)) (q (w 0x1fa41e283071b59 0x77c6e683e31566 0x24c6744ab383ae 0x373646688c9114e) (w 0x21dc4378dcf19d1 0x37366e6866910f2 0x18fc707ce0f10f9 0x147c6f24e178c8a)))) (q (q (q (w 0x1fbc45988a702e2 0x37326f2c669119a 0x21c424b851f18b2 0x37366f2887910de) (w 0x384422a8a4b16bd 0xae46fe864b1b9a 0x192451d8e170796 0xe241e58ab30c8a)) (q (w 0x174a0afcca302be 0x252c15f4ab3843e 0x36b63f48dac9297 0x22c20afc3b702bd) (w 0x21c26e6c7d10a42 0xa6a6f2c7c30a42 0x2545f94a5d94ba 0x38460a48b5297e7))) (q (q (w 0x1ed270bc18d05cd 0xadc23a43f587ea 0xd561aa8cec856f 0x354223ac0b30ebd) (w 0xd5c546475f8572 0x33b61e08dae951b 0x35e26a8c1f91b0d 0xbc60a4d7983f6)) (q (w 0x278e67089e2982b 0x175a2d5c57b0b55 0x79437245d78afa 0x353e0f28d4e8dcb) (w 0xd0a504c2191411 0x8044ab43438afe 0x361e24c847a8aff 0x12da6d7c0651665)))))))))) (q (q (q (q (w 0x50c10f44b787e6 0x8841d74e198292 0xb46d78e191c37 0x64c0e881cf05ce) (w 0x1db40f587bc9c3b 0xab61568b289c3f 0x21f43d282e11bd9 0x2322710c87910ee)) (q (w 0x1ed446688d1149a 0x388e39e866913d2 0x388c2b64e258ad2 0x154c2a78455126e) (w 0x37f43248e211c4a 0x75c1db8e218572 0x57c1008cbf0406 0x9446eb85d29c47))) (q (q (w 0x8c4530833906d6 0x38941e28e0a9c4b 0xae40c8818d0536 0x57c71181c3076e) (w 0xf247054e238792 0xedc71183870706 0x32fc09c80cc9c47 0x3822066c3e30a32)) (q (w 0x4e40e7836b01f6 0x9bc13c8bb51332 0x38261f183cb060e 0x6346eb81491c49) (w 0xc1c7108a4116be 0x382c0af82b914c2 0xf8c1db83c914ba 0xf1415c815f019a)))) (q (q (q (w 0x382470540cd9c46 0xedc0af83c5019a 0x382a066c3c91c46 0xf2406683870706) (w 0xedc15c8dfd076e 0x33632586450c7e 0x305a0afc00d1b5d 0x20226fec5f11256)) (q (w 0xff45234d1b9a36 0x388633487a49c13 0x2ecc2814e238f6a 0x32b443e887910ee) (w 0x249c4534bb38cd2 0x389633487c2995b 0x52451e4e278fa6 0xd1c671836a9c53))) (w 0x19c7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1188999232510689289),(13,117660227911766),(15,122406174417886809864421391),(17,16174940336),(29,2158003674857811194098233012127625928064192570379259224078),(41,7896026205551489368087),(43,91284893901607603404111910),(53,1062973769357050028),(54,16616688715103144019930474951534026758),(55,1121528814205796553),(57,53199119357155448965939336),(59,544755278406032920444406988938),(63,1026944973747601547),(93,927837191354318991),(94,9150670557827942441133),(96,2434136767347830231678982132613144),(97,1085492868750647441),(102,12953509935),(120,465561775529117575319551556915063255744546),(123,132503567720617),(124,534854176828936409132123234440),(129,98416425255046),(133,63475173277808086433841299),(137,55617266144289887205113992),(151,12483747926),(169,963870386017198219),(175,8929188004810353401995),(182,123615100178952994481725446),(187,163425615864559321056148537350),(208,25942769225122153660684405521057138665577108447258),(215,133055268962363),(216,14832279698),(236,10551785325185745502233),(254,1425454),(265,80273610948643),(270,91819019944070),(271,94018043199622),(272,98416089710726),(273,124804368777350),(275,122105197422654854925770786),(276,92918531571846),(277,95117554827398),(278,99515601338502),(284,23757471843),(291,10846928735012546469894),(292,10847144907794660253702),(301,1035927981531660455),(302,1035923583082487942),(303,1035927981128999046),(304,1035927981531652230),(307,932325396946477086),(312,101716571013289),(320,18777373889420711876228171802628988962),(323,14362820694),(324,9187564045975227744456),(325,1342104577746755594),(333,837765199746654346),(337,6715331001493094449206),(342,1067478468093370536),(345,869296444452053046),(346,16376365229),(347,130302598029450),(362,64684283546847403920375894),(364,115462278439071),(371,824246703410593939),(384,7121262966551994310710),(385,16926990841650492131713038),(392,8855301948225745174700),(393,23757496419),(396,16376537181),(398,1085497268072161425),(399,16175038581),(401,11289920815357093109778),(410,75264524664629064541733009),(411,1089971177462849682),(412,1089973376486105234),(416,1116992773347090489),(417,7626485626920758319577906935300162),(418,1441218405574565920),(420,116560246309013),(421,136355885244595),(426,134700644655253),(428,9150404801458388541468),(454,13097638680886774136866),(456,16712081601),(461,1116998273120780440),(462,11806208971939372072977),(490,1292568830874476569),(495,8892141388229699272872),(503,14794739153262386675778),(506,8929151952371149299727),(511,391856603189739542),(515,282270278373146871828672757766),(517,16175136849),(518,12027736550504451858438),(543,8855486620551492485288),(544,202865801560096),(545,132506453745868),(550,181424519471114),(551,1035945575999725773),(552,113813211979918),(562,102816284008602),(564,1896143544348737592),(565,4169450606598625550368),(568,1067478470241165512),(569,435806883542358030672054009992),(570,932341339932188702),(577,1085495067438227601),(585,13245271208861257801798),(593,1085492868750647503),(594,1026937277300465809),(602,131955422773392),(603,117112015798416),(606,15167496267),(608,391857152744218649),(609,34155401386872211895402510),(610,1522279351851835410),(623,94018647244934),(633,55616823422433217888854151),(634,16443416783),(665,1121521666105204940),(666,1026940026482163865),(667,65288746528717261354746001),(668,194068164771872),(669,16174096465),(670,1292558934397468686),(672,2434166482744992868098160277864488),(684,30226576963107594317611036),(688,125359158263965),(689,4464634540573453647904),(690,1089992070465749194),(695,299615645461909798531929210897),(697,4316799350066922192914),(699,1859799),(703,968380033428299918),(723,1585333595127021600),(724,13282160193960348811304),(725,297137347494716228791800496162),(726,14206428078128464511811598),(727,13872496542763753201720),(734,1117024664621465768),(735,1080992019110232232),(736,74962293209726508034818248),(737,1117024664621293736),(747,4021809089018348453932),(749,16175087821),(750,132506319282349),(769,13208395741161340067878),(772,93696068076206599713513494),(773,13208386727914704101446),(780,4464634531777360625696),(788,1675403390463148084),(791,133055269781590),(795,1117027414004367540),(808,6493907013966452818001),(809,1020120928945452853645913292880),(817,133056343523430),(821,26106282042),(827,14351864145614343323654),(828,8486466158039661658246),(829,14499438098204019736582),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,123617129618052973334986786),(835,1508763056686546982),(836,3023169),(837,3514655),(838,5350195369497797992497),(839,166580374143008),(841,3350793),(842,3481873),(843,3514641),(844,114363101986955),(845,3350805),(846,9187582063122516156623),(847,14508844000472858901004305),(848,3514649),(849,3547417),(850,188022327369750),(851,3416349),(852,3547421),(853,3383583),(857,932333094467485835),(858,3547423),(859,14794739135668052885538),(860,96768164479022),(861,26576044090),(862,26844479546),(863,120960171851915),(864,12618036865563303231567),(867,3186987),(869,1288059732078305294),(870,1040445325188653191),(872,3481903),(874,34155991687194967395319822),(875,3186995),(876,963869287847886934),(878,3055923),(879,1589801458478759958),(880,932341341543014539),(881,170978420654112),(882,292759816382890001),(884,3547447),(885,3383611),(886,108202661326189092844003375),(887,13872496542762075086873),(888,80273610948675),(894,3547457),(895,117570471175457090184601610),(896,2028448957264014187361744988487686),(897,27112915002),(898,14647165200672710262850),(899,27381350458),(900,14942313105852063088706),(901,15052993570294320398402),(902,3187015),(903,133604220297363),(904,3187019),(906,3318091),(908,65288783422201560281809041),(910,3481935),(911,3514703),(913,3318099),(915,3383639),(916,3449175),(918,3514711),(920,788222853254332551),(922,12323911273100780077126),(923,711649014735487006),(927,4169450606598893985824),(928,3252579),(930,1602473784304346536324238242103311),(931,1035908187906162790),(932,1089951383434608754),(935,1661885444017373222),(936,2941263),(937,1400676665629884454),(941,2271889873848535090615370251567138),(942,133053390700598),(943,1080969473349263407),(944,111526358554691710335696904),(946,1080944184179867760),(949,16376537308),(950,702641815480746012),(953,3383667),(954,842269348726972551),(955,222109201236019),(957,1116972981198831736),(959,113808983597127),(960,98417969029258),(963,396360199998488593),(964,299616552525258930575983132742),(965,1026919683100868776),(966,238048629882912),(967,1445717610041311280),(968,4169450593402942259232),(969,102816082411559),(970,4464634531228745654297),(971,716158662750707862),(975,24181431311140196295327758),(976,1950089428668301334),(990,684627416971264024),(991,4169450597799847788561),(1004,23879015370781403396653070),(1005,824246703410585742),(1018,1589806406348177440),(1019,1121528809910419486),(1032,133606166577322),(1033,1085497268072095913),(1035,450658537199416747288189943862),(1037,837749804301860922),(1039,864771402066083904),(1040,932341341542989959),(1042,927821796849270862),(1044,64684431147823790921138262),(1045,125903880405126),(1047,299615645461891771489036132384),(1049,596758433233301074223644999712),(1051,176477522493472),(1053,34155069322960886986653713),(1055,1094477525197996179),(1060,120960574505107),(1061,133605428011155),(1062,4464634540574997348384),(1129,200118431744044),(1130,864786795631353905),(1131,1504264403250921542),(1132,196819561537603),(1133,196819561537571),(1134,125359158403281),(1135,113813011112078),(1136,911181903773496907051444265040),(1137,11142049619144025038865),(1138,3383655),(1139,2629919),(1140,1445673074652561430),(1141,16624574905800796888285198),(1142,1117019161626460249),(1143,8486186887577791701081),(1144,1445681871819456550),(1145,106394622792125097779626016),(1146,1117025764669882573),(1147,5903674262249538740366),(1148,2941215),(1149,1292568830941724704),(1150,3449209),(1151,31133086873890827477975062),(1152,1540347076943732806),(1153,36574286156377732283760672),(1154,3383599),(1155,4464634533977927385120),(1156,36574175471417936736157721),(1157,4464634531778367258656),(1158,1585315452715278367),(1159,13872496542763753201752),(1160,2892063),(1161,1292624905967648790),(1162,87421241942158),(1163,34156139369264188121284678),(1164,36573843430029008950460454),(1165,1080990364070625361),(1166,1080950781651853342),(1167,120956950569102),(1168,102816283967647),(1169,3481959),(1170,3088695),(1171,14765670607),(1172,133605428486346),(1173,3023183),(1174,102816082608270),(1175,11142297321521979711530),(1176,1094507215367856330),(1177,3023151),(1178,11806425149669892284448),(1179,131955220938833),(1180,106394622792062421254275089),(1181,932333094467477639),(1182,1585329197147168785),(1183,124523824041323385426673696),(1184,1094477525801844870),(1185,968374535870169230),(1186,11437526296992653131814),(1187,3210093795282921119769),(1188,129754184671371),(1189,14508844018487257410519054),(1190,226503757856800),(1191,16175136976),(1192,16175087818),(1193,2398292919958622093326),(1194,10536615994),(1195,968361891486441614),(1196,13577348635934461657136),(1197,932341340871843994),(1198,963850593868234838),(1199,6715330993791546343470),(1200,55011991514685236757053486),(1201,55314591967526261657600136),(1202,3514721),(1203,2892097),(1204,414375150545666080),(1205,1085473625350676640),(1206,2744623),(1207,3449143),(1208,157786093256736),(1209,86322065752122),(1210,6862904954082770862138),(1211,1040449725315760209),(1212,13893214362),(1213,1445681871819423758),(1214,3383607),(1215,1022428728394137754),(1216,11843201539279130247199),(1217,19647073926779507122053142),(1218,2810167),(1219,1292563883072208918),(1220,1876188),(1221,2810143),(1222,26599578080272879938953242),(1223,26599578134303431016529945),(1224,1292563883072307222),(1225,106115020226720),(1226,1292563332980850710),(1227,819735405792378934),(1228,7121267458605139001480),(1229,3547439),(1230,963870386016215063),(1231,2810191),(1232,9150548936445525671993),(1233,15302631624),(1234,1117010367546597430),(1235,2892119),(1236,932341891634380959),(1237,102815008735374),(1238,14315123807345938333762),(1239,788217906391629963),(1240,720663362091032723),(1241,842261101920067731),(1242,7084265876919165763648),(1243,102816149790886),(1244,842269348257251467),(1245,129755929600175),(1246,932341340804694166),(1247,1085497267870998704),(1248,2398292928205429145614),(1249,118208238706835),(1250,9150301218122102784120),(1251,3383631),(1252,2892111),(1253,3246987288378477903886),(1254,2941271),(1255,2744607),(1256,4169432585602442068000),(1257,26599578080260235488075790),(1258,14765211723),(1259,1026935627563204762),(1260,13208413754460270542886),(1261,19647110820264355939139598),(1262,4169432583401338306577),(1263,842269899086766219),(1264,3210026233041166532633),(1265,9150670557827942449320),(1266,869295345141883022),(1267,8486340030308973068315),(1268,3481969),(1269,869290946491195534),(1270,1654957),(1271,131955691233424),(1272,1040445877024571527),(1273,34156139369243293977493518),(1274,968361341596418201),(1275,7084382987553988771984),(1276,1035929631336022183),(1277,1026938926702100680),(1278,968387732895285383),(1279,1121521666105114777),(1280,3394561240968422752270),(1281,819740897712545809),(1282,7651246166),(1283,788225053955334286),(1284,2028404386284037923462673126735878),(1285,927828394320977935),(1286,7600878300365559554063),(1287,13872496542212319518776),(1288,1693419988129865753),(1289,16710942806),(1290,226503757791264),(1291,16711041110),(1292,136355750281302),(1293,8053997654),(1294,7651115062),(1295,2398292928205697581070),(1296,963884130382315659),(1297,936862532081139847),(1298,4464580488031405129753),(1299,8486322025257252348046),(1300,1116976274834137143),(1301,1085473625417654417),(1302,102816283836555),(1303,120960373448863),(1304,66526628028441),(1305,113257751429198),(1306,16175087823),(1307,87421509361679),(1308,13208332681418425950255),(1309,16242229475),(1310,932333094467453063),(1311,7852630109),(1312,15167873163),(1313,15167996013),(1314,15167496235),(1315,13893157006),(1316,8892393606303452627088),(1317,15167774859),(1318,13577348635934461386769),(1319,13872496541113814548536),(1320,16175087786),(1321,8855432564711244300430),(1322,932356185352691847),(1323,7084261359569871495198),(1324,16710811702),(1325,15168413898),(1326,6862972516324592582815),(1327,2040035),(1328,1859767),(1329,125358420082888),(1330,118211057238163),(1331,118211057508499),(1332,64987400666154528100458639),(1333,2398328961401299927062),(1334,68916704763853643288092819),(1335,14764908653),(1336,120960373448851),(1337,8412683686994054299790),(1338,15839494325),(1339,11745468558),(1340,96218677321870),(1341,13556752411),(1342,8412683685344451289230),(1343,1116998270905163831),(1344,1445681871819456526),(1345,1103514963975757970),(1346,8560329705973257461929),(1347,1026942225102790801),(1348,1085497268072218825),(1349,71635164107590728847581198),(1350,711652309847171095),(1351,720663361620656174),(1352,14094557338),(1353,1080943079768596527),(1354,10551893420373096783894),(1355,950371132476932238),(1356,133605092835482),(1357,3449191),(1358,1040449725315760270),(1359,936862535503962271),(1360,864793395117564060),(1361,102816485294234),(1362,102815746965555),(1363,31435871654542306642878486),(1364,96218408804491),(1365,14094393483),(1366,932356186829086879),(1367,720663361889640587),(1368,1094477526070542490),(1369,1017924576259162246),(1370,15839469781),(1371,954875282531164297),(1372,414379548592177184),(1373,1585329197147226129),(1374,87971601817742),(1375,1679514),(1376,13960339654),(1377,1585317652208025625),(1378,963870383466553398),(1379,26599578134303431016529942),(1380,157786093322272),(1381,14094540954),(1382,10551929440923711389721),(1383,16926990841650492131688462),(1384,1022432576684834975),(1385,8855473044873370263623),(1386,86446313061697219199238175),(1387,4169378540207890579470),(1388,188572150399008),(1389,3247018814125625311254),(1390,7626978365443625745080110658355225),(1391,157785824821280),(1392,3246987262537337356302),(1393,824254950418817166),(1394,10551803340134145040406),(1395,114363102093451),(1396,15168282826),(1397,15168299213),(1398,716156463458951310),(1399,193528072962080),(1400,15167996043),(1401,5866771764703841624203),(1402,3246987288378746650656),(1403,16926990841650492131721238),(1404,3246987262537337356310),(1405,1657386792527921231),(1406,1585333594590093344),(1407,1035925232752582790),(1408,932347937874485393),(1409,819754099772031030),(1410,6774572421017909044438524787998786),(1411,36574175493948582075686982),(1412,114363102478471),(1413,4169450606598894059600),(1414,1049444827861950624),(1415,34156139369251542462447686),(1416,4169450606598021529670),(1417,36574175493948580800577606),(1418,569517707961641409315949715604),(1419,8486466158589753508040),(1420,13577312604387052888111),(1421,10551929453568162258970),(1422,289712427268365160154757873716),(1423,13208413754460270772294),(1424,3394597274164025098262),(1425,136905507045596),(1426,87971601760395),(1427,3394597274163891191830),(1428,1026919682631098536),(1429,61146942257473754413815136910865662018),(1430,136355885244596),(1431,27808245686013319186735121),(1432,136905372598473),(1433,73147908202978552159813771),(1434,11437373169657520209951),(1435,16309387477),(1436,792729752825897095),(1437,4464580488581832179744),(1438,224305472954378),(1439,12322934004626561294410),(1440,1540278906819895321),(1441,10551893412126692425745),(1442,96718234826095207838384153),(1443,133056343654570),(1444,792729753094414482),(1445,132502896615566),(1446,238048629948448),(1447,188570606698528),(1448,1851597),(1449,720663361621205127),(1450,120959836577951),(1451,87421443268750),(1452,8486322025257252274310),(1453,87971601694743),(1454,1657421977235554384),(1455,1017924578943811722),(1456,8486479672687237652682),(1457,14765604891),(1458,14764564507),(1459,1121526064889823432),(1460,14764630091),(1461,896312544523829383),(1462,132506721845421),(1463,34155991687204313848217632),(1464,1117025764334338260),(1465,14765605011),(1466,414379548592177181),(1467,133053122240658),(1468,827042477460455760500823244872),(1469,14564368591),(1470,1950076232918056982),(1471,132505916842195),(1472,1117025764334338265),(1473,175929981149209),(1474,8929066404872709161106),(1475,1085463728604979342),(1476,10551929453568162258958),(1477,932325396946477102),(1478,132506990485703),(1479,132506990485680),(1480,133057082081482),(1481,869291496448450713),(1482,1504253408134668358),(1483,8296332496021207130562548075782162),(1484,14564368538),(1485,75263602025642968384438408),(1486,6899902026121131114550),(1487,3246987288378746339342),(1488,176477790994464),(1489,4464526444836547911712),(1490,1020120928945452853645846184016),(1491,106114214731921),(1492,120959836577963),(1493,16376365165),(1494,1026931779137937562),(1495,14765211787),(1496,14765482123),(1497,62480653000066298418829442901250596886),(1498,85772108693537),(1499,136355616858326),(1500,15502876726),(1501,100061531258905),(1502,6774522901905032740218755923238930),(1503,12618099930801560543254),(1504,13577821562824274280528),(1505,74962293209726508034818217),(1506,932341891634348177),(1507,1040445877025063113),(1508,1085492868817739976),(1509,109413622153383),(1510,123616834470152191827386402),(1511,896316391606640786),(1512,1049465169229701263),(1513,15532703509397612847192),(1514,869295894964723857),(1515,1040428282691272873),(1516,86871888756769),(1517,125358420066458),(1518,1085481323207401670),(1519,8929066404873044705419),(1520,1950152650117210126),(1521,941365585442832528),(1522,118208171499662),(1523,1026934528051200142),(1524,12322888959833657434129),(1525,788210208669253766),(1526,968361891486351495),(1527,1441187618107924497),(1528,968361891486474387),(1529,87971601719435),(1530,15168299178),(1531,8855274904080005603375),(1532,13557383277),(1533,6288294749438710112992674367979542),(1534,11031603344631304355874),(1535,75263602025642968384438417),(1536,8892357563211104788625),(1537,1445686270402904102),(1538,116009148244110),(1539,13557293213),(1540,13556883499),(1541,1089992620221554834),(1542,1094500067468443802),(1543,1360178899908419626),(1544,87421510402063),(1545,1049465171377447046),(1546,837770698042761351),(1547,12322888959833724805134),(1548,4169360520861242884110),(1549,7896044219949998620695),(1550,12617969311018801094687),(1551,105563720646689),(1552,7600896314770914394139),(1553,160949132097932079029763121166),(1554,26296202859679909463449614),(1555,1504264403250921486),(1556,827016490278240978391219650574),(1557,7600923311624432263215),(1558,34155991790799201449361446),(1559,7600923336362504347663),(1560,284760365027428262978540658720),(1561,8929021365024385925136),(1562,1089970077414260850),(1563,8412584591307564245127),(1564,68915892971992665942253714),(1565,837768498281513018),(1566,788217906391597191),(1567,788217906391621767),(1568,87971601784979),(1569,8412526042313250930856),(1570,810742502202261534),(1571,864790096045736000),(1572,7084337941660231131200),(1573,972895730300797075),(1574,842260551761551502),(1575,105565397917760),(1576,7084391984856363483200),(1577,8486466149785069477952),(1578,1094480267869478976),(1579,87421443252359),(1580,184174103887904),(1581,96218878623886),(1582,1117025214175502509),(1583,15168135341),(1584,15168037037),(1585,4169360520860639027232),(1586,837755296490463257),(1587,4464621029224211488785),(1588,1589814104137277454),(1589,16175136944),(1590,788217355763310608),(1591,968370137823658119),(1592,1860030081779941390),(1593,510083890325488161882828259462),(1594,7600878270131204579382),(1595,55617118610871343442477204),(1596,124258371461295),(1597,3394592766715301666838),(1598,1121502421899878560),(1599,4464621031972453687313),(1600,2914878323463230324753),(1601,792729753027223687),(1602,6457072074813548388382),(1603,6494042137350382952583),(1604,788223404620783751),(1605,96768768532615),(1606,8892141388779454971934),(1607,14765236363),(1608,716156463526002742),(1609,1585329197416046624),(1610,13577348635934797389872),(1611,111225640025577860217970735),(1612,8892141388778314014750),(1613,65289410570967669760229521),(1614,26599578134329822517215302),(1615,15839084683),(1616,16175038645),(1617,102266863599646),(1618,132506654679185),(1619,120960373448861),(1620,255041945181199821217651351566),(1621,13960339598),(1622,1089992070196510798),(1623,83568655515672),(1624,9150548930945954291766),(1625,74959009283906837427200087),(1626,136349643120727),(1627,117657945710681),(1628,711652312129151006),(1629,869295345141883040),(1630,91819892498566),(1631,136353804386393),(1632,824239005419749462),(1633,1089954680358510679),(1634,96768768655499),(1635,100615917871134),(1636,127004197142558),(1637,128104850071694),(1638,1121528814205788361),(1639,1080977172481056822),(1640,62266763971508573785415695),(1641,121508249124892),(1642,414375150545666077),(1643,837756402579759239),(1644,10335526995),(1645,125358218363022),(1646,1860114746121437222),(1647,108202698242195238399959087),(1648,16175112368),(1649,6789226077374404280454),(1650,824246703410618515),(1651,864776894657339417),(1652,12322934004626561294350),(1653,6604722595743782789258),(1654,11275575354),(1655,869289297358077982),(1656,824246703410593945),(1657,936862533691826311),(1658,9150675058121249792105),(1659,564555066033151200969620537478),(1660,1116991675178483832),(1661,1035945575932084363),(1662,1026934524829876363),(1663,8892393617298770231439),(1664,124806650757288),(1665,8412557571359201657000),(1666,1026919682631073959),(1667,8929151952371149840465),(1668,120959836577949),(1669,1085463728873529489),(1670,34155548960842945191600160),(1671,36574175471417386980343833),(1672,824254950485901447),(1673,122407429003676895716900930),(1674,1017916331868340363),(1675,1040437629345456297),(1676,842269899086971035),(1677,8486430102296889712670),(1678,11437499272096421175318),(1679,6641602578040793268257),(1680,500954136914577836717150744666767238479882),(1681,927840490828922958),(1682,792729753094529159),(1683,8486430115490425069607),(1684,837768498281513075),(1685,810742502202146832),(1686,1035926881885814886),(1687,24181431311148993462222862),(1688,9150620988537844391975),(1689,15052993575241854238749),(1690,1094476967924981783),(1691,34155548960833047976206358),(1692,12322780866295170981919),(1693,100949106358957323512569887),(1694,11437373169657520111647),(1695,931039112868091513011654033446),(1696,720663361889624199),(1697,1441214007527989280),(1698,1441187618577702937),(1699,11437247068317056942099),(1700,193528878202912),(1701,968367938397724810),(1702,23878056036510077672480790),(1703,2398328957001978265617),(1704,716158662683549838),(1705,132505111371921),(1706,792729753027199111),(1707,7895918079570966880271),(1708,117661367976014),(1709,529886699713699103678827380822),(1710,133056812695664),(1711,7896017208799139078230),(1712,26296534905579585715617823),(1713,8117531273812396523606),(1714,114363102257297),(1715,7896143326081379385360),(1716,132505044123793),(1717,1040445877024596103),(1718,788217906391629969),(1719,96768768458891),(1720,932341891634380939),(1721,14765645971),(1722,1504313883555913742),(1723,932345739992227975),(1724,87421711687819),(1725,13960339591),(1726,1026923530921771147),(1727,9003105580547723968659),(1728,8892294512816187367510),(1729,11409399907),(1730,927844337978490958),(1731,1504245711217238030),(1732,15369371760),(1733,133054732025915),(1734,7895994680903249608720),(1735,8966081495708430155833),(1736,6493974569610130817039),(1737,85771571175457),(1738,55314186107630342338822174),(1739,132506654736553),(1740,68623707732133345900019043124610875426),(1741,13872496536164938293303),(1742,1693488165703065656),(1743,8154420235271450837128),(1744,13208332681419566997542),(1745,5903674260600472608903),(1746,4868174493749455839422537333293168),(1747,9150512902143969075257),(1748,74960116241692341310070841),(1749,65289853400915678606860424),(1750,810742502202245148),(1751,73147908135406415270502539),(1752,1080962878159519856),(1753,927827290380312609),(1754,105557411708956),(1755,936854287421407296),(1756,864776894657339423),(1757,105565599457344),(1758,58035339130936131205513280),(1759,1026919682966642856),(1760,837755296490463263),(1761,7160260107192243054133586220498958),(1762,10551803340134145040398),(1763,886401642303803698614343491631),(1764,15235293352),(1765,132506386440369),(1766,1080981568514555993),(1767,7600896314764337471503),(1768,106394622638937284675223584),(1769,1288061931101593622),(1770,1031448571965456556),(1771,111611772813446),(1772,1080969473886650401),(1773,105563317084191),(1774,86871619674145),(1775,86871888822305),(1776,132506654875817),(1777,133057014612080),(1778,963872585039945786),(1779,1117005967486820430),(1780,133053390503966),(1781,1116994972370542650),(1782,36574175471422334245797905),(1783,963853892805378081),(1784,614090803521155593102628077624),(1785,8486367031562886520896),(1786,86871620321313),(1787,927827295346475041),(1788,1080949682677350433),(1789,1085491767493902508),(1790,279805884750227058823260405774),(1791,1035952173472145547),(1792,1089984369185931345),(1793,34155401386895302713409567),(1794,34155401386880458299793430),(1795,124258371461259),(1796,13892698183),(1797,1089973376486047912),(1798,1855545175863590960),(1799,136355683713144),(1800,824246703410520199),(1801,1508772401461723168),(1802,4169432583401271197713),(1803,100616052662419),(1804,824252750724522122),(1805,6899847980176219652230),(1806,8929188004812299698335),(1807,5756068778414351368225),(1808,102264246001680),(1809,133053390389264),(1810,102264782872600),(1811,133053390454808),(1812,932345738918355079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ae1d983b119f1 0x882716c6a51125 0x4f41b54e2f865a 0x21c628f88709c63) (w 0x71e16681c706d5 0x2f4a719cb730e91 0x264c1ef4bd38a3e 0xf7e4b581fd05fa)) (q (w 0x25ae29784a10f31 0x1592066c0cd03f9 0x11546558a5313de 0x37b443b4e358166) (w 0x277271bc87d10f2 0x38dc33488cd19ea 0x362e6c5886e9c6f 0x4242a8844b1b0e))) (q (q (w 0x71c03d81c50672 0xf14705824b13ca 0x1ce44e38e3705a2 0x38d449b856d1c46) (w 0x80c1008cbf0792 0x71e1db80cd03ae 0xf141f182f51c15 0x3341e483b7038e)) (q (w 0x191461a41c78c8a 0xf2419ccc3b0cd2 0xedc0e38383070e 0x1b6428f8cf8838f) (w 0x1ca45d988a68707 0x274c357840311fa 0x27945e2807b037e 0x389c08f82fb0496)))) (q (q (q (w 0x2ece3348876870f 0x382c31783870cc5 0x82c1e28cbf1bd2 0x3340e383c903ae) (w 0x291a105c3cb076e 0x37b43ce438780f6 0x19cc2a74ded901e 0x11540b585cb1c6b)) (q (w 0x1ec60a80b7037a 0x382c12589e5198a 0xb443a186b5078a 0xf2451d8e371576) (w 0x21e260acde91c46 0x30546f14cc58cd2 0x8241c481c7019a 0x71e1db81d70416))) (q (q (w 0x82e467851f1161 0x21c21c4c66910f9 0x6be707851f035e 0x21f20e3c3b7038e) (w 0x19140e3487190e2 0x305617a83e2838f 0xf2465d83b71c15 0x19140e383c5019a)) (q (w 0x23f41a141c78c96 0x2e3c0688be29977 0x17640118cff0b96 0x310c1ef8a3b13ca) (w 0x317467083c50c8a 0x71c06682b905fa 0x79c55d40cd8c92 0xf7e65e81d0838f))))) (q (q (q (q (w 0x20ba4f2c0971add 0x1d943de8cff8702 0x1ff26b7c747103e 0x97271bcddb1bba) (w 0x7cc3d3425d84e6 0x3840d680dc83e7 0xaf466882c2835b 0x38e60c582e699a3)) (q (w 0x23f449a8df30cb9 0x15b43a1873b0dfa 0x31240fb8c6c9c77 0x38fe0fa87bc9c7b) (w 0x38f40e8818f18a2 0x38dc71c8e3703ae 0x7d43e14e3983ae 0x7ec1734e4190d6))) (q (q (w 0x4e471e81d29c87 0x7fc4d94e4583ae 0x202c0be8cf09c8f 0x39260f881e90fda) (w 0x26ce0eb89b31c89 0x33ea725c0a115d9 0xefc6be4e4d8132 0x393e05082109afb)) (q (w 0x2cca728c9b31c71 0x39563228e5388b6 0x14444d184a9090d 0x26422b85510a9e) (w 0x144633985ce890f 0x207c14c8bb108b6 0x396652d8b729caf 0x30c44408e5b88aa)))) (q (q (q (w 0x395c72ec64b1106 0x16943228a3b111a 0x395e3e2852f1112 0x7ac72fc3c10fc1) (w 0x385272bc7c51cae 0x33c40ff87a7189e 0x398644485a518a2 0x4cc40f81971ca9)) (q (w 0x39344404e558282 0x38543d388831862 0x398e44688890b4a 0x153c29a81b102c9) (w 0x2fe20d8c45712f2 0x2204701846b0896 0x35f41c580490362 0x221c40f8e630532))) (q (q (w 0x169470a87a71caa 0x223451d8e5d1112 0x39843fe85a50c8a 0x207a0d8c88903fa) (w 0x6c60d88197032a 0x6c238cc38b0e31 0x77c72f41b1989e 0x25e60eb8cf10ffa)) (q (w 0x77c3f081811b79 0x25e46decc510ffa 0x6c60668e570362 0x20bc70a83810f31) (w 0xe0471d49798b4a 0x38ee4bc87cf1236 0x1ec440483811a9d 0x6fa4bcc9790f9e)))))) (q (q (q (q (q (w 0x24c49f8e558d56 0x1f2272bc2df092e 0x1f343dd8e57090e 0x397608c882f0702) (w 0x202472b84871145 0x22e64bc8e5d1172 0xb7c55c85531761 0x29c24bcc1b103fa)) (q (w 0x38272ec553020a 0x834188839f04fa 0x123c72e81d506d6 0x259415e856d0476) (w 0x1bcc37d807b120a 0x38ec1ed8ab9143e 0xeec14882850782 0x25e46b7832d075e))) (q (q (w 0x7f40d882df019a 0x65c0ca8d6e873f 0xe7e0fe80cd073e 0x1e6449f80811ca9) (w 0x25ae29782df12d6 0x395c6f387cd090d 0x32ba4b5c7bb12d6 0xd5c1cf851f0a5e)) (q (w 0x7d41e087b8873f 0xe7e0d8839f03e2 0xebc657c285143d 0x395e2018af49cab) (w 0x325a72ec00d1ca5 0x3972537c90f14de 0x228a64bc6450c96 0x29bc2b6849708aa)))) (q (q (q (w 0x23f44f489650a9e 0x1bdc37c86fb0aa6 0x6c416f83db1572 0xa144f94a6f83fa) (w 0x19e42e985d500f6 0x30c441284550b96 0x1914660864b0e92 0x65411187470b4a)) (q (w 0x7f40d88a6f12f2 0xb560a082d492f3 0x1bcc1b58905181d 0xa1459483db0716) (w 0xebc1dd88ad077e 0xb54660832d0c96 0x7f40d882df192e 0xb564bc851f073e))) (q (q (w 0xb540cb81951981 0x1f5a16ac9790a3e 0x75c1cf8cf10782 0x6c416a81e903e2) (w 0x63c0c287d6873f 0x27ce09c8d9492f3 0x29be0c5817d0ed9 0x29bc3eb81810e6d)) (q (w 0x7c40f4839f12f2 0x19d20d8c1b105aa 0x188c16ac54f0b8e 0xe0451886190aa6) (w 0x1ec54989c0873f 0xf6a4bcc1d51c8e 0x194457a48f191e2 0x115445280bf0806))))) (q (q (q (q (w 0x23c45498e590896 0x9744bc8abf00f2 0xdac530823b15fe 0xe7c3e8838b0266) (w 0xf041df82851652 0xebc1dd88b10416 0x325c3b2832d0c96 0x22f4066888b03fa)) (q (w 0x1d9212ec1b1118e 0x9741c5c197032a 0x39246ec425d8362 0x6c4445825d03ae) (w 0x314c56d41b1819a 0x25467d8881092e 0x22242d28e150f4e 0x534143811903fa))) (q (q (w 0xe7e2a98bae84bb 0xe043dc865196ea 0x1faa4bcc2df105e 0x38ec6bc89790ca2) (w 0x53465f825d05be 0x9760d881fd019a 0x121c4408c2f0985 0x16942978e150f4e)) (q (w 0x221c44487c50ffa 0x14bc4b544878232 0x54424388b90232 0x340fe80cd04ba) (w 0x2dd43cd41518232 0x115c2a785530abe 0x154c590425d8f56 0x121e2a8854f0976)))) (q (q (q (w 0xa1c28f84c388b6 0x6c408c81510282 0x23841ed88888283 0x1d0c39e86fd13d2) (w 0x24dc2a785530ad6 0x254054806511aa 0x17c20a8c0cd03aa 0x26434c44418882)) (q (w 0x125c0b88dc28ca3 0x30bc44085690fc2 0x153c72685530abe 0x19a4446845b0c86) (w 0x22e63fe8e150f4e 0x190c470c6691119 0x169445c851f050e 0x1f9245cc88910d6))) (q (q (w 0x153c2a9855f16ea 0x125c12e865108b6 0xb7c70a8441091e 0x147c097425d8b4a) (w 0x9760fe825d12d7 0x228a4bcc5531571 0x112c22b8a939c06 0x25ac16f89790a9e)) (q (w 0x54445c825d1012 0x6c40fe80cd0282 0x33c455787988283 0x7ce0f987c482a3) (w 0x9760eb8cf1155e 0x1f8445cc55f175d 0x2bfe12e87fd03be 0x7d40a888b90fad))))))) (q (q (q (q (q (q (w 0x2bfc0f881f703d2 0x506066814103ae 0x21ac33486451119 0x22e60d880cd02a3) (w 0x8a4115822d0671 0x2bfe22a8b5e8673 0x229a590c6451476 0x303e43786690c8a)) (q (w 0xb7c22084971642 0x30c64b581fd0b4a 0x13442a6896b12f1 0x21dc3a386691192) (w 0xb7c0a081b11862 0x73a618c1fd1172 0x27ce3de873713e6 0xb9c6f4855f1095))) (q (q (w 0x7d44f982e70fae 0x30c40eb81f103d2 0x5060d881411172 0x1f8409c81eb0f89) (w 0x1840eb817b03a6 0x30c66dc87fc9173 0x123c24b8489181d 0x1a416f85a50882)) (q (w 0x7f40d8815100c2 0x228a607c141019a 0x1aac67d81bd0126 0x152c46486f3099a) (w 0x20244bc866907b6 0xb7c0b58c0f10ee 0x544030819100d2 0x50406681fd0362)))) (q (q (q (w 0x1bda607c1b112d6 0x2dd41ed85551976 0x21bc44887e50cd2 0xce2590c5a51642) (w 0x127424f8b210306 0xb7c2d28441092e 0x20242258a929643 0x41c0c68b73124e)) (q (w 0xb7c590874712f2 0x544607896b03fa 0x2a4e06681b10282 0x2c860bd81390f71) (w 0x74a607c1870fad 0x303e60780611642 0x325e0bf818d0ed9 0x325c39b81830fad))) (q (q (w 0x7c40f481f5181e 0x5040a88a9303ae 0x23320a0c1b1019a 0x2a4e43c86690c8a) (w 0x34520a0c1b10282 0x19141d78a3b06ce 0x130c14341b18526 0x46409c8cbf0362)) (q (w 0x50405381d51286 0x324c5e68d328363 0x92c2c28d7c981f 0x28ec1498d150b9a) (w 0xcbe14983af065e 0x163264bc049001d 0x1b0c3a682470626 0x197433d868306fe))))) (q (q (q (q (w 0x23f446c88db121e 0x169439c873b11ca 0xc4e1cf8568848f 0x130c0958125048d) (w 0xd5c097831300a2 0x1914464412f8572 0x4bc123c8770cd2 0x2bc2097c1511946)) (q (w 0x25ac0974313852e 0x50406681b1065e 0x125c57388a2825f 0x1d3c2f641b1891e) (w 0x173c2e985d50ae2 0x2d2416782d10476 0x184034800d0b4a 0xe7e0a0812f00ce))) (q (q (w 0x2d242ea82d10f21 0xe7c44481b10b9e 0x34097806900ce 0xeba097c141019a) (w 0xe7e14a81b1865a 0xce4110821f075d 0x388c2508b0a8987 0x172c2a980a50baa)) (q (w 0x28ec22a8b730cf2 0x11ac25e8af48cf7 0x21ba361c4970806 0x1b0c6c5474f8cd2) (w 0x191433dca3b0cf6 0x16941cf82870a3e 0x23641cf824691b3 0x4bc0a084c30c96)))) (q (q (q (w 0x174c22a8d848987 0x257428f82950d86 0x192c19c85a50446 0x19ec14346c38e8e) (w 0x25ac2d286450c96 0x130c3618195048e 0x1f5a097c141025e 0x30c4123c1f103d2)) (q (w 0x26cc33dc3c10987 0x157c2a646c39c72 0x236e0fa89f291b3 0x5ec0f881f50f71) (w 0x25ae0068e451172 0x6044d9c1e90e6d 0x207a0c0c4c31b7a 0x26bc19c49b39366))) (q (q (w 0x391471f433985ce 0xce44b5818d103e 0x328a19cc1d71ca2 0x1b0e361815103d2) (w 0x25ae0c381831365 0x33409783390d85 0xcbc549412f8282 0x2a4c1cf8764865f)) (q (w 0x5060978141065e 0x4bc0a0838b1525 0x5060538942825f 0x3352197c55f0fe1) (w 0x2ac3db88d50942 0xce64478cfb1c9a 0xb7c3db89e510a5 0x125c66a82d105da)))))) (q (q (q (q (q (w 0x157c3f883391152 0x223c22d854f0aa6 0xe2e22a86788673 0x2cfc3418b951679) (w 0x22a404584031926 0x1bec4e389650716 0xf6c03d82450de6 0x214c16f8e5511e2)) (q (w 0x22d4465889b1072 0xebc142877b01ca 0xce43bd832d073e 0x4bc46780cd111e) (w 0x324c4e48b3e848b 0x154c22584551152 0x383c268854d0aa2 0x22d419c877b048a))) (q (q (w 0x33409788cb119e 0x63c3bd42458c96 0x65c3bd43398316 0x91409781950717) (w 0x9143228e0e848b 0x35e43bd4245825e 0x1fc43db880f19ca 0x75c0f881f703d2)) (q (w 0x334097888f048a 0x9160fc8cf0825f 0x386a361c34d19c5 0x2942429c39f052a) (w 0x2bc66fd89f38556 0x2cf6111821f14a1 0x30c617c824b0591 0x328e1cf8e5310a5)))) (q (q (q (w 0x32ee06880cf0045 0x387422a89ab0172 0x192c2e582991c32 0x26fa660c5d914a2) (w 0xb4467089bf8ce6 0x2cb255cc5531572 0x2202671c76b1942 0x30bc6388d1598a6)) (q (w 0x15a455c87391102 0xb4472a4c718aa6 0x22b444e8093137e 0x31c428f8c4f198e) (w 0x330455584550f02 0x15442258a510c96 0x4bc51d80cd0a9a 0x338c0974c7183fa))) (q (q (w 0x150c4a84cc198e2 0x28ec0978c711982 0x31c651d812f15e2 0x54455c8ce30a99) (w 0x31c43258ca3035e 0x112255cc12f019a 0x1212638c5b9156e 0x191455c4ca38946)) (q (w 0x2944520821e9573 0x4bc51d8ab9032a 0x32840c183d09983 0x172c05e8547043e) (w 0x17645288af11482 0x4bc0668a3b1982 0x1e6205ec6451572 0x2abc55cc1f703ea))))) (q (q (q (q (w 0x9760eb825d0272 0x73c12e88db103d 0x9760eb81b505ce 0x36f40c781f114dd) (w 0x7c40fa8b2091b7 0x75c03088b903a6 0x130c0c281809173 0x61625586508303)) (q (w 0x5fc537c1f10ed9 0x385c12e88b9103e 0x22e633d825d83ae 0x22e4470c8e110d5) (w 0x37a2557c0cd017a 0x97445c8aaf03d2 0x153245cc0cd017a 0x130c2af845b1262))) (q (q (w 0xcc4099810a955f 0x22e455789b309a2 0x9742618e37025e 0x130c4b580cd017a) (w 0x2f605e80cd04ba 0x364c3f081ef0f4d 0x201c0f488868217 0x11544eb8ac08267)) (q (w 0x2d7c20e8a3a84bb 0xcc60038455148e 0x22e64058cff0f75 0x25ae2c082351ba9) (w 0x2cca4ebc0b317d5 0x2122557c00d032e 0x64435f4849831a 0x160c2c285f68d7f)))) (q (q (q (w 0x115c573854e8b07 0x24d416f897a95cf 0x1a66054869892f7 0xb0a590c4cf14e1) (w 0x116c2a54b339336 0x331e22b8aae9983 0x1122029ca8d00a5 0x90c4a24a8d8b7a)) (q (w 0x1866311861899c7 0x392a5a9c14b16a5 0x14943e44d7d8276 0x219467188c69b2b) (w 0x2ebe0c88bae99c7 0x36c07082b100f1 0x213e671884e8563 0x338e0c5818f0ec9))) (q (q (w 0x7426dcc29316b1 0x2bc0ea4dbd9496 0x375620e8a469b87 0x37662c085850b95) (w 0x5840b3834f022d 0x385e1d685cc869f 0x1e6a53fca7f10ad 0x1eaa3cdc1e503ba)) (q (w 0x1e9a70dc88103ee 0x4744744e1d85fe 0x31a42b54e399a8a 0x38ee24c808518d3) (w 0x8fe1bc823f06c5 0x4a71fc2ab14b9 0xe5460a4e45810a 0x39261688ce0982b)))))))) (q (q (q (q (q (q (q (w 0x2e3a726c9870375 0x125c4054e518bb2 0xdf433e4e539002 0x397611883d09cb3) (w 0x26ca72fc2df07ad 0x2ae40f94e61812e 0x36ce6d9888083e7 0xf62731c34107b9)) (q (w 0x12645974e658682 0x2ce612c8b38965f 0x399e182830b1875 0x1ef24fac17d13e9) (w 0xe640b44e699af2 0x39b608e8a949cd7 0x2cba737c9651925 0x15c45af4b2f83ce))) (q (q (w 0x231c121886496bf 0x261e4c38a949ce3 0x1d7c24d80850da9 0x261a739c88b0f4e) (w 0x7b43ce4e75823a 0x4ec5764e778fae 0x39e60f887ec95db 0x75273dc1e90ff1)) (q (w 0x17da727c1cf1c9e 0x239c6a145b78b6e 0x1e6e3cd8e769cfb 0xd9c110802d059d) (w 0xb46884e77865a 0x39fe16581fc9a23 0x14e4ce80530ff1 0x274a4cec24311d5)))) (q (q (q (w 0x262c28349d38126 0x3a0e20185069d03 0x3a1601880250891 0x97a3d0c7a10e5d) (w 0x2f441654e87805e 0x355c3d64bd18592 0x3a2604181be9aaf 0x3a2e04182ed12a5)) (q (w 0x6f263ec2d118f9 0x3a360b88bef11ce 0x11f2747c20d01b1 0x12840634e918126) (w 0x3a564e78c269d27 0x1c0274bc0a50f69 0x1a0a271c4e301ce 0xafc076802100b6))) (q (q (w 0x241454a81bd0582 0xe72010c0930d56 0x9b42d540ed906e 0x56407381ba8b57) (w 0x5e43a440e78236 0x46e5798c57039e 0x1c0604d80950e91 0x1fbc0fb811b0f69)) (q (w 0x20340fa87d303e2 0x301a08dc1d703d2 0x35e43a44af388b6 0x1ed408d8131026e) (w 0x7dc40687d30fde 0x46e0f481f503e2 0x3a6609b81310e91 0x46c74dc3cb1119))))) (q (q (q (q (w 0x1ed45f98e989d3b 0x1fbc0f581ef0fa6 0x30d274cc1d71d3a 0x1fba74ec395071e) (w 0x203474fc1df0796 0x46c4468e991d43 0x75c0e78ea09d33 0x3a8674c811b111a)) (q (w 0x46e08d8e9f1119 0x7bc3da818d0e01 0x20340e9817f0fde 0x3a640eb8ea10236) (w 0x1c060c78a2c8237 0x2b34516c11d1439 0x9644644e998236 0xf44598039167e))) (q (q (w 0x271c74c87d30a6a 0x1ce408c83fd0d6a 0x15b457c8af50e86 0x380c24b807b03fa) (w 0x229c41d87b51832 0x20343b58455119a 0x112c0b5817f0e92 0x230453188d90306)) (q (w 0xfdc1f985190236 0x20da278c4e709e2 0x1f4c4688b83092e 0x146446085350a66) (w 0x4146088c18906f 0xf2c446883709a6 0x23644538443119a 0x5fc22a844b08a6)))) (q (q (q (w 0x146408d88c1180e 0x2b5460e483789e2 0x1c9c464864910ce 0x1d0c39c84030d6a) (w 0x233424b856d15ea 0x115422988a70886 0x112c28c811b1182 0x2b564598837101a)) (q (w 0xe04701c6ab1299 0x5ac284854c9d33 0x380c516811b0376 0x20dc406811b0702) (w 0x14d43e988d109fa 0x2b544608b8108da 0x114c299446d9d36 0x11b656a88c108da))) (q (q (w 0x14ce0de86ab1429 0x159241bc2df0126 0x13c4236854b0a12 0x1924433446d991e) (w 0x11e425e85ee89e3 0x1bcc37c89c713d2 0x1ed468382ed17de 0x2ba41fd44bd914e)) (q (w 0x23044d1854b098e 0x176431885c095ab 0x123c46b88cd0ed6 0xfec22589a308f2) (w 0x230451d8ad508a6 0x17e42ca89e295d3 0xaac11782af0b9a 0x1764650863107a2)))))) (q (q (q (q (q (w 0x315c73245958ed6 0x1c84325863d0dfa 0x107c57484bd19ae 0x165446686471476) (w 0x2f6c08d83fd0fde 0x131c4d18927114e 0x12f61e988c107f6 0x171c61a86350ce9)) (q (w 0x214416682cf05ee 0xdc04180930f6a 0x20343a487d90062 0xff41e7817f0306) (w 0x2f6c0b5854b0236 0x268c4938cc1114e 0x165646083fb098e 0x80c700852f15e9))) (q (q (w 0x335c2bf81d30fa6 0xff42a5844b0b2a 0xc401a84770236 0x107c27e8a1b076e) (w 0x24c4284ae988ee 0x2034225892d0fb2 0x5ac08d81930a96 0x112c2ca84bc9983)) (q (w 0x2ba44468cc10a96 0x107c01b803107fa 0x2d8c4a544bd88ee 0x112c08d85cf050a) (w 0xe9c38345958baa 0x1ad401082bf037a 0x17bc3b887671336 0x46c41a88990b2a)))) (q (q (q (w 0x125c4e5402188f6 0x18a436e83228b2b 0x1c1e32388c88dbb 0x73a335c66b1359) (w 0x25bc69e49cb8402 0x10dc5604ae98d5e 0xb844714437887a 0x2d8e1dd8c3491c7)) (q (w 0xeba660c2551259 0x223a683c32d0202 0x29e40074e65817a 0x11ea74fc29314ee) (w 0x1264634492b9256 0x52c0a2881e98d3 0x3a8e74081c09d43 0x210219ac4af0669))) (q (q (w 0x1fdc4074e1d9c3a 0x3a9e1dd86d89d4b 0x30142694ea9850e 0x11e44e78b1a9d57) (w 0x152c2a6844b02d6 0x3c0058cf69d5b 0x2ca25a5cb4b19ef 0x7f21c9c3990726)) (q (w 0x25b41614eaf859e 0x1f1409088569d63 0xd061a08a7e9d67 0x2d0a53fc92d03f9) (w 0x1e7a5a1c47b139e 0x152c5ed844b02d6 0x141c5b4847e9d6b 0x1abc35887290e3a))))) (q (q (q (q (w 0xa2275bcb89025a 0x268c42442898bb2 0x33345b3484987f6 0x8b426584fa999b) (w 0x1764666422d86a2 0x18ec2c1863d089e 0x1dac2c3869c999b 0x7dc16889688b0f)) (q (w 0x26243d78ce10aa6 0x129c4d1469d910e 0x161c24784ab0d3a 0x22841444587999a) (w 0x211469388f08d3b 0x30c4378e1b052a 0x3944037866905a2 0x1a74453828507e6))) (q (q (w 0x2204450863914a2 0x161c31f8a5f0bb2 0x36cc478406f8c76 0x211469382df1102) (w 0x17341e08285052a 0x1bc45288810c7e 0x18e4453866910de 0x4740f089828b0f)) (q (w 0x9f406e89368d3b 0x123c2d1866704ee 0x1ec4f485ef0bda 0xb7c1ed89c10df2) (w 0x9f631f88a51a4e 0x199c13d8275136d 0x36cc13e884504e2 0xeec6918bb1056e)))) (q (q (q (w 0x1bc339866f0782 0x229c334886f1102 0x161c2f085d50c72 0x171c3398ba884fb) (w 0x19a4437858704fa 0x18ec52f8639114e 0x161e0f08e3884fb 0x22022dec27b0b79)) (q (w 0xbb42f747af9b4e 0x25a61478a06908b 0x702503c16b08c9 0x36344014ba98126) (w 0x22c20f6c1dd03da 0x112c1648d81184e 0xebc1a381090aa2 0xf6c37989c700f6))) (q (q (w 0x2cc44e888303da 0x2b44ae82870316 0x357c16441ed814e 0x340848a91016e) (w 0xa1c1d783470012 0x1aac40181bd02d6 0x1ec44183db0de6 0x357e25585fa999b)) (q (w 0x26826c6c6451b1d 0xb2271cc6490c76 0x6f275cc5f50b2e 0x15aa75dc8031aae) (w 0x2db436c4ebd891e 0x36041648bd70b2e 0xf40704597852a 0x7ac3e54b6d813a))))))) (q (q (q (q (q (q (w 0x257275fc7e7072a 0x3b0662b8d791c8e 0xa1a761c1f11105 0xed475f4ec58762) (w 0x3b1436c830707c6 0xece0eb82870766 0x3b044014ebf9d86 0x1f9c0fa81e90f96)) (q (w 0xecc14388831d7e 0x75c6a88d5a8767 0x7bc3f381e71006 0x35461d98def0f5a) (w 0x18412283b50035 0x200c4d88d5112ba 0x220c0f787e703ce 0xecc6f787ad03ee))) (q (q (w 0x69c4cc43b583ae 0x74c0be80250036 0x200c1da81371396 0x37bc0f388830fce) (w 0x1eb40eb81f703de 0xb743c643b38766 0x10c09e8962876b 0x23ee47d81bc92c7)) (q (w 0x1d603a84ad01c5 0x19741ee85e90ad9 0x1aac47e86f30e72 0xf0400d44ad8d5e) (w 0x6ce08781b28bd3 0x39524ccc195043d 0x46403d8a6b062e 0xb226a8c1cf03a2)))) (q (q (q (w 0x1a726adc2cb1d0e 0x4644d5469d85be 0x1ec1d987cb1306 0x20a40e84def85be) (w 0x20a662681ff18ae 0x18e437e89a11269 0x1afc2a9856b0e86 0x75409b895d198e)) (q (w 0x1284042889d0326 0x37bc62688290f5a 0x217412183b307a6 0x1afe00d807b108e) (w 0x20a64cd86e917f5 0x1afc5fdc3b71105 0x89419146bf8036 0x24144be805706be))) (q (q (w 0x15e16f89350de6 0x15c22a8601168d 0x48c00f86c90db6 0x25f415e8363050a) (w 0x209c49a86f3120a 0x90c2c483b31126 0x15e16f8093113a 0x129453184ed1629)) (q (w 0x32ac52389ff11be 0x1624456845108aa 0x2684121869d0f96 0x21741d0888300ae) (w 0x24c44e8d5700f6 0x6c42386bf1006 0x2702112c01b076e 0xecc44186bf85be))))) (q (q (q (q (w 0x1b26423885d0486 0x896112801b076e 0x64c31d89a11aa1 0x21741d983d305be) (w 0x1b6e00d88af108e 0x39525a3c3b70035 0x1ec2ad84d30212 0x11545f38b550aa2)) (q (w 0x13ac2a64be78326 0x17542a9867516e2 0x2f9c44e8b191926 0x27a44b281930c76) (w 0xb7c6a186f90df6 0x22b41d98b471106 0x22bc00d8641108e 0x154c6494be7844a))) (q (q (w 0x276a6f7c3b3189b 0xecc3e5805306ea 0xcda3e5c80310ba 0x15341a38e878212) (w 0x1aac0de816b1caa 0x18ec4d089350de6 0xb7c5f388030766 0x6c4238b471106)) (q (w 0x3afe11288af0c82 0x291c22a841d1ac5 0x24c44e8cc71ac7 0x200c4238ebf00f6) (w 0x22bc320801b17ce 0x12945e34ebf844a 0x268c6f7889d08aa 0x2f1e45687430ab6)))) (q (q (q (w 0x2f1c37e8e391269 0x89445783b31d7e 0x8964238b471106 0x3aea71cc4a10ad5) (w 0x1f9c355812902da 0x14c41e0893f0dca 0x10c41f7870b0e66 0x17bc2f884dd08ce)) (q (w 0x55c0e384a11c72 0x1e343e587430ee2 0xb7c11287ad1aae 0x2f9c4018b471106) (w 0x224c41388ab0036 0x896423885d0766 0x1a440e380171d25 0x25ec02d811d0dfe))) (q (q (w 0x355c75d8d4f11c6 0x217444988271006 0x1bcc48286ab05be 0x1bec4b286f90d2a) (w 0x211c112836d126a 0x39520e3c7ad0766 0xe640ea834b00f6 0x15346a8821102ba)) (q (w 0xefc33a86d90326 0x154c2ea834d0782 0x71c2508e390bde 0xf4c00d885d0f5a) (w 0x259437c89e905be 0x8941b689350df6 0xe6a0aec3b3108e 0x22bc36d81ff0c76)))))) (q (q (q (q (q (w 0x71e0ae822507a6 0xd7c14283171241 0x21740e38243057a 0x1bcc4be890505be) (w 0x211c112836d126a 0x22720e3c01b0766 0x15942ea84551632 0x19045e3863b16e2)) (q (w 0x24d437c89e90dfa 0xecc423822506da 0x1b220aec15d07e6 0x6c1d0885d00ae) (w 0x211c112836d07a6 0x1154690889c80af 0x16c0b6854f0e2e 0x6f415f812902d6))) (q (q (w 0xb7c449882713b6 0x1bcc4e389050d56 0x1bec4b286f913d2 0x22721a5c3b3126a) (w 0xd2c03d80931ac6 0x1f9c0ae89a31762 0x211c456885d0bd2 0x15c457822506da)) (q (w 0x2fec00d81c71006 0x15cc2b140578036 0x32520aec2eb05ca 0x27a40ae858d1b06) (w 0x1bcc37c85a511ca 0x3bc14a83d91436 0xe84457835f06c6 0x3be1d986e30766)))) (q (q (q (w 0x3ba0aec4970ad9 0x217445986411b1a 0x3be441801b00ae 0x3aa20e3ca5f0b99) (w 0xa5449682cb04de 0x1ec61342258036 0x297c2e9844b044a 0x15c14a81c70bc2)) (q (w 0xbae00d89c71342 0x15c14a8a5f17e9 0x2684175889d0036 0xad4058822485d7) (w 0x15945b9863112ba 0x115400d8cc700ae 0x1d8c46942258c02 0x2bec2f882a5179a))) (q (q (w 0x125c2b680c10862 0x15542ab8225113a 0x224c41388ab0aa6 0x1d9c1b783770766) (w 0xdd407782eb0e72 0x3064d0888310ba 0x38e444e848f1acd 0xecc0608c930ad6)) (q (w 0x1f9c175873900ae 0xecc4a640c18bd2 0x24b2077c8830182 0x200c13781bd00f6) (w 0x11940b581931a32 0xefc1dd83170db2 0x1aac4be835f052a 0x15c42e83b301de))))) (q (q (q (q (w 0x2082060c0c10036 0x2d1c06040ef84b2 0x8960de88028183 0x281a15acb4d0e85) (w 0x200c66681bd16ee 0x1f9c37981ed0d56 0xecc31c83c107b6 0x24b403d8b471106)) (q (w 0x6c14a82c905a2 0xbae02b80c10476 0xa541a5c6730b99 0x29471c87ac8737) (w 0x37bc44e43ef8766 0x8ec496855307de 0xf6437d89650182 0x2d1c44182eb1342))) (q (q (w 0xfbe00d83b300ae 0x2ddc3f381ed1999 0x24b45a383b30782 0x6c14a82c905a2) (w 0x7b602b80c10476 0x6f44ae80ad1005 0x2ddc232816b00c2 0x30411d892d00f6)) (q (w 0x26841ec86f30d56 0x15c5a3888305d6 0x892298c01b0766 0x8961d9816b0316) (w 0x14c411281ed08c9 0x8ec496807b03db 0xf6437986ab0182 0x2d1c44182eb1342)))) (q (q (q (w 0x89600d83b300ae 0x22bc3098bab1929 0xb441f782250c82 0x30411d82950592) (w 0xf6437c89e9116a 0x2d1c44182eb1342 0x89600d83b300ae 0x3254457864103d9)) (q (w 0x27a411285cd0baa 0xf6437986f90d56 0xb4417588b51342 0xa5449682c900f6) (w 0x30411d8b471106 0x15e1d9801b00ae 0x1232060c29514a1 0x9ac3ad41ed8b3e))) (q (q (w 0x22c4060801a844b 0xeec2cb426b80ae 0x22c400d826b1476 0x2de46ac426b80ae) (w 0x10c42d487590e1a 0xbae225865b0cb2 0xbac3118d490ed5 0x23f44b288b51342)) (q (w 0x1bdc37d863b138e 0x220c24783db0de6 0x365c409894f05a2 0xefc36c82630b62) (w 0x28ec2c483b30776 0x22c42ec801b0b9e 0x168c48142eb80ae 0xfbe2fd85f705a2))))))))) (q (q (q (q (q (q (q (q (w 0x15ac2a984f50ed5 0x1bec44e89650946 0x1eb424783db1902 0xecc2d8830b129e) (w 0xb444418a3b115a 0x15ce753801a8a63 0x211c2b985311b2d 0x28ec02b88b104d6)) (q (w 0x6c1758291050a 0x1bda175c01b076e 0x13ac5ed446988d2 0x32043d680c3095e) (w 0x1dac1db8883075a 0x211c45683b30036 0x14c614280571162 0x156c0618e3b0f59))) (q (q (w 0x115444e85310aa6 0x29442ec85cb0896 0x15c45888ad0766 0x9ae175826b108e) (w 0x253c148827b0ae5 0x15c4588a510046 0x9ae135801b05d6 0x6f40df812902d9)) (q (w 0x15c3b588b08253 0x19cc75e85fa85d7 0x1bec4b282eb0aa6 0xecc31c89a107b2) (w 0x36045a3888304d6 0x15c458801b0776 0x17e423483d885d7 0x18ac33788b51342)))) (q (q (q (w 0xeec6c082eb0c46 0x15c45883b30036 0xbae5a3888304d6 0xea234c6931a65) (w 0x2bf416e856b1422 0x259444e87ad010a 0x30c4e388fd0d2a 0x1be437d848f0946)) (q (w 0x1f9c1f786f30dee 0x22ac1e0866f07b2 0x188c45683b31126 0x18ac31688b51342) (w 0x9ac02b88b110ba 0x211c5a388830036 0x2f0a01dc26305d6 0x19cc2b58641091e))) (q (q (w 0x193c45683b30aa6 0xf6437d89650ed6 0xecc02b88b104d6 0x180450d8b471106) (w 0x1b6401d8d8f04d6 0x6c1dd8b4704d6 0x2d0a00dc01b077e 0x1df456e403b8106)) (q (w 0x181431440578de6 0x98e3bc850109b6 0x24b423280330205 0x5145ef899684d7) (w 0x289a175c6430296 0xfbe1498bdf0c82 0x26f4298c035148d 0x170a2cbc0b30ae7))))) (q (q (q (q (w 0x18ec2d085f51996 0x16c605985308b53 0x12ec28086691589 0x2fbc3798a630e4e) (w 0xf8400d886110ae 0xff420d80d70f46 0x291c65588df0fba 0xb4442a845502fe)) (q (w 0x74c2cb82cd125a 0x291a2cbc0b30b62 0x165e0598597006e 0x2cc5ac859f059d) (w 0x167e2cb80b3148e 0x167c14b818d132d 0x2cc4308cdb0b2e 0x16662cc8c128b2f))) (q (q (w 0x3aaa2cfc2f91aa9 0x64c2a8854f09d2 0x305c42a844b00f6 0x18044e3866908f2) (w 0x1192274c40309fa 0x26ac05689610212 0x64c5178bdf1922 0x16c63e086010572)) (q (w 0x16c42e1c66910a9 0x13a439c856b0aa6 0x1f040ff87a30932 0x216c5dc8bbb10c6) (w 0x2f5a2d8c1d70b2e 0x2c0c42b83db05a2 0xa541df83b70776 0x1d0c37e866910aa)))) (q (q (q (w 0x15b439c84e910c6 0x216c24c81d70b62 0x17645b844e98b2e 0x26ac5ef826a8b63) (w 0x2842e1826b8326 0x13a630084e90f46 0x25844cb83df1551 0xf7e15c8c41187e)) (q (w 0x11922f4c2a3039d 0x2e744d781cf0206 0x13a6334885509d2 0x180427480ad04d5) (w 0x2582135c66910aa 0x13a60e881cf028a 0xae42748b9d0b85 0x2fb2274c26b0036))) (q (q (w 0x9ac00d84e9015a 0x19a40c9885489d3 0x9ac00d814b03aa 0x133c51745f7815a) (w 0x112c53246298aa6 0x15ac39c89c71b0e 0x257c05087a30c52 0xbac4cb81d500f6)) (q (w 0x19a442a8b9d17be 0x6c27481d70bee 0x216c15c860104d6 0x7ac3e0426b8b2e) (w 0x2af41ef82eb8fba 0x2b6c60b81d700f6 0x2694282872b0e3a 0x218c20186430c72)))))) (q (q (q (q (q (w 0x165c42d88670c82 0x8a1efc26b143a 0x125c3d1886505fe 0x216c1ef848f0932) (w 0x8ec66e43df8b2e 0x215c16685fd00ae 0x7fc10182ff0f82 0x74c3d1886503ae)) (q (w 0x123c4af8499092e 0x18e44d288690572 0x190443184030c86 0x28742cb885b10ce) (w 0x15e1ef811904d6 0x15b442b83410569 0x392c0e981d70406 0x190c31c89a50142))) (q (q (w 0xf7c08c826b10ce 0x12fc5de44e980ae 0x1c9c6cc850107da 0x100c2b68739138e) (w 0x1f7405682a2897f 0x75c0f781cf03a6 0x15c27487a3097e 0x218c4d283df0232)) (q (w 0x287432186410c72 0x165c42d826b10ce 0x396202bc81510b2 0xf6c1ec82e305d2) (w 0xb8e0cb876484d7 0x92c1dd83bf1b61 0xda61b483ae85d3 0x192c16780611b5d)))) (q (q (q (w 0xa4c00682e90c8a 0x9c41578db08527 0x332138c34d0592 0xeac16440cd8c7e) (w 0x30a422585d287bf 0x7941ed86f3138e 0xb3c03d80ad1016 0xbdc3d983ab1042)) (q (w 0xf7e51d83df05a2 0x36c414682af0591 0x192432588b107be 0x1d9419282e90c8a) (w 0x3344458293065a 0xa4c138836a8527 0xf62138c29505d2 0x1843b2429391d2))) (q (q (w 0xba613882cf1a22 0xebc174825505c5 0x254a171c2711a0e 0x1ecc445880b03ca) (w 0x25c1688c39014e 0xb3c1648e7700f6 0x22f4171832506ce 0xa541388d070232)) (q (w 0x21f41bb886a84e3 0x223c0ee87f085c7 0x203408d8b8885d3 0x2ddc380436790ce) (w 0x13a6338854c87bf 0x17944f145978c2a 0xb7c15e45f7845e 0x105e20b85a08c2b))))) (q (q (q (q (w 0x16863cc837b0f6d 0x1312314c2f917ad 0x18ae282850709ae 0x2c62316c55f0b61) (w 0x191c45946898d12 0x174a349c12d0d23 0x128a22cc459052e 0x14ca253c4a71792)) (q (w 0x1b260498a1f074e 0x8a202fc05f00f1 0x1154573803116e6 0x113236dcac11956) (w 0x3722372c71100a2 0xb7c36446ff9026 0x1fe22a807e8e17 0x17ba399ce7d0379))) (q (q (w 0x69c0b047599256 0x28b23adc13f008a 0x14bc50d477989fa 0x229a3d6c11b15f2) (w 0x1eb424784971582 0x10543ad87d30ef2 0x230427e84c707f6 0x5ac2ec88cd0bbe)) (q (w 0x2afc1fd477988da 0x2b6428147ad9182 0x1f2e3e98cc3023e 0x1ed417680830eb1) (w 0x382c38588511912 0xf2c1e6887b111a 0xf041e785d50b8e 0x2334225811b0cea)))) (q (q (q (w 0x1c2e22a88a70ed6 0x115446688a7092e 0x132c3a484eb0ed6 0x116c4608561175a) (w 0x1f9e46087ad175a 0x204e46085610a99 0xb3a344c6891a85 0x1a2442880ad049a)) (q (w 0x382c33a85d50b8e 0xf2c1e683cf111a 0x1dac22a88cd114e 0x212408d87490782) (w 0x1f9c4068c0707ee 0x158440987ad09d6 0x1f9c4068af31182 0x157c68447ad9026))) (q (q (w 0x204e2af8c8e8fcf 0x22cc0d7812d158d 0x209e31d864910ce 0x6943bc85d31476) (w 0x301c406811b0b9e 0x2dcc3a4854f02d6 0x211e2af854b0976 0x209e0b5811b104d)) (q (w 0x6bc4b1898f0fa5 0x39aa42ec8b30c9a 0x219c2c387d30086 0xab4446885d0c7e) (w 0x19d41e583cd034a 0x5ac236811b1182 0x209c26984ed108e 0x1d242a584bb1506))))))) (q (q (q (q (q (q (w 0x153c5b98c07101a 0x1140b240438abe 0x172c0d28778904f 0x153c603880d1476) (w 0x152c0218b730e92 0x10e02186470abe 0x12f23bcc5871d35 0x1f4c09f8517082a)) (q (w 0x20343238a1d0ef2 0x11b40b5817f0a92 0x30ca25ec4fd0abe 0x214416582d10f22) (w 0x75440680830126 0x1d9c4e3847b00f6 0x233424b8cf50bd6 0x2dc431685d50b8e))) (q (q (w 0x46c32385130c7a 0x1154453844b0abe 0x114c25e88d9098e 0x12f60218455114e) (w 0x1d240c184cf11b1 0x31646c344bd897a 0x7e43da8e011986 0x3aac0e7807b03f6)) (q (w 0x41445988a70236 0x23643d683f309a6 0x15b431f81ae8ef3 0x271c35a873906ce) (w 0x22cc08d847b0e42 0x1f2c1028c9a908f 0x20c42347cb8236 0x157c23687cb0f6a)))) (q (q (q (w 0x41425d88b3114e 0x1eb41f984d301fe 0x12f43bc880d11b2 0x11b6021844b08aa) (w 0x125c4668b310c59 0xfcc236862d891e 0x10c22a88a70f5a 0x18b61f9862c88db)) (q (w 0x232443384031d59 0x1de608d863b0c7e 0xb3c464825710cd 0x2be42e38403025a) (w 0x1de40d78b7115ea 0x1e7c03d809310a2 0x112c2af811b0c5a 0xfcc4598455114e))) (q (q (w 0x21443988e0a8c5b 0x1ec04986350f6a 0x46c75a870b0076 0xf3c22a88a70896) (w 0x114c2af88c107f6 0x38041858e0a8077 0x125c4668ca10046 0x18b41e7803b091e)) (q (w 0x60c2a4880d0e92 0x12f4236816b02fe 0x157c0218455114e 0x328473380228077) (w 0x123c2af849710f2 0x10c24c8e228087 0x2d442bb85648087 0x33b2236c3f708a6))))) (q (q (q (q (w 0x123c021886f0db6 0xbdc06c40438abe 0x12e404f803f0662 0x6940d48ced1612) (w 0x13d42a7876b12e6 0x21d423683fb08aa 0x1dac25844bd8abe 0x13d625e855f08da)) (q (w 0x399c01f8d911d69 0x6a425884b303d2 0x21bc0218955034a 0x5fc6f48973097a) (w 0xfec27a84eb0a9a 0x8c42af887508da 0xf3c27a86351c16 0x157c43a846d07f6))) (q (q (w 0x8c13d894e89eb 0x37ac1c0890a8c5b 0x37a40b481e91c4e 0x1534707817f034a) (w 0x188c275863109f2 0x9e413b89550abe 0x75c6d544f999da 0x1bf45c183db1c4e)) (q (w 0x175470785ef0ee2 0x157c27c86750cce 0xb44316887912aa 0x33b413d827904ee) (w 0x1dbc4b2890c89f3 0x17540bf85ef1bd2 0x13e428c8ab51732 0x18b443c895505a2)))) (q (q (q (w 0x20dc0fe44f999da 0x37a42e38b4903d2 0x5ac0bf818314c6 0x21bc55a8b9909ce) (w 0x18b443c8955097a 0x10c27a84f919da 0x157c43a846d07f6 0x388c6f287868c6b)) (q (w 0xb34012809d02c2 0x20dc0fe824d1916 0x37a427d81e9098e 0x5ac4b9817f034e) (w 0xb7c3ac44fb92aa 0x322407081fd00f6 0x171c03b881b007e 0x153c27684cb0896))) (q (q (w 0x175433784fb11b2 0x18b443c89550abe 0x13ee01d866919da 0x20ec03d80df1c45) (w 0x112c6f481e91d6a 0x298c0b5817f0352 0x13ec33a84eb0a9a 0x21e44aa84bd10de)) (q (w 0x10c27c8ced0c5a 0x18d443a846d07f6 0x157c01d866909ea 0x1a2469281fc89f7) (w 0x19d440d85d50b8e 0x23642a784eb0996 0x13e427d81d7034a 0x2554676862d10f2)))))) (q (q (q (q (q (w 0x157c43a846d07f6 0x13d425e886f0086 0x21e2021c03b0cd2 0x373c41b879f0816) (w 0x58471344bd90de 0x21542c38e2689eb 0x198432f863f02d2 0x11c6f4867516e2)) (q (w 0x25cc0bf81a7034a 0x157c02183f302d6 0xec3348ced12aa 0x13e62c38854808f) (w 0x2427dc63d09a5 0x161c27a463587e6 0x2b8c0d68855087a 0x21e424b879f00f6))) (q (q (w 0x1dc55b82f71ca2 0x18d4114810501fe 0x2dc42dd84bd03fa 0x236467683f307e2) (w 0x153c22a886f0896 0x10c0f481b5008e 0xec33489550abe 0x6b657184f880ef)) (q (w 0x161c21ec63f10a9 0x13c4ff8b9a897b 0x8a408284bd1c4e 0x1dc0d58b710c6a) (w 0x10c1f983f110ea 0x11c46c8ced12aa 0x1de01d86690abe 0x134c08280ff02c9)))) (q (q (q (w 0x13c4ff83990c7a 0x6fa07fc3f307e2 0x29ac35583210e8a 0x351408e83750de6) (w 0x10f40d5c1e10cd2 0x21d45b880ff1c4e 0xfcc334881910da 0x2e0c4b3890c8733)) (q (w 0x12f67078e271bd6 0x10c0cd839900ed 0x21bc46c8ced12aa 0x157c023854f08aa) (w 0x2dc203bc03b0cd2 0xe661f9887501fe 0x251a27ac3f309f5 0x7ec2018e51126e))) (q (q (w 0x215403585cd058a 0x297c48f81cf10ee 0x414317863b0c7e 0xf3c5b884f5099e) (w 0x1154437895507e6 0x37a41cc8e270a9e 0x33b402388d900ee 0x157c01d86690086)) (q (w 0x1ae22a88de808f 0x14d43ad407780f6 0xdbc2d5439987e2 0xf6c1ec82e506ee) (w 0x1c743798b3f15f6 0x1ac4355886f13d2 0x159458d844b08aa 0x258c42a83990c5e))))) (q (q (q (q (w 0x5ac4b981a7034a 0x10941f9881910ea 0x25542af81e919da 0xff45428876834b) (w 0x11ac57a85a30b4a 0x12d474241a7892e 0xb2401c8c890b7a 0x93409f84150c8e)) (q (w 0x14640d784cf1036 0x21bc34481fd034e 0x11542e385c51c1e 0x23642a780ff0896) (w 0x33b402781e9034a 0x10c43a855f12aa 0x11c2ec88790baa 0x15620d2c03b0cd2))) (q (q (w 0x28c425e8a0f08c6 0x19a443688731bd6 0xe041ec86f711fa 0x18f471381e11c1e) (w 0x21520d3c4250336 0x1aac5718acd0356 0x1ec6e786f303fa 0x2064436895307b6)) (q (w 0x19a443781e1036a 0x1ec3a281ac8357 0x10f20d6c81910da 0x3a643798e0f1a8a) (w 0x3940d681bf0d56 0xb7c0fe8c870452 0x3a2c71181ab05a2 0x306c22a85c710de)))) (q (q (q (w 0x7840d3862f0aca 0x157c0cd895519da 0x176443c804307e6 0x6d401d8669008e) (w 0x1d620cdc1a51c4e 0x28403d8e2305da 0xddc64841a594f2 0x1bf40e68e0f07ae)) (q (w 0x39043b8807b01fe 0x1a2458c875903ae 0x125c0d281fd05be 0x21bc1e5895519da) (w 0x236422584550b8e 0x66c6f4817f180e 0x11c2ea85d910f2 0xec33488750086))) (q (q (w 0xb7c29c8c928077 0x11e1ba8c228087 0x820cdc0b306cd 0x46c049878d0e42) (w 0xb2c137892c8043 0x5ac39941a5852a 0x5a0d3c2df1caa 0x15ac2b6842b08d2)) (q (w 0x2594160847d018e 0x1bec48289c70d2a 0x5e24c86f30df2 0x31e303860f0f29) (w 0x6ae3ab87851a7d 0x2e22071c20901c5 0x3a2a0d6c12d1d02 0xbcc3c542e583ca)))))))) (q (q (q (q (q (q (w 0xc9461882c906cf 0x100c0f189d28733 0x10ae61588a487e3 0x10f654a89cf1a71) (w 0x307a234c0931011 0x173225ec1d701b2 0xbf467044f5852a 0x13ee10083e289f3)) (q (w 0x148429cc1210a09 0x256c08081d28b0f 0xeb468c45ab8166 0x17162678a6c8b7b) (w 0x23d231ac51f1591 0x147c2b4465f8aba 0x1d22337c5530cc3 0x147c4874695832e))) (q (q (w 0x1cc604981a68e17 0x30d234ac1950d29 0x300c49a4745877e 0x1de617f85fc8eb7) (w 0x2f6a3c3c727177d 0x3ada3cac3f3098e 0x150c28b47ad8806 0x125c5958c928f97)) (q (w 0x4ec0ff81ce906f 0x5240ea483b8326 0x21760c98847815a 0xab243ac25503f9) (w 0x190c14342ad8b0a 0x22b62af84c29157 0x11fa474c8d90985 0x76c3d348f596ca)))) (q (q (q (w 0x76e3cd87e10ffa 0x376a037c39100dd 0x5e4721479b82ae 0x24360fc89b09207) (w 0x1e52023c1e1008d 0x160c2e043f987f2 0x17060ee8e8c8b07 0x3fa112c57b0449)) (q (w 0xfcc63840ff8466 0x8b61a9822c8f2b 0x10a1a9c00d07bd 0x21400b404383d2) (w 0xf7e4d18eb4802f 0x2f2487c2950595 0x65c0af40bd8c9e 0x1e56257879482bf))) (q (q (w 0x5a48fc0a71d3d 0xe3c005401783de 0x1545c4492b872a 0x24c0fe494d82ee) (w 0x256e2cb862092ab 0xcfc27280e90db9 0xdec377815906c2 0x1ba435185250242)) (q (w 0xcfe393877d0e5e 0x2c72272c17f0f2d 0x15b4213846309c2 0x2594280865b0ad2) (w 0x1bdc37d872711fa 0x109e1ec851f0de6 0x138612185a51449 0x340236ec51f120d))))) (q (q (q (q (w 0x6fa3cbc3bf0776 0x322467c495d9d2a 0x258652b87f892bf 0x3a0a112c2d30449) (w 0xddc70142d3825a 0x263e107816692cf 0x11c646f84710911 0x31124d0c0d10965)) (q (w 0x1eca4e9cd2b0106 0x1a1c60b4a07810a 0x100c21e46878806 0x1f0c1c0887c887b) (w 0x28b61478d5a944f 0x272661389c91925 0x295e004800d016d 0x2152536c961101d))) (q (q (w 0xddc46742e385c6 0x222a541c8651116 0x222444787c51a1e 0xdec6334a859102) (w 0x203c3dd880b0f3a 0x203a55ac8090ff2 0x252a45cc8091172 0x379c67f4ab78ebe)) (q (w 0x228c45287c91152 0x202c04988a49593 0x2b661bd8d0e959b 0xeba1b3c2f906cd) (w 0x2b760ca83331afe 0x1b8e4a283770dc5 0x25162a78c0b0aa1 0x174a579c3c317b1)))) (q (q (q (w 0x2762156c5cb055a 0x207a58ec47d0ea2 0x2a5a598c191031a 0x2a5e059848919e6) (w 0x221c22a88df14c5 0x15cc40f4b438166 0x15ce5a180b3180a 0x28ea5a3ce5d0629)) (q (w 0x17cc25185cb0992 0xb3462d80d7168e 0x2a5c246841d006e 0x5fc5988b430a92) (w 0x35e05988870326 0x221c06b8cfd0ae5 0x14c459840d78166 0x2cc06b81d103a6))) (q (q (w 0x15ce56988a481af 0x17ce431812d1011 0x27fc28281211c4d 0xe5c1e84a978a32) (w 0x378a1cbc34d1c16 0x110c395871d11ae 0x1d7452f8b51152e 0x11546c584030896)) (q (w 0x198c31f863d0036 0x8d47054ad38c76 0x39025a1c2370466 0x2b6c2f781d718fa) (w 0x1cac24b812113d2 0x21e44ff8a971c4e 0x17543ae8b510a32 0x2d0c56985cb0bb2)))))) (q (q (q (q (w 0x18f400d840314be 0x2d3631d86630c7e 0x2a5c393873902b9 0x2a5e33488cd0236) (w 0x2d4428c8403169a 0x6c3ae863b0cc6 0x172c2ec863f0c7a 0x2d3652f8b4315a6)) (q (w 0x2dec5b088dd0ac9 0x2d0c569863d0c76 0x2d961e2886a96c3 0x27fc7138497128e) (w 0x17643ae8b5110f2 0x18f400d84030b96 0xab431d86630c7e 0x297c5b08d8b169a))) (q (q (w 0x100c54b8b4315a6 0x172c2ec8b611b16 0x2d44331875d0036 0x18fc52f863d15a6) (w 0x2a5e28c8b430c76 0xee2af8c8f0075 0x922236c55d08d9 0x2cd41b286c504ca)) (q (w 0x100c20286e90d02 0x1d0c0ba83a502e6 0x4b42b68af915b6 0x92633488351132) (w 0x19a43ef81f116c9 0x10fa132c03b0236 0x8c46c5806f08aa 0x16d414444058c76)))) (q (q (q (w 0x1cd423087908513 0x1d3438a8b3f179a 0x23942c582390e96 0x10fe24b8403138e) (w 0x1bcc39c8c0f07b5 0x22343f7843f08c3 0x10fe44c8835117e 0x1c9c472860b0a0d)) (q (w 0x389c0b2811908c2 0x21cc3ef886b128e 0x10fc334881910da 0x16fc24b8425088e) (w 0x101420182891bc6 0xd441a686670b46 0xec5a18265078a 0x1d74319833b0462))) (w 0x198c52f8a970c7e 0x99631e862f0c76 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,6510901094658763405947325932306449),(13,14362787926),(15,122406174417886809864421391),(16,40213609284890992586139119821389160479),(17,16174940336),(29,16241868957),(33,4169378535259148509215),(35,2398324453952106733582),(41,963870386419859479),(43,100067303481398),(47,918828892453724301),(53,13893181582),(54,16616688715103144019930474951534026758),(55,16712081486),(57,53199119357155448965939336),(58,72845344589573134576918664),(59,13893181455),(63,125359493865611),(93,927837191354318991),(94,126456119214201),(96,132506319282351),(97,1085492868750647441),(99,4464630027627306311705),(102,1581239),(107,932350687727312960),(113,62871263855890825760309384),(115,708186330525489717430808944659),(118,26599319803338400630833169),(119,1040445325121503367),(120,465561775529117575319551556915063255744546),(123,132503567720617),(124,534854176828936409132123234440),(127,9187568535829147361433),(129,98416425255046),(133,105563586428961),(137,55617266144289887205113992),(141,16241279009),(148,8296213649545309759541139105619982),(151,1117024664419754118),(153,125906967576609),(160,7932924206644854997131),(168,105565600014400),(169,963870386017198219),(174,1585329197147611168),(175,1089988770118361227),(182,123615100178952994481725446),(187,163425615864559321056148537350),(192,7084391984306607669281),(194,132505043869835),(205,5801368372192018433410412634103822),(208,25942769225122153660684405521057138665577108447258),(210,102816082632846),(211,463043376060961994285355622414),(213,130568453148416927244681254),(214,26297162157928485549760526),(215,1117025762857664601),(216,842273747041992851),(217,66496823744058005826723980),(227,16712040618),(236,10551785325185745502233),(237,864778000343892001),(246,1040445326933418126),(249,105563317993505),(254,1425454),(261,1117024663345430617),(265,80273610948643),(270,91819019944070),(271,94018043199622),(272,98416089710726),(273,124804368777350),(274,2271889873847502041422045460684834),(275,122105197422654854925770786),(276,92918531571846),(277,95117554827398),(278,8117540287061850931334),(284,23757471843),(287,11437526317883373985814),(290,824246153520562329),(291,86871888109601),(292,40210931939964574769237237611316379679),(301,1035927981531660455),(302,1026934527917342874),(303,1035927981128999046),(304,1035927981531652230),(305,123323051700608133906350132),(306,136905439527093),(307,932325396946477086),(309,960738189015586725192555298833),(312,1080966727188471920),(318,1121515068297052238),(320,18777373889420711876228171802628988962),(323,14362820694),(325,1342104577746755594),(329,2398328948755641090070),(333,837765199746654346),(337,6715331001493094449206),(342,124258371403944),(344,515044717463179285298995609736),(345,869296444452053046),(346,194068164837408),(347,130302598029450),(361,103366957998188231465033759),(362,134155183939738),(364,115462278439071),(369,9150449853955188408377),(370,4169319980765129392145),(371,824246703410593939),(372,9150449837458353037343),(373,819740904289386529),(384,7121262966551994310710),(385,16926990841650492131713038),(392,8855301948225745174700),(393,15168037003),(396,16376537181),(398,1085497268072161425),(399,16175038581),(401,11289920815357093109778),(407,136354273886236),(408,8929156479064548163719),(410,9187564045975227605137),(411,1089971177462849682),(412,9150427321111833264248),(415,849263441162063704976221536281),(416,1116998272919207993),(417,7626485626920758319577906935300162),(418,1441218405574565920),(420,116560246309013),(421,15168413866),(423,534854175943384603354314457224),(425,1089973926375973003),(426,134700644655253),(428,9150404801458388541468),(435,8892357563211104788655),(436,842273747042099354),(449,9150548929847785488473),(451,13893156879),(452,136351925076083),(453,9150427318912206028920),(454,13097638680886774136866),(456,16712081601),(457,9187505471138766872729),(459,9187568522084178296988),(460,596756014607177867081553363110),(461,124259646529711),(462,11806208971939372072977),(463,842273747377537171),(473,14362001441),(474,1950094375933706257),(490,1292568830874476569),(495,564564133898721134272540041230),(503,56523997470041351514079371),(504,31133086873890275574669337),(506,8929151952371149299727),(508,14430150810),(511,391856603189739542),(515,282270278373146871828672757766),(517,16175136849),(518,12027736550504451858438),(523,8560329705973458714759),(531,20106885878555973887314386339420864544),(533,8855365002462174257199),(539,14564319433),(542,255041945144283810672975011862),(544,4169432583403485921312),(545,132506453745868),(550,181424519471114),(551,1035945575999725773),(552,113813211979918),(556,124258706907275),(562,102816284008602),(564,8486213898727913283599),(565,4169450606598625550368),(566,1982669),(568,8744783628215493673102),(569,435806883542358030672054009992),(570,932341339932188702),(577,1085495067438227601),(579,7453178208505624264726),(585,13245271208861257801798),(593,1085492868750647503),(594,1026937277300465809),(595,132506453680335),(598,86744892178370621763682336),(602,131955422773392),(603,117112015798416),(606,58034933307062961994530849),(607,18943588246027971313571336192929300503),(608,391857152744218649),(609,105563720744993),(610,1522279351851835410),(623,94018647244934),(624,36574175471421784959868953),(625,16617236399593237087901235419493253126),(626,87421711753366),(628,16443392154),(632,133056410042422),(633,55616823422433217888854151),(634,129757540212911),(636,132506520658095),(637,869295894964723865),(648,14832713898),(664,113809588076679),(665,2398292919958622126094),(666,1026940026482163865),(667,65288746528717261354746001),(668,12617969311017995788313),(669,16174096465),(670,1292558934397468686),(672,2434166482744992868098160277864488),(684,30226576963107594317611036),(688,125359158263965),(689,4464634540573453647904),(690,1089992070465749194),(695,299615645461909798531929210897),(697,8855473096552094556231),(699,1859799),(703,968380033428299918),(705,9150670557827942711496),(707,1540278906014588953),(714,4169360520860974448654),(715,16443662490),(716,128107467563142),(719,1085463728806281351),(720,9150269686871960772624),(723,1585333595127021600),(724,571996610170284746407102693518),(725,932341340871843987),(726,14206428078128464511811598),(727,13872496542763753201720),(728,1117025764669882580),(731,1121528814205796521),(734,102816149790875),(736,19647221500728248306376718),(737,102266796138550),(738,8412683683694915035283),(747,4021809089018348453932),(749,16175087821),(750,132506319282349),(756,55012028466727876987764790),(761,8486322015906839584791),(763,1117025214175510701),(769,13208395741161340067878),(772,93696068076206599713513494),(778,11142342363015744405542),(780,9039449580055466278944),(788,1085494515534741673),(789,103375628089502813068115986),(790,16174940329),(791,133055269781590),(794,1292599619683541024),(795,1117027414004367540),(808,114363102011531),(809,1020120928945452853645913292880),(815,136355684163789),(816,1585333595462623264),(817,133056343523430),(821,34458075586175828362805306),(823,1585388572990169120),(827,14351864145614343323654),(828,8486466158039661658246),(829,105565666918433),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,123617129618052973334986786),(835,31435871731116696058249230),(836,4169450592853186437152),(837,3514655),(838,5350195369497797992497),(839,166580374143008),(840,133056410042454),(841,8929264525865199591447),(842,1089973924563828850),(843,3514641),(844,114363102126219),(845,3350805),(846,34154552728566677006180377),(847,14508844000472858901004305),(848,3514649),(849,3547417),(850,188022327369750),(851,3416349),(852,3547421),(853,3383583),(857,932333094467485835),(858,3547423),(859,14794739135668052885538),(860,96768164479022),(861,26576044090),(862,26844479546),(863,4169256920475211399182),(864,12618036865563303231567),(865,824258249289285766),(867,3186987),(868,23878683279857277890461727),(869,1288059732078305294),(870,1040445325188653191),(872,3481903),(874,34155991687194967395319822),(875,3186995),(876,963869287847886934),(877,120960239394985),(878,4464634533977860276256),(879,1589801458478759958),(880,932341341543014539),(881,4464404830053416091680),(882,213864340357195),(884,3547447),(885,3383611),(886,108202661326189092844003375),(887,13872496542762075086873),(888,80273610948675),(894,3547457),(895,1085497268072374465),(896,102816283877515),(897,27112915002),(898,14647165200672710262850),(899,133055336300646),(900,14942313105852063088706),(901,13872496542763753201751),(902,3187015),(903,133604220297363),(904,3187019),(908,65288746528713412862705809),(910,3481935),(911,3514703),(913,3318099),(915,3383639),(916,3449175),(918,3514711),(920,463043376061025054576750100511),(921,34154552692529633180205070),(922,12323911273100780077126),(923,711649014735487006),(927,4169450606598893985824),(928,3252579),(930,1089973926241828978),(931,1035908187906162790),(932,1089951383434608754),(935,113262180851790),(936,2941263),(937,1400676665629884454),(940,34156139261164601313984526),(941,279794095989347741577211330592),(942,133053390700598),(943,1080969473349263407),(944,111526358554691710335696904),(946,1080944184179867760),(949,16376537308),(950,702641815480746012),(953,3383667),(954,842269348726972551),(955,222109201236019),(956,1085495067505189009),(957,1116972981198831736),(959,113808983597127),(960,98417969029258),(963,15237537589268316872726),(964,299616552525258930575983132742),(965,1026919683100868776),(966,238048629882912),(967,1445717610041311280),(968,4169450593402942259232),(969,102816082411559),(970,72845750544066088493457553),(971,15235244200),(973,105555331112985),(975,24181431311140196295327758),(976,1544765462204956694),(982,544724750335511681091605094414),(983,9150512907648506642489),(990,684627416971264024),(991,4169450597799847788561),(997,8154433776310258548886),(1004,23879015370781403396653070),(1005,824246703410585742),(1011,13557522589),(1018,1589806406348177440),(1019,1121528809910419486),(1032,133606166577322),(1033,1286283),(1035,450658537199416747288189943862),(1037,837749804301860922),(1039,864771402066083904),(1040,932341341542989959),(1042,927821796849270862),(1043,65289410679054060817121415),(1044,1072112596985051201050039861270),(1045,125903880405126),(1047,299615645461891771489036132384),(1049,596758433233301074223644999712),(1051,500954132593887322140755389127207149912096),(1053,968376734893416593),(1055,1094477525197996179),(1058,13577312604387119996945),(1059,824254949747802247),(1060,1026932878649581715),(1061,133605428011155),(1062,4464634540574997348384),(1063,6288141257870824840332470433357874),(1065,6899906538516784431238),(1070,842273747377578119),(1080,1117010367815032890),(1082,100616522227758),(1109,16308977750),(1110,121508921065505),(1116,41210936217137444710276021427191939102),(1129,200118431744044),(1130,864786795631353905),(1131,1504264403250921542),(1132,14094147738),(1133,7084391984856363483169),(1134,125359158403281),(1135,113813011112078),(1136,133053793386560),(1137,11142342353119804121105),(1138,3383655),(1139,2629919),(1140,945861485468532769),(1141,16624574905800796888285198),(1142,1117019161626460249),(1143,8486186887577791701081),(1144,2398292928205697630240),(1145,106394622792125097779626016),(1146,12323415876591409127438),(1147,5903674262249538740366),(1148,2941215),(1149,19647110820264355939172366),(1150,3449209),(1151,31133086873890827477975062),(1152,1540347076943732806),(1153,824246153520504977),(1154,3383599),(1155,4464634533977927385120),(1156,36574175471417936736157721),(1157,4464634531778367258656),(1158,87421711753363),(1159,102816149790862),(1160,2892063),(1161,1292624905967648790),(1162,87421241942158),(1163,34156139369264188121284678),(1164,36573843430029008950460454),(1165,1080990364070625361),(1166,1080950781651853342),(1167,8412557569709665673355),(1168,102816283967647),(1169,3481959),(1170,3088695),(1171,14765670607),(1172,133605428486346),(1173,8412584594056007590023),(1174,102816082608270),(1175,11142297321521979711530),(1176,1094507215367856330),(1177,3023151),(1178,11806425149669892284448),(1179,131955220938833),(1180,106394622792062421254275089),(1181,932333094467477639),(1182,1585329197147168785),(1183,124523824041323385426673696),(1184,1094477525801844870),(1185,968374535870169230),(1186,1089988771125084306),(1188,129754184671371),(1189,14508844018487257410519054),(1190,3189124992620875076991142087282901426303549446),(1191,16175136976),(1192,16175087818),(1193,2398292919958622093326),(1194,95662813470735),(1195,968361891486441614),(1196,13577348635934461657136),(1197,1094498968359288986),(1198,34155069322960886986620942),(1199,614072667604566413065298436216),(1200,7084369466306188484638),(1201,6752269527285920596103),(1202,3514721),(1203,1292599617871339552),(1204,96218878451854),(1205,15369453742),(1206,2744623),(1207,3449143),(1208,157786093256736),(1209,86322065752122),(1210,6862904954082770862138),(1211,1040449725315760209),(1212,995343900522971168),(1213,34154552733070276633559054),(1214,3383607),(1215,1022428728394137754),(1216,11843201539279130247199),(1217,19647073926779507122053142),(1218,2810167),(1219,195611453197918226425913270294),(1220,1876188),(1221,2810143),(1222,26599578080272879938953242),(1223,4381475898980263973644066373107848),(1224,1292563883072307222),(1225,106115020226720),(1226,1292563332980850710),(1227,819735405792378934),(1228,842267148965462150),(1229,3547439),(1230,31131869222130632009891854),(1231,2810191),(1232,7711666876497440022671),(1233,15302631624),(1234,1117010367546597430),(1235,2892119),(1236,932341891634380959),(1237,102815008735374),(1238,14315123807345938333762),(1239,788217906391629963),(1240,720663362091032723),(1241,7084261373319203307553),(1242,7084265876919165763648),(1243,102816149790886),(1244,842269348257251467),(1245,129755929600175),(1246,932341340804694166),(1247,132506453778608),(1248,2398292928205429145614),(1249,118208238706835),(1250,9150301218122102784120),(1251,3383631),(1252,4169378535259752366094),(1253,869282149592932502),(1254,2941271),(1255,2744607),(1256,4169432585602442068000),(1257,54408008319311277428695055),(1258,14765211723),(1259,7637740263871517638790),(1260,13208413754460270542886),(1261,19647110820264355939139598),(1262,4169432583401338306577),(1263,842269899086766219),(1264,3210026233041166532633),(1265,9150670557827942449320),(1266,96768768483467),(1267,8486340030308973068315),(1268,3481969),(1269,869290946491195534),(1270,1654957),(1271,131955691233424),(1272,1040445877024571527),(1273,16175087789),(1274,968376734893449369),(1275,7084382987553988771984),(1276,1035929631336022183),(1277,1026938926702100680),(1278,968387732895285383),(1279,1121521666105114777),(1280,3394561240968422752270),(1281,819740897712545809),(1282,7651246166),(1283,8855085735304879267855),(1284,2028404386284037923462673126735878),(1285,927828394320977935),(1286,7600878300365559554063),(1287,13872496542212319518776),(1288,1693419988129865753),(1289,16710942806),(1290,226503757791264),(1291,16711041110),(1292,136355750281302),(1293,8053997654),(1294,7651115062),(1295,2398292928205697581070),(1296,963884130382315659),(1297,936862532081139847),(1298,4464580488031405129753),(1299,9150422813657874776121),(1300,1116976274834137143),(1301,1085473625417654417),(1302,8486322025807343886504),(1303,120960373448863),(1304,66526628028441),(1305,113257751429198),(1306,16175087823),(1307,87421509361679),(1308,13208332681418425950255),(1309,16242229475),(1310,932333094467453063),(1311,7852630109),(1312,15167873163),(1313,15167996013),(1314,15167496235),(1315,13893157006),(1316,8892393606303452627088),(1317,15167774859),(1318,13577348635934461386769),(1319,13872496541113814548536),(1320,16175087786),(1321,8855432564711244300430),(1322,932356185352691847),(1323,927828394523099279),(1324,16710811702),(1325,15168413898),(1326,6862972516324592582815),(1327,2040035),(1328,1859767),(1329,125358420082888),(1330,118211057238163),(1331,118211057508499),(1332,64987400666154528100458639),(1333,2398328961401299927062),(1334,9150449851754554531870),(1335,5756041752418271633441),(1336,120960373448851),(1337,8412683686994054299790),(1338,15839494325),(1339,11745468558),(1340,96218677321870),(1341,13556752411),(1342,8412683685344451289230),(1343,102815478431790),(1344,1445681871819456526),(1345,9150666030035837517881),(1346,5030631862445306798845111413702688),(1347,1026942225102790801),(1348,1085497268072218825),(1349,71635164107590728847581198),(1350,5030631862445675805811126671048840),(1351,720663361620656174),(1352,14094557338),(1353,131953879081072),(1354,10551893420373096783894),(1355,136905439781050),(1356,133605092835482),(1357,3449191),(1358,1040449725315760270),(1359,936862535503962271),(1360,864793395117564060),(1361,102816485294234),(1362,102815746965555),(1363,31435871654542306642878486),(1364,96218408804491),(1365,14094393483),(1366,932356186829086879),(1367,1089988771125354635),(1368,1094477526070542490),(1369,1017924576259162246),(1370,614090803521047510010643480606),(1371,4868253717374550177011259175813134),(1372,83572547919905),(1373,1585329197147226129),(1374,87971601817742),(1375,1679514),(1376,13960339654),(1377,1585317652208025625),(1378,963870383466553398),(1379,26599578134303431016529942),(1380,5030631862445306618660444455690272),(1381,14094540954),(1382,8855364983772758269967),(1383,16926990841650492131688462),(1384,1022432576684834975),(1386,8929242063402266329202),(1387,4169378540207890579470),(1388,36574175471417386913234969),(1389,3247018814125625311254),(1390,134156727574675),(1391,157785824821280),(1392,3246987262537337356302),(1393,824254950418817166),(1394,10551803340134145040406),(1395,120960239394955),(1396,10588822942266880737311),(1397,15168299213),(1398,968361341327909006),(1399,193528072962080),(1400,132506319274158),(1401,869294244489199649),(1402,3246987288378746650656),(1403,16926990841650492131721238),(1404,3246987262537337356310),(1405,1657386792527921231),(1406,1585333594590093344),(1407,1017927327722881162),(1408,932347937874485393),(1409,819754099772031030),(1410,6774572421017909044438524787998786),(1411,36574175493948582075686982),(1412,114363102478471),(1413,4169450606598894059600),(1414,1049444827861950624),(1415,34156139369251542462447686),(1416,4169450606598021529670),(1417,36574175493948580800577606),(1418,569517707961641409315949715604),(1419,8486466158589753508040),(1420,13577312604387052888111),(1421,10551929453568162258970),(1422,299615645461855750389538013198),(1423,13208413754460270772294),(1424,120960708993171),(1425,136905507045596),(1426,87971601760395),(1427,3394597274163891191830),(1428,1026919682631098536),(1429,61146942257473754413815136910865662018),(1430,136355885244596),(1431,414374601393692689),(1432,864778550032515136),(1433,1950084479993561102),(1434,11437373169657520209951),(1435,16309387477),(1436,1040428282691068039),(1437,4464580488581832179744),(1438,132500950171782),(1439,12322934004626561294410),(1440,1540278906819895321),(1441,16242221242),(1442,96718234826095207838384153),(1443,72542633564368903964164240),(1444,792729753094414482),(1445,8892357563210836279438),(1447,188570606698528),(1448,1851597),(1449,968361891486376071),(1450,120959836577951),(1451,87421443268750),(1452,8486322025257252274310),(1453,87971601694743),(1454,1657421977235554384),(1455,909829390988296291),(1457,1089973925704958066),(1459,1121526064889823432),(1460,14764630091),(1461,896312544523829383),(1462,62870636662092568835793031),(1463,34155991687204313848217632),(1464,1117025764334338260),(1465,14765605011),(1466,414379548592177181),(1467,133053122240658),(1468,827042477460455760500823244872),(1469,14564368591),(1470,1950076232918056982),(1471,132505916842195),(1472,1117025764334338265),(1473,175929981149209),(1474,8929066404872709161106),(1475,1085463728604979342),(1476,10551929453568162258958),(1477,932325396946477102),(1478,132506990485703),(1479,132506990485680),(1480,133057082081482),(1481,869291496448450713),(1482,1504253408134668358),(1483,8296332496021207130562548075782162),(1487,3246987288378746339342),(1488,176477790994464),(1489,4464526444836547911712),(1490,1020120928945452853645846184016),(1491,106114214731921),(1492,10551893420373029634070),(1495,14765252747),(1496,14765482123),(1497,126456320385126),(1498,85772108693537),(1499,136355616858326),(1501,100061531258905),(1504,13577821562824274280528),(1506,932341891634348177),(1509,109413622153383),(1511,896316391606640786),(1512,8597218666330316988586),(1513,15532703509397612847191),(1514,869295894964723857),(1515,1040428282691272873),(1516,86871888756769),(1517,125358420066458),(1518,1085481323207401670),(1519,8929066404873044705419),(1520,1950152650117210126),(1521,941365585442832528),(1522,118208171499662),(1524,12322888959833657434129),(1525,788210208669253766),(1527,1441187618107924497),(1528,968361891486474387),(1529,87971601719435),(1530,15168299178),(1531,8855274904080005603375),(1532,13557383277),(1534,11031603344631304355874),(1535,75263602025642968384438417),(1536,8892357563211104788625),(1538,116009148244110),(1539,13557293213),(1540,13556883499),(1542,1094500067468443802),(1544,87421510402063),(1546,869290946692645017),(1547,12322888959833724805134),(1548,4169360520861242884110),(1550,12617969311018801094687),(1551,105563720646689),(1552,7600896314770914394139),(1554,26296202859679909463449614),(1555,1504264403250921486),(1556,827016490278240978391219650574),(1558,34155991790799201449361446),(1559,7600923336362504347663),(1560,1085468127255675049),(1561,8929021365024385925136),(1562,1089970077414260850),(1563,8412584591307564245127),(1564,68915892971992665942253714),(1565,837768498281513018),(1566,788217906391597191),(1567,788217906391621767),(1568,87971601784979),(1569,8412526042313250930856),(1570,810742502202261534),(1571,864790096045736000),(1572,7084337941660231131200),(1573,972895730300797075),(1574,1585388572453232672),(1575,105565397917760),(1576,7084391984856363483200),(1577,8486466149785069477952),(1578,1094480267869478976),(1579,87421443252359),(1582,1117025214175502509),(1583,15168135341),(1584,15168037037),(1585,4169360520860639027232),(1586,837755296490463257),(1587,4464621029224211488785),(1588,3394556734617197617166),(1589,16175136944),(1590,788217355763310608),(1591,968370137823658119),(1593,510083890325488161882828259462),(1594,7600878270131204579382),(1595,55617118610871343442477204),(1596,124258371461295),(1597,3394592766715301666838),(1599,4464621031972453687313),(1600,2914878323463230324753),(1601,792729753027223687),(1602,6457072074813548388382),(1604,788223404620783751),(1605,96768768532615),(1606,8892141388779454971934),(1607,14765236363),(1608,716156463526002742),(1609,1585329197416046624),(1610,13577348635934797389872),(1611,68915413320603656676008073),(1612,8892141388778314014750),(1614,26599578134329822517215302),(1615,15839084683),(1616,16175038645),(1617,8892357580805170086086),(1618,132506654679185),(1619,120960373448861),(1620,255041945181199821217651351566),(1621,13960339598),(1622,1089992070196510798),(1623,6309079233575879180302),(1624,9150548930945954291766),(1625,74959009283906837427200087),(1626,136349643120727),(1627,117657945710681),(1628,711652312129151006),(1629,132501956862095),(1630,91819892498566),(1631,136353804386393),(1632,842273747377438855),(1633,1089954680358510679),(1634,131953878524016),(1635,1089988771460898955),(1636,127004197142558),(1637,128104850071694),(1639,1080977172481056822),(1640,747778050492341194612722188326),(1641,121508249124892),(1642,414375150545666077),(1643,837756402579759239),(1644,10335526995),(1645,125358218363022),(1647,108202698242195238399959087),(1649,8855279415932480438384),(1650,824246703410618515),(1651,864776894657339417),(1652,12322934004626561294350),(1653,6604722595743782789258),(1655,869289297358077982),(1656,824246703410593945),(1658,9150675058121249792105),(1659,8412526041763293757582),(1660,1116991675178483832),(1661,1035945575932084363),(1664,124806650757288),(1665,8412557571359201657000),(1666,1026919682631073959),(1668,120959836577949),(1669,1085463728873529489),(1670,34155548960842945191600160),(1671,36574175471417386980343833),(1673,122407429003676895716900930),(1674,8486466157489234174016),(1675,1040437629345456297),(1676,842269899086971035),(1677,8486430102296889712670),(1678,11437499272096421175318),(1679,6641602578040793268257),(1681,927840490828922958),(1683,8486430115490425069607),(1684,837768498281513075),(1685,810742502202146832),(1686,1035926881885814886),(1687,24181431311148993462222862),(1688,9150620988537844391975),(1689,15052993575241854238749),(1690,1094476967924981783),(1691,34155548960833047976206358),(1692,12322780866295170981919),(1693,100949106358957323512569887),(1694,11437373169657520111647),(1696,720663361889624199),(1697,1441214007527989280),(1699,11437247068317056942099),(1700,193528878202912),(1701,968367938397724810),(1702,23878056036510077672480790),(1703,2398328957001978265617),(1705,132505111371921),(1709,8486322025807343861928),(1710,133056812695664),(1711,1085497266461343889),(1712,26296534905579585715617823),(1714,114363102257297),(1716,132505044123793),(1717,1040445877024596103),(1718,788217906391629969),(1719,326709291443578763060133405436107263696928),(1720,932341891634380939),(1721,14765645971),(1722,1504313883555913742),(1723,932345739992227975),(1724,87421711687819),(1725,13960339591),(1726,968370137823649937),(1727,9003105580547723968659),(1730,927844337978490958),(1731,1504245711217238030),(1732,15369371760),(1733,133054732910670),(1737,85771571175457),(1738,7600743172038122463310),(1739,132506654736553),(1740,68623707732133345900019043124610875426),(1741,13872496536164938293303),(1742,1693488165703065656),(1743,8154420235271450837128),(1744,13208332681419566997542),(1745,5903674260600472608903),(1746,4868174493749455839422537333293168),(1747,9150512902143969075257),(1748,74960116241692341310070841),(1750,810742502202245148),(1752,1080962878159519856),(1753,927847086824210465),(1754,105557411708956),(1755,936854287421407296),(1756,69520134529876093897367686),(1757,105565599457344),(1758,1017901487387525259),(1759,1026919682966642856),(1760,837755296490463263),(1761,932332544376094855),(1762,10551803340134145040398),(1763,886401642303803698614343491631),(1764,15235293352),(1765,132506386440369),(1766,1080981568514555993),(1767,7600896314764337471503),(1768,106394622638937284675223584),(1769,1288061931101593622),(1770,127007485706375),(1771,111611772813446),(1772,1876170),(1774,86871619674145),(1775,86871888822305),(1776,132506654875817),(1777,133057014612080),(1778,963872585039945786),(1780,133053390503966),(1781,1116994972370542650),(1782,5030428814283527379512238442545182),(1784,614090803521155593102628077624),(1785,8486367031562886520896),(1786,86871620321313),(1787,927827295346475041),(1788,1080949682677350433),(1789,1085491767493902508),(1790,279805884750227058823260405774),(1791,1035952173472145547),(1792,1089984369185931345),(1793,157784281120800),(1794,34155401386880458299793430),(1795,124258371461259),(1796,13892698183),(1797,1089973376486047912),(1798,1855545175863590960),(1799,136355683713144),(1800,824246703410520199),(1801,1508772401461723168),(1802,4169432583401271197713),(1803,129757540212891),(1804,824252750724522122),(1805,927847086018904097),(1806,8892195431967533416464),(1807,5756068778414351368225),(1808,102264246001680),(1810,102264782872600),(1811,133053390454808),(1812,932345738918355079),(1813,1116998823010697336),(1814,188030850195478),(1815,842273747645841542),(1816,6789226075724599992455),(1817,8929215034653381017714),(1818,15906455706),(1819,105563720712225),(1820,1585329197415661585),(1821,3394556734618204373009),(1822,7084337941660231131169),(1823,837765199679455391),(1824,864793393237540897),(1826,44131105699797614385815567),(1827,842260551761551505),(1828,16175112241),(1829,788217356233130129),(1830,16926990787607296603275286),(1831,58034896418086111723847830),(1832,16174882992),(1833,1080977170870444062),(1834,463043377573595008880301309966),(1835,31133086873890827478319136),(1837,15168299155),(1838,864793394580627612),(1839,1441214007528063023),(1840,475421871420022898149662179361),(1841,96723215973969593341706272),(1842,9150620994039631102016),(1843,8892168412026620747834),(1844,48060594291948071934803992),(1846,86441110935733452277014553),(1847,1932106368723574816),(1848,8855473083357954695207),(1849,594269252609454745176567570470),(1850,195611453197918226425913270297),(1852,1080949679992610849),(1853,819741997962543137),(1854,1292595219824762912),(1855,96768432914478),(1856,1292580927314640918),(1858,8560262142083443318919),(1859,1089987120515678387),(1860,10551893412126692392977),(1863,3894658446553275118810354003574920),(1864,12322785372643577421855),(1867,8929156473015153606672),(1870,8929093428119875035250),(1872,7932964730244871307328),(1873,26297162157915291007500302),(1874,1085462078800461854),(1879,93469629595694),(1880,1508731716511252494),(1881,7084369463005371957271),(1884,72846377854976078946623658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e46ff8bc515fd 0x271c58242898962 0x1d9c22f83e70af2 0x1cfc58789170a3a) (w 0x100c24b846b15f6 0x75c14486db1b16 0x18f433183e30c5e 0x18ec13a827b14be)) (q (w 0x17841cb8e0b07a2 0x268c5b384d50baa 0xec2368b4307f6 0x9d62d18de304ca) (w 0x382c2f082ab0b99 0x9d42d985bb1476 0x48463d427584ca 0x9941558e0a84f7))) (q (q (w 0x362c2258b3e8513 0xa240e3440588aa 0xa261328e0b0bc2 0xa2401d822f072d) (w 0x75c02780f8872f 0x1ce413d8c931c4e 0x362c4e384970806 0x19b42e58455080a)) (q (w 0x37a221fc03b0aa6 0x75c58d81650386 0x153407c816b06aa 0x1ad401d80ff009e) (w 0x10fc2b284050e42 0x297c5a1846d07f6 0x994144863f0eba 0x18ec33186670c62)))) (q (q (q (w 0x9d41cb863d0c5e 0x389a027ca971bc6 0x100c394804f0b0e 0x11542028d8b0e36) (w 0x18bc1fd843f0aca 0x297c31e86310cc6 0x1d741cb86670c76 0x378c13a82890c7e)) (q (w 0x9942368a971686 0xaa417c8dfa809f 0x2e3c52f81c71b7e 0x99402785d916ce) (w 0x1f3a027cb4308da 0x1b0428188630242 0x70e2af83d081f3 0x71e44584971101))) (q (q (w 0x74a132c49710f1 0x9d60eb8137004a 0xa260eb8c15183d 0x11e422f83e71609) (w 0x13e31c804e8553 0xd564528ca9118d 0x140460e8c750be5 0xe5e2808d1b0a06)) (q (w 0x125c4518c951151 0x269c36044058bde 0x7e455e443f82ba 0x68621681a088c3) (w 0x37d2216c51f1155 0x16946fe42898512 0x1ec465487aa8963 0xb8465444d58f46))))) (q (q (q (q (w 0x25644474579810a 0xf722d9c88b1112 0x274c69145b583ba 0x17e02f80e08b7f) (w 0x2112070c2f91b2d 0xb7c2f7460b8936 0x15ac0d085688c5f 0x1bcc39c83db07b2)) (q (w 0x68635686ab0d4e 0x284318c1f70f6d 0x351a0e5c1d70396 0x18242814127824e) (w 0x17c2319c72712fa 0x10ce21884330ec2 0x31671c819d0189 0x222c3f081bd0942))) (q (q (w 0x259434586970ffa 0x1a5c4b280c4833b 0x7c43e240c58942 0x197c22146678f72) (w 0x343c32583408d2f 0x1ab644788890f8a 0x19a435681eb1b69 0xfea356c7c5111a)) (q (w 0x21aa362cb7b086e 0x222a36dc07b0f26 0x102c2b64715929e 0x1b6a205c79b0a5e) (w 0x1ba436583631a3a 0x2e2a36dc11d0d6a 0x115465587a716e6 0x102c44581c7127a)))) (q (q (q (w 0x197424785530b46 0x1d0c3c2856d0ad2 0x223c29782b90db6 0x1f143cd834110ae) (w 0x32ac03d83028817 0x168c4a781c70c0e 0x14bc3c28a110cba 0x138a181c48f0f36)) (q (w 0xd8c00e8087085e 0x1b2c0dd815b02b2 0xc0c35a86a30dd2 0x22142b6856908c6) (w 0x1e6c297881d10fe 0x7c3bb401d823a 0x39c1b08a11141e 0x1a8c37488fd0d96))) (q (q (w 0x743a1873b0d6a 0x1e6c08e840b03fa 0x1f14297881d10fe 0x761a08857111e) (w 0x137a00fc5770ba5 0x35b46858c3f0262 0x18b418743039c96 0x18e4447440b8046)) (q (w 0x1ce4231c661085f 0x138e28f842e89bf 0x26d4268818d1521 0x176418e46db9102) (w 0x309c23f888b1a2a 0x271c26f474b88ee 0x13f463487a70e96 0x15ac603810a89bf)))))) (q (q (q (q (q (w 0x315423e89c70e72 0x1e9c24c855300f6 0x31a42af810a8ebb 0x1ec3d3875d0896) (w 0x2b444ad475d8aa6 0xa1459947619282 0x22242e687210486 0x190c320866d0e96)) (q (w 0x188644389a30c42 0x2b5c4458c011ca1 0xcac32188830a3e 0x1d44376432b910e) (w 0x222432188830e96 0x215c31085710aea 0x223c4d1832b0c8a 0x15442258761009e))) (q (q (w 0x207c59881fd09a2 0x1d7404d80950142 0xcae2a9807b110e 0x191442b46218db6) (w 0x1ca427186c08cdb 0x2224629847f0e36 0x153422584bb0c82 0x220c03d86210a9e)) (q (w 0x190444444e38db6 0x138e32184e28c43 0x42c24c8e131b0d 0x223c3d388830896) (w 0x126c25886208e97 0x152c498888b0ebe 0x1e9c447832b0e96 0x2b404d804f03fa)))) (q (q (q (w 0x138c598819302fe 0x1ec36d86431106 0x2b840b5825c8657 0x2b042478519086e) (w 0x215c558804e886f 0x238c5c485b3050a 0x1cf44cd86b513d2 0x15ac445875f0e86)) (q (w 0x153c12e855317ba 0x2b0424787a708aa 0x97644386431106 0x249c10784c9069d) (w 0x15ac02785531a12 0x148439c888f0f8a 0x6f457086ab0a3e 0x190c441825d02d6))) (q (q (w 0x2b040fe848f086e 0x1ec22a80b1013e 0x940168009110e 0xc4320832b0ffa) (w 0x10de3218882841f 0x6f4358871d182e 0x152c2a9846289c7 0x1b6e0d6866c88c7)) (q (w 0x34ec22584630976 0x12643d3809d03fa 0x1aac38e873909c6 0x1ff403d81bd0d62) (w 0x220444488830656 0x83c32086431a2a 0x6fc27f856888c7 0x1c844e386b50e72))))) (q (q (q (q (w 0x1534225855308fe 0x1b6c271c4bb0aa2 0x1ff403d846302d6 0x345444088830656) (w 0x83e10786410c86 0x1ad438e88f50381 0x118e282872f0e56 0x147c231812d0cd9)) (q (w 0x34544408883085e 0x190c3fe8c1f013e 0x83c195807b0c82 0x118e1c28c46885f) (w 0x83c261855f085d 0x60c40f420f8656 0x2504232442f80c2 0x83c21788d889ff))) (q (q (w 0x1344409881e885f 0x1b6a217c20f085e 0x76c0fe825d07fa 0x1ff403d80990156) (w 0x12ec21785890656 0x305a12ec0650aa2 0x1ac4226871d08ba 0x130c0b88dc50fb2)) (q (w 0x49409586830e2e 0x207443f81711d46 0x6b222ec7e10ffa 0x21ac55888570986) (w 0x9744408d1508ba 0x18c03285510976 0xcac3fe807b00a2 0x146217858909fa)))) (q (q (q (w 0x112c4d184c309bd 0x15342a888810aa6 0x14440f84d11522 0xcac107888700f6) (w 0x19844474051885e 0x2dcc12ec04f0aa6 0x1f64355844b0e72 0x3454261886b1b8a)) (q (w 0x13f43fe807b1102 0x117640f87e10b12 0x3714355873904b9 0x21ac22e89270986) (w 0x18440f84d1032a 0x10bc3f0805102d6 0xcac3fe820f00f6 0x1c52028c4370c42))) (q (q (w 0x307a12ec5a30b4a 0xcae0eb810b157a 0x294431683bb1651 0x180c32b442f98be) (w 0x2bea21bc8fd1536 0x1b3c3b48cd1148a 0x39cc356883b086e 0x238412e842f1116)) (q (w 0x18f44478577110e 0x22241218643111a 0x220432588570c8e 0x117675089aa885f) (w 0xa641618cd100f6 0x17ac2ea85cd050a 0x191c44482430aee 0x190c470864b10ae))))))) (q (q (q (q (q (q (w 0x1ec22e8c2e89bf 0xa1414c82c308bb 0x1da426f888b14a2 0x223c2bb84370d9e) (w 0x191c44482430c7a 0x10bc247864b10ae 0x10de321888d11c2 0xb44225845d1a5d)) (q (w 0x31ac14282990b96 0x16944458a510bb2 0x15dc47084370b46 0x191c444863d111e) (w 0x10bc24788810c86 0x221c0c98cda885f 0x314422a8a64886f 0x11dc21b80af136a))) (q (q (w 0x1d7c0ce86d2886f 0x29a426182c30f4e 0xefc2af82850bb2 0x11542e985cb0a9e) (w 0x191c44482430aee 0x67603d864b10ae 0x33c29388371b6d 0xd040b381d701a2)) (q (w 0x223c43f888506da 0x30c44541678a32 0x59c0d585a504ba 0x24144cd89650ece) (w 0x109414282c30da6 0xb401283fb170a 0x2fc55f83f90012 0x220405d842f1496)))) (q (q (q (w 0x22342bb8887033a 0x1ec47082430572 0x191c444864b10ae 0x2ee321863d111e) (w 0x125c66889330bd5 0x222c2ea82850b4a 0x15242d88b710ba6 0x146428b84c70a8a)) (q (w 0x2fc2178031005a 0x18f444785771102 0x222412182b90c86 0x18432588570c8e) (w 0x76c55b40318176 0x207c14285d9013e 0x6540c485d30b96 0x1ec470857708aa))) (q (q (w 0x1840b586430ffa 0x291a018c0310176 0xc4443845514fa 0x1d9c4e38c268063) (w 0x175444585a515f6 0x223c2bb85cd14a2 0x2ee32388890c7a 0x145c594854314e9)) (q (w 0x740e38d4b0c5a 0x11fc23d83fd091e 0x171c16186d30e3e 0x112c22d80bb050a) (w 0x14644408243110e 0x238444683bf085e 0x2224617863d0ffa 0xc432588570c8e))))) (q (q (q (q (w 0x1d9c57d401d8c86 0xb0c44589050b4a 0x172c14285d50bb2 0x2204617801d0ba6) (w 0x18f444785770062 0x215c32388890486 0x14bc3e2401d8c96 0x39cc470842f1076)) (q (w 0x18f4447888b0b4a 0x191c44482430c86 0x220400e864b10ae 0x16c45c687ca8063) (w 0xa641fc8ea107f6 0x29442ec81930b96 0x18f44438af10886 0x176c00e82b90c86))) (q (q (w 0x2382018c0310aee 0x190c00e8031086e 0x172c54585d2803b 0x5fc6a08abc8063) (w 0x207c04f8a468177 0x27c65540bf819a 0x59438c846282cf 0x298c2e584ed0bc2)) (q (w 0x33444383fb0d8a 0x123c24084c10f8a 0x28ec441845102ce 0xac01a80cd013e) (w 0x2fc1fe841d0826 0x238205fc0cd103e 0x1ff40a48dc30326 0x2fe066881f017e)))) (q (q (q (w 0x3340eb8e291c6d 0x6762b0892682cf 0x335a05fc645017d 0xfcc66d84c9033a) (w 0x5460668150833b 0x1d7a12ec0b11981 0x174c14282bf0bb2 0x1b443248a3b0b96)) (q (w 0x1ff404081bd0d62 0x5ac0c4819303b6 0x7f422a8645128a 0x5443d3881f04ba) (w 0x12e205fc0cd017e 0xeb42e9415180d6 0x115432489451476 0x139c0b041db8c8a))) (q (q (w 0x76e00481da82c3 0x3340eb8e29183d 0x10be28f850084bb 0x10de45785a71195) (w 0xdaa22ec1e91015 0xdae6df8d03070a 0x44a231c02d1445 0xabc0394113870a)) (q (w 0x454209853e80e7 0x9444b185370072 0x4cc08980730016 0xf43258e290986) (w 0x3340eb825d013e 0x582039c13d0c7e 0x3764253413389da 0x11020b0c4551612)))))) (q (q (q (q (q (w 0x35dc0fe425185be 0x27a42f8825105a2 0x59a12ec56d0e7a 0x1924331407380e6) (w 0x378c0d7825d0b4a 0x238431f8e0f02c2 0x19143258073019a 0x8c408b4073891e)) (q (w 0x1cc6bd416182ca 0x1cc32581da80e7 0x59e3258cc680e7 0x174c11181950361) (w 0x153c5308a5a8363 0x59c0d8899908aa 0x59e039864508aa 0x383c0d8c6490179))) (q (q (w 0x19140b3804f00e6 0x59e1118bf480e7 0x2a420edc7270a01 0x59a12ec1050202) (w 0x2ac6dc4167843e 0x2fcc3b64385800e 0xff403d81ac8827 0x5ec04a81cc8883)) (q (w 0x12e609d89ca8903 0x24b2240c1fb0901 0x11941cf8aa919d6 0x26bc056881a8983) (w 0x2d0414344df83a2 0x1ddc39184c489cf 0x2d041b080f50a6f 0x1c9c3a186e90242)))) (q (q (q (w 0x34466540f58e72 0x29240118c6b13c6 0x11541db829b05fa 0x176452885cb08b6) (w 0x176c323863d0792 0x3dc4f1453f8aee 0xedc14d82fd07c6 0x176452885cb08b6)) (q (w 0x15dc323863d0792 0x29ec71c429b8a7e 0x1dbc35a8965037a 0x172c2ea85eb0ee2) (w 0x1d9c595453f8942 0x2cbc4e3852b0a4e 0x11544538c271832 0x2264250853f0896))) (q (q (w 0x30d229fc11b117e 0x3a745d3816306a2 0x1b2c0df87d30232 0x149c15285d68a8b) (w 0x17ac2f8856b0a56 0x1ce435889e90ca6 0x29a465545b18d56 0x125c453845517ea)) (q (w 0x1f4a2f0c577091e 0x16c436585450a6a 0x287408d88c11132 0x14fc3da85e116a2) (w 0x15dc50d864719ea 0xa6c46684fd140a 0x24222a2c63d0792 0x151410487d306f6))))) (q (q (q (q (w 0x33d429f87b50bc2 0x46c14d83c9119a 0x191c5028a1d0c7a 0x15162bb84fd1436) (w 0x238c4a580c50da5 0x2322062c08105c2 0xdec4c845b18c76 0x35a22f0c11d03b2)) (q (w 0x31043a44603861a 0x194e60482be8c43 0x195e46882e118fe 0x176457886ff0c99) (w 0x112c32b88cd0536 0x1ce44cd89c71b0e 0x1f4c297856d0e86 0x8043da8e0107ea))) (q (q (w 0x214423b80cd0406 0xedc02788d10236 0x195c6ae85ce8cc7 0x266c4e38d870896) (w 0x14bc2b687430e72 0xfd470087b511a2 0x64471a465788ee 0x13cc6eb87490b9e)) (q (w 0x310474e83c51c16 0x3d2336c3c90076 0x1c9c4598b4109b6 0x242c46487390c8e) (w 0x46c24b8ad902ba 0x193207ac37b0a5e 0xa6c5788c6b0b26 0x195c07a88cd061a)))) (q (q (q (w 0x198c52e866d0fa6 0x46c02788d10792 0xedc066886710a2 0x123c6a98e008caf) (w 0x14bc702856d119a 0x1aac027873911a2 0x219c08e81e30d96 0x198e0498477019a)) (q (w 0x28ac0d78e010ad9 0x13c1e48e9d0536 0x149c59587068cdb 0x125c0ae8c93035e) (w 0x1ce457e866d119a 0x371435886ab13d2 0x13c01d88d10fde 0x11dc43d88bf1132))) (q (q (w 0x24c33187d30236 0x21441db8657101a 0x32dc5778ac08caf 0x297c2bb859b11a2) (w 0x2bfa331c11b1476 0x1ce4331866d80fe 0x149424346638d56 0x4840578749031a)) (q (w 0x23444598a21148e 0x28ec52f85770b36 0x219c46084550cda 0x229c08d83b7019a) (w 0x336a356c1570cae 0x6ec0df816b00f6 0x474331811b1182 0x23040ab86ad101a)))))))) (q (q (q (q (q (q (q (w 0x229c1db80cd10ce 0x27b468046638cae 0x291c56080d31326 0x19b45d38a3b0b36) (w 0x198c3e9820908aa 0x23041db8657114e 0x198e0c886b281a7 0x1ab649d8c410e92)) (q (w 0x194a359ce9d07c5 0x1d0c17087bf1336 0x123c253856d119a 0x6bc5238ac100f6) (w 0x19b451d85770b36 0x2144460804f08aa 0x195c453811b076e 0x1a42069c0d30f6a))) (q (q (w 0x195e468859b8a3e 0x35ec57384551c65 0x154c2478691914e 0x25942b4856d02ba) (w 0x7d442889350df6 0x14bc069888d0702 0x11546bd8e328d97 0x154c30c876a8d9f)) (q (w 0x14bc36588cd1462 0x22343e981f50702 0xcd4011461981a6 0x23041ee82d10bb2) (w 0x1b2e069888d03ea 0xdd436dc63f10cd 0x1b2e069888d0d96 0x1bf43658d431199)))) (q (q (q (w 0x7d442885690e86 0x285a365c0d3111a 0x23443e986cb1986 0x12ac36746cb8c32) (w 0x4843d046ff914e 0x28bc25d8a1b1682 0x16c2383ce75101a 0x7d442887070486)) (q (w 0x34c44683750aa6 0x2ec437f85b191a2 0x18fc433804f0aa6 0x1f4c30c88d10d96) (w 0x1fbc0b581d88dff 0x2d54684854f101a 0x14a4296866a83b3 0x226458c815d08ce))) (q (q (w 0x34c44681f5117e 0x11540ec452990a2 0x27a44b28529114e 0x1bcc37c86fb0d56) (w 0x219c37f88cd168a 0x154c02783a10c7e 0x214430c88d10d96 0x34c44687d303ea)) (q (w 0xe0429780ec8a53 0x76402740ed83ea 0x3b42b588d10aa6 0x1bec4b286f30d56) (w 0x22340fa8375073a 0x23220ecc85101a6 0xb0445982430832 0x32ac1fe807b0b0e))))) (q (q (q (q (w 0x1c9c0ec848f1582 0xdd41ce86f3120a 0x229c039845510ce 0x1ed416e87d303ea) (w 0x2144069888d0a52 0x25942d8856a83b3 0x7d41ba839d0df6 0x126407688d1009e)) (q (w 0x1b6c42880d3111a 0x1ed424c80ed11a2 0x76442880d3111a 0x820ecc7d30a52) (w 0xb7c24b80430aa6 0x8642880d3111a 0xf404f85310265 0x2dcc3678749094a))) (q (q (w 0x7644608bb1124e 0x2304543438188aa 0x12ec0d688b28833 0x14a61fe8a91099e) (w 0x194403d86950e92 0x10646558d7b1582 0x1cc433811b0702 0x374a296c021114e)) (q (w 0xddc32b84ad0d26 0x13c33688d11476 0x223408d88c110f6 0x229c039886701a6) (w 0xdb46b044ad8042 0x232458a88b30486 0x249c20e841b09da 0x1b141fd84190d2a)))) (q (q (q (w 0x1144523848919b6 0xb7c0ec88c100d6 0x115442880d3111a 0x84453807310ce) (w 0x14a45604419895a 0x26406886950e92 0x14b420c807b013e 0x229c0398867095a)) (q (w 0xe02010c11b0042 0x764102803b0abe 0x154c4ea8c268133 0x24c3c680430e42) (w 0xec0c48099114e 0xb7c08d80210fde 0x8642880d3111a 0x4440b280d502c5))) (q (q (w 0xc144198c3506da 0x8c3168bb70bb2 0x147c069888d0236 0x1d2432388b311a2) (w 0x7640c284ab1ad6 0x35ec3a4825d0c9e 0x2e4401088cd030a 0x10e01088cd08aa)) (q (w 0x138c69d899f0d81 0x26604984030a3e 0x2bc452883bb1b7d 0x28ec46080230c5a) (w 0x141206ac021119a 0x2a52088c4030a3e 0x10c453885112ce 0x13c4069888d0236)))))) (q (q (q (q (q (w 0x4b4502404381aa 0x1624021864910ce 0x156c5bf404381aa 0x154c50040d587be) (w 0x58e2a8854d0896 0x12bc453809301a9 0x10c24784ab0186 0x233408d88511182)) (q (w 0x35242a540438042 0x1e7c355844b0e72 0x3560b1816b037a 0x8c316830516c5) (w 0x234402785d9066a 0x230401088cd0086 0x10a426e8d128043 0x11f42b6856b0e06))) (q (q (w 0xed439087431b0e 0x22fc44c84a7114e 0x34c446811b1182 0x214401087b50102) (w 0x1fba021c3a1091e 0x10c43d85c10076 0x204069888d05ba 0x10e42880210f6a)) (q (w 0x6162a986470ac9 0xc43a18a3b1c72 0x12d44f78455076a 0x46c2478043119a) (w 0x204069888d05ba 0x10e42880210f6a 0x175c2ac82a10189 0x18bc21984dd08ce)))) (q (q (q (w 0xb742508abb1c72 0xabc20540c58102 0x233402182058046 0xed43a18771018a) (w 0x223408d80210f6a 0x226445f885101a6 0x315c5f986208043 0x8440681d903fe)) (q (w 0x58c09d84d28087 0x2fba062cc41039e 0x3140bf87ef002e 0x1ab445383f5096e) (w 0x46c0ab88bf1132 0x123c010880d03b2 0x223402187b505ba 0xf6a062c85101a6))) (q (q (w 0x55c45f8899002e 0x1ed416e81d90236 0x2144069888d0086 0x3140fc87ef114e) (w 0x860ec8021101a 0x172c2b581851475 0x1e4437d85d512ca 0x115446689ef1a86)) (q (w 0x46c4608021094e 0x10c3da82dd091e 0x8642880d3111a 0x10c42ac80170d21) (w 0x2aec233855309ba 0x12843c88e390be2 0x27a44b28205119a 0xb741ed86f90df6))))) (q (q (q (q (w 0x22fc44c80430f6a 0x46c0ec815710a2 0x5e01080d3111a 0x9b421886550a81) (w 0x13c07a88d08043 0x12342e485a88087 0x107412c80ef13e2 0x2332062c0b10d9a)) (q (w 0xb449640d385fe 0xdec1b140f58066 0x23040b58cda830b 0x7e6292853883b3) (w 0x1daa136c3bb0e89 0x6f44064381937e 0xed600b807b0166 0xf8a1efc6930375))) (q (q (w 0x30d407b8ccb1342 0x32842538c6b0792 0x394400b80231346 0xec1e843f59182) (w 0xaac75c440b845e 0x102c4f18c3518c2 0x39444d18ca107ea 0x5c4608c6b0046)) (q (w 0x102e027865f0bb2 0x33542478ac11c01 0x157c4d187ef171a 0x223461a8ca10aa6) (w 0xbf417f82f305f2 0x23042ec840b05a2 0x32aa20cc3a1002e 0x123c24b88a7076a)))) (q (q (q (w 0x157c3f781a119aa 0x22fc44c88350aa6 0xed64468419119a 0x1a6c0cf80e90219) (w 0x175c699852f054e 0x1a9c4b28afd02ba 0xea42aa86f50df6 0x1fbc66a83db0f22)) (q (w 0x226449f86eb0076 0x223420c88cd117e 0xe8402788d10676 0x3594453849701d3) (w 0x43620c88cd002e 0x131c1bb84271165 0x129449388670976 0x123c07488a700e6))) (q (q (w 0x13c46883b5021a 0xe8446088bf1132 0xc5461a833b111a 0x3a615782d10832) (w 0xe84118803b1541 0xf1461a40e981d2 0x3a4086c2f505de 0x3a5c03540e9802e)) (q (w 0x193456a837b18ce 0x5c027845511a2 0x67e4338a3b1192 0xb2418b8913037d) (w 0x243c14a846500f6 0x30d21d4c12d054f 0xbc600b82f105ee 0x13ea1dac2fd09f5))))))) (q (q (q (q (q (q (w 0x95c05e44199d3a 0x16642fe425784aa 0xa6c52a84a71582 0xa6e22a80171182) (w 0x66e00b807b0335 0x66c32681ed0599 0x6bc2b687430d6a 0x115400b811b1166)) (q (w 0x10d42e2419b809e 0xc4c56a87d30e92 0x66c3238577033e 0x115452a88c1091e) (w 0x66a0cfc46d002e 0x1ec40684a10a8a 0x35946558a9f0f6a 0xa6c46683b7033e))) (q (q (w 0x66e066801708aa 0x9243e984191019 0x13c1e481af0086 0x23341db849710f6) (w 0x219c08d80170572 0x22cc0cd88a7019a 0x92623683f483db 0x1ed440680830a7d)) (q (w 0x1f4c35982090402 0x281402185770b4a 0x13c27e83c911a2 0x92446683b703da) (w 0x334433819b114e 0x2de4000844c8087 0x2c143868711081a 0x149c2ab8b2b135a)))) (q (q (q (w 0x25942b6856b15fa 0x1be437d89c713d2 0x2872000c4970de6 0x13f408d83d906ee) (w 0x2b042078ad48337 0x1cc22a819f0aee 0x23440cd8001114e 0x226401d804f0fde)) (q (w 0x10c446811b117e 0x3a1c548419b89fa 0x192c743419f80e6 0x67c453849702c6) (w 0x346403d8465068e 0x46c0cd890f052a 0x1b8c433419b802e 0x119411d8257062e))) (q (q (w 0x46c14a8d190592 0x285c468840b002e 0x223427e819b119a 0x3064453419b8086) (w 0x27b403d844b08aa 0x7b600b811b14ee 0x1924453843f1191 0x109c1bb886700e6)) (q (w 0x92608d88bf1132 0x219c12b8e310361 0xf645c183770fa6 0x32b214dc11b002e) (w 0x2594330815d0aa6 0x92425d829b0df6 0xf4419d8347069a 0x46c20588cd03da))))) (q (q (q (q (w 0xec021888d1166 0x66c02781af11a2 0x2841d4880c8087 0x4240b188671c02) (w 0x67c3a488a7073e 0xb241d7802f068e 0xa540af8d1900f6 0x66c4598043121e)) (q (w 0x34a021c0170236 0x11dc00b8e01092e 0x10c1dd82f081a7 0x8c41d8831482bf) (w 0x35d44dd419b855e 0x1e4450a85d5138e 0xbd40d2888d00f6 0x5c2f3819b186a))) (q (q (w 0x57c15782d10236 0x9b20afc04301a6 0x5c0af88cd05f2 0xd1c0cf415f8086) (w 0x28ec077869508ca 0x57c453845518f2 0x12320afc017052a 0x7b622a841b0162)) (q (w 0x5c1ed810d1119 0x43602182d10236 0xbe41798ca11869 0x147c2a98001119a) (w 0x1bec4b2856d0ad6 0x46c00b88bf1132 0x13c468803b0fde 0x43402180d302be)))) (q (q (q (w 0x1bcc1ed8c3281a7 0x166c46686ab0f7e 0x28ec2ea85d907be 0x3a414285d30b9e) (w 0xb4400b811b02e2 0xec3f7887b0086 0x11540af804f11a2 0x34c453807310ce)) (q (w 0xa1401b8820821b 0x6440c680e90e92 0x2cc5568cdb03b2 0x229c22a810d101a) (w 0x10c0af887b01a6 0x5e08d80171182 0x1ce4282877f0ad9 0x10e35786ab0e52))) (q (q (w 0x18aa069c2590ee9 0x25340dd40e98e4a 0x46e5528364821b 0x1ef20afc641002d) (w 0x7666bc8b5317e2 0x39a2124c1530901 0x5a136ce1119ca 0x41446c429b8c72)) (q (w 0x9b412480bb0f7a 0x5fc0eb81cf1572 0x7641e986671bba 0xf4c55c8ddd0cce) (w 0x190c00b41d983ae 0x7641e587c48493 0x2d4c4e187bc84db 0x9b46ef8bb517e6)))))) (q (q (q (q (q (w 0x20c454426d83ae 0x271c74842f18f6e 0xea649c87b6868f 0xec63e8812110c9) (w 0x1f543cc8a4d0f9d 0x100c24c8ada87bf 0x15b4319873887eb 0x9a4160440b9216)) (q (w 0x1abc4b7823d1a7a 0xd5211ec6b10da2 0x11dc43287b3010a 0xd562dc85fe84d3) (w 0x2292206c30d17a9 0x184c00b426984d2 0x106e24d85788833 0x1fc2213c0b1148d))) (q (q (w 0x3bc1c5442983be 0x191451d8c788717 0x109a034c069070a 0x1a43bd8821006e) (w 0x6fc40740698716 0x33e21c5c07b0166 0x46a213ca770776 0x25bc16882c90476)) (q (w 0x203c357819512a6 0x2cc058838b0ef6 0x21a4213807b0156 0x46e0398e2b111e) (w 0x20fc118819f075d 0x1b84058877b032a 0x4b445a438b94f2 0x356c21486470236)))) (q (q (q (w 0x26f415783bd101e 0xcb40818cf910d2 0x340ca83af1546 0x8aa08dc38b0012) (w 0xabc53b8d710162 0x46c1c58aa319f2 0x8ac08d80688457 0x46e1df8cf880d3)) (q (w 0x8ae0968a991169 0x1edc44788cf05ca 0x25c0328c3906ce 0x1a445482cf0592) (w 0x247c40783af107e 0x2ac443488c51546 0x8ac4ca8e88812f 0xebc18b88a903ca))) (q (q (w 0x2314551891f101e 0xb2c032823b10d2 0x97c13789df0f6e 0x1a404b8ab1000e) (w 0x25c1db888e812f 0x8ae16882c8812f 0x2862172c24d0235 0x8ac03d8953025a)) (q (w 0x21a455182e5058e 0x2e2450c42c79562 0x1bcc64486ab05e2 0xb4415783db19f2) (w 0x21a44078069058e 0x1eda163cab11546 0xba40f283bd12be 0x203c551888f058e))))) (q (q (q (q (w 0x2b453b42c7876e 0xb9453c8cf885cb 0x25c4a082c7015a 0x1e4204bc3af1546) (w 0x1edc0f2849b1486 0x211c4078cc1013a 0x223c1cc822b119e 0x23145bb80cd04aa)) (q (w 0x25c51d80691152 0xbdc153422b8012 0x203c05b88b5025a 0x28bc59081f1034a) (w 0x19cc3f88cf9111e 0x17341e083bf076e 0x42404b8a3b00d2 0x1dec1968869064e))) (q (q (w 0x25c51d83130456 0x2a8c08d4097875e 0x69453b8cf88237 0x46a115c2951546) (w 0x19245bb411b852a 0x72c0b142a794ae 0x2b426081031d0e 0x1ec55183af054e)) (q (w 0x190468b888f0456 0x18a4467849b049e 0x25c5eb82f70f6e 0xa5403488a90236) (w 0x46c3248bde8237 0x46e14a80970c82 0x72e44781e50a65 0x2d24168819b186e)))) (q (q (q (w 0x1ec40780b714ae 0x1840b58069118a 0x66e3db82950236 0x1dea0f2c0ad0671) (w 0x1840cd809d032a 0x34620cdc11b03ca 0x66c08d829505fe 0xb4417e81ca8457)) (q (w 0x8ac3db8a571692 0x5ac034807b0336 0x46c0f2880f052a 0x46e2a98a7480d3) (w 0x34ca0cdc27f02d1 0x23c0dc816d07fe 0x79647c85908397 0x23aa115c1d90f89))) (q (q (w 0x86610b8219042a 0x30ec04283070f49 0x9fe1db83c910de 0x373c04282030f49) (w 0x391441242a790de 0xb9650388a4858f 0x5a174ccb9101d 0x191400b4339899a)) (q (w 0xca619480168717 0x18da1ccc575002d 0x250400b43bd8c02 0x10a630f8016884f) (w 0x5a219c61b002d 0x185c00b44678c3a 0xcde30083368903 0x134a256c4c9002d))))))))) (q (q (q (q (q (q (q (q (w 0x134400b44c18c02 0x1336300864c8993 0x5a199c333002d 0x180451d44d19532) (w 0x138e591801689a7 0x5a276c60116e1 0x18042b244f1966e 0x149e387801689f7)) (q (w 0x5a294c6011701 0x303400b452d9096 0x14e63008bde8a67 0x5a29fcd35002d) (w 0x35fc00b45419022 0x1566300865e8a8b 0xcc22b2c6011bd1 0x18040d743318c02))) (q (q (w 0x15d63008aae835f 0x2dda2bcc929002d 0x2ac400b45998c02 0x165e2cb80168b37) (w 0x3fa1a9c60106a5 0x18045c240ff8c02 0x16c64ad80168b53 0x11b22dcc6011289)) (q (w 0x180401d446d8c02 0x10b621680168077 0x5a2e0cadd002d 0x13fc00b405180a2) (w 0x17163008e8689ff 0x1a5a0cec19d002d 0x83c00b45ff8c02 0x67e300819e802f)))) (q (q (q (w 0x31ba107c2a1125d 0x2cc25946018326 0x185e10f85a88c27 0x186614a85a909fd) (w 0x15a30dc64b132d 0x64c300861b073e 0x191c269839a873f 0x64c30084ff1642)) (q (w 0x18041cf83570c32 0x29c1f7439b8326 0x64c1cd81411372 0x29c14b8b588283) (w 0x26540e040a7800e 0xa0624f82808737 0x17a21cfc49715e9 0x114c27d43ef9922))) (q (q (w 0x157427d45e987ee 0x334a1fbc3f708a6 0xc0227dc7c103d6 0xf241598bd5078a) (w 0xacc0f787a28567 0x215c0ef87f909f6 0x3242180ccd303e2 0x13ee0e680db00e2)) (q (w 0x157673d83cb10ad 0x26c15181b3132d 0x3260e880c9012a 0x3260648c570545) (w 0x32406d81a909f5 0x25404d83ee8193 0xf3458140c98192 0x15740648049079e))))) (q (q (q (q (w 0x1fe2064c30103ae 0x7c40ef88570566 0xbac064c0c90fba 0xf2c0fa885681b7) (w 0x32606d80c90f82 0x1e8c1e581f710ad 0x3243d18a030192 0xabc0af85f68193)) (q (w 0x177402740db8536 0x6ce31d80db09a6 0xefc2698c5d15e1 0x17320d9c0db0366) (w 0xaac0d985f90b26 0x1fc20d9c5e5055e 0x223a151c88f03e2 0x7c43ef42b38c62))) (q (q (w 0xa346ad42eb90d6 0xddc2b1428d845e 0x31ac6e58dfa8603 0x13ee5798c1e87df) (w 0x157640381df0fd1 0x30c1fd804b01c5 0x1e42ad80e3861a 0x11bc2fd4563801a)) (q (w 0x377a237c30d0bc6 0x2f64237855d0ac6 0x158e2af84c30366 0x164e495803d02d1) (w 0xe3e1c78395001d 0xe3c0b483c5192d 0x13bc27b85930e6e 0x38c025805e82d3)))) (q (q (q (w 0x377c0b480c307f6 0x11bc186855d0ac6 0x130c0d981d717b2 0x5a61c783e280bf) (w 0x11ca1c7c1df0ed9 0xf40718d9f005a 0x377c0b48079071e 0xc3423781b300be)) (q (w 0x75c2618bd90aba 0x79c009405f8ac6 0x17e2af805e81c7 0x207a0b4c3cb0ab9) (w 0xe3e5f88d7916a6 0x11be11581f519cd 0x19a43ef44ef8abe 0x157c0f583b709ef))) (q (q (w 0xedc712455d89de 0x36b2277c4ef0aba 0x1e922aecd2b03de 0x15722b1c7df03de) (w 0x77c27b45938792 0x33ba2eec3b709ef 0x15922f1c3c9182a 0x177626183b70bba)) (q (w 0x179644481f10fd5 0xb7c46a8c57103d 0x742dc45f78572 0x16a41428d2f0896) (w 0x1d7c03d80170326 0x126c62488410bce 0x5e4da809b0f4e 0x192c44484b11105)))))) (q (q (q (q (q (w 0x5c31f8649111e 0x26c3d3875f0936 0x21044da807b0bce 0x15d42cd40179892) (w 0x150224dcc510c96 0x314403180650b52 0x207c03280630936 0x744414575802e)) (q (w 0x215c2ba88890836 0x19403187a70936 0x210400b881f012a 0x29c200bcc49136a) (w 0x154c4e440638ce6 0x366426d86c080cb 0x269224dc727092e 0x26940ed4575809e))) (q (q (w 0x1314649829b0e72 0x1c9422683ed08be 0x11f45cb80590e2e 0x32442c881511ae) (w 0x76e24b82490036 0x271c39c857502b9 0x76e12480c903b6 0x20f21f6c4d90d81)) (q (w 0xc3417f88570d92 0x126401187a305a2 0xa6c4d284bf091e 0x76c432815f10c6) (w 0x21540648859102a 0x76e124801b024a 0x100c186c15f10c5 0x76e124801b03b6)))) (q (q (q (w 0x33da262c6fd1a85 0x63c29c45759996 0x14e6537881e831f 0x4e00981f7103d) (w 0xb3e0568259059d 0x16140c58aa31a09 0x167414a84f5043a 0x19240c7824f04b2)) (q (w 0xc543cb8a50849f 0x166e03184f4862b 0xf6c44080651115 0x8440b285191742) (w 0xb642258a710aa6 0xc5413b82f904f2 0x3f408481cf03ae 0x63c0c584650206))) (q (q (w 0x1ec14a83c105a2 0x2482032c0a10166 0x24b416780650442 0x19240c789b7052a) (w 0x1961db81fd049e 0x63e1008c4109bd 0x8860c681911035 0x22f2127c4f91179)) (q (w 0x315c41542779c92 0x5a42ae8c4117e6 0x8cc11b81d71a3e 0x93a0b4c3cb046a) (w 0x25ac22588a1167e 0x1ce44e382ad08aa 0x34b41c186d90ad2 0x8dc0af829b0492))))) (q (q (q (q (w 0x34a411a82330b02 0x8d4119823702d2 0x36220b4c9890aa6 0x70a127c2d105be) (w 0x262411a823702d2 0x1b645d1886082d3 0x315c04c8c448387 0x112c32580bd0db2)) (q (w 0xa146408d2b0a8e 0x7f43f481f10b9a 0xab422a88a109ea 0x28c43e683c10b02) (w 0x5a41db8c470b0a 0x8d469689890aa6 0x23c204cc2370466 0x36a41218d0d04ee))) (q (q (w 0x154c696809910c2 0xedc62387e903e2 0x7f42e68285046a 0xab422a88a109ea) (w 0xf042c08233046e 0x23144c4858502d2 0x192432381c28133 0x26242a988c50132)) (q (w 0x311c1e087e903e2 0x8dc1198169076e 0x93c4784099846a 0x18fc69688610486) (w 0xa140fe80990c76 0x1fa40f885cd09ea 0x5a41db83c1188e 0x8d41198581046e)))) (q (q (q (w 0xa8414540998b0a 0xb4054816682d3 0xb429841c3820a 0x144c039810502aa) (w 0x38e071873682ab 0x8ce3fd81e30f85 0x8d610f82230ba5 0x70c11bc09919b5)) (q (w 0x72452341c382aa 0x59a0e4c1c302aa 0x70c0c881c9006a 0x23620aac155020a) (w 0x2be440441c38672 0x2641fd41c991da 0x9de04c8534849f 0x29ca13cc0991345))) (q (q (w 0x2644fd42cf8132 0x4604c8010862b 0x2a007c099001d 0x2645b3400b8132) (w 0x110e04c844287f7 0x158226fc09911b9 0x2644ff44f98132 0x14c604c878a8a33)) (q (w 0x298a299c0990a65 0x2645ed45358132 0x128e04c84a28abb 0x340a2b0c0991885) (w 0x26459445818132 0x167604c8ca28b0b 0x2d2a19ac0990669 0x2641c946018132))))))) (q (q (q (q (q (q (w 0x30e04c80c28727 0x212230cc09919ed 0x2646df461b8132 0x129604c84a48c3b) (w 0x1fa253c099094d 0x264238407f8132 0x187e04c892a88e3 0xdaa1b3c09906cd)) (q (w 0x264336436b8132 0xe0604c83808c43 0x17fa0cec0990339 0x26436245ff8132) (w 0x26604c85748c57 0x8a0c2c1210309 0x24742a98ca1191a 0x147c2b68569091e))) (q (q (w 0x224c0968e2c8aeb 0x13e418f83008c63 0x17642fc8e510b46 0xc7e334815e8603) (w 0xf041a281f10fc5 0xf94280872f0dfa 0x224c31d889b07d2 0x21b432383b710fe)) (q (w 0x18ec44d851f063e 0x7ca18fc6471126 0x118c64584ab05fa 0x16ac0e986f11276) (w 0x21fa231c0b303ae 0x17f416882fd07ba 0x15b432e848f0b46 0x1c9c37e87390efa)))) (q (q (q (w 0xf9428f85010e5e 0xa6c44d846307d2 0x118e18f8357014e 0x6ec03d816b046d) (w 0x4b41f483e5035a 0x19e40ce84a28c6f 0x18e649684551956 0x18e405281e70f51)) (q (w 0x1ba469e823b0c6e 0x4b4716872f0d6a 0x224c18f84630ffe 0x168c3bc87a888c7) (w 0x11e42c58083091e 0x1cac38e892308fe 0xf9c1f2812d1c5a 0xc7c44a889307d6))) (q (q (w 0x11e429d858a8c6f 0xf94395871d1246 0x226a29dc3eb07ce 0x14ec280851f0536) (w 0x118c44883e507d2 0x118e18f88951126 0x118a31cc04f1135 0x190633484638492)) (q (w 0x134c32080c110d9 0x302231c31f08c6 0x19a4436464189a6 0x17e46ce83808c87) (w 0x226c15e85d905a2 0x17e6436804f0746 0x1ea43ff8b010fc5 0xd140fb81e903e2))))) (q (q (q (q (w 0x1bf423b806f1136 0x1df42fc83b710fe 0x1ba41af899b11ca 0xf941f585910eae) (w 0x225423188430486 0x18b43cb4645863e 0x19144488479091e 0x1d5438f83e714a2)) (q (w 0x1df4374835f0bf2 0x16443ab899b11ca 0x210c1f283eb0486 0x191618f889508c6) (w 0x224416e8d5f0f51 0x123c1db847910fe 0xa1415e82d10046 0xd7c2fc85d90c8a))) (q (q (w 0x266c374871f0efa 0x16443ab875511ca 0xf9423188430486 0xc7c44a83eb07ce) (w 0x19041248892857b 0x2943ff8289035a 0x243c6ad89a900f6 0xc7c1ab83e907ca)) (q (w 0x1bc44d4289852a 0xa2417e887f06ee 0x1c7c24c84788513 0x162c17f87550f52) (w 0xf9c1f285a317a2 0xc7c44a835707d6 0x1904124435f852a 0x2a6c2c8835b1c5a)))) (q (q (q (w 0x253c24784790e36 0xf9c1f2853b06be 0xc7c44a82bd07d6 0x7fc5ad8e2c86b7) (w 0x103443f435f95da 0x1ea41af87c706ea 0x34e403d80850ffe 0x1c7c1b683e708fe)) (q (w 0x90c2c887550e5a 0x22541f283eb1086 0xedc43f435f863e 0xd7c037889b06ee) (w 0xa24448435f857a 0xa2615e835f06b6 0xddc43f82fd0045 0x129c15e806f1136))) (q (q (w 0xddc31c435b9122 0x18dc1da87fe86bf 0x226c1bd82490f8e 0xd7c43f804f0cd2) (w 0x21b415e836d06b6 0x354c3d4435b8512 0x11e423f848f010a 0x160a1dac3e707ca)) (q (w 0x11542ce840d971a 0x13c41da8891094e 0x19a4027887f0bb2 0x16443aa871f06be) (w 0x21b41ad88430486 0xfac1f282bd0512 0x226a144c31f112a 0xa6c44a82bd963e)))))) (q (q (q (q (q (w 0xd6e1f583e502be 0xd7e1f583e51471 0xed61af86471129 0x1c9c31886f91246) (w 0xb7c0f483dd0de6 0x18c2231c289112e 0xed639388e5076a 0x18541ae86471c59)) (q (w 0xed43ff8921050a 0xfa41f58611062e 0x1c9c4828289112e 0x23941af88950ee6) (w 0x39540cf889086bb 0x73c03d81d708fe 0xf9c1f2819303aa 0x14ec23187fe8a77))) (q (q (w 0xd7430383610232 0xf5c379897d138e 0xb7c44d83770776 0xf6a1aec289112e) (w 0xa2444b82df03d2 0x1ffc42183b50de6 0x28dc16043b590fe 0xd7c3ab899b1052)) (q (w 0x64c31d88950486 0x21fc16f835d076a 0xd764218289112e 0x1bf472f43b58536) (w 0xf9458f875708c7 0xddc144889707d6 0x14ec0af88948a77 0x210c43f83b51136)))) (q (q (q (w 0x1c7c46b435d86ba 0x235a29dc755076b 0xedc1ae458b8e3a 0x1676334824886bb) (w 0x190a2fcc35d10da 0xf94217461186ba 0x18de449842f87d2 0x226c31b858b0e55)) (q (w 0xf9c1f285f9009e 0x162e1ae8289112e 0x22541ccc3990c41 0xd74421861106be) (w 0x1cac491858b1122 0xd761ae804e8bf3 0x115431cc06b0a69 0x29343d480a30672))) (q (q (w 0x22541af88e50ece 0x226c217889302be 0x210c30885f906ba 0x162c4488289112e) (w 0x17e4124863086bb 0xd761ae87ff0c22 0x1cac491829b0579 0xf944de81190d4a)) (q (w 0xa2444b889507d6 0xaf61ae82491126 0x226c58f89cd0c6d 0x225c1f583e5009e) (w 0x225415e81930512 0x248c1ad42bd8492 0xaf43ff86310e56 0xaf614488970492))))) (q (q (q (q (w 0x190c1ae845518f1 0x2c7a15ec2bd09a6 0xf94027889b0a76 0x225c44a83eb07ce) (w 0xd6e15e88910512 0x2a6c58f863d1135 0xf9c1f288d70e36 0xa2444b889507d6)) (q (w 0xed21afc2bd1122 0xa2444b83e707ca 0x13fa1dac2bd1122 0x29c05686f10316) (w 0x1c6c39486310ffe 0xf9c496807b08fe 0xaf4448835d06ae 0x164411d835f06b6))) (q (q (w 0xf941f583b50eaa 0x44378418b912a 0x182c3d4877505ee 0x317c2ea82c90776) (w 0x134c27a8313052a 0x8ec1db887f0316 0xed43aa876f0b22 0x225415e889106b6)) (q (w 0xa2444b83eb07ca 0x21620c5c31f06ba 0x2162144c18b0716 0x216215ec18b0c96) (w 0x2af218fc18b00e6 0x7ec23f835b80f6 0x126439587a90e3a 0xf9c1f28c9d0a02)))) (q (q (q (w 0x224415e889307d2 0x4e4272431f863e 0x216418f85210f8e 0x4e615e88930316) (w 0x1dac650863f1659 0x64c2a6839f112e 0x19a42a9889110da 0x1c9c39c856900e6)) (q (w 0xfa41f383e50a02 0x2164066887f03e2 0x226a15ec2890316 0xaf428f831f8c7e) (w 0x224a15ec18b10b2 0x4e43f182bd0c96 0x226a09cc18b10b2 0x192c31f8893085e))) (q (q (w 0xc7a15ec18b10b2 0x3042ea8897160e 0x22441f583e509ea 0x21b40c5885900e6) (w 0xaf218fc2890cd2 0x210c69c871b0e52 0xf940398891063e 0x216409c87ff07ce)) (q (w 0xa2444a84d30316 0x4e60c588590c92 0xc4c42981950439 0x2e5c131418b84aa) (w 0x6bc24b870b0222 0x239438f872d0efa 0x100c2c7833b0eaa 0x318414385a51a52)))))))) (q (q (q (q (q (w 0x1d3c072864b0712 0x62c40c881b009e 0x19a411d82550496 0x4e42c484d30626) (w 0x10fc302884c8497 0x16242f3812e84ab 0x169412a4289809e 0x31b455e4255892e)) (q (w 0x7a40fb82eb0aca 0x21ac0d7825503ae 0xa1c02783890cd2 0x192c066874f0012) (w 0x361442942898512 0x147c03442bd8626 0x1dd43d5863f0f7e 0x3346d9889d057a))) (q (q (w 0x17541e0892d0c96 0xa5416482d109ea 0xc7e24b8758857b 0x112c03d82d1057a) (w 0x31e449682c90baa 0x92c144829509ea 0x3a2125c58909a6 0x30c2fd40e98d06)) (q (w 0x92c13888788513 0xaf65d980730cd2 0x261a19dc2950b51 0x39b21aec1e106ea) (w 0x1b7a0f0c1e107aa 0xd7e48385690c0e 0xe7e1bd811d03c6 0xed646986850ec5)))) (q (q (q (w 0x52c1eac09b03a9 0x2bc432384d287cb 0xbac000893487cf 0x1f7c439804f0712) (w 0x289c09c8dbb0cd2 0x2146dd87a518ae 0xf9c3a782a7198a 0x13c27e81fd0662)) (q (w 0x26ac60882210076 0xa9e03d81d30cd2 0xcc65d98ad91c49 0xb343d282591afa) (w 0xb8c1ee82d105da 0x432585c31b76 0x19a4439803b0fbe 0x1d3c027838909fa))) (q (q (w 0xcc21f3c13903da 0xe241f386470afe 0x1d3c32585c3009e 0x74c0eb89ab03da) (w 0xf9e2a38a748663 0x15dc2cf89510c02 0xa9c19888790bb2 0x19a44d58c110442)) (q (w 0x332c4f142a780f6 0x20c3d282ff18d6 0x15dc4a884550e9e 0x1ec33485d90c8e) (w 0x107c28b4331809e 0xfa6276852907e6 0x9e426f84350a2d 0x9cc26780dd07d2))))) (q (q (q (q (w 0xbdc64182cd1036 0x1e4323804f0cd2 0x1154236803b18c2 0x145a139c5770b96) (w 0xb4413b82cd1796 0x177456c89d10f86 0x186453a85530a86 0x1d3c04187a504e6)) (q (w 0xec03d85cb08aa 0x318432585c308da 0x191c5d985a50aee 0xcc4662804f0712) (w 0x9ce33482a70ff6 0xfa62a985dd0e7d 0x27f466b874f0a9e 0xb2c16685c704be))) (q (q (w 0xe245d985a50076 0x16d2166c5d5009e 0x36ec17187710dfa 0xb3416882fb192a) (w 0x1f7c02783890ff6 0x17545d986690076 0x123428782ce859b 0xfa45b942cf88aa)) (q (w 0x320c165881b0b8e 0x20c3d282cd05ee 0x9cc2ea82cf0e9e 0x192c3238bb30b4a) (w 0xec027838900f6 0xa9c3fd8331198a 0x2dcc0cc42738cd2 0x2a7426941998a9e)))) (q (q (q (w 0x7f46e784550c42 0x9cc165c07b0cd2 0x2fac4aa4273854e 0xb3603d88250e6e) (w 0x145c2e385490b51 0x2c841f9841509da 0x17b434685ea8663 0x16944ec88e50ece)) (q (w 0x28cc45188a51a4e 0x202c589880e87d3 0x17641f480931012 0x385c505807b0baa) (w 0xdc015892d03fa 0x329c28b807907fa 0x13f419883150aba 0x192c229844b00f6))) (w 0x191c2698c5f0c7a 0x11541398b21059a 0x2b854e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510953098417537408394612439253021),(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,7084207329024163233825),(11,58035339139938382456430656),(13,14362787926),(14,118210385412143),(15,14430060714),(16,277330306792439746886575341625),(17,16174940336),(21,544758907212840775823146246159),(24,68311761801783068609339406),(29,12483534963),(33,86748065148955690476503062),(35,2398324453952106733582),(39,2039994),(40,105562713768000),(41,963870386419859479),(43,100067303481398),(47,132505983500321),(49,130306222284947),(50,8523238029752802369582),(52,1116995523670302840),(53,13893181582),(54,16616688715103144019930474951534026758),(55,16712081486),(57,1695927),(58,72845344589573134576918664),(59,13893181455),(63,15168299147),(75,74961887160650264221007992),(76,1049437680969285774),(83,1035927981598695563),(93,87971601817735),(94,126456119214201),(95,7896138809285666750528),(96,132506319282351),(97,132505379938449),(98,127007485976711),(99,4464630027627306311705),(100,12214255649),(102,1581239),(105,1040434330005020807),(106,7747992842361058353166),(107,932350687727312960),(109,16174653554),(112,132506654728361),(113,5829828732011913723937),(115,708186330525489717430808944659),(116,56826809229922695329688857869463666694),(118,4464472389545183354897),(119,1040445325121503367),(120,465561775529117575319551556915063255744546),(122,102816082485383),(123,132503567720617),(124,846820506821127387566534443087),(127,9187428918740993122419),(129,98416425255046),(133,105563586428961),(134,3189124992620875076991142087282901425968005126),(136,12618117938602933084182),(137,55315034689386229911437448),(141,15839174749),(147,11437373171306787553299),(148,8296213649545309759541139105619982),(151,1117024664419754118),(153,7859263322892843270280),(156,67),(160,118210050777247),(168,8855378521515850072206),(169,963870386017198219),(170,14161666199),(174,1585329197147611168),(175,1892466),(176,4381525416582241217224683948228744),(177,7748326109286393708558),(179,113809252499590),(180,1342132616232787978),(182,123615100178952994481725446),(187,163425615864559321056148537350),(192,7084391984306607669281),(194,11437526309087280939033),(197,1017916332405285031),(199,58337533773418633933037626),(204,8117477221822117413002),(205,70427898747188300177637512),(206,64382937684281920947544178),(207,932344090925940851),(208,5821299172063615601834711247462426),(210,102816082632846),(211,463043376060961994285355622414),(213,130568453148416927244681254),(214,26297162157928485549760526),(215,1117010367815245913),(216,12282019961),(217,1974445),(225,118208037339250),(227,1080977173152145472),(228,5030607081881863684452776625258518),(229,136128400808591635024805313067254051725327),(236,83567246057496),(237,56221765740376878754291735),(240,2914878327861612371993),(242,1292589724481404966),(246,118211392954503),(249,105563317993505),(252,12618117929805699014681),(254,1425454),(258,1085481872291905680),(261,1117024663345430617),(263,91277921235013572783104045),(265,80273610948643),(268,247723820377620494),(270,91819019944070),(271,94018043199622),(272,837756952268292154),(273,124804368777350),(274,2271889873847502041422045460684834),(275,122105197422654854925770786),(276,92918531571846),(277,105563317084184),(278,8117540287061850931334),(281,837756402310529057),(282,111060473430150),(283,13892796558),(284,23757471843),(286,86743637538542289527496718),(287,11437526317883373985814),(290,824246153520562329),(291,86871888109601),(292,1761394),(293,7600882813315129942119),(295,14228750536),(296,34155991723241357808361504),(298,299616250293804026918689431584),(299,100617059360889),(301,1035927981531660455),(302,13892771987),(303,1035927981128999046),(304,1035927981531652230),(305,123323051700608133906350132),(306,1080966170586767418),(307,932325396946477086),(308,39881505337842623694847602782835703855),(309,960738189015586725192555298833),(310,118207700803608),(312,1080966727188471920),(313,7932937703698432155663),(314,716156462586454049),(315,119311441690777),(316,1810632),(317,3394592766715301912601),(318,1121515068297052238),(319,62266800964111097982738447),(320,2292159898610926715681485860773922),(323,14362820694),(324,1085497266796888209),(325,1342104577746755594),(326,8486344547104082747565),(329,2398328948755641090070),(333,2039922),(337,1116998271174115361),(339,968361341126336527),(340,826974172819597133426425659462),(342,124258371403944),(344,515044717463179285298995609736),(345,1116998270368808993),(346,194068164837408),(347,130302598029450),(350,8855473085561743728755),(355,62265066808017147323080719),(357,7932937716893913866255),(358,7600770207383070752783),(359,14430101646),(361,103366957998188231465033759),(362,134155183939738),(364,115462278439071),(369,9150449853955188408377),(370,8855364976076176875535),(371,824246703410593939),(372,1116979579207753758),(373,864793393505976353),(376,9150512881256066441231),(384,72844274592827019851391008),(385,8892118861434395500689),(390,100063209373750),(392,8855301948225745174700),(393,15168037003),(396,16376537181),(398,1085497268072161425),(399,4169450592853790425102),(401,11289920815357093109778),(404,102816485367922),(405,105562781106209),(407,136354273886236),(409,102816350888050),(410,1121528814205804689),(411,819754100241612915),(412,14430134386),(413,6899902034917157126259),(415,849263441162063704976221536281),(416,1116998272919207993),(417,7626485626920758319577906935300162),(418,1441218405574565920),(419,15237370936289686577183),(420,116560246309013),(421,15168413866),(423,534854175943384603354314457224),(425,842273196547858547),(426,8892393607402762928297),(428,9150404801458388541468),(429,87971601817615),(430,195614173281012359341489201174),(431,299616249518973204234143793174),(435,1085466478256726191),(436,842273747042099354),(437,3793263735438554786575352534868118),(448,16376537264),(449,9150548929847785488473),(450,8486434621845811880075),(451,13893156879),(452,136351925076083),(453,1499250),(454,13097638680886774136866),(455,64986847074673984699244608),(456,16712081601),(457,1121498023584948377),(459,846820507706706249576388157522),(460,1040445325859733618),(461,16624574865262352122691598),(462,11806208971939372072977),(463,36574249208859033652682777),(468,871584749912809560241613758496),(472,8855256894083166822423),(473,14362001441),(474,299614436425337644823962026018),(478,1117027411990839411),(490,716157013214765191),(495,911198830801042889556762157080),(498,968361341395017863),(499,129755996659867),(502,103366958025213128301256783),(503,8892375584756909588652),(504,31133086873890275574669337),(506,31133086873890274567962641),(507,14362976371),(508,14430150810),(509,136905037021384),(511,391856603189739542),(514,111230326025547615587631152),(515,282270278373146871828672757766),(517,2454456314850465884070271716163606),(518,9150670557827942711495),(521,48362899551842422576168988),(523,8560329705973458714759),(524,16443531378),(525,34155954825249060334985233),(531,842271545871089778),(532,124808731189362),(533,8855365002462174257199),(534,102262702489689),(537,15235440754),(539,106394622747093496196890656),(542,255041945144283810672975011862),(544,60149335686491133622616095),(545,16175014092),(550,181424519471114),(551,1035945575999725773),(552,113813211979918),(556,124258706907275),(558,1080950779504238625),(560,87421711753358),(561,1950120765420929071),(562,102816284008602),(563,15235178610),(564,8486213898727913283599),(565,4169450606598625550368),(566,1679475),(567,105563586494497),(568,1067469673812541582),(569,435806883542358030672054009992),(570,932341339932188702),(576,134705409843314),(577,1085495067438227601),(579,7453178208505624264726),(585,13245271208861257801798),(589,68623768606604394095995101051993210914),(593,132505379938511),(594,116562259992721),(595,16174948559),(598,14295916658),(600,299615645461887276137289482254),(602,131955422773392),(603,117112015798416),(604,968380033428308121),(606,58034933307062961994530849),(607,18943588246027971313571336192929300503),(608,963886882650996851),(609,105563720744993),(610,1950120765420855328),(612,14161174642),(614,1117019165787865203),(616,118211057238130),(617,15436898419),(618,38219483505848382429570116017480400910),(623,14832836817),(624,36574175471421784959868953),(625,136905037152370),(626,87421711753366),(627,12618536818997675352089),(628,16443392154),(630,1117022464725647475),(631,121506236358689),(632,15839436914),(633,55616823422433217888854151),(634,129757540212911),(635,837755300315668511),(636,14832697501),(637,99516406693921),(639,6899870498173819601010),(648,14832713898),(652,136903761952921),(659,111063224967282),(662,120956816351346),(664,98968060395688),(665,112163609067634),(666,14094516424),(667,4317051569790614134802),(668,7084252366119948566561),(670,1292558934397468686),(671,837732206746263575),(672,127007150391410),(674,9002812842722513281138),(684,136355616759923),(686,14094499994),(688,810744701695393960),(689,837755302262030369),(690,102265185525790),(695,299615645461909798531929210897),(697,8855473096552094556231),(698,871562683991335565720228724766),(699,1859799),(700,120960709116018),(704,842273747646120104),(705,9150670557827942711496),(706,98967590625448),(707,1540278906014588953),(713,7121253952754260508705),(714,4169360520860974448654),(715,16442933362),(716,100067571810419),(717,1017928977057439891),(718,1761339),(719,1085463728806281351),(720,9150269686871960772624),(723,1585333595127021600),(724,6899902032168378056819),(725,932341340871843987),(726,14206428078128464511811598),(727,13872496542763753201720),(728,1017928976453288050),(729,911198831170329078187952701488),(731,1121528814205796521),(732,963881381267652723),(734,102816149790875),(735,62266321312731443424788495),(736,134152969150578),(737,102266796138550),(738,950359589014364275),(747,4021809089018348453932),(749,16175087821),(750,86871888519201),(752,36572035410387666330664985),(753,7121231430358211436574),(754,1035933477881298977),(756,120960642031731),(761,8486322015906839584791),(763,475417035532276995045563179055),(767,136355616858227),(769,132505044263057),(772,93696068076206599713513494),(777,63173901247262591288475791),(778,11142342363015744405542),(779,56523997375461360420307059),(780,810744151738220686),(781,112163609108627),(782,98967926169768),(783,869296444452053127),(784,124258706997422),(788,1085494515534741673),(789,14564319436),(790,16174940329),(791,13577312604387119996975),(793,1022573837773095336522956595222),(794,1292599619683541024),(796,115462614106254),(809,11142743207571903340558),(816,1585333595462623264),(817,113810192195723),(823,1585388572990169120),(827,14351864145614343323654),(828,8486466158039661658246),(829,105565666918433),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,123617129618052973334986786),(835,31435871731116696058249230),(836,4169450592853186437152),(837,3514655),(839,166580374143008),(844,114363102126219),(846,34154552728566677006180377),(847,14508844000472858901004305),(848,3514649),(849,3547417),(852,3547421),(853,3383583),(858,3547423),(859,14794739135668052885538),(860,96768164479022),(861,26576044090),(862,26844479546),(863,4169256920475211399182),(864,12618036865563303231567),(865,824258249289285766),(867,3186987),(872,3481903),(874,34155991687194967395319822),(875,3186995),(878,4464634533977860276256),(882,213864340357195),(884,3547447),(886,108202661326189092844003375),(887,13872496542762075086873),(894,3547457),(896,102816283877515),(898,14647165200672710262850),(900,14942313105852063088706),(901,13872496542763753201751),(910,3481935),(911,3514703),(915,3383639),(916,3449175),(918,3514711),(920,463043376061025054576750100511),(921,34154552692529633180205070),(922,12323911273100780077126),(923,711649014735487006),(927,4169450606598893985824),(928,3252579),(931,1035908187906162790),(935,113262180851790),(937,1400676665629884454),(940,34156139261164601313984526),(941,279794095989347741577211330592),(943,1080969473349263407),(946,1080944184179867760),(949,16376537308),(954,842269348726972551),(957,1116972981198831736),(960,98417969029258),(963,15237537589268316872726),(964,299616552525258930575983132742),(966,238048629882912),(967,1445717610041311280),(970,72845750544066088493457553),(971,15235244200),(982,544724750335511681091605094414),(983,9150512907648506642489),(991,4169450597799847788561),(1005,824246703410585742),(1011,13557522589),(1018,1589806406348177440),(1019,1121528809910419486),(1035,450658537199416747288189943862),(1037,837749804301860922),(1039,864771402066083904),(1042,927821796849270862),(1043,65289410679054060817121415),(1047,299615645461891771489036132384),(1049,596758433233301074223644999712),(1062,4464634540574997348384),(1063,6288141257870824840332470433357874),(1070,842273747377578119),(1080,1117010367815032890),(1082,100616522227758),(1110,121508921065505),(1116,41210936217137444710276021427191939102),(1132,14094147738),(1133,7084391984856363483169),(1135,113813011112078),(1138,3383655),(1139,2629919),(1140,945861485468532769),(1142,1117019161626460249),(1143,8486186887577791701081),(1144,2398292928205697630240),(1145,106394622792125097779626016),(1147,5903674262249538740366),(1148,2941215),(1149,19647110820264355939172366),(1150,3449209),(1151,31133086873890827477975062),(1152,1540347076943732806),(1153,824246153520504977),(1154,3383599),(1157,4464634531778367258656),(1158,87421711753363),(1160,2892063),(1162,87421241942158),(1164,36573843430029008950460454),(1165,1080990364070625361),(1166,1080950781651853342),(1168,102816283967647),(1170,3088695),(1171,14765670607),(1174,102816082608270),(1175,11142297321521979711530),(1177,3023151),(1178,11806425149669892284448),(1179,131955220938833),(1181,932333094467477639),(1182,1585329197147168785),(1183,124523824041323385426673696),(1185,968374535870169230),(1188,129754184671371),(1191,16175136976),(1192,16175087818),(1193,2398292919958622093326),(1194,95662813470735),(1195,968361891486441614),(1198,34155069322960886986620942),(1200,7084369466306188484638),(1202,3514721),(1204,96218878451854),(1206,2744623),(1207,3449143),(1208,157786093256736),(1209,86322065752122),(1210,6862904954082770862138),(1211,1040449725315760209),(1212,995343900522971168),(1213,34154552733070276633559054),(1214,3383607),(1215,1022428728394137754),(1216,11843201539279130247199),(1217,19647073926779507122053142),(1218,2810167),(1219,195611453197918226425913270294),(1221,2810143),(1222,26599578080272879938953242),(1223,4381475898980263973644066373107848),(1225,106115020226720),(1227,819735405792378934),(1229,3547439),(1230,31131869222130632009891854),(1234,1117010367546597430),(1237,102815008735374),(1238,14315123807345938333762),(1240,720663362091032723),(1241,7084261373319203307553),(1245,129755929600175),(1248,2398292928205429145614),(1249,118208238706835),(1250,9150301218122102784120),(1251,3383631),(1255,2744607),(1259,7637740263871517638790),(1260,13208413754460270542886),(1261,19647110820264355939139598),(1262,4169432583401338306577),(1264,3210026233041166532633),(1265,9150670557827942449320),(1266,96768768483467),(1267,8486340030308973068315),(1268,3481969),(1269,869290946491195534),(1273,16175087789),(1274,968376734893449369),(1275,7084382987553988771984),(1276,1035929631336022183),(1278,968387732895285383),(1284,2028404386284037923462673126735878),(1285,927828394320977935),(1286,7600878300365559554063),(1288,1693419988129865753),(1289,16710942806),(1295,2398292928205697581070),(1298,4464580488031405129753),(1300,1116976274834137143),(1302,8486322025807343886504),(1303,120960373448863),(1306,16175087823),(1308,13208332681418425950255),(1310,932333094467453063),(1311,7852630109),(1312,15167873163),(1315,13893157006),(1316,8892393606303452627088),(1319,13872496541113814548536),(1320,16175087786),(1321,8855432564711244300430),(1323,927828394523099279),(1324,16710811702),(1327,2040035),(1328,1859767),(1331,118211057508499),(1333,2398328961401299927062),(1334,9150449851754554531870),(1336,120960373448851),(1338,15839494325),(1339,11745468558),(1343,102815478431790),(1344,1445681871819456526),(1345,9150666030035837517881),(1346,5030631862445306798845111413702688),(1348,1085497268072218825),(1350,5030631862445675805811126671048840),(1351,720663361620656174),(1352,14094557338),(1353,131953879081072),(1354,10551893420373096783894),(1357,3449191),(1358,1040449725315760270),(1359,936862535503962271),(1361,102816485294234),(1363,31435871654542306642878486),(1365,14094393483),(1366,932356186829086879),(1369,1017924576259162246),(1370,614090803521047510010643480606),(1372,83572547919905),(1374,87971601817742),(1375,1679514),(1376,13960339654),(1377,1585317652208025625),(1378,963870383466553398),(1379,26599578134303431016529942),(1380,5030631862445306618660444455690272),(1381,14094540954),(1382,8855364983772758269967),(1383,16926990841650492131688462),(1388,36574175471417386913234969),(1389,3247018814125625311254),(1391,157785824821280),(1393,824254950418817166),(1394,10551803340134145040406),(1396,10588822942266880737311),(1397,15168299213),(1398,968361341327909006),(1400,132506319274158),(1403,16926990841650492131721238),(1404,3246987262537337356310),(1405,1657386792527921231),(1406,1585333594590093344),(1409,819754099772031030),(1410,6774572421017909044438524787998786),(1411,36574175493948582075686982),(1412,114363102478471),(1413,4169450606598894059600),(1414,1049444827861950624),(1416,4169450606598021529670),(1419,8486466158589753508040),(1421,10551929453568162258970),(1422,299615645461855750389538013198),(1423,13208413754460270772294),(1424,120960708993171),(1426,87971601760395),(1427,3394597274163891191830),(1430,136355885244596),(1432,864778550032515136),(1434,11437373169657520209951),(1436,1040428282691068039),(1437,4464580488581832179744),(1438,132500950171782),(1439,12322934004626561294410),(1443,72542633564368903964164240),(1444,792729753094414482),(1447,188570606698528),(1448,1851597),(1449,968361891486376071),(1450,120959836577951),(1451,87421443268750),(1452,8486322025257252274310),(1454,1657421977235554384),(1455,909829390988296291),(1460,14764630091),(1461,896312544523829383),(1462,62870636662092568835793031),(1463,34155991687204313848217632),(1465,14765605011),(1466,414379548592177181),(1470,1950076232918056982),(1475,1085463728604979342),(1476,10551929453568162258958),(1478,132506990485703),(1481,869291496448450713),(1482,1504253408134668358),(1487,3246987288378746339342),(1489,4464526444836547911712),(1490,1020120928945452853645846184016),(1491,106114214731921),(1492,10551893420373029634070),(1495,14765252747),(1496,14765482123),(1497,126456320385126),(1498,85772108693537),(1499,136355616858326),(1501,100061531258905),(1504,13577821562824274280528),(1511,896316391606640786),(1513,15532703509397612847191),(1515,1040428282691272873),(1516,86871888756769),(1518,1085481323207401670),(1520,1950152650117210126),(1521,941365585442832528),(1522,118208171499662),(1524,12322888959833657434129),(1525,788210208669253766),(1527,1441187618107924497),(1529,87971601719435),(1530,15168299178),(1531,8855274904080005603375),(1532,13557383277),(1534,11031603344631304355874),(1535,75263602025642968384438417),(1538,116009148244110),(1539,13557293213),(1540,13556883499),(1546,869290946692645017),(1551,105563720646689),(1552,7600896314770914394139),(1554,26296202859679909463449614),(1555,1504264403250921486),(1556,827016490278240978391219650574),(1558,34155991790799201449361446),(1559,7600923336362504347663),(1560,1085468127255675049),(1565,837768498281513018),(1566,788217906391597191),(1567,788217906391621767),(1568,87971601784979),(1570,810742502202261534),(1571,864790096045736000),(1573,972895730300797075),(1574,1585388572453232672),(1575,105565397917760),(1579,87421443252359),(1582,1117025214175502509),(1583,15168135341),(1584,15168037037),(1585,4169360520860639027232),(1586,837755296490463257),(1587,4464621029224211488785),(1589,16175136944),(1593,510083890325488161882828259462),(1595,55617118610871343442477204),(1596,124258371461295),(1602,6457072074813548388382),(1604,788223404620783751),(1605,96768768532615),(1607,14765236363),(1609,1585329197416046624),(1612,8892141388778314014750),(1615,15839084683),(1616,16175038645),(1618,132506654679185),(1619,120960373448861),(1620,255041945181199821217651351566),(1621,13960339598),(1623,6309079233575879180302),(1624,9150548930945954291766),(1625,74959009283906837427200087),(1626,136349643120727),(1629,132501956862095),(1630,91819892498566),(1631,136353804386393),(1634,131953878524016),(1636,127004197142558),(1639,1080977172481056822),(1643,837756402579759239),(1644,10335526995),(1647,108202698242195238399959087),(1649,8855279415932480438384),(1650,824246703410618515),(1652,12322934004626561294350),(1656,824246703410593945),(1660,1116991675178483832),(1661,1035945575932084363),(1664,124806650757288),(1669,1085463728873529489),(1670,34155548960842945191600160),(1674,8486466157489234174016),(1676,842269899086971035),(1677,8486430102296889712670),(1681,927840490828922958),(1683,8486430115490425069607),(1684,837768498281513075),(1685,810742502202146832),(1686,1035926881885814886),(1687,24181431311148993462222862),(1688,9150620988537844391975),(1689,15052993575241854238749),(1691,34155548960833047976206358),(1692,12322780866295170981919),(1693,100949106358957323512569887),(1697,1441214007527989280),(1700,193528878202912),(1702,23878056036510077672480790),(1703,2398328957001978265617),(1712,26296534905579585715617823),(1718,788217906391629969),(1719,326709291443578763060133405436107263696928),(1721,14765645971),(1725,13960339591),(1731,1504245711217238030),(1737,85771571175457),(1738,7600743172038122463310),(1739,132506654736553),(1741,13872496536164938293303),(1744,13208332681419566997542),(1745,5903674260600472608903),(1746,4868174493749455839422537333293168),(1747,9150512902143969075257),(1750,810742502202245148),(1752,1080962878159519856),(1753,927847086824210465),(1757,105565599457344),(1758,1017901487387525259),(1760,837755296490463263),(1761,932332544376094855),(1762,10551803340134145040398),(1763,886401642303803698614343491631),(1764,15235293352),(1765,132506386440369),(1766,1080981568514555993),(1767,7600896314764337471503),(1768,106394622638937284675223584),(1770,127007485706375),(1771,111611772813446),(1775,86871888822305),(1776,132506654875817),(1778,963872585039945786),(1781,1116994972370542650),(1782,5030428814283527379512238442545182),(1784,614090803521155593102628077624),(1785,8486367031562886520896),(1787,927827295346475041),(1788,1080949682677350433),(1789,1085491767493902508),(1793,157784281120800),(1794,34155401386880458299793430),(1795,124258371461259),(1796,13892698183),(1798,1855545175863590960),(1800,824246703410520199),(1802,4169432583401271197713),(1804,824252750724522122),(1805,927847086018904097),(1806,8892195431967533416464),(1807,5756068778414351368225),(1808,102264246001680),(1810,102264782872600),(1815,842273747645841542),(1819,105563720712225),(1820,1585329197415661585),(1821,3394556734618204373009),(1822,7084337941660231131169),(1823,837765199679455391),(1824,864793393237540897),(1827,842260551761551505),(1829,788217356233130129),(1830,16926990787607296603275286),(1831,58034896418086111723847830),(1832,16174882992),(1833,1080977170870444062),(1835,31133086873890827478319136),(1837,15168299155),(1838,864793394580627612),(1840,475421871420022898149662179361),(1841,96723215973969593341706272),(1842,9150620994039631102016),(1843,8892168412026620747834),(1847,1932106368723574816),(1848,8855473083357954695207),(1849,594269252609454745176567570470),(1852,1080949679992610849),(1854,1292595219824762912),(1855,96768432914478),(1856,1292580927314640918),(1858,8560262142083443318919),(1860,10551893412126692392977),(1863,3894658446553275118810354003574920),(1864,12322785372643577421855),(1873,26297162157915291007500302),(1874,1085462078800461854),(1879,93469629595694),(1880,1508731716511252494),(1881,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c13783b71d1d 0xeec005426f8072 0x7f4505826f007e 0xeec30c403f80f6) (w 0x329c03c803f034a 0xac13b850b0a12 0xa9c03d8b21059a 0x317c325845508a6)) (q (w 0xae139864709a6 0xcec0fe826f1415 0x83218ac07b0012 0x1ec50582b1076e) (w 0x24b40d2825e8663 0xcc419dc1fd04bf 0x9dc26f8445062a 0x1154153807b0a2e))) (q (q (w 0x150c13c85470c96 0x317c015855f00f2 0x114c139864709a6 0xfa62348d26862b) (w 0xebc14288f10486 0xc4400e81650692 0xac406e820905a2 0x7f45058a0d0662)) (q (w 0x10d421c894f04be 0xc5428584150876 0x9e42ad85dd00f2 0x317c01585470abe) (w 0x1ec32384d30c96 0x11542298273054e 0x2b2404988b88057 0x31e412c84d281bb)))) (q (q (q (w 0xfa12fc92d17d6 0x9ba01fc64b04ee 0x145c263811702ca 0x8c41e082b7007e) (w 0x317c32589f904b6 0x282c2698b510b96 0x97c0fe82a713fa 0x1ec139802b14ce)) (q (w 0xa63238029006e 0xfe28784150a69 0x10412784c70a69 0x134c5a8803f0072) (w 0x27f450580290c8e 0x299c12f81fd054e 0x8d403d82730056 0xa6139802b14ce))) (q (q (w 0x2552015ca670469 0x1cdc10e8825125a 0x24c174403f80f6 0x14543ca8ac901ba) (w 0x1614323863d0a1a 0x9e41db83bb185e 0x317c1a580419416 0x7f42bb8b21026a)) (q (w 0x2c84232855f0bba 0x114c22a803f032a 0xae01481030056 0x5340a281930c2d) (w 0xe7a015c0290056 0x38942a9814d8a5e 0x4d42a685c30ff6 0x133c0808147028a))))) (q (q (q (q (w 0x19a402783891036 0xae014802b0203 0xd0406e8e4d05d1 0x7241218a0d185e) (w 0x46450686470c7a 0x291c6ef816b029e 0x3d40fe807b006a 0xac09f81890296)) (q (w 0x2a06ec48f0052 0x36406e8ca10616 0x7f450583b7041a 0x1ec01a8a4701ea) (w 0xa40a58027027e 0xefc0c480790056 0x3d40fe81890662 0x4fc03d8035148e))) (q (q (w 0xac014814b004e 0x177c22985ce80f3 0x1e42a3801e81b3 0x153203cc3ad01b2) (w 0x36601480790a26 0x242d482910081 0xd4523813f029e 0x2afc07a81fd00f6)) (q (w 0x3642af85dd00f2 0x106014802b0296 0x5b434183210bc1 0x34cc0a640798272) (w 0x93c21280790272 0x1f7c1fc8abf0112 0x170c3fd8e250e9e 0x2064439803b19ae)))) (q (q (q (w 0x291c020804f0712 0x53c0a58035027e 0x19a4014802b002a 0xa5c00f402980f6) (w 0x7e014845b0596 0x170c1bd8deb06bd 0x464712855309de 0xa9c09d8baf1286)) (q (w 0x13c1c4801f0322 0x7e014807b0cd2 0x7c14c85111761 0x186200fc02908b6) (w 0xa540d28a771546 0xae54083dc8053 0xb7c738868f0585 0x191c1db801d0056))) (q (q (w 0x1154268402b8c96 0x1e61178a2c8083 0x3660fb87f51c71 0x34004890318e5) (w 0x19da06ec14302f2 0x3d609c80910116 0x2e7a09ac1fb11ed 0x30fc110413f8896)) (q (w 0x4642434147831e 0x86c6d0882c829f 0x5ac0144165842a 0x5b65c48b1b00f6) (w 0x13f41d88dcd090d 0x25bc323884e82f3 0x69608e835c831f 0x7263f681df1015)))))) (q (q (q (q (q (w 0x2a4a106c1951989 0x23c074421d832a 0x249c45285730112 0x1ca439c88cf0cde) (w 0x2c6c35786ab009e 0x39412488b1025a 0x654083816b1062 0x874432818d1016)) (q (w 0x2292044c139041a 0x19bc493808f8222 0x92445840e9825a 0x1ce402788cf01d2) (w 0x6f435786ab0e52 0x654083816b0112 0x2194463818d1016 0x6340e4820d043a))) (q (q (w 0x654662815f0306 0x3a61688a1e8113 0x41e264808911b1 0x1fb40e4863515c9) (w 0x2242a68553020e 0x4b446788790992 0x41e12488b11016 0x161c03d8b570fa1)) (q (w 0x2a440af85731852 0x22426485510896 0x1c9c4e382491162 0x15342a986610e72) (w 0x233c45884c90112 0x13c4328249020e 0x310446c8df88307 0x75c08384c90112)))) (q (q (q (w 0x219402783570306 0x25fc2d841078716 0x15440838009084e 0x41e00680890992) (w 0x41a0c1c9250cb5 0x73c22e420d998a 0x67c083421d83ae 0x8be044820d064e)) (q (w 0x166c0c786f70689 0x191c2698865043a 0x22431e88cf020e 0x63c1db888a831f) (w 0xcb40048103062e 0x63e1068109001a 0x2e8c2e68a5f119d 0x8762a982950ce6))) (q (q (w 0x1f44467851917fd 0xefc6d889e11746 0x154c565831710ca 0x23643f6888b03e2) (w 0x8740fe8e3b0f66 0xedc3f6888b03e2 0x22940c788b111b2 0x154c432844b045e)) (q (w 0x29c419683270aa2 0x3f40818109041a 0x3f6044800d0012 0x11243e8848f04f5) (w 0xb4414186650726 0x15cc1308e7111e2 0x18ec2dd88650846 0xa1445881fd0c7e))))) (q (q (q (q (w 0x2e8c0d88864831f 0x1340c788cf0363 0xebc1dd82911b62 0x222c2ae80091162) (w 0x29c42a98e3b0f66 0x1544225846503fa 0x1360448a91114a 0x2a0c1d782850055)) (q (w 0x134325801f0c7a 0x11940fe8107076e 0x5e2015c08901fa 0x6c446780ff0c7e) (w 0x41c00482d50a86 0x132c12784cf1162 0xb52026c089157e 0xa446d8804d0aa6))) (q (q (w 0x222c07e83af0776 0xae044802b076e 0xedc1e08e791115 0x35cc338802b8056) (w 0x8dc2208ac0809b 0x41c0268cc482f3 0x224274802a809b 0x219432488c6831f)) (q (w 0x1f4408f81e1087a 0x153c127844b01fe 0x11940fe88b107ee 0x39c47588c28823f) (w 0x18fc03d82850896 0x30144908b550c76 0x19c426788b1009a 0x63c265802b077a)))) (q (q (q (w 0xeec044846503fa 0x72408f41b1820e 0x222c6d881b11016 0xefc1dd8671077a) (w 0x22401583c1076e 0x133c02688a5020e 0xae07e818f0996 0x15342f484cb049d)) (q (w 0xac662408989f2 0x7ec6b640fd820e 0x47e1218184820f 0x63e1a288e71711) (w 0x1a02002c1390009 0x4e434141b18272 0x78609c87048393 0x26b20f8c1390e11))) (q (q (w 0x4e433b41fb8272 0x87609c8b04841b 0x1b2117c1390685 0x4e4078406d8272) (w 0x8d609c8a0881e3 0x34ca12fc1390bad 0x4e40bb426f8272 0x9ce09c840682ef)) (q (w 0x12fa094c1390251 0x4e4140427b8272 0x68609c81a08503 0x2010c1390041) (w 0x4e408640018272 0x72e09c81ca821b 0x1d9209cc1390935 0x2ac3b242a781fa))))))) (q (q (q (q (q (q (w 0xac60668c4e8157 0x602010c57b0041 0x14841f8418191b6 0x4b47408b1a856f) (w 0xb561e58bd88597 0x134432384d300fd 0x10cc03f42e988ae 0xba400685b90aa2)) (q (w 0x123c4b842e988ae 0x15e20bcc1791712 0x33ec26984710ab6 0x19c22b807f0b9e) (w 0x13da03fc2e900c2 0x61e1748187032e 0x1592188c15f00fd 0x6440cb8311030e))) (q (q (w 0x12ec29a418785d2 0x65c0c88564862b 0x1fc033854105d2 0x14d2033c45705d2) (w 0xc541654317895a 0x12341fe88df02d6 0x2a7400d8067030e 0xba4030845700e6)) (q (w 0x65c18885c300fe 0x2aca033c07305d2 0x19c11180671ae6 0xce42a6407f96e6) (w 0xddc304865a830f 0xc465ee8b1685d3 0x15a218ac09d170d 0x1c9c4b2850319b2)))) (q (q (q (w 0x432190c6f30df6 0x56c07385050032 0x1b9c350868b0e5a 0x1f2200cc11d166a) (w 0x1fa073c8a906f6 0x34aa086cd7b08aa 0x56e1e183c7182a 0x4d2196c1311c95)) (q (w 0x27473041318262 0x2db403889b2813b 0x130c71b81d701be 0xab2038cc1f013a) (w 0x66c635409d9a02 0x1d408a80df8886 0x38dc60f80490986 0x1c208ac2f903ae))) (q (q (w 0x37a038cc1f0186 0x1d408a8071021e 0x307c71b84c30092 0x352024c1d705f2) (w 0x147c56f4071892e 0x1f442b981f880eb 0x43e14b8c9e81bf 0x4561bd811d15ed)) (q (w 0x1fea09acca11605 0xf2c6ef419b9b82 0x2d4c4e18412852f 0x75c14b83cb176a) (w 0x3112136c26d03d6 0x134a14bcdad03be 0xa5a156cdfb1bc2 0xf2c13683c9174e))))) (q (q (q (q (w 0x3c0714331878a 0xcc416a400f8016 0x2e4c1ca8c7681c7 0x59a07dc0fb0022) (w 0x12e44ab80611276 0x2c1e584f28663 0x3ec19880b90c3e 0x12e44ab80610276)) (q (w 0x38c1e283c90663 0x34a219cc1d704da 0xce40a083c9182a 0x9b407183c50492) (w 0x167440d433983ae 0x2d4c1db83c901f6 0x18409d83c50672 0x38c25c81d712ae))) (q (q (w 0x1394085406184da 0x38e0a5809b00c2 0x3ee44481f70f61 0x52c0eb80e303a5) (w 0x75c5a981f281c7 0x19ec071c0e300c2 0x130c124803b00c2 0x1222071c06101c6)) (q (w 0x342c0fe426d894a 0x1f7c0ee87fa8673 0xd0e17f81fc83bb 0x92401d866905d5) (w 0x7746dd434980c2 0x19ea0eec03b0cd2 0x73a1a5c34900c2 0x75c237813b0302)))) (q (q (q (w 0xd241a580e300c2 0x7cc0fa838e81c7 0xd2c07189f50456 0x1860eb80610692) (w 0x38e059815503a5 0x1ce209dc2f303f9 0xd2656186dd0f0e 0x6408a81cb159d)) (q (w 0x21cc063814d06f6 0x1d3c2e185651032 0x123c41940198cd2 0x45613d8ada818f) (w 0x5b20a6c16d03f9 0x5b60fe83d911ce 0x140a014c02903f9 0x23f44b7872905d2))) (q (q (w 0x92e12581fc8397 0xba606682ef00f1 0x31121a5cc7903f9 0xbcc146435d9942) (w 0x264c1e48560851b 0x3e008800e85e7 0xbce60a82fb05e5 0x216a1afc2ff0511)) (q (w 0x22a20edc12d03b6 0x3a221c7cc930cc2 0x2e2203ac49900ea 0x7243a6439395d2) (w 0x92414341c98472 0x216a1dec12d073f 0xfae44088a9068a 0x24fa106c20d04d5)))))) (q (q (q (q (q (w 0x21c2135c2ed0942 0x2c405543f18c8e 0xfe60fc87c48157 0x93c1c084eb0ab9) (w 0x13b2203c5591ca2 0x126425b856b0aa6 0x17643a78e21040a 0x105613c8ca08827)) (q (w 0x30ec4b28d491941 0xd1407081b30df6 0x1bec4b2841281c3 0x1e9424c834501c2) (w 0x1924437887d10aa 0x365c61d40e18cd2 0xc7413c8ca11cce 0x384209c5d90366))) (q (q (w 0x25942d340e18cd2 0x624b86fb0002 0xec3ef841f868a 0x21f4439864910aa) (w 0x19a4070887910de 0x112c3908c2681c3 0x373c16f80310f1a 0x57a211c497036a)) (q (w 0x109603980e181c2 0x10be25382790219 0x9e221ac12d0395 0x157c3ee8dc500ee) (w 0x1cec35a843510aa 0xa1c28f86610e86 0x66221ac5530c8e 0x11540da84350076)))) (q (q (q (w 0x384212838900ce 0x3860af8dbb02be 0x38607081b503b9 0x104620884a90909) (w 0x233a070c0e102bd 0x2bea1c7c661071e 0x20c2212c57b0afa 0x2e7a10ac2150c2a)) (q (w 0x1e9443880830932 0x2f412b83150c96 0x19a4437887d10aa 0x176457885cb0896) (w 0xf4218ac0e109a6 0x30c2a38cd7045a 0x176401184071492 0x20c6c3422d8bfe))) (q (q (w 0xec11682ff0f4a 0x21f41a286f3138e 0x6cc5a881b510de 0x112c578810f062a) (w 0x38426985d90b96 0x134c51a40838cd2 0x153a041c08301c2 0x8b60b58171065e)) (q (w 0x134c15e842303f9 0x215215ec87910de 0x1f7c00082bd068a 0x21cc1c4886f0076) (w 0xaf6070808310f2 0x1e9406cc2ed01b1 0x154c2ad8471014a 0xec039819905c6))))) (q (q (q (q (w 0x188403384550b96 0x6d42698879057a 0x2402041c0e10106 0x14d41fe82870416) (w 0x1d940358a4713fa 0x1154033804d0156 0x36ec3348082809b 0x2ae17c8c468107)) (q (w 0x2b6a15ec0830715 0x147c24b85950372 0x147c19083448373 0x2154143887d025a) (w 0x5ac0418249057a 0x2afc7288532862b 0x1dac2408af0865f 0x1fb420181b887a3))) (q (q (w 0x108e0da89e71842 0xd643ee83bd14d5 0xbfc2df895286b3 0xf440ed82d105f2) (w 0xf3c1438455065e 0x23641e6854f030e 0x2cfa21ac1b50abe 0x100c283872b0e3a)) (q (w 0x21a422a812d1152 0x10e622588cb119e 0xd1421dcccf0b4d 0x1cbc39386fd0e72) (w 0x10e422a851f072e 0x153c0c384bb050e 0xd642af88d9086a 0xc540b883a5057a)))) (q (q (q (w 0x20c07081b502d6 0x12841768b6e830f 0x1f603e820c862b 0x3972106c5d90819) (w 0x176417f89e30602 0xf442a542ff8366 0x8c144827917c6 0xc062ec84f11ca2)) (q (w 0x154c2af81a10fe1 0x92414387ad0343 0x230c0418187037a 0x21a407088cb1072) (w 0xd7c0fe4359857a 0xd6404982f1081b 0x11dc04185d909e2 0x76c088886285e3))) (q (q (w 0x1abc3948477068a 0x1aac3798249050e 0xe7a1acc0e10106 0x6ec23b808303b6) (w 0xaf40c382f106b2 0x129c1068ac085e3 0x32aa1acc0e107d6 0x92414381db094e)) (q (w 0x6ec0de807b07d7 0xbc41ac86f30d56 0xbc615e81870106 0xe3c1ff84970551) (w 0x100c165898d09ae 0x230c46588cf10d2 0x11dc17882bd01c2 0x1aac39c86b10e3a)))))))) (q (q (q (q (q (q (q (w 0x231a1acc1870376 0x10d628f811102ba 0x1aac394873906b2 0xa1c0ed81bb0d5e) (w 0x61c07084770492 0xd661788083057a 0x68641c88c30341 0x7f40588e091d45)) (q (w 0x12ec22a807f0e66 0x1ec7044439924e 0x12ec21c8507087b 0x1ca40d08439924e) (w 0xa1c0968b1b0d5e 0x233c43488a90492 0x1ebc0ed82928343 0x19bc21c443f8106))) (q (q (w 0x1ce4357872910ca 0xa4a21cc1bb0d56 0x432149c43906ee 0x19842d38553091e) (w 0x1e8c0ce84a4821b 0x1ec03e8cab0cf2 0x1d0c37e86b5037a 0x49442f8815021a)) (q (w 0x1154149812b025a 0x6841248287087e 0xaf40c380e106b2 0x1f617881b50106) (w 0x10bc2538b8d0621 0x4ae22a82490bb2 0x8dc26480b10ef5 0x121a0c3c0671522)))) (q (q (q (w 0x2aa0d0c1bb02d6 0x23642af83d1079e 0x5c43f083cd065e 0xe7a055c86b02d6) (w 0x6ec35787290222 0x223c05582bd07d6 0x20c02880e11112 0x6e2055c07d1102)) (q (w 0x70c44082871a2a 0x21ac0b581710fc2 0x70e04182488373 0x9ee28f827b15f1) (w 0x6e413d81c3050d 0x2204055888b038e 0x2224447881d0106 0x19e2055c07d01c2))) (q (q (w 0x14422a819d0492 0x12ec16588568373 0x35cc4938287017e 0x128c2528a530af2) (w 0x32ac0b583fd0372 0x19c22a8237148e 0x20c0558051036a 0x2d7a03ec0e100fa)) (q (w 0x12241fe8b1f014a 0x13c40614083890a 0x1f2055c5d90c5a 0x2ac62340bf83d2) (w 0x2f4a0e1c3cf079a 0x147c3b387690272 0x1e2425d88e883d3 0xecc33a86230352))))) (q (q (q (q (w 0x175425e855f00c2 0x7a42d985eb05a2 0x70c44581c70b4a 0x14b4647881f007a) (w 0x34540ee80510abe 0x2224261881d1102 0x6d460f8e3701c2 0xecc05f888f0a3e)) (q (w 0x32aa0d4c07d00c2 0x77402881b9094a 0x3840da8c1f0352 0x21ba03ec0bf00fa) (w 0x14643e440bf84ca 0x11f420081e08353 0x1ac4226871d0e26 0x18620dcc1bf12ba))) (q (q (w 0x1f20e1c96915c6 0xcd401141e1809e 0x2d4452442658bb2 0x82417942938bb2) (w 0x4b43238286857b 0x389415e8e208597 0xa1c43880750032 0x21f40da80cd0c8e)) (q (w 0x12642098e208033 0x1b940cc4075817e 0x155c2aa844b03f6 0x1d42b5847b0aa6) (w 0x1aac38e873915fa 0x7f454a8dcf0d62 0x21f401d87df0032 0x6d4165866910e6)))) (q (q (q (w 0x56a00cc15f0e9e 0x620adc799040e 0x57c06685c3009e 0x68648881a08033) (w 0xe240d78455021a 0x641658647050e 0x57c06685c3009e 0x43428f81a08033)) (q (w 0x365445441a188aa 0xb2e04f8972857b 0x19a40da803b0335 0x13ec00740198032) (w 0xf8c17a82fb05de 0xbec2b042ef83ae 0xf1c1e18c15001e 0xe8c29e400f83ae))) (q (q (w 0x57a0e0c39b0382 0xb5c11a40198032 0x2dac5ac423585b6 0x305469642d7891a) (w 0xbc660a8d2285b7 0x108a179c3cb0fe1 0x6417981a10796 0xa1c0968287009e)) (q (w 0xbce0b886690492 0x5c417983cb0fb9 0x137410e4171819a 0x100c1ff815d172a) (w 0x230c454838f092e 0x154c05283a885e7 0xf2c66b81990cf2 0xbcc0338455030e)))))) (q (q (q (q (q (w 0xa1c00c81b51196 0x13642d2822e814b 0x2b1c24e849f1146 0x6842d384350cc2) (w 0xa1c02780a50a3e 0x13404740a58032 0x1ce405288c7119e 0x1aac47e87290e3a)) (q (w 0x4b458d86af0d62 0x13c00c8249050e 0x9e403b81bc809b 0xf2c3a181990d6a) (w 0x6d40338455021a 0x216c667827a80ef 0x924434828700ee 0x5c40268863102a))) (q (q (w 0x640668669009e 0x1de11a892e809b 0x10d2047c21b0391 0x232c45187290e72) (w 0x2e244ce86af0d56 0xd942d28752814b 0x228c69388a9011e 0x294049808d159a)) (q (w 0x684116408f836a 0x924143808f08aa 0xe9c1de83a5009e 0x23e334817502e6) (w 0x1da052c6690779 0x2b341d188a3113e 0xd94049808d010e 0x10d469340778382)))) (q (q (q (w 0x25bc0da80771a62 0x1ac436886af0e52 0x1de0dd86ab0e72 0x34c42c8843d0381) (w 0x18840d085711196 0x7f42ce828700ee 0x6ec3578a9b009e 0x7f4066808f014a)) (q (w 0xc5a03bc019009a 0x239404184a50952 0x19c22a810d0e72 0x216c0ed8e048107) (w 0x269470a87a30106 0x21a412485a5050e 0x13c03b886310ca 0x33402681fd0cd2))) (q (q (w 0x56c5ec404d8032 0x15841ca8dde80ef 0x75c17789930796 0x6d4174807705f6) (w 0x1de0f181e70032 0xf2c4f34087809a 0x6d404381fd133a 0x1841d9812d0032)) (q (w 0x1340db80cd0192 0xb52043c3a7074a 0x1faa047c04d036a 0x56e00c80a58796) (w 0x10820b8c3cb0fc9 0x1ac523824f033a 0x24c0b8817388a2 0x56c12181c100f6))))) (q (q (q (q (w 0x640da81df011e 0x32403083b3025a 0x1dc0fe8087019a 0x1332026c04d0cd2) (w 0x5e2043c0cd0722 0x2da047c4bb0aa6 0x2641af832f19ae 0x31ac1e284f11292)) (q (w 0xbf40da85d90796 0x2de027801918ba 0x13433480190256 0x5c66e5830082b7) (w 0x1340ad866915e2 0x13433480190256 0xe0420c8292809b 0x176427882fd06be))) (q (q (w 0xd8c19e827282b7 0x154121808d06ca 0x18ac2078c4a80ab 0x7b457582791036) (w 0xec22c84550332 0xa1c124808d89a6 0x640da8119025a 0x5d602680cd10aa)) (q (w 0xa1c04681ed0201 0x6d426984590342 0xe7a046c04f10fa 0x21f40ba808d0342) (w 0x23600c804d009e 0x82411884b51519 0x187c413834f022e 0x143c127881b008a)))) (q (q (q (w 0x2d4428484cf098e 0xec00f831300e2 0x2b643e182e909a6 0x21f443c808d10de) (w 0x46400c8877009e 0x13442a812d050e 0x116026853f019a 0x1ac422589e91781)) (q (w 0x133400f81bf12ba 0x23443780cd09a6 0x21f400c88770b4a 0x23fa080c04d009e) (w 0x404124828710e2 0x23443780bf008a 0x13c00c887710f2 0x12c1a74045809a))) (q (q (w 0x131c5fb824f0412 0x1c436a8277099e 0x188443780bf08da 0x1694269803b003e) (w 0x90c027887d10f2 0x6443b804503fa 0x1f0c09682870232 0x1340668855023a)) (q (w 0x1882025c04d0a7e 0x5ac5be410189a6 0xa1c2c680410eae 0x10631081a10ae2) (w 0x1ba40dd8055037d 0x40402040558d6a 0x7f4121804f10fa 0x1740dc404190ee))))))) (q (q (q (q (q (q (w 0x16b44ae84dd08be 0x2fc6e78d371c0a 0x6d4025804110de 0x21f443c85a510e6) (w 0x1140fe8243009e 0x13443b80cd10aa 0xb2c52340458032 0x141425d83fd1522)) (q (w 0x16343aa872d0a06 0x7f412186210ae2 0x21dc43c85a500ee 0x13c438887d0032) (w 0x215403083b3025a 0x66c0f387a5019a 0x12e02681b5008a 0x1c74748807703f9))) (q (q (w 0x2fc08884030e56 0x6443b804b10de 0xecc096804f10fa 0x114066885500c2) (w 0xef442a4045809a 0x234080804d019a 0x19542b6404b8032 0x17f44b7848f06c6)) (q (w 0x1a7c0df82d10d5e 0x1d0c24187a50102 0x12c02080550b46 0x2340fe81010486) (w 0x33442a801910ee 0x114026804f10fa 0xa4c5d389e28083 0x134c2ec8af105fa)))) (q (q (q (w 0x1f0c29f804b809e 0x33442a8019023a 0x1560268041008a 0x112c011848f173d) (w 0x25446f582fd003e 0x134c0258af1010e 0x2dc025c86f009e 0x6402680450082)) (q (w 0xa2c001832280bb 0x25bc36386d706ca 0xdc41bc86af0cfa 0x261c54a85ad053e) (w 0x7f41218dcf1a9a 0x21bc02a804b00ba 0x206443981b50082 0x33442a801910ee))) (q (q (w 0x114026804f10fa 0x3cc19e867e8007 0x8fc1b28363053e 0x1ba416182c11752) (w 0x444397899b0d6a 0x90c301886f1b9e 0x4b43d2803b03fa 0x79c0cd8233001e)) (q (w 0x6d400180610766 0x6443b881910e6 0x13c43e80cd10aa 0x293a001c045009a) (w 0x228c45480e7057a 0x106c3d2400f914a 0x18e200cc87710de 0x10622a80e30166))))) (q (q (q (q (w 0x2ab45e7813713ad 0x11dc0fe8a8f0b56 0x63412e81ce808b 0x2bc5e78a468097) (w 0x12c111893b147a 0x115402282b90c42 0x275a022c067019a 0x1582025c5ab014e)) (q (w 0x7f44c98079182a 0x2ad46f68e1505a2 0x20c28f85a50f3a 0x202409582871016) (w 0x203c2b28cc90492 0x1140278003019a 0x17645c68ac0809b 0x158202ac4a7085e))) (q (q (w 0xbf41f1899301ee 0x322c0e9405d95e2 0x334059804b05fa 0x1de00185648097) (w 0x324c20184250551 0x1e628e851b092e 0x3f43b28c3f0fa1 0x6419882868103)) (q (w 0x34a460a8ba703fa 0xf2456c8e25078a 0x19a45d98cc50712 0x13403b804f0e9e) (w 0x1760d9805c8033 0x36f200cc4d30032 0x2844f540879482 0x2de61f877a811b)))) (q (q (q (w 0x2fe0e78c3d0441 0x181437781471c49 0x19a405f81190a06 0x112c5fc85ee817f) (w 0x1ec04d847b17ee 0x38e0e781d30442 0x4dc13f822102c5 0xdb471283e3078a)) (q (w 0x183c30283610dde 0x38c08c85030976 0x23f405f81fd1c7e 0x1ba44e3872713d2) (w 0x1d0c39c873d0e76 0xe240d7807502ba 0x1dc3a78669198a 0x6432382870c76))) (q (q (w 0x372402e4075809a 0x116c2dc405d9bc2 0x1d205fc00d0322 0x45200cc01900ba) (w 0x9241438d1b0a3e 0x332440488010fe6 0x203a02ec0031ca6 0x64026805d009e)) (q (w 0x5c46fd40758006 0x1d406dc0db02b6 0xbc203ac019009a 0x8ec04640e3878a) (w 0x1f240738a251be2 0x228c2d282e901c6 0x348a071c8a51152 0x1f241e48ba7078a)))))) (q (q (q (q (q (w 0x349c70a8a250f56 0xa1c28f80e303fa 0x229445485a50492 0x1c2a079c0cd1146) (w 0xb6a07bc51f0272 0x3ac29b4101878a 0xdec26d815906c2 0x3e4075c1210dde)) (q (w 0x3dc08081398f9e 0x1c9c47288fd02ca 0x1ce439d86a30dd2 0x147c066815d0e86) (w 0xfd404687b2828f 0x1d940908c3d0066 0x51c07e88c70102 0x147c06680a705d2))) (q (q (w 0x2c940c8814e8067 0xf2c27982291bae 0x34b20a3cc41072a 0x147c1e281470792) (w 0x23f40b280f70272 0x1a8c374872711ca 0x5743a187390e76 0x47a07bc51f019a)) (q (w 0x1f4409cc72f0dd2 0x2fcc3b28c5701be 0x231c2b98115126e 0x7f407b80fd1062) (w 0x924143851f0066 0x13400c807501e6 0x2de05380b68067 0x1edc1e48ba70705)))) (q (q (q (w 0x310405b81fd0836 0x100c08a8cbf078a 0x233c24b8249050e 0x33401988cb1072) (w 0x13400c807501e6 0x640af80190536 0x6600c804d01b6 0x125c62b8bf30ec9)) (q (w 0x33402b4033926e 0x33400c85c280eb 0x100c562811481e7 0x218c40a8249050e) (w 0x333c079815f019a 0x33400c804d10b6 0x2bc41568dc881e7 0x1fe41e480db00ea))) (q (q (w 0x13407980cd0006 0x18f46f540198032 0x191c273404d9bca 0x319c32d8bb30c0a) (w 0x1cec1bd872711fa 0x24f402783890e72 0x21e43e187a5009a 0x188405982ce809b)) (q (w 0x2a7a079c4d3099a 0x13207bc0b302a2 0x1dc10182010cd2 0x115407b404d8032) (w 0x4843198a1081ef 0x68a073c7c901ce 0x3940b5840900da 0x11d4233854504c6))))) (q (q (q (q (w 0x1c9c2e585cf0d0a 0xdc431181fd0d52 0x1ce42ea82a506f2 0x37b44268e150e86) (w 0x147c2d38b0b0ade 0x664143855314a6 0x169403384550492 0x332440787d71012)) (q (w 0x247440287f31016 0x82410082070f3a 0x1b602680190006 0x2ad41248083050d) (w 0x202c664880f1012 0x19d2072c003019a 0x188c05985d514a6 0x169442681fd0bd6))) (q (q (w 0x1cf44f487d507be 0x71452341478ada 0x4842c3848707fa 0x51c3e7414f88aa) (w 0x1ce43938455029e 0x53c3e841478ada 0x15b439c8727028e 0xa1c0af80190406)) (q (w 0x1340728249197e 0x2a9c0fe414780da 0x3dc2d2812107fa 0x1edc2d087991582) (w 0x1d9207bc48f0942 0x113c07b80fd1af6 0x51c247891b0d32 0x80c0af8249050e)))) (q (q (q (w 0x13400c806d01ca 0x203a036c04d0536 0x134036800300ba 0x396201811480bb) (w 0x3e43e780eb1195 0x23f4007816501ca 0x1a8c374872711ca 0x15b43a187390e76)) (q (w 0x924007c287197e 0x24dc10080cd01d7 0x1b400c805d0406 0x1340af804f009a) (w 0x19a409580da809b 0x17602680030ff6 0x174036c5651991 0x176c309405d8006))) (q (q (w 0x8c7288c6b0132 0x26657882fd078a 0x134c20c83e10701 0x80c02681b30132) (w 0x26207bc01900ba 0x80c0d98de11b92 0x17402680f70032 0x47c2d287d0809b)) (q (w 0x2662d280de80bb 0x96a07bc2fb03f9 0xae413040f98572 0x53e14781fc828f) (w 0x7f20a8c29503f9 0x9640fe40b18162 0x56e12681fc82b3 0x2e2056c0ad03f9))))))))) (q (q (q (q (q (q (q (q (w 0xae405a40b98572 0x59616481fc816b 0xc3a0b8c2f903f9 0x2840fe41758572) (w 0x2ce05981fc8143 0x7f20bcc2c503f9 0xae44fb418785ee 0x66e15c87808333)) (q (w 0x7f20cec9bb03f9 0x2f5c0fe41a397d6 0x6de61f81fc836b 0x7f20dccc5d03f9) (w 0x2d240fe41bf9912 0x7162b081fc8383 0x7f20e4cd1903f9 0xae457841db8eea))) (q (q (w 0x78e15c862083bf 0x1b0a0f3cc3103f9 0xc4c0fe41ed8572 0x8264f281fc840f) (w 0x7f210dce4f03f9 0x35b40fe422d9672 0x8ce30c81fc845f 0x7f211ac46503f9)) (q (w 0x30540fe423f98c2 0x15e02b81fc849b 0x7f2127c27103f9 0x3040fe425989ea) (w 0x96e2cf81fc8183 0x7f212ec62903f9 0x21740fe40ef81de 0x98e2de81fc84c3)))) (q (q (q (w 0x7f206bc0d703f9 0xd9c0fe4271990a 0x81615c820484e7 0x7f2062c0c503f9) (w 0x13fc0fe427b8606 0xa2e1c281fc84ff 0x7f2069c0d303f9 0x1a40fe4097812e)) (q (w 0x95e12b81fc80d3 0xfba147c5e303f9 0xa340fe42958572 0x29e05381fc851b) (w 0x7f20a0c14103f9 0x15d40fe42a99c7a 0x62e0c581fc857b 0x7f206ec2b901b9))) (q (q (w 0xae41564107820e 0x43e08781fc855b 0x7f2162c2e903f9 0xcb40fe40498092) (w 0x10602081fc8593 0xc0203ac07503f9 0xae41cc42cb8572 0xae615c83d0859f)) (q (w 0x7f2071c0e303f9 0xbfc0fe41c38386 0x2de05b81fc85ab 0x7f2046c08d03f9) (w 0x2040fe42d785ae 0x12e02581fc8103 0xeca080c10103f9 0xf2404e41fd80c2))))) (q (q (q (q (w 0x377c5ec83c5174e 0x27602684550796 0x337c48c84930769 0xf2c6ef828f0486) (w 0x7a457d85f1054a 0x2744008d1b1ca6 0x147c40287f303ae 0x203c40585a503fa)) (q (w 0x13400180771012 0xa3c15680aa80ef 0x29d46ef8bd9052e 0x6cc2ec805f0796) (w 0x1dc001804d03ae 0x2e4c2c94077809e 0x2a467d409d878a 0x1340eb80448153))) (q (q (w 0xf140e2404580ee 0x23407b8cbd02b6 0x7a45ae408d845e 0x20410985a5038a) (w 0x2dc12681b7078a 0x33405381571882 0x206162808d126e 0x40205bc3cb1769)) (q (w 0x75c04680b70102 0x33426682c503fa 0x7f40eb80e300c2 0x2060228077009a) (w 0x348c3bd8dc70ec9 0x31041e28c57174e 0x2e92046c3c917e6 0x1d941c188e50066)))) (q (q (q (w 0x2e9c0468d230ef6 0x2fcc62083c518ae 0x154c59340338792 0x6340e7854d0232) (w 0xf14005408d8992 0x74c0138473060e 0x125c0468e1f0136 0xf2c6fb8df90806)) (q (w 0xf240eb8bf303fa 0xec6328e24804f 0xcc65f80270cd2 0x1340fe806103ae) (w 0x2ec3f2402780ee 0x75c3d5882503de 0x1d9458e877a8067 0xb44654409b858e))) (q (q (w 0x2ec0e9809d00f6 0xcc201809b026e 0x75c620824303fa 0x13540f787e48067) (w 0x27403d82d11952 0x116c0c88c0703a2 0x7f40eb80cd0066 0x1340138937016e)) (q (w 0x9e040804500ee 0x2fcc6208c570e8d 0x1f3c0f580a48067 0x1ec40f780a4808b) (w 0x75c01380450066 0x2c32013c077009a 0x77c14a8dc90612 0x6cc26680db0096)))))) (q (q (q (q (q (w 0x13403081d7019a 0x9e027802700ee 0x206a019c00300da 0x7ac7128c4118ae) (w 0x19a401d85630fbe 0x13403081d7017e 0x9e019802702be 0x21a42d285c30619)) (q (w 0x21945dd8a5f1c2a 0x80c3d1805503c6 0x32400c82010f82 0x33400187f900ea) (w 0x194c3df4033804e 0x2145cf844b05c2 0x14bc2b687431336 0x36a022c0c90932))) (q (q (w 0x215402288650cd2 0x216c03a82010f82 0x6410187a30066 0x9c00187f90192) (w 0x13c4344003819a 0xe01380cd0006 0x22b4296826702e5 0x25940868247183e)) (q (w 0x92400d8d9b0f06 0x169400187fd06ae 0x203c40585651012 0x3c200cc00300fa) (w 0x5742b381fd07da 0x1e0c4e3872712ca 0x9e2d2865d0efa 0x9c28f82491005)))) (q (q (q (w 0x159400c88011ca6 0x202440787f31016 0xd5c001807d14da 0xc03e85648033) (w 0xf3464c82888067 0x17643fe8247183e 0x92415e801a808b 0xd1437d896505aa)) (q (w 0xcc2ec84f1008a 0x203c3fe83570032 0x6a025c00300fa 0x77c12485710dda) (w 0xd1437988e50096 0x1ff41ab84f1008a 0xcc02a88010bb2 0x1f440788090032))) (q (q (w 0xd5c07940198006 0xc6dd40458032 0x7fc110822e8097 0xc547128e2118ae) (w 0xbac0008ad9126a 0x21bc2d2803b0fbe 0xc439887710f2 0x64334804b06ee)) (q (w 0x361a026c389008a 0x1bcc3d289c7003e 0x21f4437834505aa 0x1844a8844b0006) (w 0xd5c26981df099a 0x19a402680450096 0x924041801a808b 0x20bc1248870809b))))) (q (q (q (q (w 0xc1ab82e310d6 0xc06b406d90fa 0x1e9c28f8e1480eb 0xc124804d1106) (w 0x4cc13640778b4a 0x42c13a8535006a 0x301c46f848d0cf2 0x28943e2845500a2)) (q (w 0x1dc0eb806103fa 0x222c2d280750486 0xd5c0018889111e 0x240201ac019008a) (w 0x1ce429a83fd0e4e 0x1154086806b148e 0x92400d80758a3e 0x640598357008a))) (q (q (w 0x1dc0eb804080ef 0x43400d40418032 0x24d437d89650492 0x1d203bc37706ae) (w 0x19c00d8765015e 0xd5c03b80fd0492 0x10401a8019008a 0x28c704891880eb)) (q (w 0x179408585a50486 0xddc0018455180e 0x39e422a8c0680ef 0x1de0fe851f00ee) (w 0x2063ab86fd07ad 0x64020807700e9 0x12945a34041806a 0x53c01b84ad0d72)))) (q (q (q (w 0x301c16b86790a6a 0x11540358cab148e 0xd5c05980030492 0x270203ac019008a) (w 0x15c42c883fd070e 0xb7c3c681e30eae 0x24ec3bd4077919e 0x2a405181d90262)) (q (w 0x18415982a303ea 0x1d4698807703ae 0xc01a80411196 0x220a01ac01906ae) (w 0x220421680e50492 0xc40e8889038e 0x6c28f8b3a8083 0x1d61bb83570492))) (q (q (w 0xad421b40778b4a 0x228c24b80450492 0x1041bb8077006a 0x26203bc035008a) (w 0x39449b8c57169e 0x1d421682490036 0x3f446388a50eca 0x1041bb80771062)) (q (w 0xd5c0538035008a 0x4dc29c40758032 0x2af404681d308de 0x71c68a851f00a2) (w 0x7f403081d70006 0x20e15481a280ef 0x7d40ec81b71882 0x1d403b81d70006))))))) (q (q (q (q (q (q (w 0xd5c0538035008a 0x2d5c07540758032 0x1dec264816300f6 0x233c4548497138a) (w 0x640228035014e 0x87203bc07506ae 0x3643798557138e 0x315c3f887b707b2)) (q (w 0x39428d851d08c2 0x92400d800f0806 0xc4478077015a 0x22a424b88c31072) (w 0x11401a88cb119e 0x3e03a83570032 0x13245ab807b02c5 0x6a03bc9c50ef6))) (q (q (w 0x15b4042c24900f2 0x1bec4e389e912ca 0xbb45f786f30df2 0x315c23087b70fe2) (w 0x3c5148077015a 0x641ab80a7008a 0x125c4658003111e 0x1d446780351152)) (q (w 0x28423081d8801f 0x3c15982a303ea 0x640018075111e 0x24bc1d1875a801f) (w 0x241416f824300da 0x10da036c9350de6 0x1b445184970492 0x11449a86fb12ca)))) (q (q (q (w 0x37a036c00f006a 0x315c463805d130a 0x100c0728919126e 0x1d9421682490036) (w 0x231c07e883106ee 0x17645283571ce2 0x154c2688ba30035 0x1740c88baf08b6)) (q (w 0x1041bb801900da 0xd5c0078035008a 0x49c00287128083 0x124c374871f0e6a) (w 0x16404887570eaa 0x90c616868713b2 0x71c4408d150b4a 0x21ac40e88891116))) (q (q (w 0x118c3c240058006 0x1661bb85a51b36 0x2ebc2968da30e8d 0x3ec2f2855f02fe) (w 0x369202ec1d70006 0x1ecc2af817f175e 0x17402c80fd1cf2 0x640fb81f503b2)) (q (w 0x1840fe800503ae 0x11401a800f0082 0x1dc4042815c800b 0xd5c3c687210e86) (w 0x233c16f88cb1152 0x1dea020c003111e 0x157c0bf8baf1b46 0x32a40ec807b0262))))) (q (q (q (q (w 0x7f415982a303ea 0x125c16f804103ae 0x223c45488cf1196 0xc01a800f000a) (w 0x4ac002c0450032 0x3874011400f808a 0x147c08a848f0932 0x207444488811a2a)) (q (w 0x31c2d340238006 0x1bec4b280358a3e 0xddc02cc3450083 0x6c2ec800f0046) (w 0xd5c02280050492 0x13c4206832a8047 0x1764011804500a2 0x20a036c003000a))) (q (q (w 0x9ec0db8d931362 0x1d60eb81f503b2 0x2ae41958c410551 0x75c03684f1081a) (w 0x142ec80030046 0x9e2011c0450032 0x32841a68351104e 0x2b412d81370466)) (q (w 0x12640728cb500ee 0x22a4278840d0f6e 0x20e446580750256 0x6c5db8023111e) (w 0xd5c00180a70492 0x17640d980450032 0x13640fd4023800a 0x49c360866101ea)))) (q (q (q (w 0x259424884950582 0x3944cd86e90e5a 0x1bb428f87570eaa 0xb2c168801d0036) (w 0x223c121812b1102 0x21ac40e88851112 0x15c402283570006 0x1b6002802303be)) (q (w 0x6a03ac0450491 0x1bec4b28075006a 0x17641ab834506ee 0x1bb203ac06d000a) (w 0xb4400d878d0eae 0x4ac45482cb0492 0xd5c03680751196 0x8c0ef8571008a))) (q (q (w 0x111c01c406d800a 0x8342c180f91662 0x30c18581cd129e 0x46402884f10596) (w 0x1cb45f481110f4e 0x220437687550e3e 0xc444888f0256 0x1764022801906ae)) (q (w 0x1401181df0ae2 0xe603681fd03ae 0x12ac051820d0915 0xf341858d2280eb) (w 0x1bb203bcdb31c36 0x6cc16880770102 0x174165837703fa 0x15c400181f503b2)))))) (q (q (q (q (q (w 0x11400c800f03be 0xe403680050046 0xf340558cf8801f 0x1b400782b30546) (w 0xc02280050366 0x3e4d8810a800b 0x6aa00ccd1507f1 0x8e2d289350dfa)) (q (w 0x41a002c04f0009 0x7dc0db87a512ea 0xc4358e4105d6 0x1ec047403983ae) (w 0x115411b8a910a9e 0x82022cb1b02d6 0x31411040218a36 0x3843fd80b3046e))) (q (q (w 0x17600286690006 0x153408c85530691 0x86c65f8e250036 0x8841648647180a) (w 0x284104822d0346 0xf7416882ed1c42 0x1fec01d87df0002 0x21ac171887910de)) (q (w 0xc070887310fa 0x1402e83570cd2 0x14070856480bb 0x19a401c406d8006) (w 0x17602e806d0073 0x162020c0410035 0x191c00d406d8bb2 0x203c4b0806d80da)))) (q (q (q (w 0xd7203bc7fd06ae 0x1dc02481b300be 0x174001800501c2 0xb8c1ab806c8093) (w 0x141ab887d10d6 0xe4334805d0006 0x25dc00d40398092 0xfc408684550ada)) (q (w 0x21f4439800110de 0xec3ef86fb12ca 0x21ac1718879126a 0xc002803906ae) (w 0xec17540398cd2 0x19a401c803b8006 0x18b46508c468073 0x191c00240498366))) (q (q (w 0xb8c2ec83450082 0x19a4001835710fa 0xea01cc04b0072 0x54a01cc0390cd2) (w 0x57c002403b83fe 0x16002863b0072 0x75c154800f03e5 0x3134271400f8142)) (q (w 0x1a2437d85d512ca 0x1cc02b40399a86 0x1fe2020c033000a 0xc03e800500e6) (w 0x12c1c580568097 0x15a020c041000a 0x13c020404b800a 0x15e00285c28083))))) (q (q (q (q (w 0x1344d28e150f45 0x21a42d280c90082 0x218c02b80050492 0x136039800510ca) (w 0x13400285c30255 0x15c167404d80e6 0x13c039804d0082 0x1ac20880b48083)) (q (w 0x19c22a807f04f2 0x18fc0f087f8809b 0x14001803300bb 0x1f41c587f88067) (w 0x17401980050006 0x21da019c0050006 0x6bc3a782550c92 0xa1c02083890cd2))) (q (q (w 0x13c66280570c96 0x17e05c8b5680bb 0xca035c05d0491 0x1741c5806d8096) (w 0x39401c89a480ef 0x205442d8ccf10c6 0x104002800310ae 0x1ac143807700ba)) (q (w 0x1ae02e838a8073 0xe602e815f0072 0x1401c806b10c9 0x2413881c28073) (w 0x32409e803d0226 0x7a201ec1d7000a 0xf416f85f103ba 0x130c60f8e53025e)))) (q (q (q (w 0x1406481fd1c6e 0x20043fe87f30072 0x203c40485a50082 0x332201ec00300fa) (w 0x1f401c800303ba 0x4ba01ec03d0006 0xf402ec1d71c22 0x1ae00280390192)) (q (w 0x1ec00785f70961 0x339412287db02f6 0x7cc15980fb126e 0x1040018e1b0216) (w 0xe406481fd03ae 0x192401e806b000a 0x3e00280390192 0xc03e805d1015))) (q (q (w 0xf600280390192 0x222c01e81f70f65 0x3c32480390006 0x13c00280390192) (w 0x386448a821e801f 0x15c43a83390412 0xd0c01980a10d72 0xf9c0ea4039801e)) (q (w 0x5e470c81710466 0x2544528810f0526 0xcc02081b90bb2 0xe402584d3001e) (w 0x77c00740398066 0x89a01cc03909a6 0x192402b403d83e2 0x7d411540398072)))))))) (q (q (q (q (q (w 0xe602780388097 0x5fc2af82b90a99 0x1b401c8033001e 0x340408d8b748067) (w 0x77c05582d1060a 0x12643d182cb0bb2 0xa1c4d28403022a 0x216c40a800f0492)) (q (w 0xcc3ee806d0082 0xe4002800310ae 0xe2a001c00510c6 0x57a001c0030072) (w 0x322001c0030072 0xe400280030716 0x161d08003809e 0x4a2007c3b70005))) (q (q (w 0x345413786b5003e 0x2c4439f852b0ee2 0x221440e846b15f6 0x130c3f08df31102) (w 0x222c3fe888f10ae 0xf042258455001e 0x134c12c85d30baa 0x3832019c00302a2)) (q (w 0x163452388e5038e 0x8e411d803705a2 0x16947578e7f0676 0x223c44480510e82) (w 0x54400786bb1116 0xce01980050006 0x1e9c16882b113b9 0x95c0ed8165183e)))) (q (q (q (w 0x223c44485a5025e 0x54401980cd049e 0x189414040338006 0x16bc20285eb0c4e) (w 0x1bdc37c88fd13d2 0x208c44f83d90b4a 0x17546d388a51152 0xde00184d304b2)) (q (w 0x271c00d801f184d 0x2bec58887670806 0x7c47d40398b4a 0x5ac0e4801b05a2) (w 0x202c54185a902da 0xf4c0a888650056 0x1ad40a6402b8006 0x17bc00f8771116a))) (q (q (w 0x152424b82d100e2 0x21a404b880f0392 0x115401580370072 0x9642ea85d30896) (w 0x54426983c10986 0xde001803307a6 0x228c01cc41f0fd5 0xdc43188cb116e)) (q (w 0xf0422a84c30056 0xf4c0a884d30ba6 0x88a015c0030066 0xb5c293834b0162) (w 0xc0a8828b08aa 0x5b4124889c806f 0xf4c3d7885b1002 0x6a020c003006e))))) (q (q (q (q (w 0x2c1c201804f8492 0x2a0c0b688b080af 0xf4c43282491016 0x147c72b405d8006) (w 0x67422582490036 0xc02b84970baa 0x100c0f2814c80af 0x3abc124823b0036)) (q (w 0x15c434880f00d2 0x15e001805d02a2 0x218c46588b70071 0x8e4020805d00ae) (w 0xf0435d84c30e82 0xc015803307a6 0x92c127402b800a 0xc7c45140338006))) (q (q (w 0x115403d82d10066 0x175453f81650896 0x134c12c818b0ba6 0xc015824f02a2) (w 0xda015c02b0716 0x11541a584d30716 0x273c59f40338006 0x222c3fe8889029a)) (q (w 0xde001888110ae 0xc42d814d1001 0x166408480628073 0x6fc11940418006) (w 0x11fc49b807b007e 0xfe001815108f2 0x100c68d85f30375 0x1aac4e38039007e)))) (q (q (q (w 0x65416883db0de6 0xebc1dd826302d6 0x18f400d80370082 0xf04225800f0986) (w 0x96410385d3047e 0xcc015815109a6 0xa6c01540338006 0xae015863f0066)) (q (w 0xa019c3c10005 0xc9c0014037864a 0xfe19480028073 0xa020c3bb0005) (w 0xa6400140578522 0x18e0a8800280bb 0xa035c4270005 0x654001406d832e))) (q (q (w 0x1f60c4800280ef 0xa03fc1930005 0xebc001408182fa 0x21619980028107) (w 0xa046c3ab0005 0xeb4001408f877e 0x25e00288168123 0x1af204ccbb10005)) (w 0x149c001409b800a 0x13b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,97020761645101567757778973),(1,186),(2,59),(5,98967590600839),(7,193),(8,98967590600851),(9,7084207329024163233825),(11,58035339139938382456430656),(12,56829162303914597028922508728223662135),(13,14362787926),(14,118210385412143),(15,14429347855),(16,4132543599405919993913),(17,2454456322406842484918067816349728),(19,2454453846526764017753505734787106),(20,102814673125422),(21,131956831666222),(24,68311761801783068609339406),(25,157),(26,871582634144947681115698036768),(27,12282405043),(28,12148170899),(29,64684246689392452439253131),(30,2028448957264014182868043046445090),(31,12148170866),(32,181),(33,86748065148955690476503062),(34,10552469903117176274975),(35,2398324453952106733582),(36,1085488470435561536),(37,105563317346337),(38,1040445323980357679),(39,12214747222),(40,105562713768000),(41,963870386419859479),(42,1974479),(43,1417387),(44,596758430023414470365864714272),(46,1400971),(47,510079356632272149642579329071),(48,1761313),(49,1400878),(50,8523238029752802369582),(51,1695883),(52,1116995521522630702),(53,98415552807026),(54,1269899),(55,16712081486),(56,7748141461148761579534),(57,1695927),(58,9150670554527863922833),(59,1269907),(60,7464798344880946989628007629053984),(62,1286299),(63,1302683),(64,10671595675),(65,11946770586),(66,12013690994),(67,124255552659595),(68,7896107269795160940659),(70,1466539),(71,173),(72,1400987),(75,55012028466725677159202870),(76,1802379),(77,3276914),(78,13557194866),(83,1035927980524789806),(84,1035945575932223627),(86,87420772081710),(92,7600707155339020124207),(94,126456119214201),(95,117658415620211),(96,132506319282222),(97,132505379938449),(100,12214255649),(102,1581239),(105,1040434327991672878),(106,7747992842361058353166),(110,7600882804521855770671),(115,562208948899739891632966947605378868297783),(116,6530440161910302441486),(118,4464472389545183354897),(119,1040445324785672238),(125,1035933477075992609),(126,16107331696),(127,9187428918740993122419),(129,98416425255046),(133,105563586428961),(134,1585380876408774688),(136,12618117938602933084182),(143,93696215596118192817561625),(149,132506587881586),(151,1117024664419754118),(154,8892321535513127616566),(156,103669853607938883508887577),(157,132503030833198),(159,7489774454679053533198),(160,118210050646062),(163,1035927981061619759),(170,14161666199),(172,127004801294382),(173,92919940833326),(174,1585329197147611168),(175,1892466),(176,4381525416582241217224683948228744),(178,96768433111086),(179,113809252499590),(180,1342132616232787978),(184,132503030800430),(186,7084346956007787855919),(187,17530678889124769464139782),(192,864793943195303969),(193,1400686012351053880),(194,11437526309087280939033),(195,97318121644078),(199,36573216069575572493426702),(204,7084382987553854324783),(205,98417767432239),(207,932344090925940851),(208,7637497029901569744918),(210,23878683261842329021177881),(211,463043376060961994285355622414),(212,9187455943089884610584),(214,26297162157928485549760526),(216,1823976541990764550),(217,1974445),(218,1040428282355720238),(224,792727003308638254),(227,1080977173152145472),(228,842269898751303726),(229,1042382087327481035551121268758),(243,1085468126920122414),(246,824258247678541871),(249,105563317993505),(252,12618117929805699014681),(254,704545),(258,1085481872291659823),(261,1117024663345430617),(263,91277921235013572783104045),(266,11142914320168420458531),(268,247723820377620494),(271,94018043199622),(273,124804368777350),(274,2271889873847502041422045460684834),(275,122105197422654854925770786),(276,92918531571846),(282,102816283836462),(283,13892796558),(284,23757471843),(286,86743637538542289527496718),(292,1761394),(296,34155991723241357808361504),(298,299616250293804026918689431584),(300,129757540212782),(302,1085494515199189038),(303,490943492311810092),(304,842273746303639598),(305,102816149626926),(306,136905372336273),(308,39881505337842623694847602782835703855),(309,15200662114418351669265),(313,1085466478256726062),(315,119311441690777),(316,1810632),(318,1121515068297052238),(319,6899775913785283199022),(324,1085497266796888209),(326,8892366574258851520558),(333,2039922),(339,131950657454192),(347,3800421135785612533785),(355,62265066808017147323080719),(358,7600770207383070752783),(361,103366957998188231465033759),(364,115462278439071),(370,8855364976076176875535),(371,824246703410593939),(396,16376537181),(398,1085497268072161425),(400,11843503298048497549334),(407,132502963568754),(410,1121528814205804689),(411,819754100241612915),(415,849263441162063704976221536281),(416,1116998272919207993),(418,1441218405574565920),(419,15237370936289686577183),(420,2454456316059428628698244158005270),(421,124258371461166),(425,842273196547858547),(426,8892393607402762928297),(429,87971601817615),(436,842273747042099354),(437,3793263735438554786575352534868118),(453,1499250),(454,13097638680886774136866),(457,26296202859673312393682958),(459,846820507706706249576388157522),(461,16624574865262352122691598),(462,11806208971939372072977),(472,8855256894083166822423),(490,716157013214765191),(498,968361341395017863),(500,569514684466311547505743290383),(507,14362976371),(509,136905037021384),(511,391856603189739542),(514,111230326025547615587631152),(515,1117025210551451763),(517,2454456314850465884070271716163606),(522,16174874805),(523,8560329705973458714759),(532,124808731189362),(533,8855365002462174257199),(537,15235440754),(539,106394622747093496196890656),(541,871582330806962871306274914336),(567,105563586494497),(600,299615645461887276137289482254),(602,131955422773392),(603,117112015798416),(608,963886882650996851),(609,105563720744993),(610,1950120765420855328),(614,1117019165787865203),(617,15436898419),(624,36574175471421784959868953),(632,15839436914),(652,136903761952921),(664,98968060395688),(665,112163609067634),(697,8855473096552094556231),(704,842273747646120104),(706,98967590625448),(715,16442933362),(716,100067571810419),(723,1585333595127021600),(724,6899902032168378056819),(726,14206428078128464511811598),(731,1121528814205796521),(732,963881381267652723),(736,134152969150578),(738,950359589014364275),(749,16175087821),(767,136355616858227),(778,11142342363015744405542),(781,112163609108627),(782,98967926169768),(789,14564319436),(790,16174940329),(791,13577312604387119996975),(793,1022573837773095336522956595222),(816,1585333595462623264),(817,113810192195723),(823,1585388572990169120),(836,4169450592853186437152),(846,34154552728566677006180377),(853,3383583),(858,3547423),(859,14794739135668052885538),(863,4169256920475211399182),(864,12618036865563303231567),(872,3481903),(894,3547457),(896,102816283877515),(901,13872496542763753201751),(910,3481935),(911,3514703),(915,3383639),(916,3449175),(920,463043376061025054576750100511),(923,711649014735487006),(931,1035908187906162790),(940,34156139261164601313984526),(941,279794095989347741577211330592),(943,1080969473349263407),(946,1080944184179867760),(949,16376537308),(957,1116972981198831736),(966,238048629882912),(967,1445717610041311280),(971,15235244200),(983,9150512907648506642489),(1011,13557522589),(1019,1121528809910419486),(1039,864771402066083904),(1042,927821796849270862),(1043,65289410679054060817121415),(1047,299615645461891771489036132384),(1049,596758433233301074223644999712),(1138,3383655),(1142,1117019161626460249),(1143,8486186887577791701081),(1144,2398292928205697630240),(1145,106394622792125097779626016),(1148,2941215),(1149,19647110820264355939172366),(1150,3449209),(1154,3383599),(1157,4464634531778367258656),(1158,87421711753363),(1168,102816283967647),(1171,14765670607),(1175,11142297321521979711530),(1177,3023151),(1178,11806425149669892284448),(1179,131955220938833),(1181,932333094467477639),(1192,16175087818),(1193,2398292919958622093326),(1200,7084369466306188484638),(1202,3514721),(1206,2744623),(1207,3449143),(1212,995343900522971168),(1213,34154552733070276633559054),(1214,3383607),(1216,11843201539279130247199),(1217,19647073926779507122053142),(1219,195611453197918226425913270294),(1221,2810143),(1223,4381475898980263973644066373107848),(1227,819735405792378934),(1234,1117010367546597430),(1237,102815008735374),(1248,2398292928205429145614),(1249,118208238706835),(1261,19647110820264355939139598),(1268,3481969),(1273,16175087789),(1285,927828394320977935),(1286,7600878300365559554063),(1289,16710942806),(1295,2398292928205697581070),(1300,1116976274834137143),(1303,120960373448863),(1308,13208332681418425950255),(1311,7852630109),(1315,13893157006),(1316,8892393606303452627088),(1320,16175087786),(1323,927828394523099279),(1324,16710811702),(1327,2040035),(1328,1859767),(1334,9150449851754554531870),(1345,9150666030035837517881),(1346,5030631862445306798845111413702688),(1348,1085497268072218825),(1352,14094557338),(1354,10551893420373096783894),(1357,3449191),(1361,102816485294234),(1365,14094393483),(1375,1679514),(1377,1585317652208025625),(1380,5030631862445306618660444455690272),(1382,8855364983772758269967),(1389,3247018814125625311254),(1398,968361341327909006),(1409,819754099772031030),(1412,114363102478471),(1421,10551929453568162258970),(1424,120960708993171),(1430,136355885244596),(1432,864778550032515136),(1438,132500950171782),(1448,1851597),(1450,120959836577951),(1451,87421443268750),(1460,14764630091),(1463,34155991687204313848217632),(1476,10551929453568162258958),(1495,14765252747),(1499,136355616858326),(1520,1950152650117210126),(1522,118208171499662),(1530,15168299178),(1534,11031603344631304355874),(1540,13556883499),(1554,26296202859679909463449614),(1555,1504264403250921486),(1559,7600923336362504347663),(1568,87971601784979),(1571,864790096045736000),(1579,87421443252359),(1585,4169360520860639027232),(1612,8892141388778314014750),(1618,132506654679185),(1620,255041945181199821217651351566),(1623,6309079233575879180302),(1624,9150548930945954291766),(1625,74959009283906837427200087),(1626,136349643120727),(1629,132501956862095),(1631,136353804386393),(1639,1080977172481056822),(1647,108202698242195238399959087),(1649,8855279415932480438384),(1652,12322934004626561294350),(1656,824246703410593945),(1660,1116991675178483832),(1670,34155548960842945191600160),(1674,8486466157489234174016),(1677,8486430102296889712670),(1681,927840490828922958),(1683,8486430115490425069607),(1687,24181431311148993462222862),(1688,9150620988537844391975),(1692,12322780866295170981919),(1693,100949106358957323512569887),(1697,1441214007527989280),(1702,23878056036510077672480790),(1703,2398328957001978265617),(1712,26296534905579585715617823),(1719,326709291443578763060133405436107263696928),(1725,13960339591),(1739,132506654736553),(1761,932332544376094855),(1766,1080981568514555993),(1768,106394622638937284675223584),(1770,127007485706375),(1771,111611772813446),(1793,157784281120800),(1795,124258371461259),(1804,824252750724522122),(1805,927847086018904097),(1815,842273747645841542),(1819,105563720712225),(1827,842260551761551505),(1830,16926990787607296603275286),(1832,16174882992),(1833,1080977170870444062),(1837,15168299155),(1841,96723215973969593341706272),(1842,9150620994039631102016),(1847,1932106368723574816),(1848,8855473083357954695207),(1849,594269252609454745176567570470),(1854,1292595219824762912),(1858,8560262142083443318919),(1874,1085462078800461854),(1879,93469629595694),(1881,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa050c5810005 0x72400140a59556 0x2c600281768157 0xa059ce470005) (w 0x381c00140b599c6 0x2ee3808002816f 0xa062c2350005 0x2d5400140c7945e)) (q (w 0x36612c800281af 0xa060c0c10005 0xd4c00140db86d2 0x386590800281bf) (w 0xa071c2d90005 0x98400140e58f2e 0x3c6131800281d7 0xa079c5a90005))) (q (q (w 0x69c00140f58696 0x3e6002833e81ef 0xa080c7310005 0x9fc00141078b82) (w 0x44e1b58002821f 0xa069c0d30005 0x1a400141159546 0x46e490800280d3)) (q (w 0x5a2093c1810005 0xa340014005800a 0x4c60a080028253 0xa032c0650005) (w 0x38bc0014017802e 0x4f61dc80028267 0xa0a0c9ab0005 0xa4001414d8fce)))) (q (q (q (w 0x29b428f80268007 0x2004404880f1ca6 0x130a013c80b0fe6 0x53e00780298066) (w 0x203c46582d31151 0x6c1cb89a50a3e 0xac26980c082a3 0x3960728a508183)) (q (w 0xf6c42b8b1b0ff9 0x3920a9c6fd0d6a 0x3c604180f102e2 0x375c0528433016d) (w 0x5940e0815b021e 0xfc04282730a62 0xac09480c101e2 0x104623403f80c6))) (q (q (w 0x18c0f380e4810b 0x18c06d8164816f 0x5c405080c48183 0xfa050c0c10276) (w 0x1dea015c02b016e 0x1e40ae403f817a 0x46047801080f3 0x2de01581310999)) (q (w 0x29c08780ad0005 0xac05b807f014f 0x2de07c81f8815b 0x3ac03f80a1025d) (w 0x1532050c0ad0056 0x134c2e280d90ce6 0x18c05380c5022a 0x752015c02b00fe))))) (q (q (q (q (w 0x18fc01540a79c32 0x64447402b8142 0x222c1a288ce8033 0x23406240a190ca) (w 0x61c0cf8a56811b 0xc0158011036a 0x31404680f3022a 0x23c08a85308007)) (q (w 0xac001815e8023 0x2364c083d88007 0x130a008c0110105 0x88c07a407d80fa) (w 0xc22a807700da 0x2b6031802b01de 0x3c00d818f103d 0xb344cb87370c8e))) (q (q (w 0x1b403b802b0ef6 0x24dc2d340bd8006 0x191c00d81530e86 0x2ac168816b001e) (w 0x3abc03480d30006 0x2f4015806302b2 0x9740724069815a 0x18e015806300d2)) (q (w 0x18c001800f00f9 0xac31d802b0c92 0xac04780648007 0xe015815f0006) (w 0x7400f82df143d 0xa1401984c3099a 0x7c161402b8006 0x1bcc04689050036)))) (q (q (q (w 0x39c4050888b1506 0x130c015880b10ca 0x3c14280030066 0x1ff40d688568057) (w 0x18e00d8c2f1a2a 0x185415f892f07d1 0x7400d406585be 0x30bc12185ad025a)) (q (w 0xc3fe888910ae 0x24143798d4280d3 0x1962698bf500ca 0x19403eca0d143d) (w 0x1a416f84d317ea 0xac001800f17ea 0x1bcc050406589a6 0x39c456682c3120a))) (q (q (w 0xc0078bf500ca 0x20a032c4d30056 0x30bc44080710b8a 0xc0078bf50ffa) (w 0x2034c4d30056 0x48c02d80b1116e 0x23ec69382430482 0xddc49a897b13b6)) (q (w 0x600182df042e 0x2fd40008d311381 0x600182df09a6 0x24c00d87af1ac1) (w 0x2fd4000801f0576 0x194269802b001e 0x6001806905be 0x16943b88ccf0be1)))))) (q (q (q (q (q (w 0x443188690f1a 0xb7c269802b17ea 0x8a000c00300d2 0x1fe440789610486) (w 0x3c03480011012 0x3f407940018006 0x3c014802b0002 0x47407f87c48003)) (q (w 0x1ec2a785ad04f2 0xc548823708aa 0xae31e801a8047 0x1962d6805b825a) (w 0x15c6238023185e 0x90c3fe8001050a 0xc00788571112 0x16e02d88568047))) (q (q (w 0xd94307863d00c5 0x16c54a86af12de 0x90c0118bf51102 0xc3fe888910ae) (w 0x8e000800f09a6 0xc16f824311e1 0x9e407f87ce80b7 0x115403d854f008e)) (q (w 0x287a023ca91046e 0x16c02388a30126 0x414280570b0a 0x11e001802305be) (w 0x9f202dc9c10005 0x1a7402d80930352 0x16e00182df157e 0x24c509812d12a5)))) (q (q (q (w 0x2fd402d8d270486 0x400784d3008e 0x11e001802305be 0x67c11b807b01ed) (w 0xb7c142807d0006 0x16e02380030046 0x1e343908ce914b1 0x16c5fa885b141a)) (q (w 0x4269804710c6 0x11e001802305be 0x8c16f828511e1 0x11c3fc88090486) (w 0x1afc001405b8006 0x25943b3807880d3 0x1e636989050e3e 0x1f600182df125e))) (q (q (w 0x1bcc30688e51471 0x28612189350eb6 0x161508bfd0009 0x2841b783730d12) (w 0x22c00d8d1b00fa 0x2fd44008069003e 0x20243fc824300b6 0x8c02387f3100a)) (q (w 0x16e2011c00309a6 0x192023c4550c7a 0x41428047159a 0x3f473888651016) (w 0x3f407980230006 0x600780290046 0x72011c09300dd 0x101c14284cd01d2))))) (q (q (q (q (w 0x11e269800314a2 0x16e023801f0999 0x394424782d11a5d 0xa142c285b70896) (w 0x1764037895107f6 0x1964f9800314a2 0x3c02d80230bb6 0x16a011c4d30006)) (q (w 0x27cc011800f0fee 0x60a784d30002 0x2011c01d0005 0x2445fa40018082) (w 0x2942034c4d300b7 0x350c444406f8122 0x1aac3798003118e 0x141c16f857280fb))) (q (q (w 0xe6c160860f00c6 0x1a4001807d0486 0x4b4269806f001e 0x1ac436886af0e52) (w 0x40b5801b1636 0x2b346a18c2e8123 0x2c6c35586f30122 0x1a40b580030036)) (q (w 0x134c000806f001e 0x46413b85168123 0x2a0c0d28e4d0fa2 0x72055c0031116) (w 0x34e41fe80ab05be 0x112c2a4863d0856 0xb0416182850ba6 0x1b4438e807d0486)))) (q (q (q (w 0x24400f81bd0d62 0x1a40b5800316a2 0x134c000806f001e 0x24bc49985ee80d3) (w 0x172c142848f0baa 0x1f622a8bf51af6 0x29b438f8ce90055 0x90c160897b0da6)) (q (w 0x1ff416f807d1002 0x143c740918006 0x1e416f86151a86 0x2841b9836f1ca6) (w 0x7c045801b1a36 0xb7c03e88010122 0x1b403787371016 0x90c00787fd00ee))) (q (q (w 0x1a43f988051012 0x1600084d30006 0x3da034c4d300dd 0xc4328041066e) (w 0x1b402d8a0c80db 0x1a403b800f10ae 0x134c00180050ff2 0x85440e40018002)) (q (w 0xd44014005842e 0x1bec4b285d90c8e 0x1ff40d98ea5068a 0x6cc3fb8a6d001e) (w 0x169a02dc001001e 0x259432388031ca6 0x29b440789350df6 0x3c3fe805b1016))))))) (q (q (q (q (q (q (w 0x431d80030002 0xafc604862e80d3 0x1bcc37c890513d2 0x18ec536406d85be) (w 0x27c3ce806d073a 0x10746bd8a47091e 0xc0348455009a 0x202c000800f0ffa)) (q (w 0x3754026405b80b6 0x16c03d806900db 0x33e202dc0010006 0x254a034cd970082) (w 0x1bcc1a2806905a2 0x6c0968b890d56 0x173a034c1b30c8e 0x21203bc45b00ba))) (q (q (w 0x9e203cc00f1b2e 0x11ec24780491512 0xafc14285cf0896 0x1b4438e807905a2) (w 0x191c00d8b890d62 0x3c00180691102 0x17640d9805b0002 0x1046528d228093)) (q (w 0xc02480931416 0x18ec0d9805b0002 0x191c00040498002 0x1964291822480d3) (w 0x181c18d88cf0cb6 0x4b461289db126a 0x1aac37986af11fa 0x350c54140799712)))) (q (q (q (w 0x86435586f300f2 0x1a400d812d1712 0x16c000800f0b12 0x169a03ec0030092) (w 0x2e243558739038e 0x1f444780690036 0x1f6024805b001e 0x1bdc096851f0395)) (q (w 0x1ebc00f83dd0036 0x24c617842b1152 0x12402d800f00fa 0x18ec00040498006) (w 0x682024c04900fb 0x1ec0364085825a 0x3c042888e8117 0x1a400d807d0092))) (q (q (w 0x18ac4c7408580b6 0x534016809f004a 0x1b41fb836d1452 0x162403c8455009a) (w 0x14042807d0092 0x16c5c486b10da2 0x400780690036 0x4001808b0006)) (q (w 0x1602480550092 0x1d0c323843b0035 0x215c43282df0f1a 0x1260018869001e) (w 0x1366cb80411605 0x123c2a9862d0269 0x6c02dc5a70cc2 0x1e343a18869011e))))) (q (q (q (q (w 0x23c323804d05a2 0x400788570092 0x432024c00500fa 0xc16f878d0e86) (w 0x1f4434800f10ae 0x402486470036 0x1544324001800a 0x600280490002)) (q (w 0x614292837b0305 0x1263248000800b 0x1da026c64b0001 0x2034c0990ce6) (w 0x147c12a406d8c7e 0x2204447888300ef 0x1d6203cc8891116 0x112c2a186750baa))) (q (q (w 0x125c0388031165a 0x134c08080370126 0x1c2a018c00305be 0x1e142b48405147e) (w 0x1e3428f87430ee2 0xc445188a9113a 0x33403c800305be 0x1b043378b688063)) (q (w 0x1c8439787431a76 0x1f61be83d8806f 0x6c403e82270f19 0x2a540de812502de) (w 0x5401b86fd0d6a 0x82c46387ed054e 0x2b3445288cf1162 0x1e401888bb1062)))) (q (q (q (w 0x334001803300d2 0x1b402680490002 0x18fc03b880e802b 0x2024000864b1006) (w 0x5440588010092 0x34ec4b682be802b 0xa14203888305a2 0x2944037864b0896)) (q (w 0x334440800312a2 0x30bc066888909a6 0xc00a8001019a 0x3a2018c06d0092) (w 0x29440378407050a 0x262c08840378006 0x24c01b404d952a 0x348a03bc00309a6))) (q (q (w 0x282c50f40798082 0xa1416880790616 0x1dc528806f080e 0x134c036801513e6) (w 0xc601880030092 0x101c50580411931 0x3343fe806f006e 0x1b400180310002)) (q (w 0x1cc00a804909a6 0x33473240018002 0x3c0148000802b 0xc610f80f28003) (w 0x2e2015c63f0055 0xde0e881cf005a 0x3acc0e3852115b5 0x12627e8d150f8a)))))) (q (q (q (q (q (w 0x1b637d8e6f1a4d 0xa141ed88f10aa6 0x40c082811b018e 0x46a037c00305be) (w 0x34346934077995e 0xa0c4e0836d00f3 0x66c16f80110b76 0x37c2e280c70aa6)) (q (w 0x1dc01c82df00ee 0x73c03d80cb019e 0x12416f806f03aa 0xc407e80b30c36) (w 0x18ec0158003028e 0x4655f800101be 0xb7c6a1806d11e1 0xdd419083d88073))) (q (q (w 0xe43e888651b9a 0xfcc26080c70aa6 0x12414285c707f6 0x315c07985b90232) (w 0x2afc008800907aa 0xac27e80010006 0x46000807f0c76 0xc40198b570421)) (q (w 0xc00080370172 0x3a142dd85848073 0x146402083fb03aa 0x16e410885c7026e) (w 0x3cc02b8033157e 0x37c01b80390012 0xac27e80010006 0x403f8011096a)))) (q (q (q (w 0xec0e840118c7e 0x752015c09503aa 0xc05c8031028a 0x222a01dc00101be) (w 0x1ec03b4049802e 0x37c018406d8212 0x4472d806f8002 0x2a42042c63b09a6)) (q (w 0x214045cdc302aa 0x403f80110002 0xc2008c01100e6 0x42c237802b0166) (w 0x74401680610066 0x1ce00081d7039e 0x403f863f0022 0xd0403c897a8023))) (q (q (w 0x154c0ff807b003a 0x3844e18be50076 0x7600080030c8e 0x3acc1a086331215) (w 0x147c39c80390166 0x215c0e3888f0b4e 0xee00680110002 0x22a442d88fd01cd)) (q (w 0x398c63186f30dee 0x17a03cc2df196a 0xea02fc00d0166 0x17c07e801100f2) (w 0x6a01dc0030002 0x1bc07e803b003a 0xd04205401d8022 0x52c09b801b197e))))) (q (q (q (q (w 0x223c00b81d50232 0x244458857038e 0x7c2cc8076802f 0xee00480010006) (w 0x2414454826b0f55 0x75403d82bf1a5e 0x1e462b8137126e 0x16e4225801705be)) (q (w 0xc16f803b0036 0x3cc1428011002e 0x1e6000801d0012 0xc1f2875f0075) (w 0x4008801d002e 0x398c03e803c8077 0xd2419085570aaa 0x22ec1d887d107fe))) (q (q (w 0x34ba01ec8cf1062 0x315c3af893705ca 0x112c01987ed007a 0xec00d85b90416) (w 0xa1403c88a51506 0x5c004800301e6 0x5e0008011003a 0x1d0c08d875f17c1)) (q (w 0x434084807b0146 0x40018a91046e 0x6c00b80670062 0x76008888f0046) (w 0xc548806d046d 0xc407e82df0002 0x5c00e800300ce 0x1fc00080170116)))) (q (q (q (w 0x192400a40178002 0x1da00ac0170022 0xc00f80690266 0x1ec053401d8002) (w 0x2fc09980770236 0x760008003003a 0xb7c07e80690ec9 0x5400b8003003a)) (q (w 0x22a428f889c802b 0x1c843a1847b0ada 0x192c2dc844b098a 0x75403d8dc30012) (w 0x370c1ea89370292 0x240a481d50092 0x82c09f85b8803b 0x24dc03d80090c96))) (q (q (w 0x7541ea801d114a 0xc00a81491b86 0x4600b80110002 0x4200ac649007d) (w 0x1ca008c00100fe 0x5e000801100fe 0xb9c678804b0091 0x1fc00b81d703a2)) (q (w 0x1872008c0110002 0x46c13280410616 0x5e00680010206 0x7540e780cf04c9) (w 0x3401c8001002e 0x18b430e40178022 0x176452883350082 0x5c037401d84ca)))))))) (q (q (q (q (q (q (w 0x2e465d89c2802f 0x7e0a281d5001a 0x176455f831d0c35 0x3400880010072) (w 0x4400f84cd00de 0xc000806f002e 0x741088036801b 0x1c52f80030066)) (q (w 0x1e000800d0022 0x5d403d823100c9 0x315c09b8a4903aa 0x16e42ed85c7000e) (w 0x2407980570006 0x4452f863d001a 0x191c02340078002 0x52c00081d500f6))) (q (q (w 0x105400540178002 0x105a005c30b063a 0x5d42fa84b304a6 0x101c266800b040a) (w 0x114c02b80110006 0x3cc2dc85c70b92 0x4400680170012 0x2e3258007800e)) (q (w 0x8442c280d10c59 0x46c0f682ab03aa 0xb9c0a180dd00be 0x18fc00180150266) (w 0x66425b8160801b 0x84453085cd0226 0x17fc0478407040a 0x18fc00180330bb2)))) (q (q (q (w 0xbc00081cf0022 0x5241ea81d5004a 0x2c05f800d0012 0x15400380110002) (w 0x1e000807f0022 0xd52004c64900e6 0x38c04485c7095e 0x11bc09e85850616)) (q (w 0x20c10f805f020a 0x27cc04380370206 0x44001800909a6 0x73c0e8802d00c2) (w 0x1fc000800703ae 0x243400940098002 0xb4051810b03e6 0x75c33181cf03a2))) (q (q (w 0x11bc62b81268017 0x2400580810216 0x60078001000e 0xa6a003c21f0105) (w 0x41c540098002 0x460008248801b 0x2b344328e710725 0x2a145648c631016)) (q (w 0x32fc0af8e370682 0x400180110036 0xadc44440138012 0x563fe88810f8a) (w 0x57a00bce031529 0x2dc407401d8002 0x7e3dd87f91a36 0x22a427880c31065))))) (q (q (q (q (w 0x7c6a780170f56 0x14c65f801d002a 0x4c2ec80110036 0xd0400080031c6e) (w 0x35bc3bd40138012 0xe2c00940159966 0x4e400c40138002 0x11ba00bc7c51112)) (q (w 0x57c00b40198066 0x4400d8009111e 0x5e42b80030002 0x7e0248b3103a1) (w 0x5a011c55301ad 0x83c4344017801a 0x137421888ef04be 0x318c2028b6f11da))) (q (q (w 0x241416f88f3092e 0x259437c89e90de6 0x233a012c9350df6 0x21943e88573016e) (w 0xc0008ac9004a 0xd0400b801d0096 0x96008801b0012 0x11bc16889790ed5)) (q (w 0x4019832f0b2e 0x240088cbf002e 0x34009807f004a 0x1440218044801b) (w 0x1ff43e288570a42 0x341c580530036 0x154c49340138002 0x259428185690976)))) (q (q (q (w 0x6c37986fb0e4e 0x202c0d088ce802f 0x14c00d8017126a 0x4c0048341197e) (w 0x34000838b0006 0x138444740138022 0x1f1442b888b1112 0x1fe402c880e802f)) (q (w 0x4ac00940258bb2 0x38dc000800d003a 0xc00b804e8027 0x7400480010716) (w 0x259418c8ac2802f 0x61400286e70c46 0x1f1400b82490036 0x22241218009111e))) (q (q (w 0x41c58857003a 0x2bc00a40058006 0x1fc22a8237013a 0x4c00680010006) (w 0x4c0548009003a 0xe2c008801b003a 0x260a00ac001001a 0x5e69887b705ba)) (q (w 0x25f44b2811f086d 0x20cc37986fb091e 0x17640908017068a 0x1643ea40178036) (w 0x176400d8cbf002e 0x4c001824900ea 0xe2c00e80090682 0x5400680050002)))))) (q (q (q (q (q (w 0x20cc24780ec802b 0x219403a85d90f46 0x21a41248cb1105e 0xc00a87c110c6) (w 0x7400483410026 0x14000800d0716 0x2740578166800b 0x403f8455046e)) (q (w 0x3c00c8004801b 0x276c0498d26800b 0x23e451c40139ac2 0x2b342b988c71712) (w 0x12ec03840159016 0xc617888100c6 0xa7c1b7838c802f 0x16b46a689870472))) (q (q (w 0x540968b89047a 0x20c44528e711176 0x4405888b159a 0x34c46a640158006) (w 0xb7c00987af06ee 0x6c001812d002e 0x4400d8015004e 0x4e004801d0002)) (q (w 0xb7c66784b10035 0x219442d8863141a 0x4c42b824910d2 0x2400e80010006) (w 0x223c73e88ce8027 0x4b400181a1008a 0x20ba00ac0110036 0x2024405880f0a3e)))) (q (q (q (w 0x2c2200bc7fd14da 0x265c2d28251091e 0x21a44d2886510c6 0x6c00b801510ae) (w 0x1154033809d0022 0x7400080030026 0x13444440138012 0x232a00ac881111e)) (q (w 0x141200bc093031e 0x100c66f89870042 0x35424880170486 0x1ca454d81510976) (w 0xc0498a950d5e 0x23200bc01b025a 0x5400b87af1a4e 0x6c09685e70006))) (q (q (w 0x7400480130022 0x1ff45368024802b 0x4c008801b002a 0x123c1a340158012) (w 0x5e01a88330e72 0xb4416e82890f45 0xa7402d40198006 0x1e3404d87430d6e)) (q (w 0x5c1bf837d0032 0x400185d909e2 0x218c201885f102a 0x215c43489a510b6) (w 0x4400d80150ff2 0x1540098009003a 0x4e000838b0026 0x5644585a51ce5))))) (q (q (q (q (w 0x8a009c0290025 0x1d0c613856b0896 0x1d9200bc4c50e42 0x3f462b80b50056) (w 0x2c49d81268033 0x125c654400b83ae 0x1d1c412809700f6 0x7fc001802b03a2)) (q (w 0x6c00280b318ae 0x7c16f807f0043 0x315c05980110032 0x4c002800303fe) (w 0x90c00a4023803a 0x215c444888f1102 0xb1c0358076802b 0xc002805f0002))) (q (q (w 0x10a433985d0804b 0x29422d8baf00ba 0x1d0c6e840278176 0x50403d84c5002e) (w 0xc0138025026e 0x1d7c00980050002 0x4400d8015126e 0x7401180030012)) (q (w 0x24dc008801b04d2 0x7400180230ebe 0x44054800c8013 0x26009801d0012) (w 0x1400082490031 0xb7c0938020801b 0xc62b800d003e 0x31040058061003a)))) (q (q (q (w 0x4c002800903ae 0x24dc1ad8ca8801b 0x3ec3af810b1c36 0x7f4064800b001a) (w 0x14001800903ae 0x2cf2004c01d0026 0x2cc62b8aed012a 0x1ac003400b800a)) (q (w 0x4005807f0056 0x2400280b318ae 0x4dc41340078026 0xabc0ba81990452) (w 0x1042998107022e 0x9c2cb84f1065e 0x4001807f157e 0x17640098033000a))) (q (w 0x414d8011176e 0x41c580070012 0x1e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3969,(R u1 Z8 1),(R u1 Z8 1)⟩,Z809,Z1752,Z2912⟩,⟨⟨Z308,Z4067,Z308,Z308⟩,(R u82 Z1012 82),Z1985,Z3325⟩,⟨(R u65 Z443 65),Z1222,(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨Z650,Z1413,(R u98 (R u82 Z2577 82) 98),Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3991,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),(R Z2963 u125 125)⟩,⟨⟨Z334,Z4107,Z334,Z334⟩,(R u18 Z1083 18),(R u48 Z2031 48),Z3437⟩,⟨Z522,Z1251,(R u48 Z2230 48),Z3688⟩,⟨(R Z694 u30 30),Z1447,(R Z2643 u119 119),Z3900⟩⟩,⟨⟨⟨Z174,Z4019,Z174,Z174⟩,Z934,(R u98 Z1838 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z356,Z4148,Z356,Z356⟩,(R (R Z1154 u31 31) u55 55),Z2080,Z3498⟩,⟨Z548,(R u18 Z1302 18),(R Z2271 u112 112),Z3763⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 (R u94 Z1536 94) 126),Z2697,Z3923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4043,(R u65 Z231 65),(R u65 Z231 65)⟩,Z969,(R u34 Z1911 34),(R u123 Z3101 123)⟩,⟨Z404,Z1192,(R u34 Z2134 34),Z3574⟩,⟨Z613,(R (R Z1364 u31 31) u59 59),(R u126 Z2374 126),Z3813⟩,⟨Z783,(R u94 Z1646 94),(R u126 (R u117 Z2788 117) 126),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,Z1766,Z2922⟩,⟨⟨Z315,Z4073,Z315,Z315⟩,Z1037,(R (R Z2008 u111 111) u119 119),Z3335⟩,⟨(R u65 Z452 65),Z1226,(R u123 Z2199 123),Z3639⟩,⟨(R u109 Z654 109),Z1426,Z2594,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z901 82),(R u34 Z1801 34),(R Z2990 u62 62)⟩,⟨⟨Z341,Z4112,Z341,Z341⟩,(R u82 Z1103 82),Z2044,Z3458⟩,⟨Z529,Z1268,(R u48 Z2236 48),Z3719⟩,⟨(R u94 Z705 94),(R (R Z1468 u30 30) u31 31),Z2670,Z3904⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,Z940,Z1850,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z383,Z4155,Z383,Z383⟩,(R (R Z1177 u95 95) u119 119),(R u109 Z2096 109),Z3524⟩,⟨Z555,(R u82 Z1322 82),(R u109 Z2320 109),Z3771⟩,⟨Z761,(R u126 (R u94 Z1541 94) 126),(R u117 Z2745 117),Z3928⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z981 18),(R u98 Z1932 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u1 Z414 1),Z1199,(R u98 Z2148 98),Z3579⟩,⟨Z617,(R u123 Z1382 123),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3828⟩,⟨(R u48 Z787 48),(R u34 (R u1 Z1668 1) 34),Z2878,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z829 u112 112),Z1778,(R Z2936 u59 59)⟩,⟨⟨Z319,Z4079,Z319,Z319⟩,(R u117 Z1058 117),(R u48 Z2013 48),Z3351⟩,⟨Z488,Z1230,Z2211,Z3661⟩,⟨(R u109 Z659 109),Z1433,(R (R Z2620 u55 55) u59 59),Z3871⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z907 82),(R u34 Z1813 34),(R u126 Z3003 126)⟩,⟨⟨Z345,Z4120,Z345,Z345⟩,(R u82 Z1114 82),(R Z2058 u112 112),Z3464⟩,⟨Z539,Z1277,Z2247,Z3726⟩,⟨(R u94 Z716 94),(R u94 Z1527 94),Z2680,Z3912⟩⟩,⟨⟨⟨Z194,Z4031,Z194,Z194⟩,Z951,(R u117 Z1881 117),Z3085⟩,⟨⟨Z388,Z4165,Z388,Z388⟩,Z1182,(R u109 Z2109 109),Z3540⟩,⟨Z560,(R u94 (R u82 Z1331 82) 94),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3787⟩,⟨(R (R Z774 u95 95) u111 111),(R u94 Z1547 94),(R (R u117 Z2751 117) u125 125),Z3936⟩⟩,⟨⟨⟨Z275,Z4054,Z275,Z275⟩,(R u82 Z998 82),(R u98 Z1943 98),(R u126 (R u94 Z3222 94) 126)⟩,⟨(R u1 Z421 1),Z1211,(R u98 Z2157 98),Z3613⟩,⟨Z621,Z1398,Z2488,Z3832⟩,⟨(R u48 Z793 48),(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z838 1) 18),Z1789,Z2948⟩,⟨⟨Z330,Z4097,Z330,Z330⟩,(R u117 Z1069 117),(R u48 Z2020 48),Z3403⟩,⟨Z512,Z1236,Z2223,Z3680⟩,⟨Z665,Z1440,(R u123 Z2628 123),Z3895⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z349,Z4142,Z349,Z349⟩,Z1129,(R Z2063 u112 112),Z3489⟩,⟨Z544,Z1286,Z2258,Z3758⟩,⟨Z735,(R u94 Z1532 94),Z2692,Z3918⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,Z962,(R u117 Z1894 117),(R (R Z3093 u59 59) u64 64)⟩,⟨Z400,Z1187,(R u34 Z2122 34),Z3559⟩,⟨Z588,Z1344,(R (R Z2354 u45 45) u62 62),Z3793⟩,⟨Z778,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u126 (R u117 Z2781 117) 126),Z3942⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4061,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1008 82),(R (R Z1979 u47 47) u55 55),Z3318⟩,⟨(R u65 Z434 65),Z1215,(R u98 Z2163 98),Z3617⟩,⟨Z645,Z1403,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z804,(R u98 Z1742 98),(R (R Z2907 u119 119) u128 128),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3970,(R u1 Z12 1),(R u1 Z12 1)⟩,Z811,Z1763,(R u61 Z2917 61)⟩,⟨⟨Z309,Z4068,Z309,Z309⟩,Z1021,Z1988,Z3327⟩,⟨(R u65 Z446 65),Z1223,(R (R Z2193 u47 47) u59 59),Z3633⟩,⟨(R u109 Z651 109),Z1421,(R u98 (R u82 Z2583 82) 98),Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3993,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z866 65) 82),(R Z1798 u97 97),Z2965⟩,⟨⟨Z335,Z4108,Z335,Z335⟩,(R u18 Z1088 18),Z2040,Z3439⟩,⟨Z524,Z1260,Z2231,Z3704⟩,⟨(R Z695 u30 30),(R u61 Z1465 61),Z2647,Z3901⟩⟩,⟨⟨⟨Z175,Z4020,Z175,Z175⟩,Z935,(R u98 Z1839 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z357,Z4149,Z357,Z357⟩,(R (R Z1155 u31 31) u55 55),(R Z2085 u45 45),Z3500⟩,⟨Z550,(R u18 Z1303 18),(R u109 Z2307 109),Z3764⟩,⟨Z751,(R u94 Z1538 94),Z2699,Z3924⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,Z970,(R u34 Z1916 34),(R u123 Z3106 123)⟩,⟨Z405,Z1196,(R u34 Z2135 34),Z3575⟩,⟨Z614,(R (R Z1366 u31 31) u59 59),(R u126 Z2375 126),Z3817⟩,⟨(R u48 Z784 48),(R (R Z1657 u95 95) u128 128),(R u126 Z2793 126),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3977,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z825 u112 112),Z1769,(R u61 Z2929 61)⟩,⟨⟨Z316,Z4075,Z316,Z316⟩,(R Z1048 u53 53),(R (R Z2009 u111 111) u119 119),Z3337⟩,⟨Z455,Z1227,(R u123 Z2204 123),Z3641⟩,⟨Z656,Z1428,(R (R Z2615 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z902 82),(R u34 Z1803 34),(R u126 Z2992 126)⟩,⟨⟨Z342,Z4116,Z342,Z342⟩,(R u94 (R u82 Z1107 82) 94),Z2047,Z3460⟩,⟨Z530,Z1271,(R u48 Z2240 48),Z3721⟩,⟨(R u94 Z709 94),(R u94 Z1478 94),Z2671,Z3906⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,Z948,Z1852,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z384,Z4156,Z384,Z384⟩,(R (R Z1179 u95 95) u119 119),(R u109 Z2097 109),Z3536⟩,⟨Z556,(R u82 Z1323 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3773⟩,⟨(R Z771 u95 95),(R u126 (R u94 Z1542 94) 126),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4050,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z983 18),(R u98 Z1936 98),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨(R u1 Z415 1),Z1200,(R u98 Z2151 98),Z3589⟩,⟨Z618,(R Z1388 u95 95),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3829⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3982,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z830,Z1779,(R u123 Z2940 123)⟩,⟨⟨Z320,Z4081,Z320,Z320⟩,Z1063,Z2014,Z3359⟩,⟨Z497,Z1231,(R u123 Z2212 123),Z3665⟩,⟨(R u109 Z660 109),Z1436,(R u123 Z2622 123),Z3872⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z909 82),(R u34 Z1814 34),(R u126 Z3004 126)⟩,⟨⟨Z346,Z4121,Z346,Z346⟩,(R u94 (R u82 Z1119 82) 94),(R Z2059 u112 112),Z3465⟩,⟨Z541,Z1280,Z2252,Z3729⟩,⟨Z719,(R u94 Z1528 94),Z2681,Z3914⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,Z953,(R u117 (R u109 Z1886 109) 117),Z3086⟩,⟨Z389,Z1184,(R Z2114 u97 97),Z3542⟩,⟨Z562,(R u94 (R u82 Z1332 82) 94),Z2329,Z3789⟩,⟨(R (R Z775 u95 95) u111 111),Z1606,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨Z287,Z4057,Z287,Z287⟩,(R u82 Z999 82),(R u98 Z1944 98),(R u126 (R u94 Z3223 94) 126)⟩,⟨(R u1 Z423 1),Z1212,(R u98 Z2158 98),Z3614⟩,⟨Z630,Z1399,(R Z2513 u53 53),Z3833⟩,⟨(R u48 Z795 48),(R u98 Z1736 98),Z2901,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z840 1) 18),Z1790,(R u123 Z2952 123)⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,Z1070,Z2021,Z3420⟩,⟨Z513,Z1239,(R u48 Z2224 48),Z3683⟩,⟨Z671,Z1443,(R u123 Z2634 123),Z3896⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4014,(R Z165 u2 2),(R Z165 u2 2)⟩,Z917,(R u98 Z1829 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z350,Z4145,Z350,Z350⟩,Z1141,Z2064,Z3493⟩,⟨Z545,Z1288,Z2265,Z3760⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 (R u94 Z1533 94) 126),Z2693,Z3919⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4038,(R u1 Z211 1),(R u1 Z211 1)⟩,Z965,(R u117 (R u109 Z1898 109) 117),(R (R Z3094 u59 59) u64 64)⟩,⟨Z401,Z1189,(R u34 Z2125 34),Z3560⟩,⟨Z590,Z1349,(R u126 (R u109 Z2361 109) 126),Z3794⟩,⟨Z779,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u117 Z2782 117),Z3943⟩⟩,⟨⟨⟨Z300,Z4062,Z300,Z300⟩,(R u82 Z1009 82),(R (R Z1982 u47 47) u55 55),Z3319⟩,⟨(R u65 Z437 65),Z1216,Z2166,Z3618⟩,⟨Z646,Z1404,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z805,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2909 u119 119) u128 128),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3973,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z814,Z1764,(R u61 Z2918 61)⟩,⟨⟨Z310,Z4071,Z310,Z310⟩,Z1023,(R (R Z2005 u111 111) u119 119),Z3328⟩,⟨(R u65 Z447 65),Z1224,(R (R Z2195 u47 47) u59 59),Z3635⟩,⟨Z652,Z1423,(R u98 (R u82 Z2586 82) 98),Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z894 18),Z1799,Z2968⟩,⟨⟨Z336,Z4110,Z336,Z336⟩,(R u18 Z1089 18),Z2041,Z3445⟩,⟨Z525,Z1262,Z2233,Z3706⟩,⟨(R u94 Z700 94),(R u61 Z1466 61),Z2652,Z3902⟩⟩,⟨⟨⟨Z176,Z4022,Z176,Z176⟩,Z936,(R u98 Z1840 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z377,Z4150,Z377,Z377⟩,Z1158,(R Z2089 u45 45),Z3505⟩,⟨Z551,(R u18 Z1308 18),(R u109 Z2309 109),Z3765⟩,⟨Z752,(R u126 (R u94 Z1539 94) 126),(R u117 Z2732 117),Z3925⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4046,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z972 18),(R u34 Z1918 34),(R u123 Z3107 123)⟩,⟨Z406,Z1197,(R u34 Z2137 34),Z3577⟩,⟨Z615,(R (R Z1367 u31 31) u59 59),(R u48 Z2448 48),Z3823⟩,⟨Z785,(R u34 (R u1 Z1663 1) 34),(R u126 Z2794 126),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3978,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z826 u112 112),Z1770,(R u61 Z2930 61)⟩,⟨⟨Z317,Z4076,Z317,Z317⟩,Z1051,(R (R Z2010 u111 111) u119 119),Z3339⟩,⟨(R Z483 u2 2),Z1228,(R u123 Z2206 123),Z3642⟩,⟨(R u109 Z657 109),Z1429,(R (R Z2616 u55 55) u59 59),Z3869⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z903 82),(R u34 Z1810 34),(R u126 Z2997 126)⟩,⟨⟨Z343,Z4117,Z343,Z343⟩,(R u82 Z1109 82),Z2053,Z3462⟩,⟨Z531,Z1273,(R u48 Z2241 48),Z3722⟩,⟨(R u94 Z711 94),(R u94 Z1481 94),Z2673,Z3907⟩⟩,⟨⟨⟨Z186,Z4028,Z186,Z186⟩,Z949,(R (R Z1877 u45 45) u53 53),(R u123 Z3068 123)⟩,⟨⟨Z385,Z4162,Z385,Z385⟩,(R (R Z1180 u95 95) u119 119),(R u109 Z2102 109),Z3538⟩,⟨Z557,(R u94 (R u82 Z1325 82) 94),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3774⟩,⟨(R Z772 u111 111),(R u126 (R u94 Z1545 94) 126),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨Z249,Z4051,Z249,Z249⟩,(R u18 Z985 18),(R u98 Z1937 98),(R u126 Z3220 126)⟩,⟨(R u1 Z417 1),Z1202,(R u98 Z2152 98),Z3591⟩,⟨Z619,Z1394,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3830⟩,⟨Z791,(R u34 Z1723 34),(R (R Z2881 u55 55) u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R u18 (R u1 Z833 1) 18),Z1781,(R u123 Z2941 123)⟩,⟨⟨Z328,Z4091,Z328,Z328⟩,(R u117 Z1064 117),(R u48 Z2016 48),Z3395⟩,⟨Z498,Z1234,(R u123 Z2216 123),Z3668⟩,⟨(R u109 Z663 109),Z1437,Z2623,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z912 82),(R u98 Z1826 98),(R u126 Z3010 126)⟩,⟨⟨Z347,Z4122,Z347,Z347⟩,(R u94 (R u82 Z1120 82) 94),(R Z2061 u112 112),Z3467⟩,⟨Z542,Z1282,Z2253,Z3745⟩,⟨Z724,(R u94 Z1529 94),Z2690,Z3915⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4034,(R u1 Z205 1),(R u1 Z205 1)⟩,Z960,(R u117 (R u109 Z1892 109) 117),Z3091⟩,⟨Z396,Z1185,Z2117,Z3543⟩,⟨Z564,(R u82 Z1334 82),(R u48 Z2342 48),Z3791⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1627 u30 30) u31 31),Z2753,Z3938⟩⟩,⟨⟨⟨Z288,Z4058,Z288,Z288⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u1 Z426 1),Z1213,(R u98 Z2160 98),Z3615⟩,⟨Z632,Z1400,(R u117 Z2525 117),Z3847⟩,⟨(R u48 Z796 48),(R u98 Z1737 98),Z2904,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z859 65) 82),Z1791,(R u123 Z2953 123)⟩,⟨⟨Z332,Z4103,Z332,Z332⟩,Z1076,(R u48 Z2025 48),Z3422⟩,⟨Z518,Z1247,(R u48 Z2228 48),Z3684⟩,⟨Z680,Z1445,(R u123 Z2635 123),Z3897⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,Z922,(R u98 Z1836 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z351,Z4146,Z351,Z351⟩,(R (R Z1151 u31 31) u55 55),Z2067,Z3495⟩,⟨Z546,(R u18 Z1290 18),Z2269,Z3761⟩,⟨(R (R Z748 u31 31) u47 47),(R u94 Z1534 94),Z2695,Z3921⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,Z966,(R u34 Z1906 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z402,Z1190,(R u34 Z2128 34),Z3561⟩,⟨Z597,Z1355,(R u126 (R u109 Z2363 109) 126),Z3799⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),(R u117 Z2783 117),Z3944⟩⟩,⟨⟨⟨Z302,Z4063,Z302,Z302⟩,(R u82 Z1010 82),(R (R Z1983 u47 47) u55 55),Z3321⟩,⟨(R u65 Z440 65),Z1217,Z2170,Z3619⟩,⟨Z647,Z1407,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z806,Z1746,(R (R Z2910 u119 119) u128 128),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3974,(R u65 Z24 65),(R u65 Z24 65)⟩,Z815,Z1765,(R u61 Z2919 61)⟩,⟨⟨Z314,Z4072,Z314,Z314⟩,Z1025,(R Z2006 u111 111),Z3333⟩,⟨(R u65 Z450 65),Z1225,(R (R Z2196 u47 47) u59 59),Z3637⟩,⟨(R u109 Z653 109),Z1425,(R u98 (R u82 Z2587 82) 98),Z3865⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3995,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2969⟩,⟨⟨Z340,Z4111,Z340,Z340⟩,(R u18 Z1095 18),Z2043,Z3452⟩,⟨Z528,Z1267,(R u48 Z2235 48),Z3716⟩,⟨(R u94 Z703 94),(R u61 Z1467 61),Z2665,Z3903⟩⟩,⟨⟨⟨Z177,Z4023,Z177,Z177⟩,Z938,(R u98 Z1841 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z378,Z4154,Z378,Z378⟩,(R Z1176 u95 95),(R u109 Z2091 109),Z3517⟩,⟨Z554,(R u94 (R u82 Z1319 82) 94),(R u109 Z2311 109),Z3769⟩,⟨Z755,(R u94 Z1540 94),(R u117 Z2736 117),Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4047,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z973 18),(R u34 Z1922 34),(R Z3123 u128 128)⟩,⟨(R u1 Z411 1),Z1198,(R u98 Z2145 98),Z3578⟩,⟨Z616,Z1381,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3826⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1666 1) 34),Z2859,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3979,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z827 u112 112),Z1777,(R u61 Z2931 61)⟩,⟨⟨Z318,Z4077,Z318,Z318⟩,(R u117 Z1053 117),Z2011,Z3341⟩,⟨Z486,Z1229,(R u123 Z2210 123),Z3644⟩,⟨Z658,Z1432,(R (R Z2619 u55 55) u59 59),Z3870⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z906 82),(R u34 Z1812 34),(R u126 Z2998 126)⟩,⟨⟨Z344,Z4118,Z344,Z344⟩,(R u94 (R u82 Z1113 82) 94),Z2056,Z3463⟩,⟨Z534,Z1274,(R u48 Z2242 48),Z3724⟩,⟨(R u94 Z713 94),(R (R Z1499 u95 95) u125 125),Z2679,Z3911⟩⟩,⟨⟨⟨Z187,Z4030,Z187,Z187⟩,Z950,(R u109 Z1880 109),Z3071⟩,⟨⟨Z387,Z4163,Z387,Z387⟩,(R (R Z1181 u95 95) u119 119),(R u109 Z2103 109),Z3539⟩,⟨Z558,(R u82 Z1328 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3784⟩,⟨(R (R Z773 u95 95) u111 111),(R u126 (R u94 Z1546 94) 126),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨Z261,Z4053,Z261,Z261⟩,(R u82 Z997 82),(R u98 Z1942 98),(R u126 (R u94 Z3221 94) 126)⟩,⟨(R u1 Z420 1),Z1210,(R u98 Z2154 98),Z3596⟩,⟨Z620,Z1395,(R (R u48 Z2461 48) u64 64),Z3831⟩,⟨(R u48 Z792 48),(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z836 1) 18),Z1782,Z2946⟩,⟨⟨Z329,Z4095,Z329,Z329⟩,(R u117 Z1065 117),(R u48 Z2019 48),Z3397⟩,⟨(R Z510 u66 66),Z1235,(R Z2218 u111 111),Z3670⟩,⟨(R u109 Z664 109),Z1438,Z2624,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z914 82),(R u98 Z1827 98),Z3015⟩,⟨⟨Z348,Z4141,Z348,Z348⟩,(R u82 Z1121 82),(R Z2062 u112 112),Z3488⟩,⟨Z543,Z1285,Z2257,Z3756⟩,⟨Z726,(R u126 (R u94 Z1530 94) 126),Z2691,Z3916⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4035,(R u1 Z206 1),(R u1 Z206 1)⟩,Z961,(R u109 Z1893 109),(R (R Z3092 u59 59) u64 64)⟩,⟨Z399,Z1186,(R u34 Z2119 34),Z3553⟩,⟨Z565,Z1341,(R u48 Z2344 48),Z3792⟩,⟨Z777,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z2778 u53 53) u62 62),Z3940⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1007 82),Z1958,Z3317⟩,⟨Z429,Z1214,(R u98 Z2161 98),Z3616⟩,⟨(R Z643 u45 45),Z1401,(R Z2538 u97 97),Z3848⟩,⟨(R u48 Z797 48),(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3988,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2958⟩,⟨⟨Z333,Z4106,Z333,Z333⟩,(R u18 Z1077 18),(R u48 Z2028 48),Z3428⟩,⟨Z519,Z1248,(R u48 Z2229 48),Z3686⟩,⟨(R Z692 u30 30),Z1446,(R u123 Z2640 123),Z3899⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,Z926,(R u98 Z1837 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z352,Z4147,Z352,Z352⟩,(R (R Z1153 u31 31) u55 55),Z2068,Z3496⟩,⟨Z547,(R u18 Z1297 18),(R Z2270 u112 112),Z3762⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 (R u94 Z1535 94) 126),Z2696,Z3922⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4042,(R u65 Z221 65),(R u65 Z221 65)⟩,Z967,(R u34 Z1910 34),(R u123 Z3100 123)⟩,⟨Z403,Z1191,(R u34 Z2132 34),Z3572⟩,⟨Z612,(R (R Z1363 u31 31) u59 59),(R u126 (R u109 Z2365 109) 126),Z3800⟩,⟨(R u48 Z781 48),(R u94 Z1643 94),(R u126 (R u117 Z2787 117) 126),Z3945⟩⟩,⟨⟨⟨Z303,Z4065,Z303,Z303⟩,(R u82 Z1011 82),(R (R Z1984 u47 47) u55 55),Z3324⟩,⟨(R u65 Z441 65),Z1218,Z2174,Z3620⟩,⟨(R u109 Z648 109),Z1412,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z808,Z1751,(R Z2911 u128 128),Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
