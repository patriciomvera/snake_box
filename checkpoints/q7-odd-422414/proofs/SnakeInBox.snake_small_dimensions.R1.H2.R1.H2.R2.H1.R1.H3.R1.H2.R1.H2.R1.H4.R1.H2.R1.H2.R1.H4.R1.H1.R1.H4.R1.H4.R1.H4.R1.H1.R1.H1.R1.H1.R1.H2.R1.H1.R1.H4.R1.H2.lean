import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (lf 88859811120682653817520134) (lf 16443482325) (lf 3211543)) (node (lf 1171471) (lf 62125695688721) (lf 6107521051) (lf 3539279)) (node (lf 47830433718279) (lf 175926222913568) (lf 1071983720075411622) (lf 9664225296)) (node (lf 1288047087694594062) (lf 1679437) (lf 7852679219) (lf 11678277678))) (node (node (node (lf 1543626759) (lf 126458199326806) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 122609976631495) (lf 3260709)) (node (lf 96216999387271) (lf 133602945163411) (lf 123160269340830) (lf 3490145)) (node (lf 118208171548823) (lf 1679561) (lf 9150666052579048063176) (lf 10201071640)) (node (lf 1318945) (lf 5436399631) (lf 16443662549) (lf 16241279011))) (node (node (node (lf 9740205152083120300038) (lf 131956428636256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11745452171) (lf 66526963769429) (lf 3522863)) (node (lf 7674566190327676371080) (lf 101717107957911) (lf 1013431976714764448) (lf 3309933)) (node (lf 48930482233367) (lf 127008023044231) (lf 1071986469458690218) (lf 12214255644)) (node (lf 35736342700049) (lf 123709085556881) (lf 942187) (lf 133052584837166))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 123709622493337) (lf 3547567)) (node (lf 12013723795) (lf 66524816023577) (lf 1941733) (lf 3473785)) (node (lf 1269787) (lf 15638012103) (lf 16040911023) (lf 95668115193886)) (node (lf 1368227) (lf 133605092909203) (lf 3285391) (lf 1597504)))) (node (node (node (node (lf 1204359) (lf 15704342595) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 1761367) (lf 3522841)) (node (lf 2080514063) (lf 97318524493969) (lf 53332555817037) (lf 3424599)) (node (lf 47832446984211) (lf 614467) (lf 66528037642313) (lf 123154966773776)) (node (lf 88521357615247) (lf 14027432139) (lf 134706483716275) (lf 1335360))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 999917878962176198) (lf 3211559)) (node (lf 711647915559436422) (lf 3557187605) (lf 1585320401323098192) (lf 3228003)) (node (lf 100615985488019) (lf 1876173) (lf 9150666052578913616040) (lf 10201284632)) (node (lf 53328528793629) (lf 183623811121166) (lf 66527500640313) (lf 100067235512366))) (node (node (node (lf 92919001325703) (lf 15436914790) (lf 92919001325703) (lf 92919001325703)) (lf 1053937981793255562) (lf 66526426767385) (lf 3359031)) (node (lf 7674638256168252833928) (lf 101167352135846) (lf 1859683) (lf 3441009)) (node (lf 84628054252200188107210760) (lf 1035945575395639430) (lf 1941613) (lf 14362001436)) (node (lf 88521357598865) (lf 132505178546321) (lf 16443613405) (lf 13087719478))) (node (node (node (lf 13624254603) (lf 136355548954736) (lf 13624254603) (lf 13624254603)) (lf 131403384971407) (lf 136904298930329) (lf 3293509)) (node (lf 14161436819) (lf 136901614182553) (lf 1612345848116297766) (lf 3219847)) (node (lf 50029725442067) (lf 15638143177) (lf 1657386792527921232) (lf 13087522846)) (node (lf 434217) (lf 5973385299) (lf 3449251) (lf 827456)))) (node (node (node (node (lf 1335435) (lf 16241279043) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 1540279456911474710) (lf 3359007)) (node (lf 3154239499) (lf 97318457376912) (lf 53332555767837) (lf 3211609)) (node (lf 47832446984199) (lf 1663171) (lf 132506789404841) (lf 131951059927056)) (node (lf 87421577519247) (lf 14832771277) (lf 134156727894194) (lf 737315))) (node (node (node (lf 10134610055) (lf 15435874394) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 999917878962077846) (lf 3195179)) (node (lf 783713206178758790) (lf 7852171285) (lf 123710025212121) (lf 3424615)) (node (lf 118208171532423) (lf 5839069255) (lf 59930564976683) (lf 128653061865496)) (node (lf 53328528793617) (lf 7583965261) (lf 1693419987324829752) (lf 117659421818926))) (node (node (node (lf 110512261243017) (lf 16108003440) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 119311441764505) (lf 3522871)) (node (lf 5570224147) (lf 1515577) (lf 8929260084949279064226) (lf 3539313)) (node (lf 119307817394325) (lf 7047028807) (lf 15906726093) (lf 1875996)) (node (lf 88521290481808) (lf 1080978823225868432) (lf 16376496348) (lf 12214640694))) (node (node (lf 11476885643) (lf 1071953480082833550) (lf 9150562459341049888920) (lf 3342663)) (node (lf 46731190542357) (lf 136351858360472) (lf 128108608413863) (lf 3383707)) (node (lf 10671579283) (lf 1663051) (lf 132507057856721) (lf 10604027934)) (node (lf 1876137) (lf 7852433429) (lf 3383707) (lf 16107044928)))) (node (node (node (node (lf 873787397950750854) (lf 14362034262) (lf 873787397950750854) (lf 873787397950750854)) (lf 8486322024707362447522) (lf 119311441748167) (lf 3490079)) (node (lf 3154370575) (lf 1466419) (lf 123160135106764) (lf 3318163)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 136905372803273) (lf 86871619387416)) (node (lf 999887088878043286) (lf 14832738445) (lf 2007157) (lf 15704342563))) (node (node (node (lf 13355901063) (lf 16643981402) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 66526963769431) (lf 3359023)) (node (lf 82209907429036952849072136) (lf 1396146674501828630) (lf 123710025179297) (lf 3228009)) (node (lf 7895918115861830975622) (lf 98531217821732469624815622) (lf 130307900334251) (lf 10603446300)) (node (lf 53328528777241) (lf 6510223377) (lf 136905574121656) (lf 15369355310))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 1360113478899417126) (lf 136903762043081) (lf 3440961)) (node (lf 10403094675) (lf 66524816023607) (lf 893029) (lf 3252619)) (node (lf 7969822190145161576596) (lf 5973286921) (lf 16175194343) (lf 16241279004)) (node (lf 319523) (lf 50033618214931) (lf 3187075) (lf 131953610063926))) (node (node (lf 15944059559947) (lf 62125695688749) (lf 51133398212635) (lf 3359055)) (node (lf 17044108140563) (lf 11946770586) (lf 1071984270166999238) (lf 10939924496)) (node (lf 10478164982626875817996) (lf 99740291233316286277107722) (lf 1085498367919390896) (lf 131951999451166)) (node (lf 30239724199943) (lf 14295916693) (lf 3326217) (lf 14362894422))))) (node (node (node (node (node (lf 155659) (lf 1876163) (lf 155659) (lf 155659)) (lf 100617059377319) (lf 14832803989) (lf 3375385)) (node (lf 25839664226315) (lf 62126769446957) (lf 12765561280206010400794) (lf 3227987)) (node (lf 47832447000599) (lf 1441187618644951072) (lf 1908841) (lf 13087408144)) (node (lf 1288047087694561294) (lf 6241755211) (lf 7718330451) (lf 12214255651))) (node (node (node (lf 2617368583) (lf 128657222615126) (lf 2617368583) (lf 2617368583)) (lf 2751782921) (lf 122609976631447) (lf 3309861)) (node (lf 96217938927759) (lf 16308920467) (lf 1843297) (lf 3514795)) (node (lf 100615582834823) (lf 1745097) (lf 9150666052579048063144) (lf 10201096216)) (node (lf 18144022470681) (lf 5033746447) (lf 16712114389) (lf 16241680498))) (node (node (node (lf 9740205152083657170950) (lf 133055940280416) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15772016811) (lf 66526426865689) (lf 3277107)) (node (lf 7674638247921714299016) (lf 101717107859607) (lf 1013431976714698912) (lf 3342701)) (node (lf 48932092846089) (lf 1035945575462789314) (lf 1071986469458493610) (lf 524316)) (node (lf 53328528744465) (lf 132505178579089) (lf 942171) (lf 136351119769646))) (node (node (node (lf 9597722763) (lf 133056611369066) (lf 9597722763) (lf 9597722763)) (lf 97318524510351) (lf 136903762026649) (lf 3178821)) (node (lf 14161207443) (lf 101717107875993) (lf 2007269) (lf 3506553)) (node (lf 17044376608787) (lf 13490512009) (lf 1080995317913796782) (lf 100066161770526)) (node (lf 1400995) (lf 963886882651390098) (lf 3293443) (lf 14362001472)))) (node (node (node (node (lf 1335431) (lf 15705071722) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 48934106587207) (lf 3244315)) (node (lf 3154255887) (lf 132503030849705) (lf 53332555816989) (lf 3473751)) (node (lf 30238650327047) (lf 680003) (lf 108807751488355205353373736) (lf 15369109520)) (node (lf 122606352326811) (lf 14832738507) (lf 134706483585203) (lf 1335363))) (node (node (node (lf 9597689991) (lf 15033172058) (lf 9597689991) (lf 9597689991)) (lf 11342766217) (lf 8191327264458147414166) (lf 3309863)) (node (lf 783705509597364358) (lf 7852171315) (lf 1585320401323098144) (lf 3309923)) (node (lf 118208171532435) (lf 1876181) (lf 1925227) (lf 123155503644696)) (node (lf 35736342749209) (lf 183623408467982) (lf 1693419988130267224) (lf 11677466670))) (node (node (node (lf 92919001391241) (lf 15704342629) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 103972048106303450790821912) (lf 3424567)) (node (lf 3422724115) (lf 101167352135830) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 84122774184073) (lf 1646665) (lf 13429720636300764741676) (lf 737308)) (node (lf 123705863954585) (lf 132506252353681) (lf 2007277) (lf 117659958689846))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 136903761928345) (lf 3342661)) (node (lf 7748434236364146507923) (lf 101717040758936) (lf 1612345848116068390) (lf 3244411)) (node (lf 50029859659795) (lf 14564270217) (lf 1657386792527921200) (lf 117658348077086)) (node (lf 434221) (lf 6241853525) (lf 3482023) (lf 1876032)))) (node (node (node (node (lf 1597579) (lf 16241942642) (lf 1597579) (lf 1597579)) (lf 127005338427527) (lf 1540279456911376406) (lf 3408159)) (node (lf 25840603750407) (lf 131953275027624) (lf 53332555702301) (lf 3359067)) (node (lf 84023517438318590189256710) (lf 1728707) (lf 136904835915977) (lf 133050571571216)) (node (lf 122606218076303) (lf 15906513101) (lf 134156727763122) (lf 1335386))) (node (node (node (lf 11208351879) (lf 15704342618) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 999917328870719638) (lf 3244331)) (node (lf 1187857) (lf 1499191) (lf 123710025212113) (lf 3457383)) (node (lf 118209782210711) (lf 6912925767) (lf 7181262891) (lf 131951596797976)) (node (lf 53330676293663) (lf 6510223433) (lf 136905641238745) (lf 11677679662))) (node (node (node (lf 900803498022609030) (lf 16242221170) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315234829) (lf 123709622509769) (lf 3350935)) (node (lf 3422773267) (lf 35737953558581) (lf 8929278099347788546210) (lf 3178869)) (node (lf 119309428072601) (lf 4899528713) (lf 16175177933) (lf 15435874332)) (node (lf 123156108132504) (lf 1728595) (lf 1958111) (lf 15369420854))) (node (node (lf 13624369291) (lf 1071952929991475342) (lf 9150593986187708924056) (lf 3375433)) (node (lf 14228299922) (lf 1466539) (lf 131407143526599) (lf 83572547584016)) (node (lf 10671579275) (lf 6107537483) (lf 132507057856689) (lf 15369224222)) (node (lf 15302197410) (lf 14564368595) (lf 3178761) (lf 16241279040)))) (node (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 119311441748119) (lf 3522847)) (node (lf 87420906365067) (lf 11289920812058490978322) (lf 15101321431) (lf 3375457)) (node (lf 118207768879251) (lf 1646787) (lf 136905372803241) (lf 10939990040)) (node (lf 999887088878043278) (lf 15906480269) (lf 13724904574675183108148) (lf 15704809578))) (node (node (node (lf 13356032135) (lf 15369764960) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 53332287348761) (lf 3440943)) (node (lf 82209907429036952849055752) (lf 1396146674501730326) (lf 123709890961569) (lf 3178861)) (node (lf 7896026202252887867526) (lf 127008023060679) (lf 130307900137643) (lf 286748)) (node (lf 35736342732817) (lf 7583965201) (lf 136905573990584) (lf 126455514972206))) (node (node (node (lf 1812062219) (lf 131956831289446) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 119311441666201) (lf 3473729)) (node (lf 12013707411) (lf 66524279136297) (lf 958565) (lf 3375481)) (node (lf 7969822186296669536392) (lf 99135754527527676485877768) (lf 16175194287) (lf 16643981340)) (node (lf 352291) (lf 102158438020455122562727954) (lf 3195139) (lf 133053121708086))) (node (node (lf 24740957921293) (lf 35737416622121) (lf 6241869851) (lf 3440975)) (node (lf 17044108140551) (lf 35737953509409) (lf 1071984270166999206) (lf 95667175669776)) (node (lf 1302559) (lf 129206375243915) (lf 1085498367650955440) (lf 133051511095326)) (node (lf 56628540203047) (lf 14832836821) (lf 3457297) (lf 737347))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874371) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 16443416725) (lf 3424537)) (node (lf 25839664226311) (lf 62126769446953) (lf 1810525) (lf 3342675)) (node (lf 30238650327059) (lf 1597507) (lf 66528037642343) (lf 117657408552976)) (node (lf 1288046537603203086) (lf 7315529805) (lf 7718330419) (lf 12215148598))) (node (node (node (lf 4764852231) (lf 131955757547606) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 118211661586583) (lf 3326245)) (node (lf 96217938911371) (lf 1089971177395601554) (lf 53332555800609) (lf 3539297)) (node (lf 118207768879239) (lf 1876169) (lf 8855486620552901755048) (lf 13087473688)) (node (lf 18144022470673) (lf 183623811153990) (lf 1117027414004498644) (lf 16643981347))) (node (node (node (lf 84122371432583) (lf 136354475212896) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 66526963769417) (lf 3309875)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 1013431976446263456) (lf 3285391)) (node (lf 84626873552489231146975240) (lf 963880284776317062) (lf 1062978719843958954) (lf 548892)) (node (lf 53330676293657) (lf 132506252353737) (lf 876635) (lf 12214337590))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 131403519221931) (lf 136904298930377) (lf 3195205)) (node (lf 12013756563) (lf 136901614297257) (lf 1892455) (lf 3539321)) (node (lf 17044376608779) (lf 14564335817) (lf 1974385) (lf 10603724830)) (node (lf 1466531) (lf 1089987672217763986) (lf 3326211) (lf 737344)))) (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 47834326425623) (lf 3391773)) (node (lf 25840603750411) (lf 132503030849681) (lf 51133398294557) (lf 3490135)) (node (lf 47830836371463) (lf 811075) (lf 136905372803303) (lf 126453501706256)) (node (lf 88521357582479) (lf 15906480331) (lf 133605898215603) (lf 1597603))) (node (node (node (lf 11208302727) (lf 827482) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 999917878962176150) (lf 3326247)) (node (lf 783713206245908618) (lf 3825639445) (lf 1585320401323032608) (lf 3342691)) (node (lf 118209782145171) (lf 1026937276964864194) (lf 7315742819) (lf 15369175064)) (node (lf 53328528793625) (lf 1712209) (lf 1693419988130267192) (lf 11677491246))) (node (node (node (lf 110511187435657) (lf 15705350250) (lf 110511187435657) (lf 110511187435657)) (lf 3020251149) (lf 123709622509781) (lf 3473719)) (node (lf 1812127763) (lf 101167352037526) (lf 133606435250403) (lf 3482023)) (node (lf 101715631349911) (lf 5436416071) (lf 16175177963) (lf 15033171996)) (node (lf 123705863954577) (lf 1080987069898653896) (lf 2007261) (lf 12214550582))) (node (node (lf 11476787339) (lf 1071953480082866342) (lf 9150593986187843240136) (lf 3162439)) (node (lf 15944596496403) (lf 136351858475176) (lf 1612345298024710182) (lf 3342715)) (node (lf 50029859659787) (lf 15638012041) (lf 1657386792527724592) (lf 10603937822)) (node (lf 10773348927599370633250) (lf 7852466261) (lf 3514795) (lf 15435874368)))) (node (node (node (node (lf 1335443) (lf 16643981379) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 1540278906820018198) (lf 3440927)) (node (lf 2080497671) (lf 131953275027600) (lf 15101305045) (lf 3391835)) (node (lf 84023517546404981246148614) (lf 1859779) (lf 136904835915945) (lf 136349106503696)) (node (lf 122606218043535) (lf 14027432077) (lf 1099011914909499570) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 16107044954) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 1777753) (lf 3309867)) (node (lf 18143082831881) (lf 31339772698647) (lf 123710025212065) (lf 3506535)) (node (lf 118209782145159) (lf 5839052807) (lf 131407546245347) (lf 133051108442136)) (node (lf 18143888220177) (lf 7583965257) (lf 136905641107641) (lf 123156980039726))) (node (node (node (lf 900812294115631238) (lf 16643981413) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 136904298930391) (lf 3375425)) (node (lf 5570453523) (lf 66524279136309) (lf 827491) (lf 3309941)) (node (lf 6789122479188201341064) (lf 5436416009) (lf 1080994218402152652) (lf 15704342556)) (node (lf 123156108132496) (lf 50033618231379) (lf 1949918) (lf 126456051843126))) (node (node (lf 13624500363) (lf 1450033) (lf 6241869907) (lf 3162443)) (node (lf 14228324501) (lf 1466523) (lf 131407143526567) (lf 9663905808)) (node (lf 86871821664394) (lf 7181393995) (lf 1085498367919587536) (lf 126454441230366)) (node (lf 1368103) (lf 14832804051) (lf 3211529) (lf 16643981376)))) (node (node (node (node (lf 2617319431) (lf 14362124374) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 122610110881991) (lf 3178789)) (node (lf 96216999387275) (lf 12282388627) (lf 15101321375) (lf 3440993)) (node (lf 87421443301511) (lf 1679555) (lf 132506789159081) (lf 95667712540696)) (node (lf 999887088878010510) (lf 8707854109071898132620) (lf 16712114419) (lf 16107044899))) (node (node (node (lf 7305658333200028598407) (lf 126458870415456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400875) (lf 66526426882121) (lf 3457327)) (node (lf 97317584773261) (lf 1396146124410372118) (lf 123709890896033) (lf 3195245)) (node (lf 7896026205551422750854) (lf 118210990497927) (lf 131407411962027) (lf 1335324)) (node (lf 53328528777233) (lf 62128917192721) (lf 136904768684216) (lf 128654538260526))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 136903762043033) (lf 3506497)) (node (lf 14161191059) (lf 66524279136281) (lf 1876195) (lf 3424633)) (node (lf 7969822190145161576584) (lf 14027399367) (lf 16040943847) (lf 10603487262)) (node (lf 417827) (lf 133605092925651) (lf 3227907) (lf 136351656640566))) (node (node (lf 13691363466) (lf 35737416622097) (lf 6107586635) (lf 3457359)) (node (lf 30238650343447) (lf 175926222979120) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 17044242358287) (lf 128656552321218) (lf 1085497268139327664) (lf 136350046027806)) (node (lf 88858040197222780681601030) (lf 16443449557) (lf 3522833) (lf 1597530))))) (node (node (node (node (node (lf 1138823) (lf 15436636262) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 9003002018649834406036) (lf 3490073)) (node (lf 25840603766799) (lf 62126769446929) (lf 53332555817045) (lf 3359063)) (node (lf 47830836371475) (lf 581699) (lf 66527500755017) (lf 9664413712)) (node (lf 88521357615255) (lf 7315628109) (lf 134706483716307) (lf 524323))) (node (node (node (lf 2617434119) (lf 133055269191766) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 122609976533143) (lf 3162407)) (node (lf 96217938911367) (lf 3825639475) (lf 53332555735073) (lf 3162467)) (node (lf 118209782161559) (lf 1745101) (lf 9150634525732254580904) (lf 117657945423896)) (node (lf 35736342749213) (lf 183623811153934) (lf 2039929) (lf 16644333688))) (node (node (node (lf 92918464454791) (lf 15435874405) (lf 92918464454791) (lf 92918464454791)) (lf 15771984011) (lf 66526963769369) (lf 3326259)) (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 1013430876934635680) (lf 3375473)) (node (lf 84628054252200188107210772) (lf 1035937878814244998) (lf 1071985919098699946) (lf 1597468)) (node (lf 53330676293649) (lf 123709085524113) (lf 207815348928602) (lf 12214362166))) (node (node (node (lf 11476770955) (lf 133057014022256) (lf 11476770955) (lf 11476770955)) (lf 96218744414351) (lf 123709622395033) (lf 3227973)) (node (lf 14161240211) (lf 136901614297241) (lf 1612345848116297798) (lf 3187075)) (node (lf 50029859676187) (lf 15638077641) (lf 62129722499121) (lf 10603749406)) (node (lf 1859747) (lf 1744981) (lf 3350935) (lf 15033172032)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (lf 100617059360903) (lf 1540279456911474758) (lf 3522845)) (node (lf 2080497675) (lf 132503030800529) (lf 51133398229021) (lf 3539287)) (node (lf 47832447049751) (lf 1630403) (lf 132506789404873) (lf 128652524994576)) (node (lf 122606352326807) (lf 13758980237) (lf 134156727894226) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 1876058) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 972895731106496662) (lf 3162411)) (node (lf 783713206245908614) (lf 7852204085) (lf 1585320401054597152) (lf 3359079)) (node (lf 100615985488007) (lf 1630279) (lf 7315742795) (lf 126454038577176)) (node (lf 35736342749201) (lf 6510223437) (lf 1693419988130136120) (lf 13087653934))) (node (node (node (lf 110512261177481) (lf 16107044965) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 136903762043093) (lf 3506487)) (node (lf 3422740499) (lf 100617260679318) (lf 8634112179769926238370) (lf 3506545)) (node (lf 119307817394327) (lf 5973286983) (lf 132507057873101) (lf 827420)) (node (lf 123705863905425) (lf 1008921229187940496) (lf 1941725) (lf 123157516910646))) (node (node (lf 13624270987) (lf 1071953480082866318) (lf 8265118743802991411352) (lf 3211591)) (node (lf 29139004497941) (lf 136351858475160) (lf 131407277777123) (lf 3416479)) (node (lf 10404368996933625331722) (lf 8560262142083443769480) (lf 1657386792259289136) (lf 123155906297886)) (node (lf 1384611) (lf 5973385237) (lf 3547567) (lf 15704342592)))) (node (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 122610110882003) (lf 3473695)) (node (lf 3154239495) (lf 131953274978448) (lf 15101305037) (lf 3539291)) (node (lf 87421443301523) (lf 696397) (lf 128108608430249) (lf 10200776728)) (node (lf 720663361889681550) (lf 15906611405) (lf 133605831098546) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 16241279066) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 66526426882133) (lf 3326251)) (node (lf 82209907429036952849072140) (lf 1396146674501828646) (lf 123710025179345) (lf 3539303)) (node (lf 6715326495144419672198) (lf 6912794631) (lf 130307900334283) (lf 136349643374616)) (node (lf 35736342732825) (lf 7584096337) (lf 136905574121688) (lf 11677769774))) (node (node (node (lf 900812294652502150) (lf 16644874360) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189316623) (lf 123709622509721) (lf 3408193)) (node (lf 10134659219) (lf 35737953558553) (lf 860261) (lf 3342709)) (node (lf 7969714099905612644488) (lf 7047159881) (lf 16175194347) (lf 16107044892)) (node (lf 123156108083344) (lf 63228026216531) (lf 3162371) (lf 128655075131446))) (node (node (lf 7453250302387237781643) (lf 35737416622125) (lf 6241869899) (lf 3342667)) (node (lf 1237015) (lf 1400987) (lf 127008828350631) (lf 86871082516496)) (node (lf 10478164982626875818004) (lf 6107521035) (lf 1085498367919587504) (lf 128653464518686)) (node (lf 30239724216359) (lf 16443416787) (lf 3260681) (lf 14362001475)))) (node (node (node (node (lf 4764803079) (lf 15369683030) (lf 4764803079) (lf 4764803079)) (lf 8486322024707295297670) (lf 122610110881943) (lf 3227941)) (node (lf 87420906365063) (lf 16308953267) (lf 14967038111) (lf 3473761)) (node (lf 100615985504407) (lf 1745091) (lf 136904835670185) (lf 100065759117336)) (node (lf 999886538786652302) (lf 5436432455) (lf 136905641320661) (lf 16107462768))) (node (node (node (lf 1122313) (lf 128657893703776) (lf 1122313) (lf 1122313)) (lf 10994736873683535806474) (lf 66526426882073) (lf 3506479)) (node (lf 6493974569610265067656) (lf 101717107957927) (lf 1013431976714764496) (lf 3244397)) (node (lf 1253401) (lf 127007083520135) (lf 1071986469458690250) (lf 11677319196)) (node (lf 53330676293661) (lf 132506252353741) (lf 1121530463204868280) (lf 131953073193006))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 136904298930389) (lf 3522881)) (node (lf 10403111059) (lf 66524816023605) (lf 1908965) (lf 3449251)) (node (lf 7969822190145161560200) (lf 14564270279) (lf 16040943791) (lf 10940039198)) (node (lf 811043) (lf 118211795902611) (lf 3260675) (lf 548928))) (node (node (lf 13691388045) (lf 62126769446959) (lf 6107586587) (lf 3490127)) (node (lf 47830836387863) (lf 175926222979104) (lf 1071984270166769830) (lf 9664200720)) (node (lf 1288047087694594070) (lf 112163810721930) (lf 1990771) (lf 11677319203)) (node (lf 88859811084653856798556166) (lf 14564368533) (lf 3162391) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eaa436c4d90a95 0x1bfa437c281050e 0x21be43786fb04fe 0xcb2438c3b70749) (w 0x21bc2b7487386ca 0x21de37886ae90eb 0x1bc430848798caa 0x5fc43ec65510f7)) (q (w 0x220636f863a90ff 0x141442248838d62 0x111c3974885907a 0x1952444c505110f) (w 0x111c399488b8de2 0x197a446c8691082 0x1b7c30a465f8bde 0x221c41e488f8d62))) (q (q (w 0x17b432e488790be 0x1b72448c6190606 0x225632c88938dbe 0x226618188978b5a) (w 0x226e36e86df0d91 0x13e244ec36508e5 0x116c196489f899a 0x2286378863888b7)) (q (w 0x1a72451c87b0db5 0x229e36e88a58dbe 0x22ae2d788a9895e 0x16aa456c1b3095d) (w 0x21ec34d48af8a0a 0x1b6a459c1831163 0x1bc434d48b58de2 0x22e643b86da916f)))) (q (q (q (w 0x22ee28288af09ce 0xb2a45ec5eb0d65 0x230616788bf8452 0x1922445c88b0c71) (w 0x8b429448b5916a 0x23161c488729187 0x186a463c6f10d8d 0x232e0c088c98bde)) (q (w 0x187c466c6d90d7d 0x2334333461f8a96 0x9ca333c3190a96 0x7ec12c48cd8486) (w 0x234614f82ca919f 0x1b1a469c5870a7d 0x9fc18148d59142 0x20d4245875691af))) (q (q (w 0x18f4366861691b3 0x2376121876091b7 0x237e18883150a7d 0x21d2470c1250861) (w 0x6bc38448758a0a 0x122c3a448e38366 0x12b421c881911cb 0x15ba473c1a1095e)) (q (w 0x1b1c18184af0b52 0x62474c6550d36 0x672475c1e50546 0x4cc0cf48ed839a) (w 0x23c616c82b691df 0x23ce1ae83650861 0x150a47ac8c70d5d 0x60247bc26f00de))))) (q (q (q (q (w 0x195417f48f991b6 0x18e42f8c5f111f7 0x6b407e81828c73 0x23fe2a6857491fb) (w 0x164a480c45d0b79 0x21f40c149038b3a 0x1312483c301120b 0x14642db490988ce)) (q (w 0x2436090819c9217 0x62487c1210331 0x55a488c7f90f1e 0x1a82489c4570242) (w 0x245e32e89158d46 0x1b3433e4919895a 0x24761e284c49237 0x18fc48fc6a30cfd))) (q (q (w 0x248e2f4864a9243 0x1a4a492c8b10959 0x1e4c00c46938de2 0x246418047938ffa) (w 0x1f843c480189233 0x1e5440080188f13 0xc642f3866a8f2b 0x125419649278c4a)) (q (w 0x114422d4929892e 0x18f62f5863c88b7 0x244a495c65b04ba 0x1bc432449138396) (w 0x24be45a82ba925b 0x1952498c8950b5d 0x24d615d8933925a 0xaec49bc5ed0c9d)))) (q (q (q (w 0x138c2e849398c32 0x1b7c344493b89c2 0x104c49fc615127b 0x250e37886869283) (w 0x248c30a49458db6 0x15bc2f786d0928f 0x186449b82bc9293 0x1f243c280189297)) (q (w 0x17be2f78640929b 0x20a24a7c93d0cf5 0x25463f187cb05b2 0x1f3c3e584390fb9) (w 0x25564a1869a92a7 0x7ca4abc5ed0c31 0xb644224959845a 0x12b24adc7cf0fce))) (q (q (w 0x624aec5ed0d42 0x17b431f495f82e6 0x190a2f6c61904ba 0x1786310829b0bc2) (w 0x188640f878f03e5 0x18924b0c6630631 0x66a2f3c1ed0bce 0x45c0cc4625814a)) (q (w 0x16742dd496382e2 0x259e24d85d492cb 0x257a4b4c56f0fe1 0x25623c7c78f0ff2) (w 0x7842dd85bd09c6 0x25ae271859092bf 0x1b417c496d89ba 0x974450869a92df)))))) (q (q (q (q (q (w 0x624b9c4ad12e3 0x1e163e4878512c6 0xb3a4bac9170601 0x1e4a4bbc1e103ca) (w 0x9b24bcc17302e2 0x2940cf497b8486 0xc4c219497d82e6 0x90c2a1497f861e)) (q (w 0x187e30f81ec9303 0x15024c1c59d0b21 0x24ac1804985899a 0x26263788678930f) (w 0x26361d4898b8d36 0x1a524c7c3c51251 0x263c3bc46958dde 0x1ac4275498f8ee6))) (q (q (w 0x264e2ce85b69323 0xcb449483bf0985 0x26563f087eb0fe2 0xea44cbc91b0c2d) (w 0x17a62f489909333 0x13fa4c8c5530af1 0x192a4cdc2070a22 0x100c079464b9102)) (q (w 0x1d844cc81829103 0x26764a081829333 0x9ca4cfc6df0cf5 0xc5428049a18482) (w 0x141427549a3861e 0x269e4488182934b 0x26a63c087af0031 0x25de4bf89770031)))) (q (q (q (w 0x20aa4d5c0d91101 0x163a4d6c74d02ce 0x9ba4d7c4dd09c6 0x236c0c149b18482) (w 0x78410d49b384ba 0x15dc1b38526936b 0x138c2dc49b78af2 0xa7416549b989be)) (q (w 0xda42bd49bb8232 0x17ac36549bd86ca 0x1ec421c87c2937f 0x270e13e83029383) (w 0xa4246ac8d50ad5 0xc4c21549c5845e 0x7ec418442b861e 0x192c12f49c78f9a))) (q (q (w 0x272637385d68c97 0x272e0f680050c3a 0x1c1a4e6c5030b59 0x16ba4e7c979013e) (w 0xffc07949d1888e 0x275632a830093a7 0x275e12d888b0601 0x175e2ec85d70009)) (q (w 0x176609781290031 0x22d615d88b50b61 0x276616b82d90e6d 0x1eaa10cc1e10431) (w 0x16ba4edc7a905b2 0xb744e849dd85ba 0x277e0fd84ec93a3 0x13460f384dd09a1))))) (q (q (q (q (w 0x151a4f0c5eb0c99 0x15024f1c07100e6 0x151a4f2c23d0a92 0xc0a4f3c06d00de) (w 0x14142d849e985b2 0x27b62a6854093d7 0x196a463c8c70cf1 0x16642e845eb8bd6)) (q (w 0x27c6121826e93df 0xc0c2f5c5eb0d95 0x27d62a685d093e7 0x96a4fbc2d90ec9) (w 0x24cc15c48d591aa 0x27ba4fdc2ff13f3 0x89c13749fd8a92 0x1ace4f086b293ff))) (q (q (w 0x139a4f0c1fb056d 0x1b9c33a4a018a06 0x280e2bd87f08ceb 0x28163df827d0e21) (w 0x2812503c25504fe 0x250c3634a0590de 0x282e16e87f49413 0x16b2506c6df0d61)) (q (w 0xec219492f925e 0x8cc2934a0f806e 0xcb2508c5750af2 0xcb2509c44d08a6) (w 0xfd41964a1588ca 0x286621f85ae942f 0xaea50dc92d0d8d 0x1492359c4eb0d66)))) (q (q (q (w 0x28762db85bb046e 0x190250fc24504e5 0x8a44da46419292 0xb3c510c2cb1293) (w 0x1c9438d80189447 0x2896364856e8e37 0xc6400289c90cc5 0x15842af84ce9393)) (q (w 0x10b41fa84c0944f 0x7be0f780189453 0x66a515c3c50659 0x13242c84a2d8136) (w 0x28c614f82ce945f 0x231626188c50981 0x7b2519c29f05f1 0xff42e84927924e))) (q (q (w 0x1ea416b871c946b 0x28e60fd872e946f 0x66a51dc51f0b6d 0x133a51ec09b039a) (w 0x13c19644cf89ba 0x25d42554a3f83e2 0x290e1de84ae9483 0x1b3a522c49d0331)) (q (w 0x8a40f94a478d46 0x292614f82cb059e 0xcbc3e184550861 0x19e436583a910ea) (w 0x195432d86f10d9a 0x1efc50283bb0606 0x17542ae85570f76 0x1ea451b81030f62))))))) (q (q (q (q (q (q (w 0x1ef40cf8a490102 0x1ecc2e185c50f82 0x72c37d871d0f56 0x127452281a1039a) (w 0x291607b87810f72 0x2592470c45b11c1 0x28dc16c87c308d2 0x1cfc0dd89fb05a2)) (q (w 0xa6414f87a90f56 0x91c51e82f90df6 0x17143de85c30f82 0x258a522ca45093a) (w 0x1eea524c49d0396 0x10ec2554a4b8666 0x147c22c85b6949b 0x16dc11b85ba949f))) (q (q (w 0x24ce499830294a3 0x17840f64a538572 0x160615585810bc3 0x29561c883990185) (w 0x10424c2c55d1309 0x12aa52bc17f127e 0x5fa52cc17f1162 0xa7c2cb4a5b81fe)) (q (w 0xdcc1bb89c894bb 0x2986266858e94bf 0x298e15c89470305 0xbfa532ca5103e5) (w 0x16642d54a679262 0x29a627c858f0a06 0x29ae2098955095d 0x2722462c5d31189)))) (q (q (q (w 0xcb2536c3d907aa 0x15ea537c46708c2 0x16c413a8a718a06 0x2852539c2e10606) (w 0xefc5154a1588be 0x22c645884ae9457 0x22a42d84a758302 0x15a454c505088e)) (q (w 0x15e06480c50056 0x6724ffc9ff04e5 0x291c3504a778392 0x29e614f8590948f) (w 0x12b253dc3b70ad9 0xb7c0f64a7d876e 0xc0417f82850506 0x2a062e5858e94ff))) (q (q (w 0x15041a2832307c6 0x1402541c4cd0ba6 0x1ee43c084f912b2 0xcb24acc4cd0ba6) (w 0x108419d858f0b42 0x151c1bd89591506 0x13342e987af0f72 0x2a0e1238959801e)) (q (w 0x3f421784510e39 0x193c15c4a8581ee 0x181c2c986a30532 0xb74217814907fa) (w 0x2a1438e8137088e 0x164a303c7a90ec2 0x1e040f94a878532 0x173c2034a898f72))))) (q (q (q (q (w 0x1144217814b0b42 0xd1c01f800f0c0e 0x1eaa0a5c7af1506 0x12840a584078366) (w 0x5220a5c7b50ec2 0x1a1c0d086f10c06 0x40c04d8413032e 0x1c7409d805305ba)) (q (w 0x1ec401f87a9001e 0x7240cb4053893e 0x262c1d244518136 0x12c5444607895e) (w 0x181c1dc86fb1517 0x1ec419985a71382 0x1a32546c7bb093e 0x24de20982b9126e))) (q (q (w 0x1eaa547c04b03e5 0x2a2c37d8a91838e 0x27041998053151a 0x1ed40a5849f0f62) (w 0x14e2d38a830f76 0x180c0a481ab0f55 0xb7420986870de2 0x43c01f871d087e)) (q (w 0x61423f84148297 0x19f436686170d16 0x2a3c37d80890756 0x1ec408783330296) (w 0x14c24e849b0ec2 0x2a0c3dd87b90f02 0x1cfa029c7a90f66 0x1a6c255814b8916)))) (q (q (q (w 0xa6415c86490de2 0x10d41fe81ad0b26 0x3f424d842f0f6a 0xae42cc8a868c07) (w 0x1b6c32785af150f 0x1a1c34686f10d46 0x1ec4199843f0826 0x1d8409b80fd0c06)) (q (w 0xb7454187bb001e 0x1da301c7a90e3a 0x1bec2bd8539017a 0xee43df858f032e) (w 0x16642818081075a 0x16c41d583a510e2 0x1b7c36d867b13a2 0x104c34386890de2))) (q (q (w 0x1ed4199843f0206 0x127c24e87b10276 0x174c38e82dd0c06 0x1ea454187bb001e) (w 0x65e2f88610817b 0x1cfc0b385f182fe 0x1ed420387ab13b6 0x1ea424d8a8b950a)) (q (w 0xe944cb817e951b 0x1cfc1d68167034e 0x55c20187ab098e 0x265c1d5440388c2) (w 0x73c37d80890306 0x43c19984030342 0x2a343d884a1027a 0x1eec3d4800f0ec2)))))) (q (q (q (q (q (w 0xd1c3d980bd00a6 0x181a029c7af1506 0x114437d83b91522 0x1efa201c49d0f6a) (w 0x19ec4388a8d8a9a 0x3dc20986890dbe 0x1ed419989c10806 0x14c24f849d0f62)) (q (w 0x1eec3d78347017a 0x14e2d387b31506 0x1b6c3278a8713a1 0x1a1c34686f10d46) (w 0xccc21f81030826 0x127c24e87b10f6a 0x1eec38e860305ba 0x1d8205ec7a91506))) (q (q (w 0x1ea424f849b1516 0x1ebc54183470f66 0xeec2bd87be8807 0x1eaa301c5d3075a) (w 0x8c43018999035e 0x1bec02a80890472 0x1d843dc8781151e 0x2a2e4a382b8950f)) (q (w 0x59c0d3829902fe 0x10143d5873f0b26 0x2a3e0ae815705a2 0x2244d3854d1409) (w 0x73c37d87ab13b6 0x11845438a8f0342 0x1d84250813d021e 0x1ecc05e87a9001e)))) (q (q (q (w 0x1ec419987af068e 0x2a1e54187bb0806 0x1eaa547ca9114d5 0x1a6c2558a91837e) (w 0x1a1c39f86f10916 0xccc22880f70826 0xea2228c49d0f6a 0x19ec1ad84af016a)) (q (w 0x1bc436f86730d36 0x132c27386af0d62 0x178c28386990d56 0x424088800514be) (w 0xee454783b90666 0x1ed44e084510df6 0x1ec41998a87093a 0x169c02980bd0806))) (q (q (w 0x15fc3db877f0f5a 0x1ea402c83e70a56 0x1ebc54183470f76 0xb4415c40538f66) (w 0x1ad427385030b72 0x104c34686a30c9e 0x2f614c87a9016b 0x2f423181030e39)) (q (w 0x10d422787b10666 0x163c2c984c914ca 0x1ea43dc87810b3e 0x229425540bd8f76) (w 0x14c3e141098d12 0x5fa029ca83017a 0x113c532435b9162 0xedc2b444038b3e))))) (q (q (q (q (w 0x15343df850508a3 0x152430886f10d8e 0x19cc203817e8ce7 0x1ed454284030f86) (w 0x1e0424f849b0ec2 0x2d2201c7bb0f72 0x10d4231871d0206 0x167c2c9829914ca)) (q (w 0x1ea43dd87b90f02 0x19ce4a0817e816b 0x5ec2504689821e 0x1d824a0c4a3114b) (w 0x2a324a0c94102e6 0x2a1635a84e70a0a 0xe941d68495098d 0x10d421e83d914be))) (q (q (w 0x104c20a80950342 0x19fc346818502fe 0x43c54286a30c32 0x1ed424e87b30ec2) (w 0xccc05a87c31282 0x1dfc3d684030f62 0x5843d483e70f6e 0x14c03885470992)) (q (w 0x1eec3d783470ba6 0x91c51940539506 0x82c28884fa816b 0x18662d0858e8807) (w 0xecc2574941899a 0x2a1e14f85929507 0xa7c546c5a10b25 0x1862029c053151f)))) (q (q (q (w 0xbe2029c0530a6e 0x1ebc47585970a72 0x14dc0728a8c8a6f 0x1e043d780530032) (w 0x167c54380bc80a7 0x82417182cc817b 0x127c20387608a6f 0x2a4e24d87b5151b)) (q (w 0xedc2558a470ad1 0x15343df814b0a0a 0x1f40614a958a92 0x1efc37d81f3051e) (w 0x12b41d683b70772 0x1a843dc87810296 0x163c2648a850d46 0xcbc01780350b42))) (q (q (w 0x111c38e8125085e 0x1ed45498a95086a 0x1c193849b0f66 0x8240f94a9380a6) (w 0x19ac18c4a979462 0x2a660ac871c8cd7 0x1e0425085d9152d 0x128c00387af0f72)) (q (w 0xa3c0f945d98f52 0x1bec04f8045018e 0xedc1dc871d0f7e 0x104c2548103075a) (w 0x684351868d0d42 0x1ee43c08a95150a 0x163c264814b0666 0x1ec43d984a10b42)))))))) (q (q (q (q (q (q (q (w 0x1f0c4e085d90946 0x2a1426486188bb3 0x11403e80c08c33 0x20404486fb039e) (w 0x297c1d283ab075a 0x10f421f83d90e3a 0x19fc3468413082a 0x1ea408786190d46)) (q (w 0x12743d98761151e 0x1ec419985d90f6a 0x1eb405e87c31526 0xf9c19387b70efe) (w 0x1eec029801b000e 0x2f601d84fa80a7 0x1eaa029c94100a5 0x49c38e45d985c2))) (q (q (w 0x139c45c85b08c33 0x19fe3dd87bf0a0a 0x12ac324c8b70c91 0x1eac4ed81b30572) (w 0x15c42db48b78f52 0x163c29a85d49283 0x40c0e28a6a951f 0x15a447a84e69527)) (q (w 0x2a5628283b711eb 0x2a3a54bc6a30d19 0x91c4754a8f8b42 0x14e0298a8e9537) (w 0x2662547c1cf0989 0x1bec3b08089021e 0x6840e781cb075a 0x10a24ccc4c1097e)))) (q (q (q (w 0x226c2b44a9d868e 0x1eec3df8505115e 0x2a7e32f82fe9137 0x6840cd4aa18d4a) (w 0x194633086509547 0x10b24ccc9990e39 0x226a552c4290072 0x12a244dc7bf076e)) (q (w 0x2662553c569148e 0xaf24ccc435087e 0x2a9454e4aa98ca2 0x2aae21a8428953b) (w 0xcb2556c2e50b79 0x1ebc0298aaf8aa2 0x115425f40538f72 0xb2c01b89b49563))) (q (q (w 0xfdc50e4ab38592 0x154419683f3156b 0x2ade02987af0f72 0xccc2b48a09081d) (w 0xf743d889c1076e 0x1f0c2828551065a 0x1ebc3dc87bf156e 0x1eec02983d30a92)) (q (w 0x2ae62a687b51413 0x5fa55dc333081d 0xe4c25f4abd821e 0x2b061968abf872e) (w 0x2ad61968a151569 0xfdc1fa8941097d 0x2adc2a7832d142a 0x2ae402987af0f72))))) (q (q (q (q (w 0x1a9c37386629283 0xfd425f46638632 0x1ee43d7832d07e6 0x2ade0298ab90aa2) (w 0xdcc265843d0cc5 0xccc1d288f5081e 0x1b34378868b0cf2 0xeb42b486cb0d8e)) (q (w 0xf743d987b1156e 0x14142a8832d07ce 0x1edc3bf87ad0f7e 0x14ac2bf87af0f72) (w 0x1f0c02983d30a92 0x1752365c7bb1282 0x1b2e36589418aae 0x166c33486990da9))) (q (q (w 0x14142734ab78632 0x131c0e786fa9573 0x198a301c3ad0c06 0x15a426583b1076a) (w 0x1bc435186c7150a 0x1dfc3d686870d1a 0x14142a4852b0f6e 0x15ac13a86028d1b)) (q (w 0x8bc1664a858ad2 0x180c0fa82931587 0x19e435783a509d6 0x1ea454286c70de2) (w 0x41c087871d14be 0x10f421f80f7021a 0x1414346840f082a 0xfcc1fa87c30a42)))) (q (q (q (w 0x15441968ab507ce 0x1ee43db877f0f5a 0xf4c2a4857f0f5e 0x1d843d987bf00a6) (w 0x126c3d88333093a 0x1eec3658a090f6a 0x8a42de41078a9a 0x13ea086c51509f6)) (q (w 0x2992301c5150416 0x15442ce832d07e6 0x1b2e2ae85d48d1b 0x1a340294a09820e) (w 0x1a363c087b90f5e 0x13e427d803b0689 0x13e44618500956b 0xedc28185689187))) (q (q (w 0x1a1c37886c7156a 0x10843d889c1081e 0xf4c2a487af1412 0x230c19787bf00a6) (w 0x41c266855d0d1a 0x10645604a098f72 0x1ebc3dc842107ba 0xbcc2a34ac180a6)) (q (w 0xc9c1fb837f0b22 0xd14003800907c6 0x230c02987af1582 0x41c266855d0d1a) (w 0x1a3650487b50f72 0x133455a851103e5 0x153c19683dd0aba 0x1ebc3dc87810d1a)))))) (q (q (q (q (q (w 0x163a029c10700a6 0x28dc17f41078b3a 0x1a8c32e829f0f56 0x12a439f86a10372) (w 0x16742e88593090a 0x10d43df83b700a6 0x1ebc54e845d0e3a 0x282606f82f88d1b)) (q (w 0x2a72560c59d0ba1 0x1ebc34687b508aa 0x1c7407e835a8d1b 0x10d422e81a902ce) (w 0x1ee42ce8a1d0e7e 0x1ea42ce8a86958b 0x1d843d983b7158a 0x1a3424d849f0f6a))) (q (q (w 0x11f4207468d8f7e 0x1bc433c868710e2 0xccc1db84a90d36 0x125c21a87b30f6a) (w 0x16745608a1d090a 0x1ec43dc87af065a 0x1eec02987bf0d1a 0x2b1611685248d1b)) (q (w 0x2b1e20980ff0e39 0x255620989550951 0x10a4219812708e5 0x2b2e33483189593) (w 0x2b362cc84c90b1d 0x19ec254847710e1 0x1ac437886df0d36 0x2892567c3b70d5e)))) (q (q (q (w 0x152c36f8a2584a2 0x16ac44d86bb0dba 0x163c35385990dce 0x1dfc3d684c90996) (w 0x1414295857f0f6e 0x152e3df83b70f76 0x12a435dc4850ba1 0x1abc2cc86f10d36)) (q (w 0x1eec28284e71176 0x27ba568c7bf076e 0x1b6c25488af090a 0x1a7425449ef8d36) (w 0x16ac36e814b0dbe 0xa6445b4ad38b32 0x1d8456985930296 0x10cc56480f70242))) (q (q (w 0x11cc2a58ad1065e 0x1ed454e83b7086a 0x1ebc196838100a6 0x1a343e185050f72) (w 0xbfa45bc7bb0f7e 0x1cfc3d582e1036e 0x1c7436e86df0cb2 0x2a7421a84570b56)) (q (w 0x22dc49485d10b32 0x14143dc87af00a6 0x1eec3df868d0f86 0xccc2a58ad0916f) (w 0x1eec0298ad39382 0x2b563d887c30702 0x150417f81a11189 0x196417989db0a8a))))) (q (q (q (q (w 0x132436f859714ba 0x1ee42d588bb0dba 0x1b763d585050f5e 0x21d4462c5eb0601) (w 0xf040d08ad790de 0x10d425f84c1075a 0xccc2cc87ab0dba 0x2b543da89290ba2)) (q (w 0x14c3d988b70f62 0x1ee43d7832d0f76 0x1b763df868d0f86 0x110445bc2510ccd) (w 0x27bc2b4856f088a 0x14143db87ad0d8e 0x2b564ed82fe93df 0x1a8c07b865d1462))) (q (q (w 0x59c0d486a102fe 0x52c39f87ab0952 0x14142a584e903ea 0x27bc37886af0c22) (w 0x1efc3dd852b076e 0xdec12385428a97 0x10bc092811b0032 0x1aac26584e7065e)) (q (w 0x1c7418c86690d32 0x10d422384450882 0x1e043bf87ad0a96 0x14142bf87af0f6e) (w 0xedc4f786f10d5e 0x14ac3dd83810f7e 0x127c3da87610f66 0xdee2e987c30936)))) (q (q (q (w 0x1f0c1c08ad30f75 0x15022a5c37b0f62 0x2b4e264859705e6 0x69c53f4ad99176) (w 0x1bc432a873f0f56 0x1aac26584e70d5e 0xc6433486990c46 0x166456c843d086e)) (q (w 0x1d8419989290ba2 0x1eb42a587b5093a 0x14ac2bf87b70efe 0x1efc3e185050702) (w 0xdec3d885d30f76 0x1ebc196868d0dba 0x25041bdc0530f72 0x15d428d81f28a97))) (q (q (w 0x19a62ab8ac10722 0x2241d3898b0959 0x19a2346c3b90362 0x1ebc19680530f02) (w 0x1cfa334c37b0f72 0x11dc1d346af82ce 0x19f453fc4ad0dbb 0x185c37886cd0d36)) (q (w 0x22435781810c22 0x184624f87610362 0x9c1ec83d514bd 0x13b41d2840f0a0e) (w 0x1ad433c868709ce 0x1a8434d86a30de2 0xf6619984a912aa 0x18443d889c10296))))))) (q (q (q (q (q (q (w 0x14fc3da86fb0992 0xeb41c48a2b0786 0x152c33487c31422 0x14c3db877f0f5a) (w 0x1ee43d7832d0f76 0x6021bdc37b0aae 0x152e33e86cd0c2e 0x12ba308c0890752)) (q (w 0xdec3d94669931a 0x2b041fd8a6486f7 0x167c02987b90f02 0x43c15c467986f6) (w 0x1a1e2d0837a8cfb 0x1eaa378c5571421 0xfec2e8498d95aa 0x2996343837b00a6))) (q (q (w 0x12543da89c115a1 0x163c26487c30ba2 0x1eec3d883330aae 0xdec02987af153a) (w 0x175453286870cf2 0x299655084aa8d0f 0x150429f807506fd 0x1eec55c87be95ab)) (q (w 0x276c170861895b3 0x267c35846198f56 0x1efc56c88710d63 0x2b6e24a85d0933f) (w 0x13245684add8b42 0x2b463dd83330b1e 0x1dfc3d686bb07b1 0xeb43d986bb8f6e)))) (q (q (q (w 0x1ed44e08ad11422 0x1f0c3dd87b915b6 0x163c26487b10ba6 0x14c1bd86790d0e) (w 0x10ba568c37b0b42 0x2b640bf832f01ee 0x1a8c33086b50c36 0x6a425686a10d4a)) (q (w 0x1abc24283fb0e7e 0x186e3df83b70ba2 0x1a8c32e829f1319 0x174424284ad0d42) (w 0x186c50883ad080e 0x1d843e187b90b26 0x1ecc56a84c90b42 0x2b4424d849f0f6a))) (q (q (w 0xc9c33c86870ba6 0xdee02987af06f6 0x21c230dc9290ba1 0xbcc2cb46798666) (w 0x14c1bd8985099a 0x1a1e1d684ae86f7 0x186a350c50d0ae9 0x1ebc029837b0b0e)) (q (w 0x1ac0ce46a38f72 0x86a4c6c5d30332 0x86e16582cf0452 0x16c4568c945081d) (w 0x86c3d489db1332 0xf8c282800901c6 0x2b041fb858b0f86 0x1ec419989290c36))))) (q (q (q (q (w 0x14c3d787b90f02 0x174c3dd837b07a6 0x299a10dc5570f7e 0x125c196478185c2) (w 0x1ebc1bd821b07ba 0x2240c049998f72 0x1ebc2c5861a95bf 0xcbc1d44ae18f72)) (q (w 0x2b9616b830295c7 0x2b043e18ad70f55 0x13041d683c10342 0x1efc2e987bb097e) (w 0x6dc3c04ad78aae 0x1f0c38e87ab0e7e 0x2b5c21a845508ae 0x266457085910b32))) (q (q (w 0x1ee410d83dd065a 0x1a8c1bd80530f5e 0x1a8e04486fa8437 0x1ee419683f70c35) (w 0x26661bd80530f5e 0x3ca268c31509a1 0x79c26740db81b6 0x85e0f08216899f)) (q (w 0xf8a10fc1e1043d 0x138c2d243e38626 0x134e0f384d28b4b 0xd0a1a4c30f0691) (w 0xc3c1a24343861e 0xa960f282a4868b 0x9221f2c31307c9 0xc441bf424983c6)))) (q (q (q (w 0x8760f0821c86ff 0x15521a3c30f068d 0xc441be455589c2 0x148e26f852286fb) (w 0x1492290c4df0a41 0x137c294452589be 0x149e26f85268a53 0x2ac2513c1e7144d)) (q (w 0x136c2cd4ab18936 0xce618383388b37 0x8fa1bcc30906f1 0x135c285423f83b6) (w 0xa6e0ee829a8a17 0xf6a0fec1d903f9 0x76410043db8616 0x7fe0ec81fe8403))) (q (q (w 0x28f20efc1df0995 0x29450f44cb893a 0x14de0918536943f 0x29124c7c769131d) (w 0x136c2c04a3d82e6 0x29161848a5e8b03 0x2a4a52fc30b14d9 0x10e41ec4a6d8876)) (q (w 0x178e2f1800487b3 0x122f2c5e50009 0x177400245db8bb6 0x162ef80048bbb) (w 0x7b22efc61d03d9 0x199418c41ed8c46 0x187637585c68633 0x18322e3c6ed0b8d)))))) (q (q (q (q (q (w 0x1b7c302460d8dde 0x17ee36685fa8c0b 0x18222fec6610bf9 0x198430746098cc2) (w 0x188e37386a68c1f 0x17fa330c6e70cd9 0x1b9c31345ff8dce 0x18be373862e8c4f)) (q (w 0x18c2332c6e90d79 0x1ba42ed46318dd2 0xc6637483188bb7 0x1a0a336c6d90d51) (w 0x1b6435c46838db2 0x177636c85dc8d4f 0x122fbc6c50bed 0x1a642f140058d8a))) (q (q (w 0x1a6634c8aca8bc7 0x18b22fcc6530bf1 0x194c31b462d8ca6 0x191e32986468c6f) (w 0x622f2c6530bc9 0x79c00c41e183c2 0x78e0f1801883cf 0x620f2c1e50031)) (q (w 0x1d7c00c46538f16 0x1ae63cb80188d53 0x6235ec7a30031 0x1cf400c46c58f3e) (w 0x1b663d380188d9b 0x6236fc79b0031 0x2c0f940198df2 0x4600881f28017)))) (q (q (q (w 0x7ca00ac01503e5 0xc340ef41f38f1a 0xc5426741df89aa 0x134e26e84d289ab) (w 0x79a373c4dd144d 0xc1432941e7862a 0x7ce40181f28ca7 0x1aa2374c55f143d)) (q (w 0x201c35c46a98ed2 0x1af640986bc8d73 0x1b32362c80f0d89 0x205c36c46cd8e8e) (w 0x1b7e40586de8db3 0x160200cc7030031 0x1ebc30d458183ba 0x1752375c0530f72))) (q (q (w 0x10dc34c46ed8436 0xf0443a4437887a 0x159c542443d875a 0x1b2438e8301074a) (w 0x283421f865f123e 0x2b6445d86b70d6a 0x141424d87b10666 0x22ba2b3c7bb0f7e)) (q (w 0x1aac0ef46ef95a2 0x1bbc21a84370ace 0x1eb43db87bf0a42 0x1eec24d87b10666) (w 0x1eac0d38a110f86 0xe241c5859d0e7e 0x16642c3853f06e2 0x14ac2bf87b90dd6))))) (q (q (q (q (w 0x86c1c083d300a6 0xdec4cc849d0ec2 0x1486365821b8dda 0xd14280822d0029) (w 0xdfc19383e30012 0x1d4290849b156a 0x13344c2855d0a7e 0x1ebc029837b0436)) (q (w 0x17143d9421b8f72 0x86e10d85218f7a 0x26d22b3c5c50f79 0xd41a3402d805a) (w 0x1bb601982ce8dd7 0x1be6008800b03c9 0xb3a39ec3970af1 0x38c511475f9292))) (q (q (w 0x92417c478b8012 0x1e5e00780e70f1b 0x15b23cdc65f0601 0x19123cfc3010bd6) (w 0x251420846458bc6 0x59c55e47a38b5e 0x200e2a98a108f4f 0x26662c883f70b2d)) (q (w 0x175250fc54b0755 0x155456d4a2789e6 0x4bc09481e6950b 0xeec4df856c9527) (w 0x2b4607183e29597 0x92256bc2150599 0x22542d84adb80da 0x140c573c30315c3)))) (q (q (q (w 0x2ba62bc857504ea 0x164a575c5590ba9 0xeec2b64aed87a6 0x2b2e565865a95df) (w 0x28c4165820b05e1 0x152e2a583a695e3 0x28ba579c0890776 0x4a41654a2f8532)) (q (w 0xf4c2084af58542 0x2be61a089a895ef 0x10ca57dc2270591 0x40c3d14afd87c2) (w 0x2bfe2e187b28f47 0x231c1d24b018f82 0x5fc3b04b038ad2 0x18641708a98960b))) (q (q (w 0x1eea54cc7ab05a2 0x40c2084b079186 0x2c2e2a485689613 0x1e8a586c03303c1) (w 0xcc452247a385ba 0x2a7c3474331866a 0x2c4604f819c961f 0x1ee41978333160d)) (q (w 0x24360e5890c960f 0xbfa589c0f70339 0x15542e84b1585a2 0xc0c2f5856e962f) (w 0x1e2e074878a9633 0x174258dc0350865 0xeb435d45a58b4a 0x13342c387bb1422))))))))) (q (q (q (q (q (q (q (q (w 0x14c3e187b90992 0x27d235dc55706f6 0x13342c38a110722 0x15745834b1d8aae) (w 0x103c19987bb099a 0x230a58fc37b07a6 0x13342ae824715f2 0xf8402987b9130a)) (q (w 0x220454c4af986f6 0x14142cc85b10ba2 0xf8457c87bb115e 0x250c4498b1f0f62) (w 0xedc254869b0d3a 0xdec02987c30f7e 0x15d42888a889533 0x2b5429f83891422))) (q (q (w 0x155c02987b90f5e 0x2c7450b89f49643 0x52c54c8b210b0e 0x17143de805306f6) (w 0x1f043d987b90f5e 0x9601283389533 0x2a62591c9150951 0x2a663d987b50b86)) (q (w 0x2c9624f81210859 0x48421886eb0339 0x1a4c2414b27893e 0x21dc0c08ad90746) (w 0x27bc20386af10f6 0xedc3dd8b270ec2 0x14c3e187bf15f2 0xf74196838107a6)))) (q (q (q (w 0x1ebc3dc87bd06f6 0x2c9c58e8b20964f 0xe0434c86ab03be 0x14c1bd83dd065a) (w 0x1ee43d785c50f7a 0x27043d987ad0f6e 0x111c38e8441088a 0x2bfe57f87c10f86)) (q (w 0x2bfa593c0530acd 0x1ecc3da8a990296 0xabc112861e9533 0x2a9c2d8856f04a2) (w 0x2be43dd88af0a0a 0xfcc196846d0702 0x1f042e287bd06f6 0x1a744df88930b86))) (q (q (w 0x1ee43d784a90d3e 0x10d43e1877f0f6e 0x52c3da87bf076e 0xfec51a461f8f6a) (w 0x2c8458e837a946b 0x28d419685c50f7a 0x1ebc2e187c1164e 0x1ecc54c861f0f72)) (q (w 0x2a6651a85a48c3f 0x13e257fc1c505fd 0x2c9e19d85590a1e 0x1752594c32115a9) (w 0xd742ba4a8d951a 0xd9c2bb4b2b86c2 0x4842184b2d8af2 0xe9c01283a4965f))))) (q (q (q (q (w 0x227e2ae889e804b 0x1574598c4cd0a7d 0x16c4157859a9667 0x16841ee858e966b) (w 0x2cd659a85aa966f 0xe9402e80210bc9 0x3441ed86850752 0xde2010c40f0826)) (q (w 0x1761d483a500ba 0x23fa068c38f0181 0x48458248ff8aae 0xe1c45b4b0581ee) (w 0x22de28285690ade 0x10a259cc33b0851 0xdec19d889f06d2 0x2cf617182ca9677))) (q (q (w 0x164259fc371074d 0x140c44f4b418b32 0x14041b084fa9687 0x2d1e08789fa968b) (w 0x2a225a4c5cd0b25 0x1efc5a5c8ff0a3a 0x27d25a6c3ad076e 0x234e2ab854d11a6)) (q (w 0x15d25a7c08f1391 0x2d4e5088b518a3a 0x13245aac3d90f75 0x52c5a68ad50d96) (w 0x1edc3d785570a9a 0xc843d9877f0f5a 0x12a44538b3496af 0xf562e1847507aa)))) (q (q (q (w 0x24f434e814b0951 0x188c36983d5081e 0x141456784e703be 0xedc36587bb0666) (w 0x1f041bd8b570f7e 0x1ecc2e287bd0b86 0x1aee35d8b2087ab 0x27043d887c316ae)) (q (w 0x17143de85c30f82 0x11dc25446d38f66 0x246c34e83a5159f 0x2d5e207868b127a) (w 0x1ecc2e286cb0f79 0x1efc1db8b571496 0x1f0c1ea83d30da6 0xf563d989c10f62))) (q (q (w 0x52c26484cd16a9 0x1eb43db87af15aa 0x1b4e2e987b30efe 0x8344d48a9b12b1) (w 0x165c5a282a31512 0xdec2e987af099a 0x141456688f492b3 0x25643dd889b0666)) (q (w 0x1b4c2a4854d0f7e 0x1b4e1bd8321169a 0x27d42c38b291641 0xf8a44dc7af0a9a) (w 0x2c1c28b8323002a 0xccc3dd84cd113e 0x1efc1db8b57065e 0x174c36983d31136)))))) (q (q (q (q (q (w 0x1ec43e187b907aa 0x1ef42e187c11382 0x2b521eac7b30b8a 0x1b4e2668b310716) (w 0x23d619083230931 0x1aee3d984a30d76 0x1a6c4a188f5163d 0x1aec3df83b70952)) (q (w 0x1f043de83d5090a 0x27043d985c30b8a 0x10c21eac4a30f62 0xa9417c46bb8682) (w 0x2706595842892b3 0x1b5c43683171669 0x89415785e70d86 0x15bc45785b104a2))) (q (q (w 0x1a7c34e89bf1126 0xabe28284a9154e 0xc5e1b2836911fd 0x2702361c8eb05f1) (w 0x27062ab854d062e 0xa7c3d482dd0571 0x14b44cf4a4b8532 0x1edc1578aa70a5e)) (q (w 0x1eec28283b70efe 0x224c59a499f8f7e 0x22dc34c86c90daa 0x14141578489090e) (w 0x77c1b98662959b 0xedc2828a951606 0x2a5644b82fe8cc7 0x1cfc3d589db0352)))) (q (q (q (w 0x1524581c5d10b32 0x2c9409387610cc6 0x10a4216871d065e 0x2b3421a8441088e) (w 0x1eec3df8505076e 0xdec59d834b1382 0x1ecc3bf87ad0f6e 0x226a4e0c7c10f7a)) (q (w 0x52c157489b8aae 0x17142e1877f0f6e 0x2c0c3b04b07876e 0x289258fc121024e) (w 0x289656c886d141a 0x2c7c218832f0cc6 0x1c7435586c103be 0x111422084470d32))) (q (q (w 0xe042828b07086a 0x2be4029832d0f76 0x1eb43db87b90f5e 0x226c3df83b707ba) (w 0x1ef43e183d51382 0x1ecc2e187c10b8a 0x227c28b8a88960f 0x12945824b1f8676)) (q (w 0x2a4439f44a588f6 0x24542528a91895a 0x15a436886cf1192 0x1d84252cb030a92) (w 0x1ecc2188121024e 0x2cc6223871d086a 0x162c2a2807305f1 0x15242e882470b0e))))) (q (q (q (q (w 0xcbc19e86631352 0x141456684411662 0x2c1c1a58b1f0f76 0xf8444d87bf076e) (w 0x1dfc3d687b71382 0x170c3e083d50f86 0x27063d985c50f7a 0x3dc30c86a3134d)) (q (w 0x1eac2178275051e 0x2cac5968a89151a 0x153444d837b062e 0x2cf40e946a38f86) (w 0x14142c58b031512 0x187c21187bb0ba2 0x1f0c1bd8af900a6 0x1efc24f87610946))) (q (q (w 0x1c7409384a48c3f 0x52c54844a5888e 0x15242b486cf122a 0x161c56a414b876e) (w 0x1ebc217814b0ba2 0x17143de83210ba6 0x52e3d985c30f82 0x28c416582291511)) (q (w 0x174456a8b030b12 0x52c19786630a92 0x2b3421a8441094a 0xd2c58f87bb0a0a) (w 0x1efc1db861f0642 0x174c24f87610d46 0x1eb43db87af1382 0x17143de87c30efe)))) (q (q (q (w 0xf543d985c30f82 0xf7458e832c8297 0x1ee43d7837b1642 0x187e47a84a58a9a) (w 0x59c0d4887b1609 0x1c74090876113de 0x10d4223873f0862 0x1eec19682af0702)) (q (w 0xdec57c805307ba 0x1dfc3db87b90f5e 0x12143e087bd0f86 0x187c3d988f50f7e) (w 0xabe25187c10f7a 0x1aac36081df1449 0x11041c086630d32 0x267c1968505088a))) (q (q (w 0xdec57c83dd0f76 0x1eb43db87b90f5e 0x1f042e287bd0f86 0x198e3df83b70b86) (w 0xedc157832f11ea 0x1ef4251861f0f7e 0x1ecc2e187c10b8a 0xabe0a5848507aa)) (q (w 0x1a4c0c083a30905 0xedc1c089ef10f6 0x1b4c3df832d0f76 0x101c35783d307ba) (w 0xdec02984a50cc6 0x1f043e187b90f5e 0x1ecc2e287bd0b86 0x1d842e9814b090a))))))) (q (q (q (q (q (q (w 0x23d41ea82af093e 0xb2a0a5c4a30296 0x28ac26142af81ca 0x10d42338ac68747) (w 0xdfc00783e287ab 0x12960748796880f 0xccc3de889f0f75 0x2241d383a906ea)) (q (w 0xf1c1b3835d0df6 0x1134260461f875a 0x26a2331c49b0746 0x10b421883e1067a) (w 0x1dfe18b891c8d47 0x23fc56a850f09a1 0x159a3cbc54d0aae 0x2c0410d87b30efe))) (q (q (w 0xb2244dc14b0f6a 0x27060fa899f853e 0xc0c27582d113b6 0x1b44363865f10ee) (w 0x1eac43a886f0376 0x23ca4edc5050df6 0x197c3d883030c32 0x276c0dd86d10666)) (q (w 0x1eec3d5887510de 0xf1c1ae889f0df6 0x86c39f83ad06ce 0x4040fe46198f7e) (w 0x13ac31682850206 0x21dc35683030826 0x1b6c0ef865f1286 0xb842d8867f0dca)))) (q (q (q (w 0x1efc3dd8505036e 0x1eec19987ab0203 0xda43d8871d113e 0x10d4229846706be) (w 0x17143de8619098a 0x1ecc39f857f0f86 0x52c3da8b010436 0xb4446841fd9136)) (q (w 0x5fc18187a901ee 0x1eac0b381a70f4e 0x139c35b865f1192 0x13243dd873f0666) (w 0x2b54369850304ea 0x153447f84c70af2 0xf142e287bd062e 0x2c0410d83210f5e))) (q (q (w 0x1d8424d87b10ba6 0x1ed40fe87b3093a 0x187c10d46198296 0x18b636388748c3f) (w 0x187c44f89890f76 0xeb41b383c706ba 0x13245a0461f8436 0x1b6c52584e7115e)) (q (w 0x1a2c4a18651117a 0x141419983d50d1e 0x1c7444f80ff0f76 0x10d4233835f06d2) (w 0x187c263467f8436 0x164415183e28c3f 0x27be2e4889b8b1e 0x3ca512c6d3099a))))) (q (q (q (q (w 0x292e0ae815f01ae 0x1c74080c43f0201 0x8dc3d58a4b151b 0xc8c3e1852306da) (w 0xeec4ed45238e7e 0x36c5a449db8df6 0x2401c83e302ae 0xc8c026836f0692)) (q (w 0x1eac4ed8a8d1523 0xccc291873f0966 0xc8c2e98a250f76 0x1ef433f861f0f5e) (w 0x17143e1849d0ec2 0x1ec430c87bf0f66 0x15fc10d81fd0936 0x7f60a587b51602))) (q (q (w 0x1ecc2e28b4b0f79 0x1ed4580821b078a 0x4043d545238296 0x4060e5873f0e3a) (w 0x2241d489890c59 0x1eec19981010ec2 0x15fc3e1852b113e 0xeb429187bf03fa)) (q (w 0xf1c37d835d06ce 0x52c3da8b010436 0x1eec5a1856e8203 0x185c1978333137e) (w 0x59c1dd8adf0c22 0x73c437873f0df6 0x684580814b0f6a 0x224c534461983fa)))) (q (q (q (w 0x296c3dd8615099a 0xf4c23f832f0666 0x68458084110826 0x10fc2e287bd03fa) (w 0x5fa30fc0ff0f86 0x187c34788c90d5e 0x1d8430c871d01fe 0x40425f85d3093a)) (q (w 0x1ed43d985c50f7a 0x1efc0fe81a10296 0x4c44d441018a46 0x26fc43a461f947a) (w 0x1d8404481830c2e 0xf8444f87bb0c3e 0x1bec21480f70f7a 0xf1c1ae88f30b8a))) (q (q (w 0x12fc3d983ad06ce 0x1f0c08087b10936 0x2c040a587b50436 0x148c3df81fd0342) (w 0x16bc4fe856c8203 0x196432d8893137e 0x21bc1dd82e10606 0x6840e686fb0f56)) (q (w 0x1b6c2ec85b08c5b 0x141419983d51286 0x1efc21a862d0ec2 0x1ec43e181fd0a46) (w 0x404233871d08a6 0x52c3da8b010436 0x1eec44f852087ab 0x4041af836907aa)))))) (q (q (q (q (q (w 0x52c3da8b010436 0x15342ab8ae88203 0x21d42ae87ba87ab 0xc0c32d89bf0baa) (w 0xf543df8a050776 0x12f425a81a1087e 0x4043d985c50f7a 0x1eac17081cd0df6)) (q (w 0x7f40e5871d0f86 0x187a1eac14b0f6a 0xf543d886a30256 0x12d4580821b147a) (w 0x4043d981fd0976 0x1efa1eac14b0f6a 0x7f425a86191282 0xf543b085c50f7a))) (q (q (w 0x52c3da81010f66 0x1eec2ae8a248977 0x185449e84130666 0x1c7421f80ff14b6) (w 0x1f0c3d784090976 0x684580821b0646 0x59c2e287bd03fa 0x1ecc39f83d50ec2)) (q (w 0x12ee0a587b50202 0x155c28e82910af1 0x21d2290c54d11fe 0x26fc29087bf0776) (w 0x73c37d8adf0c2e 0x86c58f87bb0342 0xb8407e85f08a43 0x1b04128886c8a47)))) (q (q (q (w 0xe7c34c856f0ad2 0x13242418ad906e6 0xfb42c9859107a6 0x1b942d685b10b32) (w 0x2a7c34b86b70da2 0xb8429187a9053e 0x6841a587ad0f6e 0x59c290871d090a)) (q (w 0x14141ea87610e7e 0x7f425e8b4b0f7e 0x12ec3d88b1f0f76 0x1ecc10d85c50f7a) (w 0x2c040a587b50202 0x1aea080c7ab0f86 0x19d44b0414b8262 0xcf4218405d80ba))) (q (q (w 0x94601d821683fb 0x13e21eac5530ba1 0x2b8a128c4fb04a2 0xfb60cf84310102) (w 0xcb225dc3af169d 0x2ad2290c459089e 0xcb2291c4f906be 0x21ca2ecc46b08c6)) (q (w 0x2a7230cc3fb0722 0x153c2ba461f942e 0x19fe48282fe8c5b 0xb3a34bc55d09a1) (w 0x13c421746a3853a 0x16f42dd82cd07ee 0x16f2357c2e7024e 0x155c28d8577045e))))) (q (q (q (q (w 0x140c47f46c18a9a 0x1ede08187a88df7 0x25723deca2b11fd 0x23fc3df4873875a) (w 0x15ea43ac3ad076e 0x107427c4905875a 0x18b6515862c92bb 0xd7c291841906f5)) (q (w 0x1ebc44f84cd0aba 0x14c3698ac09353 0x14e3d7855d0a26 0x12ba4edc5630ba9) (w 0x3f40bf4a17922e 0x28f60918ad6944b 0x28da52dc915095d 0x1eac17f82d111a2))) (q (q (w 0x6e425586a50cbe 0x2b0420d84850e7e 0x11742a8837b0e3a 0x1ee43d7852108b2) (w 0x2c0408084350f6a 0x132445e84e68e7f 0x3a420785910d16 0xf4c1f983e30666)) (q (w 0xda4029837b0f76 0x1ec42ce84350a06 0x1c7414f87b680a7 0xf4c1bd859308d6) (w 0x10d45ab847512aa 0x26a443a87bb0666 0x4042ce87b500a6 0x1ecc39f87b11602)))) (q (q (q (w 0x2b02029c7b30ace 0x294454445678932 0x2c04029873f8b3a 0xa7c55940538202) (w 0x86c232873e8f5f 0x14e02981011602 0x2c22080c2330a49 0x291c2b6473f8876)) (q (w 0xcb42a885a48f6f 0xc5c51a846c8f73 0x250c20747bb8a9a 0x229e45384aa90eb) (w 0x60a468c1610301 0x11fc0bf49a9821e 0x3dc57b4a378822 0xf84096842c94d3))) (q (q (w 0xc5c51a832c9513 0xc9c2364a8d8a9a 0xa8c17c446d8642 0x1b5634c86d4958f) (w 0x2b362b48a47095d 0x169256ac439095d 0x16f22d2c3270aa6 0x2b6628a8ad785d2)) (q (w 0x290c523ca470add 0xf5c2084ae3877a 0x2bde22d8b2e87af 0x66257cc5050add) (w 0x40c15d4b018252 0x1ee649487b89607 0x131426184651251 0x2c1e2a885d0960b)))))))) (q (q (q (q (q (q (q (w 0x15d2584c0fd14c5 0x2c762a985d10b66 0x1ede1de87b71485 0x15ba58fc9bf14f5) (w 0x29f2590c9bf076e 0x13344614b2b922a 0x2cc64ad85ac965f 0x2cee01b80e303c1)) (q (w 0x90c1388213099d 0x2cf62458740899f 0x10c25a0c5c50fad 0xb843ee4b4388ae) (w 0x2d2e223871e9693 0x151a5a6c24305f1 0x27c43d44b4f899a 0x2d561dc84ac8f53))) (q (q (w 0x29925abc24705f1 0x96a5acc44705c2 0x9ec2ef4b5b9116 0xf0c4c84b5d84ee) (w 0x9dc13d81ec9323 0x54008894c83db 0x163a5afc00b0fa6 0x9c25b0c3fd07e6)) (q (w 0x81c27f4b638142 0x2d9e2668b6096cb 0xf8a5b4c1d502a9 0x3fc4ce4b6b87e6) (w 0x2db610384fa933b 0xdfa568c3f315a1 0x2dbe2a38541071a 0x2cd25b8c98b074d)))) (q (q (q (w 0x1f4c5af46d58daa 0x9fc2828ae696bf 0x16c445c84ea95cf 0xdb402b48b98a0a) (w 0x87202bc0c90472 0xda41964b73845a 0x13342ae8b670a46 0x2dde103826c96eb)) (q (w 0x1caa5bcc1670301 0x2dee16b895b08ba 0x17bc5bec1f504b9 0x10a459d843096ff) (w 0x140c0fa88b49703 0x9725c1c4f90a02 0xe241e746418c82 0x2e1e16282f8970b))) (q (q (w 0x79249ac9350605 0xd7c1a34b8981c2 0x16b25c5c433085a 0x8441664b8d9126) (w 0x78c0f08272971f 0x24d616b89349723 0x2e4e098812b0f25 0x13e4280822d042d)) (q (w 0x2e5e0e28728972b 0x2e525bdcb7b0f9d 0xd042804b998676 0x2e760fd825c9737) (w 0x1c6a5cfc12b0331 0xcb25d0c7270256 0xbd42c84ba38676 0x2e9e4dc8856974b))))) (q (q (q (q (w 0x9625d4c27f1269 0x2b925d5c23d0bde 0x222c12c4ae584fe 0xda41b084309117) (w 0x2ebe045825c975b 0x2ec62dd8a5105d5 0x2ece01980350a01 0x4ea5dac33b0861)) (q (w 0x20f25dbc007001e 0x7d412c4bb983f6 0x29c61d68a709777 0x2ef608b811d0f25) (w 0x20ca5dfc92d0575 0x1ec4e54bc18a86 0x3b40bb407980f2 0x167453c407b82d2))) (q (q (w 0xe2c179854482d3 0x226a4e5c5510ba2 0x163c4e583130a42 0x2f0e5b0859d0b22) (w 0x226c2b3845705d5 0x2f0c0f884e1174e 0x16444e585a716c2 0x137c37c49cb8b3a)) (q (w 0x3a44e58a510b6e 0x16742c8858f0626 0x15041c685469397 0x2e9e1dd8610871b) (w 0x1bda46ac27f11a9 0xea25e1c08b0132 0xeec2b74bc58666 0x2b361db8acc978f)))) (q (q (q (w 0x1c225dccbb90f9d 0x2dc42574bc98776 0x9fc4d34b71876e 0x2f36199899c9797) (w 0x1bfa5e7c10f0821 0x2f463f387650362 0x269a4f0c9e100a5 0x8bc2dc4bd381fa)) (q (w 0x1c1a28b9497ab 0x43c5314bd786fe 0x2f6e1db83a697b3 0x19ea5eec1bf0e71) (w 0x17a619986790bd2 0x139a5efc0990ec9 0x250c43b840f0b06 0x2c35e4be18666))) (q (q (w 0x6725f1c8530022 0x2f9e08e8be5814e 0x9bc136806b1619 0x138c195889a961b) (w 0x2fae199877497d3 0x1dcc00580110d51 0x1e225f6c773002a 0x9040058bef802a)) (q (w 0x445f74bf18fd6 0x1e225f7c7eb0016 0x156c1364bf3814e 0x45c0b8819e97eb) (w 0x2fce0528bf297ef 0x12743f184390fcd 0x54c0ce4bf9893e 0x229e45385ae97f7)))))) (q (q (q (q (q (w 0x2ff60b881730f11 0x14025ffcb450689 0xccc3f14c01899a 0x133427d4c038fda) (w 0x8bc114826c980b 0x30260e48b10980f 0x21d24c5c98b095d 0x262459f48758666)) (q (w 0x8bc114826a9817 0x5cc0b88794981b 0x12740e5819c981f 0x304e1db84ae9823) (w 0xf3a60ac6e70b21 0x111c3944c17864e 0x28ac2bd4c199072 0x30762ac89bc9837))) (q (q (w 0x15da60fc989074d 0xdd41d34c218a9a 0x30961f08b8a9847 0x2e7e24f8171173d) (w 0x29c05180a50031 0x30a6053819e984f 0xb3a615ca45074d 0xee42574c2d841e)) (q (w 0x157c5b74c2f886a 0x26c04f89769863 0x13fa619c133093e 0x156426a4c358aba) (w 0xccc5354c378aae 0x42608483d69873 0x2fc063839500f9 0x5744e981549877)))) (q (q (q (w 0x30f608e804913a7 0x30c261fc0d902a9 0x157c4664c318486 0x31061218546919b) (w 0xf8a621c243180d 0x2a9409b4c458936 0x8145b14aa5885a 0x9040f18bed16c7)) (q (w 0x2740f04c478ed2 0x311c137826d0142 0x2841354c478ed2 0xcb2624c289040a) (w 0x9c2625c3c1078e 0x2e242e98031006e 0x2b12626c2cd0592 0x2b162dc85bb06d2))) (q (q (w 0x761ac801d0085 0x24a260bc323182d 0x15aa627c7730ed2 0x314e13f8c518a0a) (w 0xe9262ac28f17d9 0x12ba4a7c40f129e 0x170c3b64c5792ea 0x7c0214c598ef6)) (q (w 0x2e425783a906b2 0x126c5a1401f8772 0x2d0e2e2877686b3 0x15e42be85590a4d) (w 0x2d0e5a1876c8a4f 0x15f262dc5c10ef5 0x16f42e48c5d845e 0x24a44c784651476))))) (q (q (q (q (w 0x146c2b287730ed2 0x28ee2ce8c5a931f 0x316e3608a510eee 0x1dac0fd86511605) (w 0x14843b087750d4a 0x154c2ad85590956 0x1d8c2be857b038a 0xb9411787650e32)) (q (w 0x121428d82d105d2 0x186421a898f0ede 0x16e24c7c7690ee6 0x23fc3bb898f1476) (w 0x1dcc3b48c5b0c32 0x17043bb498f8a36 0x12fa581c8ff1477 0x122c3b64c5f9456))) (q (q (w 0xbfc32e89150956 0x1d9438c8739038a 0x146c2dc82d105d2 0x153451d4c61886a) (w 0xeb45814c638ef6 0x2c0e32e8915095e 0x9d42bb85571475 0x28ee39c81bf0602)) (q (w 0x318c51d8bdd1605 0x31842ce877b086a 0x2c1251dc7650a36 0x2c7462a85d303a2) (w 0x11a41df85530afa 0x1da451d876f142a 0x316c4c7851b0ee6 0x15c42e8498f97da)))) (q (q (q (w 0x28ee1e4832c8ae3 0x227a581c52116d5 0x13ea5eec36906be 0x241f14c5b8a2a) (w 0xf843544c61868a 0x2ca46304c638682 0xbcc2cb899918c6 0x15743b4853b00ea)) (q (w 0x248412e453b899a 0xcec2038a809653 0x14ec1c685410646 0xd12203c4cd0aba) (w 0xcb41bf8007166e 0x1da429d838d080e 0x101e266855d0ee6 0x1da455784cd166d))) (q (q (w 0x14ee2038b330ee6 0x15a41da83b10da9 0x1a2c4a189bf0db6 0x56c38c843f081e) (w 0x163c11b83d307f2 0x15342d087790a52 0xe455783e716ce 0x2ad41a28503005e)) (q (w 0x1dcc3b4853b0ed6 0x15742bf87710ece 0x15243be832f099a 0x30a1dac4071666) (w 0x97c12c8bc304ea 0xeec2bd87788a77 0x30c37b8bc30752 0x1b541138bec8dab))))))) (q (q (q (q (q (q (w 0x1d8429d863f123e 0xcbc4f3824500ce 0xd742038547047a 0x2d140fa836306c2) (w 0x19e266855d076a 0x56c38c843f0f45 0x165c1e98b3b01ba 0x8a410587630546)) (q (w 0x1664266876917da 0x1dac03386a91136 0xcec19f8363168a 0x1df41da832306be) (w 0x2fb2033c4cd0aba 0x13342ae89cb0c06 0x8b45f6406780ce 0x227c266855d0a02))) (q (q (w 0x10fc38f406780ce 0x10fc39540dd8fba 0x10ec422433f8872 0x1c9a19fc33f0e6e) (w 0x1c621dac81b088e 0xccc2754407888e 0xcfc1da88288a77 0xed64bb8910867f)) (q (w 0x1752301c06d04d9 0xd1c21846d58abe 0x1dc612288f68ec3 0x2472301c60304e1) (w 0x1dea3d1c32114de 0x8b413848f780ce 0x5c41da4a818466 0x318609988ef02e6)))) (q (q (q (w 0x16f2512c1a31449 0x1752631c42906c2 0x18dc33b4c658ac2 0x1dba31bc379047e) (w 0x238e47186f7038e 0x1312633c3b70fb1 0x2640c14c699426 0x31b60df891898d7)) (q (w 0x11ba637c1cd0985 0x134a638c321064e 0xc5437344d3862a 0x2cee1898b3a8dcf) (w 0x260220dc41b15a1 0x156435049818abe 0x23be24f88ee8d43 0x72471c8e317a1))) (q (q (w 0x127c486401d8446 0x24362ac899a8447 0x2dda37cc0150df1 0x474604499b8ac2) (w 0x2dde2ab8c2095a3 0x2c0a5e8c1351859 0x157c3b84b038626 0x302622c8c628ee3)) (q (w 0x2bda470c00d11c1 0x26e45624af7893e 0x1abe22786ae958b 0x1e5a316c5570c59) (w 0x1b9c26747978636 0xfb624f83ec899f 0x2b60568007015d 0x14fc2a0807506fd))))) (q (q (q (q (w 0x1be60f986f8815f 0x3182610c0091879 0x15743694c2d893e 0x1e5e19087968da7) (w 0x2cba5acc1c516b1 0x342674b2f8aba 0xee404583a8899f 0xc458d4c3d8666)) (q (w 0x133405e83449637 0xee437a40bd913e 0x318e0fa827098c3 0xdfa356c6ad03bd) (w 0x13840574c738712 0x137463bc32918eb 0x137c270857698f3 0x31f6199875298f7))) (q (q (w 0x1d0a63fc0310599 0x2d142944c818372 0xabc5804c8389f6 0xccc4d242af8252) (w 0x321e08f8198990b 0x23b2644c4f50b21 0x545c848ed8146 0x4400a86d89917)) (q (w 0x323e42b8c8d8016 0x5d25ffcbff0a01 0xe6c03e4c9181be 0x325609382ca9927) (w 0x1ebe3d78227133d 0x2c008801503cd 0x540f04c9789ba 0x326e1dd87129933)))) (q (q (q (w 0x16b264ec0dd0f95 0x3bc03c4c9f8a0a 0x1e60bc817701da 0x5e60b281630bc9) (w 0x1512650c209058d 0xdc434bc5430d2e 0x267c01b82ca9947 0x1be41654ca5853e)) (q (w 0x1aa2653c0370412 0xd0427f4ca980d6 0x304a655c4d50dce 0xcc63f4cad922a) (w 0xd9c1b285bc98ff 0x32a60188ca8995f 0x279a658c55f0a8d 0x1bda659c8cd0abe))) (q (q (w 0x4b41654cb58502 0xb3410586f8996f 0x82c5ff4cb98596 0x8619980209977) (w 0x22d265ec0670eed 0x22d616e843f0206 0x325a65fcc07192d 0x4c45d04cc185ca)) (q (w 0x24ac17e4ba18812 0x4400a871a9987 0x3316396800b0e5a 0x2752252c4a50b25) (w 0x2c36f4cc790f6 0x332642680150022 0x332e17182030599 0x333600a800b03c5)))))) (q (q (q (q (w 0x15dc2bd8553079d 0x16e42e58576999f 0x220e441825c99a3 0x20aa669c59d0b71) (w 0x170c39a4cd586ea 0x170c4154cd78e52 0x155c4f64cd99086 0x43c07e872699b7)) (q (w 0x1ace0fd86b299bb 0x1b343ca848b0f25 0x4400a800b19bf 0x54005879499c3) (w 0x6e43794ce38022 0x3fc3e54ce5837a 0x1cba66eccdd0e3e 0x1f5a673c1fb01fa))) (q (q (w 0x4400c4ce99846 0x338e41d8ce299d7 0x26ca5f1c01517c5 0x24841d34ced83f6) (w 0x17b45bc492184b6 0x1f740fd885e8bdb 0x29f404c88b299df 0x33ce04c83aa99e3)) (q (w 0x43c15d4cf58666 0x9fc4f98c5299ef 0x33e6113827293e7 0x23c42748599145d) (w 0x224c4918a0d0b5a 0x33ee04c876e945f 0xbfa67ec27f0601 0x78a67fc2d70356)))) (q (q (w 0x26ca680c11b024a 0x69c5e54d038132 0x191e32386d69797 0x341627184df0b6d) (w 0x21be503886f0fe1 0xa4a683c22f0525 0x31606280c10462 0xa4e16b89f915c9)) (w 0x9224fcc0e10859 0x2422684c6e70a7a 0x9098396 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,15302197383),(8,15302197387),(10,15302197395),(12,657604719695413264),(14,1188999232510689289),(15,479173073410974450646344410554907928698894),(16,465561775529117575924051373723523234676770),(18,100957333674372041076719688),(22,1035923583082487945),(41,1425454),(43,70427603630808318149271692),(46,55497419007053436558229601451265015874),(51,1094503917570736158),(60,3166841946425577551089311086220187494791651334),(61,85837127803393394184757267),(86,95668115996815),(87,1071986469458690252),(90,1094503914349478027),(94,73451025250241279394758856),(98,72543223806126719480479884),(104,62871706699349633019265160),(109,14228545685),(110,9150404799260976144438),(128,1080992019110232241),(131,136905506963666),(132,284755528881373903497283764246),(134,9187550532427432263849),(165,8523395679932774604935),(180,136905506963639),(188,123615100178952994481725446),(203,157784281120800),(239,194621209395299),(240,873790146729820294),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(246,122105197422654854925770786),(247,873791246241448070),(249,1597608),(254,8191327264457543041159),(255,10847144907794660253702),(256,10847144912192706764806),(267,819750800968704134),(268,1035927981531660455),(269,1094498417932353582),(270,1035927981128999046),(271,1035927981531652230),(273,1013428124329910414),(287,1342130966025822218),(292,128654538793098),(296,71939646596776408078729384),(329,279794095952431733781381193750),(333,1378164161628233746),(338,133053122240658),(343,8191183131674529751187),(395,132506923507913),(396,14499591248083033849922),(408,247615514129584100224161562642),(412,12027736550504451858438),(415,1117015867252736089),(417,126458200129735),(418,117661167575174),(419,126457260597382),(420,126458200121478),(428,1013428126947156118),(429,29319698112917294823981078),(444,12175328519691929477130),(445,8966176081197418266670),(446,15705145547),(447,13691871370),(454,1071985919098724522),(465,596756016009306079611418329248),(474,67102135172563114608607318),(490,134156593627341),(491,12618090910408166268950),(492,164713781428663573040849659881202540625954),(493,12470512453668838203410),(497,117661972979858),(498,133055135768722),(502,100953275899622720009322576),(513,8892402627248079167657),(515,5829855740962542395422),(525,14564352151),(533,999917878962053270),(539,122408203798455938494070850),(542,911191878703055561616668893287),(552,1657386792527921249),(557,8412692696941886718105),(566,1117015867454570701),(594,9003105611334519472275),(605,136129065361747252246513225269901724344326),(613,1013397337668722827),(615,8375614539217297850503),(616,16242229475),(617,16242262243),(618,15705358563),(645,13282196226605859799080),(656,9187505488733838868674),(657,71939646596776410427867330),(658,1080992019110232232),(659,74962293209714411527602344),(660,1117024664621220008),(667,100616656593031),(669,1612345848116207654),(677,2951812335760220307470),(682,131957302051020),(691,9187573053174213935308),(696,1099010815867715793),(704,526949196901974034),(717,1675403390463148084),(722,1117025764669882573),(739,224308023345242),(747,14351864145614343323654),(748,9187505488733100589209),(749,14499438098204019736582),(750,14647012050793696149510),(751,14315123789751604543522),(752,282280554021248159845097685010),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,34155991790804699544371238),(757,3023169),(758,225319595993939682890541670414),(759,3547439),(760,2398328948755641090070),(763,3285257),(764,3350793),(765,3481873),(766,3547409),(767,3186967),(769,1071953480082833547),(770,3449113),(771,3579064711052293357600),(772,3547417),(774,3416349),(775,3547421),(776,2951794321361710825489),(780,1026942225639678146),(781,9003074082841747325122),(782,217710953578586),(783,4665518776601335753301451318296770),(784,14362673238),(785,3187043),(786,8191142586633432547467),(787,3186983),(790,596758131887771846590951170242),(791,3186987),(792,3219755),(795,32039854976035747168346122),(796,166580374143008),(798,3481903),(800,34155991687194967395319822),(802,11326598117525976858630),(803,3055923),(804,2892087),(805,1400645325454360590),(808,3547447),(809,80273610948675),(815,3547457),(816,3187015),(817,72846193360509896198996128),(818,3219821),(819,269902968788159846498022473772),(820,3579064711052024610830),(821,15052993570294320398402),(822,3252579),(825,26599578080260235488083990),(826,3187019),(828,12322934004627232448586),(830,11437373169657520209951),(831,2398328948755641057294),(833,3252563),(835,1585381974309797920),(836,26599578080272879938953242),(838,436899746356125713),(841,3383643),(842,3416411),(843,1090000867967975594),(844,14942313105852063088706),(848,1121528814205984976),(849,100616455241875),(851,3252585),(852,711649014735487006),(854,224308023345251),(855,9187518998433074962585),(856,2941263),(857,31435871654542306642878486),(860,1035908187906162790),(861,8523395679932774531207),(862,1089951383434608754),(864,1121528814138753193),(865,8965991411619376218246),(866,1080944184179867760),(869,15772475614),(870,80273610948636),(873,8966180598543021744322),(874,15772401839),(876,1116972981198831736),(878,1504253408939999246),(879,1053922586415644778),(883,16040878255),(884,1058442130840871051),(885,126457260597391),(886,824256598411174023),(887,299616552525258930575983132742),(888,614091105974102072920221810888),(892,15302287528),(893,132506923434089),(909,684627416971264024),(926,8892402621749313249456),(927,12618009843415447429145),(943,69520060747405050101547142),(944,69521425955105635021537414),(952,1062978716488294539),(959,8892389113150393884832),(960,4464634531777360429081),(962,549700389471175567732370358326),(964,80273610948672),(965,1035943925054292115),(966,1053940181017772170),(967,7895922621110390145110),(969,80273610948698),(970,1008886590141939808),(971,1090003616747094217),(973,238048629882912),(975,4169450593402942259232),(977,596756016009306069164849627289),(979,86441553801710807428620317),(980,71939757056536978118852654),(983,8966153548904489427118),(987,34156139337730741036646417),(988,614091408168631960482851913922),(989,9150670557277784318166),(990,72846451646456524242059458),(1025,614091106047866530116069335240),(1078,1639370194860736556),(1079,1080959577744613423),(1080,1504264404458881094),(1081,1932159145617358880),(1082,1860043276859138130),(1083,3383655),(1084,2941249),(1085,3383583),(1086,2629919),(1087,1445673074652561430),(1088,14832279698),(1089,1616818657659502606),(1090,9150621011627119288416),(1091,9150621011629736509529),(1092,69518842983037269615321177),(1093,1445681871819456550),(1094,9150666047626010296409),(1095,2941215),(1096,1292568830941724704),(1097,3449209),(1098,3088705),(1099,1445722008624889912),(1100,36574286156377732283760672),(1101,1099011914909532372),(1102,9150593986187708997784),(1103,1094503917638443206),(1104,3383599),(1105,3088671),(1106,123160269340703),(1107,36574286124867380446691360),(1108,299615645461932312132019552281),(1109,36574286124865180886564896),(1110,12986944725439260139551),(1111,13872496542763753201752),(1112,1292586425275514912),(1113,1589788262728384526),(1114,4464580488031405129753),(1115,500915750973232424705161973518060919259202),(1116,36574175471422335722389542),(1117,36574286196931022469922886),(1118,3481959),(1119,824256599686439062),(1120,100617260703894),(1121,614090803816416130059610947782),(1122,202864257794080),(1123,3023183),(1124,3547423),(1125,1950076232918056974),(1126,129204361674894),(1127,11142297321521979711530),(1128,1288114707726852110),(1129,8966203116540420317386),(1130,34156139369243293977493518),(1131,11806425149669892284448),(1132,131948912320605),(1133,2482463),(1134,1058439931279818782),(1135,130857723322563),(1136,68916963040788673358667911),(1137,123155906691105),(1138,963823652813103190),(1139,12987471686730588627024),(1140,1020099166546597742856454406176),(1141,1094481374092542086),(1142,8302034728504513446033),(1143,968374535870169230),(1144,11437526296992653131814),(1145,999917328803635350),(1146,15034196169),(1147,1058472916629209118),(1148,1364608281359892494),(1149,226503757856800),(1150,10551974489564368805902),(1151,132506923630800),(1152,1121523864993988761),(1153,136905506832562),(1154,1085498367650693201),(1155,2398292919958622093326),(1156,8302034746649273950361),(1157,1121530463808848073),(1158,1085494517078286505),(1159,8191322730618527367321),(1160,963850593868234838),(1161,8302003194510626160776),(1162,3514721),(1163,2892097),(1164,3579082725450198679584),(1165,3481935),(1166,8892344075504450085024),(1167,3514703),(1168,2951812344557387202574),(1169,3449143),(1170,1292586425543950368),(1171,2028448957264014187371642338213922),(1172,1026944424931295426),(1173,1445681871819423758),(1174,3383607),(1175,36574286156372784414244886),(1176,1445722008624758840),(1177,1400655221998616608),(1178,19647073926779507122053142),(1179,26599578080273431238426646),(1180,1292563883072208918),(1181,1876188),(1182,3449175),(1183,2810143),(1184,16175161566),(1185,3383639),(1186,3088727),(1187,2547999),(1188,1035929630799093894),(1189,1292563332980850710),(1190,819735405792378934),(1191,3247018815225808371782),(1192,1117010367546572857),(1193,9150593984536427307062),(1194,29319845722928921377816598),(1195,3514655),(1196,1089971176791556242),(1197,1117015865104793657),(1198,71939646596776410830545111),(1199,136903694680231),(1200,14315123807345938333762),(1201,999887088878035091),(1202,136905506881720),(1203,15973753047),(1204,13577884559340772786224),(1205,133606032556210),(1206,16309330098),(1207,97866870808715),(1208,1589797059895279630),(1209,240188175866910160218164035598),(1210,194068164771872),(1211,67103315912804819283296390),(1212,87421577379930),(1213,1071985915743035558),(1214,999895335215218827),(1215,122060220686486),(1216,129758144315567),(1217,136905506963634),(1218,1094504467595583658),(1219,2398292928205429145614),(1220,3383631),(1221,1508759207389298720),(1222,1076448282543308939),(1223,136905372188702),(1224,1085498365838753937),(1225,136905507012824),(1226,68010268662564701021798464),(1227,2744607),(1228,133605831123122),(1229,1040428282691272873),(1230,26599578080260235488075790),(1231,133603012305062),(1232,1071952929722843275),(1233,130857387450534),(1234,13208413754460270542886),(1235,19647110820264355939139598),(1236,10551929453568162258958),(1237,14832328853),(1238,123151745015835),(1239,16309330130),(1240,1071953480082636939),(1241,14508844000472858901004302),(1242,1035923583082487942),(1243,614091106047893552814687125672),(1244,16711983288),(1245,101167351931027),(1246,1085498366644265136),(1247,3481969),(1248,133603012304935),(1249,11806208971939372072977),(1250,101716705263760),(1251,1035927975893524519),(1252,2028448957264014187361744988487686),(1253,1121529913650462902),(1254,1693481561117065272),(1255,716157562500366352),(1256,13872496542762679066649),(1257,6789122479188201324680),(1258,226503757791264),(1259,2398292928205697581070),(1260,1116976274834137143),(1261,1080992568866226350),(1262,13872496542762075086873),(1263,13208332681418425950255),(1264,11437765008663691845682),(1265,1071985919098314891),(1266,1071985919097937963),(1267,1071985919098216587),(1268,11806461178466844147744),(1269,13872496541113814548536),(1270,1085498367852429482),(1271,8966185097194175643860),(1272,1071985915743035534),(1273,299615645646426766220542205984),(1274,134156593750236),(1275,711635265403674654),(1276,8191327264458147258515),(1277,2398328961401299927062),(1278,14764908653),(1279,1071952929991499918),(1280,1612416766616289350),(1281,8781695128560317890624),(1282,1080959577744744497),(1283,1080943079768596527),(1284,97867944616083),(1285,1116927895785627673),(1286,3449191),(1287,999917328870465671),(1288,614091106047893552814687387848),(1289,8412728726839155589314),(1290,9187505493132019597506),(1291,1445708812606111776),(1292,13872496542762007986201),(1293,3023159),(1294,75264635363109006095352008),(1295,2730433392477196206094),(1296,69519986937908557633470598),(1297,8486326530506415587462),(1298,10551785325185745502233),(1299,127008828539079),(1300,68010268680587349425651862),(1301,8892357587952331268290),(1302,8191075032088930558091),(1303,8539496118570289373311757392994342),(1304,133602945056918),(1305,133602945089690),(1306,15839469781),(1307,846837428425006340030243004438),(1308,8486186851289478258712),(1309,72846193301957052991029393),(1310,1040432681274515591),(1311,7822338328240803946633),(1312,3579082729848245190688),(1313,12987016787981636993041),(1314,247615514018863101733507317766),(1315,1589832797848731696),(1316,123705729687699),(1317,7969948304129337270408),(1318,12986944727638752886809),(1319,1121530462063894697),(1320,136905573990569),(1321,19647110851799450076315670),(1322,8154384215269987958920),(1323,26599578134303431016529942),(1324,29319845722898681519357974),(1325,1932097572362125344),(1326,133605831098551),(1327,2028466291749516060052333485178886),(1328,1099011915513651410),(1329,16926990841650492131688462),(1330,3579082729848245256224),(1331,4464634531777360625696),(1332,1540347081171599447),(1333,29319698144468883111936022),(1334,29319661219450040407744537),(1335,8412728726838417309849),(1336,1085498363892015185),(1337,62480206769723252257225476491819876377),(1338,29319698112917294823981070),(1339,8191070525190499868814),(1340,134156727894199),(1341,1657386792527863856),(1342,1585329197751697440),(1343,106397794988027802357596174),(1344,1071984816164249742),(1345,1585320401054539808),(1346,9003092100538791796940),(1347,134156727763127),(1348,8966117537701804040339),(1349,1292563883072307222),(1350,8892389114799325806786),(1351,8302034751047790174353),(1352,330793012924531392673853066930557312770193),(1353,1022417731398590602),(1354,4464634540573453647904),(1355,3514711),(1356,1117025764334338265),(1357,8966176072399915933830),(1358,69521425955105635693035714),(1359,238048629948448),(1360,194068164837408),(1361,999886538786586657),(1362,549710667370013839713662861458),(1363,34156139369260889183813712),(1364,1950088878576943126),(1365,999917328870719577),(1366,1121523865061089449),(1367,8744815162209313816770),(1368,1121520017039089872),(1369,8486331036855090659496),(1370,71939646596776410226426050),(1371,289712427268365160154757873716),(1372,13208413754460270772294),(1373,1540287703315832914),(1374,10551929453568162258970),(1375,1067476821644869837),(1376,136905507045596),(1377,824256049930616982),(1378,9187577558973266985127),(1379,133602072543379),(1380,5030592245946530158944270576828599),(1381,1445717610041049105),(1382,4169450606599229603872),(1383,12986944727089064575051),(1384,999886538719502471),(1385,8966189606292300644451),(1386,12987052816778589241376),(1387,1121523865060974745),(1388,1121523315305160857),(1389,128654538793103),(1390,133606502310101),(1391,1288047087694594065),(1392,1445722007819452472),(1393,34155991763778151360233489),(1394,96718234826095207838384153),(1395,299615645461891771489036132384),(1396,4888650045273050160963861810184224),(1397,16175128798),(1398,134156727500883),(1399,1657386792527462417),(1400,74962366974158962857017494),(1401,4169297444625050714129),(1402,1094475876803010707),(1403,68916704736828746720600217),(1404,13577348635934461657136),(1405,828762948696940713),(1406,8966117537150907105427),(1407,1441205211435040793),(1408,8191178615430451511443),(1409,9187505488733570433170),(1410,75264044999740253590274208),(1411,134156190974157),(1412,16926990841650492131713038),(1413,1657454962584387664),(1414,71938244396500788295458962),(1415,188570606698528),(1416,8191075032088662122631),(1417,999887088877944855),(1418,175934276116512),(1419,1099010266179010764),(1420,34155991687204313848217632),(1421,999917328870269063),(1422,75264524673631866286899405),(1423,1914091971287982128),(1424,1914091971019546672),(1425,1932097572630626384),(1426,972895731106177177),(1427,1085494518957662409),(1428,1508732266602610702),(1429,1932106369059225632),(1430,1085498367919333552),(1431,614091710584585833374241325254),(1432,931005871208383140415272714336),(1433,1094504467595583690),(1434,113652751966364216383438932),(1435,133605831139541),(1436,8523395679932775022793),(1437,116009685147786),(1438,819708464737247286),(1439,183632065593358),(1440,128655075008566),(1441,15704768542),(1442,1071983720075436198),(1443,26296534905579585849786399),(1444,9150404751430072582169),(1445,6715299456500600873014),(1446,129204563075226),(1447,8966189605742276329642),(1448,8892402629995650425001),(1449,614091106047893552814687387817),(1450,1585320401322639377),(1451,129204562903179),(1452,544988887400325145),(1453,1445681871819456526),(1454,117269494144196338226946082),(1455,12215189558),(1456,133605831155925),(1457,8781442908838773792903),(1458,8781695141206178521257),(1459,1094503917571219669),(1460,554652754017412896605355507848),(1461,119311374639250),(1462,8781695141208057569449),(1463,1071985919098437770),(1464,4169401058205691543566),(1465,1049465169229701254),(1466,601709892008019875145216262338),(1467,132506923630768),(1468,10551947455322220896270),(1469,67707852753721205614714937),(1470,1360178899908419598),(1471,1950150451093954574),(1472,67103352950434546278785162),(1473,4827785482278861670450123736801302),(1474,1008921229120831632),(1475,824252201505603735),(1476,873796744135131270),(1477,8486502191235264069766),(1478,1896081971361939512),(1479,1040432681274695830),(1480,71938244391981243870298246),(1481,968361341193633882),(1482,71939609680754869359984774),(1483,684600475714592801),(1484,589329282504820461436558229638),(1485,8781690634858912858247),(1486,11142297321521979711502),(1487,118208238706835),(1488,7932816107608877383704),(1489,69823878766432928203858114),(1490,134156727894171),(1491,4169279430226541232145),(1492,279794095952418218034696757270),(1493,1950152650117210150),(1494,1049460773398061206),(1495,1360113478899384337),(1496,1121530462130847896),(1497,1071983720074961031),(1498,8523395679932774949014),(1499,963870386017198219),(1500,8486511180284925698087),(1501,1360178899908419626),(1502,716156463526002778),(1503,1860017436120891414),(1504,8781713139659889786970),(1505,86871082655759),(1506,1504258906229702670),(1507,1657386792259026961),(1508,1008885488952279121),(1509,279794095989311702333623812110),(1510,31133086873864435977625614),(1511,12617969311018801094687),(1512,968374537145409671),(1513,160949132097932079029763121166),(1514,1121530463204548777),(1515,4827785482279452340122483097518254),(1516,26296202859679909463449614),(1517,1504264404458881038),(1518,1094503917571219657),(1519,86865713946639),(1520,15237528576022754820183),(1521,133056209158258),(1522,8191142586633432514695),(1523,8191142586633432539271),(1524,133606032556246),(1525,1035914781552861214),(1526,11275583518),(1527,1376320),(1528,96218744422464),(1529,788217355763310656),(1530,1085464278964977830),(1531,999886538719518862),(1532,1004390136198930496),(1533,67103389708793261648429198),(1534,87421577379904),(1535,8781690634858845749382),(1536,8966189605742276296870),(1537,126458199072832),(1538,8966189605742343676070),(1539,1071958427885191337),(1540,9187478466036227449016),(1541,227062774890510),(1542,833262149740863630),(1543,1008893738108371040),(1544,1013397337601654926),(1545,1585329197751664672),(1546,9003105614084372316335),(1547,123159598211216),(1548,1116976276981891161),(1549,596759038582136557562832109744),(1550,1085494518353567920),(1551,227054520451086),(1552,6789163015433742393479),(1553,1504261105521393678),(1554,73450730043779953600913542),(1555,788217355763310608),(1556,8191142586083341156487),(1557,55497297290311080404730786395747106822),(1558,7932924197847620960342),(1559,1585386372355850257),(1560,129207784300682),(1561,7932924197847889485967),(1562,1058473471284658342),(1563,16175194339),(1564,31133418919791602235080726),(1565,6493974569610265051272),(1566,12322888965331752443921),(1567,55616491358518594042486920),(1568,1071985919098699951),(1569,1071985916347015337),(1570,1013432525933666450),(1571,71937580309201187664699422),(1572,788223404620783751),(1573,8412728724089973784721),(1574,552179897212756986745675104394),(1575,1013431425616298014),(1576,13577348635934797389872),(1577,111225640025577860217970735),(1578,1085464827579736094),(1579,3579064711051689197600),(1580,16241639454),(1581,9187550532427431878822),(1582,8892393620597372297385),(1583,596756016009306079611686912194),(1584,79171347423260),(1585,1071953480082636839),(1586,15503966383),(1587,1080963972637270070),(1588,564568668182809485254904529056),(1589,1288055334098952214),(1590,3579082725450198679581),(1591,8302034753246813479057),(1592,1008925627905581208),(1593,14027415690),(1594,1071985919300223180),(1595,130857656164578),(1596,15973834981),(1597,132507124932784),(1598,126449676247068),(1599,101167351849095),(1600,53330609184793),(1601,74962256325246109491724454),(1602,13208413754460270682150),(1603,8191178615430451511449),(1604,9003105614086855344295),(1605,589328374629683967617544568966),(1606,136354744041592),(1607,16644374648),(1608,86871821705354),(1609,15905955978),(1610,968375087236792473),(1611,1859752),(1612,8412589088309450457222),(1613,1089950282312196177),(1614,9150548930945954291766),(1615,13872496542763753201720),(1616,6789226075724801294471),(1617,1090000867967713355),(1618,133603012305031),(1619,1026921882392518791),(1620,5829869268257387700254),(1621,70730720759141332610760839),(1622,1932106369059192864),(1623,136903225057464),(1624,1058470170803429546),(1625,1058470168991416459),(1626,5829819707764255350814),(1627,968375087236792467),(1628,1040456870597681302),(1629,71939609680763665520074886),(1630,1094501713648107550),(1631,1071981518300504234),(1632,136904432885943),(1633,2398328957552807952398),(1634,11275534360),(1635,157784281055264),(1636,15704850538),(1637,824254950418882710),(1638,1026927379145359498),(1639,72846562326918765798097040),(1640,9187564047075007463600),(1641,136905507012792),(1642,123152483745867),(1643,16241590296),(1644,16242180192),(1645,132506923581610),(1646,963870386016215063),(1647,1008886590141939805),(1648,125359359328349),(1649,15033761888),(1650,684626314707345437),(1651,69518842685763405895426071),(1652,100953939833753197487767566),(1653,8412471982622967382032),(1654,255032272593907155633241767950),(1655,9150620988537844391975),(1656,34155733486820580227538966),(1657,1504242962169978911),(1658,12322888959833321889823),(1659,11437373169657520111647),(1660,8781447412438468468878),(1661,1008893184392421391),(1662,1441214007527989280),(1663,1441187618577702937),(1664,7932973744041330139274),(1665,1771099121151472033814),(1666,16711983320),(1667,131953811923118),(1668,131406874632330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfa685c65f15fd 0x225417e4d0d85c2 0x170c40c48958b62 0x9c405088ea9a1f) (w 0x1e2c1f14d118c06 0x344e14486208f17 0x2ad2541c4451505 0xd1255ac4f906ba)) (q (w 0xb542f34d1586ba 0x2643b542d585b6 0xb5613c82d485b7 0x66a58fcb1f0cb5) (w 0xe1c3334d178146 0x199e122826e870f 0x2d142808bb30689 0x26c604e89b09767))) (q (q (w 0x316a68cc4690b75 0x316e2af84cd040e 0x2f1a68dc28b0c41 0x26641f14d1d850e) (w 0x2041384d1f8b2e 0x348e2ad85d49a43 0x2dda692c10b0bad 0x16644e64d278a22)) (q (w 0x34ae220866a9a53 0x2dca595cb2b0cb9 0x21f457f4b738066 0x146c2ec85bc9a5b) (w 0x306a697c2e90aa6 0x312c2634d318a32 0x1752699c4690b46 0x122c6364d35982a)))) (q (q (q (w 0x130c2308c4a98db 0xedc4544d378982 0x17441d68b0a9a73 0x2c2e21a8599097e) (w 0x12b435288c915bd 0x34f628a8cd29a77 0x142a69fc3c3015d 0xd4627484ed06a2)) (q (w 0x3492285c8931399 0x34960c289cd820a 0x2eba6a0c4450951 0x154c1964baf83f6) (w 0x351626689ca9a87 0x7ec6298a1b11e1 0x351e13a825c9437 0x3526049808d0bc5))) (q (q (w 0x352e2a685570af1 0x35360e683cb0985 0x13026a7ccdd0ed5 0x13345ff4d519252) (w 0xc64348844a9aa7 0x112e1e18a3a8633 0x3dc4508b7d0599 0x1a4618089070caa)) (q (w 0x244251dc6031899 0xda40804b7d8232 0x1c12080c96519a6 0xf242bd4c4d8116) (w 0x121453e4d558a1e 0x356628e832c9aaf 0x96a69bc1cf1a6d 0xbfa6adc27d0116))))) (q (q (q (q (w 0x9f45204d5d85b2 0x358616c87409abf 0x1282322c6450535 0x9f44f44d638812) (w 0x22ce45984ae93d3 0x33da6b2c92d11f5 0x7841674947928e 0x7cc00a800b0022)) (q (w 0x7242504d678df2 0x35ae53e88689ad3 0x5be2ee860b02dd 0x26a2305c099134d) (w 0x236c12f4d6d8132 0xf4c54348db8306 0x2ee02180ba9adf 0x1f626b8c87d0301))) (q (q (w 0x10526b9cb5f0a36 0x14a6bac3070616 0x9c40294d778486 0x9d404081f504ae) (w 0x774069864484af 0x43c5458abc9af3 0x35ee21a8a409517 0x241a52bc47514ad)) (q (w 0xccc4ef4d7d810e 0x36062c689ca9aff 0x35f26c1c5d90b75 0x10e42554d7d84fa) (w 0x12ac21c87149b0b 0x318456a4b5596aa 0xedc3884c618eb6 0x59c52c4d878772)))) (q (q (q (w 0x362628a84fe94b3 0x27ea324c6490571 0xa4a6c5c2d70206 0x26412f4d8d8206) (w 0x364604c87629b1f 0x2d264ec8b490e3d 0x27664ec8a0b0e41 0x102466e81030e31)) (q (w 0x364e07f8c6a9417 0x3656144820304e1 0x33360f980111999 0xa9406d80e102b5) (w 0xba452889650b46 0x167444d4d978096 0x34146cb86f89b33 0x366e5288c969b2f))) (q (q (w 0x5d26cec59d1306 0x218a6cfc0150022 0x1d626d0c5c30b8a 0x27344b04da38b86) (w 0x17ac2b54da5811a 0x4542ed86009b4f 0x36ae14786f89b53 0x36b6434854d10c9)) (q (w 0x1c1c41a84390f6d 0x35e23dbc5491072 0xb8c6b34daf8556 0x29626d9c2cb1b63) (w 0x171441f4a598916 0x36de2e188429b6b 0x21026dcc28f1a95 0xedc62b4dbb84fe)))))) (q (q (q (q (q (w 0x34f669e84d49b7b 0x2c7e13f8b1f0601 0x15da6dfc5c110cd 0x37062e9851b051e) (w 0x15025f1c85317c5 0x370e2e98c97199a 0x17626dec27f1b79 0x13546e2c3150aa2)) (q (w 0x334c23185151136 0x167437c82e914a2 0x170c41a4dc789c2 0x5c6978dc990ce) (w 0x138458f82a50df2 0x22c3894dcb8a92 0x373e2e188669b9b 0x1f926e5cdcb00a5))) (q (q (w 0x374e3f98dd18b86 0x372e2048dc71b96 0x20dc6eac5c11065 0x10d45284dd79b42) (w 0x1c1c37c8d5f9abe 0x357c6644dd9905e 0x17645284d5f8e1e 0xc5426e8c970716)) (q (w 0x16742e989cb0a86 0x17146af4ddb9582 0x17143f74d5f9bb2 0x357c6eec7e51bb3) (w 0x2b0417984851bb6 0x302c32a4d5f8b3a 0x22c17983010d2e 0x302e38383b904fa)))) (q (q (q (w 0x368c6efc48b1481 0x2b64350843510de 0xdfc2688c970712 0x302c17986970a82) (w 0xa9400785d31bae 0x374c0298dcb1abe 0x357e0298dcb1abe 0x26fc180856d0fe1)) (q (w 0x12bc352869f0cbe 0x16e428d8d8710de 0x333452882e9086a 0x14c27085490b96) (w 0x21bc18089689b97 0x146c32f89bf1b0e 0x16e4352869f0a06 0x121421a81530956))) (q (q (w 0x260c5608d9d192e 0x54e02981a10b3a 0x25a613e808b13ad 0xeb46a54de18e0e) (w 0x25a42e187129bc7 0x54c6e980531bc2 0x357c17c823d1b96 0x358c0e4818b0342)) (q (w 0xbcc6ed8db482a7 0x10246db882b1b8e 0x8f44b44d5f9056 0x1f9c3848d5f05f2) (w 0x358c0c581c902a6 0x37020a9c0530342 0x122c630418b9a5e 0x285c4f44b5596aa))))) (q (q (q (q (w 0x1c1c50bc4390772 0x1bf2630c8390f9a 0x2d52697c71505b2 0x9f46974d5f92ea) (w 0x197c6e0c30105fe 0x14c6308b550d4a 0x13e41168ccc9b8f 0xcbc26685010a8e)) (q (w 0x1fcc3f787ed06e2 0x171461e83a70752 0x22c34d89890b86 0x1f9437f8b550772) (w 0x14c2e98dc70fd6 0xe345a28bd69b8f 0x7ec41e84cd169e 0x210c41f823d03ea))) (q (q (w 0x170c2e2825b04ba 0x9f404586551142 0x1f3c4ad87091386 0x7246e387e71056) (w 0x174c20481a10942 0x12ba0a9c15300a6 0x3152538c28f14e2 0x140c1d6857b1ada)) (q (w 0x224c48a85b1095e 0x195432c865d10f6 0x10e42e982d905fe 0x35b613f8a7a97af) (w 0x371e35e85c10dbd 0xb226e5c5c110c1 0x17043f74de183c2 0xedc3f84de5848e)))) (q (q (q (w 0x37a656687f09bcf 0x1bfa6f5c27f0d21 0xc0412e8ded8116 0x12bc352865f0bde) (w 0x11ac6678d8710de 0x89c11685bd086a 0x26e402985d30df2 0xa7c66c81f505ce)) (q (w 0x63c0e482cb059a 0x54c0d082e71ac6 0x21bc6af87b6999f 0x13423dbc54d00a6) (w 0x1edc2a084dd1972 0xb2c14f82f31bae 0x126449d47b78ba6 0x1fca6afc3290656))) (q (q (w 0xa7c6e94def8b86 0x33623dbc2cb0f6e 0x36c416587b7053e 0x12840c781c91abe) (w 0x333c0a984090342 0x1ede2e0884c82a7 0x291e1db8a4714f9 0x291a667cdb51055)) (q (w 0x101406d4df184fe 0x1d5c0b38834880b 0x29f448b88d69be7 0x2646b882fe9beb) (w 0x1be466682f89ae3 0x1b7634086dc9bef 0x1d2440c848b1231 0x1f8c38283b904fa))))))) (q (q (q (q (q (q (w 0x246602981530342 0x24646fcc49f03a9 0x232423d81809233 0x37e440d4dfb8dba) (w 0x218248cc1531232 0x33826fec8350b8a 0x15bc256850315ae 0x196c32e89bf122a)) (q (w 0x2b5e1db827f0602 0x33866668d9f05f1 0x146c6e48ad71ba5 0x367467082e91202) (w 0x128422e8d5f1b2e 0x36ea6ffc1c90342 0x20ec67183010316 0x60443d86551002))) (q (q (w 0x1dbc04c876f135a 0x7240d08dff0fce 0x5e41d78d2a9b77 0x60454184ad0956) (w 0x195432e887b122a 0x124c248866a9a57 0x38062e287549bff 0x228c5bc4e038e96)) (q (w 0x136c26b882d0b5a 0x1fec2e288089147 0x15242988bc09c0b 0x35b453e837108f2) (w 0x26fc48a818117b6 0x197411e887b1312 0xc044eb86550cb6 0x11e604c85d304fe)))) (q (q (q (w 0xecc298c3af124d 0x12ac15683ef04ee 0x5dc17f8301095a 0x21ec30686550d36) (w 0x59c5bc82210c26 0x1d6c41c8c8f0916 0x26440a88550f4a 0xebc22089608f4b)) (q (w 0x11ec4e684ad0956 0x1d3c39d874b02da 0x34aa42aca830e8a 0x1e443fd85e51bfe) (w 0x21544518b7902ca 0x60c54180cd0216 0x197443d89150302 0x215616c82ff0caa))) (q (q (w 0xab41f782770a61 0xc0454184ad0956 0x195434d817705fe 0x884309887b0c1a) (w 0x2d7c2458b7902ce 0x1e0c3e387cd0e82 0x2643d288550fa2 0x12b46f18776855b)) (q (w 0x1de448a8c550b8a 0x122c17f8df50cba 0x1df43b6873905b2 0x36e2156c2ad0ec6) (w 0x29f425687f1075a 0x171443d87ef0d36 0x1f945f78b790916 0xab43a1876517be))))) (q (q (q (q (w 0x59c6b842ad80a6 0x1d343b7895b1056 0x7246dd82ad0fce 0xfbe0d080531232) (w 0xb3424581f512e5 0x7543a4818f1032 0x1c141dc808b04fa 0xb9c0d0881b0fc6)) (q (w 0xfbc0a980531bf2 0x10ba3d2cd690a63 0x26d435784f107ca 0x8b4202815b008a) (w 0x240414f85bb059a 0x1e9464a845d024e 0xfbc17389bb0a62 0x1a945bf82cc89e3))) (q (q (w 0x7540c788e71b62 0x1c141dc808b04fa 0x1f8c40d881f07de 0x54c02984f11052) (w 0x2284013825c82a7 0xc0448386551a56 0x17946ff418f8132 0x3340b280270a63)) (q (w 0x24540c0825d1506 0x195432e887b1142 0x1abe04c8301120e 0x1c1a0a9cd6902a5) (w 0x1b7425647a58b8a 0x23245bc48a38d4a 0x15e41478c8e924f 0x29f41d688691b5a)))) (q (q (q (w 0x21ec34d85c5095a 0x20e43ad848b16f2 0x14c04c85d3108a 0x26d614f8db292e7) (w 0x2ddc6ea4b7f824e 0x1be417182cd045a 0x9d413f88351b66 0x1fec3a58837031e)) (q (w 0x63e6af882d0f22 0x17144338b7710c5 0xb3411682270b86 0x11e46d986f905c6) (w 0x10ba0c7cd5f031e 0x56c196834707f2 0x4c2bd845b0792 0xb3465c8cdf045a))) (q (q (w 0xa7402582e30a6e 0x20d42d28db30df2 0x1d2c357827504fe 0x174c41687910ff6) (w 0x357c5bf818f090a 0x122c6d143c9824e 0x2dfc093818f0792 0x2dfc66c818f9abe)) (q (w 0xf260298d5f12e6 0x36ca357cd5f16fd 0x170c3bd49738df2 0xf243b686af1783) (w 0x54c24f84f10342 0x1fca1e4c91907de 0x1fac3f285c3136a 0xfbc0a981270792)))))) (q (q (q (q (q (w 0xf2643b8d7e82a7 0xfbe0fd8b291789 0x9fc278c98f0ef1 0x1bdc50b876e8d5f) (w 0xb6453249198efa 0x3542c04a178872 0x2ca621a8a5a94cb 0x1d5262ac2330521)) (q (w 0x16aa695c7571a96 0x1bea26dc4db09ae 0x89c2bb4d69875a 0x352c5968b849ae3) (w 0x2e162e9854d0a86 0xc0c0fa82d10599 0x9d41804db184ba 0x206408787cc9b73))) (q (q (w 0x9f40d986909b77 0x82c4cf4691810e 0xc5418784f89bab 0x37e62a68dc29bc7) (w 0x28da52bc47b14ad 0x1a9434d88c91286 0x28dc52b84aa946f 0x32940f38d1e946f)) (q (w 0x240ba4a57853e 0x170c4134e07800e 0xffc06d4e099032 0x3382705c15d02aa) (w 0x546754ce18df2 0x146c2de4ceb8016 0x15e462a85749c1b 0x7946f04c558ba6)))) (q (q (q (w 0x383e11582cc9bc3 0x3152708c1b3146d 0x146c4804c55851e 0x11e4670883505d2) (w 0x117468281b302f6 0x232e46586dc9c27 0x219c6eb851b1bf1 0x38562e18d0512ca)) (q (w 0x180419c81fb0229 0xc1c2f285db0ce2 0x9c52083ab069e 0x5b40b5847b0902) (w 0x22844c4818104ba 0x241c32a81db10f6 0x4fc709830113ae 0x14c04c84090366))) (q (q (w 0x352c2a68d3e822b 0x14346eb84d10c03 0x11742e9890112ca 0x14341748ce08a1b) (w 0x34140bd88350e0e 0x9f413f827508ba 0x143602988a5022a 0x21842ce8d9b1395)) (q (w 0x3854480467190ce 0x5846fb4d3f88ba 0xbfc32a887b0302 0x143469f82d105d2) (w 0x34140d9811504fe 0x14c04c88a508ba 0x2614677825c822b 0x36b432a823d1142))))) (q (q (q (q (w 0x6cc23c830113ae 0x171443280530132 0x45441c85c310d6 0x9f415687148a1b) (w 0x6cc029817b0a1a 0xb8c65c450d822a 0x9c6d44d3f92e6 0x170c5bf886a9b37)) (q (w 0x45442b88390a1a 0x21543e64115914a 0x14c08a80990366 0x2640d988548a1b) (w 0x5b40b58d9a90ab 0x21ec450818104ba 0x5ae18089070caa 0x5ac13e82ad0df9))) (q (q (w 0x143442a87830f8e 0x10240d9817b027e 0x229408a80990b4e 0x1534605416b80a6) (w 0x2dfc6eb818f1b66 0x49c2d3882f106a 0x229408a816b08f2 0x1a4223cc1b300a6)) (q (w 0x25cc5bf871305c6 0x11e42e18d5f031e 0x4542d3816b024e 0x45645281b300a6) (w 0xaf20b5c5d31321 0x62c671418f8c96 0x338a23cc8011076 0x143622e859d14a2)))) (q (q (q (w 0x195443d8b790e99 0x20ac286895b0606 0x8a427d450d8132 0x2e6a325c5d3046e) (w 0x1a462e984cd041a 0x14c28681a70e99 0x229441585c31086 0x22040af450d822a)) (q (w 0x27d402582370546 0xf742d08ce30b26 0x5ac596845b065a 0x2104384854d16ee) (w 0x174c13a827f04fa 0x143242ac8011076 0x210c41f885516fe 0x14c0a985c30b8a))) (q (q (w 0x454452882b1076 0x14362e98bb2822b 0x1bd242ac5d316dd 0x1aa2452c1bf038e) (w 0xecc6a049738232 0x26461748e0c8767 0x864c489430041 0x16c229dc1fb0a75)) (q (w 0x1f325b7c2d90872 0x17144114b419682 0x2dbc42f4b9b9032 0x188c5ae4bb38a76) (w 0x280650085bc8c47 0x228a5aecc9710a9 0x71c04583010cbe 0x2cae59583009147)))))))) (q (q (q (q (q (q (q (w 0x2d76666801116b9 0x20e2605cd610eb5 0x323a6a0c7cd05b2 0x19726b0cb5f05b2) (w 0x6fc1808ad71652 0x2ca641a874b076e 0x1bd43ac8d971b39 0xedc56b88a3037e)) (q (w 0x170c2e28d5f0ce2 0x1d4c1e4869a8ce3 0x272c6a284a90992 0x1d5c3aa8759076e) (w 0x19c421a8a41037e 0x17421e4c5c30b8a 0x19c42ce89cb1b8a 0x121424587550eb2))) (q (q (w 0x357c2e285c30792 0x2b5e6bd8ad68793 0x1f643a08b3d037e 0x6fc2458ad69af7) (w 0x35ec1e488250e92 0x36f21e4cd5f1652 0x1d2c41c81bf0872 0x12a256bc819106a)) (q (w 0xedc21c82fd122e 0x245e3ab875b1816 0x197421c89151ad5 0x245c0df83011482) (w 0x16bc4fe8d6c922f 0x196432d8893137e 0x1d6c605843905fa 0x245c24288d90916)))) (q (q (q (w 0x27f62458df4922f 0x20943a48951037e 0xf261e48ad7122e 0x245e6fb800b12f1) (w 0x62c4c88c2f0e0d 0xc0432e8915122e 0x263c3fe874b037e 0x544c18dc68317)) (q (w 0x325c37c80110016 0x334c6d14ad796ba 0x2ca656b851b05d2 0x290421a899115ad) (w 0x62c59481bf0916 0x2f5c48c418b9abe 0x1d8c39c877d037e 0x228c37a49198ed6))) (q (q (w 0x2d7447f828f075a 0x140c2e2875516ee 0x1d6c6058439112a 0x29c45b748958e96) (w 0x20e448b8c610872 0x15e248bc5d30f9a 0x32342e2828f1b5a 0x29042568439075a)) (q (w 0x245448b848b16aa 0xc0432c865d1126 0x15942e98895037e 0xeb462a8578912b) (w 0x245441184ad0a9a 0x6fc17e865d0b8a 0x1d244a886210916 0x24646af88951032))))) (q (q (q (q (w 0x14c2e983c90316 0x36746e7418b822a 0x216a1e4c4351b2e 0x272c6a284c91afe) (w 0x37f434d886710ee 0x1f641e484ab0b86 0x236441a8757037e 0xf2450b88688793)) (q (w 0x20943ab81bf11b2 0xf2613f8a050fb2 0x174c28d82e919a1 0x174c13a8c7b15ae) (w 0x224c48a8916912b 0x6fc17f86590cba 0x34aa48bc74b1a82 0x24542e284af075a))) (q (q (w 0x1b32538c2ff0cba 0x2b5e008800b002a 0x2bc3a984c907b1 0x34ac2a68d27075a) (w 0x1d3c2e985c50eaa 0x31f239dc7450e76 0x11dc3aa894f1a4e 0x1cec25385c508ea)) (q (w 0x10e40b58a7115ae 0x9fc3ad8c0b0dea 0x174c13a8c7b04fa 0x31c0318c92894f) (w 0x2eca39dc5790192 0x1d3e5bb8d270a06 0x1a7443288771126 0xeb425685c50d36)))) (q (q (q (w 0x323438a804b0e76 0x21924a7c9530872 0x2cd23a7c2d90e9e 0x292c28186d707ce) (w 0x12c3dd8b770bce 0x1f7437e8b4105be 0x35843a787d10f06 0x21dc44982ff05a2)) (q (w 0x1a742e285c30cbe 0x253c25586a50d36 0x245c25381bf0916 0x174c63d827b04ee) (w 0x129e13a827d1232 0x12c32e88730e75 0x1c140df848b05fe 0x20643a489510c42))) (q (q (w 0x9f41e48895094e 0x14c2e9818b04ea 0x228a0c5c153022a 0x14542dc43c98772) (w 0x263c33844a785d2 0x127c3b6845d0d5e 0x1bdc13e83c88b73 0x1ce40df85b9055a)) (q (w 0x454029849f0eda 0x279c42a418b8316 0xb341158e0a855b 0x357c6b38db305c6) (w 0x62c0a984a1023e 0x36cc14f8bc08793 0x127c09387730eda 0x62e0c581150792)))))) (q (q (q (q (q (w 0x4400580150d89 0xb6115802c8793 0x26e42e585511b05 0x179e2818b768b73) (w 0x9f442084790e11 0x2eac6ed447984fe 0x7ec6bf85b90d6e 0x338c41e84c905d2)) (q (w 0x171441f8d451396 0x206c400847919b2 0x1ed43e7882b093e 0x19c628d8cd288f3) (w 0x62c08a84790edd 0xccc07b86b288f3 0x349c025883d02ba 0x2ddc2818ce3046e))) (q (q (w 0x1c24667881b0f76 0x9d413f827d1082 0xc841c48a108d5f 0x1b5e2e980af0a7e) (w 0x1b5a3a7c65f05f9 0x221442086d78a9a 0x1adc6bf853b0992 0x206c41d883d0e9e)) (q (w 0x23fa357c49f0d5e 0x2bc66683890a22 0x174c2a689ed1666 0x192c525474f899a) (w 0x3334193846d0472 0x20ec2e98985015e 0x4740ae446d899a 0x8b411c864b17fe)))) (q (q (q (w 0x11b42a88b7519c6 0x127c400883b0ba6 0x172c44d446d899a 0x2f41908323015e) (w 0x170c42184cd08da 0x1abc415849f0ba6 0x256c66787b50f9e 0x4543b7815308f2)) (q (w 0x383c0ae446d8316 0x26d46db447985c6 0x11b408f882b1076 0x45608a818b0ede) (w 0x474209832f1729 0x5720c5c5d301ee 0x13ec291846d8456 0x1ed608a8ddc8d5f))) (q (q (w 0xe441cc80c90dfd 0x30f411c82331582 0x247c66985b90bb2 0x325c35a82e914a2) (w 0x272c2ce84c91afe 0x1f843f585c30fe6 0x1f9424f87e30f8a 0xebc0488a5e8b73)) (q (w 0x4441d984a90756 0x103c209847508fa 0x1ad2088ca97122a 0x17a429d84771646) (w 0x17a60fd83b70a0a 0x35fc35a891f0221 0x17a43f886d70992 0x1fac2dc87f517f2))))) (q (q (q (q (w 0x1f8c3e287870fd2 0x127c60187ed0fca 0x4543d587e702a6 0x35143f945b98f6a) (w 0x1d0a2f4c7e50b86 0x83400547bb8916 0x4441978b950a02 0x1aba088c5d3123e)) (q (w 0x15ba325c64b0ba6 0x94216ac5b105aa 0x1742325c5d30c96 0x16ac2a485990da6) (w 0x62c3258503154e 0x127c254869b1286 0x44437187bb099a 0x13343a787f1076e))) (q (q (w 0x1fd45fc85c30fe6 0x1fa43f581530bd2 0x1f843d587e70f0e 0x1f9424f87e30f8a) (w 0x4462dc87b5022a 0x247c48a8acf17b5 0xb543564153876e 0x1b8c35a86cf09d2)) (q (w 0xedc2e181fb02a6 0x34944b041538a0a 0x2f6c1b983770902 0x15a20c5c957123e) (w 0x18fc367825f13ca 0x54c22084450316 0x1b5c3f883b70a0a 0x1fac2e989cb0fea)))) (q (q (q (w 0x7ec3ef87870fd2 0x1fcc29587c50fda 0x2fba16ac7e50b86 0x15a622e859d14a2) (w 0x60c2dcc1a90e85 0x247c56783a68bd3 0x220c274464b922a 0x23fc6a5850304ea)) (q (w 0x13a413a85e68d5b 0x192c31f86b504ba 0x54c3f886ad075a 0x14ac0fd87870fd2) (w 0x4140858c2a82a7 0x1fc435685e9075a 0x1fa44ab891f0316 0x13240fd87df0f0e))) (q (q (w 0x14145bb87f08317 0x97427482750a06 0x11140c5863f0d6a 0x15a43fa81530882) (w 0x170c3f982d50992 0x358c3f18bdf0fca 0x1fb40fd87650fce 0x1eac0888ddd0f8a)) (q (w 0xa6415e4153822a 0xb5654d838c8317 0xcec210832d0b2e 0x2cdc5f78691172a) (w 0x1f843f585d30942 0x4446e887f3099a 0x4463da8153022a 0x4543f981151ba1))))))) (q (q (q (q (q (q (w 0x1fac08f89b482a7 0x4440a984090942 0x2dfc3f14569822a 0x4443f581530ad2) (w 0x17fc4b04111822a 0x54e1198ccc822b 0x15a61ba816715e5 0x179e245892516f1)) (q (w 0x17a643285c51071 0x17fe42c85c51061 0x1de2325c7a50e1d 0x1be468f4691996a) (w 0x1abe08f82cc8d5b 0x7a367c3b70bcd 0x31da00fcdff0bf2 0x338236bcb5d192e))) (q (q (w 0x1d3e64b85d318ee 0x1e9637a85e70e0d 0x1ed639981c50fe1 0x20060d981ad0e41) (w 0x20ee4128e111069 0x21ce2e9895d0219 0x225607f843b146d 0x1ab600a8c970d59)) (q (w 0x54008800b0f25 0x1c640dc87389147 0x21441e449179002 0x2466199885a8793) (w 0x12ac25783b711b1 0x1b7c2e28792924b 0x1b3e04c86ce929f 0x280a451c82f1145)))) (q (q (q (w 0x25762e983ad076e 0x1cea4dac5e70fc9 0x1bfc147895d0472 0xeb41db83b90fe2) (w 0x74c5f789b50ba6 0x1d945ef88010e86 0x1cee25182550222 0x1bd24dac70b19d5)) (q (w 0x279667287170386 0x37bc5188a69150d 0x22ac34d85991286 0x257464087e3095e) (w 0x8bc11482370fea 0x10ec3f282d105ca 0x128c12a81110e42 0x2fbc39d849f0fc6))) (q (q (w 0x295c5fe80b492bb 0x127c2e287ef194a 0x1f946f78af50fca 0x2de239dc73b12ba) (w 0xedc446495d8132 0x27b625184ab095a 0x972501c08b0e0d 0x20d43838a030502)) (q (w 0x297e37c8982946f 0x25945b0851f08dd 0xc45184a6999a6 0x2a6e04c8bcc94e3) (w 0x2a9e45185c51991 0x79a567c32708e5 0x219a56bc12d026a 0x2645b84af3876e))))) (q (q (q (q (w 0x2641db88b29647 0x1a6c1dc8c1e9167 0x7cc0058c989653 0x1b3c3ad4b358022) (w 0x11ca367c8691072 0x2d56216843306be 0x1de2562c59d1589 0x2f8434d4b5d876e)) (q (w 0x15ba5bac3b7095e 0x2dfe28283bd0502 0x262a5d5cbc304b5 0xa04571498b8872) (w 0x2ece11984fa95c7 0x209247cc8f904b5 0x6725e0c7330876 0x1c525e6cc330266))) (q (q (w 0x9544374bd78116 0x6460c88ca890df 0x100a5d0c1211741 0x15745a744038ab2) (w 0x282e1598a0a969f 0x24225f0c4091859 0x15646aa4909893a 0x2ffe24e8d4c97f3)) (q (w 0x18b2439c51510e5 0x157405e462d8652 0x1e8e18d87a2817b 0x28ea615c6e7197d) (w 0x127c5e64a3b8ba6 0x26de63d89b6979b 0x34c2252c2a30949 0x13641c34c2d8646)))) (q (q (q (w 0x13660d78d7c870f 0x1e22b4c1a50ad1 0x37c0c84079836a 0x23b624e88ec8323) (w 0x1e8a316c31d0c59 0x168454247a3864a 0x30b618d8c2c950b 0x179a52cc1a914b1)) (q (w 0x4a40f141a98352 0x314441c45e7825e 0x122c37a4c2f906a 0x9542b14c338e0e) (w 0x3186197836e98ab 0x1ac1578c7f12ed 0xabe0998199033a 0x2f124bbc5030af9))) (q (q (w 0x31ee2b78c77918e 0x267263bcc77178d 0x170c41c4c7d8132 0xc4c2c74c8d90d6) (w 0x32661bf86969927 0x21c654c1a516f1 0x1dec38988370eb2 0xf5c1998830996b)) (q (w 0x170c45143d78826 0xeec5e24cbf97c6 0x31de1dd8c76978b 0x1cc2668cd750fed) (w 0x25ea66cc823087e 0x320a672c2030abe 0x1502675c2110ac2 0x50c2d54d258abe)))))) (q (q (q (q (q (w 0x17f444980b90b5a 0xeec5e386d10d92 0xc3c18f8ac88287 0x50e2828142863f) (w 0x25fc6258a131451 0x2ce419645fd8782 0x2ace57d8ab29453 0x1dd438c81430ded)) (q (w 0x2f0c34887790efa 0x209421c88408287 0xa7465b469190d2 0xc6c189831e9593) (w 0x199e04e8666863f 0x4b42c983fd16a9 0x2bee1f08a890542 0x1bfa59cc2e115cd))) (q (q (w 0x71c6134cb78386 0x28845184c2797e6 0x4b45114a21853e 0x32b432e4d2b853a) (w 0x26ec4a486a29a63 0x7244b149498232 0x35360df87569a83 0x29da6aac1270769)) (q (w 0x135468f4d638146 0x122c0844d6b816a 0x35ee05181d68213 0x367c1018c0d133d) (w 0xa7c12082f900d6 0x1fcc08487e49afb 0xa7c6b541098fc6 0x1e243a181091ad7)))) (q (q (q (w 0x3dc5fe81290266 0x1d0c52c87e48213 0x3dc39084471b07 0x1c8422381090eca) (w 0x365e5108dd28213 0x2dd43f141098212 0x32040844b759a56 0xfb43f141098e42)) (q (w 0x1b1c21a84391312 0x1bfc1de8b7f15c6 0x2ff408f8c870392 0x360a571c7ed0a0a) (w 0x1a5c3f74b7f81ee 0x2b342e083710a92 0x14143c48de51646 0x1fcc5ba87f30fda))) (q (q (w 0x1d942828b7f1442 0x17063f6805315c6 0x10e43f181271b2d 0x16e43b245c18b82) (w 0x2b360d08c870b73 0x2b34571cbfd0b71 0x35aa084c1090b82 0x21ec0c145c1801e)) (q (w 0x9fc1db809911d2 0x4225bac719159b 0x21725bfc0531b7a 0x2dd26b5c8310b86) (w 0x111c251833f0266 0x26c0eb4b7581ee 0x335a6c1c19f0332 0x2dfc2238b751442))))) (q (q (q (q (w 0x1c5a5bac10900a6 0x4245ba81bf038a 0xbe411e89d696eb 0x366e14f8d1e9b2f) (w 0x368e09385c11c11 0x35ac32d85051641 0x9fc6d18a210602 0x10e45ba80530212)) (q (w 0x2b343b54b2196fe 0x1ede3db8852959b 0x2eea5bec12716f9 0xb8c32a82c71142) (w 0x207c11e8ccd0602 0xed414e8d2b05f2 0x42413f8b2116fa 0x2dfc21c8b7500a6))) (q (q (w 0x3dc0938acc9643 0x2b3417a8a22959b 0x3822566c05302e6 0x2df451083b51a56) (w 0x2dfc21c8b21159a 0x1ce2566cb750212 0x6fc0d08b75190e 0x2c860848acd0366)) (q (w 0x25ca5bac1730e71 0x5c43664973823e 0x2c845ba873916fb 0x42456681bf0366) (w 0x2b362e08dc88213 0x60c43d86551a19 0x2b3409987790132 0x3722566c05301ee)))) (q (q (q (w 0x1ccc5668b219442 0x1de2566c1090fe2 0x49c08f86911076 0x2c843f884a301ee) (w 0x2d6241dc109159a 0x222c1804acd91b2 0x1ccc08c8b209117 0x1fc441d86c5159a)) (q (w 0x49c348483b8212 0x288407b8a59111a 0x1de43ab88351b92 0x2c825bfc4a302e6) (w 0x20ec5bf86c501be 0x4243f88d4d0212 0x20ee65b87208213 0x2c860d08c87145a))) (q (q (w 0x1c6c35489730331 0x21d643a869a8d53 0x424b9c48b14f9 0x32cc2a0820309c2) (w 0x13446eb82410abe 0x42412082f9053e 0x2eee1ee859296ff 0x35f46eb84d11961)) (q (w 0x321e038807302e6 0x20bc6588a791b41 0x1cc64384dd09c6 0x4245bf807180e2) (w 0x321e6aa871a96ff 0x32c6121829d05f1 0x1e4c2e18d9b0d79 0x4fc17846bd83ce))))))))) (q (q (q (q (q (q (q (q (w 0xc7c6438de103de 0x1af635e831f8812 0x138c35182031999 0x321e52e8a7901c6) (w 0x32c417c84d51bae 0x321c3db4cb7853a 0xbe426a8203199a 0x4b414e8cb10d46)) (q (w 0x128c65b86bc8d47 0x1f923dbcb7f0212 0x128c35e47bb8f76 0x80c60382c68d7b) (w 0x90c2a084e1002a 0xb1e2688dd70abe 0xb1c52e86e70ba9 0xb1e07380df01ca))) (q (q (w 0x4245bf87b70d7a 0x6fc0d987388213 0x6cc3ba45b98b72 0x71435446bd8fda) (w 0x170c2e0886a8d53 0x157c33347b79072 0x9fc19f8dde96ff 0x32c43e189490eb6)) (q (w 0x1b6425188390bd2 0x4243fa88690f6e 0x170c05a886a8f6f 0x34aa643c8390bd2) (w 0x1edc64386d90d46 0x5cc36c46a38212 0x1b3c3e147b782e2 0xb1c4a4407180e2)))) (q (q (q (w 0x225439b80710db2 0x1a8c3db877d1052 0x34aa3e1c1091072 0x1f0c03886d9058e) (w 0x42435187b70efa 0x1c40df875a80e3 0x1d82038c1090fea 0x2e2c1f2832307e6)) (q (w 0xb1e401832c8213 0x375a351c38b06fd 0x25043f747619282 0x49c5ac87308f87) (w 0x1e343aa85c10916 0x348c51087c31282 0x1d842e28071053e 0x30643c0480380e2))) (q (q (w 0x17042cc81270e52 0x250461b878d14f2 0xa7c6918a210baa 0x1c440187e50ec2) (w 0x1d860f2878c8b83 0xd7e1af836302b5 0xd8e28e8a3f06dd 0x1e0626882f719b5)) (q (w 0x375a401c31f1221 0x1e062e080710f02 0x1eba658c55b1445 0x14741b1857d138a) (w 0x2d0a1b1c39d065a 0x1714398439d86b6 0xeb41ce84471832 0x49c20d842506c6))))) (q (q (q (q (w 0x172c6588d9f01ee 0x5cc2e685d51afa 0xf8c18f807300ca 0x266418980e709c6) (w 0x128c14f8a5d14f2 0x1e042e0816100e2 0x39c2cb431f89aa 0x2504038436381ca)) (q (w 0xfec54e431f863e 0x71c0e286f2873b 0x2c8408f8a2d0947 0x1aa43c445c18342) (w 0x5ec58081990b82 0x6fc5be45c18342 0x16e2354cae302e6 0xc7a2e0c31f0b82))) (q (q (w 0xc7c2e086a90b72 0x1d0c0de86fe863f 0x321c36c45c1914a 0xc7c64646d9863e) (w 0xa843af8af48f03 0x348c36c81290f02 0xdc467a412980e2 0x20a444a87368ebf)) (q (w 0x6cc41c8d2b1292 0xc7c3fa81290efa 0x4a60388d230db2 0x1b663bc8b390e31) (w 0x9c4139822f1999 0x1ebe01d84308f03 0x225619085510c35 0x2eea4a4c51f1559)))) (q (q (q (w 0xf842cb49c58b42 0x10a2590c2a11603 0xbc25bec313061e 0x7946f082cf023e) (w 0x15d25ddc1ef03c2 0x24aa643c4df09c2 0x230a646c8d704fe 0x2bf2658c31b061e)) (q (w 0x134e26981e715ae 0x2f8414f817312dd 0x2bf61438b1892df 0x1ee265bc27504d9) (w 0x282c6a74cf588a6 0x35360a689649417 0x1bca6a7c1fb11e1 0x4c45884d558376))) (q (q (w 0x35ae0908d629623 0x366e0db81c10de9 0x353e3ec8d4f10b5 0x67a6aacd550e2d) (w 0x7bc6414d9f976e 0xa1c5774da183c2 0x1efe6a787be95df 0x26e26d1c08b1b2d)) (q (w 0x1f624dcc1f105d6 0x1b126d4c6fd1a3a 0x10a26d6c17102e6 0x203c1964db386ba) (w 0x4746084db790a2 0x17ae2f582fc9b8b 0x55a6e3c1730995 0x15340574dc981e6)))))) (q (q (q (q (q (w 0x35566cd8d549b9f 0x1f126e8c9d90f89 0x1d945ef87ed19da 0xd4018843099db) (w 0x377e5e180529bb7 0x37860d781a70de9 0x37963b689a70fc9 0x1f926f7c1b30fc9)) (q (w 0x1db2705c707038e 0x69c3a54def9bde 0x68c3b24e0d8eda 0x1c5a0d1c7430e42) (w 0x2e5c3f24e0f8356 0x38460988b88972f 0x21fe67f80fd10fd 0x12b263ac4dd18e9))) (q (q (w 0x2ca61dc808b1652 0x128c39581c10e11 0x28415081e28947 0xa866f7882a8143) (w 0x228a67fc3b91a75 0xe4439e4d3b851e 0xe441cb86f08e7b 0x28a64d78a289c27)) (q (w 0x325219bc3371489 0x341450e4a4585ce 0x52e24f814a943b 0x2bfa707c1a71c1d) (w 0xd7457b4aff85a2 0xf1c54749099212 0x238619e88e0951f 0x1f943a581bf1055)))) (q (q (q (w 0x1d340d3876e95ef 0x33aa70ac5b90fce 0x4440938ccb192e 0x24e40bf4ceb8936) (w 0x26bc21084f89c2f 0x137e2e984dd09be 0x26be2a685571659 0x13341cb8b370931)) (q (w 0x2644834e198da6 0xb1a70ec0f71c37 0x4d40fe4e1f8aae 0x38860dd870683fb) (w 0x1f94711c1bf0e95 0x389e13f82fc9c4b 0x35342c882c11761 0xd9c5d684d5160a))) (q (q (w 0x34144b289290a26 0x2c62289c59d0b6e 0x38a63f388411792 0x20ee251883b0fcd) (w 0x2e52715caa114f9 0xcec5a28431006e 0x1dd2716c55d099a 0x1df43bc8e2f9572)) (q (w 0x385e07e8e169c63 0x384a719c4531251 0x213271ac8f51c32 0x31d45464e378b8a) (w 0x2d241814a8d8aae 0x12a41db87b49c73 0x371c37944a98956 0x1ed60db81bb0e36))))) (q (q (q (q (w 0x1b345ba84cb1b35 0x1b360bd87b50e2e 0x2dd638c81b70e71 0x4c40ce809f1aa9) (w 0x1b365cf849b0d9a 0x68e0d18e0f16e9 0x126c7098a130c3d 0x288230fc55718f2)) (q (w 0x2c623d7ca310f5e 0x59c5124b758776 0x1cdc3ad877d0fba 0x31e63688bc6944b) (w 0x307e0458c1f0ca9 0x1024099896f0769 0x25be0fd8986876b 0x383e38681fb0df9))) (q (q (w 0x2a92594c3751651 0x126c69149f993f2 0x38ee24f8aea954b 0x2ca63f78b290dfd) (w 0x28c271ec8eb0f19 0x330a10ac215026a 0x108c5184e3f9692 0x38a2720ca870416)) (q (w 0x36225bdc7e716f6 0x14026c4c561040e 0x38a62b083410426 0x2ca625689751651) (w 0x1ccc721c0fd18d5 0x2602722c7d90ef2 0x28ba723c3970716 0xfd41ce4a2f85b2)))) (q (q (q (w 0xfd42008a86873b 0x216c0fd87d89c93 0x37d2726c27f1c97 0x2ec2727c1c505ae) (w 0x69c43f44018802 0x2c146a68bb09ca3 0x2eb62db8bad06ce 0x33fa6a6cbdd1c59)) (q (w 0x6c634681b10902 0x20ba346c49b15d5 0x171442c4e2d9c6e 0x27a42e2870e9c6f) (w 0x17342c84e538cb2 0x394c49188f10532 0x376426a8e3703f6 0x9f449589e89cab))) (q (q (w 0x20c438381fb1caf 0x17a472a87e51406 0x385a72ac1a1039a 0x1d543bb873102ce) (w 0x385e71b81fb0b8a 0x15f413a863904b9 0x140c14c85910b92 0x7ec4918a2f11e2)) (q (w 0x2a3c5e18e371ca6 0x135455280531c2e 0xb6424d891d0342 0x24e649c8c6a9c2f) (w 0x1ca45478e570e0d 0x2640fd893901fa 0xb6470b876d1062 0x24740d08aa500a6))))))) (q (q (q (q (q (q (w 0x39546ee85e90936 0x247424a8a2b00a6 0x38b4719849b1252 0x2a965a08aa50d1a) (w 0xa4c38782991b45 0x1ed40b984cb04fe 0x1fbc39886df10c2 0x280c6cb4da38eaa)) (q (w 0x9fc14984cb0532 0x2e4c39489790f6a 0x17143a587e5106a 0x14c484814b1b46) (w 0xcec21880f718ca 0x2f2c43047b58936 0x2f2c41a4b938eaa 0x2645c985c50e96))) (q (q (w 0x1ed46ee8b4305b2 0x10c407b8c6500a6 0xf842f4849b0676 0x38b44948e331452) (w 0x126c5528495092e 0x73438747b59682 0x28a61d683bb098a 0x2f2e1e381cd0989)) (q (w 0x141451481b715f9 0x216443087310e1e 0xa1c5ba4a298eaa 0x1c1c28281bb1b47) (w 0x17143a58831106a 0x2f2c2f48ddd1452 0x125c24d890913b2 0x28a67168e331252)))) (q (q (q (w 0x1cc45478da30e1d 0x69c0b385051ca2 0x1d543bb885910c2 0x376424d82d90b8a) (w 0xa1c4d34e178bd2 0x14b46284e538112 0xe8443b89bf1572 0x2c644d386550cb6)) (q (w 0xe8628282d91c72 0x60c2c08b8d0c29 0x1962296c0fd1612 0xbfc0a28b8d8c0a) (w 0x17cc2ef804101de 0xa1429680950bae 0x59472983a10506 0x1ca407e8e5102c6))) (q (q (w 0x69c16c8791105a 0x1c1a077c8390a0a 0x14140778a8f1b46 0x20c441a82d9034e) (w 0x20cc41c87e50eda 0x126c5148e170e96 0xd2c7198aa51c0a 0x2d043da8e2d1252)) (q (w 0x51607e8a5881df 0x23c04a81050bc9 0x11145bc817f0cd6 0x20fc43d81670882) (w 0x19543cc884b0eee 0x2ba413a83030b8a 0xe041c883970e7a 0x41425d428385b2))))) (q (q (q (q (w 0x2de41d984ad0216 0x197443d891502fe 0x20fc17f81670caa 0x17143cc884b0eee) (w 0x1564141849907ce 0xb642428e051c76 0x38546ec85e91c02 0x1c1a141c0ef1c76)) (q (w 0x245425683b91a76 0x1cf413a83030cba 0x180c4754285890a 0x4441a08d3b0743) (w 0x3064216842f0e0e 0x12ac0fa80f70772 0x245447882b9095a 0x156432a865d125a))) (q (q (w 0xa6441c82d91056 0xfd44e283fb05fe 0x20ac16c82850932 0x385414188390fca) (w 0x3bc24285591c76 0x21846fa883e8507 0x14a142c2d90b8a 0x127c242828518ca)) (q (w 0x1d540df883e8767 0x1eca1d9c3b30b8a 0x20ac0df8df518ca 0xb641d9874b106a) (w 0x377424f84850bd2 0x21821d9c28301de 0xb646da85c51c56 0xf9e70a8dd90bd2)))) (q (q (q (w 0x20d441582d91c55 0x385425dc8390fca 0x121414183b307ce 0x28ba141cb4101de) (w 0x11044e443b392ee 0x12ac04b8091019e 0x97447882bb0a0e 0x22844968a2f122a)) (q (w 0xc0c32a86590cba 0x1b7a04bc2d903f6 0x62404f809b158e 0x8e452a80c915b6) (w 0x9f42be85270e1e 0xe04242809704ea 0x14c1cc83970722 0x1fbc432884b0f32))) (q (q (w 0x1fba296c5c510b2 0x17142ebc755037e 0x14b66da852d0be7 0x27c04d8ac70ec1) (w 0x8e452a89cf15b6 0x9f42be85270e0e 0x20ac0df809704ea 0x1d2c41c87e51062)) (q (w 0xe04296882d0f22 0xb1c2ad80531c0a 0xe441cb8e2d11ea 0x121426a8b370932) (w 0x1852293c28301de 0x25c5bc82750766 0x1ddc42c809903f6 0x17143cc884b0eaa)))))) (q (q (q (q (q (w 0xece70285e91b6a 0x28bc296c65905fd 0x25c13a857d0a06 0x20c441582d903f6) (w 0xecc41687911072 0x2d042938e151bba 0xb1c2ad80531c0a 0xe042428e2d11ea)) (q (w 0x2cdc24c83970722 0xece077828309aa 0xa1c3988d6b0e1d 0xedc52380531152) (w 0x218428282d9050a 0x171443287ef10b2 0x12ec1f3849f1b6a 0x17142eb8db4850b))) (q (q (w 0xa0c1d9828515ee 0x3be5a0848501de 0x13846328d4d0659 0x1b4c59b849b092e) (w 0x325a141c4cd1c32 0x2bc63a87bd0a3a 0x125c2a685570c3e 0x28bc32c4285892a)) (q (w 0x35840fd85050606 0x7c4424885704fe 0x125424b89291b6e 0x216c5d787108767) (w 0x8fc318866e87cf 0x93c0fc83770672 0x9741d383a904b6 0x1c341dd808b0ada)))) (q (q (q (w 0x14762828a2e8977 0x7ec28e8bd704b9 0x26244df83e70976 0x195432c865b1142) (w 0x2f2c4ec8a050606 0x14c24d84091212 0x12ee229834b064a 0x18f45478a0507cd)) (q (w 0x2de407e86170e66 0xb640fd80991272 0x21a43ab885b0ef2 0x25743ba43e780a6) (w 0x7ec28e45278ea6 0x195432c887b0a4e 0x17b2293c2d911ae 0x1d6c3be8cef0132))) (q (q (w 0x12ec1f3827f0a4e 0xf9e22980530936 0x235c25dc51d0cb1 0x20c441a82d903f6) (w 0x14ac1d983e71072 0x126c36a8053092e 0xece0778283050a 0x21bc1dd808b0c81)) (q (w 0x24e21f3c7f10dfe 0x1c843b2851d81fa 0xf9c5478bcb13b2 0x24a471981fb0a0a) (w 0x1fac3f687f50fe2 0x126c36a80530766 0xece0778283050a 0x2f2c5a48b750df9))))) (q (q (q (q (w 0x149e3e9849b1212 0x19546d48a8f1c71 0x2de430b887b137e 0x9fc29387630132) (w 0x1f644948e330a0a 0x1f4c3a087d50f8a 0x125c1d987cd0fba 0xa1424d86d500a6)) (q (w 0x1cb21d9c0ef0506 0x6dc17a8773121e 0x138c3a88591034e 0x1b32293c1a109ba) (w 0x1bda2ebc1a11212 0x175c2f6c7390376 0x38cc2628c4b1bc2 0x125c24d85271252))) (q (q (w 0xf9a293c1a1092a 0x131462587c503f6 0x1fd43f88e330a0a 0x68429387eb0fda) (w 0xa1424a80530766 0x3bc24d86d50506 0xbc6ed8a54850b 0x16ba1d9c431068e)) (q (w 0x33c1d984350b02 0x248c6a782bb01ee 0x9ec13b852d1126 0x7ec04b827510de) (w 0x203442d884105b2 0x1214434884f0f3a 0x7ec51740978702 0x20f444286590767)))) (q (q (q (w 0x149e16c8df511ae 0x1df2296c12114ed 0x2045eb852d0d9e 0x276435285ef04ba) (w 0x21146778df514fa 0x121404b827f0a4e 0x14146f8409791ea 0x1f743e787d50fb2)) (q (w 0x14c1948e35012e 0x12141ce86d50932 0xa1447a80ef0506 0xdfc1468666812f) (w 0x15343788981182e 0x1a403780be8baf 0x150c0e9823906fe 0x1d3c179811116ee))) (q (q (w 0x305c4e285d71b56 0x153471a86f10932 0x357c24f85d311ea 0x2334375842e80d3) (w 0x23c415c81f501ee 0xb6417f8655125a 0x9bc144874e8baf 0x6a467f80810e2a)) (q (w 0x1df442283b702ce 0x175c41c875b10d2 0xfd44e283fb0532 0x12141218e470932) (w 0xfd624f85d311ea 0x1de444681450e65 0x51641a87571082 0x5142938df51089)))))))) (q (q (q (q (q (q (w 0xfd4029811113b2 0x1ea20a2c49f090a 0x291c040809904ea 0x1d8c1db85050352) (w 0x1d043e787d50fb2 0x1a40a287cd0fba 0x121404b85d3093e 0x25e14280ef0506)) (q (w 0x5163ab81bf1081 0x4845688c0f0331 0x6dc0dd872b0e12 0xfd624f81a10e9a) (w 0x20432081fb0e81 0x1d4c38b852d0a0a 0x71445283b70eb6 0x51413f83f5037e))) (q (q (w 0x127c36a894100a6 0x3bc14180971c2a 0x19b435f4097850a 0x13a422881df10da) (w 0x1a7c13c8877137e 0x141453e8a470d36 0xe0471a81fb0fe2 0xe7436a849900a6)) (q (w 0x23d4295857f090a 0x1f9c3fa87ed0fd6 0x2644f887aa84f3 0x291c0d482750102) (w 0x1d943f88505076e 0x9e42e9849f00d2 0x1fb43a187e5090a 0x662034c7e70fea)))) (q (q (q (w 0x1bfc0908ad115c6 0x6e40de849f0e42 0x1f9c03481a11c2a 0xa0c04b87430f8a) (w 0x291a034c28501de 0x6cc3be40978a0a 0x7ec28e40ef908a 0x1cc42e287288373)) (q (w 0xe2c1cb853e84f3 0x144a142cb370932 0x35ec0cf43f588aa 0x8bc08045138332) (w 0x1c242b4876e8203 0x20ac3a6883f1082 0x37cc68e8ddc8a4f 0x9ac04087a519fe))) (q (q (w 0x9ae6698ac50a06 0xb442b4c2ff1bb9 0x1a7c32f89bf04d6 0x361c2548b430d4a) (w 0x9ae0808e150a4e 0x32402b823519a5 0x144c0e9810104d6 0x10d422e841b0df2)) (q (w 0xbcc19483910732 0x163c5d28499143a 0x175426a8c15166e 0x16742428d2318ca) (w 0x9ae03483f511ea 0x1be40f7809f03ad 0x106c0cf8d830332 0x260c2c78ba51762))))) (q (q (q (q (w 0x17544dc859d186e 0xfec200451380d2 0x175e04f81ee8803 0x341c11a80c30136) (w 0x187e2778c9719a6 0x106c0cf8d830bad 0x260c2c78ba50df2 0x26e40eb8bb10c3e)) (q (w 0x2ca43f245d78b3a 0x21bc4f28d871482 0x128c60f89c28c63 0x21043848bc919aa) (w 0x10d4318883f0fce 0x187c66985b705a2 0x158c029859d09de 0x2ec420d81988c3f))) (q (q (w 0x175c30f858f174a 0x175425285130ac6 0xe442ce826b090a 0xfd420084990732) (w 0x3174669451380d2 0x13544c186f90a36 0x18c429345d78d42 0x10d468382350192)) (q (w 0x167428a8a5119a6 0x331230fc1d300a6 0x338c5af83c91c9e 0x187c4ed466797de) (w 0xe6428985d70cce 0x100424c85cf0722 0x1a41fa84851372 0x297a135c26b00a6)))) (q (q (q (w 0x341452883f5992e 0x1a42ce826b08ba 0x13546c4861e84d7 0x294420b841d0b1e) (w 0xe441cc8ce10bae 0x121420084990b9e 0x126c6af849f0b3a 0x144e5288ce08803)) (q (w 0x127c6af840108ba 0x1a42ce826b0936 0x11545d6892884d7 0x9ac4e584dd0b3a) (w 0x128c5bd440180d2 0x291c3f845d78fce 0x21bc2eb89e51482 0x27c36145d7886a))) (q (q (w 0x32452a809b0312 0x140c11c85d70c3f 0x199e1cc8391090a 0x20f40fd84a3130d) (w 0x128e43787cf0fce 0x1c8437f860f00f1 0x1a943c387df0e86 0x128c4f284a91482)) (q (w 0x6740f780810036 0xbe420d816102e6 0x21bc21a82210b26 0x175c26b81d7173e) (w 0x1fb432889e08c1f 0x12a452086a50f8a 0x66c04084a313ca 0x75c307829905ea)))))) (q (q (q (q (q (w 0x187c21a805310de 0x199c66982d1046a 0x25042ea81010a7a 0xe4436a8053090a) (w 0x294422e84990732 0xa0c47a839d192e 0x167413589cb0802 0x146c2ba460f80d2)) (q (w 0x15c2eb461f8aae 0x249c3b240578a06 0x290435287e50e86 0x21bc5e184a30952) (w 0x15c66982350192 0x38540e9861f0202 0x294421a845d0c1e 0x173c1c88399192e))) (q (q (w 0x100447a839d0932 0x167424286d500a6 0x1a413589cb0506 0x294420b890280af) (w 0xe2c2a18ce105e6 0x174c2ce84990b9e 0x144a141c49f0936 0x15c24f828307f6)) (q (w 0x167413589cb09ba 0x173453c405780d2 0x1fbc5c9877680d3 0x9ac2e28de484d7) (w 0xdbc6258bc310de 0xb440d18c97046a 0x267c02980f7024e 0x13bc54483b50862)))) (q (q (q (w 0x38cc10a833b09ea 0x13543738c371252 0x1754724806909ba 0x30dc034426b80ae) (w 0x2ca460c42838baa 0x149c6c3886f0c62 0xb8c70a81d30192 0x444cf822f046a)) (q (w 0x200c02985cd1912 0x10246328215076a 0xca42ea829f090a 0x392424c83990722) (w 0xa0e02b826b0506 0xa0c1cec4d500d1 0x13cc5c5428380ae 0xf8408c8b2109a6))) (q (q (w 0xa0c004800f15f6 0x46602b85d504d6 0xb1c2ba851119c1 0xe4424f85d31c92) (w 0x2b5c461426b872e 0x8446be8a31084e 0x3902141c49f0ba6 0x2bc2163c0110b9a)) (q (w 0x4b40ba4401853e 0xa0c1638e3d0802 0x357c24f821519d6 0x9ac1ce849b11ea) (w 0x126c6af88f50932 0x46602b8e490232 0x31ac10ac2e1032d 0x9ae43487790e66))))) (q (q (q (q (w 0x1414241839f0add 0x1df43ba876d1c62 0x1a4c43b89bf18d6 0x33f432a865b10f6) (w 0xcda135c26b04fe 0x1ec2418ab901e2 0x183434a8a0d02ee 0x1c8463586130c2a)) (q (w 0x1d0c3f887ed0eca 0x1fa43c387e50fea 0x14c0d183d304d6 0xed407b8127150e) (w 0x7f43d785cd02c2 0x38cc519834b1512 0x132426e853d1252 0x1a44b386cb0daa))) (q (q (w 0x15c08c8941090a 0xcc5fd847280d3 0x28c451087af0596 0x386a078c29f0266) (w 0x21043b7817784fe 0x3dc09a80710fce 0x3c402984730f5e 0xb8c0058a2083fb)) (q (w 0x38540fe8127192a 0x12641948e4701e2 0xa7c03488f51c32 0x15c08c89411c92) (w 0x28c41048a2080d3 0x150c1238ce115ae 0x12641cb838b1c8e 0x39246af82851c32)))) (q (q (q (w 0x127c24d85d300ae 0x10ba034c11900d2 0x106c16540f188e6 0xa7c5438cc112ca) (w 0x15c034859d02d2 0xc4c2e6858e80af 0x17b202bc057062a 0x4b40f140699bc2)) (q (w 0xb3208cc2cf17a2 0x174c6b38203180e 0x794018827283fb 0x2852135c29d058a) (w 0x1e040294283963a 0xb1e18a8c92850b 0x2b042ce8553065a 0x12742ea43379276))) (q (w 0x337450587628697 0x63e0fd818e872f 0xe762ce890b066d 0x14642de822f0d59) (w 0x1cfcd05185a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,15302197383),(8,15302197387),(10,15302197395),(12,657604719695413264),(14,1188999232510689289),(15,2158003674857811199545077031855264946255767951643041210382),(16,68623707732133950399835851584589807650),(18,100957333674372041076719688),(22,126455515504777),(41,1425454),(43,16309264599),(46,55497419007053436558229601451265015874),(51,1094503917570736158),(52,86871082803233),(56,74962256289212361784475745),(60,386577386038278509654456906192164514570246),(61,85837127803393394184757267),(75,36574175471427285001044000),(80,4929105909737559610537468450955402),(86,95668115996815),(87,1071986469458690252),(90,1094503914349478027),(93,370271081356612996638333846223948859146246),(94,8966176093294126874824),(98,72543223806126719480479884),(104,62871706699349633019265160),(109,14228545685),(110,9150404799260976144438),(119,9150593953745940783137),(120,5030592243830799285141530316308630),(128,9187573055373639557289),(131,136905506963666),(132,73148498588876296307228806),(134,9187550532427432263849),(136,123160269013145),(138,10293733599277256081474),(140,532372856547274895651708911754),(148,74961887318280648151580769),(161,41210936217137444710528251043871195166),(162,1080987063387955233),(165,1040450275608092807),(169,128108406907051),(180,136905506963639),(181,1085490119501545617),(183,222849155601896803509655912454),(187,4169256920474808737814),(188,123615100178952994481725446),(197,1396214294466838550),(199,31131869222130632009891854),(200,85222285762590),(203,157784281120800),(209,10604445729),(212,3579078221848289452046),(216,436899747496976401),(220,31131906138136776894832665),(239,194621209395299),(240,873790146729820294),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(246,122105197422654854925770786),(247,873791246241448070),(249,1597608),(254,8412719700945518542998),(255,10847144907794660253702),(256,10847144912192706764806),(266,1292599617871151129),(267,819750800968704134),(268,1035927981531660455),(269,1094498417932353582),(270,1035927981128999046),(271,1035927981531652230),(273,1013428124329910414),(287,1342130966025822218),(292,128654538793098),(296,71939646596776408078729384),(299,130845172359183),(309,589318098354406891896628764810),(316,15704719384),(321,5050916750347700484654291400392898),(322,8781677101516753846318),(329,279794095952431733781381193750),(333,1378164161628233746),(336,123155906248737),(338,133053122240658),(342,8781708649257959243919),(343,8191322743814277562527),(355,16376553667),(362,601710798849949524909106815110),(365,963857187447627791),(395,132506923507913),(396,2434136767347830231678982132613144),(399,74961887318280646809296993),(408,247615514129584100224161562642),(411,9187573055922724569288),(412,12027736550504451858438),(415,1117015867252736089),(417,126458200129735),(418,117661167575174),(419,126457260597382),(420,126458200121478),(421,15973752991),(424,891425031574052344718489354278),(428,1013428126947156118),(429,29319698112917294823981078),(431,7416487435122425118868),(433,133605830647955),(444,12175328519691929477130),(445,8966176081197418266670),(446,15705145547),(447,13691871370),(451,32947139713123221101887532),(454,1071985919098724522),(459,963870386419859479),(462,9187573055922724602068),(463,616567590700063589571000713417),(464,601710797337104825738243391622),(465,596756016009306079611418329248),(473,1042418959786412277015595376687),(484,16107503728),(490,134156593627341),(491,12618608837559453409302),(492,164713781428663573040849659881202540625954),(493,12470512453668838203410),(497,117661972979858),(498,133055135768722),(499,8855085730905826123814),(502,100953275899622720009322576),(503,31133049948863736691679246),(506,136905506980008),(513,1085494518957400233),(514,16443138197),(515,5829855740962542395422),(525,14564352151),(533,999917878962053270),(539,122408203798455938494070850),(542,911191878703055561616668893287),(549,8892357580805304238225),(552,1657386792527921249),(557,8412692696941886718105),(566,65288783422209257534333078),(572,7969817691493806317718),(594,1099011915446075539),(595,1121530463137374361),(596,12987588775371487281240),(605,794830951929376754432416866342),(613,1013397337668722827),(615,8375614539217297850503),(616,16242229475),(618,15705358563),(620,292759816382890001),(621,206716307021912),(623,1094501718413795543),(632,136899801776158),(645,1896143544348737592),(646,8523413698179507732623),(654,16926990828142991851642905),(656,9187505488733838868674),(657,71939646596776410427867330),(658,1080992019110232232),(659,8855491120849296162912),(660,1117024664621220008),(662,8191322730068368826510),(664,16617317571321613030285861654378921990),(667,100616656593031),(669,13208337187767973240879),(677,2951812335760220307470),(682,131957302051020),(691,9187573053174213935308),(692,175937564377120),(696,1099010815867715793),(704,526949196901974034),(717,1675403390463148084),(722,1117025764669882573),(732,10603995169),(736,9664471073),(739,224308023345242),(748,9187505488733100589209),(749,14499438098204019736582),(750,14647012050793696149510),(751,14315123789751604543522),(752,282280554021248159845097685010),(753,14942159955973048975366),(754,15089733908562725388294),(755,7158160953350030549130),(756,16644915320),(757,202864257859632),(759,3547439),(760,2398328948755641090070),(761,128649370755105),(763,3285257),(764,3350793),(765,3481873),(766,564568668182809485801707192465),(767,15705358438),(768,8892402629447102365841),(769,1071953480082833547),(770,3449113),(771,3579064711052293357600),(772,3547417),(773,19647110820272602343530518),(774,3416349),(776,2951794321361710825489),(780,1026942225639678146),(781,9003074082841747325122),(782,217710953578586),(784,14362673238),(785,107295856132375647535620130),(786,8191142586633432547467),(787,3186983),(790,8892389116998885998797),(791,3186987),(795,32039854976035747168346122),(796,166580374143008),(798,3481903),(800,34155991687194967395319822),(802,282270278151781429998077952006),(803,3055923),(804,1589801458478759958),(805,15704653840),(808,3547447),(809,80273610948675),(815,3547457),(816,3187015),(817,72846193360509896198996128),(818,3219821),(820,3579064711052024610830),(822,3252579),(824,1121529914052772009),(825,26599578080260235488083990),(826,3187019),(828,12322934004627232448586),(830,11437373169657520209951),(831,2398328948755641057294),(833,3252563),(835,1585381974309797920),(836,26599578080272879938953242),(838,132506655138007),(840,9150666047630171045977),(841,3383643),(843,1090000867967975594),(844,14942313105852063088706),(849,14832722058),(851,3252585),(852,716157561896443937),(854,133605965349032),(855,828762947891486873),(856,2941263),(857,31435871654542306642878486),(860,1035908187906162790),(861,8523395679932774531207),(862,1035914782559707169),(864,1121528814138753193),(866,1080944184179867760),(869,15772475614),(870,68010010173937947939184673),(873,8966180598543021744322),(874,15772401839),(875,130857656115368),(876,39880044870635198900265773264640671774),(878,1945606172422307854),(879,1053922586415644778),(883,16040878255),(884,1058442130840871051),(886,824256598411174023),(887,299616552525258930575983132742),(892,15302287528),(893,132506923434089),(909,684627416971264024),(925,1004403328727646255),(927,12618009843415447429145),(935,129207582916766),(943,12323339328593024376863),(944,70729318567867413383168134),(952,1062978716488294539),(959,8892389113150393884832),(960,8781677101517358022798),(962,549700389471175567732370358326),(964,80273610948672),(965,8486466160789045043374),(966,1053940181017772170),(967,7895922621110390145110),(969,80273610948698),(970,1008886590141939808),(971,1090003616747094217),(973,238048629882912),(975,4169450593402942259232),(977,8892344075503443116185),(979,86441553801710807428620317),(987,1116980129165262968),(988,614091408168631960482851913922),(989,6510321728),(990,72846451646456524242059458),(991,6288141257870824840332470433357874),(993,132506050183232),(1024,83569393541151),(1053,123155504037921),(1066,1058470172212674698),(1078,1639370194860736556),(1079,131951059410991),(1080,1504264404458881094),(1081,9187519004481060266153),(1082,1589827299216908370),(1083,3383655),(1084,2941249),(1085,3383583),(1086,2629919),(1087,2398324445156013719577),(1088,14832279698),(1089,1616818657659502606),(1090,9150621011627119288416),(1091,9150621011629736509529),(1092,69518842983037269615321177),(1093,2398292928205697630240),(1095,2941215),(1096,1292568830941724704),(1097,3449209),(1098,9003069579242119995586),(1099,1445722008624889912),(1100,36574286156377732283760672),(1101,1099011914909532372),(1102,9150593986187708997784),(1103,1094503917638443206),(1104,3383599),(1105,1376346),(1107,36574286124867380446691360),(1108,299615645461932312132019552281),(1109,36574286124865180886564896),(1110,12986944725439260139551),(1111,13872496542763753201752),(1112,1292586425275514912),(1113,34155733468806181718056982),(1114,4464580488031405129753),(1115,500915750973232424705161973518060919259202),(1116,36574175471422335722389542),(1117,36574286196931022469922886),(1118,3481959),(1119,824256599686439062),(1120,100617260703894),(1121,614090803816416130059610947782),(1122,202864257794080),(1123,3023183),(1124,3547423),(1125,28110882973767107906584590),(1126,129204361674894),(1127,11142297321521979711530),(1128,1288114707726852110),(1129,8966203116540420317386),(1130,34156139369243293977493518),(1131,11806425149669892284448),(1132,131948912320605),(1133,14206428078128464511811598),(1134,1058439931279818782),(1135,130857723322563),(1136,68916963040788673559994503),(1137,123155906691105),(1138,963823652813103190),(1139,12987471686730588627024),(1140,1020099166546597742856454406176),(1141,1094481374092542086),(1142,1013406134097330321),(1143,968374535870169230),(1144,11437526296992653131814),(1145,999917328803635350),(1146,15034196169),(1147,1058472916629209118),(1148,14508844018487257410519054),(1149,226503757856800),(1150,10551974489564368805902),(1151,132506923630800),(1152,1121523864993988761),(1153,136905506832562),(1154,1085498367650693201),(1155,2398292919958622093326),(1158,1085494517078286505),(1160,963850593868234838),(1161,8302003194510626160776),(1162,3514721),(1163,86871619936289),(1164,1080990361923018823),(1165,3481935),(1166,8892344075504450085024),(1167,3514703),(1168,2951812344557387202574),(1169,3449143),(1170,1585399016740028448),(1172,1026944424931295426),(1173,1445681871819423758),(1174,3383607),(1175,36574286156372784414244886),(1176,1445722008624758840),(1177,1400655221998616608),(1178,19647073926779507122053142),(1179,26599578080273431238426646),(1180,16926990828142991851642902),(1181,1876188),(1182,3449175),(1183,2810143),(1184,16175161566),(1185,3383639),(1186,3088727),(1187,10588822942266880737311),(1188,1121515067961434281),(1189,1292563332980850710),(1190,819735405792378934),(1191,128652659474566),(1192,1117010367546572857),(1193,9150593984536427307062),(1194,29319845722928921377816598),(1195,3514655),(1196,1089971176791556242),(1197,1117015865104793657),(1199,136903694680231),(1200,14315123807345938333762),(1201,999887088878035091),(1202,136905506881720),(1203,15973753047),(1204,292759817121169425),(1205,133606032556210),(1206,16309330098),(1207,31132238179530654429216782),(1208,1589797059895279630),(1209,12987016787981838319645),(1210,194068164771872),(1212,87421577379930),(1213,1071985915743035558),(1214,999895335215218827),(1215,122060220686486),(1216,129758144315567),(1217,136905506963634),(1218,1094504467595583658),(1219,2398292928205429145614),(1220,3383631),(1221,12359863518272464486432),(1222,1076448282543308939),(1223,136905372188702),(1224,1121528812863299737),(1225,136905507012824),(1226,68010268662564701021798464),(1227,2744607),(1228,133605831123122),(1229,1040428282691272873),(1230,26599578080260235488075790),(1231,133603012305062),(1232,1071952929722843275),(1233,130857387450534),(1234,13208413754460270542886),(1235,19647110820264355939139598),(1236,10551929453568162258958),(1237,14832328853),(1238,123151745015835),(1239,132506923376816),(1240,1071953480082661515),(1241,14508844000472858901004302),(1242,11275468816),(1243,74962293218737005958398120),(1245,101167351931027),(1246,1085498366644265136),(1247,3481969),(1248,133603012304935),(1249,11806208971939372072977),(1250,133605092925618),(1251,1035927975893524519),(1253,1121529913650462902),(1254,117570471175457090184601610),(1255,716157562500366352),(1256,13872496542762679066649),(1257,6789122479188201324680),(1258,226503757791264),(1259,2398292928205697581070),(1260,136349642858551),(1262,13872496542762075086873),(1263,13208332681418425950255),(1265,1071985919098314891),(1267,1071985919098216587),(1268,96718529974000387191210001),(1269,13872496541113814548536),(1270,106394622792095407274688544),(1271,8966185097194175643860),(1273,299615645646426766220542205984),(1274,134156593750236),(1275,711635265403674654),(1276,549710667370013839715072196760),(1277,2398328961401299927062),(1278,279803768687221783065086132253),(1279,1071952929991499918),(1280,108208048306936699987705926),(1281,79170877382671),(1282,1080959577744744497),(1283,1080943079768596527),(1284,97867944616083),(1286,3449191),(1287,999917328870465671),(1288,614091106047893552814687387848),(1289,8412728726839155589314),(1290,9187505493132019597506),(1291,36573585126071831024295968),(1292,13872496542762007986201),(1293,299615645646426766220475121711),(1294,9187577558973267247304),(1295,2730433392477196206094),(1296,8966153548354129412230),(1297,8486326530506415587462),(1298,86447346507248549730648155),(1299,127008828539079),(1301,8892357587952331268290),(1302,8191075032088930558091),(1303,1042418959786412277015595376678),(1304,133602945056918),(1305,133602945089690),(1306,15839469781),(1307,11142914363602015477798),(1308,8486186851289478258712),(1309,67404772608979124358602918),(1310,1040432681274515591),(1311,7822338328240803946633),(1312,3579082729848245190688),(1313,12987016787981636993041),(1314,1121514516997619865),(1316,123705729687699),(1317,7969948304129337270408),(1318,12986944727638752886809),(1319,1121530462063894697),(1320,136905573990569),(1321,19647110851799450076315670),(1323,8966081491310451245194),(1325,1932097572362125344),(1326,133605831098551),(1327,1121529913180700840),(1328,1099011915513651410),(1329,16926990841650492131688462),(1330,526966789557813288),(1331,4464634531777360625696),(1332,616567590146598210915469172888),(1333,29319698144468883111936022),(1334,29319661219450040407744537),(1335,8412728726838417309849),(1336,1094475325906215047),(1337,62480206769723252257225476491819876377),(1338,29319698112917294823981070),(1340,134156727894199),(1341,1657386792527863856),(1342,1585329197751697440),(1343,106397794988027802357596174),(1344,1071984816164249742),(1345,1585333595798052896),(1346,8966198612391372693708),(1347,134156727763127),(1349,26296202859679909463449626),(1350,1085496717376848066),(1351,8302034751047320412305),(1352,330793012924531392673853066930557312770193),(1353,1022417731398590602),(1354,4464634540573453647904),(1355,3514711),(1356,1117025764334338265),(1357,31133086873872682381991961),(1358,69521425955105635693035714),(1359,238048629948448),(1360,194068164837408),(1361,999886538786586657),(1363,1917096),(1364,1950088878576943126),(1365,999917328870719577),(1366,1121523865061089449),(1367,8744815162209313816770),(1368,1121520017039089872),(1369,8486331036855090684078),(1370,71939646596776410226499778),(1371,289712427268365160154757873716),(1372,13208413754460270772294),(1373,1540287703315832914),(1374,10551929453568162258970),(1375,1067476821644869837),(1376,136905507045596),(1377,824256049930616982),(1378,9187573055373639614631),(1379,133602072543379),(1380,118209849516179),(1381,1445717610041049105),(1382,8854982152514657853465),(1383,9150593986187239162008),(1384,999886538719502471),(1385,8966189606292300644451),(1386,12987052816778589241376),(1387,1022435325195247754),(1388,1121523315305160857),(1389,128654538793103),(1390,133606502310101),(1391,1288047087694594065),(1392,1445722007819452472),(1394,96718234826095207838384153),(1395,299615645461891771489036132384),(1396,4888650045273050160963861810184224),(1397,16175128798),(1398,134156727500883),(1399,1657386792527601681),(1401,1090003058870198353),(1402,1094475876803010707),(1404,13577348635934461657136),(1406,34155991687204313848086545),(1407,1441253592094220313),(1408,1094498968694833299),(1409,9187505488733570433170),(1410,75264044999740253590274208),(1411,134156190974157),(1412,16926990841650492131713038),(1413,911191879182738430190909456473),(1414,71938244396500788295458962),(1415,188570606698528),(1416,8191322730618527293575),(1417,999887088877944855),(1418,175934276116512),(1419,1099010266179010764),(1420,34155991687204313848217632),(1421,999917328870269063),(1423,4169450602748791087136),(1425,34155733468821026131673119),(1426,972895731106177177),(1427,1085494518957662409),(1429,4169401060404110950432),(1430,1085498367919333552),(1431,614091710584585833374241325254),(1432,931005871208383140415272714336),(1433,1094504467595583690),(1434,15302197415),(1435,133605831139541),(1436,299615645461891771488432029721),(1437,116009685147786),(1438,819708464737247286),(1439,183632065593358),(1440,15704965174),(1441,15704768542),(1442,1071983720075436198),(1443,26296534905579585849786399),(1444,1116992773347090489),(1445,6715299456500600873014),(1446,129204563075226),(1447,1094503917571096746),(1448,8892402629995650425001),(1449,614091106047893552814687387817),(1450,614085967522769794793001386134),(1451,129204562903179),(1452,544988887400325145),(1453,1445681871819456526),(1454,1080950778497736734),(1456,133605831155925),(1457,8781442908838773792903),(1458,8781695141206178521257),(1459,1094503917571219669),(1460,554652754017412896605355507848),(1461,119311374639250),(1462,8781695141208057569449),(1463,113643491624268673533354039),(1464,4169401058205691543566),(1465,1049465169229701263),(1466,34155991619645371098333201),(1467,132506923630768),(1468,10551947455322220896270),(1470,122060287959235),(1471,1058442681200550027),(1472,67103352950434546278785162),(1473,4827785482278861670450123736801302),(1474,72846451610424975155347600),(1475,824252201505603735),(1476,873796744135131270),(1477,8486502191235264069766),(1478,2629913),(1479,1040432681274695830),(1480,71938244391981243870298246),(1482,71939609680754869359984774),(1483,83569394008097),(1484,589329282504820461436558229638),(1485,15705227350),(1486,11142297321521979711502),(1487,118208238706835),(1488,968361341193633816),(1489,69823878766432928203858114),(1491,4169279430226541232145),(1492,279794095952418218034696757270),(1493,11142545068429752524842),(1497,8781690634856362746022),(1498,8523395679932774949014),(1499,963870386017198219),(1500,8486511180284925698087),(1501,74960558977053760920043654),(1502,716156463526002778),(1503,1860017436120891414),(1504,8855401009271242760281),(1505,86871082655759),(1506,12322934004626560786446),(1507,1657386792259026961),(1508,1008885488952279121),(1509,8302034751047320461457),(1510,7932924198398517723281),(1511,12617969311018801094687),(1513,160949132097932079029763121166),(1514,1121530463204548777),(1515,1116971880478531599),(1516,26296202859679909463449614),(1517,1504264404458881038),(1518,1094503917571219657),(1519,86865713946639),(1520,968374535870070918),(1521,16241721458),(1522,8191142586633432514695),(1523,8191142586633432539271),(1524,133606032556246),(1525,1035914781552861214),(1526,11275583518),(1527,1376320),(1528,96218744422464),(1529,788217355763310656),(1530,1085464278964977830),(1531,999886538719518862),(1532,1085494517279621265),(1534,87421577379904),(1535,1085491220019667089),(1536,8966189605742276296870),(1537,126458199072832),(1538,8966189605742343676070),(1539,1071958427885191337),(1540,9187478466036227449016),(1541,1116992767508553756),(1542,833262149740863630),(1543,1008893738108371040),(1544,1013397337601654926),(1545,1585329197751664672),(1546,9003105614084372316335),(1547,123159598211216),(1549,596759038582136557562832109744),(1550,1085494518353567920),(1552,6789163015433742393479),(1553,1504261105521393678),(1554,73450730043779953600913542),(1555,6457076578413041164321),(1556,8191142586083341156487),(1557,124806986326186),(1559,111230326070529735120338992),(1560,129207784300682),(1561,79171347521552),(1562,1058473471284658342),(1563,16175194339),(1564,31133418919791602235080726),(1565,6493974569610265051272),(1566,12322888965331752443921),(1567,55616491358518594042486920),(1568,1071985919098699951),(1569,1071985916347015337),(1570,1013432525933666450),(1571,71937580309201187664699422),(1572,788223404620783751),(1573,8412728724089973784721),(1574,963849490866233359),(1575,1013431425616298014),(1576,13577348635934797389872),(1577,111225640025577860217970735),(1578,1080995317913796655),(1579,3579064711051689197600),(1580,16241639454),(1581,9187573052624927580329),(1583,596756016009306079611686912194),(1584,8560262142083443261511),(1585,1071953480082636839),(1586,15503966383),(1587,1080963972637270070),(1588,564568668182809485254904529056),(1589,1288055334098952214),(1590,3579078221850571309085),(1591,8302034753246813479057),(1592,1008925627905581208),(1593,14027415690),(1595,34155991790799199368519694),(1596,1945617168410738705),(1597,34155991790799201516257294),(1598,26599578080268481892442137),(1599,101167351849095),(1600,53330609184793),(1601,74962256325246109491724454),(1602,13208413754460270682150),(1603,132507124932816),(1605,589328374629683967617544568966),(1606,34154552733070276633559054),(1607,16644374648),(1608,86871821705354),(1610,968375087236792473),(1611,1859752),(1612,8929287110393790283914),(1613,1089950282312196177),(1614,9150548930945954291766),(1615,13872496542763753201720),(1616,6789226075724801294471),(1617,1090000867967713355),(1618,133603012305031),(1619,1026921882392518791),(1620,10551947454772330766350),(1621,70730720759141332610760839),(1622,1932106369059192864),(1623,136903225057464),(1624,74962256325246109626417347),(1625,1058470168991416459),(1626,10552627568142770389039),(1627,1071952929991475249),(1628,1040456870597681302),(1629,71939609680763665520074886),(1630,1094501713648107550),(1631,1982632),(1632,136904432885943),(1633,2398328957552807952398),(1634,11275534360),(1635,157784281055264),(1636,15704850538),(1637,824254950418882710),(1638,15302221992),(1639,15705309280),(1640,188030850195478),(1641,136905507012792),(1643,16241590296),(1644,8634040080387332194393),(1645,132506923581610),(1647,1008886590141939805),(1648,15302197406),(1650,1058446529558601897),(1651,69518842685763405895426071),(1652,100953939833753197487767566),(1654,569507430025526776140849741846),(1655,9150620988537844391975),(1656,34155733486820580227538966),(1657,1504242962169978911),(1658,5030636815717433020278272664699074),(1659,11437373169657520111647),(1660,8781447412438468468878),(1661,1008893184392421391),(1662,1441214007527989280),(1664,7932973744041330139274),(1665,1771099121151472033814),(1666,16711983320),(1667,131953811923118),(1668,131406874632330),(1669,1950111969327906841),(1670,1441218407722131481),(1671,14362239062),(1672,601710797337104825738243391633),(1673,963867638781583446),(1674,117661771554950),(1675,8191142586633432547473),(1676,1121530462734844057),(1677,1085485169820164182),(1678,1657386792259166225),(1679,1094498968627724434),(1680,1071953480082833423),(1681,16175055023),(1682,1062978719843737770),(1683,1085496718316142761),(1684,1693488165703065656),(1685,8486470648443270488198),(1686,1292586423731814425),(1687,9150404794861318774800),(1688,1445717609303179296),(1689,5050926650845589515663179785642129),(1690,9003105604738523480239),(1691,68917073752787108832157841),(1692,36574175471427282584993817),(1693,132503030603866),(1694,9187573052074903404713),(1695,1040456870530326678),(1696,999886538719518865),(1697,8892398121998244970690),(1698,1121529913650503862),(1699,1360184397399375886),(1700,122406174417886809864421391),(1701,132506923434160),(1704,68917073752784910211891360),(1705,73451025250240728497700998),(1706,83572547919905),(1707,1585388572453380128),(1708,72846377841457033391915177),(1709,1360122824748253201),(1710,1441218405574565920),(1713,8191142586083274047633),(1714,170978420654112),(1715,125356607864982),(1716,132506922590289),(1718,13577312604388260847663),(1719,134156727541843),(1720,8892402629997260775591),(1721,1121524412534620214),(1722,188022327369750),(1723,15771983918),(1724,34456821063449881121734662),(1726,8966144541154941845643),(1727,13208332681419566800943),(1728,9187573052623585460403),(1730,12987052816778924843040),(1731,131951059804241),(1732,1121523314097250473),(1733,3210026233041166532633),(1734,279800745413397015364444094489),(1735,1360112928808026143),(1736,819741997224288271),(1737,10551929449170115747865),(1738,8781474434036165386382),(1739,53802880862786068028850190),(1740,1121529913046384852),(1741,79169199546393),(1742,136905506881714),(1743,549710061689389224559683682443),(1744,5030631864864080928423537819074694),(1746,136126905203972540194504757103782497804303),(1747,1445717610041507888),(1750,1080951332146298992),(1751,35365286378642323902906374),(1752,6491118844266153468700924303376398),(1753,8191327264458147504329),(1755,1080980472493310064),(1756,175933739245600),(1757,963870381855465495),(1758,4169401058205087686688),(1759,133057014005867),(1760,96723215973965195295186976),(1761,1062978719978348712),(1762,1013397337601589383),(1763,123705729622155),(1764,65289816399337291370348680),(1765,131957099749488),(1766,1089950282311655439),(1767,1085498367852429516),(1768,1116992773347082297),(1769,1982528),(1770,1094501715393568937),(1771,1982698),(1772,15704219712),(1773,999917878961627271),(1774,1916992),(1775,95668115996687),(1777,130857454854339),(1779,131947905556544),(1780,72539534142025365212102688),(1781,455617246982524230922429259790),(1782,79169132552207),(1783,86867928891425),(1785,131948911779867),(1786,34155733486830477442932768),(1787,15302197402),(1788,1085496718115201192),(1789,3431504269258680164366),(1790,16108044400),(1791,123314123386407213708361757),(1792,15704219676),(1793,1916956),(1794,1916995),(1795,10604470407),(1796,16242098262),(1797,79171347496993),(1798,86867458924577),(1799,8486322008206566809616),(1800,7932973748439779303562),(1801,614091105937186065674684440776),(1802,15033679905),(1805,2398292928205026484246),(1806,5571209470627497115679),(1807,5030634339837428250002067337838786),(1808,648567828726947869),(1809,53332354277409),(1810,6510297121),(1811,1441214007528063023),(1812,1040455773166362759),(1814,1917157),(1815,886434587192676242981432901662),(1817,8412728729038313152706),(1819,128658296324187),(1822,73450877491609213990944902),(1823,614073271218444040752331014158),(1825,10551785333982039891993),(1826,708174244735740890134583042080),(1829,8855473083357954695207),(1830,72544035498842526474166311),(1833,34154552733062029826506769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10521dac59f14a1 0x28541cf4401927e 0x226c26e8c371252 0x16741638495092e) (w 0x16dc28c8928873f 0xb1c1cf84551a0a 0x2f643ea439f8b3a 0x87224cc8210eea)) (q (w 0x279c61844a38066 0x2fd45b9826e89a7 0x144e044818289df 0x306a28cc1f51365) (w 0x167e2d182eb045e 0xea22ebc87d16f1 0x122425645ed8132 0x265c5ed43af875e))) (q (q (w 0x184e04c88da8c1f 0x187e003800f0271 0x18c646b8b8d028d 0x334013805f0bc9) (w 0x31ac0c0825d04b6 0x9e04c887b1142 0x33632f85ef1b61 0x17963f981bf0eb1)) (q (w 0x1a5a0b6c16d1af1 0xe9c12d8371047a 0x199e38982811b9a 0x19ae26089ab02ad) (w 0x1c4a337c17316ad 0x1d6423381bb151e 0x210c40988531252 0x34da34ac7f30bca)))) (q (q (q (w 0x1794421881310a6 0x6ec3ac46958d2a 0x1a563f986950e26 0x1a5439a81b70eb1) (w 0x90c4ff46958fe6 0x1afe02986a18abe 0x34c446b46c38102 0x26466381808d9f)) (q (w 0xb5c17f46eb84fe 0x23e424088368de3 0x14bc4318697047a 0x14be2a483710d2a) (w 0x60429984810b8d 0x17bc464802704b6 0x14bc2b686d10d8e 0xe9c34a87a11022))) (q (q (w 0x214c22a8cf48a5f 0xedc33445339026 0x14ce22685328cd3 0x1cf60e281110e69) (w 0x31ba2f2c5e51b79 0x1dec1d68c9b093a 0x21ec4df8d930ada 0x1d6432a865b036e)) (q (w 0x1cd42a482e105fa 0x118454c882710d6 0x17944218a1308be 0xc9c21a881310a6) (w 0x17961fd87f304fe 0x166e2cd86470535 0x179443389f51bad 0x131a1fec3fb07fa))))) (q (q (q (q (w 0x199a2f2c1cf14de 0x328a323c63d1236 0x349c26846678a92 0xf0c0578be30f43) (w 0x219c2ab854d1a96 0x9d413e827f0e26 0x111c25543c39bae 0xb2413582cc8f4b)) (q (w 0x1ea62af82430406 0x3dc48381950ef5 0x9d446687f30102 0x7f45f18ce50406) (w 0x1dea0cac24310a6 0x29438987f3035e 0x301c3d48289119a 0x2f8c0ca8ce50406))) (q (q (w 0x375c2e988130486 0x7f60d38758832b 0x1ea625889491251 0x1dea39ec73d1085) (w 0x65439e849d03fa 0xc042eb87588e7b 0x20dc1e1877b0132 0x1cf40ca87c1093a)) (q (w 0x175e3768a22832b 0x2822376c9430821 0xc7c3fa473d853a 0x83c14e81e08f5f) (w 0x2ae23dac2cd0596 0x27fc0084803917a 0x231c1d348118482 0x218e2cc8d6e9093)))) (q (q (q (w 0x31943f6487d8822 0x1cee39d87e6911b 0x33b2452c4010309 0x26414248c781fa) (w 0x15ea142c5d30102 0x23e62e9851b17aa 0x2642484c32f126d 0x167c2de490b8bb2)) (q (w 0x167e28d8aad0b6e 0x167c25884b70505 0x144470f42838ba6 0xc8419383bf0c5a) (w 0x167e6ac87bc877f 0xe922dbc1670e85 0x11a44c8462d875a 0x2c64542838506))) (q (q (w 0xba4666490f8022 0x1c8408187c4924f 0x24fe5a48dd0926f 0x130a2d2c4970b49) (w 0x364a4a4c1cd1896 0x2f2c6a8495d8356 0x24746a84977839a 0x24a425e8796923b)) (q (w 0x271402b8c5e897b 0x26e61d683a69357 0x21fa2b8c5710b7d 0x1f9c3e7872b135a) (w 0x14fc1c480ae8b7f 0x3f40d58934935b 0x276e24e89769393 0x69c04689cd02fd)))))) (q (q (q (q (q (w 0x21fe0d5887e939b 0x278617282031475 0x27ba4f2c27f1631 0x133424d86d3092a) (w 0x10fc07f84108da7 0x32cc103801093df 0x215612184cd10aa 0x320c2868a8109f5)) (q (w 0x2c1c50a49f18ba6 0xeaa504c5bb0962 0x103648f8185081a 0x2602505c5c51015) (w 0x1e6c3404a298a92 0x206a523c1bb1477 0x371c4884a55895a 0x1dac24e8a4915a2))) (q (q (w 0x6fc0d387271036 0x24463a487e3036e 0x1c143a481bb0fc5 0x22440c049119222) (w 0x14442ac857a9123 0x195443d8c6a94b3 0x92456d8d9e94ef 0x23e421a86869513)) (q (w 0x24442ce86211326 0x2a66088846e91f3 0x14543fc85230219 0x133436586210ba6) (w 0x2645ad4aa59736 0x182a556c27f11ae 0x235c3f14ae384fe 0xedc25786a50cbe)))) (q (q (q (w 0x127440d8111067e 0x1d22578c7b11222 0x21ec04c881916f2 0x1dac3f188d70caa) (w 0x1b2c552891115e2 0x2a944a887b11736 0x81c5d9899a954b 0x157455282430c42)) (q (w 0x3142552cb9b099a 0x28bc4df81f5196e 0x141417f86590cb6 0x272c41487e312a2) (w 0x244412185410a92 0x174c55288210f96 0x25442828b7495e3 0xa1c3f189111052))) (q (q (w 0x2bc45cd4af78fc6 0x9bc251826c95e3 0x8cc6698af68947 0x344c3828621180e) (w 0x135412185d31042 0xbfa57bcaa515e2 0x254441484bb8976 0x1f2c4888ac50fc6)) (q (w 0x8a40fa88210aca 0x90c57b84a304da 0x2a942e98af109aa 0x272613f89c88947) (w 0x244416b88e51be9 0x206c08887270fc6 0xb6c3d8849d1032 0x2062472c7b10f96))))) (q (q (q (q (w 0x1c9c16b874913fa 0x1e3c0cd49fd9222 0x1e3e5fb81c915a2 0x1ec43e589fd189a) (w 0xb6c3f188e50102 0x3dc49a49fd8f62 0x7343c7819d0e4e 0x9fc62682db1222)) (q (w 0x23944fe881b0fc6 0x1ec43e581fb0102 0x1e3e24e811085b7 0x24443f1827f130d) (w 0xb6c3d887cb03f6 0x20845528e0885b7 0xef425642db85b6 0x23962338a8e9043))) (q (q (w 0x25ca4fecd371252 0x2e6a4b9c65d122a 0x209c25185d50abe 0x306a16dcd0f05b6) (w 0x128e49484950a1e 0x22621fdc3fb08dd 0x15e42ba82750a06 0x142e28586588a1f)) (q (w 0x15c62d18b150ae1 0xb4440d8aa111f1 0x146c6918cd30506 0x1f8c40f89110ff2) (w 0x60c08581788b47 0x27d45cd48998302 0x2a9616d8825151f 0x2cb41d6861b14a9)))) (q (q (q (w 0x2a9424285cf0af2 0x254417f865d122a 0x207c48887f90b46 0x346c2ad87e31c12) (w 0xbfa2d1c2db104a 0x20a44a885770a16 0x168c2cc859d0b96 0x24442ad86211a36)) (q (w 0x1f8c70482db104a 0x168e2fc8dfe8a17 0x9f425689d1003d 0x1c1440d808b1506) (w 0x262444985fb122a 0x19741d6844b1456 0x143c32a86590cb6 0x20742e582ff0e92))) (q (q (w 0x207c48887f70ff2 0x168441489510b32 0xb6c41287cb0b3a 0x142c3d887e31c12) (w 0x2d64393401f8442 0x2d42382c81b0222 0x2d4a1e2c61b078a 0x1c142568aeb075a)) (q (w 0x12142e783c51036 0x169c40f89110ff2 0xbfc32e8915151e 0x1f8c48882db104a) (w 0x23e4141881a878b 0xf14414851b0baa 0x1fe417f865d122a 0x38243f1881f1222))))))) (q (q (q (q (q (q (w 0x2542141c2db104a 0x7c14182d10ce2 0x382416d88250c42 0x155c5cd401f8a16) (w 0x7e16d8825003e 0x350a141c44b0af9 0x8bc1f98577137a 0x146c66989930b26)) (q (w 0x27ac3ea42db8b3a 0x1b6c53943c58fba 0x10ec257450b8caa 0x9cc4ff821c8afb) (w 0x1f6c1218ac68c43 0x1f342e285c30fae 0x1c1610183c88ce3 0x2e3c2688cb31bf9))) (q (q (w 0x372a3d8c7051462 0x1f5e43387cb8abe 0x1f5a40dcc070791 0x4240ec7051462) (w 0x1ec4428881d180e 0x203c3da47b18482 0x372a3d8c81b0f62 0x28c443387b10486)) (q (w 0x28c443387cb0e0a 0xb8c1e447058e0a 0x8bc6728dfc8f63 0x1ed616483c98792) (w 0x1f2e428880f121d 0x1ac3e5855f1bf9 0x1ed4101820f0d8a 0x83e382873d05f2)))) (q (q (q (w 0x1ed6107829f0fad 0x1fc43bc81af120d 0x27413a80a50e22 0x9cc136826b0102) (w 0x203c10782c50f6a 0x2972107c70501ee 0x267c1088b3b09aa 0x36fc135c2410486)) (q (w 0x90c43087050792 0x4d4362420f841e 0x38343f242c5825a 0x1fd40d3875a8793) (w 0x1ed640087e68e0b 0x19ba3e5cb4d00a5 0x22f46bf47d7854a 0x206e13f82589003))) (q (q (w 0xf6a40ec28b1335 0xf6e209841507d2 0xcb451f83650185 0x262459f869687d3) (w 0x21464b48655047a 0x12f43bf48f999fa 0x12f642988131252 0xd3e1d4834f1bfd)) (q (w 0x3423bfc8490ad9 0x8cc47f40d18712 0x9fc59548499a96 0x25461e1830091ff) (w 0xf0c4deccc716f1 0x2642e18759034e 0x27ae16b8bd293a3 0x219c4a48c9b0c8d))))) (q (q (q (q (w 0x335c4ae88490ef6 0x1544234887b197e 0xcb43dc86550cb6 0x209c6e983fd12a2) (w 0x375c49484bf0a66 0x14ce34a881310a6 0x1a5459c86cb10b9 0x335c232886b086a)) (q (w 0x375c18b886708ce 0x217636a87c08c8f 0x1c4a323cdd70c8e 0x291c1d3495192d2) (w 0x326c3898dcd12bb 0x375c34b837110ba 0x374c52ac5cf147f 0x239647288670eb2))) (q (q (w 0x28a62b683711451 0x2952299c6470a65 0x1dec0e68951047a 0x191c1e184c513a2) (w 0x375c25e88671ba6 0x24a43ac8695106e 0x14cc25f88531026 0x16f443546479ba6)) (q (w 0x197c46b82d105c2 0x28fc2a4856d0da2 0xf0c34a8951047a 0x239411e895090d7) (w 0x312c1b3886b0e6a 0x125449486190eb2 0xf0c34a881310a6 0x191c1d688671ba6)))) (q (q (q (w 0x23240e58cb48c33 0x15b453786d10982 0x373447c85490aa2 0x214c6eb89fd0e26) (w 0x219c1e186951026 0x21ac3ac4735875a 0xeb41b28367078e 0xf442a888f886cb)) (q (w 0x219c6eb87131b9a 0x1a042974367875a 0x14be34a80990f36 0x14bc1fe89770ef5) (w 0x335c1b283671896 0x1a5440988530e6a 0x18641d688670786 0xc021b2cdd30c8e))) (q (q (w 0xf2c3898dcd10a2 0x375c2a683c3075a 0x14cc25e84be86cf 0x375c6e9836506ce) (w 0xd966eb885d0d2a 0x21ec32a81fd19f9 0x374c1b2849d18b2 0x43c0fe818286cf)) (q (w 0x209c6e981950fb6 0x127462c80990936 0x26e442441fd86ca 0x8f434b8dc306e2) (w 0x246c433825b0a9a 0x7f430b83670c7a 0x316442980990786 0x374c6eb8365093a)))))) (q (q (q (q (q (w 0x266c26882ac83fb 0x1a84040890704ea 0x90c3ac874f034e 0x1f6c08781fd0f82) (w 0x31644138dd3032a 0xd942e9849d0936 0x2ddc57941959bae 0x1d6467081a9045a)) (q (w 0x210c41b885304da 0x375c121855f032a 0x6a43ac41fd82f6 0xa244338713077a) (w 0x210c41b8be30516 0x23c20d4c1fd032a 0xa640fec2d91266 0x204350890e855b))) (q (q (w 0x157c40988530352 0x122c59541a99bae 0x266c3ac886704ea 0x30c40e384d1103a) (w 0x1a8405180a50e26 0x90c0ca8843106e 0x6a43bd8cbf1bae 0xeb463687588353)) (q (w 0x20dc6eb8be31092 0x14c1e181951086 0xf0c4ba41c78352 0x210a0d4c1a900a6) (w 0x71c4338195076e 0x122c0df81a9095a 0x65442188370eb2 0x111c45341959ba6)))) (q (q (q (w 0x71e1458cbe8353 0x388c415849d1c19 0x1d2a1b2c1950b86 0x25e468b43678376) (w 0x27f441543c395a2 0xd9c38383c31bde 0x170c3fe882f06ca 0xd966e981a1032a)) (q (w 0x2744cd84d11861 0xf0e35082430512 0x157c4cd84d109a5 0x32fc1fec6a10486) (w 0x28a41d344bd9bae 0x196c4c489bf0776 0xc0441a84d38caa 0x1c1c25e8275038e))) (q (q (w 0x32fc35080810786 0x6542e183651ba6 0xa1c41a41c79bae 0x374c1e18b770e0e) (w 0x9d41368cbf045a 0x90c2af81950b86 0xff46eb43659bae 0x2041b284d287fb)) (q (w 0x375c1e187070d42 0x170c1fe828b106a 0x1c1c0e08301032a 0x375c0ca85c30786) (w 0x32fc1b281c719ae 0xafc10b41c79ba6 0x2c2210bc0330452 0x71c05842bf8356))))) (q (q (q (q (w 0x1e3c5cb882a86cb 0xf0e0d08199093a 0xff6365849f1031 0x1f346eb8cd70206) (w 0x1b2a25ec1950b86 0x20c415c84bd0f1e 0x323432a81fb125a 0x1f3404083c30606)) (q (w 0xd940298dd304fe 0x8bc11b8b77106a 0x375c0e380e5197e 0x3c07081950b86) (w 0xa6416882a50012 0x12f62828b1886cb 0x30d40e083bb1062 0x375c04f80350e0e))) (q (q (w 0x374c13f81950b86 0x15b2269c1c700a6 0x3341dd85490da2 0x1bc1e187070d2e) (w 0x2eec4bc82470136 0x1ff46eb827f09a6 0x374c04081c700a6 0x134e0ca85c31072)) (q (w 0x134c297cb771069 0x8bc11b82e319ae 0x170c6eb8cbf05ca 0x71c10b82d1032a) (w 0x85e1b282c1053a 0x80411f824f18a5 0x17c2f1862b0c6a 0x21ec450818104b6)))) (q (q (q (w 0x195436880fb01f2 0x235c64680cd134e 0x20e45bb883504fe 0x884172822f046e) (w 0xb443c887fb0a56 0x32fc07cc1ab0566 0x6542e18dd719ae 0x374c04081c700a6)) (q (w 0x85c62c83650582 0x3ec1718cbe81f7 0x37ac41a40fb86ca 0x1e4c03786970a9a) (w 0x170c6eb8e0d18fe 0x2040e38053032a 0x316407d829d1ba6 0x91c63f81e2842f))) (q (q (w 0x85c1b2c29d0ffa 0x375c0ca85c301f6 0xc045658834842f 0xd9c13e85490a9a) (w 0x26c03787070d2e 0x6542e18dd70f26 0x31fc6e981c700a6 0x375c14e8365042e)) (q (w 0x85e07d81950b86 0xd96004800f0161 0xa9215fc2d7057d 0xd960e38365042e) (w 0x134e3c78d410155 0x1b2a299c00f0012 0x362c1fe4619893e 0x7ec418853319ae)))))))) (q (q (q (q (q (q (q (w 0xbfc32a892d056e 0x14c6eb883905b2 0x85c3e682991ba6 0x71c07280e10786) (w 0xff61b281950b86 0x1b2c2198c09068d 0x134c66b4533893e 0xff429988191b16)) (q (w 0x39407480e10786 0x71c6eb8009001e 0x1f3407d82991ba6 0xd940ca85c3042e) (w 0xf22072c217054a 0xde2074c1950b86 0x5846cb40fb8762 0x33f432a887b0302))) (q (q (w 0x14c13f80e9042f 0x3946e98081038e 0x1bc639436598b2 0x275c13a8d2687fb) (w 0x1a5c29f823d09a2 0x14c65f884907fa 0x155c6e98081038e 0x20d4269cdd70a9a)) (q (w 0x3a40ca85c306ca 0x85e13f821681d3 0xf0c383827d1b2d 0x1e3c02981711a82) (w 0xf0e6108cbe86cb 0x2ef41b2879305a2 0x170c0e380811ba6 0x375c072866f032a)))) (q (q (q (w 0x72299c0e90312 0x12b425783530b46 0x245412e83a90172 0x197445089890bf6) (w 0x761dc86550cb6 0x20ac00e85330605 0x1d2c09f87fb105a 0x27c383827d1b2e)) (q (w 0x19bc5de83650f26 0x2040e380531bae 0x170c0748dd301ca 0x119c3dc4353832a) (w 0x19ac174846788c2 0x6241a983c3197e 0x1e3c3fe882f1b2e 0x27c383827d0056))) (q (q (w 0x2045de83650f26 0x3a46eb80e50cde 0x71c02981950b86 0x27c38383671ba6) (w 0x170c5de83650f26 0x374c04081c7032a 0x375c07480e50cde 0xd960db874a86a7)) (q (w 0xeec1d386670ad9 0x273c17b8989137e 0x33f46cb86550cb6 0xd94269883504fe) (w 0x394074835319ae 0x170c6eb80811ba6 0x3960e38053032a 0x1841c1824d0c6d))))) (q (q (q (q (w 0x20d205bc3a7016e 0xeb41dd80e99092 0x17ec03c852b016e 0x195c32d89890c1a) (w 0x9f418089d70caa 0x1e443fd882d1bae 0x8843a581c700a6 0x25e400d8161197e)) (q (w 0x170c6e98cd706ca 0x15b441a4079832a 0xdc434b85490a9a 0x6542e18dd7074e) (w 0x130c1cc807c816f 0x20ac0e6849d0182 0xeb44248835076e 0x196c4c489bf016e))) (q (q (w 0x3946eb83010caa 0x374c66b836505ee 0x32fc03c8707008e 0x1e60ca85c312f2) (w 0x9fc41a87a119b5 0x31cc34b424d84ea 0x375c1a9c54d1092 0xcbc0c3803c86cf)) (q (w 0xdfc1d2804701a2 0x152434b83711406 0x262403c80e50ada 0x20d432d89bf0caa) (w 0x14c126830106ce 0x335c1b28dd7038e 0x32fc10682f71ba6 0x11e0ca85c312f2)))) (q (q (q (w 0xedc415849d0d95 0x11c0ca85c31bae 0x32fc17b8367106a 0x2062023c1950b86) (w 0x61c19783330866 0x280c1f280c5074a 0x174c193838f0712 0x1a5c2a08c9906e2)) (q (w 0x5c4072856d0a92 0x26fc32a898900f2 0xc041b388350cb6 0x375c0e38053049a) (w 0xbdc6e98cd706ca 0x11c41884d1197e 0x20aa062c1950b86 0x280c4a48187876e))) (q (q (w 0x32642e983270716 0x20bc6eb86970a82 0x14c0ca85c30ffa 0x28540c34383838e) (w 0x170c3fe882f14a2 0x15442e58c2f032a 0x20c406283830a92 0xd9c41a804709a2)) (q (w 0xc0403c865b137e 0xbdc1268cd706ca 0x71c0298cbf1ba6 0x11e6eb81950b86) (w 0x1e61d683bd01d1 0x37fc12985f90175 0x15b42b78357070e 0x12b41f58353106a)))))) (q (q (q (q (q (w 0x17ec48a8079095e 0xc0432d865d137e 0x20ac56881a10e0e 0x2ef4608878f033a) (w 0x6c1268047027e 0x375c295897905ee 0x71c02987fb105a 0x6542e1874b01ca)) (q (w 0x11e65f82211ba6 0x1e65de878f033d 0x1f340fd86cb1061 0x170c3fe819f0bce) (w 0x206205dc23d1116 0x127c41583b70afa 0x197448a80bb093a 0x2ee2e1827f0602))) (q (q (w 0x13443838d3b1a4d 0x6542e189ad12d2 0x155c6e981c700a6 0x375c65f88490a9a) (w 0x335c1b280bb106a 0x11c17c823d00f2 0x6542e18dd70cde 0x374c07281c700a6)) (q (w 0x20e42c18a00808f 0xccc21a843f082a 0x170c40c883107ae 0xb0447786cb032a) (w 0x67c07b80e1054a 0x21dc4a182f501ca 0x335c1b283010caa 0x32fc02382f3049a)))) (q (q (q (w 0x6542e181c700a6 0x3a205dcdd31bae 0x10ec25783ad076e 0x127424f882b1032) (w 0xc0432e89150176 0xbcc1268cd706ca 0x14c65f8dd3008e 0x375c0ca85c3038e)) (q (w 0x67c08f87d68177 0x2ec3c7807917ee 0x170c6eb804705ea 0x11e07281c7032a) (w 0x1aca03cc2e31145 0x3f414940bb8a0a 0x1a0436880b6818b 0x14c04c83b70f36))) (q (q (w 0x374c0238c59038e 0x335c04c89ea81c3 0xdc404383a681d3 0x212434b8707075a) (w 0x170c6eb854d1a76 0x31640e38053032a 0x1841bc4187808e 0x33cc1d88aad0cee)) (q (w 0x3ec6794061804e 0x30d40c3832f106a 0x8f402f8831016e 0x275c0c0867703f6) (w 0x14ac04c8027130e 0x14c3c887fb1bae 0x8cc3e68c59038e 0x262443d8cbf044e))))) (q (q (q (q (w 0xc0432d89bf0caa 0x11c0ca85c31c1a 0x35fa013cdd304ea 0x16140fd80991106) (w 0x240440c8dbb057a 0x272466b8cbf05d2 0x375c5bb883504fe 0x9c6e9804718b2)) (q (w 0x1f340e3805303f6 0xaea05bc1950b86 0x60a07dc0fd05ae 0x17bc464825d05f6) (w 0xaec2c284e90d6e 0x4420c3c1fb057a 0x94e22e843106b2 0x2640c380f71b76))) (q (q (w 0x2dc28180fb19ae 0x7ec6e9804718b2 0x170c3e681c700a6 0x94c66b40b7832a) (w 0x71c07b8dbb01fa 0x170c3e6804718b2 0xf2463540fb832a 0x2dc327895701f6)) (q (w 0x71c029804718b2 0x14a05bc1950b86 0x31640e380fb98d6 0x193c4ab83c9008e) (w 0x14c0fd80470576 0x1f346e982d9038e 0x27f20c3c1950b86 0x37bc383882b0936)))) (q (q (q (w 0x94e3fe882f035e 0x9f4043892b1385 0x140c282852e854b 0xd4e2ab860085f7) (w 0x111422083851b49 0x2b9c4f98c8d1632 0x20ac1a9883504fe 0x1e443fd882d06b2)) (q (w 0xb64152870701ee 0x335c12982fb03f6 0x20e40c38dbb01fa 0x375c27284d1016e) (w 0x11c62c81c700a6 0x6542e187cd1ba6 0x5e44e640b7804e 0x2264249809312c2))) (q (q (w 0xd5c43d874b1bfe 0x20b446b8b190caa 0xfac13f87910ff6 0x20e456c8cbe830f) (w 0x61c16b82d919ae 0x374c62c81c700a6 0x6542e180471bde 0x197c67e4187886a)) (q (w 0x20c40c384ad0d4a 0x37bc0e380531ba6 0x315c0ca85c3008e 0x9fc0238def076e) (w 0x2dc0e380531ba6 0x61e0ca85c30f9a 0x1b442b6854911f1 0x27f438380870f36))))))) (q (q (q (q (q (q (w 0x11c62c87fd105e 0x14c6e9827f1bae 0x170c0c3882b038e 0x36ec70d4087832a) (w 0xa9613f82538936 0x3164152808701d1 0x374c13f87cd008e 0x61c41581c700a6)) (q (w 0x32fa043c1950b86 0x335c0e780c70096 0x2641dd89eb0e0e 0x31640728087075a) (w 0x374c13f8027008e 0x20ac3e681c700a6 0x21e0ca85c3030e 0x6542e180470791))) (q (q (w 0x71c129805281cb 0x170c6e9804718b2 0x26402940e9832a 0x11c62c81c7030f) (w 0x21e072808684a7 0x21c41a8d27197d 0x170c6eb80b71062 0x26b2043c027032a)) (q (w 0x352c65f8d2709a2 0x9c6eb85570a9a 0x262403085ec804f 0x14ac13f83030caa) (w 0x31643c887fb1bae 0x20d4043832f008e 0x374c0ca85c3004e 0x27f2030c1c700a6)))) (q (q (q (w 0xeec415870701d2 0x1e6c34085ed076e 0x11c62c87fd105e 0x20d413f8087065e) (w 0x335c0e38053004e 0x374c072806105ae 0x9e0ca85c30f9a 0x20d419980990cd1)) (q (w 0x1b2c4a08def1062 0x11ac54c882b1032 0x10d4231846908ba 0x14c0ca85c31bae) (w 0x1860238c59038e 0x21e3cd86d10add 0x20d405bc27f076e 0x20ac0888def1282))) (q (q (w 0x14c0ca85c31bae 0x140c6e98047038e 0x9c17380610b7a 0x34cc3d48dc281cb) (w 0x152438389fd039e 0x1e6c368856b178e 0x3a63fe882f04fe 0x15344a086c11b85)) (q (w 0x16f428180e8854b 0xf240e380531bae 0xb9c03085bb01ca 0x170c0238dd3004e) (w 0xa9441a40e5832a 0x20bc6eb806101ca 0x241a030c1950b86 0x26412680e59c1a))))) (q (q (q (q (w 0x3dc3c98cbf048e 0x134469f89bb147a 0x31640e38053105e 0x9c03c8dd3008e) (w 0x3a66eb81950b86 0x3a40138403197d 0x155c2d28dce854b 0x32fc1798ca085f7)) (q (w 0x44418f8123004e 0x1e441c81c71056 0x6542e1802700c2 0xa946eb80e919b6) (w 0x1846eb80e905f6 0x6841d6808681d3 0xa9613f84c1097e 0x8f44c4875f0a8d))) (q (q (w 0x152462988d50d8e 0x126c04c80af1032 0x20d428282a50ba6 0x259c51e8344854b) (w 0xa94418855d1186 0x14c49487b9064e 0x374c0238c59038e 0x3a401380791072)) (q (w 0x20bc3fe806108ce 0xa966eb81950b86 0x174c51e8cbb197d 0x6542e1802700f2) (w 0x314c1e488c480f3 0x2bc2a480791062 0x20e402385d30936 0x374c074883504fe)))) (q (q (q (w 0x170c03081c700a6 0xa941908dd7032a 0x6bc3cd8c7880f3 0x27f441887070a0a) (w 0x1ff441780790d96 0x18441c804718b2 0x3a441a827f1bae 0x14c6e981950b86)) (q (w 0x141405b4079838e 0x4446f786cb1062 0x20e402380791056 0x3a441a8dd700c2) (w 0x14c6e981950b86 0x2640724061838e 0x1842688d3f01ee 0x20bc074883504fe))) (q (q (w 0x71c02981950b86 0x9c6e9804718b2 0x82407c82cc80c3 0x3dc41787930df2) (w 0x26410b829d120e 0x14c6e981ab04fe 0x11c62c8dd7038e 0x6542e1806119ae)) (q (w 0x15740844079804e 0x38441589670936 0x206403c8007048e 0xa7448380f701fe) (w 0x170c6eb8099042e 0x335c0d58027032a 0x9fc0238c5900c2 0x1e60e380531ba6)))))) (q (q (q (q (q (w 0x12bc1d68849197d 0x335c0d58dd70876 0x374c0238c5900c2 0x6542e18079106a) (w 0x38642488a2816f 0x12cc2b882151071 0x20ac0708a2b096e 0x1ff44178941016e)) (q (w 0x31640308cd70356 0x1e441a8dd3008e 0x19546eb81950b86 0x6ac0c1887b0d36) (w 0x11c62c806119ae 0x93400840b79ba6 0x4b43c98907048e 0x3dc05b8819026a))) (q (q (w 0x9c0e38053105e 0x31640308cd70356 0x6542e18dd3008e 0x32e205bc2531bae) (w 0x26b42688d6701f2 0x71c029882f01c2 0x31640308cd7004e 0x15342ab8dd3008e)) (q (w 0x6542e18079106a 0x9e05b82531bae 0x11e08784011351 0x9a030c55f1881) (w 0x21bc5d54079853e 0xccc0d68c7c816f 0x1dbc0d587b481c3 0x2102072c9170e56)))) (q (q (q (w 0x265c67940e99782 0x2643ba40f998d6 0x361c5e488408213 0x71e1218d24832b) (w 0x375210ac1cd1799 0xeec1d4424d85ca 0xa761148ccc84a7 0x10ec152c1030825)) (q (w 0xec01c8a3085f7 0xd960198a7086a7 0x104a1b3c43f14cd 0x325c4b54383887e) (w 0xa7c519829d070b 0xc4c52e43898452 0x1c821c5c1e303ce 0x195417f87f51432))) (q (q (w 0xec630a887b1126 0x1cf40718d0914b9 0xe2416743bd801e 0x28821c4c29f0596) (w 0xe241b186e709ea 0xa7c00483bd059e 0xf0e43189ee877b 0x85a1ebc89711ad)) (q (w 0xa2463143e58132 0x100e2ad857a8803 0xb22222c28d0af5 0xa0c387446780f2) (w 0x202c13f827d10c2 0x100e28d84028507 0x12de10482e508cd 0x13464118cd90821))))) (q (q (q (q (w 0x20cc3bb816702fd 0x21ec4a184d117c2 0x1d540db82ff0caa 0x267c16882e30e62) (w 0x3324126820b10ca 0x375c17b838901ee 0x134e1e987ef000e 0x175441f8c5f0ac5)) (q (w 0x108c0b485cd0252 0x202c4268d1f0836 0x1e3400780070712 0x375c26a89990b22) (w 0xbdc3c68adb09a6 0x176c247807a8253 0x18a4313860d12c2 0x80432b84430892))) (q (q (w 0x365c1818a670046 0x1d5414181b71116 0x20cc39885cb0b42 0xb44171822f046e) (w 0x9341058865133e 0x29742cc84d509ca 0x375c3f78129150e 0x21343cc884b0566)) (q (w 0x16411e80531012 0x332411082f70f1a 0x5cc09786de80f7 0x195443d817f0eee) (w 0x6dc07b873d05fe 0xb8c11487311462 0x375c519816105a2 0x68c1418d028253)))) (q (q (q (w 0x5cc2e581270eee 0x1b7c2c889991a3e 0x8b407b873d09aa 0xb2c0fa82270416) (w 0x1d540948ca5133e 0x1ec51987ef1992 0x1ee4268dd700a6 0x375c4cf82031991)) (q (w 0x5cc6be412980f6 0x30ac1b142019bae 0x303466442839bae 0x80414186df06ca) (w 0x21346eb82f70252 0xf4c268412980f6 0x19542cc8943150e 0x6ac66c82ff14ce))) (q (q (w 0x4643f788650e62 0xa7417282e30eee 0x9ac66485e705a2 0xe2451980f70482) (w 0x21346eb807b0252 0x18e46c7407b9016 0x844124873c8233 0x2cec52e84d503ce)) (q (w 0x69c30941299bae 0x4a426e80108403 0x138c66642498416 0x267c10582490b22) (w 0x9266eb8ca50596 0x1db2135c8ef1a3d 0x9ac3a587e50402 0x1b4029824909aa))))))))) (q (q (q (q (q (q (q (q (w 0x171411e82f70482 0x3c07b81f500f6 0x32944cf82cb0252 0x312c0e942019bae) (w 0x347c05f80c3024e 0x136426a87071332 0x14c113822b0416 0x20bc6be80110fca)) (q (w 0x25e403580650eda 0x4c00782011466 0x267c16580f70252 0x1ec2e28dd7194a) (w 0x1f941e485f08253 0x5844bc81d38eda 0xec41e187f48403 0x2fbc39087e305ca))) (q (q (w 0x21ec49e865505fe 0x926168817f0c2a 0x250c449887d0b5d 0x1df432a8659087e) (w 0x1dac3b282e505fe 0x68c124871917da 0x4bc0948dd705a2 0x58410081350246)) (q (w 0x1ec2e28dd71466 0x48e07b812905a2 0x99411783850f01 0x9242678d1e8493) (w 0xa0e17b812284d7 0x1e3214ec0890e29 0xd9409a828304d6 0xb0c6eb80070012)))) (q (q (q (w 0x1752135c1230252 0xa0e120838b077a 0x1f941b1ca7705fd 0x1ec2e280530eda) (w 0xec607b812905a2 0x20bc3f282850cfd 0x68c1d882830eda 0x3dc168807b0b8a)) (q (w 0x9ac09481230586 0xe14666426b9bae 0x20e40db83668507 0x1d2c40c82790fca) (w 0x1bb432a43678b32 0x20e40db82ff087e 0x1d2c40c82790fca 0xd9c54383d3070b))) (q (q (w 0x1ec2e2826b0266 0xb8c17280f705a2 0x4a46eb81230506 0x1ec2e288a28247) (w 0x48c0948a310452 0x69437f407b9bae 0x48e03487430eca 0x27f2094c5f31c49)) (q (w 0x1ddc398870f093a 0x1d540d381b70376 0x333c426880b0fde 0x27f438341a58252) (w 0x12740db81bb04f2 0x20bc3fe83c90e96 0x333c0d285c50fca 0x157460241a58252))))) (q (q (q (q (w 0xec61938a8484d7 0x34aa157c49f055d 0x127c29643c38012 0x11262b08b6c8887) (w 0x2fa2269cb7d1701 0xca444a44d989ba 0x13d619088e089cb 0x27aa296c1f11215)) (q (w 0x321c508452f8356 0x151e5be8a9c8a67 0x37e2291cde30a45 0x68436645719092) (w 0x16161908e128b07 0x167a277c55b09dd 0x7c43d4459f83e2 0xefe19483be8b47))) (q (q (w 0x243a2d2cde31569 0x12744a441f383e6 0x176e24d8c688b77 0x17f2251c5590945) (w 0x155c48745e78936 0xfa60f883e88be7 0x722fcc1b311fd 0x15c548401d8116)) (q (w 0x90c2af826e8bfb 0xc7e2d3831e8c03 0x13d2272c31d09c9 0xca42c244f5864a) (w 0x16160d78e528653 0xefa2d3c5571b9d 0x29440843bf863a 0xb6e0f882da8c1b)))) (q (q (q (w 0x16ba00ec1bd0039 0x164a0dec41114ca 0xf4c50c86138b32 0x10246eb84d10e62) (w 0x8c6d744d190ca 0x16c67b867d0b5e 0x189e08e8c288047 0x16c43f885051119)) (q (w 0xbfc5f887f50516 0x1a3c4a1865f0db6 0x34242ea46298822 0x1b9c68f46379306) (w 0x16645338ddc8c73 0x9c431483d30b26 0x9e42f4843f0c72 0x10240d2813b006e))) (q (q (w 0xbe41208637127e 0x67c07b807b1bae 0x319426a85968277 0x375c0cf813b01c6) (w 0x104408186708277 0x1ec6eb859307a6 0x1652314c5e9087e 0x18a40f181e70626)) (q (w 0x299c32a85991286 0x17a421f8ddd05fe 0x9040d28dd704f2 0x29c03d893f05f2) (w 0x9046eb86370276 0x2434418413b85f2 0xcbc1998dfd08ea 0x1cfc17d8c130956)))))) (q (q (q (q (q (w 0x195432e8943122a 0x377421d82d705fe 0x2d041418ccf04f2 0x375c17c813b093a) (w 0x9ca09dc1a500f6 0x13540f3821305ee 0x18e40b981931a3e 0x375c204813b02e2)) (q (w 0xfc4065859a8b2b 0x27740a382b90556 0x182421f810305ba 0x250c36d868f0ca2) (w 0x9c411982828b37 0x2164053821309fe 0x1ab2314cdd70dbe 0x13fc05384cf0466))) (q (q (w 0x20c44bc82130a02 0xccc31485c5105e 0x10fc2cd8413065e 0x6942bf86370bd2) (w 0x10240b8863902e6 0x1ec5a081031bae 0x191e2e286de8c53 0x7d413980a70402)) (q (w 0xbfc32a892d0576 0x40c3148ddd05ae 0x9e431c85951682 0x375c09d817302e2) (w 0x4ee20481a500f6 0x16742c98b6b14a1 0x250c44984d10403 0xbfc66486550cb2)))) (q (q (q (w 0x6946eb8ddd05ae 0x1ec5a081030812 0x13460b885c504f2 0x375c1b38aed0709) (w 0x2d0413c8ddd05ae 0x25e4005820100f6 0x375c0b884d1105e 0x1ec5a081030812)) (q (w 0xaa4322420184f2 0xaec668802901aa 0x18142098411028e 0x77421d892d1286) (w 0x362c66786550cb2 0x377424e82d705fe 0x1e3417c80591512 0x9e45a081030402))) (q (q (w 0x6946eb857f00f6 0x361a014c13b0812 0x239c28183ad0af6 0x1974449891516de) (w 0x333c16c82ff0cb2 0x72c6ee826904c6 0x10240d28199033e 0x18dc2f4807b1682)) (q (w 0xa46b18dd70482 0x4ee323897881ab 0xbdc06a420182e2 0x2ef408e864681ab) (w 0xa412080d5022e 0x29c4ff8aa681ab 0x5cc0b882010c72 0xbdc134cdd705f2))))) (q (q (q (q (w 0x17a421c8cac86cf 0xc046698dfd0cba 0x2a041458ddd070b 0x9d41b38df70492) (w 0x347c26a84cf0426 0x174c0d28009014e 0x12746678dd712da 0xd9e204826901aa)) (q (w 0xe12268c4391825 0x984124828b0466 0x6946eb827504c6 0x140c4828dfc8493) (w 0x24545b78c13095e 0xbfc32c865d1126 0x1352130c2d90872 0x249c69e42638a2a))) (q (q (w 0x92413085e91306 0xd9c1008df71bba 0x174c24e896d199e 0x375c134824101aa) (w 0x2d040148409034a 0x2bb420840d580f6 0x195453389430b32 0x17a46e082d90872)) (q (w 0x53c0a68ccf12ca 0x66c07b81cb0392 0xbdc56d8ddd033e 0x1ec5a081a51bae) (w 0xa406a878f00a6 0x2dac3098a66829b 0x17a40d28dd7086a 0x19ac2688cce829f)))) (q (q (q (w 0x30dc48a8dfd029e 0xbfc2f484ff0cba 0x308416882e9046e 0x1e3c0d28189006a) (w 0xa4024811d1bba 0x5c468f84d5041a 0x375c4b6800b0812 0xbe40b9820101aa)) (q (w 0x289c01e414f829a 0x1354024820d029e 0x375c4b68d1f0016 0x5c406a878f0812) (w 0xbe40b98201023a 0x1ff2014c029029a 0x36746eb40d59416 0x325a0a6c4350bd2))) (q (q (w 0x197c2b4414f8a2a 0xba41cb84110d1e 0x53c66982d1192e 0x5342f4898309aa) (w 0x69403d8dd707a6 0x60a0a6c0290812 0x240c2f442498c1e 0x15da0a6cdd7029a)) (q (w 0x154c64b85110516 0x9a64fb876284c3 0x7fa1b3c8c918d5 0x33dc20a862b0666) (w 0x24b44a185e303d2 0x19540ee80d31af2 0x16c04a82ff13f6 0x43c63589a9157a))))))) (q (q (q (q (q (q (w 0x7a65508c1281a7 0x69470081970f4d 0x2d0c0a68ddd05b2 0x7fe03d8b410052) (w 0x74e16c810f03a5 0x27f42e9825719ed 0x24b44d485130e0e 0x333c17f865510f6)) (q (w 0x6f450c84390e52 0x1ff4417810f0b02 0xb6454f86e50d1e 0x6f608782d913f6) (w 0x20bc014822119c1 0x2544d4425783fe 0x27ec32a8d7910f6 0x59408781eb05fe))) (q (q (w 0x34c20583da82cb 0x21ec49686850046 0xc0c04a865502f2 0x1b94347810f134e) (w 0x8e0b182d9153e 0x59401182570379 0x375c2bf81d302c6 0x1ec5a082d9034a)) (q (w 0xa45a1814d1bba 0x1d2c0ff87fb0f22 0x69417f402383fe 0x122c3fd85308053) (w 0x259c66784ab1506 0x23c04c8053182a 0x4140858599058e 0x24540bf81810b5e)))) (q (q (q (w 0x196432e887b1126 0x7c0d280290caa 0xa66eb807b0046 0xa442585c51059) (w 0x3482014c07b1682 0x246c47483a904ea 0x23e1db861710f6 0x8c4069c1d502b9)) (q (w 0x9c41398ccd0512 0x23c0c08081050a 0x333c19682611bfa 0x444197833b09ee) (w 0x10bc13c85d30936 0x17c407b80fd085a 0x6942cb831509aa 0x8c00f896d138a))) (q (q (w 0x1ec5a0817b1bae 0x2d92047c029086a 0x15842108c971502 0x2e4427b89a0829b) (w 0xc4c0a686bb0862 0x11220a6c56107c2 0x15840a68ce11502 0x3dc040809900a6)) (q (w 0x25b40d2817f0302 0x8c00f8dd702f6 0x10d40d2819700f6 0x23ea014c08f0052) (w 0x8140f0414d834a 0x9bc13882830482 0x37f40c381658ab6 0x196444985ad0a0a))))) (q (q (q (q (w 0x17fc0d2827505fe 0x375c26a85910b32 0xa2c67041878102 0x37f404c805302ca) (w 0x196444985ad0a0a 0x60404081870606 0x25b40d2814d10f6 0x23c1f0831302f6)) (q (w 0x13542c885990bfe 0x1ec011801f0052 0x17143c840299bae 0x2d02014c0290f32) (w 0x10a2047c07b05b2 0x16bc2ea843509e6 0x192a0a6c5930b32 0x2c7c1dd8ccf0b76))) (q (q (w 0x9fc2e885490ada 0x161c55585ae830f 0x224c4df81870b32 0x15c46b86590cb6) (w 0x175463284f300a6 0x13545758dfd062a 0x6940decdd7093e 0x23c6eb896d138a)) (q (w 0x7fe03d8023003e 0x45212bc5051529 0x1104089830d0702 0x33c276832d088e) (w 0xd5c197833d199e 0x26ac15d88f109ae 0x24b443b8a2f0862 0x299c32a8659086a)))) (q (q (q (w 0x348c02981fb05fe 0x6c09882571bfa 0x375c4b689c5034a 0x7c24f8b41011e) (w 0x17fc5a1807b0046 0x78c10082f88227 0x7ec07b8bbe822b 0xbfc029819f0caa)) (q (w 0x5cc17c824100da 0x6942ff8113022a 0x7c24f8b41011e 0x44e5a1807b0046) (w 0x67c0fa842509f9 0xbe411e806d1036 0x10d40a5811502e6 0x196445088930b5e))) (q (q (w 0xf5c46b85030caa 0x2bac6328dfd00a6 0x166418983e10226 0x127c0ff85910b2e) (w 0x7c0d280291686 0x23c6eb807b0046 0x16b42828dfc8053 0x38a42cc85ff02ca)) (q (w 0x8c00f84cf0b22 0x4560048dd700f6 0xa66ee80291c05 0x26fc6fe8057030d) (w 0x13fc32d8b43186e 0x377411482ff10fe 0x135418a8dd7192e 0x319413c805305a2)))))) (q (q (q (q (q (w 0x334c20b841908ba 0x240c26a814f1326 0x2d042f489830b3a 0x25b44e281a50052) (w 0x375c03d8023003e 0x13f428183d68053 0x61c2cb84250b32 0x2d0c0fa81bd033e)) (q (w 0x37f42b183e51036 0xa40b0896d138a 0x175402b8adb047a 0x1ec011801f00a6) (w 0x26fc32a88a11bae 0x377404782ff0cb6 0x464089414b834a 0x17fc2c881fb0b32))) (q (q (w 0x23c0a58aeb186e 0x4c6ee8b41034a 0x14c2ea823d001e 0x333a089cdd700f6) (w 0x11542a48dfd163e 0x16745288ac1186e 0x175408985e91306 0x14c6ee81a500ae)) (q (w 0x8c00f896d0022 0x58417c8dd700f6 0xa40b0878d0052 0xb5c69688fc8227) (w 0x333c5a182790132 0x44c24d849f0222 0x2d04011801f00a6 0x164a089cddd00f6)))) (q (q (q (w 0x144421085770b96 0x4662e9890d0516 0xedc609834f14f9 0x197448a86551312) (w 0x12b41d6850e8297 0x16446ff85990b96 0x4642f484d51506 0x22640a58dfd05b6)) (q (w 0xa0c6ee8b41034a 0x375c0b0811305f2 0x1e4424d8ccf0ba6 0x59c3fe882d0ff6) (w 0x8c00f849f1686 0x21ec0148e0300f6 0x46632e89150caa 0x22415d84010e0d))) (q (q (w 0x2d0408c808102fa 0x58408982f90506 0x2d0c0b385d31bae 0x1ec011801f093e) (w 0x195449680291c06 0x9e422e8d9c8233 0x375c16c82d70bd2 0x1ec5a08023003e)) (q (w 0x46417f414b9bba 0x4666ee81a50296 0x299c2cc82c71a69 0x18dc2f4808f086a) (w 0x58417c82410232 0x37746eb81130052 0x9942ea414b834a 0x19644498ddb022a))))) (q (q (q (q (w 0x18dc2f4808f05fe 0xa40b082f90482 0x2df40d28ddd0226 0x8c00f8dd70296) (w 0x135208ac11900f6 0x78c1f08597029a 0x224c0a58b7d022a 0x17a404782ff0cb2)) (q (w 0xbe412081190c6e 0x7c0d28ddd0226 0x5846eb807b0046 0x19c5a140298052) (w 0x123c2468698811f 0x214c02b85d08227 0x146208ac4e309c2 0x46616582c901ee))) (q (q (w 0x2fb203dc29f00f5 0x26920a5c9b50112 0x1df43bc877517d6 0x174c36b414d8ed6) (w 0x5f6045871082cb 0x181a0c3cac5004d 0xbd403b41ff8876 0x1e943be407786fa)) (q (w 0x1dbc53e84f10ede 0x1d9457f8cd284c3 0x263c3bc84510a06 0x1a9432f8ac10a92) (w 0x1d92132c69f137e 0x197c132877d1a1a 0x1ce424582610d4a 0x245c02b876d0ede)))) (q (q (q (w 0x127c38c849b0ede 0x30c44f386a084c3 0x23ac4e2832c84cb 0xcec1a086030aa6) (w 0xa2c48682070aee 0x15d2141c5d30a22 0x153c4d6857902a6 0x4dc2174153871a)) (q (w 0xec3c0815a850b 0x494217802f006a 0x8cc4d183a0805f 0xb5216dc2070892) (w 0x35c427d42d58ba6 0x174c2a986f90a22 0x111c0f48ddc869f 0x17a46fe8b4105ba))) (q (q (w 0x9945cc437d84f2 0x174c16a8165065a 0xb5614f84df166e 0xcb21c2c29f06f9) (w 0xb541c28b27069e 0x127c48b84df166e 0xc4c18780f085ab 0x2cdc24d82d50636)) (q (w 0x127c151829f026e 0x137c43986f881e3 0x137c37c40f181e2 0x3c408882db05ab) (w 0x266a078c49b0ba6 0x1be416dc4490466 0x1e5426f81110482 0xc6e151849b01e2)))))))) (q (q (q (q (q (w 0x127c0298e1518d5 0x90416d434f8936 0xae43278957069e 0xb54439884505ba) (w 0x1e5418d872b01fa 0x127c078876f0f9e 0xa8c14f82990936 0x137c10686f881e3)) (q (w 0x3c42e983410a02 0x14041168b3481e3 0x3c42cb842109f2 0x3ca078c4df0ba6) (w 0x165a16ac4051602 0x2b0a18dc3e10546 0x3c054434f844e 0x59c3a043858012))) (q (q (w 0x10061538d788743 0x126c08881271995 0x21144428b30880b 0x3bc3fa440b9082) (w 0x20e41d7831881df 0x135c2d48357102a 0xebe134877c8633 0x1f643f882d910d1)) (q (w 0x1dd464f877c8843 0x20c464f8838888f 0x54e0a985a68893 0x2942228c2e11151) (w 0x16740838a5f082e 0x1cda246c57f022a 0x1f7443487f5018a 0x1c845ef8b08818b)))) (q (q (q (w 0x24b43df448f8f8a 0x123c17f8b1f0caa 0x24fc13085bf018a 0x54c132811100a6) (w 0xa642bf81150ba6 0x3c42468a790b22 0x127c70a85d10a92 0xafa062c49b00ae)) (q (w 0x123c13c8b410132 0x2d0407e89fa891f 0x9846ee84cf84f2 0x126c24f8e15127e) (w 0x56402581d489a3 0x13440888c0702b6 0xa6417980f3018a 0x127c2e9859114f2))) (q (q (w 0x123418d8b370936 0x33e458640c58846 0x134617c817500d6 0x44426bc2650051) (w 0x3142c585d30936 0x27b455688d889bf 0x138617f865d122a 0x1fc42db83b70a95)) (q (w 0xdc427087e517be 0x16fc01481530a7e 0x138670a893f0b96 0x138411e85410051) (w 0x98426b80530b96 0x45424d849f0ba6 0x1fc226bc48d0afe 0x1fb43fa87211a72))))) (q (q (w 0x137c26b44e18fce 0x28c226bc0c50b16 0x3142c584d7117e 0xd741e740c58846) (w 0x15dc2bd85530896 0x301c08843cf861e 0x108e2e982f305de 0x108a26bc5d31a21)) (w 0x29742cb848d0936 0x4df818a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(5,15302197383),(8,15302197387),(10,15302197395),(12,657604719695413264),(14,6510901100098929594213157218484241),(15,14362787926),(16,68623707732133950399835851584589807650),(17,15704932439),(18,100957333674372041076719688),(19,242),(20,1917106),(22,126455515504777),(23,4827778051616938999298609632149639),(35,26297162157928485549760526),(41,1425454),(43,16309264599),(46,55497419007053436558229601451265015874),(48,129207784521903),(51,1094503917570736158),(52,86871082803233),(56,74962256289212361784475745),(59,70729687525275681535656075),(60,1499315),(61,16309371063),(67,4169432579004432777248),(71,133606166216734),(75,36574175471427285001044000),(80,4929105909737559610537468450955402),(86,95668115996815),(87,1071986469458690252),(90,1094503914349478027),(91,11142914371302220750890),(93,299615645461810701747874029590),(94,8966176093294126874824),(98,73450582474331517670285481),(102,1072111387911702669827462397966),(104,7564079388915934544008),(105,554662426383223025119188353160),(106,1917123),(109,14228545685),(110,9150404799260976144438),(112,31133418919791600020480025),(114,123155906756641),(116,8855446079355061403737),(119,1117015863494377505),(120,1094501718212468951),(124,2730433400723600564246),(125,1288125153087315990),(128,9187573055373639557289),(131,136905506963666),(132,1035914782559297551),(134,9187550532427432263849),(136,123160269013145),(137,122407429003680743806222365),(138,15369691250),(140,455617249380524399311005671438),(145,10604380193),(148,15704268833),(157,8633792384058772242566),(161,41210936217137444710528251043871195166),(162,1080987063387955233),(165,92369581113359),(166,886440030384621484789832400926),(167,136904835916003),(169,1085498367852445922),(178,15772410024),(180,136905506963639),(181,1085490119501545617),(182,282277834454667368440636071942),(183,222849155601896803509655912454),(187,4169256920474808737814),(188,123615100178952994481725446),(190,1080943082922696719),(195,1121528264047132839),(197,1396214294466838550),(199,31131869222130632009891854),(200,85222285762590),(202,131956428898385),(203,157784281120800),(209,10604445729),(210,1916961),(212,36574286124867378299011097),(216,436899747496976401),(220,31131906138136776894832665),(222,38884543828188187283795573727253954592),(227,129758144512175),(233,391225625741029291573777784858),(239,194621209395299),(240,873790146729820294),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(244,4169401058205087760416),(246,122105197422654854925770786),(247,873791246241448070),(249,1071982067385172110),(254,36572404367797585294180384),(255,29319661219452239766355993),(256,1053929734382108806),(263,131953677688944),(266,8302003207705168330897),(267,53801368229771473083162638),(268,1035927981531660455),(269,1094498417932353582),(270,1035927981128999046),(271,1035927981531652230),(273,1013428124329910414),(287,1342130966025822218),(292,34155733405747540530479118),(294,1121529913381675177),(296,71939646596776408078729384),(297,1504264402646474766),(299,36574286196931020255068192),(304,1094497319427178526),(305,1121524965713928361),(306,1071985919098478761),(308,819742001720664094),(309,1094503917638443174),(316,15704719384),(321,4929222290610170268775057259356329),(322,4381532852081564785254037357478022),(329,279794095952431733781381193750),(333,1378164161628233746),(334,1116971880478400527),(336,123155906248737),(338,12617969311017995788313),(342,54103894832584708849975328),(343,968375087236645023),(351,2398324455051618361358),(354,8855405529915917942896),(355,16376553667),(362,9039999095086375403669),(365,1040455770481967273),(381,12618009843414642122777),(395,132506923507913),(396,58491062112114732006995962928524689432),(397,133605831139475),(399,8486502173637977514081),(404,9150670557278187004109),(408,247615514129584100224161562642),(411,9187573055922724569288),(412,12027736550504451858438),(415,1117015867252736089),(417,126458200129735),(418,117661167575174),(419,126457260597382),(420,126458200121478),(421,15973752991),(423,100617193595030),(424,891425031574052344718489354278),(425,133604018937991),(428,1013428126947156118),(429,29319698112917294823981078),(431,7416487435122425118868),(433,2398328957002045448214),(434,133602944868487),(435,1950084479322415126),(444,12175328519691929477130),(445,8966176081197418266670),(446,74962256307204767980724256),(447,13691871370),(449,12618117929805698768918),(450,86871284777103),(451,32947139713123221101887532),(452,133602944958614),(453,8965941872572694085766),(454,1071985919098724522),(459,963870386419859479),(462,9187573055922724602068),(463,1121529914053107933),(464,819705163584626715),(465,596756016009306079611418329248),(471,1116992773749678110),(472,1094506666551681237),(473,1042418959786412277015595376687),(474,1121529912375287977),(478,133606703292563),(479,9150670557277851328681),(481,1035946124077547667),(482,931005871429744064899861381174),(484,10603937825),(487,596759038582136557013076336816),(490,134156593627341),(491,299616552525263421529146122272),(492,164713781428663573040849659881202540625954),(493,846853145309220564801958363154),(497,117661972979858),(498,6567549832735775522847),(499,8855085730905826123814),(500,4401807832231444413006250855481484),(502,100953275899622720009322576),(503,31133049948863736691679246),(506,136905506980008),(509,8265136759850902552728),(510,14027415695),(512,34456821085967879258587142),(513,9187564030578574876841),(514,1004420926685913241),(515,5829855740962542395422),(517,931005871798895180185370263648),(518,1062238995113066030127984623630),(525,14564352151),(528,1117024661197946937),(529,74961665961856464655376553),(533,999917878962053270),(539,122408203798455938494070850),(542,911191878703055561616668893287),(545,968361341327909006),(546,8892402627796626956433),(547,931005871429635980159749652510),(548,113648177664727395913646136),(549,8892357580805304238225),(552,299615645461932312132623532057),(557,8412692696941886718105),(563,12349530278),(566,65288783422209257534333078),(572,7969817691493806317718),(582,1121529913046458583),(583,4746534505186968694829050264551455),(588,4665484102188652763256395961466894),(593,72846304054487886520139952),(594,1099011915446075539),(595,1121530463137374361),(596,12987588775371487281240),(603,136901479964807),(605,4928925149332817701202931799605280),(606,299615645461855742692017176608),(613,1013397337668722827),(615,579410950118453397453403324447),(616,589318098169921434012177645714),(617,8191327264457341853834),(618,15705358563),(619,601706263865281270878838243473),(620,16309330134),(621,206716307021912),(623,73450582474331517670072489),(624,614090803521236657890551857184),(626,134156191015117),(631,72846377850447738093035690),(634,999917328266371207),(645,8356949515742184425547805761994777),(646,8523413698179507732623),(649,1288047087694561297),(654,16926990828142991851642905),(656,9187505488733838868674),(657,8781695141208057913558),(658,1080992019110232232),(659,8855491120849296162912),(660,1117024664621220008),(662,9187564028380759531673),(663,2398324453952106733582),(665,74962293218737005958660296),(667,100616656593031),(669,13208337187767973240879),(675,8486502191785355919560),(682,131957302051020),(691,9187573053174213935308),(696,1085496718115201232),(702,12986944724889504055321),(705,8302003194510558371873),(706,4169256925422543880209),(717,103669853657478479409840153),(719,72846451614922529348010153),(721,75263934310268061382795433),(722,8781695141208057888977),(723,132506923581644),(731,50032074285083),(732,10603995169),(733,68917073743775511530954897),(735,8264961083723386978335),(736,9664471073),(739,224308023345242),(747,8486326530506415587471),(748,9187505488733100589209),(749,68917073721255315042222240),(750,14647012050793696149510),(751,14315123789751604543522),(752,282280554021248159845097685010),(753,14942159955973048975366),(754,564568668108990981562980049041),(755,68917073721255861844885649),(756,16644915320),(757,202864257859632),(758,1504246260704862239),(759,3547439),(760,2398328948755641090070),(761,72846451628423430679101582),(763,3285257),(764,4169401060404110942239),(765,3481873),(766,40380006460514086019730429010490106001),(767,15705358438),(768,129204428857486),(769,1071953480082833547),(770,3449113),(771,3579064711052293357600),(772,3547417),(773,19647110820272602343530518),(774,1071982067385098379),(776,2951794321361710825489),(780,129208120172703),(781,9003074082841747325122),(782,217710953578586),(783,963857191877664907),(784,71939572589095693147291782),(785,107295856132375647535620130),(786,8191142586633432547467),(787,8191142586083341181063),(790,183632468197446),(791,3186987),(792,2292130182306663800595177550299156),(798,3481903),(800,34155991687194967395319822),(804,1589801458478759958),(805,15704653840),(808,3547447),(809,80273610948675),(815,3547457),(816,3187015),(817,72846193360509896198996128),(818,3219821),(821,557140121031123836629127708808),(822,3252579),(823,129204562944139),(825,26599578080260235488083990),(826,3187019),(828,12322934004627232448586),(830,11437373169657520209951),(833,3252563),(835,1585381974309797920),(836,26599578080272879938953242),(838,132506655138007),(840,9150666047630171045977),(841,3383643),(848,129204361699470),(849,14832722058),(851,3252585),(852,716157561896443937),(854,133605965349032),(855,828762947891486873),(856,2941263),(860,1035908187906162790),(862,1035914782559707169),(863,129203958825006),(865,129203958038543),(866,1080944184179867760),(869,15772475614),(871,34155733468816078933450784),(873,73450914551758589800456386),(874,15772401839),(876,39880044870635198900265773264640671774),(878,1945606172422307854),(883,16040878255),(884,1058442130840871051),(885,4169256920474808737818),(887,299616552525258930575983132742),(888,1441187618577711129),(892,15302287528),(893,132506923434089),(898,136347495178271),(909,684627416971264024),(925,1008928924358934575),(926,100616723685523),(927,12618009843415447429145),(944,70729318567867413383168134),(952,1062978716488294539),(959,4169450593403546238990),(960,8781677101517358022798),(962,549700389471175567732370358326),(964,80273610948672),(965,8486466160789045043374),(967,122607224742041),(970,1008886590141939808),(971,1090003616747094217),(973,238048629882912),(975,4169450593402942259232),(977,8892344075503443116185),(979,86441553801710807428620317),(983,74961887318280646809100352),(984,1080965627676663920),(987,1116980129165262968),(988,614091408168631960482851913922),(989,6510321728),(990,72846451646456524242059458),(993,132506050183232),(997,129204562903086),(1024,15680196387296646717487),(1025,15680277460337350688838),(1037,11142342363015744405542),(1040,12987016787981905428497),(1053,123155504037921),(1060,132506923434153),(1066,8966176092744169808047),(1078,1639370194860736556),(1079,131951059410991),(1080,1504264404458881094),(1082,1589827299216908370),(1083,3383655),(1084,2941249),(1085,3383583),(1088,14832279698),(1090,9150621011627119288416),(1091,9150621011629736509529),(1092,69518842983037269615321177),(1093,2398292928205697630240),(1095,2941215),(1096,19647110820264355939172366),(1097,3449209),(1101,1099011914909532372),(1102,9150593986187708997784),(1103,1094503917638443206),(1104,3383599),(1105,1376346),(1106,26297162157915291007500302),(1109,36574286124865180886564896),(1110,12986944725439260139551),(1111,13872496542763753201752),(1112,1292586425275514912),(1113,34155733468806181718056982),(1114,4464580488031405129753),(1115,500915750973232424705161973518060919259202),(1116,36574175471422335722389542),(1117,36574286196931022469922886),(1118,3481959),(1120,100617260703894),(1123,38218996668572593206653659048547967001),(1124,3547423),(1125,28110882973767107906584590),(1126,129204361674894),(1127,11142297321521979711530),(1128,1288114707726852110),(1129,8966203116540420317386),(1131,11806425149669892284448),(1132,131948912320605),(1133,14206428078128464511811598),(1134,1058439931279818782),(1135,130857723322563),(1137,123155906691105),(1139,12987471686730588627024),(1140,1020099166546597742856454406176),(1141,1094481374092542086),(1142,1013406134097330321),(1144,11437526296992653131814),(1145,999917328803635350),(1146,15034196169),(1147,1058472916629209118),(1149,226503757856800),(1153,136905506832562),(1155,2398292919958622093326),(1156,60147306544628731920924694),(1158,1085494517078286505),(1160,14362001441),(1161,8302003194510626160776),(1162,3514721),(1164,1080990361923018823),(1165,3481935),(1166,72846193360510995777732768),(1167,3514703),(1168,2951812344557387202574),(1169,3449143),(1170,1585399016740028448),(1172,1026944424931295426),(1174,3383607),(1175,36574286156372784414244886),(1176,1445722008624758840),(1178,19647073926779507122053142),(1179,819738700904136727),(1180,16926990828142991851642902),(1181,1876188),(1182,3449175),(1183,136351656902713),(1184,16175161566),(1185,3383639),(1186,3088727),(1187,10588822942266880737311),(1189,1292563332980850710),(1190,819735405792378934),(1191,128652659474566),(1193,9150593984536427307062),(1194,29319845722928921377816598),(1195,3514655),(1196,1089971176791556242),(1197,1117015865104793657),(1198,24181246803175858512207886),(1199,136903694680231),(1200,14315123807345938333762),(1201,999887088878035091),(1204,292759817121169425),(1207,31132238179530654429216782),(1208,1589797059895279630),(1209,11843318655411846119453),(1210,194068164771872),(1212,87421577379930),(1213,1071985915743035558),(1214,999895335215218827),(1215,122060220686486),(1216,129758144315567),(1217,136905506963634),(1218,1094504467595583658),(1219,2398292928205429145614),(1220,3383631),(1221,12359863518272464486432),(1222,1076448282543308939),(1223,136905372188702),(1224,1121528812863299737),(1225,136905507012824),(1226,68010268662564701021798464),(1229,1040428282691272873),(1230,26599578080260235488075790),(1231,133603012305062),(1233,130857387450534),(1234,13208413754460270542886),(1235,19647110820264355939139598),(1236,10551929453568162258958),(1239,132506923376816),(1240,1071953480082661515),(1241,14508844000472858901004302),(1243,74962293218737005958398120),(1246,27505460689152772346716174),(1247,3481969),(1248,133603012304935),(1249,11806208971939372072977),(1250,133605092925618),(1251,1035927975893524519),(1253,1121529913650462902),(1257,6789122479188201324680),(1258,226503757791264),(1260,136349642858551),(1261,8412728726287990120593),(1263,13208332681418425950255),(1264,75263860392666485421891753),(1265,1071985919098314891),(1266,34155991687204313848209440),(1268,96718529974000387191210001),(1270,106394622792095407274688544),(1272,614090803558139192279955792038),(1274,134156593750236),(1276,549710667370013839715072196760),(1277,2398328961401299927062),(1278,8412728729586524954769),(1279,1071952929991499918),(1282,1080959577744744497),(1283,1080943079768596527),(1284,616567892710112528347975663800),(1286,3449191),(1287,999917328870465671),(1289,8412728726839155589314),(1290,9187505493132019597506),(1291,36573585126071831024295968),(1292,13872496542762007986201),(1293,299615645646426766220475121711),(1294,9187577558973267247304),(1295,2730433392477196206094),(1296,8966153548354129412230),(1297,8486326530506415587462),(1298,86447346507248549730648155),(1299,127008828539079),(1301,8892357587952331268290),(1302,8191075032088930558091),(1303,1042418959786412277015595376678),(1304,133602945056918),(1305,133602945089690),(1306,15839469781),(1307,11142914363602015477798),(1308,8486186851289478258712),(1309,184172560121888),(1312,3579082729848245190688),(1313,12987016787981636993041),(1314,1121514516997619865),(1315,1508741612518481937),(1316,123705729687699),(1317,7969948304129337270408),(1318,12986944727638752886809),(1319,1121530462063894697),(1320,136905573990569),(1321,19647110851799450076315670),(1323,8966081491310451245194),(1324,1085494517749383337),(1325,1932097572362125344),(1326,133605831098551),(1328,1099011915513651410),(1329,16926990841650492131688462),(1331,4464634531777360625696),(1332,616567590146598210915469172888),(1333,29319698144468883111936022),(1334,29319661219450040407744537),(1335,8412728726838417309849),(1338,29319698112917294823981070),(1340,134156727894199),(1341,1657386792527863856),(1342,1585329197751697440),(1343,106397794988027802357596174),(1344,1071984816164249742),(1345,1585333595798052896),(1347,134156727763127),(1349,26296202859679909463449626),(1350,1085496717376848066),(1353,1022417731398590602),(1355,3514711),(1356,67708074123674889355853998),(1357,31133086873872682381991961),(1359,238048629948448),(1361,999886538786586657),(1364,1950088878576943126),(1366,34154552733070276901994527),(1367,8744815162209313816770),(1368,1121520017039089872),(1369,8486331036855090684078),(1371,289712427268365160154757873716),(1372,13208413754460270772294),(1373,1540287703315832914),(1374,10551929453568162258970),(1375,1067476821644869837),(1376,136905507045596),(1379,133602072543379),(1380,118209849516179),(1382,8854982152514657853465),(1383,9150593986187239162008),(1384,999886538719502471),(1385,8966189606292300644451),(1386,12987052816778589241376),(1387,1022435325195247754),(1390,133606502310101),(1391,1288047087694594065),(1392,1445722007819452472),(1393,34154552733070276230897686),(1394,96718234826095207838384153),(1395,299615645461891771489036132384),(1396,4888650045273050160963861810184224),(1397,16175128798),(1399,1657386792527601681),(1402,1094475876803010707),(1404,13577348635934461657136),(1406,34155991687204313848086545),(1409,9187505488733570433170),(1410,75264044999740253590274208),(1413,911191879182738430190909456473),(1415,188570606698528),(1416,8191322730618527293575),(1417,999887088877944855),(1419,1099010266179010764),(1420,34155991687204313848217632),(1421,999917328870269063),(1423,4169450602748791087136),(1425,34155733468821026131673119),(1426,972895731106177177),(1427,1085494518957662409),(1431,614091710584585833374241325254),(1433,1094504467595583690),(1434,15302197415),(1435,133605831139541),(1436,299615645461891771488432029721),(1437,116009685147786),(1438,819708464737247286),(1440,15704965174),(1441,15704768542),(1442,1071983720075436198),(1443,26296534905579585849786399),(1444,1116992773347090489),(1445,6715299456500600873014),(1446,129204563075226),(1447,1094503917571096746),(1450,614085967522769794793001386134),(1452,544988887400325145),(1454,1080950778497736734),(1456,133605831155925),(1457,8781442908838773792903),(1459,1094503917571219669),(1460,554652754017412896605355507848),(1461,119311374639250),(1464,4169401058205691543566),(1467,132506923630768),(1468,10551947455322220896270),(1471,1058442681200550027),(1473,4827785482278861670450123736801302),(1474,72846451610424975155347600),(1475,824252201505603735),(1476,873796744135131270),(1477,8486502191235264069766),(1482,71939609680754869359984774),(1483,83569394008097),(1486,11142297321521979711502),(1487,118208238706835),(1488,968361341193633816),(1489,69823878766432928203858114),(1491,4169279430226541232145),(1492,279794095952418218034696757270),(1498,8523395679932774949014),(1499,963870386017198219),(1500,8486511180284925698087),(1501,74960558977053760920043654),(1505,86871082655759),(1506,12322934004626560786446),(1507,1657386792259026961),(1510,7932924198398517723281),(1511,12617969311018801094687),(1515,1116971880478531599),(1518,1094503917571219657),(1519,86865713946639),(1520,968374535870070918),(1521,16241721458),(1522,8191142586633432514695),(1523,8191142586633432539271),(1525,1035914781552861214),(1526,11275583518),(1527,1376320),(1529,788217355763310656),(1530,1085464278964977830),(1531,999886538719518862),(1532,1085494517279621265),(1534,87421577379904),(1535,1085491220019667089),(1536,8966189605742276296870),(1537,126458199072832),(1539,1071958427885191337),(1541,1116992767508553756),(1542,833262149740863630),(1543,1008893738108371040),(1544,1013397337601654926),(1545,1585329197751664672),(1547,123159598211216),(1550,1085494518353567920),(1553,1504261105521393678),(1554,73450730043779953600913542),(1555,6457076578413041164321),(1560,129207784300682),(1561,79171347521552),(1563,16175194339),(1564,31133418919791602235080726),(1565,6493974569610265051272),(1566,12322888965331752443921),(1567,55616491358518594042486920),(1569,1071985916347015337),(1570,1013432525933666450),(1571,71937580309201187664699422),(1572,788223404620783751),(1573,8412728724089973784721),(1575,1013431425616298014),(1577,111225640025577860217970735),(1578,1080995317913796655),(1581,9187573052624927580329),(1583,596756016009306079611686912194),(1584,8560262142083443261511),(1586,15503966383),(1587,1080963972637270070),(1589,1288055334098952214),(1592,1008925627905581208),(1595,34155991790799199368519694),(1597,34155991790799201516257294),(1600,53330609184793),(1601,74962256325246109491724454),(1602,13208413754460270682150),(1603,132507124932816),(1606,34154552733070276633559054),(1607,16644374648),(1608,86871821705354),(1610,968375087236792473),(1611,1859752),(1614,9150548930945954291766),(1615,13872496542763753201720),(1618,133603012305031),(1619,1026921882392518791),(1620,10551947454772330766350),(1621,70730720759141332610760839),(1623,136903225057464),(1624,74962256325246109626417347),(1627,1071952929991475249),(1630,1094501713648107550),(1632,136904432885943),(1633,2398328957552807952398),(1634,11275534360),(1638,15302221992),(1639,15705309280),(1640,188030850195478),(1641,136905507012792),(1645,132506923581610),(1647,1008886590141939805),(1648,15302197406),(1650,1058446529558601897),(1651,69518842685763405895426071),(1652,100953939833753197487767566),(1655,9150620988537844391975),(1656,34155733486820580227538966),(1657,1504242962169978911),(1659,11437373169657520111647),(1661,1008893184392421391),(1662,1441214007527989280),(1664,7932973744041330139274),(1665,1771099121151472033814),(1666,16711983320),(1667,131953811923118),(1669,1950111969327906841),(1674,117661771554950),(1676,1121530462734844057),(1678,1657386792259166225),(1679,1094498968627724434),(1681,16175055023),(1684,1693488165703065656),(1687,9150404794861318774800),(1692,36574175471427282584993817),(1696,999886538719518865),(1698,1121529913650503862),(1699,1360184397399375886),(1700,122406174417886809864421391),(1701,132506923434160),(1705,73451025250240728497700998),(1706,83572547919905),(1707,1585388572453380128),(1709,1360122824748253201),(1710,1441218405574565920),(1713,8191142586083274047633),(1714,170978420654112),(1716,132506922590289),(1718,13577312604388260847663),(1721,1121524412534620214),(1722,188022327369750),(1723,15771983918),(1724,34456821063449881121734662),(1726,8966144541154941845643),(1727,13208332681419566800943),(1728,9187573052623585460403),(1730,12987052816778924843040),(1732,1121523314097250473),(1733,3210026233041166532633),(1734,279800745413397015364444094489),(1736,819741997224288271),(1737,10551929449170115747865),(1738,8781474434036165386382),(1740,1121529913046384852),(1741,79169199546393),(1744,5030631864864080928423537819074694),(1747,1445717610041507888),(1750,1080951332146298992),(1753,8191327264458147504329),(1755,1080980472493310064),(1756,175933739245600),(1757,963870381855465495),(1758,4169401058205087686688),(1760,96723215973965195295186976),(1762,1013397337601589383),(1764,65289816399337291370348680),(1769,1982528),(1771,1982698),(1772,15704219712),(1774,1916992),(1775,95668115996687),(1777,130857454854339),(1779,131947905556544),(1780,72539534142025365212102688),(1782,79169132552207),(1783,86867928891425),(1785,131948911779867),(1786,34155733486830477442932768),(1787,15302197402),(1789,3431504269258680164366),(1790,16108044400),(1793,1916956),(1794,1916995),(1795,10604470407),(1797,79171347496993),(1799,8486322008206566809616),(1800,7932973748439779303562),(1802,15033679905),(1806,5571209470627497115679),(1808,648567828726947869),(1811,1441214007528063023),(1814,1917157),(1815,886434587192676242981432901662),(1817,8412728729038313152706),(1819,128658296324187),(1822,73450877491609213990944902),(1823,614073271218444040752331014158),(1825,10551785333982039891993),(1826,708174244735740890134583042080),(1829,8855473083357954695207),(1830,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2411881d51495 0x13c608885d30c06 0x752279c31b129d 0x8ac1378a4b013a) (w 0x13cc12084f1044e 0x174c088812504ca 0x137c59b849b093e 0x38542a0848e8483)) (q (w 0x174c17985cb04c2 0x24fc24f82990936 0x163c2cb84f180a6 0x90424680c514ba) (w 0x13e61be852689ef 0xc427b82f304e5 0x174c1208137006e 0x29742cb831b093e))) (q (q (w 0x1eec0d44137818a 0x16fc26787f50e42 0x9941308e15127e 0xa6424d849f0ba6) (w 0x29742c785990b2e 0x165c27880c5091a 0x3142468a5d0b1e 0xd7c01783468353)) (q (w 0x10bc0d4811105aa 0x3142c784df026e 0x3c459b849b0ba6 0x2da2017c57f022a) (w 0x9b4137822b013a 0x8c41448b68818b 0x31410284f2826f 0x107c24f813704da)))) (q (q (q (w 0xbcc2a08b3705aa 0x163c2e584230ba6 0xbc20b859714ba 0x1382062c49b091a) (w 0x24fc1b48575099e 0x174c239889d04c2 0x4de24f849b1c2a 0x150409b80c50221)) (q (w 0x126c2e982f30b96 0x163c24680f1166e 0x105c2cb829914ba 0x594014402f805e) (w 0x15fc08a802f0df2 0x316297872a805f 0x9b2078cc97005d 0x365456b82cf0142))) (q (q (w 0xbc18a85d30406 0x2d8a050c0f10512 0x25ea09bc2890ba6 0x3c414481a98ba6) (w 0x1dbc5b887788483 0x1a6c492840a84df 0x60430a887b1126 0xd1c217843504de)) (q (w 0x26041b8837f0642 0x58464885990b96 0x20456385931c2a 0x2ddc300824311d6) (w 0x904114822d19a6 0x284266849f0936 0xc5409b81ef07c2 0x3c41448b7f005e))))) (q (q (q (q (w 0x90622783b48143 0x1d941d784bd0ef9 0x9045278aae84df 0x9bc16ac59d1582) (w 0x1bdc5ae8779050e 0x15c3b787650eea 0x133407884dd062a 0x126c24f88e3005e)) (q (w 0xc5402b82d486ff 0xb56078802f09ba 0x1c3469781f50975 0xa1c13686fd0e2a) (w 0x6c21dac79f04ea 0x20d438880891bf6 0x6c21dac3b51082 0x1bfc2db80891196))) (q (q (w 0x14e41da87e70fca 0xed626685d10a92 0x1c343888d2f04ad 0x11ec56f42578e2a) (w 0x4fc18c44178892 0x12b41f58417127e 0x2454205856f095e 0x197443d8893137e)) (q (w 0xc0432a86590cb6 0x23640d84319850e 0x95c18c8841106a 0x1bfc3dd81b084af) (w 0x166412b87e70fca 0x174c20482d5076a 0x238c01784cd00ae 0x2841bf849b093e)))) (q (q (q (w 0x3394117899e8363 0x114441c42578406 0x6c218cc8310e52 0x284078819504ae) (w 0x90c5fa40a18936 0x6c41168b768363 0x28607880a10516 0x1f3c3958bb90a39)) (q (w 0x1c541d9870c8363 0xbfc4b486590dfa 0x7ec07e892e86ff 0x1f143f687210fea) (w 0x1d921d9c93f06fe 0x2e1411e83b306fe 0x21221bfc93f01ca 0x16642d0837f0896))) (q (q (w 0x15c5bb850313ea 0x133407884dd062a 0x14c24d8111005e 0x27d21bfc49f0142) (w 0x8dc16483b38b12 0xbc02b8b77045a 0x2aca1bfc37f01e2 0xece11784cd0766)) (q (w 0x33bc6738b4b1155 0x1c821dace3f134e 0x6c41da87c5118e 0x38fa1dac93f01ca) (w 0x1d8c3b2877503f6 0xecc4fa8599076a 0xdfc13a828f1786 0xbc26680f100ae)))))) (q (q (q (q (q (w 0x284029849b0222 0x15d21bfc2d5093e 0xece2e985790466 0x3c41bf83ad1091) (w 0x9fc06287ce86ff 0x3163b787e71082 0x2d743bc827f04dd 0x1baa137c76f0eea)) (q (w 0xedc18c8df508f6 0xc640cb8e448633 0x24fc270826f0362 0x14c01784cd05aa) (w 0x126c050811101ca 0xe220d8c37f093e 0x60407b826f82c2 0x21a4170819718d6))) (q (q (w 0x4621dac0990e66 0x9fc18c82d1053e 0x127c0728099076a 0x85a08cc49b0e76) (w 0x4644208cfb053e 0x444072802f099a 0x126c0d8873b06fe 0xb5424f80a100a6)) (q (w 0x1c64228877c8233 0x1dbc3ba8b5d0ef2 0xbc26682d50232 0x1cec1bf811101ca) (w 0x284029849b0362 0x82c51840a1893e 0x3c401780a109aa 0x152458f8dfc8233)))) (q (q (q (w 0x1624667873b0ba2 0x8dc30182c900a6 0x2b5c27f85110466 0x82c0728119084e) (w 0x15c24d85d3080a 0x28426a849f01e2 0xdd41244119805e 0x6c63f8872101fa)) (q (w 0xb5624d849f1c29 0xc5418cc4d70051 0x28426a80f1040e 0x7544e9437f805e) (w 0x7a616c81e883ab 0x2a41c2804903a9 0x266c1388d0106fe 0x127c24d85d30c06))) (q (q (w 0x3c405084d5040e 0x34a0eac02f062a 0xa2427f8427083a 0x174c0ea82330462) (w 0x3c4103849b093e 0x34e01780a109aa 0xb5408c849f09f1 0x34e24d80d30142)) (q (w 0x135410382890631 0xbc18a80f10142 0x23ac01440d381a6 0x8bc11b86031956) (w 0x81c18a85d301a6 0xbc05084d501e2 0x362420e899281a7 0x135407880d30a2a))))) (q (q (q (q (w 0x1fba069c02f0142 0x1d943e287e50362 0x9fc29782788363 0x1f3451d8ce883ab) (w 0xedc130827f03aa 0x126c07280c50362 0x14c0508dfd093e 0x126c08c80d30222)) (q (w 0x6c604c8260818b 0x3120eac0990ef1 0x34c08880530362 0x23c26a40c58936) (w 0x23e24f80a1005e 0xf54179807f00ed 0xa41a0858911d6 0x14442e9822709fe))) (q (q (w 0xa0c24f80ad00ae 0x135418a84dd018a 0x1de07880a1005e 0xa42c682a30509) (w 0xcb427f8c1d041a 0x15dc60b8553079e 0x14442e980770af6 0x46424d8111093e)) (q (w 0xc5426e80c50506 0xbc07880a109aa 0x24fc14c848e80ef 0x5ac1968241138a) (w 0x23c03b828f17f2 0x44407280530232 0xc5426e80c50506 0x3c4050802f09aa)))) (q (q (q (w 0x60a017c49f0936 0xa2c37c40778d86 0x317c1ea8a1280ff 0x13f42ff408f9276) (w 0x16c40fa85030a0a 0x19644968893056e 0x17a40d082ff11f6 0x106422b84c3127e)) (q (w 0x2afc1c9843508aa 0xa6458b85d11bba 0x2866fe8b410052 0x2d0416e88fb1bb9) (w 0x2b60138029053e 0x3542c5808f0141 0x9c014802f053e 0x163c2cc8a66811f))) (q (q (w 0x2d0c6ee81bd011e 0x2b449682b901fa 0x113421a82990342 0x2d0422b827905ba) (w 0x17a40138029053e 0x28606a8e3308aa 0x16646ee8d9b14cd 0x130c62583930ba2)) (q (w 0x3547198a130142 0xb742268435005e 0xa7c5a0845704f2 0x11542f480270052) (w 0x2b602b80268143 0xb64062c0f713f5 0x162c6ee85e9085a 0x2d0414c85d11582))))))) (q (q (q (q (q (q (w 0x2b426081a1053e 0x2840138029005e 0x2bac1d840d39c5a 0x10a41ae832d0a8e) (w 0x23a078c02f097e 0xe4c07883dd0b1a 0x28405684bf01a6 0x9c014802f01aa)) (q (w 0x38dc4e3408f9c5a 0x24b415b80a183f6 0x17a416c82ff0caa 0x4a4691839d00a6) (w 0xcb458b8b271bba 0x3541ee858b0b1a 0xa7c5a0802f0532 0x333c71680270052))) (q (q (w 0xb644fd40d3811e 0xa646ee812901e3 0x9c014829f1682 0xd844c985e90233) (w 0x10b407b808f199e 0x9c01780d30852 0x2cdc51384d482d7 0x34c214816b065a)) (q (w 0x38b4013802f01aa 0x10b407b811881a7 0x1744560858b0bd2 0x333c0138029005e) (w 0x2c7c029416b811e 0x333c013802f18ca 0x30340ad41b1811e 0xd1c1be80350092)))) (q (q (q (w 0x3dc21881b10ac6 0x37f452885e90232 0x5ac2a485530b96 0x175409480db0df2) (w 0xa7c01782f31bba 0x333c71680270052 0x34c1938321011e 0x1752069c02700ae)) (q (w 0x9e208cc027005e 0x7a42f4845d0de2 0x9c014829f1682 0x10d460986a50cbe) (w 0x56e0478ccf01a6 0x156c0b5cdfd1bba 0x6c60478ccf0252 0xa414f80a11681))) (q (q (w 0x2bac0b540a1804e 0x6c402981290142 0x23c6678027005e 0x4a40ad416b8232) (w 0x37f40478ccf1bba 0x23c416c8d6482b7 0x17a422c83368363 0x15c0948ddd0362)) (q (w 0xa640ad8c37166e 0x9c014829f1682 0x5ac069808f199e 0x34e013802f0baa) (w 0x56e2998453097d 0x5ae1d486b11349 0x14a0dec0511495 0x40c39741e98abe))))) (q (q (q (q (w 0x90655d84110faa 0x1d343f381bb0e11 0xa2c20142618b82 0x474053803c8507) (w 0xa3e401868a850b 0x304a16ac3ef10b5 0x24dc05d431990ea 0x1fb43f88c030f8a)) (q (w 0x1df219bc93f0fea 0x4cc1a3c71905c2 0xd7616882cb192a 0x2fb21b0cca51441) (w 0x64461f437d8512 0x301c6238027158e 0x95430088dd0abe 0x2d0c025837d0342))) (q (q (w 0xbdc60341918346 0x12c06f80d902aa 0x84c13940d98ba6 0x6460c88bec82ab) (w 0x31ea109c2e71a31 0xa041f7437d8a0a 0x2be43fa437f8116 0x1bca1cec7f10fda)) (q (w 0xeec1ce43b59896 0x1ab21cec7f10dfe 0xfc63041bd837a 0x347405c82530a06) (w 0xeec4df85fb1236 0x9bc6dd43cf850e 0x185c0c1818101ee 0x9be0448027079e)))) (q (q (q (w 0x36ec0b084791bed 0x100e0c1818101ee 0x12743b684b1096a 0x36e2202c82f0936) (w 0x9a20bc7e50792 0x13542e4841d9136 0x105c25189af0af2 0x20d4202887b0caa)) (q (w 0x126c2e9808904de 0x1db425884b3092a 0x24a424e83c90fca 0x1f92137c7fd105e) (w 0x100a202c3c90602 0x18c03e4403905e 0x105e06380c900c7 0x21ec32a840504ea))) (q (q (w 0x12cc24b849b0806 0xf243b684b1096a 0x9bc383804d093a 0x100e3fe882f1252) (w 0x31c3d982891145 0x13420180810132 0x1ff4494826f0e0e 0x12d4259876d105e)) (q (w 0x1724057426f893a 0x100e27384c91136 0x1fb460184058a06 0x12542e986d30bfa) (w 0x12c425a84b3092e 0x1f843f589290936 0x9bc2e287ef004e 0x37241178014883f)))))) (q (q (q (q (q (w 0x20407b80c702ba 0x59c0d38b7902fe 0x140c1998402802b 0x24a436985fd0ea6) (w 0x136400a87471c06 0x125424d85d3004e 0x12c425a84b3092e 0x21dc20f887b04de)) (q (w 0x207c00a87488807 0x125424d841f0806 0x9bc25884b50966 0x1dd200ac87710f6) (w 0x1b4c2fe8beb080a 0x12cc24b84950ba6 0x1dac3b484b1096a 0x2d0c24e8c4f0936))) (q (q (w 0x540138877093a 0x338411781bc802b 0x12540138417037b 0x12c425a84b3092e) (w 0x1274627849b0ee6 0x18e24b80628807 0x9d416882fd0e85 0x105e2c98026880b)) (q (w 0x1a8a20fc1a70605 0x107c5f7442380de 0x32413a822f080a 0x195425a84b300c6) (w 0x109e1688403002a 0x31c117801100f9 0x12cc24b84270182 0x12545258325096a)))) (q (q (q (w 0x292a008c4b1096a 0x109e25884b5092a 0x24a4202841f0fc1 0xb4420180150caa) (w 0x101613a8011084e 0x10143a8841f0fd5 0x100c00a865504ea 0x32200ac42705a2)) (q (w 0x12d4259801500c6 0x13642e18852802b 0x30403e80131252 0x125c24d8011002a) (w 0x4613784b50966 0x560f88c87052d 0x202c03085a70529 0x18e18a83110b8a))) (q (q (w 0x171438786a1052d 0x9d44de8089052a 0x4424e826f0246 0x100e3698c02852f) (w 0x37642e186110fe6 0xa5c37f87f10776 0x48c03181670936 0x125c24e826f0022)) (q (w 0x1fb460184e6852f 0x283436984c90a06 0x18543cb85a70f7a 0x1bfc0448ca91bb2) (w 0x12cc24b84950936 0xa2c0f944059252 0x10144de8bc300a6 0x9bc24b8063052e))))) (q (q (q (q (w 0x5413a849d0246 0xa5e2e984b30022 0x12d424a81bd004d 0x24a424d849d0962) (w 0x174c25980150e8e 0x2fb200ac2970022 0x127400a8a4b045e 0x5625884b5092a)) (q (w 0x1de41388ddf079d 0xbfc2bc82290cb6 0x292c16885cf17da 0x1d9437b81230ba6) (w 0x12d42598495189e 0x5424e80110962 0x246c20185ec837b 0x170c30b83bb0fe6))) (q (q (w 0x10146ec8b790fe2 0x1f843f587430dfe 0x14c5e181230936 0x8dc6704297893a) (w 0x270c503870b0af6 0xb4409185d30606 0xe243a043cf80a6 0x3dc0878161004e)) (q (w 0x2de40c181810e92 0xa5c1e7865510f6 0x12cc24d80531786 0x2de214bc49d0246) (w 0x48c43d8e030296 0x174c13882290c02 0x12d42588a4b052e 0x540de849d092a)))) (q (q (q (w 0x2fba0a5c26f0022 0x8a40a5865505fe 0x292c168829704e2 0x12542e98015037a) (w 0x48c13784b1096a 0xbe200ac49d0022 0x1ac0368a4b0582 0x3724018813d0152)) (q (w 0x126c0088015070a 0x127425884b5092a 0x1f843f589288023 0x1d443a38928802b) (w 0x15ec03189288153 0x12cc24b85d3190e 0x540d380a880c7 0x56091804d189e))) (q (q (w 0x126c26c85c317c5 0x5c0ba8df6809b 0x12c02689290026 0x4f624e826f0022) (w 0x201c6db891b1789 0x2246f180630c2e 0x15400c823915be 0x3400980170ff2)) (q (w 0x125c24a849b0ba6 0x127462780a902ce 0x24a40f8804c80ab 0x54137813d00aa) (w 0x338200ac49d0022 0x4400a832500a2 0x1b643ba4011893a 0x167c12b86d300a6)))))))) (q (q (q (q (q (q (q (w 0x1df421f8497092a 0x1c643b287690b46 0x126c3b580110346 0x5624e8b43093a) (w 0x1dac21f859b0825 0x1363b183970e32 0x132028c51f1325 0x545a186d317d6)) (q (w 0x68c25880510efa 0x1dac3b4857f0022 0x1ab424e8c4f0936 0x5624d802709b2) (w 0x13601384d90d59 0x167452840518936 0xf8c0718a3080ab 0xa2031ca870416))) (q (q (w 0xa646c540a98532 0xa45a0813d84f2 0x7c0d1814b9bba 0x13540318011093a) (w 0x14424d84951136 0x1e2a0b3c5cd004e 0x95c2e68a8700c6 0x14401384950936)) (q (w 0x10fc54d406382ce 0x19cc17f8c02837b 0x1fd20f8c65d087e 0x197400f81f105fe) (w 0x9be17f872083e3 0x174c36984cd1961 0x9c02a849b09b2 0x1440b388490962)))) (q (q (q (w 0x364c03b42978966 0x173c211854280ef 0xcda160c6a10486 0x37cc160805311ae) (w 0x7c32e826f03e2 0xb0402941f1927e 0xa5c0f8895718d6 0x59c4248063072e)) (q (w 0x9c00a805100aa 0x12c4259849b0ba6 0x46008849d0346 0x103200ac57f004d) (w 0x69c3f0405192ae 0x59e62585e480c7 0x48c0b380630e8d 0x7c61e585e480c7))) (q (q (w 0x152137ca2b0765 0xa5e008893b142a 0x2f7c37f8d9500a5 0xa5a160c0810f8a) (w 0xa5e0088ac10aa2 0xc962a68add0b3d 0xcde39482d70fc9 0x33821d9c05507e9)) (q (w 0xecc01343cb9276 0x52a1d9c0111276 0x68c01382c7052e 0x126c2da82e5003e) (w 0x13520a5c469093a 0xb1c6698a09029e 0x24ec24d859d1b32 0x52c22f80270022))))) (q (q (q (q (w 0x4424e83cb0766 0x30425c836e8297 0x48a027c3c7009e 0x169a060c1a303e2) (w 0x3c20a7c325062a 0x3c600f8299021e 0x1ec0148b410bd2 0x35406081f19686)) (q (w 0xf2c49d8027029e 0x126c0a5849d0022 0xa5e56f82c08183 0xf2c0a780c11bb9) (w 0x30624e8011004e 0xc9c18e855304dd 0x441e5893b0182 0xd4c1a240c1893a))) (q (q (w 0x267c11b84fe829f 0x111c3bc420b8416 0x1ec121821b18d6 0x324443d88931466) (w 0xbfc30f86550cb2 0x9be07b82d105c6 0x21ec43b8c6b0299 0x7b421b86728583)) (q (w 0x1e7416f89191be6 0x20943bc880d109e 0xbfc1808cfd10d2 0x80c10d82c10caa) (w 0x82c13782c903ea 0xa7c46080f7029e 0xc8424d849d0ba6 0x36417c41ed8702)))) (q (q (q (w 0x30ec0f088eb04ce 0x14c0e789b1026e 0x24fc1438cfd1a5e 0x174c17f83010842) (w 0x8ac06080270296 0x127400883cb044e 0x20446882f881b3 0x1dc4300824311d6)) (q (w 0x602133c227040a 0x9be0878dbb0742 0x99c10d82c10132 0x21ec43b814d03e2) (w 0xc840fa80d90caa 0x166418e81ed003e 0x127400883cb0ba2 0x30424d814b004e))) (q (q (w 0x7c1378c6a829b 0x33f421042678132 0x327c3ba426f85fe 0x99c3be877904d2) (w 0x195432c887b1126 0xa241c2426984de 0x90c2c4826d09a2 0x14c0f888cd038e)) (q (w 0x7b42e9814d04d2 0x3042e88599063a 0x9c24e80110796 0x7c20a6c49b0296) (w 0xa1e24d849d10aa 0x21ec133806703e1 0xa1c10d826f0caa 0xc8449d81ed029a)))))) (q (q (q (q (q (w 0xf2c06085d10b32 0x126c0a580270022 0x14340684067893a 0x2f459984cd045a) (w 0x69c70140bd8642 0x68405e80d19686 0x5360d181230096 0x1bbc45d83d315a5)) (q (w 0x1de45f5877503db 0x11fc02842878efa 0x22bc37786e308fa 0x1c143ab87530666) (w 0x3441438099034e 0xc842e9821b029a 0x12741e4849b1222 0xe3c4c081a480a3))) (q (q (w 0x10d402882890192 0x48c0258c4b098e 0x24ec03381a10346 0x12741e580270296) (w 0x166418e83270182 0x1fb2028c0110ba2 0x377405e8c0303da 0x12c62584c7086a)) (q (w 0x174c0d081a30246 0x126c3f1831d064e 0xa5c0c04067893a 0x229205ec7650f4e) (w 0x300c5ef8cf308fa 0x2304105821b01ee 0x174c14f814f04ae 0x12743b2849b0fc6)))) (q (q (q (w 0x11f4023414d8fca 0x2cbc60140478756 0x2f7c35f414f865e 0x53c02381a58102) (w 0x185c48d814d0f8a 0x1d0c0338ddd017a 0x1f943fa87f10b6e 0x166402887e30eca)) (q (w 0x24ec24d85d30ba2 0x441e580270296 0x14619080c1093a 0x3774033c0d103e1) (w 0x52c24d80510aa2 0xf6a028c49d004e 0x58c0bc868f066a 0x36ec16c81d3153e))) (q (q (w 0x1e4440c876d0f9a 0xf9402940d18ff6 0x1a0c068829f04ae 0xf243a585c70c3a) (w 0x15fc3b68839106a 0x28144ea40d18a56 0x57c0d081cf0582 0xb8c4cf81f50456)) (q (w 0x311470383f90272 0x3dc20d80e31466 0x2a1c266853900a6 0xa7c53c82571182) (w 0x1dd20b1c49b093a 0x1df43bc8cbd18a6 0x196c43d89bf04ce 0x38ba0bcc26f0caa))))) (q (q (q (q (w 0x26a43a041cf97d6 0x73c3be41d396f2 0x21ec43b81d30ef2 0xc0406c8cb6839f) (w 0x132404081cf0caa 0x215412182650d42 0x24ec2e9817900a6 0x34429582c70a92)) (q (w 0x1442aa8163003e 0x441e580c10b96 0x126c0a58027093a 0x57459d859281b3) (w 0x4dc603826d11d6 0xb1c2e982431362 0x69c3ab41378096 0x69c1d741798ef2))) (q (q (w 0x17ac2b641d39816 0x9fc09b805283db 0x5e40e981ed04ea 0x48c53785e5075a) (w 0x58c06c81a10346 0x15242e58555058e 0xf2c013814b1276 0x144060849d0022)) (q (w 0x18c3b4816681b3 0x352031c1a30246 0x19c013413791be 0x19e24e849b0296) (w 0x13c0a183e50e21 0x32941a98365046e 0x8f413489690a6e 0x1f45a682f900a6)))) (q (q (q (w 0x127424d80071c0e 0x195445080b68287 0xb4411b82ff009e 0x13c50240b7893a) (w 0x267c0fa822d1116 0x1f4058823d016e 0x14c09c861f0e7a 0x127424d82571182)) (q (w 0x1a8404081ce809f 0x9a417f80530caa 0x1274027801f127e 0x13e24d81430692) (w 0x90c350838509a1 0xb8c4e089868163 0x14c50282691786 0x34402781670162))) (q (q (w 0x2bc26484cd0b12 0x18c09b832d00ce 0x3642e88add0b32 0x52c49d849b0ba6) (w 0x127400883cb004e 0x227a027c0510182 0x19e1978c030a2e 0x59c39080ff0705)) (q (w 0x24f40338ba70dfe 0xcb46ee80bd0c2a 0x1f8c3f085d300c6 0x16dc24d80111276) (w 0x1d0c24e87650fca 0x53402387c480c7 0x174c05e86171236 0x1f943b2849b0fc6))))))) (q (q (q (q (q (q (w 0x1f12023c49d034a 0x61407b810f08f2 0xeb41d486811192 0x68c09184610bca) (w 0x53c0d280470342 0x1d0c03183230762 0x1f843fa87f10b6e 0x13c3f187650fca)) (q (w 0x12741e580c100a2 0x52c008893b0936 0x10fc38c4011804e 0x27f442240478efa) (w 0x6ec0df87370e2a 0x13e42b8817036e 0x146004802f1849 0x18e02a8d0507e9))) (q (q (w 0xcec5ee84d31689 0x19e2ae84cd005e 0x1c5c39581bf0e41 0x2c60db874c815f) (w 0x2de09983891ba5 0x8f443784c919b5 0x283412f825d1afe 0x7ec340867b0bde)) (q (w 0x352c4248290817b 0x94c1d487f1075a 0xccc0598255017a 0x157460040bd9bba) (w 0x2f605e86fe8183 0x1fd458185511581 0x7ec1dd86410a0a 0x1f0c3e287f110de)))) (q (q (q (w 0x1fac295808106ca 0x2401980c10fda 0x27c37f80a700a6 0xd4018843100ae) (w 0x352a068c49f1636 0x1f1206cc8d307fa 0x1f8c05e80ff9462 0x29c04f805301a2)) (q (w 0x3043f680310102 0x128205ec033006a 0x8fa068c0bd0022 0x177c2f0862f0006) (w 0x97415382250496 0x248c31e82bd0576 0x16dc0c286150c2e 0x1fa4295857f0102))) (q (q (w 0x2f43b2810f0f0e 0xd943e281fb0fc6 0xcc01a80c10fda 0x614153816c8007) (w 0x18fc49189570576 0x7ec12f818f0c76 0xd943e2810f0006 0x6c3ef857f0102)) (q (w 0x1f8c3f280bd0eca 0xcc01a80c10fda 0xe06886d500a6 0x346001802f0da9) (w 0x193c4ab85b70309 0x7ec4ec80fd0576 0x14c07f87210fca 0x1d943f6808101a2))))) (q (q (q (q (w 0x10c422a8359017a 0x304001802f0062 0x1f9207fc033006a 0x4de05e87650b6e) (w 0x379c31e8d4701b1 0x2040c08a750c2e 0x10d458d80bd0eca 0x1f9c01780310862)) (q (w 0x7ec001805701fe 0x3043f683650f8a 0x3440298033006a 0x2f407f8e15026e) (w 0x2f64758b4c8007 0xcb2068c02f004d 0x55a06ccb6717ba 0x1ec01340ff87e6))) (q (q (w 0x3fe1fc80fe80f7 0xb8421f8ae111ad 0x39c0718388826f 0x39e14f8a5d1a3e) (w 0x126c68285e70989 0x1dcc0d387508287 0x444fe414b8fd6 0x52c70a8747029b)) (q (w 0x320a034c0690346 0x14a20a7c4fb046e 0x6520b1c36d0472 0x151a0b3c3ad1562) (w 0x36c1af416d9b66 0x141463b40db8646 0x1cac45a884482f3 0x25c4410418f8f9e)))) (q (q (q (w 0x10e420941a58502 0xc446641cf8666 0xb7415d4031806e 0x7b621f82a483a7) (w 0x1da0f8c2e70595 0x41bc40779192 0x198433a8339004a 0x124c45b896100ba)) (q (w 0x12bc2568a830882 0x19744c489bf122a 0x61db86550cb6 0x2da012c57309dd) (w 0x15746a9405d97fa 0x4d40968788816f 0x1b2421e84c28417 0x7ec5738a2f0342))) (q (q (w 0x1cdc282871f127e 0x26fc21e421b8e42 0x16c40d086e10986 0x1392112c50515ce) (w 0x8ae37285ab0b32 0x312c38c81af0de5 0xc040d084c3055e 0x894168822b0cbe)) (q (w 0x1b54029827f0436 0x1c9450984350936 0x1cdc282844d0e5a 0x1cbc390805708aa) (w 0x1c9439687b88437 0x115422684530436 0xca42a7815a8437 0x86c39985571456)))))) (q (q (q (q (q (w 0x1c9450984550936 0x1b2a0adc44d0e5a 0x56e069815b0936 0x12fc62f83dd02d9) (w 0x1a3402b821b8936 0x9c0ad87250e5a 0x8ae2af80d2844b 0x8de24d86d501a5)) (q (w 0xcbc0458a4704a5 0x126c218872104fe 0x1c740ad82250e66 0x92e5d08717046e) (w 0x7345888b9f0e35 0x92e24d824b0de6 0x18ec17c89230315 0x1cbc0fd818b84ba))) (q (q (w 0x2d3c06942538e3e 0x4cc129826792b2 0x204037806d01ee 0x9fc24d819b0332) (w 0x1ccc39082370e3a 0x92c0b9800f044a 0x99c4b7872e84a7 0x1c8413f871f0e42)) (q (w 0xfb2137c1a104d3 0xeec13780cd0d02 0x204037818d00da 0x5cc007872104fe) (w 0x22c13440cd8342 0x63600782250e66 0xdc41dd808b12b9 0x1ccc390827f031a)))) (q (q (q (w 0x1ca20c6c717044a 0xeec045892106ea 0x91c39882250e66 0x3345f0818d047a) (w 0x132c37982530342 0x9fc125800702e6 0x1ccc0ad82370e3a 0xed2066c721044a)) (q (w 0x27e407b89c50b0a 0x1ccc392872d085a 0x33438c8721044a 0x18c49f849b097e) (w 0x7420c6c15b015a 0x6341ee82259896 0x130406687250e5a 0x56c056849b097e))) (q (q (w 0xa7c4e28224831b 0x334392872d031a 0x2b40ad84c1097e 0x119a066c0270936) (w 0x28d4238415b8422 0x9a0c6c54d062e 0x272c01340c18182 0xc5418880608423)) (q (w 0x20f40ca837e80c3 0x8963e787091082 0x20f44208505031d 0x1f620c7c8451772) (w 0x9a11bc7330206 0x30cc255424b84d6 0x200432642539486 0x22c16a42698576))))) (q (q (q (q (w 0x332135c7d90e22 0x41a137c39701fa 0x9a143ccd304c6 0xf4c26482978b2e) (w 0xabe00885d4854b 0x2aa2160c903004d 0xb7e35b82d58532 0x175202bc0571581)) (q (w 0xeec1bf43178a7a 0xc9e3658028863b 0x1e7c2a489810bd1 0x1fd443481af0776) (w 0x1bc13a807f0e2a 0xbe4139826d013a 0x27642b860d0efa 0x2e2c2c682650bd1))) (q (q (w 0xca6017800701ee 0x20a219ac94b0a25 0x6bc19a810f0652 0x18343be82f90532) (w 0x1c540fa87dd10ae 0x1c10e82271362 0x2763fa809d1466 0x2740d7c55f0bd1)) (q (w 0xca61028c8e813b 0x6be19481af04d9 0xeec1d384811071 0x262414e87150302) (w 0x323c32a8c4910f6 0x9d403f830110d2 0xbe43be8857035e 0x1fe3be87f50e0a)))) (q (q (q (w 0x189c07b893f13f5 0x29c4ff85d3033e 0x2a8a0d7c7dd0fea 0x323c4ff81af0ba6) (w 0x274475807f014e 0x205c51982f90532 0x276507827280ff 0x375a03fc07f004d)) (q (w 0x3c004802911d6 0x9ce5638026835f 0x532028c051004d 0x48c0d1814b0fc2) (w 0x69c034429d9c2a 0x1da40a64069853a 0x385409181a30296 0xbc250406980d2))) (q (q (w 0x1444356414b8022 0x89c52c41a7805e 0x36645b08062853b 0x40c4844329805e) (w 0xb44114827909fe 0xa1c28a82e9086a 0x16345a08c9700aa 0x7c14c85d30652)) (q (w 0xbe0178029053e 0xbe01784d50651 0x7a0a5c14b004d 0xcc41d3428781ce) (w 0xca64c28026853f 0x9a198c4070ef9 0x133401343358b22 0xd1647580268673))))))))) (q (q (q (q (q (q (q (q (w 0x9a1a4c58d004d 0xf7401343538b3a 0xd7e1f0802686b3 0x9a1b7c58b004d) (w 0x297401342a38546 0x2d605a802686f3 0x9a1bfcac1004d 0xec401343819462)) (q (w 0xe1659b80268707 0x9a1c7c89f004d 0xdec01343a195ea 0xec6599802686f7) (w 0x9a1d9c567004d 0x2d8401343b5965e 0x5a60b48026878f 0x9a1e4c983004d))) (q (q (w 0x334c01343cb994a 0xf6e2528026879f 0x9a1eecd1f004d 0x2d3c01343e19a8a) (w 0xff662d802687db 0x9a201ca57004d 0x29a4013440594c2 0x10365108026880f)) (q (w 0x9a20fc9c5004d 0x28bc01344239afa 0x10a66c08026884f 0x9a217ce3d004d) (w 0x93401341018202 0x10de5198026849b 0x9a21ecd99004d 0xb1c0134107820e)))) (q (q (q (w 0xe7e1cf8026858f 0x9a1c5c38b004d 0xef401343898712 0xd961b28026877b) (w 0x9a1fac3f5004d 0x1540134325864a 0xc6e18d802680ab 0x9a1b0c361004d)) (q (w 0x19c013425784ae 0x36606c802680cf 0x9a001c003004d 0x2f4013406380c6) (w 0x39e0738026817b 0x9a05bc0b7004d 0x15c013421b8436 0x69e0d3802680af))) (q (q (w 0x9a017c02f004d 0x34bc37f4027850e 0x110612788ce850f 0x10c2224c0110981) (w 0x127c2ea444d893e 0x10641b5803c889f 0x113a01ecb5508e6 0x2b4260422b8456)) (q (w 0x5441ff80f48833 0xa8c1af842d01d6 0x3ae24f812b173e 0x1c05282450c41) (w 0x252c0c240f58abe 0x6160e280ae82a3 0x2b3a122c3b70c0d 0x53437e43ff8642))))) (q (q (q (q (w 0x364c21d88b0889f 0x1d040db87c488a3 0x113c3e744538e3e 0x1f243e981bf0376) (w 0x6fe3a084530f8a 0x113e04d809f1299 0x1d6a1bac3750efd 0x9e2027c7f5009e)) (q (w 0xaac2f04453836e 0x116615b82bb019e 0x1c0098ba31729 0x2c60e280b088e3) (w 0x2bc0588c810fcd 0xe0018ddc8163 0x37720e2cbfd086d 0x1e24036806f07da))) (q (q (w 0x10a46ee44738006 0x3dc17c8b8b0fea 0xf9c0c5849f0a0a 0x1fb418e81fb0fc6) (w 0x21bc0e287c508e6 0x2ff404d806d0dfe 0x2fcc3d580030f12 0x369a001c0810aca)) (q (w 0x2c420e2ccfd04fe 0x309c3ca4473893e 0x552052c0a5014e 0x30c0eb4155814e) (w 0x11fe115805288f3 0x1072246c24f047d 0xcae19584e309ba 0x45619580150229)))) (q (q (q (w 0xcae0fd83331171 0x16c220ec0f711d9 0x6cc3f8448f928a 0xc8c1fb8a1c8927) (w 0x38e071841b07c6 0xcbc2128415003d 0xcb21f1c3d301ee 0x454494432d822a)) (q (w 0x106e08a845a87ef 0x2852212c1151425 0x454005445b822a 0x125608a861a8017) (w 0x198a24dc1150a41 0x4541d1449f822a 0x128e08a8b048747 0xed2252c1150bb1))) (q (q (w 0x45462543b5822a 0x12ce08a8b028963 0x15c225ac115194d 0x45466644b9822a) (w 0x12f608a87808977 0x112a263c1150be5 0x4540f9444b822a 0x133608a89da83e7)) (q (w 0x1832267c1150b75 0x45448e44d1822a 0x135e08a85da89a7 0x2cd20a6c1150299) (w 0x4541fa44d9822a 0x54e08a815287eb 0x86a06cc11501b1 0x4540d3421b822a)))))) (q (q (q (q (q (w 0x108e08a8422834f 0x74a08ac11508e1 0x256c33e41d38206 0xa7e14f83a888e3) (w 0x33421d4c5c50ff5 0x128226ec7f7021e 0x440bd84df81a2 0xea44a0880889c7)) (q (w 0x92a271c4e309e3 0x69c0b285a5053a 0x202419c855915d6 0x138c3b386190752) (w 0x1c020b2c3a91012 0x2241d68503088a 0x22f41d583a509ce 0x43c668868b1236))) (q (q (w 0x1fdc1868309060e 0x139a044c165100a 0x246c45e83a51ad2 0xc1c66881a78d16) (w 0x594402830d0612 0xc2418381a6853b 0xa0c26341a7861a 0x30443ff8439102a)) (q (w 0x1bec2734445860a 0x2041d5867b141a 0x103c1868309088a 0xc2e183830b034e) (w 0x1c0418181bb0e89 0x2ddc13a828d0fbe 0x197c50684e70a06 0xeb41d286810cf6)))) (q (q (q (w 0x3dc08187230616 0x1fdc0448767053a 0x20141868309060e 0x348a044c55702ca) (w 0x226044828d81a2 0xe941d68849192d 0x1ad448f830919b6 0xc1c18681fb09da)) (q (w 0x59440280890f5a 0x9d43168d4a853b 0x247c14e823d04b2 0x13b435b86b50bde) (w 0xc1c04487ad03f6 0x594402830d0612 0x1c8c25285bc8113 0x1f7c16c82d7102a))) (q (q (w 0x155c18285750a9e 0x71a12cc08905a2 0x13bc012828b192e 0x9612181650566) (w 0x13b415a828d19a1 0xeb41d2867b141a 0xc1c0d3802504b2 0x2014044830d0612)) (q (w 0x40c391402582ca 0x3443c787f719a2 0x1e3c5898cd0834f 0x1f7a0e3c4430392) (w 0x1c040e3872305ae 0x33cc040808b0ece 0x2a5c48f83090756 0x1eb40fd84ed0d6a))))) (q (q (q (q (w 0x5944028307061a 0x9670280250112 0x226186830713bd 0x1ad454b81a70ba9) (w 0x20120b2c7ad0112 0x596159816507c2 0xea440482b307c1 0x197c0348300834f)) (q (w 0x69c40280890d6e 0x20343ef827f02ca 0x1eb41d48809004a 0x1adc32f8e2682cb) (w 0x203418683071572 0x11b20d3c2d9004a 0x92c12887230452 0x16bc28184350282))) (q (q (w 0xa6419a85990b5a 0xacc15d82b701ee 0x248c44981a10672 0xae40a0872284a3) (w 0xcd41f1829902ba 0x16c42cc8435080a 0x224c491893d0b5a 0x58c0d083390566)) (q (w 0x304125814f0a06 0xbf432c825103ea 0xb64012880d04fe 0x20540d388050672) (w 0xca20a0c8090f5a 0x16642a4833505e6 0x9440685ad0ad6 0xcd20a7c339102a)))) (q (q (q (w 0x8f414c83290b96 0x92c0fa881b056e 0x224c4df814f0a06 0x196432d88a1125a) (w 0xce40a083030caa 0x205416c81a7100a 0x20343ef827f02ca 0x1eb41d48809004a)) (q (w 0x1d140db8ae48283 0x1d9c38081c70e46 0x97467980810116 0x197c2f7891f152e) (w 0x7ec04486b70d6a 0xc24183855d100a 0x20343d687df04fe 0x2267028141004a))) (q (q (w 0x1374668841d0ecd 0x1b5404441418112 0x1c020a7c0d101a6 0xe943ff83bb0282) (w 0xc1c48f8a9710e2 0x53c012880d0612 0x194c0b880bc8283 0x13743b380f5014e)) (q (w 0x2041d5867b127a 0xacc1828309119a 0x13b40fa814f0112 0xc1c18681410d6a) (w 0x1b2a0a0ce05100a 0x1364641414f81a2 0x158412183e105b6 0x9415981638672))))))) (q (q (q (q (q (q (w 0x960a08e050112 0x1ea044c28b04e1 0x943e380111282 0x19bc54988c08283) (w 0x175407384a1192e 0x1f1c03d855700f2 0x126a0a0c141004a 0x2b41a9806307aa)) (q (w 0x50406884f082cb 0xedc0c281fe8283 0x1f7c18483070ffe 0x69e3918141101a) (w 0x71e0128cc10f8d 0x39c0e381870591 0x38142e986cb00f2 0x71e0a080250f8e))) (q (q (w 0x7d43b380691a05 0xb2c16480f70266 0x157c3d6827f00f2 0x943e387df1c0a) (w 0x7fe0e38141101a 0x1f1c0ff82e509b1 0x1a407c41ff804a 0xb3c07b81330ece)) (q (w 0x157c3d681c703fe 0x1e418483071c0a 0x4640e3c0250f8e 0x9460e385d483ff) (w 0x69c250811f03e1 0x1fdc0e38079055e 0x94401287c703fe 0x108c07c87ac834f)))) (q (q (q (w 0x4cc32987670346 0xc1c0938135025a 0x3dc01287c70612 0x20141478d7481f3) (w 0x1fdc40a830d060e 0x4b419c807a825b 0x1f1c07b80f901ce 0x69c0a0880d004a)) (q (w 0xb2c11484d881f3 0x1f1c07c838100f2 0x12dc25d4025804a 0xde42ae8b9481f3) (w 0xc4c18780d500c2 0x1b2a096c315001a 0x81c04441418022 0x12dc00540898ac2))) (q (q (w 0x1ec18b80e6834f 0x82417841c789be 0x94609a82cf03ff 0x3e41e58079038e) (w 0x1e412841c78716 0xaba07cc0f90796 0x71c07c80e70a7a 0x12ea07cc07b0716)) (q (w 0x3e61c580f90a6e 0x71e0d582d71271 0x94612384b503c5 0x87212cc09f033d) (w 0x7ca10ec8cd0d42 0xb320f9c55f0d42 0x2b241238251058a 0x14e41c2832c851b))))) (q (q (q (q (w 0xf0c07c428f8aa2 0x10b41af81e281f3 0xc8420d8d0109ea 0x34418b831a853b) (w 0x7540d188da855f 0x392c159c779047a 0x14c07b81350262 0x34414e80670486)) (q (w 0x203c12382af03c6 0x1de407e82b2826b 0x203c068829d0e66 0x90c0298e4b0fb2) (w 0x296a159c24700ce 0x1c440ca863f0386 0x2104040809f04be 0x89c1f481d68387))) (q (q (w 0xf40ce821900fa 0x8f472582b30386 0x19c191824300a6 0x109421a829d0e66) (w 0x4d421984310966 0x203c12381e3067a 0xf619082af01a2 0x341c0ce807d08f1)) (q (w 0xf414680f906ca 0x23cc218842506d6 0xabc0f1833d026a 0x3441908067053a) (w 0xf64078243048e 0xbfc3ec82d10519 0x2de443d86551aba 0x14c3bc81d500d2)))) (q (q (q (w 0x1d5c3f8880f0486 0x27c4b4871080cf 0x4c40cc819f0342 0xbdc03380eb03c6) (w 0x90c0298247047a 0x15c43487f1101e 0xf414780d1106a 0x9445c3403d901e)) (q (w 0xb2c4bc84d50742 0x69c07382e508ce 0x1ff40688079049a 0x19c1f2876c80cf) (w 0x1e412b87e500a6 0x1dc3944067805e 0x128420984690d1e 0x5ec21a88190666))) (q (q (w 0x33dc02d840080ef 0x194455e89a9057a 0xf3a03ec0251192 0x92a075c22d0452) (w 0x9bc03b40f98a2a 0x1f3424e84690eda 0x4d62e98c4280ef 0x14c3e689c71751)) (q (w 0x1f343948103026a 0xf3c17282e90fca 0x206401780eb01f2 0xb7c20b417b81a2) (w 0x1ca41f984e90206 0x14c0888a99138e 0x1f3441880d11032 0x1dc2d982110992)))))) (q (q (q (q (q (w 0x34407c80671062 0x8cc0d4851f0a06 0x18c01780eb02f6 0x2454343857a80cf) (w 0xaec49a864f04ea 0x1f344e383370206 0x1ca421d87e50ba6 0x1dc17283ce80ef)) (q (w 0x20d428d80d11032 0x43203bc7b300ce 0x3442e983390a46 0x44403b40eb8a36) (w 0xba03bc0111056 0x19c41a807701d6 0x12bc68586a480ef 0x14b439483370876))) (q (q (w 0xeb400883931056 0x278414185770f9a 0x146c3f280770516 0x1ff42e98067106a) (w 0x112a033c0d11032 0x2e5c705899108c6 0x1de008882b0ffa 0x12c05f83950799)) (q (w 0x37bc70580a30512 0x20ac0d082e9195e 0x1db203bc0770022 0x2e5c0d5882b093a) (w 0x31a05fc7e50e52 0x382c144804b0146 0x1dc008882b1bde 0x1de03381a1017e)))) (q (q (q (w 0x1dc05f80110221 0x44058406780ce 0x9c405284a080ef 0x35c00885d30222) (w 0x8e4119815f02ba 0x684068895f0b7a 0xf3a052c07705d2 0xba42e980a31502)) (q (w 0x294234811109be 0x294234826100ee 0x47c1a7407780ee 0x2fe0c980bc814b) (w 0xd0c1428061043a 0x29437485bd08d6 0x34411382310466 0x29608883fd05d2))) (q (q (w 0x29c0c9827303c1 0x18430081a90486 0x44405283fd01ea 0x29410186ae814b) (w 0x137c01782e90222 0x98c1e740a58022 0xf1c21e40c7880e 0x192452640d781a2)) (q (w 0x1c8449b87c50f76 0x362c51c40eb8fce 0xbfc32a892d056e 0x1f3c59e84aa81f3) (w 0xbfc32e891501f2 0x301c00f837b01d6 0x19c2e982d105ca 0xb1c06c843500ee))))) (q (q (q (q (w 0x2940088c7106a6 0x28d429c832301a2 0xb0414c80d7005e 0x35ca033c05507e6) (w 0x140c0e287331b16 0x3ac6f487e681d7 0x10d403b8079003e 0x140c16082990a92)) (q (w 0x61c136837b079e 0x36408085d300ce 0x2940088c71151a 0x14e41a982c701a2) (w 0xfcc01780d7146a 0x9a2033c32300aa 0x216c72587d9046e 0xf4c14c82c081d7))) (q (q (w 0x250c49684110572 0x40c6bf872e81f3 0x21dc068801f01f2 0x4346b687ce821b) (w 0x235c32a865b137e 0x12ba086c3b30a92 0x1f1407c869b1bce 0x3ac08687e7126e)) (q (w 0x3ae068801f0992 0xb94075813500a5 0x11bc1b483cf05a2 0xbc54680d900ce) (w 0x10d463882c701ae 0x1dc068805506a6 0x912033c011014a 0x135203bc31908fa)))) (q (q (q (w 0x39c03c84030cde 0x2ada052c3a101a2 0x35e0128489090e 0x13205fc0a7017d) (w 0x3ae06885d304ca 0xce41258d290669 0xaec14c81f50052 0x3e649188930572)) (q (w 0x25fc19680d91769 0xce418d40d981a2 0x144426c410d81a6 0xd041c783b50182) (w 0x1d402b810d03c6 0xc842a8838d0762 0x3444bf838501b2 0x1d6069855d0672))) (q (q (w 0x3664d4808103e5 0x17c40c382e110d1 0x1fc40d580b502c2 0x1de416280f70586) (w 0x43609387330266 0x2d416881610be1 0x6ac16280f708ce 0x1ccc3f881330ef2)) (q (w 0x1b2c08640b5824e 0x2a05ac0d1016a 0xe04511810d8412 0x2d40a78079041e) (w 0x1b5410f40b580f6 0x203c0f0831b0672 0x87a093c0b501a2 0x1ac03983ed043a)))))))) (q (q (q (q (q (w 0x2d4093824705f2 0x190c0488004824f 0xaac13b829b1986 0x23c415d8459019e) (w 0x35745338655125a 0x6840c388690842 0x674110822900a6 0x1fc40ba84d90456)) (q (w 0x1e7403a803d05f2 0x7d405a87d9109e 0xcc00d8009000e 0xdc01d8431086a) (w 0x5401280d1024e 0x77c6ae83508037 0x8fc319866d0d4e 0x97412f827b04ee))) (q (q (w 0x21ec506863d0caa 0xce5bc86150c2e 0x216c01dce4b03aa 0x1a446683ed00a6) (w 0xbe403580730eae 0x16433787790fe2 0xd7c3628835007a 0x1ce29580b50fb2)) (q (w 0x1a4466803b00a5 0xbe43f8806b0eae 0x19bc1238779106a 0x14ac05a87d900b2) (w 0x71c3f8403b90b6 0x2d3439980531c96 0x4ac06f811b0ef2 0xec362805101ee)))) (q (q (q (w 0x5403982970672 0xee00d80b50fb2 0x302028c03d05f1 0x381c01d40738682) (w 0x21a456688408123 0x37e40784b3084a 0xffc2d785990929 0xc842a8837f10d2)) (q (w 0xbfc32c889301be 0x203c39982d7036e 0x370206fc4350eae 0x5143888a05003a) (w 0x244c568845d1082 0x3cc06f813f0092 0x14c3ab84330016 0x2441158131089a))) (q (q (w 0x2d43ec80d1109e 0x2b4028803b0012 0x7601287f1083e 0xf4c1b881130905) (w 0x77c14b85450d56 0x109c27685070992 0x195432c869310ee 0x6743ab81a11aba)) (q (w 0x14ac3ec80d1109e 0x14c725816110b6 0xec03980b5119a 0x21a40ba80250036) (w 0xd4196855106fe 0x74197833d0072 0x20d4056841f0fe2 0xec0048007101e))))) (q (q (q (q (w 0x45200dc03d00a2 0xca419c8551070a 0xca00ec55d02c6 0x17143f8875700d2) (w 0x1f640ea80338ef2 0xa8c40781e500b2 0xd605a8e4b10b6 0x1ccc16b81b713f5)) (q (w 0x2d43ec80f70242 0x6840d888688073 0xe45c5898d0852 0x392c01a87570fe2) (w 0x7408c855f00a6 0x34441a880f03ca 0xa6401e80b50fb2 0x546fe801b0546))) (q (q (w 0x5f40d08986803b 0x9640cc87f1140a 0x14c725805305ea 0x344407822b1c22) (w 0x546fe801b016a 0x27201ac01d000e 0x157c61883491636 0x11742104007800e)) (q (w 0xcbc4918431056e 0x287c39980f70c2a 0xddc15f815116f2 0x1fc43ab8df300d2) (w 0x1de472581d50066 0x1f6441a885b006a 0x1c0298299016a 0x5401e801b003a)))) (q (q (q (w 0x1ca003c0d11bfa 0x1c00dc075006e 0x12a2003cdfd003a 0x12b200ec84101d2) (w 0x68442088d9032a 0xce4b18a491a82 0x65405e8c2310c1 0x6640cf81cb0102)) (q (w 0x3c00b80091ac6 0xd64c48117106a 0x246a080ab17ed 0xcc34d8035001e) (w 0x36b2019c0091b5a 0x2f46fe40358012 0xd400780170012 0x74a007c0330f1e))) (w 0xef42ea403383f6 0x135c24b84c2806b 0x378022 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,436942665992095992667242488635774046830621),(1,716152614698229824),(2,14794586003383372562438),(3,16107888752),(5,1376391),(7,1080951332012187760),(8,1843423),(10,115),(12,657604719695413264),(13,129208120172679),(14,106394327572166722435547228),(15,14362787926),(16,68623707732133950399835851584589807650),(17,15704932439),(18,67),(19,15168356438),(20,1917106),(22,126455515504777),(23,16712024287),(24,129204361552007),(25,93696215596118192817561625),(26,14899667091),(27,1013428127618580640),(35,9150296712869919252510),(38,1753256),(39,136354340995105),(41,1425454),(42,16711876777),(43,16712040663),(46,968374535870005312),(48,15772180655),(49,2040024),(51,16711934121),(52,1294369),(56,74962256289212361784475745),(59,279805582297429245078545154080),(60,1499315),(61,1917111),(62,8782565635006296249892509514383366),(63,9150620984692910014584),(67,4169432579004432777248),(68,1085494515534733454),(71,15705317591),(75,36574175471427285001044000),(80,128658295873575),(82,1035950522191241375),(84,1916979),(86,1810647),(87,123155503128600),(88,15033630753),(91,1058472920387731590),(93,299615645461810701747874029590),(94,8670843509188802461830),(95,71032620024010884122796170),(96,129208120033446),(98,5571209475026080645152),(99,75264266356161138820194456),(102,123709487775768),(104,1827031),(105,1917143),(106,1917123),(107,289712427268423716297037643828),(108,86446866860338396717645855),(109,7416487435124169973910),(110,9150404799260976144438),(112,31133418919791600020480025),(113,9187559539076125843607),(114,123155906756641),(115,15168356535),(117,129207784693935),(119,1117015863494377505),(120,529893349543414572965024759839),(122,8671005642625087955083),(124,15533198908101577072662),(125,1288125153087315990),(127,7859263322892843270280),(128,1121528264047075497),(131,16711958738),(132,1035914782559297551),(134,12282290311),(136,123160269013145),(140,1949911),(145,10604380193),(148,15704268833),(150,1892547),(155,299615645498780756036223762457),(157,8633792384058772242566),(158,70728765066429171218440224),(160,15772475617),(161,75263934278739563174346897),(165,1826974),(166,123708078497937),(167,15772475607),(169,132507124981986),(170,8781690606818346393735),(173,127005942538415),(177,1080993118688821423),(178,136905372655810),(179,9187559533578634264657),(180,16711958711),(181,36574175471417937675730958),(182,8486502191785355919569),(183,222849155601896803509655912454),(187,4169256920474808737814),(188,36574175471421784489861134),(194,1008889885924794401),(197,420946159030442503420166455310),(198,9150670557277314531480),(199,5030631862445970836595770831593519),(200,788216805939486750),(202,131956428898385),(203,157784281120800),(209,10604445729),(210,279803768724034196522601160718),(211,16711606407),(215,15705063571),(220,31131906138136776894832665),(222,36573806464460724954718233),(223,12214255649),(226,4169450606597081784352),(231,12618117938603604238358),(234,1080950779504091151),(239,194621209395299),(241,873792345753075846),(243,124804368777350),(244,16040943662),(246,12618117929805699014681),(247,873791246241448070),(248,1121496924475826326),(249,15772016782),(254,36572404367797585294180384),(255,9150418327107523510407),(256,1053929734382108806),(261,968374535333167168),(264,136904970092726),(265,1121530462734835865),(266,8302003207705168330897),(267,53801368229771473083162638),(269,72846267147486191104483522),(273,1013428124329910414),(274,594280740356571452454466150447),(277,14429839519),(287,1342130966025822218),(288,103371643899063401802555474),(292,34155733405747540530479118),(296,71031550067823011547111570),(297,12987156408366782939168),(304,15033565217),(307,69823399092523721643212946),(309,4868347812305910135883642096189487),(316,15704719384),(322,59848285179034902077702279),(323,1116992772810154000),(329,279794095952431733781381193750),(331,15168323762),(333,1378164161628233746),(335,6774572423133787505701352387002382),(336,123155906248737),(338,11946188883),(342,54103894832584708849975328),(351,2398324455051618361358),(352,16711827634),(362,1950157048633409558),(381,12618009843414642122777),(397,15168364691),(398,4169428079252425007121),(399,8486502173637977514081),(402,8892389113149185867945),(403,15503966386),(405,299615645461891783583664103471),(406,116561924391106),(408,9150296712870456139806),(412,15772475619),(415,1117015867252736089),(417,126458200129735),(418,106664641511558),(419,9150296712868308394014),(421,15973752991),(425,2040053),(428,14430150867),(429,29319698112917294823981078),(430,74961333740315296645193758),(432,1035929081647317142),(433,2398328957002045448214),(435,1950084479322415126),(439,16443400371),(442,34156139382768388725407758),(444,15168323767),(446,36574175471421786637598734),(447,16712040668),(448,12282282134),(449,131957100650709),(450,15168364757),(451,32947139713123221101887532),(452,12282183830),(454,1071985919098724522),(459,963870386419859479),(462,111230326070596808080883760),(463,136905372737757),(465,72846082666534654858248352),(471,1116992773749678110),(478,16040517779),(479,9150670557277851328681),(481,1035946124077547667),(482,931005871429744064899861381174),(484,16711958706),(485,12349530247),(487,16712007864),(490,134156593627341),(491,299616552525263421529146122272),(492,164713781428663573040849659881202540625954),(493,134156123488403),(494,124259176693906),(496,136904970133686),(498,6567549832735775522847),(499,8855085730905826123814),(503,31133049948863736691679246),(506,2039976),(507,123709890822338),(509,8265136759850902552728),(517,931005871798895180185370263648),(518,1035928531287326854),(524,1013431976446320800),(527,14430150834),(528,1117024661197946937),(530,1013429227600052418),(531,127243907094936548807204902),(533,999917878962053270),(535,8633950020491627544710),(539,12282314906),(544,91277921235013572783104045),(545,968361341327909006),(547,931005871429635980159749652510),(548,123709823844512),(551,6715330995445109481526),(552,29319661219437393809235993),(553,1053925880050753565),(557,1121520016837673154),(563,12349530278),(568,6288161063098064325695458599387167),(569,968361891486376071),(575,14429708334),(582,1342132619454013450),(583,1544801199621603384),(585,1080925489729904671),(586,1099008066551611586),(588,4665484102188652763256395961466894),(589,1121515618656944322),(591,8892344074404871291040),(593,9187491980683265982624),(594,1121515617918664857),(595,1121530463137374361),(600,1013426478418247825),(604,132506923557072),(606,1071958427885158542),(613,1013397337668722827),(614,1013428676434583697),(615,8302025741648572702865),(616,130853629059211),(617,8892344075504450027680),(618,15705358563),(621,206716307021912),(623,15034212510),(624,614090803521236657890551857184),(626,134156191015117),(645,8356949515742184425547805761994777),(658,1080992019110232232),(663,2398324453952106733582),(669,13208337187767973240879),(702,12986944724889504055321),(705,8302003194510558371873),(717,103669853657478479409840153),(732,10603995169),(747,8486326530506415587471),(750,14647012050793696149510),(753,14942159955973048975366),(756,16644915320),(759,3547439),(763,3285257),(764,4169401060404110942239),(765,3481873),(767,15705358438),(770,3449113),(771,3579064711052293357600),(772,3547417),(773,19647110820272602343530518),(785,107295856132375647535620130),(786,8191142586633432547467),(787,8191142586083341181063),(792,2292130182306663800595177550299156),(798,3481903),(805,15704653840),(808,3547447),(818,3219821),(821,557140121031123836629127708808),(823,129204562944139),(828,12322934004627232448586),(830,11437373169657520209951),(836,26599578080272879938953242),(840,9150666047630171045977),(848,129204361699470),(852,716157561896443937),(860,1035908187906162790),(862,1035914782559707169),(863,129203958825006),(866,1080944184179867760),(869,15772475614),(871,34155733468816078933450784),(874,15772401839),(878,1945606172422307854),(883,16040878255),(927,12618009843415447429145),(944,70729318567867413383168134),(962,549700389471175567732370358326),(964,80273610948672),(970,1008886590141939808),(973,238048629882912),(975,4169450593402942259232),(977,8892344075503443116185),(983,74961887318280646809100352),(984,1080965627676663920),(987,1116980129165262968),(997,129204562903086),(1037,11142342363015744405542),(1053,123155504037921),(1078,1639370194860736556),(1079,131951059410991),(1084,2941249),(1085,3383583),(1088,14832279698),(1090,9150621011627119288416),(1091,9150621011629736509529),(1092,69518842983037269615321177),(1095,2941215),(1096,19647110820264355939172366),(1097,3449209),(1104,3383599),(1110,12986944725439260139551),(1113,34155733468806181718056982),(1120,100617260703894),(1124,3547423),(1127,11142297321521979711530),(1131,11806425149669892284448),(1137,123155906691105),(1139,12987471686730588627024),(1140,1020099166546597742856454406176),(1145,999917328803635350),(1146,15034196169),(1147,1058472916629209118),(1155,2398292919958622093326),(1158,1085494517078286505),(1160,14362001441),(1162,3514721),(1164,1080990361923018823),(1165,3481935),(1169,3449143),(1174,3383607),(1176,1445722008624758840),(1178,19647073926779507122053142),(1179,819738700904136727),(1180,16926990828142991851642902),(1182,3449175),(1183,136351656902713),(1184,16175161566),(1185,3383639),(1187,10588822942266880737311),(1193,9150593984536427307062),(1194,29319845722928921377816598),(1197,1117015865104793657),(1201,999887088878035091),(1209,11843318655411846119453),(1210,194068164771872),(1214,999895335215218827),(1220,3383631),(1221,12359863518272464486432),(1223,136905372188702),(1226,68010268662564701021798464),(1230,26599578080260235488075790),(1233,130857387450534),(1235,19647110820264355939139598),(1236,10551929453568162258958),(1241,14508844000472858901004302),(1243,74962293218737005958398120),(1247,3481969),(1249,11806208971939372072977),(1251,1035927975893524519),(1263,13208332681418425950255),(1265,1071985919098314891),(1266,34155991687204313848209440),(1268,96718529974000387191210001),(1270,106394622792095407274688544),(1272,614090803558139192279955792038),(1277,2398328961401299927062),(1286,3449191),(1291,36573585126071831024295968),(1292,13872496542762007986201),(1293,299615645646426766220475121711),(1298,86447346507248549730648155),(1302,8191075032088930558091),(1307,11142914363602015477798),(1312,3579082729848245190688),(1314,1121514516997619865),(1316,123705729687699),(1321,19647110851799450076315670),(1324,1085494517749383337),(1325,1932097572362125344),(1329,16926990841650492131688462),(1333,29319698144468883111936022),(1334,29319661219450040407744537),(1338,29319698112917294823981070),(1341,1657386792527863856),(1342,1585329197751697440),(1343,106397794988027802357596174),(1349,26296202859679909463449626),(1353,1022417731398590602),(1366,34154552733070276901994527),(1369,8486331036855090684078),(1374,10551929453568162258970),(1384,999886538719502471),(1386,12987052816778589241376),(1393,34154552733070276230897686),(1395,299615645461891771489036132384),(1396,4888650045273050160963861810184224),(1397,16175128798),(1399,1657386792527601681),(1406,34155991687204313848086545),(1413,911191879182738430190909456473),(1415,188570606698528),(1419,1099010266179010764),(1420,34155991687204313848217632),(1423,4169450602748791087136),(1425,34155733468821026131673119),(1426,972895731106177177),(1436,299615645461891771488432029721),(1440,15704965174),(1441,15704768542),(1443,26296534905579585849786399),(1444,1116992773347090489),(1452,544988887400325145),(1454,1080950778497736734),(1461,119311374639250),(1468,10551947455322220896270),(1473,4827785482278861670450123736801302),(1476,873796744135131270),(1482,71939609680754869359984774),(1486,11142297321521979711502),(1487,118208238706835),(1488,968361341193633816),(1499,963870386017198219),(1500,8486511180284925698087),(1501,74960558977053760920043654),(1505,86871082655759),(1507,1657386792259026961),(1510,7932924198398517723281),(1511,12617969311018801094687),(1515,1116971880478531599),(1519,86865713946639),(1522,8191142586633432514695),(1523,8191142586633432539271),(1525,1035914781552861214),(1534,87421577379904),(1535,1085491220019667089),(1537,126458199072832),(1543,1008893738108371040),(1544,1013397337601654926),(1560,129207784300682),(1561,79171347521552),(1563,16175194339),(1564,31133418919791602235080726),(1566,12322888965331752443921),(1578,1080995317913796655),(1586,15503966383),(1587,1080963972637270070),(1589,1288055334098952214),(1592,1008925627905581208),(1602,13208413754460270682150),(1606,34154552733070276633559054),(1611,1859752),(1614,9150548930945954291766),(1615,13872496542763753201720),(1632,136904432885943),(1634,11275534360),(1639,15705309280),(1647,1008886590141939805),(1655,9150620988537844391975),(1656,34155733486820580227538966),(1661,1008893184392421391),(1662,1441214007527989280),(1665,1771099121151472033814),(1674,117661771554950),(1678,1657386792259166225),(1681,16175055023),(1692,36574175471427282584993817),(1696,999886538719518865),(1700,122406174417886809864421391),(1706,83572547919905),(1707,1585388572453380128),(1709,1360122824748253201),(1710,1441218405574565920),(1723,15771983918),(1724,34456821063449881121734662),(1727,13208332681419566800943),(1730,12987052816778924843040),(1734,279800745413397015364444094489),(1736,819741997224288271),(1744,5030631864864080928423537819074694),(1750,1080951332146298992),(1758,4169401058205087686688),(1760,96723215973965195295186976),(1762,1013397337601589383),(1774,1916992),(1779,131947905556544),(1782,79169132552207),(1786,34155733486830477442932768),(1790,16108044400),(1793,1916956),(1799,8486322008206566809616),(1802,15033679905),(1806,5571209470627497115679),(1808,648567828726947869),(1825,10551785333982039891993),(1829,8855473083357954695207),(1830,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16bc25582ab01ad 0x21ec1a688930d36 0x1a241ad8a8b0c2a 0x10840d9810f157a) (w 0x21a43ec884f0fe2 0xee01283d88073 0x1201ec0250bb9 0x942f14005804a)) (q (w 0x1660128d4880a3 0x5ba039c025070d 0x946bc4075804a 0x8601280208123) (w 0x1062000c0250001 0x44251402588ae 0x2d600884d2813b 0x114206fc6a90b71))) (q (q (w 0x10ec07040e9835a 0x3ce249877881c3 0xa5a030c06101a9 0x78c18981e705e6) (w 0xccc21d899c8227 0x44e00b8112822b 0x1e5208bc9310605 0x3445cf8c0f145a)) (q (w 0x6d43ab411b88e6 0x2b424f41278e22 0x344012412b8026 0x4d64e38a36804b) (w 0x51606884570cd5 0xac0a2809f04c1 0x68406881310332 0x5160a780d28057)))) (q (q (q (w 0x684068802b0339 0xc093402b8262 0x2b4066849f0b06 0x344239819d1076) (w 0x4c400680090342 0x6d43a1402b8056 0x20f2093cd550dfe 0xac09141318d7a)) (q (w 0x48c02281a28247 0xac0d140458056 0x55c44084c08247 0x344091812508ae) (w 0x385402280090342 0x115c21540098056 0x1c0c0e080cd1742 0xae06880130fc2))) (q (q (w 0x5640258bcd05d9 0x2c941fc80ff07be 0x10ac0d081430962 0x131409080d108ae) (w 0x1160d080d108ae 0x332025c13f0345 0x68470a804b004a 0x62c1338e0e8097)) (q (w 0x2041158053173e 0x4cc0df80f70336 0x12c0d080d10332 0xc3f840ff8382) (w 0x48406680ff0007 0x664437806f00da 0x3440b984cb0336 0x8ac02981a1173e))))) (q (q (q (q (w 0x88c662406d8096 0x6405581ef0382 0x2e7c3c4822b0056 0x6600481a10096) (w 0x642c180450095 0x2e7c004806d0f12 0x2ffa015c04b0342 0xac0258019015a)) (q (w 0x660d0802b0256 0x48408d80df0331 0x68406880b104c2 0x2600c804b0012) (w 0x18a00cc55106fd 0xae068833f086a 0x35fc15e82990549 0x44015404583f6))) (q (q (w 0xec23b86068057 0x2304178403b875a 0x19bc19c8a93014a 0x39c03c807b0097) (w 0x1e4025406d81a2 0x137a025c0d101ce 0x3e434e406d80da 0x29619c8b8280df)) (q (w 0x292055c33902a5 0xd5406b40a58ba6 0x12ac26d8a190562 0x1a6c36d81470292) (w 0x29ac34789430c12 0x21a206bc10305f6 0x3ac0a980530d9e 0x12e443440ff8ba6)))) (q (q (q (w 0xccc5368077075a 0x1f7407f833910be 0x3fe068801f1072 0x54c02986cf0fb1) (w 0x142a091c5d301d6 0xec5744125875a 0xccc69c87d90a9a 0x48c26483390faa)) (q (w 0x7c2e987830fa2 0x11d45ac403b81a2 0x7c01d859b0e7e 0x20c201dc02b01a2) (w 0xbec0e7832f014a 0xec3e681030b36 0x7c00a802b01fe 0xee0368b4901a2))) (q (q (w 0xa4081829913f5 0x2d24068801f1682 0x300a01dc03b00da 0xb7406b832f014a) (w 0x34400f87c50206 0xec3fa80150fca 0x377206bc02b00da 0x20f201dc0d70076)) (q (w 0x7b419780a50666 0x40c16e8ccf0b36 0xac01d88450f9e 0x344036801f002a) (w 0x1b60f980528077 0xea052c0d901f5 0x52a01dc0110162 0x58c029404b8096)))))) (q (q (q (q (q (w 0xce40a987330d9e 0x2bc395802b0ba6 0xec0a58721093a 0x296a06bc04b127e) (w 0x3574574865d075a 0xccc03b87330a9a 0xac2e980d70e5e 0x1cac06887270e6e)) (q (w 0x1ca4390849d015e 0x24fc01d871f0296 0xae01d82790096 0x19c01dc0d10099) (w 0xf84017402b8056 0x12e173815a805f 0x243452c80a71a29 0x34401d80890516))) (q (q (w 0x19e26f802b0222 0xa41a282f302a9 0x81c4d189f10672 0x174c03384d10076) (w 0x137c015811101a2 0x19c025802e80cf 0x1a82017c02b0222 0x12e18a84d5017e)) (q (w 0x174c268806103dd 0x137c01581110076 0x3ac00b81ae80cf 0xec2e984d10096) (w 0xac088802f09be 0xa1406d834280ef 0x29c1028049097a 0x1dc1ee8067023a)))) (q (q (q (w 0x137c268803b0096 0xac08880d10ba6 0x251c4d4402b805e 0x46008802a805f) (w 0x1b52015c5590155 0x44575403b8022 0x12e00889408093 0x1b2a033cc330e11)) (q (w 0x7b439040778022 0x448a8ad48113 0x14a000c3b70cba 0x442ea403b8076) (w 0x2be0088c648157 0x1e7205fc10b0305 0x54a068c1d91036 0x2c2c2d840d78aae))) (q (q (w 0x196c44989bf193e 0x4428282ff0cb2 0x36e1df832481b3 0x19e2075c69b1b09) (w 0x53438640fb9236 0x2fa07fc83d0e5e 0x126c0314095812a 0x4a441f40bf8032)) (q (w 0x4460088d228217 0xaf415d82a70121 0x16e02d81fb0126 0x2324328817f0306) (w 0x1a3c32880328123 0x22c1408b9c8067 0x24e3ab86f50ea6 0x12fa091c0110861))))) (q (q (q (q (w 0x4447941298022 0x50e008819c8257 0x6620a5c011033d 0x440cd41518022) (w 0x556008896282a7 0x1e120abc0111329 0x441d141598022 0x5760088be682b7)) (q (w 0x1e8a0afc01115a1 0x4418f41638022 0x1c6008807082df 0x35020bac0110c49) (w 0x444be417b8022 0x5fe00887ae82fb 0x5b20c3c0110c4d 0x44193416d8022))) (q (q (w 0x13e008804e8317 0x2f9201ac0110069 0x79c6d040118022 0x66610180528327) (w 0xa42053c0a700a5 0x28c029419b84aa 0x67612a82948147 0x2e520cfc6e700a5)) (q (w 0x57402941a984aa 0x6ae618805282bb 0xf6a057c0af00a5 0x95420641ad84aa) (w 0x6ce12a8ab28363 0x1d820bac17500a5 0x5f402941b584aa 0xb612a802c82fb)))) (q (q (q (w 0x10ba088c11100a5 0x9542eb41c184aa 0x71e12a83c28387 0x14a0c3c18700a5) (w 0x9541b041918322 0x2f605e805283a7 0x14a018c03100a5 0x3d4029407f80fe)) (q (w 0x46008805281eb 0x44a029c06100a5 0x2442030c00d0026 0x109c32c41138012) (w 0x65457e870883af 0x226601808883b3 0xccc0f6843f091d 0x2fe05680be83c3))) (q (q (w 0x1d2a0f1c1cb02b9 0x7245db41e59c42 0xc44030854483df 0xf042124061862a) (w 0xde0e684cd006e 0xdfa051c0a304c1 0x19742a489151aae 0x1de40f9ccfd163e)) (q (w 0x1d52101c7650ede 0x1d5a102c70f0376 0x55a103c733036e 0x72c05a816308c2) (w 0x7920abc7e10aca 0x2dac03141e58b8a 0x83e14c83c88413 0x12c2103c2070fe1))))))) (q (q (q (q (q (q (w 0x276266809d08be 0x49e6aa81270e41 0x41a10cc0ad0251 0x664233421d8412) (w 0x43c61c419985ca 0x17fc1db80270872 0x2d045a185e901a6 0x87e6bb84d51bfa)) (q (w 0x87c08585c50541 0x42e6bb8ccf1aee 0x34c16c8b47004d 0x13545a08ddd1686) (w 0xbe414c807f0076 0x1fe0858e15004f 0x42e0f489e30355 0x60404086bf192d))) (q (q (w 0xb64545801e843f 0x2d045a180d30532 0xec2f480291bba 0x88e03f822182c2) (w 0x2554345847701f5 0xccc0c8810f039e 0x3cc4718439076e 0x44c07781310542)) (q (w 0x1f9a077c223037e 0x42c10f895b032e 0x1dbc70a8ccf02c2 0x87203fc07f01de) (w 0x1354077c0d3035e 0x44403f803b01e7 0x3ee01d807a80ff 0x29c036407f80fe)))) (q (q (q (w 0x7b2036c0f5017a 0x3140be40bd8b36 0x31614c8187068a 0x239a07aca171bb9) (w 0xee43c880210d36 0x3d4619848b0922 0x804701815f02ba 0x2f413c80c502e6)) (q (w 0x17a416c83330872 0xa46ee8b410bfe 0xec00a847f003e 0x8601d8ccf00fe) (w 0x57406fc0df181d 0x68405180b102a6 0x8607d807f0042 0x1fc010806d01e5))) (q (q (w 0xec26a821c80db 0x11fc010806d02e2 0x11fc026406d80fe 0x1fc010806d0332) (w 0x13625880c28043 0xa2036c43f1339 0x1f203fcd7705e6 0x9a03ec10f012a)) (q (w 0x9e034822100fe 0x3ba03fc2390a49 0x9c05581e9033e 0x3140f08278804f) (w 0x37f45a082d90a0a 0x17a40148ddd0bfe 0xec013847f003e 0x57409d40958222))))) (q (q (q (q (w 0x5c40b980210396 0x78c13c40a3804e 0x2d0416c850503c2 0x37742ff82011bfa) (w 0x11fc00f80210bd2 0x9c04a81730076 0x22604487f48043 0xa2010c1110041)) (q (w 0x54c0538b890f96 0x684013817502a2 0xc400840958042 0x28c008c1ab03ce) (w 0x68404a817302e2 0x380a018c0270042 0xc46ee80a388a6 0x2540b981710022))) (q (q (w 0x3bc01380210342 0xec03d803b09aa 0x861ae876a8023 0x1f3a008c0af0021) (w 0xb64017402788e2 0xee51288388063 0x9fc12d88cf0211 0x3fc2468aee812b)) (q (w 0x211c02880010c6a 0x41402f8075137e 0x224432d81fb03f2 0xb6446b8c8d134e) (w 0x4413f852f03b6 0x11602284148003 0x1460ed80d10f0d 0x8fa02fcde715a9)))) (q (q (q (w 0x5fc3f340758c6a 0x2be1738466814f 0x440a9809b0369 0x26c5db814a818b) (w 0x4406281b50392 0x379c21d8a6a81a3 0x1f9c6018721126e 0x7bc0a940ef8812)) (q (w 0x11207dc09b0296 0xc743f840ff8666 0x4263e287ed0dfe 0xdfc03188f507f5) (w 0x84405f80ab0a6a 0x1f3c070871e8217 0x6c2088ca630932 0xd405f81a70272))) (q (q (w 0x325a01ac01100ee 0x4e6108813180aa 0x116a09dc0350215 0x4e409d814b89ca) (w 0x6a201ac353006a 0x442ae83390676 0x71453d88848277 0x222408b415d84fe)) (q (w 0x17442cc840b07ae 0x2b401d815d0a92 0x224c32a887b04fe 0x235c32d89bf0cb2) (w 0x24fc003814f09c2 0xee00880e5006a 0x232403e8d910305 0x7d419784130d1e)))))) (q (q (q (q (q (w 0xce447b80b70352 0x7c00a80110aba 0x1f64725802e80fb 0x63c367877903aa) (w 0x2de072893f09c2 0xcbc20983670d1d 0x1f4005820d0182 0xe5c19f80b711ee)) (q (w 0x54008803b003e 0x46201dc0e5006a 0x3843f6407d8aae 0x2de3b287e70e42) (w 0x2fac3be859b05f5 0x30638c876f0ec6 0xe5c01580b706c6 0x39401d807d003e))) (q (q (w 0xd449f80150022 0x1f140dc87ec8057 0x390c223403b8eca 0x10941e284e50b32) (w 0x195443d8141086a 0x2446b86591126 0x12c40e8407d8022 0x11240b68359016f)) (q (w 0xec056807d0252 0xac0a08009019a 0x1f60088035127e 0x33606d8c9701ad) (w 0xac01a807d000e 0xee01d872080fb 0x26449c8e4d134d 0xc206bc04701ba)))) (q (q (q (w 0x75443487d91c96 0x2b9c3be403195c6 0x35c01887790eea 0x68c066893f0076) (w 0x50403e801f072e 0xae01a80110056 0x29c27082d10795 0x1dbc19886ce8063)) (q (w 0x8f40b0843680fb 0x1f404c8aad1122 0x74a03ec01104fe 0x35e16883471c3a) (w 0x1f6008827f00fa 0x1ccc412811510b5 0x1c3bc81d51082 0x44072803100fa))) (q (q (w 0x112405b81288063 0xe2203ec5b1086a 0x31ac0c080f702c2 0x1ac02640b78022) (w 0x82c1f3843700ca 0x6cc0fa8251005a 0x1f4168846703a6 0x141405b86151126)) (q (w 0x1d943fa8bdf0fda 0x2ac1de81a30022 0x2b40038079083e 0xd402580770062) (w 0x26405b402d8056 0x141403e404d8022 0x224c02687750efa 0x235c32a865910f6))))) (q (q (q (q (w 0x9fc06b81a30022 0x107c00380ad005a 0xc40d1801100f2 0xd4015804b00ee) (w 0x2f7c03687e2805b 0x1d943908c030fea 0x20940de885a8063 0x26410b88690e66)) (q (w 0x2b9a032c01100f2 0x1dac023877d068e 0xc403287790eea 0x12c03b81a3005a) (w 0xae00880350056 0x1f9c3908de701d1 0xc60bb8010805b 0x1fd405280f90c29))) (q (q (w 0xd600a88f70f8a 0x9fc43480f90fb1 0x26463589a70c2a 0x23dc01a80478022) (w 0x3fc3974035802a 0x24f4491801105ae 0x3843ea4065941a 0x185403287cf0e3e)) (q (w 0x222032c01118d6 0xce39087ed0066 0xb2035c02b01a5 0x1d94035801f0092) (w 0x83c15e402d8022 0x1fb401d81fb127e 0x1854491802d09aa 0x1f143908e4301fa)))) (q (q (q (w 0x39401580110eca 0xee0548292805b 0x1b633e88d70fb1 0x1b203ec0c707e9) (w 0x4403e82d10092 0x4943ee406d803e 0x19f445685590e3e 0x24fc19f8027008e)) (q (w 0x248c32a869b00da 0x8c30a887b0532 0xe5c00f801118d6 0xb4072802b028a) (w 0x8c14c8110804f 0x7c008809900ca 0xac013806b072e 0x302013c02d01ca))) (q (q (w 0xec3bc898f0092 0x1d8c035801f072e 0x39401680270e32 0x9e008802b002a) (w 0xb604c80a9057d 0x9e2023c02b1bb9 0x11c5a08011005a 0x2fac05e402d8056)) (q (w 0x1de44c7877d0092 0x23c00f83970076 0x1d8c38c8011002a 0x9c01687650346) (w 0x7d423340278056 0x9fc46b825d05a2 0x21ec31e86550022 0x4402680990c2e)))))))) (q (q (q (q (q (q (q (w 0xac03d8026805b 0xae05f80d2804f 0x24025807709c1 0xac49f80d3008f) (w 0x7c03b80ee8057 0x196058804b0056 0xa6415c82d100f9 0x15f435280230ca2)) (q (w 0x1a3a035c7210fce 0x7ec17d802305aa 0x379c02487ed1806 0x4403280b100d6) (w 0xac00f89370f8a 0x17a032c7210fce 0x1243fa87e700de 0x24fc3fa80330162))) (q (q (w 0xac00f893700ca 0x272015c7c50022 0x2fc00f8109039a 0x9c008804b00ee) (w 0x1154031405f8056 0xeec1ba87e480cb 0x152443786ff1bda 0x11941fb8495099e)) (q (w 0x1fbc1a9838300c6 0x18a035c0110fe2 0xd4c1cf83d508b6 0x9c02f806b00db) (w 0x2ff40a9405f8056 0x2e7c239806f8006 0x7ec28283e7039a 0x1fc400881410fda)))) (q (q (q (w 0x7c03b80328113 0x1f1401380110112 0x12c02f87f50056 0x69c02e402b9bba) (w 0x74a019c02b004e 0x5a403b8cc11526 0x17603c866f0022 0x82202fc02b004e)) (q (w 0x441a982c1035a 0xcc015805f00f2 0xb2c16880468067 0xac03c80270266) (w 0x7fc16540478066 0xce454980a70702 0x9c337804701ce 0x1ec019802b00f2))) (q (q (w 0x17403540338056 0x11c61b80e6808f 0xf9a023c34b00ca 0x71c1c0821503ea) (w 0x1fb428280110266 0x1fd402587f10282 0x7341f3405f808e 0xe040e1814303ea)) (q (w 0x141402f80e71526 0x19bc3f881410fda 0x1fd403c80110096 0xac019807b008e) (w 0x11043ee402b804e 0xfac1ab888900e6 0x1b3c53d8b19110e 0x228413f89ed076e))))) (q (q (q (q (w 0x245432d89bf0caa 0x109a019c8d70cba 0x2ee441e8845110a 0xcc023c0110f9e) (w 0x235c32c852b00ee 0xac00880070012 0x21a202fc10b127e 0x1ccc032c919017a)) (q (w 0x63c00a80330fb2 0x1dc0c781850022 0x42c49f805f003e 0xce008802b0a56) (w 0x62404d809f0381 0x8d411780c90186 0x1e7c28a8167079e 0x2c5c1fa839b0726))) (q (q (w 0xd4c02b80ad0a92 0x44003827f0012 0x9c015803300af 0x1ae62a80aa80bf) (w 0x17e019801100be 0x1cac3e781030075 0x245400e8a7d0077 0x2c5c17f84850cba)) (q (w 0xb44175805518e2 0xac008835300fa 0xcc02f80b1003e 0x440a2806a803b) (w 0x1b3c01d405f8066 0x7c058833f1bfa 0xcc00e893f00be 0x34a00ec02b0022)))) (q (q (q (w 0x2c3c12040338096 0xbac1e98055086a 0x7c03e810705a2 0x12c05880ab186e) (w 0x74024802b0066 0xce019801c8077 0x2f202ac04b0039 0x17fc2f482790666)) (q (w 0x2d0400a804900bf 0xcc00f80550162 0x4e200ec01d0076 0x74019c3530296) (w 0x8ec64b85448077 0x140c2a4803f06e2 0x2bbc05c83a7047a 0xeec0458d5b178e))) (q (q (w 0x4413f81f51c1e 0x22c06c870c807f 0x228401f8c8d17ae 0x17ec4df86551312) (w 0x67400888d70cb6 0x5040088007006e 0xac013804b015a 0xec177893f003a)) (q (w 0x190c2fb8040806f 0xaa4065829b0292 0x2cc26684350c62 0x235c32c8605002a) (w 0x3b414f403f8022 0x51c1f883bb0116 0x383c21f84db0ea6 0x4dc50c8509007e)))))) (q (q (q (q (q (w 0x7ec4c488930c0a 0x7e467789c703ee 0x24d432a865903ba 0x19413f88d70526) (w 0xfe00880150206 0x141446b88790a75 0xfc39b87330e5e 0x13340cd403f8022)) (q (w 0x153406d818d136e 0xfc020c5570022 0xac0a08037003e 0xec013893f003a) (w 0x1d4c19980ba806f 0xfe08981b70206 0x10d401f832b0e5d 0x35542668207009e))) (q (q (w 0x44089802b004e 0x504020893f003a 0x7401380370012 0xeb410c40378076) (w 0x2ce44f28435193a 0x1c7c0df80110a0a 0x12c3ec403f8fba 0xdc03b87d5007e)) (q (w 0x74015803b127e 0xee14c8d8c806f 0x7c104813d0581 0x31541a98057035a) (w 0xac01380ab0022 0x274093403f806e 0xfc013801d0342 0x1bf41dd879e807f)))) (q (q (q (w 0xfdc24a84cf0a92 0xd4c1c1806308ca 0x443ec827f037e 0x7401b802b007e) (w 0x7600e806d004e 0x8c6fe803b04f1 0x44069801f1682 0xaa011c0370056)) (q (w 0x8c015c0370146 0xee01b80d28047 0xec00f805f1681 0x8c00a8049006e) (w 0xe0200ec02b003a 0x1745dd812f021a 0x1ec1de80790cde 0x7600e80270156))) (q (q (w 0x8e591848114e9 0x26ca013c08b0349 0x2ee467d884104fe 0x277a015c76f0fce) (w 0x246442d89a9111e 0x1fa01bc77903aa 0xb4c311403b86da 0x43c01789b303be)) (q (w 0x1e74725884f006e 0x543bc87f103aa 0x248c02240378022 0x24430a868f0d6e) (w 0x2f7c3f68c031352 0xfe08780150022 0x182c16c8cef1a05 0x16c55e404184fe))))) (q (q (q (q (w 0x54008887b125a 0x29040154045821e 0xdc01f810f04fe 0x1f62015c01f0022) (w 0xac3e287cf0bf2 0x129400c8203090a 0x844098843508ba 0xf84295801d0022)) (q (w 0x33c423b82488057 0x43c21c88b2807f 0x23dc008814f003e 0x1fc43fa87c5002a) (w 0xe3202ac02b0fce 0x4ec0c9832d048e 0xce400d831b070a 0x43c018401b8aba))) (q (q (w 0x6c00f801511ee 0x1f3c4a98dbc8063 0x6c02a80110062 0x43c01a40318056) (w 0x7c01887d90842 0x5447b802b0036 0x48c21a80228037 0x5ac197803f01ee)) (q (w 0x1fb40fd8bdf1bce 0x11d46c240238022 0x24434786a5179e 0x8c00f810f0872) (w 0x1f9c3fa87ed0fca 0x6c00880150f8a 0x10400840238056 0x1e6c36e85f88063)))) (q (q (q (w 0x211441c8099076e 0x264000403584fe 0x11ec2fc40018022 0x1d201fc27f1122) (w 0x401f808d00b2 0x14404a8a7b049e 0x196c4508047137e 0xb6446b86550cb2)) (q (w 0x414008827f006a 0x6c015852b0062 0x319c04340018046 0x1f543ee850504fe) (w 0x4401180010f9e 0x75a000c02b0036 0x1df446b81fb0a0a 0x1d943b183af0eea))) (q (q (w 0x4400d802b0002 0x11ec02280ea8003 0x392c00f8039005e 0x20d4420842110b6) (w 0x1c3ec88690d22 0x400880150ef2 0xb02000c02b0036 0x7c4522807701c6)) (q (w 0x29fa00dc079003a 0xb43f387e51bce 0x185c48d80110132 0x8e026887b0d36) (w 0x21043d883cb02dd 0x2c62015c01d10d2 0x1c428283cb05a2 0x1dd43be8b5d04fe))))))) (q (q (q (q (q (q (w 0xac01187650ede 0x44000801b00ee 0x6e01980018096 0x43c0088041006d) (w 0x1fc428283e68047 0x740a680cd0057 0x1fb40fd801b0fea 0x443e280010282)) (q (w 0x13941b783e4805b 0x10407b812b07a2 0x86c094800702da 0x5040088457015a) (w 0x8a017c01d029a 0x14ac017801f019a 0xb400d80010282 0x19540a68dc08047))) (q (q (w 0x36443a08b7910f6 0x7400880230f9a 0x6e016801b0002 0x18cc14d81eb047d) (w 0x33c002803d0c86 0x233c15d80850106 0x1954450892d04ba 0xebc3be89c303fa)) (q (w 0x53437b827d0066 0x1d74000852b003a 0x23dc3ba81fb0eca 0x4400d8763002a) (w 0x3dc483839c800b 0x9740fa8381015e 0x13430b89bf0c7a 0x444378bc3003a)))) (q (q (q (w 0x741a98212802b 0xdf40108b188037 0xeec00d877d0a0a 0x1d943ba87790dee) (w 0x5045e1886f002a 0x12c03c801d029a 0x1a400880050002 0xd4c25383f48003)) (q (w 0x1600080f3003a 0xa200ac0011bb9 0x542f480d301e2 0x45a080050002) (w 0x18a002c0011686 0x1200ac01d08d2 0x6000807b00d2 0x4466781f31bf9))) (q (q (w 0x1603b80491bba 0x7c16c84390d9d 0x34c5a085e91bfa 0x1dc6ee8011199e) (w 0x1b12002c049000a 0x3c0af8dad01f6 0x57c06f80d0801f 0x6840aa800904c2)) (q (w 0x1dc000801d000a 0x6e0e480c8800b 0x21bc0848a410449 0x4041e7803b0036) (w 0xe642428c9705d2 0x129400f80190722 0x4e410880bf086a 0x14000801d0022))))) (q (q (q (q (w 0x1400880ab18aa 0xb6466f8df48033 0xc04d844f0f6e 0x1c08d844302a2) (w 0x57c0e480110242 0x6e00e800102f6 0x56404083b707dd 0x4407d81530d72)) (q (w 0x740bd815f0392 0x79c1ee4021803e 0x1e52011c173068a 0x8c010c0fb0042) (w 0x6c007806f04fe 0x440e4815f02f6 0x640028001003a 0x1fd40fd802a8037))) (q (q (w 0x94a015c7c50fda 0xb6015886f12ea 0xbe4ad888503b1 0x20e438a848b004d) (w 0x24a013ccef0eb6 0x228416c88d712e6 0x122c04b403191d2 0x4d401887410faa)) (q (w 0xbc01388e91142 0xac0ca886f000e 0xb2017c011000a 0x7c11280270872) (w 0x6c0088019005e 0xbc00f826b000a 0x4400d886f032a 0x80200cc019000a)))) (q (q (q (w 0x57c0bd80c502e6 0x6e000801d0392 0x17a405082ad1681 0x1c00740278052) (w 0x57c0104007803a 0x1bc13f80df003a 0x14008815f000e 0x640d081550012)) (q (w 0x641308001003a 0x1c025801a800f 0x3e02580068013 0x5941a981ad0439) (w 0x3c26a80070022 0x3c0694007800a 0xee44c58c3c8033 0x1f9c3f686ff0fea))) (q (q (w 0x9f403380f48037 0x17a45a08027199e 0x6400f801b001e 0x440028009000e) (w 0x9c13e864a800b 0x241308004800f 0x440ab802a800b 0x1400e8015029a)) (q (w 0x9400e40098002 0xccc43c84ea801f 0x383c386850511ae 0x6638a8711050e) (w 0x6e42f831d10d1 0x30440a9811d0045 0x8600e81cb1492 0x10c43686650be9)))))) (q (q (q (q (w 0x93c1d380b906e6 0x347457783bb0a12 0x96c72581f903ee 0x26fc2fd813504ba) (w 0x195432d88a11312 0x4fc008801b13d2 0x5e43ea401b803a 0x6400d87d90fba)) (q (w 0x54008814d10de 0x7c03b80090a56 0x72c00780210102 0x3340008005003a) (w 0x3712007c005002a 0x72c524806f0006 0x3dc17a81508007 0x2d0414c82d914a6))) (q (q (w 0x21bc001818b0bd2 0x53400780110092 0x1400e80150396 0x11840ad40198002) (w 0x6e0b180b507ee 0x3c00c80071bb9 0x14008814d002a 0x7941024007803a)) (q (w 0x1c02481410006 0x4002801d029a 0x383c642870c8007 0xc743a9400f8e22) (w 0x6608981bb0eae 0x97407b80811821 0xccc35b85ef0176 0x1c44707870d001e)))) (q (q (q (w 0x534089886f0032 0xc00482d9003a 0x5402781bf0022 0x6c0038001000a) (w 0x7400080050396 0xb8c0058bba8007 0xb2c0f8817302e2 0xc03c811f0712)) (q (w 0xc54000c01d0002 0x1600680008007 0x2003c3130001 0x5c00040098026) (w 0x3609680008017 0xa6440b8a1b0fc1 0x1f242a48297020e 0x1b1406a837900c2))) (q (w 0xc000800d100e 0x140058009000e 0x352001c00100a6 0x80030096) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h55 h59 h61 h93 h94 h95 h109 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4086,(R u1 Z8 1),(R u1 Z8 1)⟩,Z941,(R u98 Z2160 98),Z3424⟩,⟨Z300,Z1192,(R u61 Z2296 61),Z3688⟩,⟨Z521,(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z2646 u123 123),Z3904⟩,⟨(R (R Z748 u31 31) u47 47),Z1905,(R u61 Z2919 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4118,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z2207,Z3493⟩,⟨Z332,Z1277,(R (R Z2430 u103 103) u109 109),Z3762⟩,⟨Z545,(R u98 Z1735 98),Z2694,(R Z3925 u96 96)⟩,⟨Z777,(R u39 Z1965 39),(R u126 Z2997 126),Z4011⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4137,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u93 Z1063 93),Z2235,Z3543⟩,⟨Z401,Z1370,(R Z2484 u128 128),Z3816⟩,⟨Z572,Z1792,(R Z2748 u125 125),(R Z3944 u78 78)⟩,⟨Z794,Z2052,(R u63 (R u61 Z3135 61) 63),Z4031⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,Z2262,Z3620⟩,⟨(R u65 Z446 65),Z1413,(R u98 (R u82 Z2586 82) 98),Z3862⟩,⟨Z618,(R u98 Z1828 98),(R u127 Z2850 127),Z3963⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z3324,(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z2170,Z3439⟩,⟨(R u39 Z309 39),Z1214,Z2331,Z3719⟩,⟨Z528,(R u34 (R u1 Z1666 1) 34),Z2664,Z3909⟩,⟨Z752,(R u98 Z1932 98),Z2947,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),(R Z2217 u123 123),Z3500⟩,⟨(R Z348 u103 103),(R u18 Z1296 18),(R (R Z2456 u47 47) u64 64),Z3769⟩,⟨Z550,(R u98 Z1740 98),Z2699,(R Z3930 u109 109)⟩,⟨Z781,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3091,Z4017⟩⟩,⟨⟨⟨Z175,Z4142,Z175,Z175⟩,(R Z1072 u86 86),Z2243,Z3572⟩,⟨Z405,(R (R Z1389 u95 95) u123 123),Z2488,Z3828⟩,⟨Z590,(R Z1798 u103 103),Z2753,(R Z3950 u78 78)⟩,⟨Z808,Z2056,(R u126 Z3220 126),Z4037⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4163,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1171,Z2268,Z3639⟩,⟨(R u65 Z452 65),Z1440,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨Z625,(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z3968⟩,⟨(R u18 Z891 18),(R u34 Z2119 34),Z3333,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4097,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,(R (R Z2193 u47 47) u59 59),Z3460⟩,⟨(R u39 Z316 39),(R (R Z1229 u86 86) u96 96),Z2342,Z3726⟩,⟨Z532,(R u98 (R u65 Z1692 65) 98),Z2680,Z3914⟩,⟨Z761,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4127 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),(R Z2221 u123 123),Z3519⟩,⟨(R Z352 u103 103),(R u18 Z1308 18),Z2462,Z3787⟩,⟨Z556,(R u39 Z1751 39),Z2710,Z3935⟩,⟨Z786,(R u39 Z2014 39),(R (R Z3096 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,(R u18 Z1089 18),Z2253,Z3579⟩,⟨(R u1 Z421 1),Z1394,Z2538,Z3832⟩,⟨Z604,(R u34 Z1802 34),(R u126 Z2787 126),(R Z3954 u78 78)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z2060 u103 103),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z237 65),(R Z1180 u95 95),Z2273,Z3651⟩,⟨Z472,(R (R Z1446 u90 90) u96 96),Z2630,Z3881⟩,⟨(R u93 Z656 93),Z1852,Z2897,Z3973⟩,⟨(R u82 Z909 82),(R u34 Z2137 34),Z3341,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4114 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z965,Z2198,Z3465⟩,⟨(R u39 Z320 39),Z1235,(R (R Z2377 u78 78) u109 109),Z3756⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),Z2690,Z3919⟩,⟨(R Z773 u95 95),(R u98 Z1949 98),Z2965,Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4131 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),Z2229,Z3536⟩,⟨Z378,(R (R Z1364 u31 31) u59 59),Z2468,Z3795⟩,⟨Z560,Z1770,Z2733,(R Z3940 u78 78)⟩,⟨Z790,(R u39 Z2020 39),(R (R Z3119 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,(R (R Z1151 u31 31) u55 55),Z2257,Z3616⟩,⟨(R u65 Z437 65),Z1401,(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z614,(R u34 Z1814 34),(R u127 Z2837 127),(R Z3958 u78 78)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2077,Z3318,Z4046⟩⟩,⟨⟨Z249,Z1186,Z2285,Z3680⟩,⟨Z513,(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2641 u123 123),Z3899⟩,⟨(R Z695 u30 30),Z1877,(R Z2909 u128 128),Z3977⟩,⟨Z934,(R u98 Z2152 98),Z3359,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4090,(R u1 Z12 1),(R u1 Z12 1)⟩,Z948,(R u98 Z2161 98),Z3432⟩,⟨Z303,Z1197,(R Z2298 u47 47),Z3701⟩,⟨Z522,(R (R Z1631 u31 31) u64 64),Z2647,Z3905⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1910 34),(R u61 Z2929 61),Z3983⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4119,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z973 18),Z2209,Z3495⟩,⟨Z334,(R u93 Z1280 93),Z2435,Z3763⟩,⟨Z546,(R u98 Z1736 98),Z2695,Z3926⟩,⟨Z778,(R u39 Z1971 39),(R u126 Z3003 126),Z4012⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4138,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u93 Z1064 93),Z2239,Z3559⟩,⟨Z402,Z1375,(R Z2485 u128 128),Z3817⟩,⟨Z585,(R Z1793 u103 103),(R Z2750 u125 125),(R (R Z3946 u78 78) u96 96)⟩,⟨Z795,Z2053,(R u63 (R u61 Z3136 61) 63),Z4032⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1158,Z2265,Z3632⟩,⟨(R u65 Z447 65),Z1428,(R u98 (R u82 Z2587 82) 98),Z3863⟩,⟨Z619,(R u98 Z1829 98),(R Z2855 u103 103),Z3964⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2112 u109 109),Z3325,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z2172,Z3445⟩,⟨(R u39 Z310 39),Z1215,Z2333,Z3721⟩,⟨Z529,(R u34 (R u1 Z1668 1) 34),Z2673,Z3911⟩,⟨Z754,(R u98 Z1936 98),Z2948,Z3991⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4124 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z999 82),Z2218,Z3505⟩,⟨(R Z349 u103 103),(R u18 Z1297 18),(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨Z551,(R u98 Z1742 98),Z2700,Z3931⟩,⟨Z783,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3092 u59 59) u64 64),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z184,Z4143,Z184,Z184⟩,(R u18 Z1077 18),Z2247,Z3575⟩,⟨(R u1 Z414 1),(R (R Z1390 u95 95) u123 123),Z2513,Z3829⟩,⟨Z593,Z1799,(R Z2778 u62 62),(R (R Z3951 u78 78) u109 109)⟩,⟨Z810,Z2057,(R u126 (R u94 Z3221 94) 126),Z4039⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1176 u95 95),Z2269,Z3641⟩,⟨Z455,(R (R Z1441 u90 90) u96 96),(R (R Z2619 u55 55) u59 59),Z3869⟩,⟨Z631,(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64),Z3970⟩,⟨(R u18 Z894 18),(R u34 Z2128 34),Z3335,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,Z962,(R (R Z2195 u47 47) u59 59),Z3462⟩,⟨Z317,(R (R Z1230 u86 86) u96 96),Z2344,Z3733⟩,⟨Z534,(R u98 (R u65 Z1694 65) 98),Z2681,Z3915⟩,⟨Z765,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4128 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R Z2222 u123 123),Z3521⟩,⟨Z353,Z1341,Z2463,Z3789⟩,⟨Z557,(R u39 Z1763 39),(R u61 Z2720 61),Z3936⟩,⟨Z787,(R u39 Z2016 39),Z3111,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4148,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1095 18),Z2254,Z3613⟩,⟨(R u1 Z423 1),Z1395,Z2539,Z3842⟩,⟨Z610,(R u34 Z1803 34),(R u126 Z2793 126),(R Z3955 u78 78)⟩,⟨(R (R Z826 u78 78) u96 96),Z2064,(R u127 Z3260 127),Z4043⟩⟩,⟨⟨(R u65 Z238 65),(R Z1181 u95 95),Z2275,Z3652⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R u94 (R u93 Z1478 93) 94),Z2632,Z3895⟩,⟨(R u93 Z658 93),(R u39 Z1854 39),Z2898,Z3974⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u98 Z2145 98),Z3351,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4115,Z88,Z88⟩,Z966,Z2200,Z3467⟩,⟨Z328,(R Z1260 u29 29),(R u127 Z2414 127),Z3758⟩,⟨Z542,(R u98 Z1730 98),Z2691,Z3921⟩,⟨(R Z774 u95 95),(R u98 Z1950 98),(R Z2990 u62 62),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,Z2230,Z3539⟩,⟨Z379,(R (R Z1366 u31 31) u59 59),Z2474,Z3810⟩,⟨Z562,Z1780,Z2736,(R Z3941 u78 78)⟩,⟨Z791,(R u39 Z2021 39),(R (R Z3120 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4154,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2258,Z3617⟩,⟨(R u65 Z440 65),Z1403,(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z615,Z1824,(R u127 Z2841 127),(R Z3959 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2089,Z3319,Z4047⟩⟩,⟨⟨Z261,Z1187,(R u61 Z2286 61),Z3683⟩,⟨Z517,Z1623,(R Z2642 u123 123),Z3900⟩,⟨Z724,Z1888,(R Z2910 u128 128),Z3978⟩,⟨Z935,(R u98 Z2154 98),Z3395,(R Z4083 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4091,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,(R u98 Z2163 98),Z3434⟩,⟨Z306,Z1200,Z2329,Z3706⟩,⟨Z524,Z1659,Z2652,Z3907⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1917 34),(R u61 Z2930 61),Z3984⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4120,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),Z2211,Z3496⟩,⟨Z340,(R Z1285 u90 90),Z2448,Z3764⟩,⟨Z547,(R u98 Z1737 98),Z2696,Z3927⟩,⟨Z779,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3015 u90 90),Z4013⟩⟩,⟨⟨⟨Z172,Z4139,Z172,Z172⟩,Z1065,Z2240,Z3560⟩,⟨Z403,Z1381,(R Z2486 u128 128),Z3823⟩,⟨Z586,(R Z1794 u103 103),(R Z2751 u125 125),(R Z3947 u78 78)⟩,⟨Z796,Z2054,(R u63 (R u61 Z3138 61) 63),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1159,Z2266,Z3633⟩,⟨(R u65 Z449 65),Z1429,Z2594,Z3864⟩,⟨Z620,(R u98 Z1836 98),Z2859,(R Z3966 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2115 u109 109),Z3327,(R (R Z4069 u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,Z953,Z2185,Z3452⟩,⟨Z314,Z1218,Z2336,Z3722⟩,⟨Z530,(R u34 (R u1 Z1669 1) 34),Z2678,Z3912⟩,⟨Z755,(R u98 Z1937 98),Z2958,Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4125 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),(R Z2219 u123 123),Z3506⟩,⟨(R Z350 u103 103),(R u18 Z1302 18),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z554,(R u98 (R Z1745 u66 66) 98),(R u61 Z2705 61),Z3933⟩,⟨Z784,Z2011,(R (R Z3093 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨Z185,Z4144,Z185,Z185⟩,(R u18 Z1082 18),Z2250,Z3577⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),Z2525,Z3830⟩,⟨Z597,(R u34 Z1800 34),(R u126 Z2781 126),(R Z3952 u78 78)⟩,⟨Z812,(R Z2058 u103 103),(R u126 (R u94 Z3222 94) 126),(R Z4040 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1177 u95 95),Z2270,Z3642⟩,⟨Z460,(R (R Z1442 u90 90) u96 96),(R (R Z2620 u55 55) u59 59),Z3872⟩,⟨Z633,(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),(R Z3971 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2131 34),Z3337,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,(R (R Z2196 u47 47) u59 59),Z3463⟩,⟨(R u39 Z318 39),(R (R Z1232 u86 86) u96 96),(R u126 Z2367 126),Z3735⟩,⟨Z536,(R u98 (R u65 Z1695 65) 98),Z2682,Z3916⟩,⟨Z768,(R u98 Z1944 98),(R Z2963 u125 125),Z4000⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4129 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),Z2223,Z3524⟩,⟨Z358,Z1349,Z2465,Z3791⟩,⟨Z558,(R u39 Z1764 39),Z2727,Z3937⟩,⟨Z788,(R u39 Z2017 39),Z3113,Z4025⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4149,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,Z2255,Z3614⟩,⟨(R u1 Z426 1),Z1398,(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨Z612,(R u34 Z1812 34),(R Z2802 u86 86),(R Z3956 u78 78)⟩,⟨(R (R Z827 u78 78) u96 96),Z2065,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z239 65),Z1182,(R u61 Z2282 61),Z3661⟩,⟨(R (R (R Z511 u66 66) u78 78) u90 90),(R u94 (R u93 Z1479 93) 94),Z2633,(R Z3896 u78 78)⟩,⟨(R (R Z666 u78 78) u109 109),(R u39 Z1866 39),(R Z2906 u128 128),Z3975⟩,⟨Z917,(R u98 Z2148 98),Z3352,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z2201,Z3488⟩,⟨Z329,(R u93 Z1273 93),(R u127 Z2418 127),Z3760⟩,⟨Z543,(R u98 Z1731 98),Z2692,Z3922⟩,⟨(R Z775 u95 95),Z1955,(R u126 Z2992 126),Z4009⟩⟩,⟨⟨⟨Z139,Z4135,Z139,Z139⟩,Z1023,Z2231,Z3540⟩,⟨Z393,(R (R Z1367 u31 31) u59 59),Z2476,Z3811⟩,⟨Z564,Z1781,Z2739,(R Z3942 u78 78)⟩,⟨Z792,Z2031,(R (R Z3122 u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),Z2259,Z3618⟩,⟨(R u65 Z441 65),Z1404,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z616,(R u98 Z1826 98),(R u127 Z2843 127),Z3961⟩,⟨(R u18 (R u1 Z838 1) 18),Z2093,Z3321,Z4048⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z1190,(R u61 Z2293 61),Z3684⟩,⟨Z518,(R (R (R Z1628 u30 30) u31 31) u64 64),(R Z2644 u123 123),Z3901⟩,⟨Z735,(R (R Z1899 u103 103) u109 109),(R Z2911 u128 128),Z3979⟩,⟨Z938,(R u98 Z2157 98),Z3399,(R Z4084 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,Z2166,Z3437⟩,⟨Z308,Z1202,Z2330,Z3716⟩,⟨Z525,(R u34 (R u1 Z1663 1) 34),Z2655,(R Z3908 u109 109)⟩,⟨Z751,(R u34 Z1922 34),Z2946,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4121,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z997 82),Z2214,Z3498⟩,⟨Z343,(R u18 Z1290 18),Z2450,Z3765⟩,⟨Z548,(R u98 Z1739 98),Z2697,Z3929⟩,⟨Z780,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3071,Z4014⟩⟩,⟨⟨⟨Z173,Z4141,Z173,Z173⟩,(R u93 Z1069 93),Z2242,Z3561⟩,⟨Z404,(R Z1388 u95 95),(R Z2487 u128 128),Z3826⟩,⟨Z588,(R Z1795 u103 103),(R Z2752 u125 125),(R Z3948 u78 78)⟩,⟨Z797,Z2055,(R (R u61 (R Z3149 u29 29) 61) u62 62),Z4036⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4162,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1167,Z2267,Z3635⟩,⟨(R u65 Z450 65),Z1430,(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨Z622,(R u98 Z1837 98),Z2875,Z3967⟩,⟨(R u82 (R u65 Z866 65) 82),Z2117,Z3328,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,Z960,(R (R Z2191 u47 47) u59 59),Z3458⟩,⟨(R u39 Z315 39),Z1227,Z2338,Z3724⟩,⟨Z531,(R u98 (R u65 Z1689 65) 98),Z2679,Z3913⟩,⟨Z757,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4126 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),(R Z2220 u123 123),Z3517⟩,⟨(R Z351 u103 103),(R u18 Z1303 18),(R (R Z2460 u47 47) u64 64),Z3784⟩,⟨Z555,Z1746,(R u61 Z2708 61),Z3934⟩,⟨Z785,(R u39 Z2013 39),(R (R Z3094 u59 59) u64 64),Z4021⟩⟩,⟨⟨⟨Z186,Z4145,Z186,Z186⟩,(R u18 Z1083 18),Z2252,Z3578⟩,⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),Z2537,Z3831⟩,⟨Z598,(R u34 Z1801 34),Z2782,(R Z3953 u78 78)⟩,⟨Z821,(R Z2059 u103 103),(R u126 (R u94 Z3223 94) 126),Z4041⟩⟩,⟨⟨(R u65 Z233 65),(R Z1179 u95 95),Z2271,Z3644⟩,⟨Z471,(R (R Z1443 u90 90) u96 96),Z2621,Z3875⟩,⟨(R Z643 u29 29),Z1850,(R (R Z2884 u55 55) u64 64),Z3972⟩,⟨(R u82 Z901 82),(R u34 Z2132 34),Z3339,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,Z2197,Z3464⟩,⟨(R u39 Z319 39),(R (R Z1234 u86 86) u96 96),(R u126 Z2369 126),Z3741⟩,⟨Z539,(R u34 Z1723 34),Z2683,(R Z3918 u78 78)⟩,⟨(R Z771 u95 95),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),Z2226,Z3525⟩,⟨Z377,(R (R Z1363 u31 31) u59 59),Z2466,Z3792⟩,⟨Z559,(R u39 Z1765 39),Z2732,Z3938⟩,⟨Z789,(R u39 Z2019 39),(R (R Z3118 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4150,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1135,Z2256,Z3615⟩,⟨(R u65 Z434 65),Z1400,(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z613,(R u34 Z1813 34),(R u127 Z2834 127),(R Z3957 u78 78)⟩,⟨(R (R Z829 u78 78) u96 96),Z2076,Z3317,Z4045⟩⟩,⟨⟨Z244,Z1184,(R u61 Z2284 61),Z3670⟩,⟨Z512,(R u94 (R u93 Z1481 93) 94),Z2636,Z3897⟩,⟨(R Z694 u30 30),(R u39 Z1867 39),(R Z2907 u128 128),Z3976⟩,⟨Z922,(R u98 Z2151 98),Z3355,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4117,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z2203,Z3491⟩,⟨Z331,(R u93 Z1274 93),(R u127 Z2427 127),Z3761⟩,⟨Z544,(R u98 Z1732 98),Z2693,Z3923⟩,⟨(R Z776 u95 95),(R u39 Z1959 39),Z2994,Z4010⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,(R Z1048 u29 29),Z2233,Z3542⟩,⟨Z400,Z1369,(R Z2482 u128 128),Z3813⟩,⟨Z565,Z1782,(R Z2747 u125 125),(R Z3943 u78 78)⟩,⟨Z793,Z2051,(R Z3123 u128 128),Z4030⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),Z2261,Z3619⟩,⟨(R u65 Z443 65),Z1407,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z617,(R u98 Z1827 98),(R u127 Z2847 127),Z3962⟩,⟨(R u18 (R u1 Z840 1) 18),Z2094,Z3323,(R Z4065 u96 96)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),Z1191,(R u61 Z2295 61),Z3686⟩,⟨Z519,(R (R (R Z1629 u30 30) u31 31) u64 64),(R Z2645 u123 123),(R Z3903 u96 96)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1900 u103 103) u109 109),Z2912,Z3981⟩,⟨Z940,(R u98 Z2158 98),Z3422,Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
