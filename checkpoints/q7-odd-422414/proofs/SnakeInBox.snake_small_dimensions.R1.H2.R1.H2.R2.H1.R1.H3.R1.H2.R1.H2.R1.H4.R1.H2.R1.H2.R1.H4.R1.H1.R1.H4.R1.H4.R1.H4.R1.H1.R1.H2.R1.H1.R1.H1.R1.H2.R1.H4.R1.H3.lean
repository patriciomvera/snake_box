import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874405) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 15101255833) (lf 3309863)) (node (lf 7674638247921714299016) (lf 450613) (lf 6376087639) (lf 3391851)) (node (lf 50029859659787) (lf 5839069255) (lf 130307900334251) (lf 119856968712216)) (node (lf 123705863938201) (lf 6510223433) (lf 13724904574675183108148) (lf 15033811040))) (node (node (node (lf 13355786375) (lf 138554169589866) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 12765570287955625001034) (lf 3473729)) (node (lf 12013756563) (lf 103916399648939) (lf 1859683) (lf 3391859)) (node (lf 120409073868947) (lf 7047094345) (lf 68727060930605) (lf 119857237147676)) (node (lf 1482921) (lf 132506252353681) (lf 14020102025498824900668) (lf 128655075131446))) (node (node (lf 5033385995) (lf 63225878454323) (lf 68725718605853) (lf 3342675)) (node (lf 47832447000599) (lf 139100906021037) (lf 2007269) (lf 3383707)) (node (lf 1302559) (lf 58829979607051) (lf 62129722695761) (lf 119857371365406)) (node (lf 6715398561535624495238) (lf 133605361361107) (lf 1056881) (lf 14630469699))) (node (node (lf 17043571204103) (lf 434227) (lf 139103053766813) (lf 3408225)) (node (lf 118209782145159) (lf 499745) (lf 13282128667113555558440) (lf 123154966773776)) (node (lf 53328528793625) (lf 14832771277) (lf 64329148555315) (lf 14362632278)) (node (lf 129204361732267) (lf 2007253) (lf 3375389) (lf 138552827412566)))) (node (node (node (node (lf 1204363) (lf 16107044965) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 1843413) (lf 3326251)) (node (lf 1204243) (lf 434201) (lf 6376054815) (lf 3539307)) (node (lf 85231410240267290920763402) (lf 6912925767) (lf 129758144512170) (lf 126454038577176)) (node (lf 1008894837821505688) (lf 6510223377) (lf 16443662517) (lf 15704899690))) (node (node (lf 13355901063) (lf 11216124826914660876304) (lf 121510733439179) (lf 3178821)) (node (lf 29139004497941) (lf 102816351084699) (lf 106994141370980030466244642) (lf 3228021)) (node (lf 1286173) (lf 1646791) (lf 132507057873069) (lf 126454307012636)) (node (lf 1876149) (lf 1728595) (lf 139104664395965) (lf 12482797626))) (node (node (lf 10403045515) (lf 92487031301390908245950482) (lf 53332555702301) (lf 3473751)) (node (lf 30238650327047) (lf 851282596235411612) (lf 1612345848116297766) (lf 3506559)) (node (lf 10551960966121102983190) (lf 129207314768011) (lf 13577380161132188991536) (lf 126454441230366)) (node (lf 7046766631) (lf 133605361344659) (lf 3227907) (lf 15704342595))) (node (node (lf 87420906365067) (lf 12148170901) (lf 123709890863261) (lf 3162467)) (node (lf 10268893333) (lf 581699) (lf 132506789404841) (lf 128652524994576)) (node (lf 2214830105) (lf 14832738445) (lf 1666395641519685682) (lf 15435874339)) (node (lf 129204361715851) (lf 12617996332616565440534) (lf 3408159) (lf 126458467762266)))) (node (node (node (node (lf 1105927) (lf 16912449637) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 15101141145) (lf 3424567)) (node (lf 3422773267) (lf 33539064487963) (lf 53332555735073) (lf 3342701)) (node (lf 87421711769739) (lf 127007083520135) (lf 129207784521898) (lf 138548666662936)) (node (lf 417827) (lf 53331750363153) (lf 16980549813) (lf 102266795671606))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 120960977617050) (lf 3375433)) (node (lf 117108525703317) (lf 4094124061) (lf 1089999767986790562) (lf 3252619)) (node (lf 88521223397517) (lf 15638077641) (lf 139104396091597) (lf 138548935098396)) (node (lf 10846928731713944436742) (lf 63228026216531) (lf 139104597278908) (lf 12483076154))) (node (node (lf 13624500363) (lf 133603213631667) (lf 123709890978005) (lf 3391835)) (node (lf 87421443301523) (lf 1532087) (lf 128108608643239) (lf 86871082516496)) (node (lf 720663361889681550) (lf 6241755211) (lf 132507057660081) (lf 138549069316126)) (node (lf 11342766217) (lf 6241820755) (lf 3449251) (lf 119861129461846))) (node (node (lf 783713206245908618) (lf 1098981675319574676) (lf 9298167940976811344076) (lf 3424615)) (node (lf 1269787) (lf 11953940565911115726914) (lf 16175145129) (lf 85772107743256)) (node (lf 2214797329) (lf 5436399631) (lf 134706483585203) (lf 16241279011)) (node (lf 1417261) (lf 14430134471) (lf 3522847) (lf 138553095848026)))) (node (node (node (node (lf 4764852231) (lf 133056342933606) (lf 4764852231) (lf 4764852231)) (lf 11879702695) (lf 1794139) (lf 3506491)) (node (lf 14161191059) (lf 1414163272303001626) (lf 12987084341976450596896) (lf 3457393)) (node (lf 120409073885339) (lf 126457260597382) (lf 62129722712109) (lf 100066027552796)) (node (lf 1466531) (lf 132505178579089) (lf 2072701) (lf 123157516910646))) (node (node (lf 1812062219) (lf 797232803100295312) (lf 53332555817045) (lf 3490127)) (node (lf 17044108140551) (lf 8389107765) (lf 958565) (lf 3375485)) (node (lf 8117414157133615939732) (lf 7181279307) (lf 8855504637150434525356) (lf 100066161770526)) (node (lf 127004935774343) (lf 102157552558725185994768402) (lf 8658067569) (lf 131953878499386))) (node (node (lf 774704907479523466) (lf 8929061901273753084066) (lf 139103053766869) (lf 3244381)) (node (lf 118207768879239) (lf 1499295) (lf 127008761233574) (lf 102264245534736)) (node (lf 2214846493) (lf 14027432139) (lf 132506722107568) (lf 12215148598)) (node (lf 58827831877675) (lf 14832804051) (lf 3383707) (lf 126458199326806))) (node (node (lf 114908697059469) (lf 30239992635415) (lf 6510338139) (lf 3211625)) (node (lf 50031738724379) (lf 1745101) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 123705863954589) (lf 1504253957554880526) (lf 133605831098546) (lf 12483674170)) (node (lf 4094042157) (lf 1761493) (lf 3260709) (lf 128657893703776))))) (node (node (node (node (node (lf 1138823) (lf 15436914790) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 1761481) (lf 3162411)) (node (lf 7674638256168252850316) (lf 3691421721) (lf 778331) (lf 3441003)) (node (lf 50031738740763) (lf 6912811079) (lf 130307900137643) (lf 123155503644696)) (node (lf 123705863938193) (lf 7583965257) (lf 13724936101521842143284) (lf 1425509))) (node (node (node (lf 10134610055) (lf 133057014022256) (lf 10134610055) (lf 10134610055)) (lf 3288670225) (lf 12765570287955625000986) (lf 3506497)) (node (lf 14161240211) (lf 12550824107) (lf 63229100089443) (lf 3424627)) (node (lf 120409073868939) (lf 7047028745) (lf 110016824881924623227781164) (lf 123155772080156)) (node (lf 1876137) (lf 1080987069898653896) (lf 14020102025498824769596) (lf 131953610063926))) (node (node (lf 5033517067) (lf 32439284424723) (lf 68725987057749) (lf 3359063)) (node (lf 30238650327059) (lf 139100906021021) (lf 1892455) (lf 3408255)) (node (lf 18144022454287) (lf 129207314784459) (lf 62129722695729) (lf 123155906297886)) (node (lf 8486322024707362447522) (lf 133605361377491) (lf 1056865) (lf 15033172035))) (node (node (lf 2080514063) (lf 7852171315) (lf 139103322218709) (lf 3490145)) (node (lf 7896026205551422750854) (lf 4094042145) (lf 13282160193960214593576) (lf 9664503824)) (node (lf 2214846481) (lf 15906513101) (lf 64329148424243) (lf 14630469667)) (node (lf 129205167038635) (lf 16443482325) (lf 3490077) (lf 123159932829786)))) (node (node (node (node (lf 1335435) (lf 16108003440) (lf 1335435) (lf 1335435)) (lf 11879686285) (lf 15101239449) (lf 3211569)) (node (lf 1812127763) (lf 335897) (lf 778271) (lf 3178861)) (node (lf 85232590831888008332066826) (lf 5839052807) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 1008894837821472912) (lf 7583965201) (lf 139104664576213) (lf 16107552880))) (node (node (lf 13356032135) (lf 97318524526737) (lf 120410684874907) (lf 3227973)) (node (lf 46731190542357) (lf 1548349) (lf 133606435250403) (lf 3277173)) (node (lf 51129505521691) (lf 15638012103) (lf 139104127639757) (lf 128653330300956)) (node (lf 1026919682631073954) (lf 50033618231379) (lf 139104127525053) (lf 117660227125306))) (node (node (lf 13624270987) (lf 133602945179827) (lf 68725987057693) (lf 3490135)) (node (lf 47830836371463) (lf 1135011022429913260) (lf 1612345848116068390) (lf 3539327)) (node (lf 10551960966121102983182) (lf 119860459298954) (lf 13577380161132188794928) (lf 128653464518686)) (node (lf 401449) (lf 981902380739747986) (lf 3293443) (lf 16107044931))) (node (node (lf 87420906365063) (lf 16443154611) (lf 139103322218653) (lf 3309923)) (node (lf 10268893321) (lf 614467) (lf 15638257865) (lf 131951059927056)) (node (lf 53328528777241) (lf 15906480269) (lf 1666395090623021106) (lf 15704342563)) (node (lf 129205167022219) (lf 1540282755446358038) (lf 3440927) (lf 128657491050586)))) (node (node (node (node (lf 1543577607) (lf 16913309820) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 1843353) (lf 3522871)) (node (lf 5570256915) (lf 32439015923739) (lf 12987084341976450695248) (lf 3285391)) (node (lf 120407194837147) (lf 127008023044231) (lf 1941613) (lf 86871887822876)) (node (lf 811043) (lf 62128917192721) (lf 9298262528114529304756) (lf 12214362166))) (node (node (lf 900812294652502150) (lf 132503030849681) (lf 120960977551514) (lf 3359055)) (node (lf 954862087250813074) (lf 8389107771) (lf 827491) (lf 3449251)) (node (lf 86322065875085) (lf 1908937) (lf 139104396091565) (lf 10603487262)) (node (lf 10847144904496058220550) (lf 50033618214931) (lf 139104060407996) (lf 15369453626))) (node (node (lf 86321394720907) (lf 133602945163411) (lf 123709890977997) (lf 3440987)) (node (lf 118207768879251) (lf 1532079) (lf 127558852821190) (lf 9663963152)) (node (lf 1318945) (lf 7315497035) (lf 132506990739664) (lf 1425443)) (node (lf 15637749927) (lf 7852433491) (lf 3482023) (lf 123159664394326))) (node (node (lf 783713206245908614) (lf 1499191) (lf 8265136760400524181660) (lf 3457383)) (node (lf 17044376608787) (lf 1679561) (lf 8855486620552901755048) (lf 86871619387416)) (node (lf 6509830169) (lf 1504253957957566534) (lf 134156727894226) (lf 16912449571)) (node (lf 3288703019) (lf 14430134423) (lf 3178789) (lf 15033213024)))) (node (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 11745452199) (lf 51133398278219) (lf 3522875)) (node (lf 10403111059) (lf 1414163272302936090) (lf 15101305041) (lf 3482023)) (node (lf 120407194820755) (lf 1646665) (lf 68726792478797) (lf 102265050841116)) (node (lf 1859747) (lf 132506252353737) (lf 68727329366109) (lf 12214640694))) (node (node (lf 2885804043) (lf 1466419) (lf 53332555817037) (lf 3539279)) (node (lf 30238650343447) (lf 8389107757) (lf 1876195) (lf 3391869)) (node (lf 8117414157133615939724) (lf 7181393995) (lf 9298226494919463764140) (lf 102265185058846)) (node (lf 127005875364007) (lf 102158438020455122562727954) (lf 8658067553) (lf 133053390143546))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 121510733455517) (lf 3342685)) (node (lf 118208171532435) (lf 1433759) (lf 1908841) (lf 9664225296)) (node (lf 53328528793629) (lf 14832738507) (lf 1085497268139327664) (lf 12482723875)) (node (lf 58827831861259) (lf 16443416787) (lf 3375377) (lf 128657222615126))) (node (node (lf 97317584773261) (lf 1396146124410372118) (lf 6510338135) (lf 3260777)) (node (lf 32437673615379) (lf 1876173) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 123705863954585) (lf 1712209) (lf 2007157) (lf 1425475)) (node (lf 3288702989) (lf 14430150809) (lf 3309861) (lf 131956428636256))))) (node (node (node (node (node (lf 1204359) (lf 15704342629) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 14430052505) (lf 3244331)) (node (lf 7674638256168252850312) (lf 450601) (lf 6376087583) (lf 3457387)) (node (lf 50031738707987) (lf 56630687899719) (lf 129207851638955) (lf 10201374744)) (node (lf 123705863905425) (lf 5436416017) (lf 16980549875) (lf 1876142))) (node (node (node (lf 11208351879) (lf 138554572243056) (lf 11208351879) (lf 11208351879)) (lf 7583703081) (lf 12765570287955624935450) (lf 3522881)) (node (lf 14161436819) (lf 12550824091) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 6862900449933387776138) (lf 12101532530700077023240) (lf 139104396091627) (lf 10469810204)) (node (lf 1482925) (lf 1008921229187940496) (lf 14020102025498287898684) (lf 133053121708086))) (node (node (lf 10403029131) (lf 63225878470707) (lf 53332555767837) (lf 3408215)) (node (lf 47830836371475) (lf 139100905971869) (lf 56631493189671) (lf 3441023)) (node (lf 18144022421519) (lf 120410282221707) (lf 62129722499121) (lf 10604027934)) (node (lf 1384489) (lf 120410953375891) (lf 3162371) (lf 827459))) (node (node (lf 2080497675) (lf 958517) (lf 123709890928797) (lf 3514795)) (node (lf 1677910037) (lf 401441) (lf 16175145191) (lf 15369109520)) (node (lf 53328528793617) (lf 14027432077) (lf 1666395641519816786) (lf 15033172003)) (node (lf 129204227498123) (lf 1761367) (lf 3522845) (lf 14630559834)))) (node (node (node (node (lf 1335443) (lf 16241279077) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1745049) (lf 3244337)) (node (lf 3422740499) (lf 1531963) (lf 1843297) (lf 3244397)) (node (lf 85232590957988797898440714) (lf 6912794631) (lf 129758144315562) (lf 131951596797976)) (node (lf 319523) (lf 62128917192781) (lf 139104664576181) (lf 16241770610))) (node (node (lf 7305658333200028598407) (lf 132503030849709) (lf 120960977617098) (lf 3293509)) (node (lf 86321931657363) (lf 4094124085) (lf 1053968771944571042) (lf 3309941)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 139104127639725) (lf 131951865233436)) (node (lf 56628540153895) (lf 63227757764691) (lf 139104597410012) (lf 119859250413626))) (node (node (lf 11476885643) (lf 133603213615283) (lf 105180088500219139439820828) (lf 3539287)) (node (lf 47832447049751) (lf 1135011022429913244) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 10551960966121102950414) (lf 128656552321162) (lf 13577380161131920359472) (lf 131951999451166)) (node (lf 7046832169) (lf 1089988771796639890) (lf 3326211) (lf 16241279043))) (node (node (lf 96216999387271) (lf 16443220149) (lf 139103053717661) (lf 3342691)) (node (lf 10268876937) (lf 680003) (lf 15638257833) (lf 133050571571216)) (node (lf 2214830097) (lf 8707854109071898132620) (lf 134706483716307) (lf 16107044899)) (node (lf 6862972516324592599178) (lf 1540282755446259734) (lf 3473695) (lf 131956025983066)))) (node (node (node (node (lf 1543626759) (lf 128658296356966) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 1646745) (lf 3359035)) (node (lf 5570453523) (lf 11584825526706189451290) (lf 12987084341976450695200) (lf 3375473)) (node (lf 120407060603027) (lf 126458200129735) (lf 68727060930667) (lf 10469269532)) (node (lf 1368227) (lf 132506252353741) (lf 2007273) (lf 117659958689846))) (node (node (lf 900812294652559497) (lf 132503030833297) (lf 120410617757850) (lf 3440975)) (node (lf 1237015) (lf 68723570860085) (lf 860261) (lf 3187075)) (node (lf 103914386186389) (lf 1663051) (lf 132507057627309) (lf 10940039198)) (node (lf 127005338443943) (lf 63227757748243) (lf 1139544861982818492) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 133603213598867) (lf 139103322218715) (lf 3473755)) (node (lf 87421443301511) (lf 1532063) (lf 127558852821158) (lf 11678122000)) (node (lf 18144022470681) (lf 6241787981) (lf 132506990739632) (lf 1425571)) (node (lf 15637815465) (lf 7852499029) (lf 3514795) (lf 14362124374))) (node (node (lf 26940249612303) (lf 3691405351) (lf 9298154428528259072156) (lf 3506535)) (node (lf 32437673631771) (lf 1745097) (lf 1925227) (lf 10200834072)) (node (lf 6509830161) (lf 1504253957957566478) (lf 134156727894194) (lf 16912769148)) (node (lf 4094009387) (lf 118211594469526) (lf 3195173) (lf 15369764960)))) (node (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 51133398278171) (lf 3350935)) (node (lf 12013723795) (lf 1414162721943142426) (lf 15101304993) (lf 3506545)) (node (lf 120407194820747) (lf 5436416071) (lf 68726792478765) (lf 10469531676)) (node (lf 10773348927599370633250) (lf 123709085524113) (lf 68727329235005) (lf 15369420854))) (node (node (lf 5033287691) (lf 32439284441139) (lf 68725987057755) (lf 3162451)) (node (lf 47830836387863) (lf 8389107741) (lf 1908965) (lf 3416479)) (node (lf 8117414155484147122316) (lf 6107521035) (lf 9298240007367613317292) (lf 10603749406)) (node (lf 127005338427527) (lf 120410953392339) (lf 1056893) (lf 138550948364346))) (node (node (lf 1171471) (lf 8929061901273685835922) (lf 139103053766861) (lf 3318163)) (node (lf 118209782145171) (lf 102266796621982) (lf 62129454243913) (lf 117657408552976)) (node (lf 18144022437905) (lf 15906480331) (lf 1990771) (lf 12483584058)) (node (lf 10994520700901422022666) (lf 14295916693) (lf 3244315) (lf 131955757547606))) (node (node (lf 6493974569610265067656) (lf 12282388647) (lf 794719) (lf 3309929)) (node (lf 50029859659795) (lf 125358554317000) (lf 1630361895557480490) (lf 10201096216)) (node (lf 123705863954577) (lf 6510223437) (lf 68727329415253) (lf 14362722390)) (node (lf 7315267629) (lf 15101255881) (lf 3326245) (lf 133055940280416))))) (node (node (node (node (node (lf 1335431) (lf 15705350250) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 1761433) (lf 3309867)) (node (lf 7674638256168252833928) (lf 450585) (lf 778327) (lf 3506539)) (node (lf 50031738707979) (lf 56629748359175) (lf 129758144512202) (lf 15369175064)) (node (lf 725166411895472272) (lf 7584096337) (lf 16443662549) (lf 15436464230))) (node (node (node (lf 13355835527) (lf 138554706460786) (lf 13355835527) (lf 13355835527)) (lf 7583703057) (lf 12765570287405265141786) (lf 3547567)) (node (lf 7748434236364146507923) (lf 12550758555) (lf 106994141352965631956762658) (lf 3539315)) (node (lf 8043618172539877081226) (lf 14027399367) (lf 132507057873101) (lf 15369207836)) (node (lf 1876141) (lf 1080978823225868432) (lf 139104664527069) (lf 138550679928886))) (node (node (lf 13624254603) (lf 63225878437907) (lf 68725987057741) (lf 3424599)) (node (lf 47832446984211) (lf 139100905906333) (lf 1612345848116297798) (lf 3473791)) (node (lf 17044242358287) (lf 129206375243915) (lf 13577380161132188991568) (lf 15369224222)) (node (lf 335911) (lf 133605092909203) (lf 3187075) (lf 15435874371))) (node (node (lf 2080497671) (lf 12685058227) (lf 139103322218701) (lf 3539297)) (node (lf 1677893641) (lf 1441222253529661472) (lf 132506789404873) (lf 126453501706256)) (node (lf 6509830175) (lf 15906611405) (lf 1666395641519816754) (lf 15033720928)) (node (lf 129205167055019) (lf 1540282755446358086) (lf 3359007) (lf 15369715802)))) (node (node (node (node (lf 89070240874630) (lf 16242221170) (lf 89070240874630) (lf 89070240874630)) (lf 12684992653) (lf 1843401) (lf 3162419)) (node (lf 5570224147) (lf 33539064487979) (lf 70925010313297) (lf 3309933)) (node (lf 87421711769747) (lf 127008023060679) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 352291) (lf 62128917192777) (lf 16980549845) (lf 16912859260))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 990912328639266970) (lf 3342661)) (node (lf 99516339658901) (lf 4094124077) (lf 1089997568963535010) (lf 3342709)) (node (lf 85837127663781805736280076) (lf 1712329) (lf 130307900154029) (lf 133051376877596)) (node (lf 56628540137479) (lf 63228026200147) (lf 139104597409980) (lf 123157785346106))) (node (node (lf 13624369291) (lf 133602810945683) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 47832446984199) (lf 1135011022429847708) (lf 128108608643271) (lf 85771570872336)) (node (lf 10805829787) (lf 1679437) (lf 132507057856689) (lf 133051511095326)) (node (lf 11879653543) (lf 1744981) (lf 3350935) (lf 16912449603))) (node (node (lf 96217938927759) (lf 16443154581) (lf 139103053652125) (lf 3408231)) (node (lf 720660063086346376) (lf 811075) (lf 16175145161) (lf 138548129792016)) (node (lf 6509830173) (lf 5436432455) (lf 134706483716275) (lf 16107462768)) (node (lf 8633913990596238000266) (lf 12617996332616565440534) (lf 3490079) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 131956831289446) (lf 2617368583) (lf 2617368583)) (lf 11879702699) (lf 1008923978503880856) (lf 3391803)) (node (lf 12013707411) (lf 1414163272303001642) (lf 106390194929471084095471648) (lf 3408241)) (node (lf 120407060603019) (lf 117661167575174) (lf 62129722712141) (lf 11678220316)) (node (lf 1400995) (lf 123709085556881) (lf 1999080) (lf 119858981978166))) (node (node (lf 1006739467) (lf 132503030800529) (lf 1810525) (lf 3457359)) (node (lf 17044108140563) (lf 68723570860061) (lf 893029) (lf 3219847)) (node (lf 8117288054694580748428) (lf 6107537483) (lf 139104127393965) (lf 11678236702)) (node (lf 127005875314855) (lf 63228026183699) (lf 25636634718) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 6863008549520194945170) (lf 123709890977949) (lf 3490139)) (node (lf 100615985504407) (lf 1499311) (lf 127558852591782) (lf 100065222246416)) (node (lf 18144022470673) (lf 7315628109) (lf 132506990543024) (lf 12214255651)) (node (lf 1400875) (lf 1745107) (lf 3547567) (lf 15369683030))) (node (node (lf 82209907429036952849072136) (lf 3691405335) (lf 9298167940976408625308) (lf 3178857)) (node (lf 50029859676187) (lf 1876169) (lf 1630362445917470794) (lf 11678187544)) (node (lf 88521357631633) (lf 1504253957957533710) (lf 134156727763122) (lf 12215238710)) (node (lf 7315234859) (lf 15101255893) (lf 3227941) (lf 126458870415456)))) (node (node (node (node (lf 4765048839) (lf 133056611369066) (lf 4765048839) (lf 4765048839)) (lf 3288702993) (lf 50033349713947) (lf 3375425)) (node (lf 14161207443) (lf 12685107379) (lf 123709823778976) (lf 3539313)) (node (lf 120409073901723) (lf 7047028807) (lf 68727060930637) (lf 117658213859356)) (node (lf 1417385) (lf 132505178546321) (lf 14020102025498824900700) (lf 126456051843126))) (node (node (lf 2885902347) (lf 63225610018867) (lf 53332555816989) (lf 3277139)) (node (lf 47830433718279) (lf 139100906021045) (lf 1941733) (lf 3359103)) (node (lf 8117414157133615890572) (lf 7181262859) (lf 1974385) (lf 117658348077086)) (node (lf 127005875298439) (lf 133605092925651) (lf 8657969249) (lf 14362001475))) (node (node (lf 17043571204107) (lf 1482805) (lf 121510733389981) (lf 3375457)) (node (lf 118208171532423) (lf 499761) (lf 62129454243881) (lf 119856431841296)) (node (lf 2214846489) (lf 13758980237) (lf 64329148555347) (lf 14362001443)) (node (lf 10994736873683535806474) (lf 1810645) (lf 3293467) (lf 133055269191766))) (node (node (lf 7674566190327676371080) (lf 12282388631) (lf 6510338079) (lf 3342697)) (node (lf 32437673615371) (lf 1630279) (lf 130307900334283) (lf 117657945423896)) (node (lf 88521223381137) (lf 7583965261) (lf 68727329415221) (lf 14631157850)) (node (lf 7315365933) (lf 1843415) (lf 3162407) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca414c2270da9 0x131a415c38708fa 0x1322416c2e905de 0xbf2417c18d0326) (w 0x1b042f34831865e 0x187a419c61f0bcf 0x20cc17348358d82 0x20e60818148906f)) (q (w 0x1eba312c5d70c49 0x12ac269483b8206 0x101620282fc907b 0x20fe0b3847f0931) (w 0x16da420c5e70cbd 0x1afa421c5d90d7e 0x21162db865f0d82 0x1b0430a48478932))) (q (q (w 0x212e2e986729093 0xd64418484d899a 0x213e2eb85f09063 0x1b2a428c6c90b6d) (w 0x214e2f885b70bae 0x11ec0b380cd1071 0x215e158872c90ab 0x1b8242cc1030295)) (q (w 0x3a42dc16702c6 0x183a42ec19904aa 0x67412485f30d6a 0x80c10385ae8493) (w 0x217e424861e8c1f 0x20c2430c5250aa5 0x10c424f886387ae 0x16142bb48658866)))) (q (q (q (w 0x21a63b0800e90cf 0x188c435c6650cc5 0x21be34d863690db 0x199431c48718d8e) (w 0x17462e886108c73 0x3a308c4810e81 0x193a439c115022e 0x21de32f88758d82)) (q (w 0x185a43cc5d50c31 0x21ee2f486178d7a 0x1eba43cc8790cad 0x16f43ff487d8b86) (w 0x22060c0887f8b86 0x1ae2441c5c30fc5 0x1d9c007488590ea 0x1d763ae800e8ecf))) (q (q (w 0x17f417885cf0c5d 0x222636285b6910f 0x222e233846305f9 0xb9a202c3fb0809) (w 0x121c3e8486d90da 0x121c3e9488d8906 0x121c39f488f88fa 0x13042d648918916)) (q (w 0x1acc3234893897e 0xfb444bc5eb112b 0x226e36086429133 0x3a44ec3630b59) (w 0x117417e47598eb2 0x22862668748913f 0x1aea44dc89b0cbd 0x17542f748a38d7a))))) (q (q (q (q (w 0x1f5c3b081aa8bab 0x1d8631482f08bdf 0x229625f84c10b5d 0x1dd640987750355) (w 0x173e0ce85cf0bf9 0x14322fec2d50f21 0x16142ba48a783ce 0x22ae026800e9153)) (q (w 0x125a456c4ab0a11 0x1b0431948af88f6 0xe6c44548b18cbe 0x22d635e86509167) (w 0x21bc2f648b78c8a 0x155a45cc3770bdb 0x212c32448bb8a62 0x22fe44c814c917b))) (q (q (w 0x1cda460c6b30c69 0x184439f48c38916 0x122424287d08c23 0xec43f446118c22) (w 0xacc1588730918b 0xb9c41a86be918f 0x232615e88358b6e 0x232e39782b10f75)) (q (w 0x233638b82bd0f1d 0x1d2a467c755001d 0x234e3a788d18946 0x15ca46ac4a30ff1) (w 0x156246bc4bb0982 0x1ca246cc1cf03a6 0x236e3da874901ea 0x53246ec6650d91)))) (q (q (q (w 0x13042cb48df90a6 0xccc2ac48e1897a 0x1a62472c32f11c7 0x84428648e78ba6) (w 0xea421a48e98406 0x23b6245874291d7 0x14ea477c6b30d45 0x217c14c48f1897e)) (q (w 0x23ce35a85c490bf 0x23d60ce80010be6 0x23b2350c6bd0d41 0x8742ab48ed88fa) (w 0x171c2e2800091ef 0x171e45186968b8b 0x10c20e1c1950385 0x175c30d4697823e))) (q (q (w 0x23e625085068baf 0x12be0cd84bb095d 0x144247dc8490d71 0xe9247ec04d009e) (w 0x23fe2aa85570662 0x1882480c5250a11 0x15ec2d645d38ba6 0x174e2e986988c43)) (q (w 0x15aa481c5250b59 0x116444f4905848a 0x15942898620913f 0x241e34d86848c43) (w 0x24262d9826d0b59 0x1a02485c2450531 0x1acc34146818d7a 0x1a8e2b284f70d46)))))) (q (q (q (q (q (w 0x154a486c5d7052d 0x1ad431e490f8a26 0x1e2a488c6290c7b 0x14542d249139052) (w 0x245e1e18434922b 0x19c248cc5150a95 0x114c17e491b8d66 0x247e1ef82fc923b)) (q (w 0x10c2490c361065e 0xf8417e492386b6 0xfdc1fe82fc924b 0x249e20782fc87ef) (w 0xb22494c32905f9 0x114448e492b84ce 0x188631084f688a3 0x169248ec90709f5))) (q (q (w 0x18a22ecc5d90d72 0x18a6178800111e6 0x23ce11e824311e9 0x672496c39b05f9) (w 0xcbc24f4887910e 0x24c61f085ac925f 0xa62499c4870ef9 0x12043bf49358bae)) (q (w 0xa1c37b49378efa 0x12ec25649398eee 0x24ee23e8780895b 0x125249ec329062d) (w 0x199434e493f90da 0x250e1f185729283 0x1e1a4a2c3c10862 0xfd24a3c4ab0612)))) (q (q (q (w 0x16c43c749498652 0x248e49184349297 0x253624480bd0291 0x17a24a7c2b70535) (w 0x21ec0a549518d7a 0x21ee15981630532 0x254e2e183ff0ff5 0x1b0a4aac8450929)) (q (w 0x16dc2108957916a 0x11e42dd843d12b3 0xcdc19e862892b7 0x257e255857292bb) (w 0x10c4216804f0699 0x14ee1b3853a92c3 0x15aa4b1c5c10b6d 0x193a4b2c4fd0526))) (q (q (w 0x145427b49678bb2 0x84196803292d3 0xcb627285588067 0x226e1f6889b0931) (w 0x109441c89510ca1 0xeac31449518206 0xfb41f380c512d7 0x25ae1d9896a92db)) (q (w 0x133426384df0361 0x25c636385b692df 0x25bc33989738d36 0x42e5865d0c02) (w 0xcf4184848b0196 0x13744b583ef018a 0x13342638377002e 0x1a6c32386710c6e))))) (q (q (q (q (w 0x122c36286c70d66 0xcde19b833d0612 0x25be208840b05f9 0x24b2493c409124d) (w 0x3dc212492d872a 0x83429d49758676 0x195229dc5590aa6 0x13f421086850d36)) (q (w 0xd8c28546558676 0x142e197883105fa 0x52c342c8410931 0x522420c0630712) (w 0x10f4212497781ea 0x108c43b849492f3 0x25f6295850692f7 0x151a4a0c9410cc5))) (q (q (w 0x125a4bfc4dd071e 0x30437b4981870e 0xfac44b814c9307 0x1a163428148930b) (w 0x5224c3c3870a8d 0xe1c3c548999132 0x197c29289898932 0x1afc21e86c10f1e)) (q (w 0x131a4c5c5b712aa 0x192a4c6c66b0952 0xfb446ec5b711ba 0x26464298838931f) (w 0x25524c9c6c30b6d 0x26443bc49958896 0xb0c38b49978e6e 0x10f421f878f1333)))) (q (q (q (w 0x252e21e894b1337 0x252a4cec43d12a9 0x1af4361494b886e 0x267e2cf85b70d76) (w 0x1682317c62f05e1 0x5844cb49a18d72 0x1de24cbc737090a 0x5cc4c549a38566)) (q (w 0xfec3c086f70906 0x269617c878507ee 0x226e06081731135 0x191c206898307d9) (w 0x1ddc2db86c50d66 0x260e3c383090906 0x262c0b0840d0ded 0x260c16c84830e6e))) (q (q (w 0x262e20487809307 0x199432549839306 0x26a6066898e934f 0x1de435f82b30bb1) (w 0x176639b82d50b6e 0x7ac42e49ab9352 0x40c1598934935b 0xb642db87370d96)) (q (w 0x26944c1877c935f 0x240f649838efe 0xdec1b949a584ae 0x26ce2eb86ca9363) (w 0x16924dac5b7053a 0x1de415b829911f6 0x8ec050800f0246 0x1d54439871701e2))))))) (q (q (q (q (q (q (w 0x11641f1878f0aee 0x260c21a842d086e 0xf842b948738a26 0x21cc4c1c4ff11f7) (w 0x184e313861290e7 0x10f44aa81610bb1 0xfdc1fd87810dee 0x11e417c85130f0a)) (q (w 0xbe43c283f70f02 0x26de0b9895487f7 0x8ec12889af0ef1 0xfec49b83e10aee) (w 0xc244d549b98efe 0x262c3bb8513087a 0xfec3be89371372 0x268a1fdc7870efe))) (q (q (w 0x1bda4d1c73705aa 0xc241c3840d1136 0x14943c587870eee 0x2f44cb489b8f02) (w 0x103416c86f70e6e 0x15dc3c0889b04a2 0x226e2c583f90efa 0x1cdc36581031269)) (q (w 0x1de412b82d90b6e 0x16c4155829f04ce 0x8ec3c287551116 0x162c2bb80051136) (w 0x1e3c1fc893710e6 0xa621fdc77f07f6 0xf7c2164873856e 0x124a1fdc98307f6)))) (q (q (q (w 0x7b244dc5471282 0x12ac47d42a98552 0x134a1fdc3fb126b 0x249c3c04983862e) (w 0x265e3c2878b0b7e 0x14943c785bb1315 0xfee17c83fb132e 0x1b524c5c3870925)) (q (w 0x1d40a9821d0106 0x197c249407580ba 0x16dc4d5c6bf0d82 0xe1c3c585b91373) (w 0x10f423c89bb8f16 0xbf4295878f0a4e 0x258a4dec78507f6 0xfb432586650d92))) (q (q (w 0x20e2325c7770182 0x1de439b85f1017a 0x1b2c16882d90c4e 0xc2437b85b70c96) (w 0x127c3be841302a6 0xd9c2f8c48307fe 0x1e1c3c585b906c6 0xbf4295878f0a4e)) (q (w 0x26f43c0878507f6 0x1bdc05e898e8c97 0x13415446c98826 0x192c216877e8553) (w 0xfec17e836706ba 0x26b44d2464b8f0a 0x134c26a802b036e 0x144413581ab09da))))) (q (q (q (q (w 0x192c25585730af2 0xfec17e835d0a5e 0x26ea1fdc7850eaa 0x11e4295878f087a) (w 0x258e1eb82fc8c97 0x192e1fd87850c96 0x1e0234cc9730d31 0x149c4b1464b8c96)) (q (w 0x192e1fd87850c96 0xdda4b9c30907cd 0x18d424c854b00ea 0x1b04359865f0d2a) (w 0x11ec1f386430c8e 0x3340a44075870e 0x16ec18480748c6b 0xdac3c5852b0f1e))) (q (q (w 0xf0c3be878706c6 0x149c28983a90f02 0x192c3bf83c105fa 0xf9a03ac78507f6) (w 0x24cc184864b91ba 0x14ac3c785b9131f 0x1df41d4878b124e 0x1e141fd807507fe)) (q (w 0x149c49349a58f0e 0x1d43c289a51377 0x26963c2896280eb 0x162417e852f0355) (w 0x7b428849bd87b6 0x13b40db84d4937f 0x16241258574836f 0x258e29589629383)))) (q (q (q (w 0xe4c0a980870da9 0x1af43308493092a 0x11e421e859f0d76 0xf2445584328727) (w 0x7440e783930efe 0xdac26a85110372 0x13b41ae836706c6 0x16144de82fd0f1e)) (q (w 0x1e143aa857b07b6 0x1d425583fb0a26 0x136c1f884d28373 0x144c1e583871136) (w 0x12ac0dc8575014a 0x262a0e8c3fb00ea 0x108432786c10cbe 0x14f41038511066a))) (q (q (w 0x11e421e81d105f2 0xfec1d487850832 0x16643c580750956 0x1444154843283a3) (w 0xbf41ae83670a5e 0x15d43bf84ab0782 0x1d425581b903a2 0xfec4b1878f0f16)) (q (w 0x260a0dcc7550f0a 0x26f41e584ed000a 0x1d4255875507b6 0x1e141fd83ff0832) (w 0xaa61eb83ca83a3 0x10640e88575014a 0x1e041ff80750956 0x7b20dcc3fb0372)))))) (q (q (q (q (q (w 0x1444219804d054e 0xbf41ae83670a5e 0x1d540dc877f0782 0x1d425583fb0f0a) (w 0x74631582f08373 0x11e41c9c3871371 0x171c2cf452f887a 0xac18b462b8a8e)) (q (w 0x1986269864f89aa 0x136235dc34b137d 0x1aec00183170382 0x13a40d5824b049a) (w 0xf6c2ba84ab0cc2 0x149c17e83c1077e 0x1e143aa81b90a52 0x1d603a84ab07f6))) (q (q (w 0x16ec3c589bb0f01 0x1d44b1878f0b72 0x268a03ac3fb0f0a 0xa5c14e81b98206) (w 0xfee2c285ac853b 0x2552297c52f0f15 0x10dc237871702d6 0x14bc3c7816b87f6)) (q (w 0x1d423c84070dee 0x1de2297c78505fa 0x14340eb82a7129e 0x124c33186650c32) (w 0x1c5c3c7893b070e 0x10b421b845f113e 0x1dfc491834301e2 0xbf403a848d0a5e)))) (q (q (q (w 0x1e02297c78b0f0a 0xfea297c52f07fe 0x16fc3c787811116 0x26aa35dc7850b72) (w 0x226e2db838708f6 0x11ec3c588ab887a 0x10dc44d493b8efa 0x253e3bf8343085a)) (q (w 0x1e1417e847b1276 0x176249dc77d0f16 0x128426385410d92 0x17c421b835b0a0e) (w 0x1acc338830906f6 0x1aec3c385b70d8a 0x1de22a0c0750f16 0x1cdc14e85d985aa))) (q (q (w 0x25ac1f780cd04f2 0x131c26684dd035e 0x141c28684a103ae 0x15041b98335067a) (w 0x186c32386710c6e 0x1b1c31386b30d36 0x1dec2db86cb0d8a 0xbf41a787830ea6)) (q (w 0x1e0418489330eee 0x14bc3be87851276 0x1e1c03a878b0d76 0xd0c229842c8be3) (w 0x17c44b1c77f0d93 0x1e1417e893b0f02 0x1d43c586bb0a5e 0x24dc44d87808be3))))) (q (q (q (q (w 0xfec21b889f08ce 0x1e1417e85f10f1e 0x1e2c35d852f0efa 0x19744c645f180ea) (w 0x44b585cb09ba 0xfb419e83b3002a 0x190c415837707ce 0x199436086750c66)) (q (w 0x11ec24986630cbe 0x22aa319c3870612 0x11ec03a878b0d76 0xbf423d894f0efa) (w 0x1aec297877d0f0a 0x1092321c0750f16 0x32c4b6895d0202 0xf9c1f683b30756))) (q (q (w 0x191c36186bd0ca2 0x1b52328c6c50d66 0xdec1c5849f0306 0xdcc25083368cc7) (w 0x1a6c11d86370af2 0x1cdc3bc86c7135e 0xb6416885410b6e 0xbf43c187530ef6)) (q (w 0xc2449985f104e6 0x1df43c286430f02 0x1d43c586bb0a5e 0x190c3c089630f0e) (w 0x1e0219bc78505fa 0x227c233877f0c66 0xcdc3c783fb086e 0x15743c187530ef6)))) (q (q (q (w 0xbf41a7878709ea 0x1aec297877d0f0a 0xbc219bc0750f16 0xd0c216452f8c5a) (w 0x17c62e982e68a83 0x120c20389b70ded 0x1602319c43d0b76 0x168c32e82650d5a)) (q (w 0x194417889a30c5a 0x124c1f383810756 0x120c3c187530ef6 0x1ae432f843d0b76) (w 0x1acc32386bf0d82 0x724271462d8d8a 0x16da321c4c7099a 0x18cc3be83090c5a))) (q (q (w 0x1e1c1a7855d0b76 0x18b63c282fd0906 0xa8c1a3820103d9 0x19462bc85070a12) (w 0x1a6c36385bd0b6d 0x194425084c70ce6 0x136c1ff877d0612 0x1e041ca85530aae)) (q (w 0x1d43aa84830c5a 0xcdc3c282fd0f0e 0x154c27881aa8c5b 0xd6c1b0826711d2) (w 0x16141fd85770b5e 0x1d43aa862d0f1e 0x18b619b878505fa 0x18c1ba88b1092d)))))))) (q (q (q (q (q (q (q (w 0x3dc4cc87788ca3 0x8042ab46738206 0xa9c026836103da 0x14343aa8923085a) (w 0x244417846bd8686 0x18b435e877e85e3 0x1d43c282fd066e 0x1e3c21e89b6866f)) (q (w 0xf7c20683fb0dee 0x1de2316c2f9132e 0x8ec0eb82a3053a 0xcd44d88552853b) (w 0xa74263850d09b6 0x1a6c30d86710c6e 0x1b1436386270d66 0x18b418485b70d96))) (q (q (w 0x106449b87870efa 0x199432b462d80ea 0x1a6e1ef83fa8c6f 0x1a6c3c785bb0c59) (w 0xfe4493878100ea 0x15cc25082f90f0a 0x18b619b85870aee 0xa641f680bd1345)) (q (w 0x189c359861b0c8e 0x1de42db86cb0d8a 0x10c437b80f1054a 0x186e11d83df081a) (w 0x186a22cc45907f5 0x1df418489330b7a 0x16da30dc78707f2 0x186c3c746479366)))) (q (q (q (w 0x1d4316877f08b2 0xcde19b85870aee 0xa6222cc4db098d 0x1441a5461b8c8e) (w 0x19c2316c5090a0e 0x16b43c746479182 0x108a338c437087a 0x16b234dc5b712ae)) (q (w 0xc241b946b39116 0x1afe184882a8d7b 0x1b0e150820303d9 0x1982362c06310f5) (w 0x15cc363c3ff0b2a 0x25e243dc3370956 0x1ae432b85a30372 0x185430c86c10cca))) (q (q (w 0x11e4151829d0ef2 0x24d419b41b9887a 0x16cc0dc878e853b 0xbf41a1835b0efe) (w 0x1e1443d8781053a 0x1b0c19a85730af6 0x12ac2bc850700a2 0x1d5403a8337115a)) (q (w 0xa7627285528373 0x16cc3c785b90f16 0x23ec17e835b06b2 0x15e402886c30f0a) (w 0x22b428381b90eaa 0x6e603a83370956 0x52a19bc8710b6d 0x22e40a5461580c6))))) (q (q (q (q (w 0x26940dc465780c6 0x12b60cd84ac8d83 0x70212dc19904b5 0x13042c941c1832a) (w 0x12c60cd84b08b27 0x7ba0f6c19703d9 0x66412e41ef832e 0x9660cc825884bb)) (q (w 0x14e212bc19904ad 0x12f42794539897e 0x14f625f853c89e7 0x77a361c5c112a5) (w 0x170c41f41df831e 0x138625a84e08eab 0x160a271c4b509c5 0x12e42c045838972))) (q (q (w 0x6c60c681b08b03 0xeea291c4b70a45 0xbb41dc43bb85da 0x7760c781dc8773) (w 0x129a0d9c18d0365 0x64c25244a78326 0x12a60c984a8894b 0x25e241cc4851071)) (q (w 0x644124483f88f2 0x21c6175895c8493 0x210243dc5c3127d 0x11e44ce48418916) (w 0x22ae176896a9137 0x25ea342c47f0d09 0x122c32b447988f2 0x22e62de88c88caf)))) (q (q (q (w 0x22e5c5cb0001 0x172400045cd8b9a 0x17262f9819c8003 0x6722f9c5f50339) (w 0x17e40ce45f58bee 0x6762fd819c8bef 0x16da192c6310649 0x19942f145b78d96)) (q (w 0x179631385e48bc7 0x17fa2fcc6b50cd1 0x1ad430145fb8d6a 0x17ce35b85f28bff) (w 0x2301c6b10d51 0x1ac42fa40018d62 0x74635881d08beb 0x17da313c6930cf5))) (q (q (w 0x19742ef45f78d26 0x172e32e85ca8bbf 0x1822297c65d0a5d 0x18742e646098c3a) (w 0x6560ca800e8b9b 0x3a0cdc19b001d 0x6640074197832e 0x187639a800e8333)) (q (w 0x6aa007c76f001d 0x2c0d54007800e 0x3600681aa8017 0x12920d5c2ef094d) (w 0xbbc25444a585de 0x6ae25981aa894f 0x129a252c4b30949 0x12ec25844a78966)))))) (q (q (q (q (q (w 0x12c624486348953 0x2102318c48512a1 0x16ec44d463582ca 0x199624489a88cbb) (w 0x192a334c8bd098d 0x19ee0dc864b8752 0x1acc349c5bd0f1d 0xe542a985950f0a)) (q (w 0xc2433d86bb0f16 0x1e1c03a89370efa 0x22d44c9467b8d82 0x19ee1ff867a8d53) (w 0xddc36a80631345 0x21bc1bd83970536 0x264c4b8836d0c2e 0xa9c3bc81ed040a))) (q (q (w 0x10cc0eb804d01e2 0x16f41a1850d08a6 0x24cc2b686b30f1e 0xd0c3be8507128e) (w 0x1d43c2867b0786 0xd2a102c6c10372 0xa9e02882fd0782 0x69433dc1bf04ad)) (q (w 0xf2c18981ed09b2 0x1ac605281990546 0x14435886c70ae9 0x22b4153834305f2) (w 0x12ac28387850372 0xf2a102c20500ea 0xa9e05281990626 0xa62358c33b0d79)))) (q (q (q (w 0xdec35846b58c2e 0x1aee07c88728d6f 0x1af610284ad0ae5 0xf5c3c282fd07c2) (w 0x662360c78505fa 0x2532363c00b000e 0x5e437b87370206 0x1dfa365c1530302)) (q (w 0xcec21347358906 0x1b2c35b849e8edf 0x185c35d871708d2 0x21444c9886f0baa) (w 0xcec4ac46b792e2 0xf2c05285748d97 0x12b435e83ff1083 0x1af610286c105f2))) (q (q (w 0x1aca439c3670aad 0x1e3c3c5889b8a62 0x230610e82e6917b 0xaf42d148c98ab6) (w 0xd0428e84f69223 0xc1429788ab033a 0x71c14181af098a 0xfac13d83ed0756)) (q (w 0x184c12887770182 0x16dc3bc8681134e 0x1bdc35b899310a2 0xffc209877d126e) (w 0x1dec3c185790476 0xd3c3c384ad0ea6 0x8143c4877f0d82 0xa0e35e85850f1e))))) (q (q (q (q (w 0x152a1a0c6990a95 0x1dda262c2e70ba6 0x2f4060873705b2 0x21444d383eb0ba7) (w 0x1df449b86998dee 0xa0c1d483ff0826 0x1ade2c286928507 0xa62141c6bd0506)) (q (w 0x47c3bc86bd8566 0x185c2ea894d0e6e 0x24cc37b899310a2 0xffc209878f0efa) (w 0xd6424f81530b0a 0x15e421680f10476 0x114c25689230ae6 0x24de07a8298926b))) (q (q (w 0x263c3be493b8562 0x1e1c49a83a90786 0xa0e3608283040a 0x1e142e085bd1179) (w 0x1b0414186b78d6e 0x1ad635a85e88507 0x250a360c0391155 0xf6c2bc48bd87b2)) (q (w 0x17b40a543db8aea 0x22dc213493586f2 0x250e3c28926927f 0x154c2ac820d11e1) (w 0x25a44838970928f 0x14e24a7c7890f16 0x254e2d889518422 0x109215dc2bb0b9d)))) (q (q (q (w 0x110407c85a5110a 0xc043144885856e 0xacc2f849578616 0x256622089748be3) (w 0x2334220896712e9 0xf2a4aec5990e2e 0x60c24f4963813e 0x25ae234839712cf)) (q (w 0x1cda262c38b0989 0x22143bc82d512ba 0x24e24aec33b0252 0x18c39b82d90826) (w 0x25ac36a833706ea 0x257438b84690cc6 0x1e2c28a89430676 0x52219bc2050f12))) (q (q (w 0x20dc41c466390a6 0x24e416887790566 0x24e241bc6f7017a 0x20dc39b895d85b2) (w 0x14ec10e849f02a6 0x1df427284130ab2 0xa0c2cc82050f0a 0xcdc1ff8943072a)) (q (w 0x3400388ce866f 0xea42bb48378016 0x198a4bac23b12db 0x19ce0a980bd0ce6) (w 0x13124bcc38b0a95 0x1cdc0be86d51052 0x104c0a986f70ce6 0xd8c155878b093e))))))) (q (q (q (q (q (q (w 0xfec2d885130a62 0x1e3c233877d0b0a 0xcde1ff8943066e 0x2532262c1d9110d) (w 0x139429d467381ee 0xd0628a83409053 0x1e2a4bdc9131069 0x44c39b49838aa6)) (q (w 0x5c4173894d119a 0x104c37b498b81e2 0x1a7c312884f1316 0x1e2c48985150a96) (w 0xd641ca86d50866 0x114c3c4837b072e 0x23344bd469f8f1e 0x23360a9817d02f2))) (q (q (w 0x244e07883a90861 0x1cdc05e894d07d6 0x21442ea89a7119a 0xf54443498b82a6) (w 0xa6c2d285a103b2 0xb443bc83010566 0x22541f482890516 0x17a42f586171146)) (q (w 0x1dec3c180bd129a 0x10cc1d480f10ea6 0x262c24f43e9885a 0xfa449c45eb88a6) (w 0xd74219814f0e6e 0x17ac27285530a26 0x127c0a984130dee 0x1e3c229834f0d3e)))) (q (q (q (w 0x214c4a643e98f12 0x1cdc0be897a8bd7 0x1bdc0a980f10bd6 0x10cc24f82ab0826) (w 0x14c41ae83630b62 0x1df41f483fb0b0a 0xcdc3bf845307fe 0x8164a18283040a)) (q (w 0x233c06f831307e9 0x10b41a288c30236 0x114c49983c31246 0xa0c4a182050e6a) (w 0x1e1420482fc840b 0xdca102c2050d6e 0x144c2ab428385fe 0x1aec2b18422866f))) (q (q (w 0x144c28343e98b46 0x1a7e103853c8ac7 0x144c2a346b78a22 0x14bc33e46bb8b5a) (w 0x13dc48386488e6b 0xcec18484a307ce 0x214c30a48c38762 0x148428f888690a7)) (q (w 0x47408d88ce8a3f 0x148628a8546823b 0x163c499c9530b59 0xea419a842c9287) (w 0x18e41f78373129b 0x254e4448851112a 0xfa622080f907d1 0x194a4c5c26d0b65))))) (q (q (q (q (w 0x136c2a9465391de 0x1d5443b8426931b 0xb643bc87370206 0xd6c283487785a2) (w 0x265e1bd8552931f 0x267627b81f70a45 0x21ea41bc785106d 0x1c5c10e89a582de)) (q (w 0xd8423782ab0aae 0x26a629885ad0b5e 0x266e21b899b0b65 0xf9c210836f0925) (w 0x214444a88b510d6 0x1dda4d5c8891326 0x26be16c8779048a 0xbf24d8c3b11355))) (q (q (w 0x24c2236c46d08de 0x5cc24a49b387be 0x26f64b284269377 0x26fe18784e709a5) (w 0x26fa4e1c30f09a5 0xc9c2a949bf8956 0xcc42aa49c58656 0x14c43c749c78aae)) (q (w 0xf3c1e982fd0b3e 0xde24e4c5130f0a 0x21c42e284250072 0x129c1f684cd0036) (w 0xdf429787610cd6 0x22d431c886b0926 0x264c42888951236 0x26ac1d583b31112)))) (q (q (q (w 0xde21d9c7870612 0xc2e18583ed002a 0xde427e83090355 0x273625585069397) (w 0x162e2c583bf0ae5 0x106e1f3841b1055 0xd461aa835106e5 0xdcc01e80150b99)) (q (w 0xbfc26949cf86ee 0xfb404783ba93a3 0x273c32049d387ce 0xf9c1f6808f0776) (w 0x1d4273883c811f 0xeec27b87888777 0x6ac4e982ff06de 0x14bc3b0866b0c7a))) (q (q (w 0x1e1c3bd87830702 0x23a0d5c78d0a26 0x274a1ddc3810602 0xf040dc42f185e2) (w 0x10c2320c78505fa 0x27c46749cf8226 0x2756172854a813f 0x113e0e88659089d)) (q (w 0x159c2b280950771 0x149c1a18506812b 0xf1408b88ce8cb3 0xfd24ebc42d0866) (w 0xd7c03f40d981b2 0x8437b817f080a 0x2d42e683f5016e 0x52c0a4805d00ca)))))) (q (q (q (q (q (w 0xdec1c084910c5e 0x1d4c3bd87830f0a 0x112c38b8443088e 0x36437b44058022) (w 0x12641b9816105fe 0x233c31a86d5080a 0x44c02781150e6e 0x10b4218833501e2)) (q (w 0x112c38b84370786 0x10162d3855281b3 0x354089806b02a1 0x5d437b87170daa) (w 0x1cdc0a9817302de 0x136419584d493b3 0x26364c684c693b7 0x18a24d2c2b11349))) (q (q (w 0xd6c31649dd80ca 0x21824efc4ab139a 0x278e19789e18666 0x279621980a30799) (w 0xbe422983430d92 0x27a6496849e93cf 0x20f24f5c2b31069 0x241e549ed8652)) (q (w 0xea41f349ef8696 0xbcc273894693e3 0x10c41d4856893e7 0x27de19a843293eb) (w 0x24051834d0865 0x15321a6c961079a 0xbf24fcc38b044e 0x155c293840d881a)))) (q (q (q (w 0x16dc31282e7043a 0x10324fdc7850566 0x22ba4fec4330686 0x1c5c30c844b10d6) (w 0x27f407881130532 0x1e1416c8777048a 0x1cdc4fd837b1346 0x24e2457c73712ba)) (q (w 0x22bc39b82d9082a 0x1cdc2ec878d0f1e 0x21ac24c45d98f02 0x24e61c38846915f) (w 0x1e042ec895d8f16 0x47420a89fc8bb3 0x1e140b989d90dee 0x35404f49fb8e6e))) (q (q (w 0xd241ba805d02a2 0x44c2188433066a 0x5bc0b987170dee 0x25c4437809f82a6) (w 0x17624fec78b070e 0xbf22ecc78113f6 0x1c5c22f845b082a 0x1e140b9816f0dee)) (q (w 0x117c22d82fc93f7 0x10dc4fd895488b7 0x14441b3869e93f7 0x27ec2ec469f8a0e) (w 0x100c17e45d98f02 0x17d430281de93ff 0x72c14081f31403 0xa5c14c82e7007e))))) (q (q (q (q (w 0x264c2db86170c4a 0xb643bc8777048a 0x1d4c3c189a305aa 0x1e3c27a87370f1a) (w 0x5cc20386f69407 0x211424b4a039406 0x1764501877c908b 0x20c421945d98f02)) (q (w 0x164410482c90226 0x16cc2a985550b1e 0x1e14292890309ca 0x1cdc4ae8a0385aa) (w 0xbf446089c6940b 0x141c2c782ab0686 0x1e1429289030b66 0x16dc43586251312))) (q (q (w 0x1dfc50284af10a2 0x1cdc50189fc9183 0x5bc4cc81ec93fb 0x141c28483490406) (w 0x27a4ccc5250b66 0x21bc4cc878b070e 0x23044fe84af12e2 0x1e2a04fc77f0e6e)) (q (w 0x23061bd838713c2 0x21ac460816f092d 0x227c230871710a2 0x1e142ec809f086e) (w 0x155204fc77f0f02 0x73c46c835911e2 0x4740e08433033e 0x134c26a82d90056)))) (q (q (q (w 0x1cd427045d989ca 0x1cd62ec895c89c3 0x91414c89130ad5 0xb5416c87790eee) (w 0x13da460c7371346 0x185c460459b8b36 0x128c444899311de 0x1dfc39a88c18f0e)) (q (w 0x1e343c787890e6e 0x1cd604f84a90f02 0xe1c3c585d91181 0x244e3c787890e6e) (w 0x14544b888e713a9 0x1cdc2ec87890f16 0x1e2446089130f1e 0x1dfc3c687350f1e))) (q (q (w 0x1cd604f84a90f02 0x2364460c02b0381 0x139426a84d305b2 0x257629885ac9227) (w 0x159c1d4857b12c2 0xb544d749998ad6 0xea419a86209347 0x2662310c4310866)) (q (w 0x128c44488ef1346 0xe1c3c589130f0e 0x134a489c78906f6 0x211a460c4d51182) (w 0x1dfc254878d1226 0x14e427885969227 0xb14108835d106e 0x15a42bd85b10b5a))))))))) (q (q (q (q (q (q (q (q (w 0x10c421987170752 0x27644d1811d02de 0x1e3444488ef0e6e 0x1cdc3c087351226) (w 0x1e2a04fc09f0efe 0x1e141bd83871052 0x1cd621b8954823b 0x1dfc3c089fb013d)) (q (w 0x233c1e2893c813f 0x244e26984d50056 0x244c27f88630aa5 0x1e1421884330692) (w 0xd0c17e486389ca 0xca41f883f9085a 0x134c26a802b127a 0x20c41f085969227))) (q (q (w 0x26663c284ff0aa6 0x26be29383990aa5 0x28c1eb89ff0799 0x1b544d78999085a) (w 0x218c48980f10c6a 0x1b563c0878509ca 0x1e2c431c3870ea9 0x214443587810daa)) (q (w 0xed406283ee8dab 0x266627782fc9227 0xeb41c0837d13b9 0x244c1f3837306f2) (w 0xbf24eac3090616 0xf9a4ecc40307f2 0x1df418489d5129a 0x1e0c3c2865913b2)))) (q (q (q (w 0x1e1c3c687530ef6 0x51424c494d895e 0x21bc184895306ee 0xe1c428886b12e2) (w 0x1bdc0b08498828b 0xe1c0a2877d080e 0x1b543c3894d0f16 0x214444a886f10d6)) (q (w 0x27c3c0888912e2 0x13ac4e141458efe 0x253622184928dab 0x254e26983290cc1) (w 0x1bdc206c4150819 0x21ac0b384949387 0x154a4eec43710a2 0x27743c049e18a4e))) (q (q (w 0x10b20a2c09f028a 0x23a42d949dd93ca 0x21ac3aa49e58a5a 0x12624fdc38710a2) (w 0x8741bd886d90da 0x15542a981670556 0x27f629284e50b66 0x1cd24ffc9fb0f15)) (q (w 0x1cd6230871702b6 0x10c20e6c1cd09c1 0x233c1e284e1822a 0x112c38b89d7068a) (w 0x134c189878f12aa 0xb9a467c4a909ca 0x58446749d78566 0x254c4ec84070dee))))) (q (q (q (q (w 0x233e254878509ca 0x1a542a384db12a5 0x58437b84071086 0x1e2c28a8939070e) (w 0x1e3c3c484a9119e 0x15fc1208566919f 0x1e0c30485cf03ba 0x15f42cf46098ea6)) (q (w 0x137c304862f0886 0x13e42a3854b03e6 0x145419f833912fe 0x1e0c3c5894f070e) (w 0x1ae434a84a30ef6 0x1a0444488ef1086 0x25226fc7891326 0x190c184836f0b36))) (q (q (w 0x14bc3b0867d0c7a 0x25541c0837d0886 0x210c32f84a30932 0x1a0444488ef1236) (w 0x137c29f81671326 0x1e0c3c788cf0f0e 0x1e043bf878d0ef6 0x2560a28789013e)) (q (w 0x137e4d3863913a9 0x14c42cdc8310aa5 0xfc44ec83f9085a 0x182627284d312a6) (w 0x1aee26d85950d75 0x27fa467c5910b2d 0x1802304c7850c12 0x72400d81b10b96)))) (q (q (q (w 0x244c33283ed067e 0xc2426f84c7099a 0x128c3a9877b0f06 0xf44317401b934e) (w 0x1942b283810b9a 0x12644aa80b9016e 0x59c331814b0af6 0x1d4c3bd87830b5a)) (q (w 0x21442ea88430cbe 0x26220e4c88911de 0x3c40e481610a62 0x101c310834f0dee) (w 0x1a0400d877d13b2 0x264c32f891b11de 0x128c42188511112 0x1e1404a86090f0e))) (q (q (w 0x27c3c0877f0f1a 0x2560a287890952 0x47621b811d1371 0x6c37b84070ef9) (w 0x22244aa891b02c2 0x1e3408e878710a2 0x25439a84370f12 0x27c3c0877f028a)) (q (w 0x2561a1897c8037 0x27e2c882bf0b61 0x172408ec5ff03b9 0x22244778564828b) (w 0xc2425184588393 0x176410e87870ab6 0x5e438b88cd1172 0x1e3c3c488891236)))))) (q (q (q (q (q (w 0x248a22cc49f02a6 0x5241f580f10752 0x116426fc737017a 0x20c41ae849f02a6) (w 0x1bdc229840913ba 0x269c2ea84a90826 0x1e1449389e710a2 0x6c1ff877d0efe)) (q (w 0x136c26944598f1a 0x5f4464897a8bb3 0x165415584df02a6 0x127c2d685b302a6) (w 0x11644ee883106ba 0x214430f85d5134e 0x114c3be86f71086 0x249c20483ff0826))) (q (q (w 0x6e3c2877f0036 0x16ca22cc3350ac5 0x17c42a644df858e 0x158e19a850e8a9b) (w 0xe1c28a855f0c55 0x1b2c19d878b129e 0x1e243c6801b087a 0xfc28d86288be3)) (q (w 0x13f427b830d0606 0x13943c384a3098e 0x246c340883f0be2 0x264c1d783b70c6e) (w 0x1e0c36588511112 0xcec3c687530ef6 0x136c00d843d0f12 0xb1416388368a37)))) (q (q (q (w 0x76c1db85cc8be3 0x266c3178779137a 0x1dec3c1843b0872 0x13dc28984fd0ea6) (w 0x134c1bd82828c13 0x1df2141c78b0aa6 0x1e34310c9b10c66 0x16c2315c01b087a)) (q (w 0x10dc21f87170be2 0x1c5c2f885b48e6b 0x151c21b843f0a26 0x1e2c34a83870726) (w 0x165427284ed1086 0x18ac3c7801b09b6 0x218449089fc9193 0x23243c289fb0f16))) (q (q (w 0x1e2a466c62b0f1e 0x253e1bd838710c2 0x101c37b8173108d 0x41c314497b929e) (w 0x109c04580cf0602 0x269c31b83eb07ce 0x10ec21c856b0d4a 0x254c1d889b10942)) (q (w 0x1ddc3bc897b0efa 0x1cdc16c89a305aa 0x1d4c3bd8783119a 0x18ac3c7878d0036) (w 0x14dc14140cf9192 0x6dc17f88371056 0x1e144ec88cf09a6 0x18e4464862b0f1e))))) (q (q (q (q (w 0x23244a9428390a2 0x156229bc0cf0952 0x20ac1b9878b06f6 0x135446082ff039e) (w 0x18e429b828309a6 0x232406784a910a2 0x15ac3508992819f 0x1df44a983b10942)) (q (w 0x233439b89a312f6 0x6c067833b0f12 0x2324315878f0f1a 0x10f431040cf8f02) (w 0xa0e3c6801b0f02 0x14ac37b86711375 0x1e043c289d9080e 0x165400d88430cbe))) (q (q (w 0x25ca29bc2830f1e 0x18244dd46218762 0x1e3c263830d0606 0x1e2428d833b0946) (w 0x197c3c084db0a6e 0x23bc48d86371086 0x1bdc4c986811112 0x269c310877d080e)) (q (w 0x6c067878710a2 0x5cc24c451b8f1a 0x1e04141878f129e 0x101c37b88430cbe) (w 0x21444d386210efa 0x1e3400d80cf0f0e 0x26ec3c0451b8a36 0x101c37b88430cbe)))) (q (q (q (w 0x21444d386210efa 0x1e3400d80cf0f0e 0xc3418186088a6f 0x1822315c4a30676) (w 0xde42668381002e 0x1e3c29b862b06e6 0x1e2419d84a30506 0x246c47786810a36)) (q (w 0x22244c986390c6e 0x1e04067878710a2 0x1a62067c78d0036 0xffc3be83b10826) (w 0x6e00d878d019e 0x1882067c92d13c1 0xfc40dc428391ba 0x20f4255832912a6))) (q (q (w 0x14de1bd85568a37 0xfea304c3c90af1 0x18ae275807513be 0x1d434cc89f07f5) (w 0x8d42ad47798f0a 0x20de19789f28ab7 0x16c243bc38710ed 0x2ec0a448c98422)) (q (w 0xd9c1ae842c919b 0x25ce22e83fa929f 0x25ee1e1894f13b1 0x1c5c34e816f115d) (w 0x1e2c2f883870d76 0x1e022f8c4e509da 0xdf436046338c66 0xc2c41f83790702))))))) (q (q (q (q (q (q (w 0x18dc184833b0926 0x1e2432f8639134e 0x6e442188510f0e 0x1d4c3c1833309ca) (w 0xea41c9878b0036 0x10f4319877d1356 0xc6c1d9469d8f02 0x1e0c27a81b90a36)) (q (w 0x6c2ae87530ef6 0xc6e3c089ab0752 0xfc01c866b1395 0xe041be88ab0a5e) (w 0x1a04249830b107e 0x197c31c89a70c6e 0xcec42188511326 0xeac34e831b0f12))) (q (q (w 0x10f4319877d1356 0x15743a9877b0f06 0x26da1d5c7810036 0x197c2ea863901b2) (w 0x101c37b884310a2 0x6c1d5877f0f02 0x212c47c84c681b3 0x1e1c18483e70c92)) (q (w 0x19041d48343139a 0x1d63bf81b900ea 0x15ca1d9c3870a41 0x1e1c256830913e2) (w 0xecc3c584e50a43 0x210c4288695134e 0xccc2ca80750f12 0x6c1d5878109b6)))) (q (q (q (w 0x23a03ac0d90efa 0xe4c31c89a70886 0x18ce1c3830910a2 0x6e420a85d30ded) (w 0x23741f383ed0752 0x6c28d87870612 0x174e03a80d90efa 0x152c22383bb0399)) (q (w 0xecc3198393129a 0x1a5432f83870a2a 0x21444d386391086 0xbe44a7859a839b) (w 0x165a1d9c961085a 0x124c21b83b30ada 0xf9a1d9c77f0f0a 0x13dc221836f1392))) (q (q (w 0xdf42a985130356 0x254c25083b306f6 0x1df42ae8787106e 0x23a0d5c7890f1e) (w 0x243c2cf436f929a 0xece1bd88430d72 0xdf41d9844305e1 0x15cc2bd836f0702)) (q (w 0xc2425683e70752 0x7343c581ab0986 0x1ae431c89a70d02 0x210c42889930cbe) (w 0x1df403a85d30f12 0x1e0c3c783ab01b2 0x6c2ae87530ef6 0x5ac37b40758f02))))) (q (q (q (q (w 0x1e144ec84070a56 0x36600d80750f02 0x12840b5c84b098d 0x2941f385750c92) (w 0xea41eb83cb0612 0xccc31581b90f0e 0x6ae3be858509b6 0xc6c31c89a70835)) (q (w 0x1e1c184878110a2 0x1d420c81ab0a36 0x6e606c877d0036 0x6e421b89030f15) (w 0x1d42c281ab0636 0x106406c877d0036 0x6ae199859681b3 0x161406c877f0ef2))) (q (q (w 0xe4a06cc01b00ea 0x1394276878b0e6a 0x6c03a85850f02 0xe4c4d4878a8373) (w 0x6c03a85850f02 0x16140dc8596839b 0x95a0dcc01b00ea 0x14c40d0878b10ee)) (q (w 0x1b2c338894b0e6a 0x15cc2ba83a9078e 0x1e144ec81b9095a 0x6c03a85850f02) (w 0xbc606c87890676 0xbc43be81b90a41 0x1d42c28851134e 0x25ca0dcc0d90036)))) (q (q (q (w 0x270a178c9d912f6 0x1e140e6895502e6 0x17c42cb41cd8f02 0x1e040e684370b62) (w 0x73600d80750b0a 0x12b4184864b0ae5 0xbc43be81cd0f0e 0x161406c81b90efe)) (q (w 0x1d600d878500ea 0x1f206cc3610aad 0x14cc2d741b980aa 0xbf429883fa839b) (w 0xdbe1e0889f0637 0x8121d5c8410ae5 0x6e00d8075081e 0xbf203ac2b707d1))) (q (q (w 0x81c0f643b38a4e 0x8a42f9860a8777 0x15ac131858287d3 0x250c17e42638aca) (w 0x227c49882fc8837 0x148622d84328a37 0x173a2b6c2f508e5 0x5322cdc221044a)) (q (w 0x984124459f819a 0x14bc35685808493 0x17c61ad891e8ba7 0x154a1dfc3bf11f5) (w 0x26cc17e460b86ba 0x20e2315c52513c6 0x99c12b4633819a 0x182e30589468c83)))))) (q (q (q (q (q (w 0x192e2a389410931 0x1382338c321098d 0x269c35244e18792 0x16b41b189508d3b) (w 0x13b42cb46a58b62 0x1aee1d883ea8d5b 0x2612360c3b107cd 0xa6a38bc0bd0762)) (q (w 0x114c4ee473590f2 0x18c23a9c92707fe 0x170c3c046318176 0x1e0e49085ac8ef3) (w 0x222a349c6930035 0x16b241fc49f081e 0x249c2ca849d0a56 0x6c2e0878a893b))) (q (q (w 0x188425186688f17 0x12743c387890612 0x1e342a984db09ca 0xffc10285310efa) (w 0x20fc3c2840f124e 0x6c3bc877f0f0a 0x249a24ec78b0d26 0x12743c28693872a)) (q (w 0x127600d87790f16 0x154a3bcc5d70535 0x25823bfc2fd06ce 0x6a3c3c2fd07ae) (w 0x17044c147898b86 0x27741ae85ad0b2a 0x249c1ff8409040a 0x1e3c22a8785081e)))) (q (q (q (w 0x1e0400d849d0b7a 0xd644ee478b8f12 0x81449383ff0812 0x1e3c22a878b065e) (w 0x1e143c487810b7a 0x154a00dc49d0036 0x127629885ad0b2a 0x16a3c0c3e10b25)) (q (w 0x3e4211478586be 0x43e08787588f13 0x16923c5c4ab0a21 0xcec212478f856e) (w 0x43e088810e9083 0x21de07d80ff0b99 0x21e615c82650b45 0x22ae234846505f9))) (q (q (w 0x22ea457c43f1349 0x2c3ac48bb8732 0x1b5a46ec79d001a 0x1c46e48f98712) (w 0x243e10c84d691bb 0x24c61f083d70ae5 0x24c24a0c2db0e71 0x28c21649438956)) (q (w 0x2f445f49478866 0x10240678926917f 0x25460da84d49297 0x258a29bc5130a6d) (w 0xcec27e496387ae 0xec449f862092e7 0x23763ce88dc927f 0x16ca4bdc5c310a1))))) (q (q (q (q (w 0x1ada4bec209041a 0xbf235bc9cd0956 0x250c4a989838666 0x217430449858956) (w 0x16242ba46098eb2 0x8242ab485d849a 0xa1c20387029313 0x2636425898c9337)) (q (w 0xe924d1c9690ffd 0xf7c21849a586b2 0x9ac12b49a985fa 0x15e24d5c5790ae6) (w 0x9ac2bc49b18786 0x15e24dbc3c30ae6 0x26de1e189b704ae 0x7024d4c9231351))) (q (q (w 0x26e626984d903a6 0x26ee158816d05cd 0x26a24cdc99b0f31 0x266c44749499292) (w 0x141a447c8ed05b2 0x223a1ddc5110776 0xd9c239488f88fa 0x15a2476c5b10b5e)) (q (w 0x136c26449bd848a 0x272635085689387 0x272e17784b311e9 0x96012802709b1) (w 0x1352013c8e505f9 0xad414b49d589ca 0x23941d9423d847a 0xece25187ea856b)))) (q (q (q (w 0x154a4f0c4a30acd 0x27641d549f189de 0x14442d884bf0852 0x15d4151829f0a12) (w 0x165a14fc5850ae6 0x95c0d484299306 0x15cc052829f1307 0x95a14fc5850aea)) (q (w 0xd6c133850f0542 0xa8629585ad0b5e 0x2941508931053d 0xa7e2c285750ae6) (w 0xa8c28484bf0851 0x15d42b980a51306 0xd7428842a19262 0x1b1441244298a12))) (q (q (w 0x143e37587b90e9a 0x89c32b854d0ea1 0x1b322a6c5c10716 0x153436886dd0bd6) (w 0x195a2f5c8910b82 0x1b6439d86578716 0x54c28785eb0d8b 0x10cc040849f01e2)) (q (w 0xa9c01984171122 0xb6c26c82ff0626 0x65c0f68025037a 0x95c0d281a10476) (w 0xc5a019c0a50546 0xc0f489b907e2 0x1b7433286d68bd7 0x2204362854d0da2)))))))) (q (q (q (q (q (q (q (w 0xcc07781530a1e 0xa417f82690476 0x8404083131122 0x4940788025042e) (w 0x6f426c82a70866 0x6940f682db032e 0x17ac05282a304ae 0xd741b5852709e6)) (q (w 0x684179836706c6 0x29421482a304ae 0x1364279402589b6 0xfc410b821b0aae) (w 0xd1c1ac83ab03da 0x165c01285070686 0xa8c12b81a1034a 0xa7c15082f30852))) (q (q (w 0x24c42ba8573014a 0x223c1ff8890804b 0x16fc1c3864a8053 0x20606683ea8067) (w 0xa861a184530865 0x1ee43a680f50e59 0xa9e29485088547 0xd1e2de85c11049)) (q (w 0xde2287c38706e9 0x261a2a6c8170612 0x24342db45eb8b7e 0x172c303464b8566) (w 0x1d72440c1dd0d8b 0x1d763d9800b000e 0x1d72486c5570f45 0xc243a4475d801a)))) (q (q (q (w 0x1c005861c9307 0x261e3a3800d0e8e 0x15644f9c36311e1 0x276c18b49fd8aaa) (w 0x280e25584d893ff 0x16b2502c4ab09a9 0x14b428448c99192 0xbe41d24a0783c2)) (q (w 0x282e49685589413 0xdca506c5250aa9 0x16142d74a0f8676 0x284e251879e9423) (w 0x25b229cc3670a71 0xbd423a496d8af6 0x16c223ac92f05e6 0xbf229cc5af0a72))) (q (q (w 0x261a1cbc397073a 0x8b44c3439d840e 0x227c2394a158462 0xf8c23683611116) (w 0xa9e0f082a6942f 0x282250cc2c70b5d 0xc243214a0985ea 0x8d411b89868c87)) (q (w 0x14944c589029437 0x16bc50b85b29317 0x28762728554942f 0x16ba4c4c5331311) (w 0x11ca15fc591057e 0x4a4246841907be 0x287c4458742943f 0x227c23687410e26))))) (q (q (q (q (w 0xd9c3a3855909de 0x248250fc2bf013e 0x153c4674a218e8e 0x27c15f8a21143e) (w 0x24842028596813f 0x1bca202c4f10e8e 0x1d1c298840d050e 0x265c24c4a1f8e72)) (q (w 0x1234447862310d6 0xb9c10e85548c47 0xb0c389816f0c46 0x170c50f85b30556) (w 0x188e20284f105a2 0x1d0c49383950939 0x261c20287470c46 0x14942d7409f813e))) (q (q (w 0x1d1c44d8926880b 0xa2c18288868c47 0x212c27c84c703b2 0x25c44aa83550d02) (w 0x5a42e188471326 0x24c416288d30e26 0x1cfc37983cf0b62 0x14c44ec840d05fa)) (q (w 0x1ccc3a385ad0a26 0x97c26d87450e7a 0x13bc3118743111e 0x1654481874b095a) (w 0x22ba182c4e50e92 0x1c4c17e853111ee 0x11b449083df0e82 0x223c3a18305113e)))) (q (q (q (w 0x13bc2ca89870c46 0x27c39d874709e2 0x156450a8736813f 0x5d42e1886c860b) (w 0xaac49680290e86 0xdec3a38a171366 0x286c2a886d1065e 0x165a1e7c305043a)) (q (w 0x155429882fd0b1e 0xc141978747079e 0x27e04f88cf013e 0x131a182c39f05f9) (w 0xb142d843cf8c8e 0x2944ec82a88aa3 0x13fe27f835d0aea 0x27b2311c43d0e81))) (q (q (w 0x13b426a46478666 0x84409e871290db 0x144c29e88850426 0x141e548858ea2) (w 0xf1c30e4317862e 0xd0c18b48878626 0xd2430e489b85fa 0xe72457c9ef0792)) (q (w 0x198421489cd09da 0x221c19482fd1136 0x16242c384ab0e8e 0x6d44d681ec873b) (w 0x261c27684d50056 0x94c30e48cf8956 0x165426a88c10056 0x10a4467819f03c2)))))) (q (q (q (q (q (w 0x16242c3874705fa 0xe7419484ab0af2 0x15d412580248057 0x226a467c4ab073b) (w 0x95c16b83bb1286 0x12ac2b98575014a 0xeec12880248777 0x29430e8311119e)) (q (w 0xac2b98575110e 0x22b2015c4ab0e8e 0x6dc4c3852d0c1e 0x161414f85750496) (w 0x13fc2b943118956 0x142428883490e8e 0xeee255802b03ca 0x10a41dd85871251))) (q (q (w 0x92c0db898703ca 0xeee255802b0e8e 0x95c4d684291251 0x12ac3a385870b12) (w 0xeec01580090006 0xeee25583bb004a 0x22ba27fc1e90e6d 0x144421482fd061e)) (q (w 0x15e401580030e8e 0x13fc25583bb07b6 0x27044c3402b8056 0xc0f481e51372) (w 0x20f425584d903a6 0x6f430e43bb8056 0x15cc2ba81ed014a 0xeec0d2858910ba)))) (q (q (q (w 0x13fe255802b09b2 0x294307c67b0c39 0x19ec2ca85748cf7 0x13fc4c381e30776) (w 0x20f425584d903a6 0x94c4dc467b8056 0x183e26c860f000a 0x78c307867b0af1)) (q (w 0xeec27f898703c2 0x20f425584d903a6 0xb4c12b41e38056 0x920ddc1a50376) (w 0x20f427582fd0b0e 0x12ac0f184290056 0x13c44243bb8e8e 0xeec128873b0c1e))) (q (q (w 0xf041ee888d0e82 0xf6c1df85730376 0x13ac17e8587117a 0x1d3429e85b9034a) (w 0xac26c883d0e8e 0x144419a84290a12 0xc443a884ab03c6 0x6ee015883d09ca)) (q (w 0x161c188c4eb05f9 0x20f43a380a50ae6 0x12ac0f184290056 0xf6c18841bb8376) (w 0x20f40f184290376 0xae3a384ab0056 0xb3a093c04f024d 0x25c20ddc2cd034a))))) (q (q (q (q (w 0x96a0f1c4a3109a 0x96e1358571014a 0xb3617a82f9074d 0xb3e1d486370f11) (w 0x25ba188c36b00b5 0xf8415a43bb85e6 0x15aa15ac9fd0b2e 0xefe1d886bb0d3a)) (q (w 0x1d0a1eec1551199 0x13fe42d86d102ea 0x16ca307c58d0aa1 0xe1c3d1467b8a56) (w 0xd641b1850c8d3b 0x16c41b189248e6f 0x21361978921142e 0x1d621fec3fd08a1))) (q (q (w 0x258a068c0d101aa 0x11c3c243f387e6 0x34606b80d0808f 0x246206bc5bd13ad) (w 0x3436347858b72 0x216e2dc89148d8f 0x1aea040c4890101 0x120c35846bb8902)) (q (w 0x185624586148d63 0x253242ec48312b1 0x121442c447b88f6 0x1886241862090b3) (w 0x19ca442c4891225 0x12242cf467382aa 0x221e23f897a8b3f 0x272a019c47d0065)))) (q (q (q (w 0x16fc4c0488d8326 0x174e25c85d29137 0x2202141c4830505 0x120c32a4881831e) (w 0xc2e243830a8cab 0x147a1c9c5bf0725 0x120c49f451f896e 0x21e62de8878915b)) (q (w 0x22fa242c4850e2d 0x10243a944898912 0x1c400180728e2f 0x1c62df897e8007) (w 0x1b02039c5bb08f5 0x11f4287447b8902 0x1b0623e889a8a1f 0x1b2a1c9c47d0725))) (q (q (w 0x16f44f5447d8906 0x192e2de864a8d97 0x20d23a9c4871185 0x1ecc3ae489b8562) (w 0x1ece21b84308ebb 0x193e41e84ab0c9d 0x1252457c4a30991 0xd641a548bf90d6)) (q (w 0x233625f862c9187 0x233e25e84bf0aa9 0x14f2469c3091035 0x16c247bc5090852) (w 0x27fc26c49138592 0x1f8c35d87d2922b 0x340cd49198ffa 0x249625d80070016))))))) (q (q (q (q (q (w 0x1bb20cac00d0329 0x7d40a2493f8716 0x25661e18572929b 0x171e42d85c70f09) (w 0x247a3c2c59b0c5d 0x1eca48fc3f50652 0x25b42d147b38752 0x210c31b86b90846)) (q (w 0xcdc2d0496390a2 0x25b618484cc866f 0x1d2a047c309011d 0x25ee3a7802b8056) (w 0x25fe0068007032d 0x23024c0c0f50e41 0x16142cb499789ca 0x272e19d87e2935b))) (q (q (w 0x1bfa4c0c1031301 0x1d9a4e6c0cd0176 0x275e005800d000e 0x4fc09c804500b5) (w 0x3e4081871280b7 0x27b62418a0e93d7 0x1c6a3b7c4830edd 0x2f43ca49ef81ee)) (q (w 0x275a4ffc9cd0df2 0xf0c4a447f58fea 0x24d6245893493af 0xf72507c5b912e1) (w 0xfc0ef43dd81ea 0x14f250ac2970532 0x9940ce436b86d6 0x26f250dc4b9038e)))) (q (q (q (w 0x3d430d49bd8762 0x95a50fc73f1122 0x9442bb4a218012 0x84c106808284a3) (w 0xaee15c82ba9447 0x174a512c59b0d5d 0x1684223844304ca 0x18ba513c51510b6)) (q (w 0x2554223c4470886 0x1c451382b90b36 0x145442186950d72 0x994512858080e3) (w 0x134c193866084cb 0x198648384f8864f 0x8742aa82751385 0x25c4365864b1096))) (q (q (w 0x128428084ab0fb2 0x1f740eb85bd0aea 0x59c23f87db0f2a 0x289607f85c49387) (w 0x894121829b0b92 0x1b2c32585d70442 0x1d7c3ea87bf0b6e 0x59c23f82b30b7a)) (q (w 0x440eb89c30f2a 0x289e27285969387 0x13cc2ab837b108d 0x11fc0b385970666) (w 0x155a514c1a10b7a 0x249c20784f3072a 0x12ac51487d30b2e 0x1cfc3eb87db0a02))))) (q (q (q (q (w 0x148415441a18342 0x1343eb859709d6 0x7bc256800900a2 0x15d42bb81a109ea) (w 0xb2c13681bb042e 0x192a0d0c2030b32 0x104c3e941bb88fe 0xa1c37f81bb03df)) (q (w 0x6843ca87df048a 0x6860eb873f0f56 0x9c404c89c310d1 0x1f6c2bb81e904be) (w 0x13c449c87dc8133 0x16f404c85ef0b2e 0x59c23f87db03c2 0x6ee0da886c8133))) (q (q (w 0x19c47a426d8956 0xa6c0a681fd01fe 0x175c12182770b42 0x192c36585d50d72) (w 0x1efc44388430b6e 0xacc2de875f0faa 0x9c6140816708fe 0x16242f781c503ae)) (q (w 0x7843ca80990af6 0x91432540998fb6 0x1e5423f80990fbe 0x104c37f409983ae) (w 0x2643e98795050e 0x75c32540998e7e 0x7163ef82451122 0x78628a8661141d)))) (q (q (w 0x13ce0f08a270fb9 0x13ca280c7790b6d 0x12b425081d71122 0x68404c857509ea) (w 0xa1413844f38f56 0x15ec0eb879504e3 0x1ae410b83368ef3 0x224415985bd1086)) (w 0x19bc7d7125a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(1,95668115996815),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1080944184179867760),(13,1425502),(18,1099011915513610422),(19,1085492868750606512),(20,1294431),(21,1094501713648107550),(25,508966138500882464),(35,111611974123661),(45,544755279439118145865691332752),(56,11693407050409668341437099385671997733120621428768),(57,12987070831177098764368),(58,63145348290971402350547985950191345693),(64,1540278906819895327),(71,465561775529117577133050980314447247589410),(74,1139539913509396685),(76,291312946634063577663065622214476774948923),(79,1139543208419901470),(103,72846451646456524242059469),(104,716156463526002742),(107,1441220604195110944),(108,1085497267401105584),(135,6715331001493094449206),(142,1751932143837470730),(147,8043694749126906568850),(162,247605539200120032794440384522),(181,1914087023150121030),(202,68915413320611904489603206),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(208,35560682723230297072670006977154228310),(213,1999049),(216,1324087979945549830),(217,1324114368224616454),(219,127008761110697),(220,53199119357155448965939336),(221,127008761045161),(224,819750800968704134),(225,1035927981531660455),(226,599227662854971546387062677559),(228,4722888963654916227154),(230,1139544862318100653),(232,14647165200672710262850),(238,1342104577746755594),(239,1342130966025822218),(240,4612194984015730294826),(241,38689869460746878073749542),(246,837765199746654346),(247,117658012614742),(258,133605763907758),(286,11585118260682304167978),(292,34458075451054093767082002),(296,1099011913835569335),(299,837769598330101906),(300,1089973376620331187),(301,134704335896755),(302,1089973376620322962),(305,112443752373284640605765714),(306,35365286590338448249724962),(310,1094503917570875561),(312,4340745175253706640309989513969695),(321,576523981134979159),(334,132506990731472),(335,1139544312159944886),(336,1058469622188712090),(337,8855274911783164182555),(339,1085496717980590253),(340,119861130453138),(346,76171219033845836348260524),(349,15089999657227509891106),(351,139104060137653),(358,131955691233424),(359,129665079103057033033113629),(376,1139544311690125527),(386,8892357580805304320145),(389,1540414696841625607),(392,1067447679351627914),(395,8043744303020015943879),(397,76473524293737987429793992),(402,15200585535083281694728),(403,1044962122311319761),(406,132506654998704),(411,328069590590126724192547119349767391068219),(416,38690238422652149052342320),(419,16913399937),(422,73148646153823890047664332),(424,1504253958830006342),(437,1135039063398908045),(439,76473524293737987362676936),(457,7584096348),(459,1026944424327389329),(462,1099011915513610421),(469,9003105606939157643476),(473,8634058074443668545626),(476,12470404365078758055954),(477,125359426707609),(479,34760233299147434435690518),(487,1508763056686776390),(493,133605831123122),(494,86441664356074460052430873),(500,277328793864097631546246447120),(505,14631461015),(507,125359426822348),(509,139104530301148),(510,1026944424931451095),(514,1139544862318485692),(518,15302492313),(525,76473413581748347780825288),(532,129207784546474),(547,123315045737123898500644930),(551,2515266406971510306941989988876316),(552,1026944424931451080),(556,129207783759947),(557,1026942225773822109),(566,1139536064882999453),(570,9298172442926029996188),(572,38689205310399632243949594),(573,1540294300586926150),(574,576519582350270546),(578,34759975013172765759053838),(580,3210048738393644539918),(590,1139543211641536717),(594,194620672491619),(595,194621209395299),(596,16242262243),(598,15705358563),(599,16242229475),(600,10551929453568162258970),(610,145657470096019569166547312004427082432546),(623,1139540462862180509),(624,1094495670428213395),(625,1621357445551554600),(633,332155969756104131048657323759657727008854),(639,123155906691105),(640,4722789854223926640666),(645,8670996659617572462762),(647,1504264404458881038),(653,9335115476168116633800),(655,2535581007851665260734022372622370),(656,8412701696994047139994),(657,13429788193594314162220),(663,14942313105852063088706),(667,132502963200081),(668,9335151511563211866284),(669,76171219020335037466517712),(670,1135039063399170220),(672,1058466873409683661),(678,827016490277817630130642173966),(680,1139544860908757149),(685,8892393620597372199057),(689,1062978719843696715),(694,8265136760399987286172),(704,1675403390463148084),(705,1675407238955171892),(709,1139544311555875029),(713,1135041812513849524),(717,15089945614031377539106),(719,10551929453568162258958),(731,28992077918),(738,14351864145614343323654),(739,37783101309053563100954672),(740,14315123789751604543522),(741,14942159955973048975366),(742,15089733908562725388294),(743,15089887040847405711394),(744,3449143),(745,35365286459720864111280180),(746,3514655),(747,3547451),(748,127008761233513),(751,3318043),(753,3514653),(754,3547421),(755,3383583),(757,1657386792527921249),(758,2744607),(759,963869287847886934),(760,125359158288584),(761,14499591230488700059682),(762,14647165183078376472610),(763,14794739135668052885538),(764,3187043),(765,3186983),(766,100066228912182),(767,3186987),(769,3252597),(772,601707171482019217629267410998),(773,9298244509318241714379),(775,1139544311152943261),(776,119861130018911),(777,3547447),(778,1288047087694594065),(779,3416379),(781,4722789854223926706202),(782,711649014735487006),(784,1540294301392265303),(785,8043492053604476100638),(786,3547457),(787,3285353),(788,2028448957264014187361744988487686),(789,1139543212648333516),(790,1062978719844090060),(791,15052993570294320398402),(792,227808473021290068920909422617),(793,86441553801713007995387935),(794,576514080697958417),(795,3514715),(796,3514703),(798,3187027),(800,851282596369686674),(801,891425031278863905493223137352),(803,133606435250377),(805,563001634427650090),(807,8966176093294126874824),(808,2596388618048186500220581025406993),(809,3039579),(810,3948044635120968810538),(811,4169279430226541232145),(812,1085496717980950733),(814,68725987041312),(816,1914089222441812010),(817,4722789838828884672534),(818,576508585757302815),(820,1544791853705740358),(824,13208332681419164295238),(825,10551947485558790660121),(829,1139539913106628796),(832,3416427),(834,38689205256323997699883030),(841,132506453811409),(843,990912328639144095),(844,9335147005764158841032),(845,4722789871818260496410),(846,1080963972637270070),(847,9298240006267967611082),(848,3416435),(849,35063092006408789468790858),(850,9335151511563212128465),(852,23287824478),(854,16376455337),(856,12322906983029065572432),(857,9335151509363786260680),(858,1292566082363998234),(859,76171292834334579537576138),(861,1540294300586926102),(862,1414199006430904346),(863,12322934004627232448586),(864,1585329197751697440),(865,16107888769),(866,11031450212346624032774),(867,1026919683100868776),(868,1058469622188753101),(869,563001634427633696),(874,127008761372873),(907,1089996469250515146),(922,1562782060006162458),(923,129206643695786),(937,4243237584543737929815),(938,193520556703775),(940,819735405792378934),(942,837768498281513018),(944,14315123807345938333762),(947,1008886590141939808),(951,1558304301049856026),(954,1135006073687965820),(956,4969720246243907538566855013130271),(959,72846340947973834312122568),(960,138554908754100),(961,1139544861982884049),(962,2292159898610742275262896285294626),(963,8634103168172088197320),(964,104575551798932480008347677),(965,1094503917571096746),(967,114852675792881974466011165),(985,120406858768467),(1018,1008905284121591904),(1044,76171219020334487710703824),(1045,1504264404458881094),(1046,196819561537603),(1047,196819561537571),(1048,125358554357963),(1049,2629919),(1050,576512433376854048),(1051,1135039612953878729),(1052,10551947470165694996502),(1053,8264979067335235330075),(1054,1094503917638443206),(1055,1139536065151500448),(1056,12765628835850359627802),(1057,27717009502),(1058,4722803383716721328160),(1059,576514084926259232),(1060,3383611),(1061,3481959),(1062,139103523446972),(1063,3547423),(1064,28723642462),(1065,4722789838828884672529),(1066,86441775180671684450902047),(1067,1080949679992578107),(1068,10551947470165694996494),(1069,14020088508102268911676),(1070,12765709907790410276893),(1071,1445688469694595098),(1072,1139543212648366288),(1073,193521630584863),(1074,8412728728488691105946),(1075,139104530088114),(1077,3514721),(1079,3481935),(1080,247615514018863101733507317766),(1081,1085489020191482032),(1082,3383643),(1083,123615100291544634567647238),(1084,208915598639157),(1085,3579091739246187642912),(1086,123157785616442),(1087,16913268865),(1088,19949416044135956002979846),(1089,123159933100122),(1090,12618090908207934595091),(1091,28723388447),(1092,28186771550),(1093,1139536065151606984),(1094,29922832695026112912244742),(1095,1835103),(1096,14362591327),(1097,16980418780),(1098,3449175),(1099,2810143),(1100,28412966809682179250143254),(1101,4722789853673432547357),(1102,1139544860908986573),(1103,1139536064883155144),(1104,108207347069405839422177310),(1105,3416445),(1106,16980418748),(1107,1062978718233223343),(1108,139104530219186),(1109,1026944424931295389),(1110,4243215057748434173978),(1111,13208386729564038815782),(1112,2892111),(1113,9335137994166656278737),(1114,3416411),(1115,2842967),(1116,563001633689305117),(1117,1139543210634641553),(1118,133605831188693),(1119,15827882929327721644064),(1120,8560329705972183711912),(1121,119860794843274),(1122,8486484121853924925523),(1123,138548934582331),(1124,139104597278893),(1125,1089973374874959933),(1126,1058471821681836236),(1127,16175112368),(1128,8633787858466026315806),(1129,1135033558256771143),(1130,8634085096041432768608),(1131,16309330130),(1132,132505111175335),(1133,8486340030308973068315),(1134,819754099772031030),(1135,4722789838828884639758),(1136,229),(1137,132505111437488),(1138,16174882992),(1139,3481969),(1140,129206173802669),(1141,120410080493651),(1142,76473561110659443088392348),(1143,3449203),(1144,1135037413930401964),(1145,16616688732438838669006218255830958086),(1146,2028404384168011861222355525255174),(1147,9298240006267967209642),(1148,819734303528853558),(1149,133605831123154),(1150,129207784136843),(1151,8892393616199057277072),(1152,1139543212648317098),(1153,1139544862318485724),(1154,13651108582383788974135),(1155,3481963),(1156,139104060407989),(1157,11585073225236054728730),(1158,8707800051580771631158),(1159,1044962120431968431),(1160,14020102025498824769565),(1161,76473561092627450245251228),(1162,1040455773099180166),(1163,1094495120404332698),(1164,103372086810108647520862230),(1165,3449191),(1166,1914089222441615402),(1167,8412710711340798935190),(1168,15302631633),(1169,120410617782426),(1170,124806650757288),(1171,15302664396),(1172,125358554316999),(1173,851282596168302748),(1174,1085492869623087313),(1175,123709823721632),(1176,16309305557),(1177,9335151511563212128460),(1178,2730433392477196206094),(1179,11584825526706189361181),(1180,576522881220722720),(1181,1414162721943052317),(1182,14362927238),(1183,1089950282312196177),(1184,100067302621214),(1185,133606435250389),(1186,1094498968963555482),(1187,120960977551507),(1188,8412701704141543784598),(1189,1085496718383677665),(1190,247606446115881701447854997514),(1191,130306826453197),(1192,1044962122311000233),(1193,127558852821206),(1194,576514084926357536),(1195,2028456387322249135360833805762570),(1196,1099011914909573335),(1197,563003285842837578),(1198,1139544862318362829),(1199,1099011915513651410),(1200,1053963273782313164),(1201,4929066279031579845472555744329754),(1202,7505387856700126030729720984199195),(1203,1013430876397346961),(1204,13356005721448725102666),(1205,123708816728209),(1206,1612345298024849446),(1207,125359426732185),(1208,28455207006),(1209,1630361895557619754),(1210,134156726722611),(1211,86441664356061815668711446),(1212,13577380161132188532753),(1213,1040418382992457758),(1214,139102986313901),(1215,8412526040113959207050),(1216,981870484633411611),(1217,1035914781552861214),(1218,8966176092744169734348),(1219,810742502202261534),(1220,1139543210836074669),(1221,1139543212648267957),(1222,128457260727661745998151750),(1223,1062978719844114637),(1224,38689094625413994817773590),(1225,27918336094),(1226,4722929486155688968221),(1227,8892371099298955641000),(1228,1085495618603483340),(1229,123159732207712),(1230,7383693401798483610300883088785451),(1231,4722929496601989464156),(1232,15200693646216236204092),(1233,896344759033901351275193958474),(1234,1008921229120831632),(1235,3514711),(1236,1026941125658214554),(1237,8966135548799832473746),(1238,16980533480),(1239,1085496718383489169),(1240,1094498968963571890),(1241,16980476117),(1242,4722789853673566847002),(1243,73450582456316567458594962),(1244,8523413684433464967302),(1245,11806492700365230940177),(1246,111829918476942290041921591),(1247,8966203116541158547657),(1248,133605830877365),(1250,132506990485703),(1251,132506990485680),(1252,1878064824006098994),(1253,1008926170479853643),(1254,963853886832238615),(1255,990912328638914717),(1256,127558852821063),(1257,846853145309238580850876645446),(1258,132506655146150),(1259,8966144560948835467414),(1260,15302582476),(1261,127008761258150),(1262,8929215044004330766538),(1263,8966180598543021744346),(1264,13651113095330943262770),(1265,139104396075209),(1266,1139539913106604205),(1267,8929282601297611768013),(1268,8892357587952868163744),(1269,711654509138894875),(1270,1504261105521393734),(1271,6862891406993494630427),(1272,132506990543049),(1273,1135037413930442924),(1274,111833755868118619438080050),(1275,120960977158219),(1276,1657395039200673809),(1277,576522881220722719),(1278,9298244509318241452204),(1279,963870386016215063),(1280,262473513392650549699564290058),(1281,1094503917571063974),(1282,1094503917638443174),(1283,1139539913509036205),(1284,123159598211216),(1285,8892375604000980631728),(1286,1139543212648366256),(1287,233104854622302),(1288,139104530301116),(1289,8486321992267675230262),(1290,94911671576630870917136428),(1291,9335115476167445512380),(1292,1139544861982433437),(1293,1819518573841014818),(1294,132506990731440),(1295,529886094106771360936133804061),(1296,837769598330101899),(1297,8744693534779314937998),(1298,963137300016918435382201303046),(1299,16376537319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae4434c8911085 0xcdc3ee85150b42 0x1f4c2c382b30b7a 0x68404c873f0ef2) (w 0x714279857b0f56 0x1f4204cc7ab0f2a 0x59c32e850d0686 0x104c20687d30a4e)) (q (w 0x1cfc14386ff0fae 0x223c4fd87d28343 0xa1c37f85bd0826 0x1f6c39f81a10fba) (w 0xd0c28641a18f2a 0x181450a41c58a4e 0x175c36581f30bea 0x1f4c2db864b02ce))) (q (q (w 0x16f43af87d5111e 0x25ac4b743378566 0x1de636e871f09e7 0x111c1148391108d) (w 0x1c42fa85cf0c1a 0x1ae436581d90b46 0x1f4c421816704e2 0x1d7c3ea87bf111e)) (q (w 0x104c3ec82b30b7a 0xa1c37f85750af6 0x1e5425682850502 0x9c639f855d09ea) (w 0x8cc36e83890ea9 0x1d521c8c4e50ab2 0x1f721c8c39106f6 0x221c435839110c6)))) (q (q (q (w 0x136c01943918fa6 0x1bfc20983908067 0x1cfc3ca8271050e 0x18fc1dc42718342) (w 0x159c2b585f70afa 0x1a840ec80fb0206 0x16f44c9864b0c36 0x5c46f43b98566)) (q (w 0x3ec44680c904f6 0x59c30981db03b2 0x16dc325861b0772 0x1d7c3ea888f0fa6) (w 0xee612282b30b7a 0xa0414386ff0826 0x68413887df050a 0x1cfc3d587950132))) (q (q (w 0x5643bc87d28133 0x1bfc3eb816702c6 0x40c30d41a182be 0x9c639f87d10c22) (w 0xf2e2bc83db0795 0x1bfa04cc2db0131 0x1b763ca863f850e 0x237a3bcc0c90b89)) (q (w 0x17242e280c900c2 0x1b2c111821f0502 0x1c411447db8b7a 0x1f6c1c8860d0fb2) (w 0x3ec07f83370bea 0x186c0f982850502 0x1f543df86cb0c96 0xacc2de87950ebe))))) (q (q (q (q (w 0x8ec23f848d0aba 0x7bc3d5873f0132 0x1c636e873f0342 0xa0420983b9066d) (w 0x1c43ef86dd050a 0x26411d87950e7e 0x17ba038c2db0f56 0x283204cc2c5058e)) (q (w 0x16142d8422989d2 0xe361c68784866f 0x16342d6854f1359 0xee64e3889e8723) (w 0x103429280d91205 0x161445484e5095a 0x1f4206cc7d7135a 0x153e07881030866))) (q (q (w 0x12b22c6c8690c3d 0x13b420685ef8a56 0x1f5c45489ad07f6 0x170c23c45f58132) (w 0x15dc3e981030752 0x11842d4846b0fa2 0x11e639f85f5086e 0x1aa421183a910cd)) (q (w 0x1cfc3e881030c22 0xea434d45f58b86 0x169c508460d8aee 0x1f4c08185c30c1a) (w 0x118423587d10c22 0x1eac23c8337086e 0x11e603887e10e7e 0x170c2f3865f0929)))) (q (q (q (w 0x1b72306c7d31072 0x1634173447988f2 0xb241c887dd0b82 0x8743d5871f0562) (w 0x1c43f0833712fa 0xcc4d6439188f2 0x16b428980d90fba 0x161403887e10fa6)) (q (w 0xe4420980710fc2 0x17d420a889e8067 0x36621b87d70fa6 0x3641c8c4111115) (w 0x1c43f080330fae 0xce3ca863f0f56 0x171206cc3d30b05 0x26d406180c90076))) (q (q (w 0x11e6081883910b2 0x10320f7c5c303dd 0x1f5c30d854f06ba 0x7bc3ca87df048a) (w 0x3c44fa454f8b5a 0x9c44c9861b0d42 0x1cfc2a7857b03de 0x1eac3ca87df048a)) (q (w 0x9c603887e11122 0x175423c82850b91 0xa14446447990a2 0x52c06180c90076) (w 0x10c40788663136a 0x15a41d484790fa2 0x214435085d50ace 0x1d7c3ea87bf1326)))))) (q (q (q (q (q (w 0x15ec0f787df048a 0xaac15782ad0b62 0x1e543d5889104e2 0xcc39f80710fc2) (w 0x1f7c1228a1e88f3 0x16c22a7c2b10f2a 0x17ba2b4c26704d6 0x26b4206857309da)) (q (w 0xb1404c8257014a 0x9c42c283fb0b62 0x1c423c87e10fae 0x16c4108892a8133) (w 0x1c7c2a7858507f6 0x1c423c87e10132 0xc4204cc1ef0f56 0x4e409e85b502fe))) (q (q (w 0x28404b81a504d6 0x97612e82590012 0x4f40bf82130621 0x2405080970272) (w 0x16cc2b7825b1356 0xac438f825d0b62 0x1eac23c80990556 0x1f7a04bc0710fc2)) (q (w 0x1eac11d82450066 0x1ad41ee40338f2a 0x25c31f409981ea 0x22fc30c40978f2a) (w 0x1f4c08185c30532 0x2244230846b0fa2 0x217a12dc4370e7e 0x7bc173425d81ea)))) (q (q (q (w 0xdc2e241ef843a 0x25dc0a580c30192 0x1154308403781ea 0xdc2e44271911e) (w 0x178c2ea812f03f6 0xa1414082990c32 0x1d7c3ea87bf05ce 0xde07a84370f2a)) (q (w 0x222c23184ef1415 0x170c2e087d30fba 0x1c7c12e81ef006e 0x9c439f87d704b6) (w 0x4be20a846c806f 0x1f5c01b82b10e3e 0x11ac30687d0806f 0x2620f7c43708c2))) (q (q (w 0x27fc0f7871f0562 0x25c13880370dfe 0x1f843ca87ab0066 0x1cfc0d0873f00e2) (w 0xde20489e88067 0x1c624f840b072d 0x138a019c2db0065 0x25e26484cd063e)) (q (w 0x2612019c0330ef9 0xbf204cc4ab0cb2 0x7be2ab88e506ce 0x17240fdc0fb1449) (w 0x976061877884b7 0x249a138c4a70991 0x15aa188c49f08d2 0x129406cc56701b2))))) (q (q (q (q (w 0x17242e785f90d5e 0xa7e255829e863f 0x155a20ac0a504ad 0xe8424f44798a4a) (w 0x191c17e44e382fa 0x15be23585b28a9f 0x7ba2c1c9ff0e7d 0x83428641ef87be)) (q (w 0x14d44cc458d8402 0xc122f1c5570ab2 0x178e2f183058732 0x17be01982d70ef9) (w 0x146a2fac4a30ad5 0xaac2da45f98cb2 0xccc236460d886e 0x148a308c9ad066e))) (q (q (w 0xe7c2ac435386a6 0xca426b463f89ce 0x1aa633f80968c8f 0x1c235ac2d91121) (w 0x24b41884071830a 0xad42aa446588ca 0x42ee810c856b 0xba417683ee821b)) (q (w 0x1bfe14085c88dbb 0x1c7e03280670219 0x1d7e10882091439 0x105a26bc4ed09ad) (w 0x1de62cb83df0666 0xf944ff80c10de5 0x1e56005897e8f0b 0x1b1a3d5c5850755)))) (q (q (q (w 0x14323eac235046e 0x188c3a843498692 0x1f662e2868a8c47 0x186a3e9c5c30fa5) (w 0x3343cb47db8476 0x15409d47d18fa2 0xaee15d844690bf 0x4da431c26b0d8d)) (q (w 0xb1c42f486980ae 0x2bc162813890bf 0xba4175893490db 0x174e19085d2910f) (w 0x422446c2450c35 0x172a000c0010bba 0xb143ae41098076 0xec42b545dd858e))) (q (q (w 0x5bc44d4891848a 0x41c2e5489b8b86 0x23964d2829c917f 0x17aa45fc105117d) (w 0x18a22ecc2ff0bb2 0x14c414e4629875a 0x24d610087949257 0x21643a8497d83aa)) (q (w 0x56c4bb497f8f7a 0x1b6407a86ce9333 0x270e0b9870c934b 0x27d60b381730de5) (w 0x1fc24fdc9310755 0x40c3f8497f92fe 0xd742ab4a158f7a 0x2c0038194943f))))))) (q (q (q (q (q (q (w 0x28961c3874c832b 0x28a64bb88390e41 0x27724cfc515133d 0x28ae17c83430d3e) (w 0x286a109c21306d5 0x9cc3c2436b831a 0xb0e16185dc8f0b 0x26622eec5c113f1)) (q (w 0xbec067447f88fe 0x5160c78144819f 0x23ca4a6c18f1299 0x69c2f148f38322) (w 0x122e24588528bc7 0xad2429c5bb12a9 0xbdc1dd42b5919e 0xeee241884085ef))) (q (q (w 0xd021dfc481077d 0x233c0f743418b72 0x120611a85e283df 0x23a241c6591455) (w 0x81c3ca408f890e 0x210628a87f88bc7 0x1cc24ccc0bd12ed 0x110438d49f981f2)) (q (w 0x5543964a1b8f5a 0x20c44ee41558e9a 0x102c4f44a2b893e 0x28b636e87be8817) (w 0x1fa2517c21111ed 0x127a518c72901f2 0x26643964a3388aa 0x12224ccc70d0e9a)))) (q (q (q (w 0x1bbc38888d300c6 0x1ee2244c7e10ea2 0x1c324ccc7dd1332 0x25d43c4415582aa) (w 0x1e2642488750532 0x21261e186c907ed 0x24da51ac3c30859 0x3d432b4937856e)) (q (w 0x27ac4c087408caf 0x28e60b986fa946f 0x147e3b587c90a3d 0x28ee056817f01dd) (w 0x28f60b781670e25 0x1d2251fc4610861 0x59c30e4a4182ce 0x67400a81088c3b))) (q (q (w 0x17d61d885f48213 0x6a521c35b0695 0x16ac1dc4a4585ae 0x16ae16d801a8773) (w 0x15e202dc18b00b5 0x1b32051c0a10146 0x18a20c5c17502e6 0xffc4474629876a)) (q (w 0x244a35ac6b5111f 0x16340f649139192 0x14ac3594a478a1a 0xf1c2bc4a4985e6) (w 0xd744ee4a4b84a6 0x4f40c34a4d85f2 0x79e0f38238949f 0x294625e84bf0aa5))))) (q (q (q (q (w 0x1622c1c7850b05 0x145428f4045808a 0x121e243803280b3 0x25e2014c2d50051) (w 0xaf442d451f844e 0x25e627289528f0b 0x154c0ea820103cd 0xbf20eac5570a12)) (q (w 0x223c24341e79016 0x18b2014c0290d6a 0x27e43f842018a4a 0x58c0ac86ce890f) (w 0x1d0423e874a8d6b 0xa408184228d9f 0x223e14386fa9017 0x18c43a149f98302))) (q (q (w 0x1e643fc87031396 0x294e0b387f88c63 0x1d2a52ac1670e81 0x5643904a5394a6) (w 0x5643954a578e82 0x296e0af86f094b3 0x258a52ec02912a9 0x1f6e07c80290fb6)) (q (w 0x1b2a466c4bb1199 0xbd423846cb8052 0x5c4370447185e6 0x1f8a0c5c18b0e06) (w 0xd84439496394aa 0x40c39a880a90e7 0xd6c2c688728e6b 0x295611386e89017)))) (q (q (q (w 0x296a3edc2b70fb5 0x21043fd4a5b82b2 0x297e13a84cc9083 0x1e622d5c0290b55) (w 0x29143cc4a6185b2 0xa42038703050e 0x298c4fa895494c7 0x10dc43f84070b56)) (q (w 0x1fb24aac02907fe 0xcec4b44a63870e 0x210e014884294cb 0x28f439181590e85) (w 0x18fe119863e94cf 0x11ca534c525138d 0x277c25583670b16 0x15b6179856c8b17))) (q (q (w 0xa62535c16f0e41 0x299c3184a6d93d6 0xffc00d82d705b6 0x7ba318c029080e) (w 0x22a413382c90412 0x23b4146829d095a 0xd9c1b089550b0a 0x29be1ff83df08e6)) (q (w 0x125424983871385 0x108a249c0290b86 0x175c4f58a6d12ea 0xa432f88750cce) (w 0x108e249801b05b6 0xaac318840714de 0xffc2c283df11da 0x124e014843712aa)))))) (q (q (q (q (q (w 0x1c041438a450f2d 0xa42498631880e 0x124c470846c8927 0x1862249c40312aa) (w 0x99c14d8577059e 0x143447487f503ae 0xaac2c2886109e2 0xc92167c02901f2)) (q (w 0x18bc1c1830309ba 0x1b0c173859b01ce 0x2a405582cf0ff6 0x1e2430f85e1025a) (w 0x1c8c3fb80f902d2 0x1fcc3e187650e06 0xaac203858507fe 0x54c43d40a98052))) (q (q (w 0x7b4034804d02a2 0x1cd404f82170472 0x99c2bb83a907e6 0x23a410e892503ae) (w 0x11e427885070a1a 0xaac2c2828d10c2 0x161405484230052 0x13601482ab080e)) (q (w 0xd841b3835b0c62 0xf7c4768473069e 0x2554249858b0b0a 0x2a601483ff086e) (w 0x2a423788cd08d9 0x2a64aa84030926 0x1c4a055c0291069 0x39e52d86f302d2)))) (q (q (q (w 0x1c02167c1590e61 0x16f43f84325850e 0xa41c4865087e7 0x11ce32e87bc8847) (w 0x214a249ca511051 0x28e226ec7af0052 0x1ef421b84dd080e 0x137605483ff0f5e)) (q (w 0x29744cd458b85aa 0x17861ff843710fe 0x17844cd840713e9 0x1374168858b07fe) (w 0x6d60da84d689bb 0x6f618981bd09b1 0x108a26bc8410ffd 0xd6c453416582ca))) (q (q (w 0xf8c128442386ce 0x101c447425187b2 0xf8e05483d98f22 0x1b4226cc0291111) (w 0x1ce22c5c71302da 0x1a6a2f0c79902ce 0x13c42a946198052 0xf8c169801a8c63)) (q (w 0xa452243e38052 0x162a1f1c3e30ca3 0xa40a4458b8d6a 0x536014814c8293) (w 0x12621f3c02907cd 0xa424a44998052 0x52e014814a892b 0x1082212c0290849))))) (q (q (q (q (w 0xa424b44218052 0xfb601483ec892f 0xfaa1f7c02907dd 0xa421343eb8052) (w 0xdd60148374884f 0xdca1bbc02906ed 0xa41bc43738052 0x1a6e01488de86f3)) (q (w 0x25da35ac0291171 0xa42db46c38052 0x1e2601489928b6f 0x25c2414c02910a1) (w 0xa44da48358052 0x214601489d29083 0x1d2331c0290cc5 0xa41a840758052))) (q (q (w 0x6e014801a86a3 0x211a2a6c0290a99 0xa432548478052 0x78e01481e28c97) (w 0x21120e4c0290391 0xa430d48458052 0xf7601483dc8c37 0x782429c029141d)) (q (w 0xa41a041e18052 0x140601485008683 0x226a36ec0290db9 0xa444648758052) (w 0x2226014899e90f7 0x2662446c0291451 0xa44ca489b8052 0x23360148a2c9173)))) (q (q (q (w 0x226246fc0291271 0xa44c848998052 0x289c29987808053 0x127449348e9943a) (w 0x226605e889891db 0x203c207888b11d9 0x23b42de882691db 0x23b4407869291db)) (q (w 0xc6e449831a91db 0x149c49cca270959 0x1c4414387a692ab 0x16f424449718b7a) (w 0xb64093813d01ce 0x25c416882530166 0x1f54104820b0b1a 0xc6c20983ff124a))) (q (q (w 0xfb2093c4ad081e 0xb6c244458d934e 0x49c125897092eb 0x1b24207831b0826) (w 0xa742a984ad09e2 0x24b449389550aae 0x49e46b85770ae6 0x160e4ff85830e71)) (q (w 0xf9a364c5bd0fc1 0x19a6469881b0cd2 0x252c26d86c90b7a 0x12ec25083ff095a) (w 0xea4207831b144e 0xffc4bc47e1824e 0x86413e81c291af 0x9340be82dc8387)))))))) (q (q (q (q (q (q (q (w 0x61a126c6c70472 0x95c059813d05aa 0x2ce0d28209046a 0x9a411982db149d) (w 0x2cc363824d04ce 0xc01a802c8167 0xb6416b827f0faa 0x6640e180b30496)) (q (w 0x10ac1a2855709e2 0x104c1ae835f0c16 0xffc18a80a50636 0x2944493849f081e) (w 0x82c09880448007 0xb62ab836d00f6 0x52401ac5bd0ea1 0x160c1f5864d109e))) (q (q (w 0x13c4363824b0066 0x53c01685350b2e 0xc21980f1054a 0x127c49381530cb2) (w 0x103c18d841314a2 0x49c2ba88d70752 0xe1ff87e10756 0xc016c8e11259)) (q (w 0x1162de87108007 0x204a059c4bb1259 0x8c410241278b7a 0x154c29a85bd0eea) (w 0x103c49689271416 0x1624260840f0636 0xde2001c0030b2a 0xa098c309079e)))) (q (q (q (w 0x25d2001c8ed0812 0x5a400d85bd0466 0xa740f785bd0e62 0x249c455804506ce) (w 0x49c001840f0826 0x126c00188ed09ba 0x225c1f740458006 0x53e2078450827b)) (q (w 0x1160018127008a 0x11541d584bb124d 0xffc2c2846308ce 0x23b400180450333) (w 0x52441c89ee8007 0x816031814c8387 0x25e2125c2d30035 0x24aa126c94b0952))) (q (q (w 0x20cc0a54269872a 0x125a13fc0f51376 0xe8a18ac37d0876 0x3d40a5431b86b2) (w 0xdf61c3849886bf 0xcb21d1c8b1092d 0x2872106c29d041a 0x210c32f43cf8a52)) (q (w 0x1d3c16d878c8857 0x1754414446382ce 0x118c20987fc8977 0x14a6451878889bb) (w 0x15c09b80ed010d 0x25ac407892681db 0x5c437684630ffa 0x137438781690e5e))))) (q (q (q (q (w 0x14c088813688c7 0x113632d844c89bb 0x14d62b58653084d 0x146a305c3b10c31) (w 0x109a30cc39f0732 0x139412646538762 0x104c1ff8489049b 0xc444b5815302f2)) (q (w 0x249c1ca80450aba 0x5e643f8347024e 0x19a425185071041 0xec440d84af09b6) (w 0xd9c1f9829d0aa6 0x103c022855d08a2 0x249c1ca83ff0d92 0x122643f8347024e))) (q (q (w 0x1ec11c82db030d 0x155c1b684f10416 0xe5424f84130aa6 0x21fc1a38127124e) (w 0x1d4c38b83f280f7 0x1ec28985271042 0x1b24022855d1036 0x249c244817907fe)) (q (w 0x93443f8347024e 0xd1c022855d024e 0x148a03dc87f07fe 0x7dc01d81878fb2) (w 0x1a0418584f709fa 0x19d43378639134e 0x19a42638131076a 0x2084251855309b6)))) (q (q (q (w 0x1dcc1a7853f008a 0x234c40d83350f9e 0xe5403d835d053a 0x1b241a38127124e) (w 0x752098c87f07fe 0x121c01a87bd09c6 0x279c1f988ad01ee 0xa7440d84af0262)) (q (w 0x1ec19a835d0be2 0x1142ae81790e62 0xe541ff86c9081e 0x21fc1a38127124e) (w 0x213c0a540358b7a 0x170c3fa40458c76 0x170c2e087fa80f7 0x68c0d3807a824f))) (q (q (w 0xb0403d41318352 0x5e601a82bf0b5e 0x170c3fb41a389e2 0x7562e088228353) (w 0x1ff2105c5c30ff1 0x103c093424d8b86 0x79e2e081e6857f 0x1cb21a3c5c10f71)) (q (w 0x17043f6436d8b82 0x12262e0874c87e7 0x1f72271c5c10e19 0x263432445f18b82) (w 0xc243a986210a26 0xe14370463b8946 0xf4424782ed03a2 0x36414983bb084e)))))) (q (q (q (q (q (w 0x8b4301807b04be 0x148c00d868d0466 0x1a844f6897303b2 0x19bc31c86370d02) (w 0xd42cc84c70cea 0x128c19d81270a7e 0xedc2134293896e 0x1a2c34785c5117e)) (q (w 0x63c0ed81d90a46 0x19bc31b868112e6 0x14d21c2c33b0cea 0x61a247c3b7048e) (w 0xeea0c3c1db03b2 0x18dc291c29b0c1a 0x25cc34486870bae 0xcec2cc848f030e))) (q (q (w 0x23bc1ea85648a6b 0x25cc1d786830caa 0x4142e281870ec2 0xe144178535020e) (w 0xa4c1748303061a 0x14fc01a8599096e 0x1a8a0c3c4a3024e 0x23bc20e826307aa)) (q (w 0x1fca131c4f70d06 0x76c29142938b86 0x4142474385820e 0x109c1318420820b) (w 0x1734357862f075e 0x7c1818385020a 0x20b441784c9098e 0x1a1c2eb891b0c6e)))) (q (q (q (w 0x61c27b86890d06 0x154c26d859509e2 0x27641a785310aae 0x1664251863b0fa6) (w 0xa4c0988127006a 0x2a44ae401f8676 0x161449883ab13b2 0xd4441801f049a)) (q (w 0xdba00fc131024e 0x2a62c285730356 0x41644f849d0f0d 0x100c1a685a70b2d) (w 0xbcc17a833313e2 0x12b400f80a9020a 0x4c409380350416 0x134154401f8352))) (q (q (w 0x7b425785770012 0x141c4418267042e 0x202c2d782c90a1a 0x10dc237835b113e) (w 0x11e41a7849d0b2a 0x278c315852510c2 0x49c01a828d003e 0x16540bc401f8262)) (q (w 0xd429288610c62 0x16540d1404d824e 0x27ea054c1270aa6 0x220c3a9824d0b0a) (w 0xd320bcc7d3006a 0xccc2cb85850b4e 0x27640bc810505ea 0x12b405485130a62))))) (q (q (q (q (w 0x7c43e804d0416 0x4c409380350352 0x254c4d684a8803f 0xa74430853113b2) (w 0x49c01a801f09ca 0x25e40d4401f8262 0xfe43e985130ea6 0x18ac4b088830416)) (q (w 0x15cc12689210732 0x7c18283d707c2 0x26cc01a8131024e 0xd4098801f060a) (w 0xf843158939024e 0x4c401a83050732 0x1ea026c127003e 0xd411682311212))) (q (q (w 0x16544ae407b824e 0xe941b1807b0aaa 0x2484197801b009a 0xd40938131003e) (w 0x249a026c927003f 0xe5424d80351126 0x102400f407b803e 0x4162ae80028153)) (q (w 0x49e0ff81f70535 0x1882098c4550699 0xec44018421116e 0x1f9c14e84370676) (w 0x12fc44987d7100e 0x1ec01a8131009a 0x7c1ff88ed0152 0x134233849c809b)))) (q (q (q (w 0x13600f807b006a 0x12f42ca888b1205 0x1ec01a804d10c2 0x7c082801f081e) (w 0x1ee16d8488809b 0x20e41a340a9817a 0x1224427858305a6 0xb6c0a9868905ae)) (q (w 0xd8c250883f09ee 0xffc1fd87ab0a26 0x79c23382fb0826 0x7c02682bf0812) (w 0x16c2082c419006a 0x19cc41c836d0586 0x104c27183ff0be2 0xafc20481e708ce))) (q (q (w 0x1ec01a801f009a 0x127a03dc04d02a6 0x254c2ca807b113a 0x79c23383ff0376) (w 0x7c02682bf0812 0x170440b407b806a 0x5c04888808263 0xefc27e896503ee)) (q (w 0xc243a984cd0072 0x1f2c40b854d0946 0x1924483884b10de 0x191445a84270d42) (w 0x170419d83b107d6 0xfac326884f00f6 0x7541d884f50952 0xffc2f8833b020a))))))) (q (q (q (q (q (q (w 0x17c4054804d003e 0x7c20984e307fe 0xe5c24f407b809a 0xb643d1409182fa) (w 0x1ee03d801a8153 0x3c41f588970291 0xd744a784330752 0x4c62698130820b)) (q (w 0x24f435085650946 0xf341f580050c8a 0xfec25481d50752 0x16b42ca857b09ea) (w 0x138c05e815f020a 0x17c42d584890826 0x119c03d83f307fe 0x7c15f840903ce))) (q (q (w 0x4c20bcc04d006a 0x3c444c82ff0612 0x12a42ca81791246 0x57c08283fb0b5a) (w 0x17c42d58489017a 0x119c20984e307fe 0x7c15f840903ce 0x13403d83f309ea)) (q (w 0x25ac44d407b806a 0x6c375884f05a6 0x121435d80630c9a 0x4160a080bd02be) (w 0x12242e082870151 0x7544f383f3020a 0x170440e852b07f6 0x104c27183ff0be2)))) (q (q (q (w 0xafc20481e708ce 0x13403d8035003e 0xd6122827a803f 0xeaa026c0090695) (w 0x17b430a407b895a 0x1141ba40a986ea 0x41629285f8808b 0xfba098c53309bd)) (q (w 0x70c3d641798762 0x149450b417d911a 0x141c1ac862c830f 0x202c10185b28347) (w 0x125a0d4c5331202 0x11043ed41ab886e 0x7564d383ee8387 0x1cfa0f3c9c90f11))) (q (q (w 0xbc04241ff85aa 0x7fc2f7408580da 0x247441a41a18342 0x82e234886883ff) (w 0x93617b88ab0815 0x1754131c01f1051 0x6a149c149051b 0xcec0b242a9810a)) (q (w 0x13a42ac4165887a 0x15c1cc8086857f 0xb0e0568136810f 0x297217ac01f0929) (w 0x241c41a42f7803e 0x16e442189a08607 0xe4403843478a2a 0x6942c885388697))))) (q (q (q (q (w 0x9360c0824c86db 0x20a21b7c275012d 0xcec0ff43858c72 0x15c4152843083ff) (w 0xcc169877c854b 0xe4629485a48067 0xec00a81d911e9 0x1754331814b0536)) (q (w 0xebe3c486171052 0x143c01c80190b95 0x18c05443bf9056 0xf361c286b08153) (w 0xdfe1c1837f0c5d 0xe0e2dd844b1089 0xac41f7c01f0155 0x102e2c6882887e7))) (q (q (w 0xacc1c844418612 0x374070800e8723 0x38600f878881bb 0x1d02181c30309f9) (w 0x11a623d83ed0fa2 0x1e943a784630b3d 0x1fb408187b888f7 0x122601e85c4890b)) (q (w 0x20a2247c2451081 0x13dc3e444978b72 0x1c3a24dc2eb05de 0xb5c3d28407050e) (w 0xcb441144bd8f1a 0x1ff424c837b070e 0xa1c10e870f0826 0x210c30f865f01ae)))) (q (q (q (w 0x1f7c06684411032 0x1e3416b87a5097a 0x12f623185ab0e9e 0xe442d083d50b01) (w 0x137e42186b90566 0x1422271c6c10ff9 0x2972274c5b30406 0x209c23587fd08c6)) (q (w 0x7c3dd88cb0566 0x7c23180ab086e 0x24fc4b387fc8a1f 0x144c2a5837b070e) (w 0x1a5415588cb0b66 0x1b2c42180ab104e 0x143c00f87bb08c6 0x148e0fd86fe8a1f))) (q (q (w 0x1f3423d84b100ce 0x1d3c2318771101a 0x1ff223dc7a50b56 0x1c3c0ce84f3077e) (w 0x20343e682870502 0x1cbc19a880f0ee2 0x3c407a80fb0866 0x20a431c85ab0e9e)) (q (w 0xab40ce43bf803e 0x19447985cb0532 0x198c0a580c30192 0x7c2db85d7109e) (w 0x115c21b84e28a6b 0x3d43f7872f077e 0x210c32f85350206 0x118c3b8880d0f9a)))))) (q (q (q (q (q (w 0x1e9400f85ab0e9e 0x8843c686ed05ae 0x1eec2878225044e 0xabc12d814a877f) (w 0x213c0648281050a 0x7c2db869b0156 0xa6415685c884b7 0x198a271c14704ba)) (q (w 0x175c47984e30a46 0x26ca271c01f0b6e 0xd6414e450f8a4a 0x1434407850f05fa) (w 0x143e48084af0a4a 0x271453484e7121d 0x2404257850f0a4a 0x12bc08281a28a1f))) (q (q (w 0x29a4292880f143a 0x416287821708f2 0x414413801f0979 0x2582082c01b1046) (w 0x1f7c08187ef077a 0x20343e6847b0a6a 0x16ac3a784630ee2 0x1e9400f85b7109e)) (q (w 0x27dc3f743bd85f2 0xa6c0ff84fb01e2 0x175c0fc81f303fa 0x7e63c486810b6e) (w 0xa14032806709c5 0x187c173825b055e 0x14d20ffc01f1086 0x16ac3a781ff0396)))) (q (q (q (w 0x1f34406877108c6 0x10cc1ac8a1e84b7 0x96c07881030fde 0x87400f887303f2) (w 0x118c2d5874f03fe 0x96e3e6880d0ee2 0xf7c0fc81cb0779 0x1e940ff801f103e)) (q (w 0x1dc423185ab0e9e 0x96c01387cd101a 0xb5c3d281ff043a 0x208c082881f0f1a) (w 0x1dc440687cd077e 0x16ac3a78463101e 0x2d40a440278f76 0x2ec0144105909e))) (q (q (w 0x165c2c7892883f3 0x33409e859e84b7 0x1c0c0af8742827b 0x23543fb43bd93ea) (w 0x29743d983ea877f 0x249a231c4d9112a 0xc240bc447b92d6 0x12f64f087ea82f3)) (q (w 0x1d0a27dc9e10e55 0xcc418d450f8c46 0x2f605e87028637 0x289a198c4bb10b1) (w 0x83225dc4810b0e 0x1b5a291c1a70d26 0x1624513453580c6 0x153644a84d88a73))))) (q (q (q (q (w 0x15622b2c2330ab1 0xffc51544f189e2 0x12fc2f1457187c2 0x33e17c80ce897f) (w 0x13722c0c5850ae5 0x60c105417782ee 0xdf62df837c8417 0x293217dc2fb1491)) (q (w 0x294429d44dd86ce 0x16364528a168a77 0x2802241c0950905 0x56413f45a7831e) (w 0x17062dc888884ff 0x3b22ddc5bb1171 0xf9423440ed82fe 0x11a6176862887cb))) (q (q (w 0x23a22e1c01f05cd 0x16f41c845e3834a 0x16fe2df88de8723 0x17b608680390b3d) (w 0x287419684bb13e5 0x16c41b38a108977 0x132625a84c88b63 0xe541eb862b12c1)) (q (w 0x17c6519889313d2 0x1f8c4e581030151 0x39409640a98dc2 0x155c4be855281cb) (w 0x4b621485270346 0x1eba0d1c1030edd 0x1f8c3cc870303f2 0x28840f641f98e86)))) (q (q (q (w 0xf1c12a85788bf3 0x1fe405487ae84ab 0x4ec53340a98e86 0x27ac280460382a6) (w 0x18a609682008c1b 0x84619b821107f5 0x18c63a682270da1 0x29a215c01f0855)) (q (w 0xaf43de40a781a6 0xf9a31dc8c70e36 0x12fc28843e78612 0x24843bf44bf8a0e) (w 0x30438443df87be 0x19261f383eb0f3e 0x13c232ac3870f71 0x16241ce44f18462))) (q (q (w 0x111a32dc4bf073b 0x125624a84990702 0x169443c81fd0b91 0x169a173c2e70396) (w 0xa6414b803f03e6 0x8ac11789868cc7 0x8be24887428457 0x1b6036802f0371)) (q (w 0x2aa0dcc96b07ed 0x228c07043f78c62 0x10dc3a687850cd3 0x22ac389888b0ea2) (w 0x13941ef466f8e8e 0x168c2bd8a268ce7 0xaf433780e11146 0x222c3a884370b7a))))))))) (q (q (q (q (q (q (q (q (w 0xac3a388ab0e26 0x1b3c2af8a648057 0x1a043a585b90e82 0x10dc3a585c10f12) (w 0x16e4015874f08a2 0x1d1c44587510e9a 0x222c15e87508abf 0x16f63a388ab0e26)) (q (w 0x108419a88a70035 0x1e2445a80750e76 0x16dc2eb84510e82 0x144c3a788ab0e26) (w 0x210c35c85bd0b4a 0x1d342dc802b0abe 0x10dc3a3888b0ea2 0x16f61ff80328abf))) (q (q (w 0x11443a0855f0762 0x1d1c328802b0e9e 0x168a015c7470ce6 0x116421045298a52) (w 0x1b3c35c88b50b4a 0x1cfc1d888430f12 0x11443a0843707fe 0x7c01584af0e9e)) (q (w 0x1d444558713057a 0x20d222cc7471116 0x136c4c184a102d6 0xd6c03d80cf0a0e) (w 0x1d2422882f906ce 0x1cfc22c855d0006 0x249c015874707fe 0xaf4294407b8e8e)))) (q (q (q (w 0x1d4421b807b0af6 0x222c00188ab0e26 0xe22c855d0e8e 0x1c4c21b857b1221) (w 0x16e442186b91156 0x1d1c44587510e9a 0x11441f1407b8006 0x92067c4590e8e)) (q (w 0xbf20b5c4cd0942 0x70c39d842304a2 0x10c47942518e8e 0x29b43c78127084a) (w 0x1cec15b89eb0c1a 0x5ac0d681af05a6 0x260c00d82510e72 0x1d1439e80cf0e7e))) (q (q (w 0x1c4c2288741086e 0x1d2424b86371156 0x175c42186b90056 0x16e441a884b0b6e) (w 0x1d1c44587510e9a 0xae03d84590006 0xc015866f0e95 0xae19d83748007)) (q (w 0x1ee07b89eb0e35 0x33e23587271115 0x1ee4c0807b0f59 0x8a207bc1630dbd) (w 0x7c1fb416b8462 0x1d340ac872c8453 0xd9e48b83e284a3 0xcb21fbc52d09d1))))) (q (q (q (q (w 0x4b2211ca1d06c6 0x5bc381412d8cb2 0x5a439144258de2 0x1ed2212c42502e6) (w 0x1e8222cc7b70946 0x18e41bc44cd9426 0x14a600f854c89d3 0x802228c41108a1)) (q (w 0x265a2a6c525131e 0x157e4ea8a1d039e 0x161420689270ef1 0x1bac0b1874c8b4b) (w 0x1b34372824c8b73 0x153a2e0c15f02c6 0x61c430454f9286 0x1ac06a8150830f))) (q (q (w 0x1fe41df89a281ab 0x3dc3a0460d8ff6 0x19be0b387fa81ef 0x16142d846738e9a) (w 0x299c20980e68b63 0x21142a283908ceb 0x28bc28446838d96 0x2ce20480b28d0f)) (q (w 0x1a26467842313b1 0x1a360ca892513a9 0x16042ba83c70c81 0xfd219bc3370b0a) (w 0x15cc2bb84cf013a 0x12940e446418b2a 0x172c438866b0afa 0x1daa19ec33d0676)))) (q (q (q (w 0x12960c7819312e6 0x158426fc6af09bd 0x8f427c864b0b36 0x175c42989070a2a) (w 0x15f615983470b6e 0x152226fc59b09bd 0x192c2be85610ba6 0x241c473823d09f2)) (q (w 0xf542db85d710a6 0xe441aa82b3068e 0xc84262423d8a2a 0x15241428355047a) (w 0xf5442988e70682 0x14541c882b3068e 0x52403081fa847b 0x64c27c4061829a))) (q (q (w 0xb4c0134321831e 0x53e0a78036804f 0x211c21c83810c5d 0x20a4435831514ba) (w 0x7be0f7849e898b 0xcd421b83a306e9 0x10b21d1c4350862 0x179c19a865f0356)) (q (w 0xe8c078814b008a 0x9e013878c808b 0x1b120d5c3870705 0xa6409381df011a) (w 0x57410241278536 0xa6e2f6814882bb 0x210a1c1c38513d9 0x128c5324385803e)))))) (q (q (q (q (q (w 0x10d650180268747 0x10ee21c843b0ec1 0x1c0c4fa82db0ded 0x15862d880268a93) (w 0x1e8a2bec9b1004d 0x24622d8c70d0182 0x17c2060c7030182 0x19dc04b45d388aa)) (q (w 0x130626088628bdb 0x9a2f8c4550861 0x271c2c645798af2 0x23cc14b458d8aae) (w 0x19de4ef80268cd7 0x9a347c0cd0065 0x13ac323469390ce 0x191e1ff89cc89d7))) (q (q (w 0x13f60ed833f09f9 0xe0a220c01f0881 0x181418681d10ce2 0xcec18181dd1102) (w 0x74600f84d91236 0x1ee442b82510155 0x13c400d40ab803e 0x1b440af86cc83bb)) (q (w 0x5c40b186f2861b 0x40c35e430d861a 0x91414086628707 0x12ac1ce46058396) (w 0x1e6422583928ce3 0x112e3d187190f4e 0x9a1e1c3c3004d 0x1624013424f849e)))) (q (q (q (w 0x15d62ba80268b13 0x9a2b9c573004d 0x12ac01345778aee 0x164e2ae85928957) (w 0x1262254c55d0951 0x16140134499803e 0xf061e080268b0b 0x9a1e4c3c9004d)) (q (w 0x7c2a543c7878e 0x151e00f85468a97 0x168a2d0c01f0b41 0x157412c45a3803e) (w 0x161e2c3802684b3 0x1a6a129c253004d 0x1574257469b803e 0x1a8e4a28026895f))) (q (q (w 0x9a31ac01f0c69 0x7c34243fb87f6 0x199600f86648d0b 0x9a358c9bf004d) (w 0x7c2db46bd907a 0x136600f84d88b6f 0x11f2360c01f1069 0x22f4013447d803e)) (q (w 0xf6e1ed80268d8b 0xd3203ac01f00e9 0xbc4013434d8aba 0x1b1e2ae89dc85e3) (w 0x279a1d5c3ab004d 0x7c14146c98aba 0x1b3649880268507 0x9a367c943004d))))) (q (q (q (q (w 0x26dc01344e189c2 0x9601280268da3 0x9a370c01f108d 0x182401346b78d6e) (w 0x1b964c280268c13 0x7220f1c01f03c5 0x22a401341c9803e 0x193e32780268ddb)) (q (w 0x2112378c959004d 0x284401346f7803e 0x1c5e4d680268e1f 0x9a397c9ab004d) (w 0x7c30d46998d32 0x1cfe4eb80268c37 0x9a3a3c55d0f01 0x270401346118c22))) (q (q (w 0xf2e1e580268e9f 0x9a14fc29f004d 0x7c24547538f16 0x9b613680268917) (w 0x21ea280c01f0a01 0x257c013476f803e 0x1de642480268ee3 0x9a241c55d0905)) (q (w 0x7c014477d9496 0x13762ae84dc8053 0x9a051c0a3004d 0x28d401343e387c6) (w 0x9c00f81c28eff 0x178e2ae85e28387 0x182a18ac01f0629 0x1eac013460b803e)))) (q (q (q (w 0x16062c080268f03 0x9fa0ccc199004d 0x7c247427f803e 0xebe00f83ae891f) (w 0xc0a3c2ca05004d 0xa940134303803e 0xf3600f83cc854b 0x102a231c01f08c5)) (q (w 0x14e4013440b803e 0x12ee25d80268a73 0x79a2b8c55d0ae1 0x23ec01341e7803e) (w 0x84610880268f0f 0x9a0b2c01f02c9 0x183c013436786ce 0xe761ce80268c1f))) (q (q (w 0xcc228fc01f0a3d 0x7c24a4331803e 0x7e600f81f8892b 0xb9a12ac255004d) (w 0x196c01342e7803e 0xcde19b80268cb7 0x9a2d2c5a5004d 0x7c341454f8a9e)) (q (w 0x8f600f823c8d07 0xcf2262c01f0989 0x7c26f433d803e 0x1906320802689bf) (w 0x9a00fc01f0089 0x157406040458132 0x9e33880268133 0x170a038c45100e1))))))) (q (q (q (q (q (q (w 0x1724157829503e6 0x1894142828104ee 0x215c3dc40c18bae 0x11462518972852b) (w 0x157636084a30cc1 0x19863db81e30f69 0x1e8a1c6c38f0719 0x16fc3cc438f8b7e)) (q (w 0x16fc3d746718f46 0xffc3cc47898f72 0xdec24e87a28f17 0x21d43708289071a) (w 0x5bc3c987570f36 0x1c643c88445086e 0xe3612584070df2 0x250407a80e508fd))) (q (q (w 0xbd4333884f0bca 0x5bc20386f9071a 0x92c3c887190562 0x3963d3801b0f16) (w 0x16ea1c6c79d13b1 0x39438c847f82de 0xd32072c78b071a 0x190a1a6c96107ae)) (q (w 0x246c14e879f099a 0x1e6c1a684d909ba 0xd363d180e50066 0xd3224ec49d0c55) (w 0x1e6c1c0852f0cfa 0x127422284490f26 0x1e5c24c837b0f46 0x1e7421b8719087e)))) (q (q (q (w 0xd0c363434d86fa 0x10ac1a6443f85f2 0x1b1a1a6c71902de 0x10ae17c834308ba) (w 0xd3438c816f05ed 0x11161a586d6869b 0xd34224c4130f31 0x12742d58582893b)) (q (w 0x98c4d386bb093b 0x14be07287970066 0x10b621683d70d8d 0x1e7a24ec0e50939) (w 0x11042ca840b13a2 0x137421585ad0952 0x14bc22a849d124e 0xcc3ce834d0f32))) (q (q (w 0xa242cd434d81ca 0xa743c887a307e6 0x1ce43cf862f0d2e 0x3c414984410602) (w 0x10b421884dd06b2 0x102c3c987570f36 0xd3c1f583ad0752 0x114c20986f902d2)) (q (w 0x1aec3cb879d124e 0x3940198263134e 0x11fc3cc43018e32 0x1e9c38c830106b3) (w 0xd6438c4301869a 0x6c404b43598f4e 0x17ec33c879f099a 0x17242f98395065a))))) (q (q (q (q (w 0x88c10f82890f46 0x1b5c35a821d044e 0x114c364809102d2 0x1c643ce87570f36) (w 0x17f2048c4d91236 0x2fc048879700ea 0x102420986f90b06 0x1e741808359124e)) (q (w 0x18dc1c286b90e32 0x1e9c2db85d704c6 0x1d60728033069a 0x175423d815d0dad) (w 0x104c4ff86f904c6 0x1d4048c79d07fe 0x14d434d40bf8e72 0x57629486ba81cb))) (q (q (w 0x1e6205fc5ab017d 0x59c21b80bf05ee 0x6c639c80bf0f32 0x1b841bd85bf1219) (w 0x1c62144c0bf0f32 0x1e64235830182d2 0x1e621a6c6f902e6 0x1e740b7816d088a)) (q (w 0x3421cac34d06b3 0x10b60a8807f00a6 0xe5438c879d025d 0xd2c2f0434d869a) (w 0xb0c3ac43958f3a 0x1e4034806b021e 0x1e4074815080f3 0x1e409a884c80f3)))) (q (q (q (w 0x34407740798f3a 0x1e603c817701d3 0x10b4029813301d1 0x1d6203cc07900fe) (w 0x1a403580d11476 0x21b446e407980f2 0xbc018810f10be 0xd340a9839500f2)) (q (w 0x1e41ac871880f3 0x1e418086f880f3 0x5cc23d879881d3 0x3a403c86f90f3a) (w 0x1e6420986f880f3 0x1e436b817502e2 0x1e4405f81c280f3 0x1c43cb87a705aa))) (q (q (w 0x56439c81690df2 0x1e640b686d700f2 0x3a63ce871902de 0x4d607780d10bc1) (w 0x10b42f0416d82a6 0x14c4b7816d0266 0x54c3ce807f00ae 0x3542f0416d81d2)) (q (w 0x54c09980ad0eb2 0x54c09a80e900a6 0xd944b780e900a6 0x5dc06840d58f3a) (w 0x1e7407789210bc2 0xb2a099c0e902a6 0x4ea09ac20905aa 0x3a40a9879d1242)))))) (q (q (q (q (q (w 0x1e841b18a468277 0x10f419785c705fa 0x44c3cb88c305b6 0x1e44159813b0222) (w 0x1e8c2f0813505aa 0x4cc05880af060a 0x1f410e84f30f32 0x1e740b6837b01aa)) (q (w 0x3a403c87a702a6 0x1a4035875880f3 0x1784105896e80d7 0x1e7406887590136) (w 0x54c077802301d2 0x6c41b3407d80f2 0x12c02480e3026e 0x1f4004806900a6))) (q (q (w 0x3a40a980ef0046 0x13cc2f0402380f2 0x2b403580e90f3a 0x8e07480790046) (w 0x13cc2f0806f0eed 0x3a2024c0e90f3a 0x25ba025c79d09e6 0x3ac0a8405380ae)) (q (w 0x3a40a985e1021e 0x12c0248023005e 0x1b5c0ba84488047 0x1e7423d40238046) (w 0x5c436b402f81d2 0xbe01186f9005e 0x1be401781730f31 0x8cc47140238046)))) (q (q (q (w 0x12616d8776805f 0x12602480910e71 0xee2025c43d0ded 0x1a60e68209034e) (w 0x1634035c22d0035 0x14cc03485a900df 0x1e61cf855a80d3 0x155403485951191)) (q (w 0x14cc03485b30412 0x1c6c0b787ae80d3 0xdc459883e80fb 0x16ac533409182a6) (w 0x1e62778078815f 0x69c03c846d0261 0x4bc09840798a66 0x69c05780790316))) (q (q (w 0x15ba03cc1a70122 0x265a048c2c70a66 0x2be0cf8a1d045a 0x136417b88950131) (w 0x11bc4ec840d0066 0x1c3c0488131086e 0x1a429981a704e6 0x36203cc2c700f2)) (q (w 0x173c355867f06de 0x24614082850bee 0x166429f87b10eb6 0x1364477891b03e2) (w 0x24413a84c88133 0x16bc2bd85670322 0x166429f80990582 0x23bc48d853303e2))))) (q (q (q (q (w 0x6a4100409989b2 0xb04299806e8163 0x12bc058809908b2 0x101c019406f80d2) (w 0x1c243f4847d118a 0xb042d98437050e 0x2c403787b5102a 0x12bc034853304e6)) (q (w 0x1ca4158876e80df 0xecc04840999462 0x63c0eb87e51202 0xac4485829701f2) (w 0x12bc0f885990a7e 0x246c2db85d7048a 0x1bc04c84d911de 0x1caa068c06900f2))) (q (q (w 0x2c427d40d58946 0x2c629985af0af6 0x80c48080d50121 0x34438a87250162) (w 0x136448d88ef0132 0x14fc257806f048a 0x1a403c81f10b32 0x16cc1cd856c80df)) (q (w 0xa743af84a9030e 0x14cc0d380af09ca 0x9cc037806900f2 0x14cc4c4870e80d3) (w 0x1a40d382111242 0xa1c16c802280d3 0x1be23583bd0a92 0x1e638381690e4d)))) (q (q (q (w 0x119c03c89270849 0x33a037c06f084a 0xc037841102b2 0x1e6533806f0822) (w 0x15f4051809d0e7d 0x248c1c640998da2 0xa94378409d8786 0x28e3ce80990afa)) (q (w 0x8429a818900fd 0x52c05a805d07ea 0x179c39c80230292 0x101c17a865f023e) (w 0x11dc304836106d2 0x27407881190246 0x1e7404c83c30046 0x863628437091a))) (q (q (w 0x11743338105123d 0xffc3cc802105ea 0xf0c011811f0e72 0x3c421b879d0132) (w 0x2762010c0a3013a 0xfd418984ad0686 0x1dfc01083c30f3a 0x37c149873880ff)) (q (w 0x3c403f80b50046 0x112a03fc3c30862 0x133c2a983ff07f6 0x20c417e894f0632) (w 0xfd42bb832907c2 0x1d6404d84e10142 0x1dfc218804f00fe 0x8601083c30f3a)))))))) (q (q (q (q (q (q (q (w 0x1e6421b802305ed 0x863ce802107fa 0x1b5a027c65f05e9 0x12403887190cae) (w 0x1b8203fc79d0046 0x11204dc3870046 0xdda022c0210f3a 0x154c1bd83990a6a)) (q (w 0x149c25084c709b6 0x1e74206409d8cb2 0x136431c891b013a 0x1e7c0a0858304c6) (w 0x8404d87a3008a 0x14944f18698808b 0x1e9c12489368137 0x87c11186170136))) (q (q (w 0x14d430a827f0bd2 0x8c3cd80710dae 0x3140a085830f3a 0x1c6407a80210066) (w 0x1e8a04ec7910092 0x1143cc809d00fe 0x840a085830f22 0xdc40938546808b)) (q (w 0x3d415b835f00ca 0x1e6442780490e32 0x16fc2db88e70c2e 0x1d5c3d3885301c2) (w 0xa7c3c880230f26 0x136c06584f50f46 0xcc184879f0d7a 0x1fe02282ff0042)))) (q (q (q (w 0x130400282a71371 0xf041ed87710e5e 0x1fc32c84e705fa 0x12ac21a86bd03a6) (w 0x11417f83090f3e 0x1601080330f3a 0xf7c4a5886108e1 0xdec37040459242)) (q (w 0x1fe05f87990046 0x8742e1828b0575 0x1e4c3ab879b065a 0x2761c2861f0046) (w 0x11041d489cf0b05 0x1e8c04e879f0c92 0x19743cb83870702 0xbdc21b807f00ea))) (q (q (w 0x2fc3cc80230dc2 0x276401984d9112a 0x1fe3ce840d0df2 0x192431083ad089d) (w 0x25e43c9879b0f3e 0xe043d1862b0952 0x1e6403a8129070e 0xcc2068355017e)) (q (w 0x1fc3d3879d13b2 0x1e6401186e105ee 0x1fe26c8895017e 0xa2204ec2330845) (w 0x16cc16288dd046e 0xe1c3d181310a62 0x11bc05f87990046 0x1dda050c07f00ea))))) (q (q (q (q (w 0x45c3ac40a385a6 0x3b404280af822a 0x1e8c36b823302fe 0xbdc21b85bf0712) (w 0x1d401186e106f6 0xbe417984170eee 0x21605f879900fe 0x3143b084890ca5)) (q (w 0x10e4081831d003a 0x1e5c1f2815d0662 0x1b8444a88b5010a 0xcc17b84d901c2) (w 0x8c3c987570f36 0x1fc1a780bf0f32 0x7605187910e72 0x21601180650661))) (q (q (w 0x2dc04285cd0989 0x1d5c3cd80290172 0x2fc3cc80230f26 0x1be405187910e72) (w 0x1e9a042c01d080e 0x19405085cd092a 0x52400880b70a6a 0x1e6c07880af0296)) (q (w 0x1ce403a87930eae 0x1e5c00e84070df2 0x1e6401186e1010a 0x17541c2865f017e) (w 0xd74290401184c6 0xe3c17982330aae 0x4447c879d0046 0x2143cb86e106f6)))) (q (q (q (w 0x2fc3cc80750046 0x1ddc16d877700fe 0x7601186708023 0xbf203ac8ef09b1) (w 0x16740f3407f8846 0x9141d8876f0c16 0x286334885a810b 0xd2a051c5150ab9)) (q (w 0x18743b340af91c2 0x2de29483ea8163 0x95a05cc1d504c5 0x23840dc40bf8ad2) (w 0x33e47089d8818b 0xbf2068c8e10259 0x238444540d591c2 0x38e470886481bf))) (q (q (w 0x142a074c8e1113d 0x238449340eb91c2 0x36470800c81db 0x1a005c8e10015) (w 0x2384359400791c2 0x3e6470851a81df 0xbc2082c8e10835 0x238422d410f91c2)) (q (w 0x46647087828223 0x103208fc8e1107d 0x23844a5412391c2 0x4b64708948824f) (w 0x1b92097c8e11351 0x23841cb413191c2 0x4d64708a0a8267 0x184209dc8e10e7d)))))) (q (q (q (q (q (w 0x2384188414991c2 0x56647084f282a3 0x1de20b4c8e10f29 0x2384290416d91c2) (w 0x5c6470861882df 0x9320bac8e10609 0x238449a417791c2 0x626470819482ff)) (q (w 0x15c20c5c8e104b5 0x238423d419591c2 0x6a64708628834f 0x153a0d8c8e10b49) (w 0x23840c341b991c2 0x736470868c830f 0xda0a7c8e1029d 0x2384038403791c2))) (q (q (w 0x74e470846480e3 0x262029c8e100a5 0x238404d409991c2 0x11647080448137) (w 0x14ea03fc8e100fd 0x11740d841d586c2 0xfbc1ea826483cf 0x170a100c3470142)) (q (w 0x33446642038c62 0x14dc24d42098f7e 0x38431c868106e6 0x13d417582e904c6) (w 0x98c03184e88417 0xbac17482db0e7a 0x6c10582330db6 0x88e14386fc8417)))) (q (q (q (w 0x3d4443422d82ee 0x18c0ab82d30f52 0x7bc0c282228493 0x92436d83a10466) (w 0x1cd20f7c22d0e3a 0xacc214843d03ae 0x1b3404c80d50f82 0x1ea417684ab0d62)) (q (w 0x181406b422385a6 0x18942eb822d8566 0x88c122856b0d4e 0x9cc17687c505de) (w 0x7bc3e182d30f52 0xe92111c20b0f92 0x85c10c873709d6 0x149450e829d0466))) (q (q (w 0x82c3e482230f9e 0xbbc482422383de 0x9363d4824985da 0x12ac35181750659) (w 0x1ea431987c1049a 0x12c411980f105a6 0x18c42786a10db6 0x1b7409e864d0c8a)) (q (w 0x59c11187bf019a 0xbb417481ef0f86 0x4f63bd820b0f92 0xb6c25582730abd) (w 0x4f439e820b0f92 0x7bc29381b883df 0x9220f7c20b0f92 0x1ea20f7c1ef00ea))))) (q (q (q (q (w 0x4f439e81ef05aa 0x7be2b286da827b 0x7ba105c2db0e79 0xde41b9806306f6) (w 0xbac17486c110de 0x7be26d82db0e7a 0x131c111c84b0d81 0x1f1c17782e903de)) (q (w 0x82a09ec77b027a 0x1f0c1ff877b0412 0x1b0444a886f1056 0x1f2c17582e909b2) (w 0xf043c3413d827a 0x16144ae80ce83df 0xb5c3bd420987c6 0x9209ec13d0f26))) (q (q (w 0x1af425580258b2a 0x12ac21481b88417 0x9f42ca85748493 0x82c35e84350956) (w 0x93629581b88417 0xfea12bc3f1062d 0x193a126c24d0cee 0x95c2b983ff0b2a)) (q (w 0xbcc12bc20b0956 0x18b212dc4ab0c5a 0x96e255825b05f2 0x7b212bc6cf04ad) (w 0x23041e582d10012 0xeac0e782150982 0xcac18786b7026a 0x82c25582f313b6)))) (q (q (q (w 0x96c1038503049a 0x4d612b86cf0492 0x40603281010295 0x4920f6c1750aad) (w 0xc32092c433128e 0x3161de80e7018a 0xbdc3d780290fc5 0x82e3668780840f)) (q (w 0x1af421a81bf0049 0x2a012c4ab0626 0x2e25581b70e9e 0x2c4dc83f10e5d) (w 0x240f481e503d6 0x12ac0dc8429004a 0x7040cf85f88017 0x15e43c2824f0436))) (q (q (w 0xf1c12a877d0c82 0x10a4012800b032e 0x262a005c4ab0372 0x25b43b440258a9a) (w 0x10ea0cfc18d0326 0x17541c0810104ba 0x4f413186e105ee 0x9601281a8836f)) (q (w 0xd7a0d4c13d12ad 0x9040f981cb0212 0x186c28080ab0baa 0x20243b682630526) (w 0xa5439687b90e9a 0x1baa055c13d04a2 0x56c0ab87fb00e2 0x426396874d02aa))))))) (q (q (q (q (q (q (w 0x55614982770c35 0xb5c3d182950f72 0x1d3409080f10036 0x46e08d81150212) (w 0x1fea06ec0dd0259 0x4240b0812188ae 0x13c090412d8e9a 0x4b414983850546)) (q (w 0x36c069874d0e1a 0x10c421b813b016a 0x118a027c3c90236 0x13c3ee811b0b62) (w 0x46c4918122809f 0x3b43fd804f0792 0x13e1e4811b1246 0x34e2bd86690b45))) (q (q (w 0xf2408d892301d9 0x1fec09189c281b7 0xf2408d892301b6 0x115c337404f809e) (w 0x34a06dc74d0212 0xf2412985770566 0x1fea069c7b9104a 0x10dc069845505ee)) (q (w 0xf24027811b0862 0x34c16c80da81a7 0xf2408d8431009e 0xa1c091870c809f) (w 0x13c16887a31246 0x1b82027c11b0792 0x1a6c069c40b06e2 0x165c199812e81b7)))) (q (q (q (w 0x172a052c0a50236 0x33413d836b035e 0x59c3a64121827a 0x2ae15180aa825b) (w 0x13c052826b04b1 0x2072052c24b0ca2 0x11c219412f8946 0x4e409b820f00a6)) (q (w 0x11e056818108ae 0x1b0c2f486171275 0x11c3a6872d0212 0x11e12587b90236) (w 0x33402382870e19 0x1ee432887a3048a 0x1f743a6804f0496 0x1fec0b380da808f))) (q (q (w 0x1d343ee80cd008e 0x11c32887a2808f 0x46c00480dc808f 0x10c2004c047078a) (w 0xf7439684030222 0x98c2ea874d0e1a 0x2b405540538f46 0x2240048053014e)) (q (w 0x13c12587b90236 0x16ac02383c5014a 0x11e06682928013 0x13e19d899d12e5) (w 0x1c32023c0470fb9 0x172a029c287080e 0x4f42e64089827a 0x29e09e8760814b))))) (q (q (q (q (w 0x21da055c13d0b89 0x4f404740dd827a 0x42609e8446811f 0x7ea088c13d04b9) (w 0x4f4086411b827a 0x4de09e871e821b 0xeba000c13d0001 0x4f42714139827a)) (q (w 0x56e09e81fe82af 0x8f20b0c13d06fd 0x4f419e41bf827a 0x18609e80608383) (w 0x7420f2c13d0535 0x4f433541d1827a 0x1ee0a0807a827b 0x162a0e9c1d3006d))) (q (q (w 0x14020f5c4ff0b82 0x59c3ff41fb81ea 0x88c45741ff8ea2 0xc244428136841f) (w 0xfc14c413782f2 0x5643864215852e 0x16e40b3815f0ff6 0x242111c74d04a2)) (q (w 0x128c157884b11de 0x1b2c1f786c109b2 0x8f63b68809103a 0xcc4157803b0b4d) (w 0xa14122861b091e 0x72c0ab42418502 0x8f4247833103b6 0x20743b68809102e)))) (q (q (q (w 0x8f620385ee83b7 0x1722124c28d0962 0x59c39d424d8156 0x154163813e849f) (w 0x28f4043812280ab 0x27d424684ff0062 0x7a018c23102a6 0x13a4131401f870e)) (q (w 0x7a41a440878612 0x7a632f837c827f 0x94627285e30569 0x6a11bc237057d) (w 0x15400642538466 0x3a42a0400d815a 0x2b61a2816e80ab 0x1fda12ac3850d29))) (q (q (w 0x93c3d742579482 0x16ac20380c4849f 0xf1408a842e818b 0x966170876e822b) (w 0x1dba12dc2cf0ea1 0xb5c011425d946e 0x16fc38640238036 0x99606284071336)) (q (w 0x294a135c52b07f5 0xc7424c427d8b56 0x372084c10907da 0x640f1427f80ce) (w 0x1041814289802e 0x6d400d428b807e 0xa3622087e8836b 0x52a14ac4610e45)))))) (q (q (w 0xc943cb42998516 0x1f8c05281088537 0x285420e87630fca 0x24c01c886b040e) (w 0xfb400c829307d6 0x6634d8263134e 0x42622080db0fed 0xe04428863d014d)) (w 0x225443783510886 0x136436082f70dc2 0x14f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,143611321533501596293037899782),(1,1013431425616298014),(2,581898014015761143377825095703),(3,98967590600839),(4,131956093378672),(5,129208120172658),(6,5131994377749018893908951772061841),(7,1080944184179867760),(8,12214755382),(12,623989487689348211281901117462),(13,174),(14,131956429209654),(15,66196436765371991681392654),(16,986406528108871734),(17,442401),(18,1139543212648317146),(19,129208119894130),(20,409860003831472150),(21,1504261105521393678),(22,132506252378321),(23,1085481872895893649),(24,8892118866382130257953),(25,14362787926),(26,11437499272096353927190),(27,132506252443808),(34,1085496718383620314),(35,72543444887774695153459226),(36,123707273224246),(37,563003285842821152),(38,119860459298963),(39,901329760961728956335557140556),(41,131955824656439),(42,9335110967620082966728),(44,579393721486876025016562384936),(45,37222846517226809697148522232261279888),(48,963203790936997240536834424849),(52,139104395567159),(53,16174686381),(54,435807790716356108556700885127),(55,139103053217825),(56,123709756219537),(57,12987070831177098764368),(58,371),(60,1139532212364083233),(61,981886983817388059),(62,1008908581581832225),(63,1085494518018015408),(64,1540278906819895327),(66,37783175023969513712836634),(67,56630687907854),(68,1823976541990764550),(71,6937411062853300212681509058510882),(72,503677388511103851826673063300294013976610),(74,1139539913509396685),(75,108816532138533191453835302),(76,8338914727845095194738),(77,1139543212648259698),(78,1085494517548048529),(79,1139543208419901470),(80,563012083009683516),(81,4612203994514123972650),(82,1841990940500246534),(83,309519467896989799045887737888),(84,4746638510285410799007433988112416),(85,1751918947952836614),(86,8080597252170094690443),(87,139103321661585),(88,8264852994036614610977),(89,132506386702545),(91,5839142934),(92,47834259308566),(94,8264825944947636297751),(95,9335043395481851289746),(96,8783244030076981202545581972733975),(98,1761313),(103,1761484),(104,1085496717980836020),(105,436896994758410255),(106,14228750536),(107,1441220604195110944),(108,112443752373284640605503538),(109,436896994758483990),(110,15089702383366206349318),(111,139103322218696),(112,416),(113,1013430877135569050),(114,6715263390865579827222),(115,86871888822305),(116,139103053766856),(117,1058470171474796714),(118,1843404),(119,1139544861982859464),(123,981871589849776161),(124,1139540462795325640),(128,1288079523354763275),(130,9335133493865228107976),(132,8486511128053828280342),(134,222846737750257574251306500102),(135,139102919516274),(136,14351814606019314769930),(138,8117553798961654112403),(140,139104597410001),(141,14351832620417824284678),(142,1751932143837470730),(143,139103322112160),(144,421969577030705656456758333513648002187274),(145,1671321),(146,66499000662538279307149450),(147,132506923630817),(150,1080950779504500769),(151,8855491060922825105507),(152,1058472920388042866),(153,123709286916241),(154,1058472921126355058),(155,465525387689586834457206067663668479442959),(156,145657469609199642671983077534381105168402),(157,986406526230118514),(158,52174227224088951577941800193437548550),(159,1062978719373975691),(162,30225285546889652440727562),(164,139100838666354),(165,1288047087694594062),(166,1288047087694561294),(167,132506252435616),(168,123709018079389),(170,2213875031461878554650),(171,136122750940485778154724214206602305159174),(172,123705595469969),(173,30225322453890797161152543),(174,63228026216470),(176,1837530777085706321),(178,4612167956919937654801),(180,98967590625448),(181,9335137998015349252265),(182,1058469622188793970),(183,986399382491603098),(184,9335137998564300038289),(186,132505379938449),(187,132506251927705),(188,12618090917005437362198),(190,86446239720617418101612566),(191,98967926169768),(195,9335137998015416565948),(196,98967590600871),(197,139103791841479),(202,9039918026994815860851),(203,94018043199622),(204,139103322218610),(205,124804368777350),(206,14905419600110310195234),(207,196828017123363),(208,14362001441),(209,12765628834200420835359),(211,15100780689),(212,247614305093047990154204168202),(213,563012082338103325),(216,1139532216122572914),(217,1324114368224616454),(218,15503769769),(219,247617327665756847825800650775),(220,129208120082546),(221,127008761045161),(222,1040455773166362759),(223,2535581007247792588184224021217314),(224,170160293181962034983775755310433935966214),(225,563012631691485213),(226,1085496717511073962),(228,63779392733266),(230,1085494515870302376),(232,145657968881091017273216736967960660426762),(233,132506251952285),(234,9298244509318241820877),(237,21925134060230659347520825251581982248843505516550),(238,16174940329),(239,1342130966025822218),(240,563012083009732650),(241,517972787932479526),(242,3189129079498501617188107814150684140422447110),(243,1139532216458199154),(244,226506979418144),(245,1085454381278830623),(246,1085497266796888209),(247,124259512524914),(252,554663030920027897868583698464),(253,270248416054075421),(255,1135030262003892257),(256,309519468376650186454355689504),(257,96722920717973624549802014),(258,1288047087694561297),(260,1139543211507376242),(261,1139534965170159730),(262,132506654998701),(263,517972787999858726),(264,139102986281074),(265,138554573168781),(266,1414163272303001611),(273,131951999451169),(276,8855148803290573307934),(277,6641625099887354978334),(278,6491148537296380846006412010512416),(279,8264852964895730442270),(283,1085494517749325969),(286,12483502166),(288,2332739577934773662901973750636570),(292,6862877876401658388506),(293,187),(294,247603725516224686323537100806),(295,1008908581716049953),(296,1135039612752101491),(297,16174686353),(298,369),(299,1035951070201561121),(300,517946396431884314),(301,1134993977985957921),(302,65892287042749350055206967),(305,428),(306,1080987070301126680),(308,1139543212379873485),(309,1139539913106628722),(310,1058472917770510450),(312,108211921663782136115421222),(318,128657893703713),(319,15089702383366206349327),(321,63228831555671),(324,517972787932028935),(325,58830448975883),(326,1035947767103152150),(329,17594266632214),(330,9335061429124296605724),(332,86442144147048117584379915),(333,119858982486106),(334,132506990731472),(335,1139539913844637810),(336,1058469622188712090),(339,1085496717980590253),(340,7674638256168789745799),(358,131955691233424),(371,7870515857365382719099762496520224),(379,6510313504),(381,1139544861915750605),(385,58830449360938),(389,1540414696841625607),(390,86871620321313),(394,1585320401255899168),(397,1080992018707652811),(399,503638508409663170661393010583121042931746),(400,199018853261347),(402,119856968712247),(403,1044962122311319761),(406,132506654998704),(408,409860003831472142),(411,76472897009856740022730866),(416,563012083009585200),(419,563013732679901244),(424,183624683593798),(425,13429788193594314154028),(431,10551803340134145040398),(437,222109200908327),(438,1139542662825083061),(441,183623811153990),(442,183623811153934),(446,193521630584864),(449,11585118278274758623263),(450,413),(455,1080963972637048864),(456,68726725247035),(457,7584096348),(462,129207784349810),(465,109412398879118454434881627),(477,1558304301117038618),(478,123155906756641),(479,8634112177563386011744),(481,120410953375858),(484,120410684416114),(485,8338910223695174844530),(486,481941791085092944),(487,1085496718316142765),(492,118209983725626),(497,121510666362994),(499,188023401275474),(500,277328793864097631546246447120),(501,188022327492630),(502,188022327394326),(503,4026925088),(505,32438814507037),(507,1139539913509404845),(509,139104060407922),(514,1139544862318485692),(517,5839044630),(522,950361788171845811),(528,1558296054712647754),(529,132506654974128),(530,123155772538913),(531,1558295504352788506),(532,129207784546474),(533,9335110967620351402099),(543,8670960626972396986483),(544,6912925718),(550,123313975794438577060413468),(552,13355960682153648021546),(556,8634112156672665083962),(561,8080367511959551344662),(564,2332724718724998253256490438705158),(569,9297996736012726255648),(570,9298172442926029996188),(572,1139543212648169648),(574,58830046847058),(576,132505379643537),(577,8670987648570161209459),(578,8855419042361449373723),(579,9298140883638609731611),(581,17594266632209),(583,517946396431958042),(585,9298244509318174712016),(587,28723617905),(594,199027308847139),(595,194621209395299),(596,15705333875),(597,129208120270962),(598,15705358563),(599,15436898419),(600,10551929453568162258970),(605,76171219020334484220420210),(606,916146359274931756155043266610),(607,1058470170803470504),(619,9298240005718076661856),(620,420),(622,1067473522573025395),(623,2535583484941555220921680679804962),(632,132505111224489),(638,1630361895557357579),(639,123155906691105),(640,32989308600346),(647,9298167939323516395550),(655,202317723697169),(657,132506655137965),(660,343),(668,132506654777458),(670,1135039063399170220),(676,123155503128600),(677,1657386792527724592),(680,1139544860908757149),(686,517973337956999210),(688,139101979770994),(689,1062978719843696715),(692,139102986346675),(704,139103389237362),(705,963870386419859479),(706,16980549746),(707,16443416690),(708,16443154546),(713,1135041810500321395),(717,15089945614031377539106),(719,10551929453568162258958),(720,1711436585663037500),(723,32040223802813787805122570),(725,159),(731,432),(733,68725986557981),(734,15100985430),(735,7584096288),(740,14315123789751604543522),(743,15089887040847405711394),(744,3449143),(745,1139543211977171104),(746,3514655),(747,3547451),(748,111229698818183583327068231),(750,202317723664401),(751,3318043),(757,1657386792527921249),(758,117279012875835595676778534),(759,14362820694),(760,1139534415481421978),(762,111829881547431942942285874),(767,3186987),(769,67707963312575267686416417),(770,777461105199692869803893514289),(774,7342856270845887814182767992504394),(775,1139531664151781490),(777,3547447),(778,1288047087694594065),(779,3416379),(781,32989308665882),(785,9298140884736309698590),(786,3547457),(787,3285353),(793,86441553801713007995387935),(794,53328394534929),(795,3514715),(796,3514703),(797,138550948626493),(799,1085494517279613073),(803,1013393482733314071),(805,68723436568618),(807,8671014676764995158130),(808,183),(809,12765664862997775466522),(810,1080966171660525626),(812,1085496717980950733),(813,1058470170803372146),(814,68725987041312),(816,70730646787462470421659686),(817,6368939089060312379133258705018920),(818,47833453879327),(825,1080987066475348001),(826,10604478497),(829,1139539913106628796),(832,3416427),(833,4612194978517769216032),(834,3579028655864109285398),(835,9298240006267967348906),(836,132506655056048),(839,963870379506655255),(841,139102315233394),(845,17594266599438),(846,1080963972637270070),(847,9298240006267967611082),(850,9335151511563212128465),(852,123323641973908741550309414),(854,16376455337),(858,68722698223645),(863,12322934004627232448586),(864,424),(868,8670983144970533838963),(869,68723436552224),(874,127008761372873),(880,6510215200),(886,139103388975218),(891,53332488618016),(895,14315123791400871985186),(907,16980443250),(931,138554908246131),(937,1058472919582457970),(938,193520556703775),(942,837768498281513018),(951,517946946456313882),(954,1135006073687965820),(959,990912328974811250),(960,9335070434673949311090),(964,1080987068353953824),(1000,8043744286519219970071),(1018,1008905284121591904),(1045,1504264404458881094),(1051,1135039612953878729),(1053,8264979067335235330075),(1063,3547423),(1066,86441775180671684450902047),(1069,14020088508102268911676),(1070,12765709907790410276893),(1071,76472675437228434505547921),(1072,1139543212648366288),(1079,3481935),(1095,102264782405687),(1096,111829881506892948957519927),(1098,3449175),(1104,108207347069405839422177310),(1117,1139543210634641553),(1128,8633787858466026315806),(1132,132505111175335),(1133,8486340030308973068315),(1138,72846488535438871534043280),(1141,120410080493651),(1143,3449203),(1144,1135037413930401964),(1147,9298240006267967209642),(1150,129207784136843),(1151,8892393616199057277072),(1152,1139543212648317098),(1156,139104060407989),(1157,11585073225236054728730),(1161,9335151500564874297500),(1162,1040455773099180166),(1165,3449191),(1169,120410617782426),(1170,124806650757288),(1173,1139543212379734221),(1175,123709823721632),(1177,9335151511563212128460),(1187,120960977551507),(1190,30225396254380090508771338),(1191,130306826453197),(1192,1044962122311000233),(1193,127558852821206),(1197,563003285842837578),(1201,1008926173902356513),(1204,13356005721448725102666),(1205,123708816728209),(1212,132506655146198),(1213,1040418382992457758),(1215,708177872841491411418101317646),(1217,1035914781552861214),(1219,810742502202261534),(1234,6862891436128740794384),(1235,3514711),(1239,1085496718383489169),(1246,111829918476942290041921591),(1258,132506655146150),(1266,1139539913106604205),(1276,8301872591221211742263),(1278,9298244509318241452204),(1283,1139539913509036205),(1284,123159598211216),(1286,1139543212648366256),(1290,9298140900131283918875),(1292,1139544861982433437),(1293,8043618171438351753274),(1297,8744693534779314937998),(1298,1080950778497736734),(1299,16376537319),(1305,1139534415481405600),(1311,1139531116342124698),(1313,121510666264714),(1321,1053965468711075873),(1322,1053921485226065969),(1323,981871590655082529),(1324,1053928081825472543),(1327,13208332681418425950259),(1328,123155973406774),(1329,1080983763846643793),(1331,123155906789409),(1332,1139543212648112304),(1333,981870487184031777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81e08489830815 0x1940a58041010d 0xd441c083e708d2 0x32c427889510de) (w 0x136436082f70dc2 0xa8e18484410b6e 0x6ce0d980890c01 0xa9612283b10f59)) (q (w 0x181215ac83b0fc5 0x33401a42bb85be 0xafe40482a2806b 0x56a06dc0cd01b5) (w 0x1ebc3cc82c18576 0x38430b87650fe6 0x3343ab82a28587 0x81e10380cd0f36))) (q (q (w 0xa8e12282e3052d 0x185c1c2861f0459 0x18cc3de422d81c2 0x2452165c7f10f4e) (w 0xacc1004007800e 0x1fec3ff87f90403 0x7b2167c7650fe6 0x137c0df42d18466)) (q (w 0x16066800485a7 0x1b5c16ac3890dc1 0x29433642d7819a 0x6dc3c842db894e) (w 0x10a402642df8f62 0x8ec0eb83cb0ea6 0x17ba026c3830a02 0x1c0211dc6470802)))) (q (q (q (w 0x2c2f742e382ee 0x4442e4400b819a 0xc8c20f81c085d3 0x8142ee83750026) (w 0x18c113838b00ee 0x4e07e83850d2a 0x1bea031c0cd0475 0x58c33a86d902b2)) (q (w 0x444030407782be 0x77c044860680c3 0x57e2df87b881fb 0x894032806702ad) (w 0x7060ad869b0442 0x8ee2d3806506bd 0xbae1ab85d906a1 0xbb625a84b70bd5))) (q (q (w 0x552177c1d9052d 0x118a178c0f50562 0xbd6066829301e2 0x17ba0a6c0c90299) (w 0x9fc149413b8276 0x30c052427f8d36 0x28ca052c27f0192 0x11542e981950d4a)) (q (w 0x98404681388193 0x4e615881fa811b 0x21a0cac0f10a01 0xea419a80b9028e) (w 0x1c8c2308a3f0866 0x7ee18480f101ea 0x1ef417cc65d0f59 0xc0608d85c885fb))))) (q (q (q (q (w 0xc160ec851d09f1 0xa3c27c83530605 0x173c34886af01b2 0x136447782ad055e) (w 0x7640fe84f8861f 0x5401e808883fb 0xa3c149814b0606 0x1abc06c82470522)) (q (w 0xab415785cf033a 0x136447782630baa 0x1ca40bb8708807b 0x91e1d485f08113) (w 0x98c2ea823b0271 0xa3e06684408477 0x1102148c4550529 0x4ea0a3c087028e))) (q (q (w 0x55a05ac0b5019a 0x56c03282250442 0x17c08880c080cb 0x1b9a060c2930b6e) (w 0x3043fb8709015e 0x20043b4879f0176 0x98c2ea814b0526 0x4ee168801a8183)) (q (w 0x43421b82bd05cd 0x22c06584330156 0x51c22083350082 0xe1435c861f0832) (w 0x12dc2d0404181e2 0x1944002408b8972 0x2bc3de40cb8882 0x682057c6d90df6)))) (q (q (q (w 0x33a086c0c503f6 0x285431a41478a4e 0x61a0abc7ff0dde 0x8741f782ab065e) (w 0x1eba0c3c861141a 0x87437081570d96 0xcbc50480d50846 0x9bc02d41fb86f6)) (q (w 0x289c02281230e8e 0x149c1f782ab0c76 0x834196829d043a 0x13940a0818703f6) (w 0x4642c78174808b 0xcb202dc52510c2 0xfe40ba426f84a6 0x6437080bc852b))) (q (q (w 0xe6414a85ef0246 0x11402d826f06f6 0x1ac0c4401989ca 0x14c41b081cf1212) (w 0x275406784231256 0x236410c8238808b 0x1140fd820d065a 0x6425489d512f2)) (q (w 0x25e414a826f008b 0x6600c84a9008a 0x12ac022c0d10371 0x139438b405b804e) (w 0x3462c48596817b 0x83406881dd0399 0x5943db40d189ca 0x87406b86d90f5a)))))) (q (q (q (q (q (w 0x35433384230c4a 0x2a441b81570eaa 0x2f4068837b1412 0x16e00c805b0282) (w 0x8dc054c5390399 0x34602d8019041a 0x3440ba85870b2d 0x66272801900b6)) (q (w 0x19202dc6510021 0x95417640d180ce 0x1eb402587bc81af 0xe1c02980468097) (w 0x1a7453186550206 0xa1c1248702808f 0x1b820abc2b50f32 0x19440ab8047808e))) (q (q (w 0x19e033814c82af 0x55a0a6c0cd0381 0x47434540198032 0x40427b804f03ee) (w 0x17541818681062a 0x98c19d80e10cbe 0x13e22c87b7070a 0x155a08ec4070e01)) (q (w 0x9ac0674147828e 0x51e0ba814682af 0x19743d388110481 0x8b43f841658206) (w 0xbf40b287e50f2e 0x11c25784f5004a 0x59653186e0808f 0x11e3288019008d)))) (q (q (q (w 0x1b640a3c233028d 0x4220c4c3f905aa 0x6242f781b9819a 0x197437741cf8f22) (w 0xb5436f41f785aa 0xfe4104814703ee 0x7de29283fa828f 0x197417b87a7086e)) (q (w 0x1f4414641fb90aa 0x98c2ea81fb046f 0xb740e781470bde 0x11c32880190282) (w 0x20443b98064828f 0x197400a87a7104a 0x55c0e7c0290662 0x33400e41fb87c6))) (q (q (w 0x57c0fd85ef0052 0x1944023814702ca 0x1eb417c804e808f 0x12cc0db404f8a7e) (w 0x29415686af01b2 0x40425282451216 0x40c014865d0022 0x136447782630baa)) (q (w 0x38434085b70bae 0x101c14d40a5809e 0x17bc1da8120828f 0x7f425e856b028e) (w 0x56c12284a309fa 0x1d8c3f287970fd6 0x174402780a50fd2 0x38434084d911de))))) (q (q (q (q (w 0x76c06b8064809f 0x44252890b055e 0x5408185b70bae 0x1e240b283310052) (w 0x640708681009e 0x11ca027c0470ca2 0x3341f640a58412 0x269c05285ef0612)) (q (w 0x2963da879104c6 0x1e9c4088773036d 0xf8c19b80290cba 0xb2a052c0a5095a) (w 0x197413185d50416 0x12b405280d78bde 0x476143811c814b 0x1e5c08e82370bdd))) (q (q (w 0xcdc0e740a5814a 0x2940af84ad07c6 0x1fc206bc4ad01ae 0x80421b87d1066e) (w 0x1fb43f586f70382 0x1d8c3f28a630f2e 0x13c052815f01ae 0x194400c8047095a)) (q (w 0xa4066823c808f 0x1ebc3f1879903f2 0xa60a08651008e 0x25e2023c21d04a1) (w 0x13e27281870952 0x2b206bc69f0865 0x16fc15f40ad822e 0x11e02386ca823b)))) (q (q (q (w 0xb5436c82530d11 0x334069859e828f 0x98c2ea81470bde 0x86434440d38f22) (w 0xb740c384a913aa 0x8cc344414789ca 0xb7402382d50dde 0x51e0698141028e)) (q (w 0x20443b984f50581 0x25e402384a90f4e 0x51c2db804f0bae 0x5c423c404f81a6) (w 0x22ec06740d38a4a 0x25447f41478466 0x7f404841658a4a 0x8740b286e90946))) (q (q (w 0x1b9c37186d302b6 0x12bc29f82d50dae 0x166426c88ef1236 0x51e1ec801b028e) (w 0x5962f780db0021 0x13c0708681028e 0xfba0a3c0290ca2 0x6b44a6814503e6)) (q (w 0x157427b820f067e 0x1d7428984db04be 0x13c40f684810ab2 0x6c0ba87b10466) (w 0x196436c87b708b2 0x1ed43c880d505aa 0xfa20b8c3f9095e 0xc140e581878502))))))) (q (q (q (q (q (q (w 0x1b4c37486cb0946 0x6b637786e70dc6 0x6de402822d1041 0x157425181d90121) (w 0x23bc48d881b1022 0x61a0e7c32109b2 0x192c04581cb03e6 0xc840e782b30d96)) (q (w 0x8cc0f68513036e 0x19640088245035a 0xe1435c853f01aa 0x5c416a801b095e) (w 0x1e7a0b8c40307f2 0x17bc0a080db040e 0x384340814702e2 0x13e3288029009e))) (q (q (w 0x15406741478f12 0x12a42b583a90806 0x25406740558942 0x56c0f48808812b) (w 0x2b40074171870a 0x52a004c0090e5a 0x1754033806501ba 0x16fc004400f84c6)) (q (w 0x6f436a80e9020a 0x23bc122805505e2 0x15404a801b09b2 0x13644778011048a) (w 0xa40278651028e 0x992004c65102ca 0x253c2d64055850e 0x15ac2bd83a91266)))) (q (q (q (w 0x15400840958ace 0x47206ec651009e 0x17bc06d879f0eae 0x13c328800901ba) (w 0x7cc07d824c8013 0x1dbc10a82850502 0x20940b882b30c96 0x16dc2eb876d1012)) (q (w 0x91413185d500ce 0x1dac0f0877281bb 0x372074c18f0326 0x16c06ec1470b7e) (w 0x42082c04f0012 0x274472401181ba 0x75416e894f0efe 0x43c1e184e5019e))) (q (q (w 0x37604c84ab0806 0x248c05d80f10d09 0x195420380cf0df6 0x19205dc0210786) (w 0x14c00f80e905da 0x98c34a85d500ce 0x12ac08783c3070a 0x8404c80dd0176)) (q (w 0x41432880290282 0x18fc32784ba803f 0x392029c4e50466 0x2f402982f505ae) (w 0xa4328814105ba 0x2ee00f85ef020a 0x17bc05d82f50039 0x763288029003e))))) (q (q (q (q (w 0x160437683c9017d 0x1e9a00fc02103ce 0x1e6c20c801f014e 0x1425680210bde) (w 0x842f783090882 0x6340d9401f8f3e 0x91407d827b038e 0x1e623080788043)) (q (w 0x2ee24f892f074d 0x3f205ec3430261 0x30c0c7803b03ea 0x5600a876f091e) (w 0xb7a05fc19305b5 0x17bc04c87ad0eb6 0x30e2568791019a 0x16002816d0bdd))) (q (q (w 0x3763da81790f59 0x8144d240e58a52 0x3f613185d50526 0x1d32025c6550095) (w 0x1974053411d8b7e 0x1bb420a8580814f 0x51e04c85ee8263 0xadc3a0825d0385)) (q (w 0x144c2b1414b8e26 0x53c23a800282cb 0x6a001c1d3006e 0x86c00d41718462) (w 0x61e10b801a82f3 0x6a0d6c2a70035 0x6ec00d41b384da 0x6f60de801a8377)))) (q (q (q (w 0x6a0e1ca070035 0x1b400d41cf92a2 0x756115801a80db 0x6a04ec09d0035) (w 0x4fc00d402f805e 0xc6018801a827f 0x6a0b5c16b0035 0x62400d405380a6)) (q (w 0x62606281a08037 0x12aa003c925000d 0xfba0d0c4a11122 0x16fc3ff41d98556) (w 0x243d741db904a 0x4743a141e18e76 0x47400482c2823b 0xf8a0f6c4f504e6))) (q (q (w 0x4720abc157021e 0x7b40ab80330372 0x43415a415784e6 0x152a086c16704b2) (w 0x141c0eb85130546 0x289435f83350a22 0x624257810d0e86 0x1a540708617049e)) (q (w 0x88c1318639070a 0x9aa086c15704ae 0x299c086812308de 0x4362d58157077a) (w 0x55e25c84b30acd 0x91a0dcc3ff0219 0x12c407280b901e2 0xc242db884f019a)))))) (q (q (q (q (q (w 0x16ac39d40b98f6a 0xcc08680b903eb 0xc020fcc2730372 0xd42588017031a) (w 0x104c37941fb8b3e 0xfbc15781fb03fb 0x213c14382810576 0x55c2db85d70c26)) (q (w 0xa1426c88ef048a 0x6e401981f90b56 0x6e608684f504e6 0x39a0fcc52b01d9) (w 0x104c076830d12d6 0x6e4103c5ab01cf 0xbec07641b9821a 0x43608681b90b0a))) (q (q (w 0x6e63d781050e75 0x4143ff42098b56 0x23bc0ab822d0ea2 0x91408684f509b2) (w 0x592105c5ab0412 0x192c4ad839103ae 0x21408187430a1e 0x7fc0c489630762)) (q (w 0x10dc3014085848a 0x1a1c28982130722 0x1dbc0eb80f10a12 0x9140ff82b30c96) (w 0x82c257810d049e 0x61436c41658b56 0xa1c1f786fb044e 0xb9a0c2c9f90c76)))) (q (q (q (w 0x2ac15e80e3086e 0xe409b80f101e6 0x3342cf84b101ca 0x19c0c283ff0066) (w 0x17544d3861f0d72 0x1ee439d8497070a 0x1d6c3d887b50f7a 0x2ae0b2810d04e6)) (q (w 0x25fc50a80150525 0x23bc0ab822d0ea2 0x9142db84d9109e 0x209403181c0802b) (w 0x55c11687510ee6 0x2ac12284d911de 0x16ac0b2810d09ea 0x38e0d386d88157))) (q (q (w 0x96203bc0770e75 0x3b2079c751142a 0x61606281378d92 0x69c0a882cd01d5) (w 0x192c12e81d701d7 0x9140c280f30566 0x594257810d00ee 0x2ae2d580ab02a6)) (q (w 0x54614384130df5 0x7020b2c4130e11 0xacc1c286b90116 0x9fc05f86a88417) (w 0x3fc105881700ce 0x136448d884f02aa 0x90c13b82750322 0x16dc2eb82810cc6))))) (q (q (q (q (w 0x1ae404586cb0396 0x1d0a0c8c2b3070a 0x644105c74d06fa 0xe1432f84f503b6) (w 0x76e3c480ab021a 0x14220816d0065 0x5b63da80ab04e6 0x18c0be820501c5)) (q (w 0x213c0ed873b02da 0x70441240e38b6e 0x140c887731022 0x2ac08684f504e6) (w 0x1bca002c0e303b6 0xacc143820300e2 0x76c08680050ea2 0x1607183850c3e))) (q (q (w 0x20944bf806700c9 0x13d40c887731022 0x16dc42780ab021a 0x1bca032c00501c6) (w 0xacc143820302b2 0x1403287510296 0x4341c2861f01c6 0x23a002c5ab03b6)) (q (w 0x6240b38a2500e6 0x1ce332874280cb 0xe1432f841900ca 0x7fc13189a70c72) (w 0x246c0cf82570612 0xe4a032c18909b2 0x1cc0b3812d0c46 0x43412b830900ca)))) (q (q (q (w 0x16ac00281890156 0x93a002c005040e 0x13c39d4065810a 0x1644202404f8f5e) (w 0xa5c0b8817f0556 0x240407c81d714d2 0x1ffa047c6590a4a 0x2ae116875101b6)) (q (w 0x55c04780cf0066 0x16dc26c85d711de 0x12bc32c84f504e6 0x38e002804f048a) (w 0x21c1b98143045d 0x144428983350722 0x192c3b781d70a12 0x98c0ff86390566))) (q (q (w 0xc24122825301a6 0x62412b824f09fe 0x34e257800501c6 0x9427a8015009d) (w 0x19400284af01a6 0x12bc00280d3004a 0x32c01940658b56 0x1ebc3da873b0036)) (q (w 0x1964091401b8b56 0x1d44147881a8197 0x1d244c18a5e81a7 0xa1414080db0cc6) (w 0x34c15986cb0116 0x101c01980cb0942 0x175c1c286b909ea 0x6c26c891b0b6e)))))))) (q (q (q (q (q (q (q (w 0x142d582730136 0xa1c38840cb80ca 0x17b207cc6cb01c7 0x3ec08d80bf04ea) (w 0x554033866301fe 0x1c1437982850502 0xa1c15987090dea 0x13d406580f901c6)) (q (w 0x16dc2eb884f0a7e 0x26c00d84d91236 0x19400285ab04e6 0xcc13b844080cf) (w 0xa1414084070cc6 0x56c14382b30e06 0x1fcc3fb87430ffe 0x26c00d80670eca))) (q (q (w 0x1942d5827309ea 0x6e2db85d7000a 0x19e0348029013d 0x1d443a1865d0e81) (w 0x16ac00d80670052 0x6b44c3401b800a 0x48a033c5ab073a 0x128426384db135e)) (q (w 0x16ac0b3803100ce 0xc2426c891b00e6 0x62412b84ff077a 0x1403285ab0036) (w 0xc618480a68037 0x223a012c08f0049 0x33410286d900e2 0x223a032c5b7109e)))) (q (q (q (w 0x19439d806782f6 0x3340fa4073829e 0xffc019807301ba 0x269c00d800504e6) (w 0x175c160407384c6 0x23bc12281570b6e 0x5ec071408f89b2 0x18ec243876e8137)) (q (w 0x1d4404d814f03a6 0x941168773011e 0x23bc039824502ae 0x13d42db84d90bae) (w 0x9600284af0036 0x74a039c19903ed 0x10403d86d90306 0xcc06684b1040a))) (q (q (w 0x9cc2d5873b07fe 0x213c3da87b10eb6 0x9403987bd0b6e 0x3b2047c0050036) (w 0x1104044409b8cb2 0x260c450408985e2 0x9dc04d84a10112 0x72c140866304ea)) (q (w 0xa1c15986cb0116 0x1ae403984f501a6 0x246c2db85d7070a 0x23c1ff803309b2) (w 0x6c01285ab04e6 0xb2c3a8409b800a 0x52c0bb86f2814f 0xa0433182770112))))) (q (q (q (q (w 0xacc365808b0396 0xcc04d80a7050e 0x1ae442785d707fe 0x9cc27a83850b6e) (w 0x16ac047801b00e6 0x19d2012c025000a 0x940a981d30b56 0x5ba002c0050036)) (q (w 0xc4c0da401b8226 0x4544f2819b124a 0xd0c09f8909024a 0x14067852b08ba) (w 0x1ce2378550804b 0x16ba02ac27300a9 0x164416281230a56 0x26e0a68032811f))) (q (q (w 0x21840e685910231 0x1394034852502d6 0x254a053c00503da 0x62c26940bf89da) (w 0x16ac05340cb89da 0x37609183bc814f 0x299c0478167130d 0x16ac0dd81c3077a)) (q (w 0x1542047c0a7000a 0x1644091842500de 0x3ee091854881f3 0x29c062842b02e6) (w 0x1f40d08a6a821b 0x3e203ec189000a 0x722039c59100e6 0x13644778567054a)))) (q (q (q (w 0x24942968a18822b 0x1cc08a857b0d5a 0x1364477810d00fa 0x624002808f0942) (w 0x70c3fa407d814e 0x31424180cb01f2 0x24240288a42811f 0x3e429584290a0e)) (q (w 0x1bc1ad812280a3 0x2fc25f87f507ee 0x314002808f00a2 0x3ea028c07d014e) (w 0x29c062842b050e 0x1f8c03a81a080df 0x1f43d7805100de 0x1460538189000a))) (q (q (w 0x5a2037c5ab09fd 0x119c21489090376 0x1d60e180ed0a56 0xb2203ec1f91211) (w 0xa8433d80250226 0x1f403a80ed0d92 0x96002805108aa 0x944f2834301d9)) (q (w 0x142012c05108aa 0xffc028407d81da 0x128408a8032811f 0x14ac2d6857b004a) (w 0x1403a807d08ce 0x96047805104e6 0x14639d80db0f5d 0xabc3b98285063d)))))) (q (q (q (q (q (w 0x9140ab8297045a 0x1426184f500a2 0x23bc2db85d7004a 0x33c019407589b2) (w 0x245203ac27300ea 0x31427f83bd0552 0x97c18d807502a6 0x5e40c3816909aa)) (q (w 0x75c28385ab0376 0x1401288f70a7a 0x1d4067897880eb 0x6f40cb4075800a) (w 0x35c34f894711fa 0x19641a184290906 0x1d6012800500ea 0x123c2b580f111d5))) (q (q (w 0x1f626c88ef048a 0x2aa028c24f00a1 0x9140ab802509ea 0x14626c88ef00a2) (w 0x12840eb850500f9 0x16ac06e805080fb 0x23e13980cf0066 0x1c6a053c24f0371)) (q (w 0x1ef40dc81ab0036 0x9403e87b90f5e 0x299c028401b818a 0xcc21f845f0b56) (w 0x1d4139850d0036 0x6e047834305e6 0x23bc2b582450411 0x253c06283a909b2)))) (q (q (q (w 0x1d4250801b09ba 0x61c211401b811e 0x14047801b038a 0x1462d5824e8037) (w 0x52025c04b0f5d 0x94025807589ea 0x29a025c01b0b56 0x6844b1407d8b56)) (q (w 0x23bc2d58189010a 0x9400d800509b2 0x2092025c04b00fa 0x55c11687ff03d2) (w 0x9141c284d911de 0x6c0128074810b 0x48a00dc5ab00fa 0x16ac27f83bd013a))) (q (q (w 0x6e002804b0036 0x943c484f50109 0x28242c98a268097 0x12c10683cf046a) (w 0x6c0d28025000a 0xa0414285a68097 0xacc325861b007e 0x13d42d581ff0e8a)) (q (w 0x1bfa03ac24502ce 0x1d0c2ff8035038e 0x62427a85ab03be 0xfc30987f30eca) (w 0xacc32585b70c36 0x1f412280750ffe 0x12c00d81f1004a 0x6c1ff81368037))))) (q (q (q (q (w 0x4e009848a807f 0x286c0be811105cd 0x4c36c81a70c76 0x1ae442786390202) (w 0x16dc131861f0bb6 0x1ef43d6873b070a 0x130c3ad87b10f72 0x5400d8025000a)) (q (w 0x16ac01f802509ea 0x5627281268027 0x4e00d80050026 0x3ac0d081a701ed) (w 0x23bc15981d704ba 0x1426c80f30c96 0x1dc0c2824502a6 0x9400981890036))) (q (q (w 0x1400d80150b56 0x5600e87ae8027 0x1d943f980d10ff5 0x54005801d0d36) (w 0x1400984f512f6 0x2f432d400b8b56 0x2c09a83ff017e 0x2e00980050956)) (q (w 0x1d4c06b81d70329 0x314255829f017a 0x2c13980050026 0x258c15a804c802b) (w 0xacc2db85d7002a 0x13d44bd81ff02ce 0x4c06284ab053e 0x2c0288273000a)))) (q (q (q (w 0x69c05d40158b56 0x196c33a834308ae 0x6cc00a81350b56 0x4c00581530956) (w 0x9c022400b800a 0x1400984ab0016 0xa441df8094800b 0x23bc08e810505e2)) (q (w 0x14053824509b2 0xce41e8844c8017 0x18341c8800f0ad6 0x135c3ff87fb077e) (w 0x9cc00882f10eca 0x55c20c80e10d02 0x1426c88ef048a 0x6dc053800b023a))) (q (q (w 0x2e00280a70016 0x2e00580290239 0x63409080ff04b1 0x6242db8613006a) (w 0xb940df400f848a 0x3c3a687330023 0x38434083050afe 0x15ac1da81570ace)) (q (w 0x91426c88ef0946 0x1e404a40138312 0x22444b1801303fe 0x95c02884a3048a) (w 0x23bc005818914a6 0x2e2d5800509b2 0x1cec009c0b90b79 0x14064806704e6))))))) (q (q (q (q (q (q (w 0xae44a640158016 0xa0411081448037 0x25a4021801b07de 0xa1400a87bd0146) (w 0x1ed422c87b70f72 0x1407086810f62 0x29540ac8646802b 0xbc40ad81c10e56)) (q (w 0x604384401b8e96 0x1d2406088db050e 0x1234139801b0946 0x1364477824502ae) (w 0x205a00dc0050326 0xa1c3854025825e 0x128c1438708804f 0x9400d817b004e))) (q (q (w 0x23bc0648455012a 0x914005800509b2 0x7ec019401b802a 0xc142bf86f307fe) (w 0x213c13980e3050e 0x38434085b70c26 0x1364477856702ae 0xffc3474027848a)) (q (w 0x9425187490382 0x9140ab82730326 0x80a012c4d911de 0x9a01fc7510566) (w 0x6dc01282850826 0x6c00a800b000a 0x7642da40158b56 0xeec1ba84370a8a)))) (q (q (q (w 0x15ec0e8828b0076 0x15ac2b383d3076e 0x23bc13186370c72 0x1464289845109b2) (w 0x1a0419d84f70a2e 0xf440b0401b81c2 0xec1dd842706ea 0x8fc0a285cf0516)) (q (w 0xcec27b85190036 0x98c31b863908a2 0x1ec43ad80e10d02 0x1eb43db84590f6a) (w 0x143dc8285002a 0x6c1d187bc8037 0x1ed43db87b90f5a 0x5400280e10d02))) (q (q (w 0xffc14180328037 0x1413988150fd6 0x17d42098324804b 0x23bc13983ff0066) (w 0x592013c24509b2 0x6c0128027050e 0x198200ac00b002a 0x39418485f504f2)) (q (w 0x143da87b70f5a 0x54103800a8037 0x58c0d386e88017 0x8200ac74b14b2) (w 0x167c25880ff002e 0x82200bc035019a 0xa1c057402187fe 0x213c2cc80cd040a))))) (q (q (q (q (w 0x7d413980330b6e 0x82a010c2090042 0x9cc02a8033002e 0x184c42783850cbe) (w 0x2c01084c30b6e 0x5c0fe40258b56 0x213c13983ff0066 0x9414385b70c26)) (q (w 0x16ac00584c30042 0xe406380008043 0xac1f580810616 0x10dc095849f06f6) (w 0xcec1d886530842 0x1edc02880c90f5a 0x18e40c481530eb6 0x141318637134e))) (q (q (w 0x964078885e8003 0x960a981670fea 0x217c03681170161 0x34012898703aa) (w 0x54c4b1807900e6 0x361de8a6709fe 0x41c41582eb0351 0x31c32983d50e86)) (q (w 0x129419d847d0346 0x341d889bd02ba 0x12a413e81bb0446 0xe1434a81890016) (w 0x1a0413186370c72 0x4122815701c2 0x1426c88ef0042 0x62d5802101ce)))) (q (q (q (w 0x1b640d3806500f5 0xffc01984b10a3e 0x1ef439d8515014e 0x413987b70f72) (w 0x16dc42783850d2a 0x854174400d800a 0x6fc15981c10442 0x743b287fb0ffe)) (q (w 0x55c2db85d70016 0x82c26c88ef048a 0xa1414083850cbe 0x340008005036e) (w 0x564038825c8043 0x1d4401f86f30566 0x841ff8033002e 0x130c139800d050e))) (q (q (w 0xe1430f80010016 0x16ac2db8613109e 0x3603b80508017 0x55c1a3857f0021) (w 0x63c15984d911de 0x19cc12281ff0c96 0x34000800504fa 0x69c37740118016)) (q (w 0x863a8825b02c6 0x104c20481330619 0xacc42d8437093e 0x4400a82230042) (w 0x2c0a98001001a 0x16ac00283850d72 0x57c20987ae8003 0xdb2005c2870df6)))))) (q (q (q (q (q (w 0x9cc376813104ce 0x32008c001000a 0x1d32005c00b0b56 0x74256400d8b56) (w 0x26a00ac0050022 0x1d943f98019021e 0x12b40058273002a 0x5600080050022)) (q (w 0x16ac00a85bf0e85 0x1fec00e874c802b 0x4425685ab002a 0xb140034015800a) (w 0x1c5c0a484d1058e 0x540628a670d5a 0x12b400085850b56 0x1d42003c0050022))) (q (q (w 0x34c01940158b56 0x9cc01480198132 0x1425680070002 0xc1c26540258282) (w 0x1642a18815035e 0x80422185a7027a 0x3a4341822109be 0x136448d85b70bae)) (q (w 0x1ae4159808b0d96 0x9e1c282850502 0x9c24282f5028d 0x94159815501fe) (w 0x12b4005800104e6 0x52012c005000e 0x9c2015c025000e 0x150c336881504ea)))) (q (q (q (w 0x137c2cd8201042a 0x16dc2eb80e9004e 0x22c36584d91236 0xe1414086b90566) (w 0xc60188032804f 0x9401580270019 0x14003800b0002 0x1c00a801d004b)) (q (w 0x137c2a286e0802b 0x1ae404586cb01d2 0x32013c2b3070a 0x41408027003a) (w 0x540128005000e 0x2c00082cf0016 0x7fa006c005000e 0xb941a040158b56))) (q (q (w 0x9615980a10922 0x5401285ab0259 0xa04169401584fa 0x1fcc3fd84d70ffe) (w 0x3413e80150eca 0x2c0008005000e 0x6d417f8664800f 0x60c3078229124a)) (q (w 0xaac10884ad0b56 0x1a4c1d480b6801b 0x47c00689130ad2 0x37c077856106c6) (w 0x104c07680330b06 0x16142d583ff081e 0x400282730022 0x104c003400d800e))))) (q (q (q (q (w 0x1c3437a82008023 0xacc143808b0e16 0xe1435c801101c6 0x14000800b001a) (w 0x1cea000c007040e 0x1e2d587af003a 0x15a42b080cf0361 0x2e376813104ce)) (q (w 0x12b400585ab03c1 0x1e003800504e6 0x27a006c0930215 0x243fc40118b56) (w 0x140008069013e 0x961778090802b 0x16dc2eb84a3007a 0x23bc12281571236))) (q (q (w 0x1fda013c28509b2 0x4034809f0012 0x1aac31380968013 0x128c01380d9031a) (w 0xa0414280150012 0x1a42cc853f013e 0x426c88ef1236 0x92003c007048a)) (q (w 0x16dc2eb84a3061e 0x55c07086811236 0xa1426c88ef048a 0x2c2d580068013) (w 0x1e0028273095a 0x2e0e68591144d 0x1c5c03484a90376 0x4002800709ca)))) (q (q (q (w 0x12a40e7800a800f 0x42728069000a 0x9cc00980068017 0x4e00080690022) (w 0x2415782bb07dd 0xd400b81fb031a 0x16dc2eb8613109e 0x1364477824502ae)) (q (w 0xcc00882850502 0x1a429f827307fe 0x166400980070002 0x1bb42b481308023) (w 0x9cc25680110332 0x3b2008c007000a 0x4003801104d2 0x95a008c051000f))) (q (q (w 0xa5c2d5818f0012 0x175c008824505c2 0x1664000853f0b6e 0x81c003800504fa) (w 0x79c3c04011800e 0x1bb409883d70ad2 0x9cc25680110b02 0x1e00380c5000a)) (q (w 0x1c27287170016 0x17c14c40078002 0x1ad2005c5b7109e 0xa240f28121043e) (w 0x17d4066859f076a 0x159c2b584070066 0x16dc309884f04e6 0x2e00584d911de))))))))) (q (q (q (q (q (q (w 0x462d5804f0001 0x263b980091035 0x19742dd800d0ad5 0x1843a1874911a2) (w 0x6742e483e90bbe 0x1dbc10a818f03e6 0x2415986cb0c96 0x14fc0db8281050a)) (q (w 0x55c2db85d7109e 0x16ac26c88ef048a 0x1400380010022 0x42a009c051001b) (w 0x78c3b7836b0bbe 0x13f418482b3001e 0xc142b3856b076a 0x299c25185f50252))) (q (q (w 0x6242d581ff04ae 0x1364477800d04fa 0x1400380e10d02 0x2a006c013048a) (w 0x1c436c80fd04ee 0x5dc38d885d0f5a 0x3439d82870df6 0x1d6c13186370002)) (q (w 0x1ed400284590f6e 0x2e2d580070f7a 0x17241f4806103f9 0x1b2c10a818f03e6) (w 0xa1400482b30c96 0x3429f8281050e 0x42db85d7109e 0x2c1228157036e)))) (q (q (q (w 0x1400384d911de 0x53c00d40098b56 0x240c481530002 0x2e00684d911de) (w 0xe0c0d3814f14ad 0x4010800303d6 0x1c2db85d7001a 0x2c122800902a6)) (q (w 0x10401940038b56 0x30c05282930132 0x14256800104e6 0x1ed43d8875b0006) (w 0x7d43d780070f7a 0x64052400982a2 0x12b400382730ffe 0x2e0008003000a))) (q (q (w 0x26405a81090065 0xc25682730052 0x14159815501e2 0xc2005c00b0012) (w 0x1d1432e87410132 0x2c3a887430e92 0x1c00184ad04e6 0x5dc398400b800a)) (q (w 0x224019400d81c6 0x413980630132 0x141438003095a 0xb8c390400f8012) (w 0xa1c0aa8103001e 0x4178800d0566 0x7f2004c009000e 0x16ac0058009050e))))) (q (q (q (q (w 0x2b41e480b08013 0xbc15488f1129e 0x7bc0ba813b0902 0x94c1de867502a6) (w 0x15c478400b89fe 0x155c02e8a230106 0xf3419d837b010e 0x95c129800b12c6)) (q (w 0x54c256867509fe 0x42d5827d0312 0x2400280070006 0x54c0e986748007) (w 0x16ac00080030012 0x26029806e8007 0xa1c388840712f1 0x12a40038011008e))) (q (q (w 0x2e0018001000a 0x12a400580c512f1 0x2e0008003000a 0x1fc03581710eb9) (w 0x289c41b85870b12 0x40018007000a 0x1b2c3ba400d8016 0x108c10e806b02e2)) (q (w 0x20dc2c3858901aa 0x1c002800d144e 0x3600580030002 0x2c00680c50011) (w 0x260008003000e 0xa1c37d86cb0e21 0x148c4fe821d0826 0xc2728005000e)))) (q (q (q (w 0xc9a005c0090002 0x31401b84930166 0x1394004800b02a6 0x40018007000a) (w 0x894130823a8003 0x4e41f7861b03e6 0x1ce2001c0f50562 0x4143cc40058ca2)) (q (w 0x1e32880010e72 0x1e64014801d003d 0x1c32880010e72 0xb64000838e800f) (w 0x40038a61000e 0x260008004800f 0xa4c30d82250119 0xc07a82b107e6))) (q (q (w 0x1e8c02487390e32 0x43c887570f36 0xe2d58651000e 0xc003c0010045) (w 0x1e64082801e8007 0x2e00086510052 0x72c130861507d1 0xfbc30d884f03e6)) (q (w 0x3d415885b70272 0x1e443ab879b0e32 0x124001853f0002 0x24328800b0002) (w 0x2e000805a8013 0x400e86510f31 0x774054400d8012 0xc204802d0a46)))))) (q (w 0x14004800d0016 0x92c2d580070002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h28 h32 h39 h55 h59 h61 h95 h96 h97 h108 h124
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4141,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),(R u108 Z2256 108),Z3505⟩,⟨Z402,(R u32 (R u28 Z1395 28) 32),(R u63 Z2394 63),Z3803⟩,⟨Z633,(R u39 Z1751 39),Z2733,Z3930⟩,⟨Z816,(R u39 Z2016 39),(R Z2989 u60 60),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4161,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),(R Z2297 u61 61),Z3617⟩,⟨(R u65 Z449 65),Z1478,Z2488,Z3835⟩,⟨Z663,(R u34 Z1811 34),Z2768,Z3951⟩,⟨(R u82 Z907 82),Z2057,(R Z3199 u61 61),Z4045⟩⟩,⟨⟨(R u1 Z212 1),Z1242,Z2339,Z3706⟩,⟨Z522,Z1535,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z724,Z1872,Z2871,Z3971⟩,⟨Z964,Z2096,(R u63 (R u32 Z3273 32) 63),Z4083⟩⟩,⟨⟨Z305,(R u28 (R u18 Z1290 18) 28),Z2365,Z3759⟩,⟨Z558,(R u32 (R u28 Z1618 28) 32),(R Z2671 u60 60),Z3909⟩,⟨Z784,(R u98 Z1942 98),Z2921,Z3996⟩,⟨Z1053,(R u108 (R u98 Z2157 98) 108),Z3451,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4145,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R u124 (R u108 Z2261 108) 124),Z3525⟩,⟨Z406,(R u32 (R u28 Z1406 28) 32),(R u63 Z2401 63),Z3809⟩,⟨Z639,(R u39 Z1763 39),(R (R Z2748 u119 119) u125 125),Z3934⟩,⟨(R Z826 u96 96),(R u39 Z2020 39),(R u124 Z2995 124),(R Z4029 u23 23)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1205 u23 23),Z2307,Z3632⟩,⟨Z471,Z1490,Z2513,Z3845⟩,⟨Z671,(R u108 (R u98 Z1827 98) 108),Z2783,Z3955⟩,⟨(R u82 Z914 82),Z2064,Z3222,Z4051⟩⟩,⟨⟨(R u65 Z231 65),Z1259,Z2344,Z3721⟩,⟨Z529,(R Z1547 u96 96),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R Z747 u31 31),Z1898,(R Z2881 u55 55),Z3975⟩,⟨(R u18 Z974 18),Z2109,Z3321,Z4093⟩⟩,⟨⟨Z328,(R u82 Z1322 82),Z2370,Z3765⟩,⟨(R u108 Z595 108),(R u34 (R u1 Z1663 1) 34),Z2680,Z3913⟩,⟨(R u32 Z789 32),(R u98 Z1949 98),(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨Z1065,(R Z2192 u44 44),Z3462,Z4127⟩⟩⟩,⟨⟨⟨⟨Z88,Z4151,Z88,Z88⟩,(R u82 Z1120 82),(R u108 Z2267 108),Z3575⟩,⟨(R u1 Z423 1),Z1453,Z2450,Z3817⟩,⟨Z646,Z1782,(R (R Z2752 u119 119) u125 125),Z3939⟩,⟨(R u18 (R u1 Z838 1) 18),Z2029,(R u124 Z3004 124),Z4034⟩⟩,⟨⟨Z184,Z1215,(R (R Z2325 u111 111) u125 125),Z3652⟩,⟨Z498,(R u32 Z1503 32),(R Z2539 u97 97),Z3854⟩,⟨Z699,(R u98 Z1837 98),Z2793,Z3960⟩,⟨(R Z938 u23 23),Z2076,(R (R Z3226 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z239 65),Z1274,Z2356,Z3735⟩,⟨Z539,(R u127 (R u95 Z1592 95) 127),Z2624,Z3897⟩,⟨(R Z772 u111 111),(R u34 Z1910 34),Z2901,Z3980⟩,⟨(R u82 Z999 82),(R u34 Z2122 34),Z3333,Z4114⟩⟩,⟨⟨(R Z350 u103 103),(R Z1337 u92 92),Z2376,Z3787⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R u124 Z2691 124),Z3918⟩,⟨(R u32 Z794 32),(R u39 Z1965 39),Z2948,Z4011⟩,⟨Z1076,(R u108 Z2198 108),Z3467,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u95 Z1160 95),Z2276,Z3595⟩,⟨(R u65 Z441 65),(R (R Z1470 u31 31) u61 61),(R Z2460 u44 44),Z3829⟩,⟨Z654,(R (R Z1795 u97 97) u103 103),Z2757,Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),Z2053,Z3177,Z4041⟩⟩,⟨⟨(R u1 Z205 1),(R Z1229 u96 96),Z2330,Z3686⟩,⟨Z517,(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z720,(R u39 Z1855 39),Z2802,Z3964⟩,⟨Z953,Z2086,(R u63 Z3266 63),Z4061⟩⟩,⟨⟨(R Z294 u66 66),Z1283,Z2361,Z3745⟩,⟨Z547,(R u127 (R u95 Z1598 95) 127),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨(R u32 Z780 32),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3984⟩,⟨Z1032,(R u98 Z2148 98),Z3341,Z4118⟩⟩,⟨⟨Z383,Z1355,(R u63 Z2385 63),Z3794⟩,⟨Z628,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨Z807,(R (R u39 Z1984 39) u55 55),(R (R Z2964 u123 123) u125 125),(R Z4018 u23 23)⟩,⟨(R u18 Z1087 18),(R u124 (R u108 Z2252 108) 124),Z3493,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),(R u124 (R u108 Z2257 108) 124),Z3517⟩,⟨Z403,(R u28 Z1397 28),(R u63 (R u39 Z2396 39) 63),Z3805⟩,⟨Z634,(R u39 Z1752 39),Z2736,Z3931⟩,⟨Z818,(R u39 Z2017 39),(R Z2991 u60 60),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1199 32),(R Z2299 u61 61),Z3618⟩,⟨(R u65 Z450 65),(R u95 Z1484 95),Z2499,Z3837⟩,⟨Z664,(R u34 Z1815 34),Z2779,Z3952⟩,⟨(R u82 Z909 82),(R Z2058 u103 103),(R Z3200 u61 61),Z4046⟩⟩,⟨⟨(R u1 Z213 1),Z1247,Z2341,Z3716⟩,⟨Z524,Z1536,Z2594,Z3882⟩,⟨Z726,Z1886,Z2872,Z3972⟩,⟨Z965,Z2102,(R u63 (R u32 Z3274 32) 63),Z4085⟩⟩,⟨⟨(R u39 Z309 39),(R u18 Z1297 18),Z2367,Z3762⟩,⟨Z564,(R u32 Z1620 32),(R Z2673 u60 60),Z3910⟩,⟨(R u32 Z785 32),(R u98 Z1943 98),Z2922,Z3997⟩,⟨Z1058,(R u98 Z2160 98),Z3456,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1114 82),(R u108 Z2262 108),Z3546⟩,⟨(R u1 Z417 1),(R u32 (R u28 Z1411 28) 32),(R u63 (R u39 Z2402 39) 63),Z3810⟩,⟨Z640,(R u39 Z1764 39),(R Z2749 u119 119),Z3935⟩,⟨(R Z828 u96 96),(R u39 Z2021 39),Z2997,(R Z4030 u23 23)⟩⟩,⟨⟨(R u65 Z130 65),Z1211,Z2320,Z3635⟩,⟨Z472,Z1500,Z2525,Z3847⟩,⟨Z675,(R u98 Z1828 98),Z2787,Z3956⟩,⟨(R u82 (R Z916 u66 66) 82),Z2065,Z3223,Z4054⟩⟩,⟨⟨(R u65 Z233 65),Z1265,Z2345,Z3722⟩,⟨Z530,(R Z1548 u96 96),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R Z748 u31 31),(R (R Z1900 u97 97) u103 103),(R Z2883 u55 55),Z3976⟩,⟨(R u28 (R u18 Z981 18) 28),(R Z2112 u97 97),Z3325,Z4095⟩⟩,⟨⟨Z331,(R u82 Z1323 82),Z2371,Z3773⟩,⟨(R u108 Z600 108),(R u34 (R u1 Z1666 1) 34),(R u124 Z2681 124),Z3914⟩,⟨Z790,(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨Z1069,(R (R Z2193 u44 44) u59 59),Z3463,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4152,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1121 82),(R u124 (R u108 Z2268 108) 124),Z3579⟩,⟨(R u1 Z424 1),Z1464,(R Z2456 u44 44),Z3823⟩,⟨Z648,Z1792,Z2753,Z3940⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,Z3016,Z4036⟩⟩,⟨⟨(R Z191 u66 66),Z1218,(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨(R Z509 u66 66),(R u32 Z1504 32),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z702,(R u108 (R u98 Z1839 98) 108),Z2794,Z3961⟩,⟨(R Z940 u23 23),Z2077,(R (R Z3227 u125 125) u128 128),Z4058⟩⟩,⟨⟨Z275,Z1277,Z2357,Z3737⟩,⟨Z542,(R u127 (R u95 Z1594 95) 127),(R (R Z2641 u119 119) u123 123),Z3898⟩,⟨Z777,(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),(R Z3981 u23 23)⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3335,Z4115⟩⟩,⟨⟨(R Z351 u103 103),Z1341,Z2377,Z3789⟩,⟨Z619,(R u98 Z1735 98),Z2696,Z3919⟩,⟨(R u32 Z796 32),(R (R u39 Z1979 39) u55 55),(R (R Z2959 u123 123) u125 125),Z4015⟩,⟨(R u18 Z1077 18),(R u108 Z2200 108),Z3488,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1166 95),Z2281,Z3596⟩,⟨(R u65 Z443 65),(R (R Z1471 u31 31) u61 61),(R u108 Z2472 108),Z3830⟩,⟨Z657,Z1799,Z2761,Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),Z2054,Z3194,Z4042⟩⟩,⟨⟨(R u1 Z206 1),Z1235,Z2331,Z3688⟩,⟨Z518,(R u32 Z1515 32),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z721,(R u39 Z1866 39),Z2804,Z3965⟩,⟨Z961,Z2089,(R u63 Z3267 63),Z4062⟩⟩,⟨⟨(R Z296 u66 66),Z1286,Z2362,Z3749⟩,⟨Z551,(R u127 (R u95 Z1599 95) 127),Z2647,Z3904⟩,⟨Z781,(R u98 Z1936 98),(R Z2911 u128 128),Z3985⟩,⟨Z1043,(R u98 Z2151 98),Z3392,Z4119⟩⟩,⟨⟨Z393,(R (R Z1367 u31 31) u59 59),(R u63 Z2388 63),Z3797⟩,⟨Z630,(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨Z810,Z2011,Z2965,(R Z4020 u23 23)⟩,⟨(R u18 Z1088 18),(R u108 Z2253 108),Z3495,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),(R u108 Z2258 108),Z3521⟩,⟨Z404,(R u32 (R u28 Z1399 28) 32),(R u63 Z2398 63),Z3806⟩,⟨Z637,Z1754,Z2745,Z3932⟩,⟨Z821,(R u39 Z2018 39),(R u124 Z2992 124),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4164,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1200 32),(R Z2300 u61 61),Z3619⟩,⟨(R u65 Z452 65),(R u95 Z1485 95),Z2511,Z3840⟩,⟨Z665,(R Z1824 u44 44),Z2781,Z3953⟩,⟨(R u82 Z910 82),(R Z2059 u103 103),(R Z3201 u61 61),Z4047⟩⟩,⟨⟨(R u65 Z225 65),Z1248,Z2342,Z3718⟩,⟨Z525,Z1545,Z2610,Z3883⟩,⟨Z729,Z1887,Z2875,Z3973⟩,⟨Z970,Z2103,Z3317,Z4087⟩⟩,⟨⟨(R u39 Z315 39),(R u28 (R u18 Z1303 18) 28),Z2368,Z3763⟩,⟨(R u28 Z568 28),(R u32 (R u28 Z1623 28) 32),(R u124 Z2678 124),Z3911⟩,⟨Z786,(R u98 Z1944 98),(R (R Z2933 u59 59) u61 61),Z3999⟩,⟨Z1059,Z2170,Z3458,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1115 82),(R u124 (R u108 Z2265 108) 124),Z3547⟩,⟨(R u1 Z420 1),Z1447,Z2435,Z3813⟩,⟨Z643,(R u39 Z1765 39),(R (R Z2750 u119 119) u125 125),Z3936⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,Z2998,(R Z4031 u23 23)⟩⟩,⟨⟨Z139,Z1212,(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z486,(R u32 Z1501 32),(R Z2537 u97 97),Z3848⟩,⟨Z694,(R u98 Z1829 98),Z2788,Z3957⟩,⟨Z926,Z2067,(R (R Z3224 u125 125) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z237 65),Z1268,Z2351,Z3724⟩,⟨Z531,(R Z1549 u96 96),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨(R Z749 u31 31),(R (R Z1901 u97 97) u103 103),(R Z2884 u55 55),Z3977⟩,⟨(R u18 Z983 18),(R Z2114 u97 97),Z3327,Z4097⟩⟩,⟨⟨Z332,(R u82 Z1332 82),Z2374,Z3774⟩,⟨(R u108 Z606 108),(R u34 (R u1 Z1668 1) 34),(R u124 Z2682 124),Z3915⟩,⟨(R u32 Z791 32),Z1955,Z2946,Z4009⟩,⟨Z1070,(R (R Z2195 u44 44) u59 59),Z3464,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4153,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,(R u124 (R u108 Z2269 108) 124),Z3589⟩,⟨(R u1 Z426 1),(R Z1468 u31 31),(R Z2458 u44 44),Z3826⟩,⟨Z651,(R (R Z1793 u97 97) u103 103),Z2755,Z3941⟩,⟨(R u82 (R u65 Z859 65) 82),Z2051,(R u124 (R u108 Z3111 108) 124),Z4039⟩⟩,⟨⟨(R Z193 u66 66),Z1224,(R (R Z2328 u111 111) u125 125),Z3683⟩,⟨Z512,Z1507,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z703,Z1852,Z2795,Z3962⟩,⟨Z950,Z2080,(R Z3229 u128 128),Z4059⟩⟩,⟨⟨Z287,Z1280,Z2358,Z3738⟩,⟨Z543,(R u127 (R u95 Z1595 95) 127),(R (R Z2642 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨Z778,(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),(R Z3982 u23 23)⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),Z3337,Z4116⟩⟩,⟨⟨Z361,(R u28 Z1343 28),Z2380,Z3791⟩,⟨Z621,(R u98 Z1736 98),Z2700,Z3920⟩,⟨(R u32 Z797 32),(R (R u39 Z1982 39) u55 55),(R (R Z2960 u123 123) u125 125),Z4016⟩,⟨(R u18 Z1081 18),(R (R Z2222 u111 111) u123 123),Z3489,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2283,Z3613⟩,⟨(R u65 Z446 65),(R (R Z1473 u31 31) u61 61),(R u108 Z2474 108),Z3831⟩,⟨Z659,(R u34 Z1800 34),Z2762,Z3947⟩,⟨(R u18 (R Z900 u2 2) 18),Z2055,Z3196,Z4043⟩⟩,⟨⟨(R u1 Z207 1),Z1236,Z2332,Z3697⟩,⟨Z519,(R u32 Z1516 32),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z722,(R u39 Z1867 39),Z2805,Z3967⟩,⟨Z962,Z2091,(R u63 (R u32 Z3268 32) 63),Z4064⟩⟩,⟨⟨Z300,Z1287,Z2363,Z3756⟩,⟨Z554,(R (R u95 Z1600 95) u96 96),Z2653,Z3907⟩,⟨Z782,(R u98 Z1937 98),Z2912,Z3986⟩,⟨(R Z1044 u23 23),(R u98 Z2152 98),Z3445,Z4120⟩⟩,⟨⟨Z400,(R u95 Z1378 95),(R u63 (R u39 Z2390 39) 63),Z3799⟩,⟨Z631,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨Z812,(R u39 Z2013 39),Z2971,(R Z4023 u23 23)⟩,⟨(R u18 Z1089 18),(R u108 Z2254 108),Z3496,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R u124 (R u108 Z2259 108) 124),Z3524⟩,⟨Z405,(R u32 (R u28 Z1400 28) 32),(R u63 (R u39 Z2399 39) 63),Z3808⟩,⟨Z638,Z1756,(R (R Z2747 u119 119) u125 125),Z3933⟩,⟨(R Z824 u96 96),(R u39 Z2019 39),(R u124 Z2994 124),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1202 32),(R Z2302 u61 61),Z3620⟩,⟨Z455,(R u95 Z1487 95),Z2512,Z3841⟩,⟨Z670,(R u98 Z1826 98),Z2782,Z3954⟩,⟨(R u82 Z912 82),(R Z2060 u103 103),Z3220,Z4049⟩⟩,⟨⟨(R u65 Z227 65),Z1254,Z2343,Z3719⟩,⟨Z528,Z1546,(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨Z735,Z1888,(R Z2880 u55 55),Z3974⟩,⟨(R u28 (R u18 Z972 18) 28),Z2106,Z3318,Z4091⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1319 82),Z2369,Z3764⟩,⟨(R u28 Z579 28),(R u32 (R Z1630 u31 31) 32),Z2679,Z3912⟩,⟨(R u32 Z787 32),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z4000⟩,⟨Z1064,(R (R Z2191 u44 44) u59 59),Z3460,Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4148,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1119 82),(R u124 (R u108 Z2266 108) 124),Z3553⟩,⟨(R u1 Z421 1),Z1452,Z2449,Z3816⟩,⟨Z645,Z1780,(R Z2751 u125 125),Z3937⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,(R u124 Z3003 124),(R Z4033 u23 23)⟩⟩,⟨⟨Z172,Z1214,(R Z2324 u111 111),Z3641⟩,⟨Z497,(R u32 Z1502 32),(R Z2538 u97 97),Z3849⟩,⟨Z695,(R u108 (R u98 Z1836 98) 108),Z2789,Z3958⟩,⟨Z937,Z2070,(R (R Z3225 u125 125) u128 128),Z4056⟩⟩,⟨⟨(R u65 Z238 65),Z1271,Z2354,Z3733⟩,⟨Z532,(R Z1550 u96 96),Z2623,Z3896⟩,⟨(R u95 Z753 95),Z1905,Z2898,Z3978⟩,⟨(R u82 Z997 82),Z2117,Z3328,Z4101⟩⟩,⟨⟨Z334,(R u82 Z1334 82),Z2375,Z3786⟩,⟨(R Z612 u92 92),(R u34 (R u1 Z1669 1) 34),(R u124 Z2690 124),Z3917⟩,⟨(R u32 Z793 32),(R u39 Z1959 39),Z2947,Z4010⟩,⟨Z1074,(R Z2196 u59 59),Z3465,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4154,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1157 95),(R u108 Z2271 108),Z3591⟩,⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),Z2459,Z3827⟩,⟨Z653,(R (R Z1794 u97 97) u103 103),Z2756,(R Z3943 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2052,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4040⟩⟩,⟨⟨(R u1 Z195 1),Z1227,Z2329,Z3684⟩,⟨Z513,Z1510,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z719,(R u39 Z1854 39),Z2799,(R Z3963 u23 23)⟩,⟨Z952,Z2083,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4060⟩⟩,⟨⟨Z288,Z1282,Z2359,Z3739⟩,⟨Z544,(R u127 (R u95 Z1597 95) 127),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨Z779,(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),Z3983⟩,⟨Z1023,(R u108 (R u98 Z2145 98) 108),Z3339,Z4117⟩⟩,⟨⟨Z378,(R u28 Z1344 28),Z2381,Z3793⟩,⟨Z622,(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),(R Z3922 u23 23)⟩,⟨Z805,(R (R u39 Z1983 39) u55 55),(R (R Z2961 u123 123) u125 125),(R Z4017 u23 23)⟩,⟨(R u18 Z1083 18),(R u108 Z2250 108),Z3491,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1196 32),Z2294,Z3614⟩,⟨(R u65 Z447 65),(R u95 Z1474 95),(R (R Z2485 u111 111) u128 128),Z3832⟩,⟨Z660,(R u34 Z1802 34),Z2767,Z3950⟩,⟨(R u82 Z906 82),Z2056,(R Z3198 u61 61),Z4044⟩⟩,⟨⟨(R u1 Z211 1),Z1239,Z2333,Z3703⟩,⟨Z521,Z1533,(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨Z723,(R u39 Z1868 39),Z2859,Z3970⟩,⟨Z963,Z2093,(R u63 Z3272 63),Z4081⟩⟩,⟨⟨Z302,Z1288,Z2364,Z3758⟩,⟨Z556,(R u32 (R u28 Z1617 28) 32),Z2654,Z3908⟩,⟨(R u32 Z783 32),(R u98 Z1938 98),Z2920,Z3995⟩,⟨(R Z1046 u23 23),(R u108 (R u98 Z2154 98) 108),Z3447,Z4121⟩⟩,⟨⟨Z401,(R u95 Z1379 95),(R u63 Z2392 63),Z3800⟩,⟨Z632,Z1746,Z2732,Z3929⟩,⟨Z814,(R u39 Z2014 39),Z2972,(R Z4024 u23 23)⟩,⟨(R u18 Z1094 18),(R u124 (R u108 Z2255 108) 124),Z3498,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
