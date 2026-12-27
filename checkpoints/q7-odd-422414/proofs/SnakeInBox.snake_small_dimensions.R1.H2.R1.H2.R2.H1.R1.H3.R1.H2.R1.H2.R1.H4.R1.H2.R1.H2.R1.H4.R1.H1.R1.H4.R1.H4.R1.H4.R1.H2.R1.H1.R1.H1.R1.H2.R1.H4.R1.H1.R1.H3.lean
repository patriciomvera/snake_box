import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2075881 : Store4 := (node (node (node (node (node (lf 155655) (lf 136901614297241) (lf 3506487) (lf 155655)) (node (lf 1543675923) (lf 598025) (lf 138548129792016) (lf 1543675923)) (node (lf 121508719763613) (lf 8389369885) (lf 121508719763613) (lf 121508719763613)) (node (lf 97318524477583) (lf 2007157) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 11208302727) (lf 103366643761306) (lf 3293509) (lf 11208302727)) (node (lf 86321931657363) (lf 1630351) (lf 126454307012636) (lf 86321931657363)) (node (lf 270361) (lf 128108608643271) (lf 270361) (lf 270361)) (node (lf 106114751783057) (lf 136904768684216) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1812062219) (lf 139100906021021) (lf 3408225) (lf 1812062219)) (node (lf 100065759912082) (lf 5704933397) (lf 1523770) (lf 100065759912082)) (node (lf 56628540203047) (lf 15906660555) (lf 56628540203047) (lf 56628540203047)) (node (lf 16308920467) (lf 3293443) (lf 16308920467) (lf 16308920467))) (node (node (lf 3154255887) (lf 106115221553312) (lf 3187075) (lf 3154255887)) (node (lf 3959644179) (lf 1777753) (lf 131956831289446) (lf 3959644179)) (node (lf 11745452171) (lf 925745) (lf 11745452171) (lf 11745452171)) (node (lf 1396146124410372118) (lf 3359007) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 1204363) (lf 136902151184537) (lf 3506491) (lf 1204363)) (node (lf 5570256915) (lf 15638012041) (lf 102264782405656) (lf 5570256915)) (node (lf 8117414155484147122316) (lf 138553297895628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96768768655502) (lf 16712114419) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11208417415) (lf 35738222026781) (lf 3244369) (lf 11208417415)) (node (lf 954848893111279762) (lf 925713) (lf 100067235512366) (lf 954848893111279762)) (node (lf 2214797329) (lf 127558852821190) (lf 2214797329) (lf 2214797329)) (node (lf 105564995960976) (lf 1711436585663037500) (lf 105564995960976) (lf 105564995960976))) (node (node (lf 13624254603) (lf 16980091037) (lf 3539297) (lf 13624254603)) (node (lf 84628054252200188107210772) (lf 14564368595) (lf 138550948364346) (lf 84628054252200188107210772)) (node (lf 127005338427527) (lf 15839543498) (lf 127005338427527) (lf 127005338427527)) (node (lf 1548467) (lf 3514795) (lf 1548467) (lf 1548467))) (node (node (lf 96216999387275) (lf 1745101) (lf 3416479) (lf 96216999387275)) (node (lf 102814874558603) (lf 729113) (lf 138555109113976) (lf 102814874558603)) (node (lf 4094042157) (lf 132506990739632) (lf 4094042157) (lf 4094042157)) (node (lf 100617260679318) (lf 3522847) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 2617319431) (lf 1414163272303001626) (lf 3440961) (lf 2617319431)) (node (lf 10403111059) (lf 761933) (lf 131951596797976) (lf 10403111059)) (node (lf 157232310468622) (lf 193520221224992) (lf 157232310468622) (lf 157232310468622)) (node (lf 35737416622121) (lf 16980549845) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13745036271623) (lf 68723839311917) (lf 3408215) (lf 13745036271623)) (node (lf 204823) (lf 7718199315) (lf 131953073193006) (lf 204823)) (node (lf 106113677893777) (lf 1908841) (lf 106113677893777) (lf 106113677893777)) (node (lf 63225878470707) (lf 139104597410012) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13624369291) (lf 1441187618913452064) (lf 3391859) (lf 13624369291)) (node (lf 119307817394313) (lf 14832836821) (lf 133053792796736) (lf 119307817394313)) (node (lf 126456052375686) (lf 1941613) (lf 126456052375686) (lf 126456052375686)) (node (lf 2007225) (lf 3326229) (lf 2007225) (lf 2007225))) (node (node (lf 11745239183) (lf 1468229558448218118) (lf 95667175669776) (lf 11745239183)) (node (lf 51131384569883) (lf 136903761928345) (lf 51131384569883) (lf 51131384569883)) (node (lf 26941189316623) (lf 64329148424243) (lf 26941189316623) (lf 26941189316623)) (node (lf 66524816023607) (lf 3326245) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 4764852231) (lf 103916399648923) (lf 3178821) (lf 4764852231)) (node (lf 14161240211) (lf 13758980237) (lf 100066027552796) (lf 14161240211)) (node (lf 4362346525) (lf 1892455) (lf 4362346525) (lf 4362346525)) (node (lf 62126769446957) (lf 1693419987324829752) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 109960827576454) (lf 106115557187741) (lf 3244381) (lf 109960827576454)) (node (lf 450583) (lf 16242073746) (lf 131953610063926) (lf 450583)) (node (lf 105563922071696) (lf 136905372803273) (lf 105563922071696) (lf 105563922071696)) (node (lf 12282388627) (lf 3162371) (lf 12282388627) (lf 12282388627))) (node (node (lf 112160656171146) (lf 106115557105825) (lf 3375481) (lf 112160656171146)) (node (lf 1269787) (lf 14832803989) (lf 1966192) (lf 1269787)) (node (lf 1400875) (lf 925799) (lf 1400875) (lf 1400875)) (node (lf 1499191) (lf 3522841) (lf 1499191) (lf 1499191))) (node (node (lf 720655664502898824) (lf 126457260597382) (lf 1179664) (lf 720655664502898824)) (node (lf 103914654638235) (lf 8389369941) (lf 103914654638235) (lf 103914654638235)) (node (lf 3154436111) (lf 134156727894226) (lf 3154436111) (lf 3154436111)) (node (lf 12416639129) (lf 3162419) (lf 12416639129) (lf 12416639129))))) (node (node (node (node (lf 141838208024582) (lf 12953526425) (lf 3522871) (lf 141838208024582)) (node (lf 1812111379) (lf 15638012103) (lf 85772107743256) (lf 1812111379)) (node (lf 6936696433977169445004) (lf 12839492372788570325020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96218744414351) (lf 68727597867123) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13355786375) (lf 102816283967642) (lf 3342661) (lf 13355786375)) (node (lf 10537345173) (lf 13557612686) (lf 131951865233436) (lf 10537345173)) (node (lf 270353) (lf 128108608643239) (lf 270353) (lf 270353)) (node (lf 132504104607919) (lf 2072701) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 2885902347) (lf 12953559197) (lf 3440993) (lf 2885902347)) (node (lf 100065759912070) (lf 7852499029) (lf 126456320278586) (lf 100065759912070)) (node (lf 10847144907794660253702) (lf 15906660523) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 102816619585683) (lf 3326211) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 3154239499) (lf 178126521466952) (lf 3219847) (lf 3154239499)) (node (lf 3959644171) (lf 729173) (lf 136354877866086) (lf 3959644171)) (node (lf 12550758539) (lf 7584161841) (lf 12550758539) (lf 12550758539)) (node (lf 101167352135846) (lf 3408159) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 9799024774) (lf 1531963) (lf 3350935) (lf 9799024774)) (node (lf 5570453523) (lf 1679563) (lf 105563317338136) (lf 5570453523)) (node (lf 8117414157133615890572) (lf 121510263619740) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96218677297294) (lf 16980549875) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13355901063) (lf 68723839311931) (lf 3277139) (lf 13355901063)) (node (lf 1237015) (lf 1513271052548505616) (lf 105564793733166) (lf 1237015)) (node (lf 4362346521) (lf 127558852821158) (lf 4362346521) (lf 4362346521)) (node (lf 131954281685166) (lf 1711436585662906428) (lf 131954281685166) (lf 131954281685166))) (node (node (lf 10403045515) (lf 1135012671898730652) (lf 3162467) (lf 10403045515)) (node (lf 84628054252200188107210760) (lf 14832804051) (lf 1572928) (lf 84628054252200188107210760)) (node (lf 127005875298439) (lf 15839543466) (lf 127005875298439) (lf 127005875298439)) (node (lf 1466517) (lf 3547567) (lf 1466517) (lf 1466517))) (node (node (lf 9731956875) (lf 14228750536) (lf 3383707) (lf 9731956875)) (node (lf 85772310036618) (lf 8120901657) (lf 85772310036618) (lf 85772310036618)) (node (lf 7315267629) (lf 16175169712) (lf 7315267629) (lf 7315267629)) (node (lf 1515577) (lf 3178789) (lf 1515577) (lf 1515577)))) (node (node (node (lf 4764803079) (lf 1414163272302936090) (lf 3506497) (lf 4764803079)) (node (lf 12013723795) (lf 893005) (lf 136349643374616) (lf 12013723795)) (node (lf 157232310435854) (lf 23757373539) (lf 157232310435854) (lf 157232310435854)) (node (lf 35737416622097) (lf 2039929) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 40133852274697) (lf 68723839311901) (lf 3424599) (lf 40133852274697)) (node (lf 3691192343) (lf 1522279351851835410) (lf 105565330604086) (lf 3691192343)) (node (lf 106113677861009) (lf 136905372803303) (lf 106113677861009) (lf 106113677861009)) (node (lf 1378164161762451474) (lf 139104597409980) (lf 1378164161762451474) (lf 1378164161762451474))) (node (node (lf 86321394720907) (lf 1441187618913386528) (lf 3506547) (lf 86321394720907)) (node (lf 7969822190145161576596) (lf 16443449557) (lf 136352327729216) (lf 7969822190145161576596)) (node (lf 3825606697) (lf 16980517101) (lf 3825606697) (lf 3825606697)) (node (lf 2007229) (lf 3375385) (lf 2007229) (lf 2007229))) (node (node (lf 11745222795) (lf 15503794375) (lf 100065222246416) (lf 11745222795)) (node (lf 85837127663781805736280084) (lf 136354006204616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3288719399) (lf 1666395641519816754) (lf 3288719399) (lf 3288719399)) (node (lf 66524279136281) (lf 3309863) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 4764917767) (lf 102816351084699) (lf 3195205) (lf 4764917767)) (node (lf 14161436819) (lf 15906611405) (lf 102265050841116) (lf 14161436819)) (node (lf 270365) (lf 7047274595) (lf 270365) (lf 270365)) (node (lf 35737416572945) (lf 136905574121688) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 109961364447366) (lf 139101174472891) (lf 3277149) (lf 109961364447366)) (node (lf 100615582834835) (lf 1744981) (lf 136351656640566) (lf 100615582834835)) (node (lf 105563922038928) (lf 131957033582792) (lf 105563922038928) (lf 105563922038928)) (node (lf 16308953267) (lf 3187075) (lf 16308953267) (lf 16308953267))) (node (node (lf 1171471) (lf 106115490054320) (lf 3424633) (lf 1171471)) (node (lf 1946378259) (lf 188022394601542) (lf 1982578) (lf 1946378259)) (node (lf 1342097980676988938) (lf 925743) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1396146674501828646) (lf 3244315) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 792713258540826760) (lf 598087) (lf 126453501706256) (lf 792713258540826760)) (node (lf 121506840682651) (lf 6241820701) (lf 121506840682651) (lf 121506840682651)) (node (lf 11142049619144025096206) (lf 134156727894194) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16711622839) (lf 3277107) (lf 16711622839) (lf 16711622839))))) (node (node (node (node (lf 1138823) (lf 16711688377) (lf 3359035) (lf 1138823)) (node (lf 5570224147) (lf 15638143177) (lf 95667712540696) (lf 5570224147)) (node (lf 8117288054694580748428) (lf 139103053717661) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96768768688294) (lf 68727597867093) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 10134610055) (lf 1548349) (lf 3162439) (lf 10134610055)) (node (lf 117108525703317) (lf 630801) (lf 136349911810076) (lf 117108525703317)) (node (lf 532513) (lf 128108608413863) (lf 532513) (lf 532513)) (node (lf 132503030849681) (lf 68727329235005) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 10403029131) (lf 16980123837) (lf 3490145) (lf 10403029131)) (node (lf 100065692762246) (lf 6241820693) (lf 131953878499386) (lf 100065692762246)) (node (lf 100617059360903) (lf 15906463915) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213631667) (lf 3350935) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 3154239495) (lf 1679561) (lf 3375485) (lf 3154239495)) (node (lf 10404224881745549475850) (lf 729161) (lf 136355548954736) (lf 10404224881745549475850)) (node (lf 102266259726474) (lf 132507057856689) (lf 102266259726474) (lf 102266259726474)) (node (lf 101167352135830) (lf 3440927) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1105927) (lf 33539064487963) (lf 3375425) (lf 1105927)) (node (lf 10134659219) (lf 1663115) (lf 1245208) (lf 10134659219)) (node (lf 1812127759) (lf 138553297895580) (lf 1812127759) (lf 1812127759)) (node (lf 1450033) (lf 16980582645) (lf 1450033) (lf 1450033))) (node (node (lf 13356032135) (lf 68723570860061) (lf 3342675) (lf 13356032135)) (node (lf 1677910035) (lf 1728595) (lf 1425454) (lf 1677910035)) (node (lf 88521223381137) (lf 127558852591782) (lf 88521223381137) (lf 88521223381137)) (node (lf 131953275027600) (lf 1711436585126035516) (lf 131953275027600) (lf 131953275027600))) (node (node (lf 11476787339) (lf 1581121) (lf 3285391) (lf 11476787339)) (node (lf 88520954929301) (lf 16443416787) (lf 126456722931776) (lf 88520954929301)) (node (lf 100067236438150) (lf 15839346858) (lf 100067236438150) (lf 100067236438150)) (node (lf 2007219) (lf 3244303) (lf 2007219) (lf 2007219))) (node (node (lf 96216999387271) (lf 1630279) (lf 83572547584016) (lf 96216999387271)) (node (lf 102264984453258) (lf 8120901657) (lf 102264984453258) (lf 102264984453258)) (node (lf 1433647) (lf 16175136944) (lf 1433647) (lf 1433647)) (node (lf 35737953558569) (lf 3227941) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 1543626759) (lf 1414162721943142426) (lf 3522881) (lf 1543626759)) (node (lf 14161207443) (lf 630797) (lf 138548666662936) (lf 14161207443)) (node (lf 1318945) (lf 16309346531) (lf 1318945) (lf 1318945)) (node (lf 62126769446959) (lf 1693419988130267224) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 84122371432583) (lf 68723570745373) (lf 3490135) (lf 84122371432583)) (node (lf 188435) (lf 133604958691475) (lf 1490998) (lf 188435)) (node (lf 88521156264080) (lf 132506789404873) (lf 88521156264080) (lf 88521156264080)) (node (lf 1378164162030886930) (lf 139104597278908) (lf 1378164162030886930) (lf 1378164162030886930))) (node (node (lf 112710479126669) (lf 1441187618644951072) (lf 3342709) (lf 112710479126669)) (node (lf 7969822186296669536392) (lf 14564368533) (lf 138551351017536) (lf 7969822186296669536392)) (node (lf 3288670217) (lf 16175177933) (lf 3288670217) (lf 3288670217)) (node (lf 2007189) (lf 3424537) (lf 2007189) (lf 2007189))) (node (node (lf 11745222791) (lf 13490512007) (lf 102264245534736) (lf 11745222791)) (node (lf 85837127663781805736280076) (lf 119311240331416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3288719375) (lf 1666395641519685682) (lf 3288719375) (lf 3288719375)) (node (lf 66524816023577) (lf 3244331) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 4765048839) (lf 103366643826858) (lf 3227973) (lf 4765048839)) (node (lf 7748434236364146507923) (lf 15906480269) (lf 105563585773596) (lf 7748434236364146507923)) (node (lf 2214797329) (lf 7047274567) (lf 2214797329) (lf 2214797329)) (node (lf 62126769446953) (lf 136905574121656) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1138699) (lf 12685107357) (lf 3318163) (lf 1138699)) (node (lf 100615582834823) (lf 6241820755) (lf 138550679928886) (lf 100615582834823)) (node (lf 19596148776) (lf 136355080093896) (lf 19596148776) (lf 19596148776)) (node (lf 12550824083) (lf 3227907) (lf 12550824083) (lf 12550824083))) (node (node (lf 1140973579) (lf 106115490054304) (lf 3449251) (lf 1140973579)) (node (lf 1946378251) (lf 188022394601494) (lf 2031736) (lf 1946378251)) (node (lf 102816082649227) (lf 843823) (lf 102816082649227) (lf 102816082649227)) (node (lf 1396146674501828630) (lf 3326235) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 792721505079378060) (lf 729161) (lf 131951059927056) (lf 792721505079378060)) (node (lf 121506840682645) (lf 8389369933) (lf 121506840682645) (lf 121506840682645)) (node (lf 97318524510375) (lf 134156727763122) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115288719513) (lf 3359031) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 16711622809) (lf 3391803) (lf 1204359)) (node (lf 3422773267) (lf 14564270217) (lf 100065759117336) (lf 3422773267)) (node (lf 8117414157133615939732) (lf 139103053652125) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96768768688270) (lf 1675407239156768852) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 11208351879) (lf 35738222026797) (lf 3211591) (lf 11208351879)) (node (lf 14295441557) (lf 598033) (lf 138548935098396) (lf 14295441557)) (node (lf 4362346525) (lf 127008828350631) (lf 4362346525) (lf 4362346525)) (node (lf 132504104607889) (lf 1711436585663037532) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 11476770955) (lf 139101174472861) (lf 3514795) (lf 11476770955)) (node (lf 84628054144109948558278664) (lf 7852433429) (lf 136351925076026) (lf 84628054144109948558278664)) (node (lf 127005875364007) (lf 15235375275) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515699) (lf 3449251) (lf 1515699) (lf 1515699))) (node (node (lf 9961448974183116652550) (lf 1745097) (lf 3391869) (lf 9961448974183116652550)) (node (lf 102814874558611) (lf 991321) (lf 138554572243056) (lf 102814874558611)) (node (lf 3288703019) (lf 16175169768) (lf 3288703019) (lf 3288703019)) (node (lf 101167352037526) (lf 3490079) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1006706695) (lf 1414163272303001642) (lf 3408193) (lf 1006706695)) (node (lf 10403094675) (lf 1679437) (lf 126454038577176) (lf 10403094675)) (node (lf 157232310468630) (lf 138553297830044) (lf 157232310468630) (lf 157232310468630)) (node (lf 35737416622125) (lf 16712114389) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 7305658333200028598407) (lf 35738221912093) (lf 3359063) (lf 7305658333200028598407)) (node (lf 3691192343) (lf 7718215763) (lf 126455514972206) (lf 3691192343)) (node (lf 106113677893785) (lf 127008761233574) (lf 106113677893785) (lf 106113677893785)) (node (lf 1466419) (lf 139104664527069) (lf 1466419) (lf 1466419))) (node (node (lf 11476885643) (lf 35738222010417) (lf 3359091) (lf 11476885643)) (node (lf 119307817394327) (lf 14295916693) (lf 131954281152576) (lf 119307817394327)) (node (lf 126455515504774) (lf 15168258218) (lf 126455515504774) (lf 126455515504774)) (node (lf 1548473) (lf 3178773) (lf 1548473) (lf 1548473))) (node (node (lf 9731956871) (lf 6912794631) (lf 85771570872336) (lf 9731956871)) (node (lf 1286173) (lf 136903762026649) (lf 1286173) (lf 1286173)) (node (lf 3288719403) (lf 1990771) (lf 3288719403) (lf 3288719403)) (node (lf 35737953558553) (lf 3309861) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 2617368583) (lf 103916399648939) (lf 3547567) (lf 2617368583)) (node (lf 12013756563) (lf 15906480331) (lf 95667980976156) (lf 12013756563)) (node (lf 2214830105) (lf 16242229475) (lf 2214830105) (lf 2214830105)) (node (lf 62125695688721) (lf 1693419988130136120) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 110511187435657) (lf 12953559227) (lf 3539287) (lf 110511187435657)) (node (lf 188423) (lf 14228807826) (lf 126456051843126) (lf 188423)) (node (lf 105563922071704) (lf 136904835915977) (lf 105563922071704) (lf 105563922071704)) (node (lf 12550856883) (lf 139104060407996) (lf 12550856883) (lf 12550856883))) (node (node (lf 112159850864778) (lf 106115557171377) (lf 3252619) (lf 112159850864778)) (node (lf 7969822190145161560200) (lf 16443482325) (lf 1884262) (lf 7969822190145161560200)) (node (lf 7046897705) (lf 138554573168844) (lf 7046897705) (lf 7046897705)) (node (lf 1098981675520901268) (lf 3490073) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 1187857) (lf 15503777927) (lf 105562780467216) (lf 1187857)) (node (lf 88521223397525) (lf 1810525) (lf 88521223397525) (lf 88521223397525)) (node (lf 3154468879) (lf 1666395090623021106) (lf 3154468879) (lf 3154468879)) (node (lf 12953526455) (lf 3522863) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 10134560903) (lf 103366643826842) (lf 3260741) (lf 10134560903)) (node (lf 1243039678521843730) (lf 1663119) (lf 1277980) (lf 1243039678521843730)) (node (lf 4362346521) (lf 6912794663) (lf 4362346521) (lf 4362346521)) (node (lf 62126769446929) (lf 136905573990584) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1006739467) (lf 16980091067) (lf 3375457) (lf 1006739467)) (node (lf 83573018345606) (lf 7852433491) (lf 105565599039546) (lf 83573018345606)) (node (lf 1368103) (lf 136355549880520) (lf 1368103) (lf 1368103)) (node (lf 16308986035) (lf 3260675) (lf 16308986035) (lf 16308986035))) (node (node (lf 1140973575) (lf 106115489988768) (lf 3539321) (lf 1140973575)) (node (lf 3959660571) (lf 188022394503190) (lf 2064508) (lf 3959660571)) (node (lf 12550791339) (lf 925801) (lf 12550791339) (lf 12550791339)) (node (lf 1396146674501730326) (lf 3490077) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 792721505079378056) (lf 860233) (lf 136349106503696) (lf 792721505079378056)) (node (lf 103914654638221) (lf 6241755165) (lf 103914654638221) (lf 103914654638221)) (node (lf 97318524510351) (lf 133605831098546) (lf 97318524510351) (lf 97318524510351)) (node (lf 136902151184567) (lf 3424567) (lf 136902151184567) (lf 136902151184567))))))
set_option maxRecDepth 65536 in
private def p2075881 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65e0cb819f0955 0x65c238819508ed 0x13841ad84ae832f 0xd641ae84b0833f) (w 0x11ac1f0419f833e 0x43c238c40d07c3 0x12be23882528957 0x104a20ac3cb0829)) (q (w 0x13861f382550792 0x116a275c0d9043d 0x13be20884ed88ba 0x116e22d845d0885) (w 0x1162278c3e1087d 0x11ac20244f388d6 0x108421e83ee880b 0xff21f7c263027a))) (q (q (w 0xf2c1f4442189e6 0x13ce0af818a87d3 0x13d605e814503cd 0xfe227bc0bb03c9) (w 0x4f40d983eb08c2 0xa0c192833c8367 0xfe611284ea864b 0x44a275c4050819)) (q (w 0xd4c1b344f987ca 0x94c238811289f7 0x1116223844489fb 0xf1c1ff44ff8826) (w 0x119c234840e878f 0x101e23484068a03 0x3a4005450387c6 0xff2282c4c101ce)))) (q (q (q (w 0x13bc1cb43fd88d6 0x77c1fe840c8a0f 0x142e1e484008a13 0x10ca286c3e703be) (w 0x143e1f2843388ba 0x11ac217451185be 0x144e1e383e4885f 0xfda28ac0910189)) (q (w 0x51c0f443cb8796 0x119e234846687ef 0x98a1e4c3c907cd 0xf141f843e78832) (w 0x12c0c543c5827a 0x87c027821c87e3 0x146627f82528a2f 0x13e228dc1a304b5))) (q (q (w 0x78a1ffc3ff08ba 0x144408944f98392 0x13e60a384f88a3b 0x129a28fc1470315) (w 0x44a253c22b0452 0xfc411044e189c2 0x5740c343f182ba 0x70c0f2452180e6)) (q (w 0xcc41b645238176 0x149e0c982548a4b 0xdaa227c46b089d 0xaa423c446b86a2) (w 0x87a295c4d90a53 0xee2296c1c7039e 0xc1f5852f88c2 0xbb41cb4531827a))))) (q (q (q (q (w 0x114623484508a67 0xee61dd83b90005 0xe621ddc1a306d9 0x942210c1df0842) (w 0x11a610f840d044a 0x14d60f781f10925 0xeaa275c4eb0425 0x7cc29945378706)) (q (w 0x14ee0f882548a73 0xec229ec15f030d 0x6c4108453f86a6 0x150e19a83668a83) (w 0x11f22a2c18d06d9 0x65e0cb84b10326 0xca223ec13f03bd 0x8b424e44b184e6))) (q (q (w 0xcf619e83668a8f 0x15261cd81d10741 0xe6a2a5c3830a65 0x5840c5439b8676) (w 0x9840e7825e8a9b 0x10622a8c1ad0a9f 0x106613180030a5e 0xc42297c2d30761)) (q (w 0x9a418745198a32 0xb5c1bc430d861a 0x12a40308472861f 0x155628782dc8aa7) (w 0x43a2abc4f10621 0xc9c18b45598162 0x15760dc81e48ab7 0x7722afc5030425)))) (q (q (q (w 0x8cc12843ff87fe 0x141e28382508ac3 0x9722b1c33306d9 0x6342924565825e) (w 0x14960fa82550732 0x159e0e681d30439 0x10d22b4c0df021d 0x144c0ee450b8a16)) (q (w 0x16c1514513821e 0xb7428781128ad7 0x15b613c82a28a1f 0x144605c8511021d) (w 0x15922b7c1bb06f9 0x98a11cc2030472 0x91c2b244238846 0x140628083ac8acb))) (q (q (w 0x158221ac4470869 0x100a2b0c449082a 0x15c60f08403882e 0x78c0f28029029d) (w 0xde40e6837e829f 0x2e40874573862a 0x110c21982dc8aeb 0x15e604a81e48aef)) (q (w 0x98a2bdc389073d 0x71c1bd441d883a 0xcba2bfc57b0afb 0xe041d5458184ee) (w 0x15be1c4856e8b07 0xc422c2c0b903b9 0x89412d45618ac2 0x162619983668b0f)))))) (q (q (q (q (q (w 0x162e0f2802903c5 0x65a2c6c1ff073d 0x95c27c4197849a 0xf061e0800284af) (w 0xa1e1c3c30005 0xefc00143bd877a 0xefe1f5813c8007 0x98a09ec3ed0279)) (q (w 0x107c13143eb8836 0xf5622e83d484c7 0xf7a1ebc44707ad 0x105c1ec43df888e) (w 0xfb6230844a87b3 0xfaa20bc4610849 0x115c1de43eb88c6 0x4f622b813c877b))) (q (q (w 0xa20dc4570839 0x11341314003889a 0xf0621e83c084c7 0xf721e8c40b07a1) (w 0x102c1e143dd8816 0xc3e165830e8787 0x102e1bd82cd06fd 0x44c05b80b50785)) (q (w 0x107e2808252883b 0x94a212c09b056d 0x13bc1cc443d831a 0x634198844784aa) (w 0x107a225c36b06ce 0xd9c1b68351031a 0x8ec1db43518666 0x11360f58586883f)))) (q (q (q (w 0x9421d6c46b0759 0xdc41d5445788e2 0x118605982dc88bb 0x143a231c0270015) (w 0x47617580b1023a 0xe5a235c0b105b9 0x1492238c1dd06e2 0xf941f084ed081a)) (q (w 0x13e606c810e89df 0xeda280c0d90ae9 0x49c28c450f83a6 0xc14183826a8a4b) (w 0x14ba183c3b7060b 0x69c12f452f85a2 0x163e1c5837a8b0f 0xb6c16f80850565))) (q (q (w 0x106c21c8302810b 0xea40b5825285b7 0x69c130416b8462 0x94427f83108753) (w 0x50e1f981428873 0xa0e19782830655 0x50a1f9c23b0441 0x15dc18841438782)) (q (w 0x13fe11485248783 0x149611181c90441 0x8822bbc28509f5 0xd4c225459181d2) (w 0x4f41fa815a8b27 0xca4016814c827b 0xb841cf415b8656 0x16561aa834887eb))))) (q (q (q (q (w 0x9aa2cbc3370651 0x15222ccc2f105de 0x8241d0459b8666 0x167e11582508b3b) (w 0xe722d0c22b04a5 0xed22d1c38d03f6 0xe7a2d2c38d047e 0x16a61c785a783f6)) (q (w 0x16ae11e81b7043d 0x169a063c09f018d 0x8ac1a845a78712 0x16be057810e8b5b) (w 0x16c61c481bf06f9 0x10961bc842506f5 0x11822d9c207073d 0x37420e446185d2))) (q (q (w 0x8c06a441d8222 0xbca011c2790056 0xbce1a985770a5e 0xc42297c28b0b29) (w 0x99c185445b88b6 0x6640ce83c48aef 0x67605c81128333 0x12c22cac3310659)) (q (w 0xd4c1b54335866a 0x16d613682de8963 0x9722dbc1cd03c5 0x52c2c045b98406) (w 0x52c13b832c8b77 0xd2c14681648b7b 0x9cc2cb43498692 0x141e1c185068b2f)))) (q (q (q (w 0xe7a2dfc0b10225 0xe341da45c1871a 0x171605783fe8b87 0xeca2e3c38b0769) (w 0xa6c1b345c98716 0xa6402b45cb84d6 0xa404a800a8533 0x173e15484b88b9b)) (q (w 0x14622b0c3010ac1 0x12ea2e8c2330602 0x57c11145d383ea 0x175e18a834e8bab) (w 0xbb617681f50871 0x176607080e30785 0x176e0c78191077d 0x13ae11584eb0b41))) (q (q (w 0x177601381810299 0xde616982c906f1 0x12a22efc15f0441 0xe0c1ca44a986b6) (w 0xb2616482b68bc3 0xd3a2f1c1510315 0xed22f2c18b064e 0x5fc1b545e78392)) (q (w 0x1476058851c8bd3 0x16e22f5c1bf0439 0x25c10e45ed8486 0x4fc21045ef8442) (w 0xca6194832f0662 0x2a284c50904a9 0xccc1dd45f18126 0x17ce0a381e68777))))))) (q (q (q (q (q (q (w 0xcb2284c1ef0a11 0xa6c185432d850a 0x17de1da83b30beb 0xcb22fcc1cd0739) (w 0x8c41f7432d84e6 0x17f619c83668bf7 0xa5e1a58297069d 0x11da2ffc0b905b9)) (q (w 0xde421246018246 0x181618083108c07 0xffa301c6030afd 0x12c23143ff8172) (w 0x8842f78187030a 0x116e22d839688c7 0xcba303c277005d 0x73c10e4609862a))) (q (q (w 0x183616582b68c17 0xda2305c1c70c15 0xc0426f436986a6 0x57c305460f893e) (w 0x184e0bf82208c23 0x134230ac15f069d 0x184412e461786fa 0x5240c44619846e)) (q (w 0x9401481888c37 0x78c30fc5f10c3b 0xa1419d462183ce 0x18961ce839f0c47) (w 0x74c2b3804f043d 0x143c29f4627839a 0x8fc1d9450f86a6 0xd4c1d9453f871a)))) (q (q (q (w 0x18ae17b83b68c53 0xa5e14b83570695 0x1c04a81e502a1 0x18b602880ec86af) (w 0x12ee25d82eb090d 0x124e17382e90925 0x18be0c4804d0309 0x16ba318c29d00ad)) (q (w 0xe3c1354117822e 0x81c05180d68b5f 0x9a417a46338b32 0x12414c463584ca) (w 0xa6609286008093 0x17422f6c12f0bd9 0x1c06145d1824e 0x4ac17640c18182))) (q (q (w 0xef41e680668187 0x7dc122825a80cf 0xbb60fb825a8257 0xf3602d813f0311) (w 0xa0e1958283067d 0xe72187c30f0849 0x7340f2432b83a6 0xa2401d433f873a)) (q (w 0x1806038807a8513 0x87a04ec2ad0139 0xd4c20f46378122 0x18e60be825a883f) (w 0x17bc110805101d5 0x18f60af84628c77 0xf0a193c3270545 0xd2a06ec0dd01b6))))) (q (q (q (q (w 0x160c1cf43c3862e 0x6940c3458388ce 0x19060db82228c7f 0x79a036c06d0315) (w 0x940f346438056 0x9d41514645804e 0x191e0a2818a84eb 0x514324c1b703c5)) (q (w 0x19360a381e28c97 0x7cc17580b30841 0x193e0d881dc8843 0x78a328c33302b5) (w 0x37c24f46538372 0x18a232bc1110cab 0x872314c245071a 0x8ec1d946598476))) (q (q (w 0x41c02280568cb7 0x2c4243410b8216 0x91412e465d8172 0x198605c81de8cbf) (w 0x163a08bc0df022d 0x47c128458f837e 0x18dc005466383de 0x79401481d30c4e)) (q (w 0x19960e681d103c6 0x41c08180550611 0x16241aa85988ccf 0x1382335c3a10cd3) (w 0xfd2336c19300c2 0xfd61d583110702 0x97a0d5c1ab00f9 0x7141be425f8342)))) (q (q (q (w 0xbf417c84228cdf 0xa4e14983a68ce3 0x52c1d3c0bd03cd 0x5260a485808ce7) (w 0x61a2c0c0bd01a5 0x38c1dc467580e6 0x19e6199839c8cef 0x19ee1aa828b0699)) (q (w 0x6140c3802702a1 0x19fe09f81e08cfb 0x622340c161069d 0x8141cf468380b6) (w 0x7bc0ee46858712 0x5413e84188d0f 0xa5401f82c70102 0x44408783110756))) (q (q (w 0x111423280f501e6 0x102420283df0792 0x8b406f83010422 0x7240e3851a802b) (w 0x20612485c6807f 0xe82079c2bf070d 0x10142a040f58b32 0xd542c4427d881a)) (q (w 0xafe0708676852b 0xc4a163c20504b9 0xdda1c3c3bf07da 0x1154189837301e6) (w 0x3ce1df83c507da 0x59402683210545 0xc4e23383ac809b 0x84c10780870365)))))) (q (q (q (q (q (w 0x78c317861e8367 0x1892190c1470be6 0x73c1d94377839a 0x18bc31041d183a2) (w 0xefe1a981d0875b 0xc1a1efc18d0961 0x73c0f143078a86 0xe941cb43ed8392)) (q (w 0x11a222ac45904a2 0x6741ff83e1035e 0x16c26584b503e2 0x39c03a800a88cb) (w 0x39e26e846501d2 0x1372232c6310211 0x39c29e446985ce 0x672073c139022a))) (q (q (w 0x14ea258c40d07c2 0x12d425884cb0326 0x17ea29dc4dd00c2 0x138427e82a503da) (w 0x14ec25645438172 0x392073c11501ce 0x15d42ff83dd0112 0xbf4153842300ba)) (q (w 0x11141cb83110586 0x12c41f0842f09da 0x95420684110826 0x82c25a84cb03e2) (w 0x137426f818d01de 0x4e408a80e708d2 0x1484325800a81cf 0x4fc0bd42c38a46)))) (q (q (q (w 0x2ac11081e702b2 0x444089822501b2 0x10541e583e904a6 0x6c1ae827082f7) (w 0xe0c1d2808509fa 0xcc42158427072a 0xa9c1b6826307d6 0xaa417e82f909b2)) (q (w 0x10dc224845f0622 0xb0c256819302f6 0x18429e84ac8037 0x1374265801b00b6) (w 0xb0e0a283ac8037 0x164200dc01b09bd 0x13d4291800b02ba 0x6e00d81a9047a))) (q (q (w 0x45409c80e708d2 0x9441d28310875b 0x103421f83cb872e 0xf761f283e109da) (w 0x111420684590795 0x19821e5c40107fa 0x6d21e6c19d079a 0xc11283fb0a0e)) (q (w 0x5c0d78087043e 0x19840ee80d90082 0xf2c05c819d0aea 0x82c23981f107ba) (w 0xb9c23b8481022a 0x21e1d684788007 0x103429683e10a01 0x6d60f5818d04aa))))) (q (q (q (q (w 0x39c001c00308fd 0xeb603a818a81cf 0x21e04381f901cd 0x15d418880f104a1) (w 0xff41e48445081a 0x7c425a40e78802 0x16c09f84f281e3 0xf7425a819d0cc2)) (q (w 0x3c607882e70796 0xd8c0c6836d09cd 0x10341cc82550662 0x43c1f283e109da) (w 0x137407884de86c7 0xc4c25c40f1822a 0xc440c681950882 0x126418082330ba2))) (q (q (w 0xf6c072419585ce 0x5e408940e5877a 0x2e41ee83cb0cc2 0x656173819503e2) (w 0x3c425684dd09be 0x21c09681150996 0x894307851881e3 0x61c0c681b7043a)) (q (w 0xb9c005815d00d2 0x13e2189c4f50a46 0x88c1f083bd8156 0x94c0db840d03ca) (w 0x5740348187031a 0x13a4252800b0466 0x1a629184f50626 0x18c03280db0a61)))) (q (q (q (w 0x7940558113021e 0x63c22483e9036e 0xc042e883110322 0xb9c03484ad093e) (w 0x196156866e80c7 0x1374031c06309bd 0x185a034c12d022a 0x89416e8537055a)) (q (w 0x79410f80ab03a6 0xc6c1c3431389aa 0xdcc1ca823502ae 0x13441c18537072e) (w 0x10fc22781af038a 0x110c276844108ce 0xc4a0abc3010622 0xfa40ab81e5077a))) (q (q (w 0x119c21f842f0892 0xc0417383110882 0x1a426984d5093a 0x21c096811501e2) (w 0x125c0da83cc80d3 0xf741e581950932 0x7e40f582e70ac2 0x36429640f18996)) (q (w 0xb9c0f580b906c6 0x7e425e415789aa 0x1a426e80f102ae 0x1a608a8087025a) (w 0xfd2043c23d043d 0xf8421f83e308ce 0x5c40c484ac81e3 0x55e0c6805b027e)))))))) (q (q (q (q (q (q (q (w 0x136a0b8c06108f1 0x57c2564195837e 0xa8a11ac171036b 0x103402d842f0b6a) (w 0x186a189c25309fa 0xdac0cb833b00ea 0x2e425a4197831a 0x2c0cb83130637)) (q (w 0x15c17082f1053a 0xe7c1ce8049008e 0x7340de82210212 0x4b4043823d0146) (w 0xa8a1b1c11500d2 0x150c23c437384da 0xb7c188827b05f2 0xf941f08433087e))) (q (q (w 0xdd21c3c0b9033a 0xe940ca80e50562 0x10fc2ba83110082 0x10c421783e908a2) (w 0xa8c13682df086e 0x340cb838700b6 0xb84178829d0016 0xe74024804700ae)) (q (w 0x7340de8109073e 0x1a408a820b0146 0x8840d7812d01de 0xd8c04380b9044a) (w 0x1260e6839e808f 0x19c2023c0470969 0x12b2043c311054e 0x4fc0c68173030a)))) (q (q (q (w 0x19c41498422832f 0x14120dec2e505c6 0xe1c136805b005e 0xb8406780d105be) (w 0x7841cf813f032e 0x82c0d7821b039a 0x10cc1e380b9025a 0x45406c857507ca)) (q (w 0x7b40cd8254805f 0xf140de808681a3 0x5ac0cbc47901a2 0x4b401781d70702) (w 0xf8c23380f901ee 0x15d41f0843f081a 0x12b2017c11501b2 0x3e625b80f786ba))) (q (q (w 0x1a4023802f0969 0x11e05c8512805f 0xbe0348207005d 0x137a0b5c2e10a31) (w 0xd7426b402f805e 0x6f605e800a8337 0x148c07481b703ca 0x1a4074c5ab0402)) (q (w 0x18427e402f805e 0x3c42ba84b48527 0xd8e119849e8563 0x45406c860f0562) (w 0x81c26f802f00d2 0xb841e042b180d2 0xe242d8839f055a 0x128a1bac60f0172))))) (q (q (q (q (w 0xd741ad84a106a2 0x11240ab8570870f 0xe7c17083110a32 0x17fa1cbc1af039a) (w 0x10bc23381e108ba 0x10fc22081570806 0xb8418885190892 0xe5c10f81d3073e)) (q (w 0x8cc07884db033a 0x183c1ba80b9093e 0x1b60af806c86eb 0xbc158811506e9) (w 0x1a410384b500d2 0x17540e485de8563 0xe5e2ab819c86eb 0x19a158c2b109bd))) (q (q (w 0x18fc1bb4387870e 0x160c2074377828e 0x5d42e8825305c2 0x79c1bb84ad070e) (w 0x2ac05b80b503ca 0xd8c078810f0222 0x3ac01e804b009e 0x148c03b80d90c1e)) (q (w 0xf608a81390402 0x7940e980cf073d 0xf40db8201043e 0x1a401782b109be) (w 0xf1c33f402f8996 0x1a60c98292807b 0x135c26c81cd0cf1 0xe741b2834c816b)))) (q (q (q (w 0x96c31d81cd035a 0x86e104821b0432 0x135a149c2370441 0x7340d682b18cf2) (w 0x824149821704b6 0x85e10d84ad06ba 0x43c1f8803d07c9 0x36404b821901d6)) (q (w 0x9640c3403d835e 0x16c11a82198442 0x8660af82188437 0x3c4112861304b5) (w 0xf410c805b033a 0x4bc25a81150172 0x85c30784df0412 0xe5a10bc12f0266))) (q (q (w 0x183c26e817105ce 0x67210cc4ad096a 0xc44224821b07d2 0x86e08a84dd05ce) (w 0x86a11ac2e70621 0x45405c803d0c1e 0x86425a812f0266 0x85c099812f022a)) (q (w 0xccc170859c807b 0x10fc26b84d90622 0x6741f0835d06b6 0x183c25a84ad02e2) (w 0x86e11b821e842f 0xa4e2ba825981b2 0x8941a6c15f0439 0x454149820901e2)))))) (q (q (q (q (q (w 0x139c11b851a8527 0x4cc14984810552 0x146c2e742938412 0x4cc1498473046e) (w 0xf410b860f0412 0x82608a812f0266 0x14dc1d583850565 0x37410f842d044a)) (q (w 0xb7402f80d901b6 0x10bc233819d0aea 0x112421f844107d2 0x127c23c82e70622) (w 0x12d408a80b909ba 0xf410484df0c1e 0x86a01ec133025e 0x33c2c6862701d6))) (q (q (w 0x7f4291812f03ca 0xbc01e80db836e 0xfa412c810e81bb 0x2ac23483110892) (w 0x3740db860f03ca 0xf40fe812f022a 0xe5c25a402f805e 0x7341cf803d85c2)) (q (w 0xc7c0a140dd80c2 0xb7c02f805d0112 0x6742ba81e10bfe 0xfa4201842f01a2) (w 0x2e4224843f082a 0x12417084b50622 0x11e417b81af01ba 0x12601781150996)))) (q (q (q (w 0x137202ec1570339 0x14ec0da40d183e2 0x40407d8221022a 0x376024802f0272) (w 0xa0a1c4690621 0xc32001c04901ba 0xe0178003025a 0xc3408080fb043d)) (q (w 0xe01780030093 0xbc00181c70091 0xe0178049036e 0xbc001812f0619) (w 0xb4414282f48007 0x1362017c39f073a 0x174c243404986b6 0xe342d940dd8a6a))) (q (q (w 0xbc418285a48203 0x17d429f412f8202 0x4bc08082ef0b4a 0x4b424f412f8006) (w 0xffc0ee817101ce 0x132c17381f10172 0x55e08a84dd096a 0x6d61a981cd0765)) (q (w 0x6bc09781570959 0x7761a9804882af 0x10540bd81eb0a4d 0x6dc0ab417b8326) (w 0xb9c0f8844a82af 0x12d426581dd09b2 0x12b4104c35b09ba 0xfa402e8254842f))))) (q (q (q (q (w 0x9b42ca405d882a 0x10dc22f82df0732 0x4fc0a084d700ba 0xb9c0f880e70cc2) (w 0x12d4265849f0172 0x45410b405d89ba 0xd2a073c003025e 0x162c191800b02c6)) (q (w 0x112c0f5852303c6 0x77402484d709f6 0x137426582e706ba 0xc09784ad022a) (w 0x792073c0e702ae 0x12c075412f83f2 0xbfc17d84228283 0x85e0db812e82af))) (q (q (w 0x137c11580b900d1 0x12b426084b508f2 0x96607381150437 0x774024858909ad) (w 0xace256829386ba 0x16b426b425984b2 0xd7426084df0092 0x8cc1a842ef895a)) (q (w 0x84c0b7825285f7 0xf8c1f08407081a 0xacc30782ee8427 0x45412c812d05df) (w 0x7c4336425981ce 0x12d405c84dd08f2 0x964256811505ff 0x17602e84ac861b)))) (q (q (q (w 0xd4617381f10871 0x964186812d00b9 0xcfa02ec4cb022a 0x135a12cc3a1019e) (w 0xc361ae80490666 0x174256820104b2 0xcfe109811084b3 0x13021b1c2f70a1d)) (q (w 0x8ac26f437781ce 0xe1e0c98478870b 0x137c2ec82e7010d 0x111408884dd08f2) (w 0x2dc206841307c2 0xe1c1c284fd04a6 0x11a428c438582e2 0x84a1c3c4a70c1e))) (q (q (w 0xe1c0ba86570caa 0x4541c2812d094e 0x78c1918368872f 0xecc0e683490352) (w 0x77426b81f90492 0x17409c835d0092 0x12b412c8377072e 0xd8c27f405d81ce)) (q (w 0x137424f804905ce 0x7741b540e7895a 0x39c09cc18d0092 0xddc1cb805d025a) (w 0x17626584ad04b2 0x10fc33c8381032d 0x8c40f58467081a 0x1a427083e307c2))))))) (q (q (q (q (q (q (w 0xa4c05c819d09be 0x1240b88125096a 0x11e40c9835d09ae 0x8043354069895a) (w 0x12418684d700d2 0xe82034c4ad06ba 0x49417f41978666 0x19b4055821684b3)) (q (w 0x1374173801b03d6 0x18aa00dc125095a 0x90417fc14303ba 0x1840bd84490036) (w 0x1a412c8125095a 0x96200dc479095a 0xbfa120c4ad00d2 0xf842068253044a))) (q (q (w 0x183c1538157083a 0x64c092849f0286 0x5ec22484ad00c2 0x1a409284ad00c2) (w 0x6e00d824108f2 0x8f410380b50439 0x135c0ad83670686 0xd741ad8049061a)) (q (w 0x5cc1e3866080d3 0x2e40ce84e107ca 0x1a425640b5824a 0x1e602a807880d3) (w 0x135c30782fb09bd 0xd74149849f0092 0x1a40abc125095a 0x137c1e5866080d3)))) (q (q (q (w 0x137410482e703e2 0x5e40adc125095a 0x34405a417b895a 0x1a425a84ad02f6) (w 0x3460b1864080d3 0x3a603480e902ad 0x135a03ec18d00f9 0x181a0abc5050ce6)) (q (w 0xd405e806f0296 0x82c0fc815682c7 0x6dc0a7415786ba 0x12b40ab85aa82f7) (w 0xa8c2ad864882af 0x13c02885d7069e 0x18c07584e300d6 0x1c07540518a46))) (q (q (w 0x7e40284063800a 0x55c256835d024a 0x14600d806901d2 0x3ac0db823f0a2d) (w 0x70c05d812e81d3 0x1a40ab805101d2 0x3a6291800a80a3 0x6c074816302f5)) (q (w 0x14403480d100d2 0x86a00dc06903f2 0x1c0764051824a 0xa2c1514007800a) (w 0x12d42cc851104da 0x16c05180d305c2 0x106c214405b81b2 0xa3c15e827b0556))))) (q (q (q (q (w 0xf42cc85110bfe 0x28c06982e1096a 0x16c08883e50866 0x49402e80070a2a) (w 0x14403b835b01b2 0xf610384ad0036 0x2c01a80790c65 0x89417b816a806b)) (q (w 0x314081810501a6 0x49401a800500a6 0x16bc1cf405b8146 0x18cc2cc803700d3) (w 0x16c029807c806f 0x1bc0054035806a 0xda01ac03500d6 0x240b280538cf6))) (q (q (w 0x81c2568049006a 0xf400d805d00a2 0x40c02a8036806b 0xd201ec0a3040e) (w 0xce41d040358566 0x412028c59904d6 0x124256405b8146 0x29401c80d680d7)) (q (w 0x1e62cc805104ce 0x6a42b1407d8402 0x34e04b84f681a3 0x1f413280d10ad9) (w 0x12c316800700d6 0x1f610080d301da 0x12c03e80530355 0x34c076804f008a)))) (q (q (q (w 0xd4100801b00ba 0x1e40528580808b 0x12e100859900a2 0x16a027c1a906d5) (w 0x12c027829b053a 0x80401b404b80d6 0x53c0e4803c806f 0x16c14d806b0b12)) (q (w 0x114025803700aa 0xd601a820100ba 0x6c01a812505dd 0x5e40ad84b4806b) (w 0x8ac2744037895a 0x2e405a84fd03e2 0x12b425a8037024a 0xdc0b9815a806f))) (q (q (w 0x82425684c1096a 0x27201bc125095a 0x3640d780a10176 0x13ac107800b05ba) (w 0x5dc1468405085e 0x58c27e8313081a 0x137c26b822b0b42 0xf6173835d024a)) (q (w 0x1160bb810d09d5 0x9ec13f85e10109 0x4442ec842d0ce2 0xf8421784ed008a) (w 0x1464206841105f2 0x49426f822b0b42 0xe1c01e80b705ce 0x83a01ec4dd024a)))))) (q (q (q (q (q (w 0xb7412781b306e2 0x13b42198399072a 0x44c1f183e5080e 0xcfa022c2e7024a) (w 0xafc2ed404b824a 0x5d426f822b0096 0xdb41988045016e 0x63c0c8817502de)) (q (w 0xe1426e803d031a 0x49425680490982 0x924183403d83b2 0xd740ee804909ae) (w 0xf426080e7095a 0x4e400d8035006e 0xd401b84ad007a 0x81c2bd401b8036))) (q (q (w 0xde1738518806b 0xe7201ec52f00a1 0x6c26540458712 0x12e08d849c8037) (w 0x14e08d812308dd 0x1560e481d306f5 0xea202dc2370b71 0x4cc02d405d8266)) (q (w 0x1f608d856880f3 0x19ea042c1330a9d 0xc2c18b828b009a 0x13ec1a485ed0716) (w 0x9141db83b305ae 0x69c042404d86a6 0x2762f6801a810b 0xf40288295062d)))) (q (q (q (w 0x864158838f0712 0x2741ae805d00a6 0x80c00d84ad009a 0x4cc0d6403d8036) (w 0x1aa028c25d04b6 0x99401c403d807a 0x18c28a830b01aa 0x80c10f839103aa)) (q (w 0xd4c17981b50766 0x18a411d8079083e 0xe601e801b0472 0xe411d820300a1) (w 0x16a01cc03d0036 0xf401c80038006 0x145c07540398036 0x1340da8523043e))) (q (q (w 0xe40fe8565048a 0x7f412280510036 0x195a01ec01b0072 0x3c432b404d89e2) (w 0x127c26f8171045a 0x7f402e80530982 0x14406d805a80a3 0x1340a140518bda)) (q (w 0xc02984c102e2 0x183c0fe805d00a2 0xf400d80390bda 0xed2001c4ad0092) (w 0x9241c6801b805e 0x494090848a8073 0xa4415e82da807b 0x10fc18882a7009b))))) (q (q (q (q (w 0x11e408e811307c2 0x120a028c0b102e2 0x4d202dc1210236 0x17612e825b034e) (w 0xc122804903ee 0x14426e407982da 0x5b400184930746 0x4c40b68003091a)) (q (w 0x7dc12380ef04ba 0x7fc01c405180f2 0x1e40b6800300a2 0x4540fb825c8073) (w 0x132c03c82470072 0x127c058807c8073 0x11241f4848d0982 0x16fa028c16d0006))) (q (q (w 0x11241f4848d02e2 0x31a03cc16d0006 0xb7c13880010062 0xf54219841706ba) (w 0xa9c17c83e507ce 0xc4408983d10522 0x5c417480b1010e 0x1e426f848d08f2)) (q (w 0x5b400180ef0262 0x60fb825d022a 0x7dc000805d0091 0x1252000c16d0006) (w 0xc8c14b403185d2 0xc4202ec39d0cf2 0x59402e849300a2 0x53c2c580bf0012)))) (q (q (q (w 0x74c1f6860f03ca 0x5b400182430392 0x7dc00082370002 0x144121805a80a3) (w 0x6000816d0006 0x146091812108d9 0x601c80010995 0x201cc38f05e9)) (q (w 0x542524001849a 0x157200ac4c709d2 0xd74247405d8176 0x1f62b4849e80f3) (w 0x120a043c2e90911 0x24c31b409d85d2 0x29604d83568143 0x136205ac1270ac1))) (q (q (w 0x31e26b80b786b2 0x138a068c1f70cbd 0x24c05f40d386b2 0x36e039800a8127) (w 0x1312073c32506d9 0x12b2074c4c306b2 0x37c108410386b6 0xb9c27240df845a)) (q (w 0x1fc07f807a820b 0x13341ac84ce80f7 0x57c0e1822280ff 0xd841af844681ff) (w 0x12e092804a821b 0x422091c1250999 0x3fc00541098396 0x41e09d810681ff))))))))) (q (q (q (q (q (q (q (q (w 0x179a04dc09b0af1 0x4ec0854127839a 0x25c04c837e8217 0x4e60ae85e28267) (w 0xb1a09dc1250995 0x10542d041438486 0x9941338308829f 0x56e0d2818882af)) (q (w 0x15da0aec50d021d 0x115c2b4416384ca 0x894231416b8452 0x5be12a8251031a) (w 0x190a0b8c0250c8d 0x16dc1cf4173805a 0xd1c151417583f6 0x2fa0bcc32f02ef))) (q (q (w 0x1062004c0050012 0x1062044c2bd0112 0x43a0bdc2c50106 0x20e05680c90106) (w 0x5e201dc2870075 0x13ca056c17f02fa 0x10bc16e4179828a 0x36e1d680da831f)) (q (w 0x1920c8c171017d 0x6c40f040658702 0x6b603e84c08353 0x6ce057811f0a11) (w 0x5ba0dac60b073d 0xbac235416f82be 0x75608f85588387 0x10541f4825107f2)))) (q (q (q (w 0x7241be411f823e 0x8dc23141d983a6 0xcaa0eec15f0346 0x81402241fd839e) (w 0x102c04c82b6808b 0x6fc02a821f06fe 0xa7c1a741bf862a 0x826101851a83ff)) (q (w 0x86617182e50845 0x55400781690a61 0x44c06582550106 0xa9415383e682ab) (w 0x5560aa825082d3 0xb7a10dc4ab04a1 0x140c06f42238636 0x45e0d8811701bf))) (q (q (w 0x8a616f850b0c9d 0x502116c28d0d01 0xd141514097812e 0x600084ac8283) (w 0x2a11cc15f0695 0x162c0f285170142 0x2860fb8237036e 0x78c326817d0785)) (q (w 0xe2c0e8812b039a 0xc1211fc2450766 0x191409a834504ea 0x4ac0d080bd02e2) (w 0x49c11f80d103ce 0x153205ec1f703c6 0x194c05e800b00e6 0xebc23240bd83ee))))) (q (q (q (q (w 0x4d4048808d03ae 0x2c0dc805d03ca 0x90618b822c82e3 0x4d2123c3b50716) (w 0xebc0eb80fd019a 0x902066c1e5048e 0x5c40a380cd0376 0x4ac0d080bd028a)) (q (w 0x8fc12280d103ee 0x3360dd812e817b 0x1532068c5bf0919 0x5f414b40fd828e) (w 0x6ec1768317017a 0x7942f9803f0392 0x31a01fc1f703ce 0x181424f40bd8346))) (q (q (w 0xb9c03e83e1087e 0x137408a84c109be 0x4ac12d82430142 0x7dc01f80ab017a) (w 0x9a402c860080fb 0xec17a81350012 0x18942c68339019e 0xb0c01f807d03fa)) (q (w 0x2f412d81d30486 0x1cc07e403b83ee 0x51c32984f50016 0x2b203ec1f70076) (w 0x194c05f81910056 0x51c190803f00fa 0x2f201dc1f70076 0xec130825d04ae)))) (q (q (q (w 0xb7a000c00103ee 0x18ea01dc2e90166 0x19641f9812701f6 0x37c2b4403f8476) (w 0x2860c7840c80fb 0x44202ec1f900b9 0x2b60308193095e 0x2ce07280410339)) (q (w 0x171a05ec18d0d05 0x157c32b40cf848a 0x7c42cf40df8caa 0xdac1a1867c8223) (w 0x126c11984c88257 0x36c0c5412f894e 0x1442f6805281b7 0x17c40b080da80a3))) (q (q (w 0x17cc32681470176 0x17427a800a8177 0xb442e5417183f2 0x6461c48602831f) (w 0x83c02181670279 0x25c10e40438422 0x195426040978442 0x193c2268540827b)) (q (w 0xf941e383e3080e 0x12340f784ca82cf 0x18e03185248327 0x27c1388417079d) (w 0x32406582c10066 0x4741f2808b07aa 0x32a019c2eb0226 0xcc1f2801307aa)))))) (q (q (q (q (q (w 0xbac05785c50226 0x804339403383e6 0x27e18a81328117 0x5ea08ec67d0005) (w 0x8dc2f541338502 0x74e10083a682f7 0x7de0f1802f024d 0x132a107c0010079)) (q (w 0x1d40bc42118002 0x7a60db81e882f3 0xd042958001009d 0x5e40f480250546) (w 0x66c2dd814b04ee 0x12b2027c179095a 0x182c0f141798336 0x16ec1518347036e))) (q (q (w 0x1bc0bc814b04ee 0x514036406f809e 0x1462027c04f00de 0x78a036c60f025e) (w 0x1be0a281fb0bf2 0xd1c0ba85bb0c45 0x5cc03a83ad0546 0x41a0a5c14503f6)) (q (w 0x40a5815b005e 0x78c0e581cd07da 0x7ec03a8145000e 0x1f40434007809e) (w 0x1c0368031013a 0x6240c6821100de 0x6bc0f380ab041e 0x51402781fb03c6)))) (q (q (q (w 0x78c0e681f700ea 0x5140e9814503f6 0xc619985bc800f 0xc426c80070205) (w 0x1e00384ad0336 0xc600280730271 0x10dc217841508a9 0x1b60af8296809f)) (q (w 0x822037c1c90211 0x17c15f4075846e 0x186202fc113021e 0xfe0af8615007e) (w 0x1f6014802509e5 0xe72043c20701e9 0x2760af860b0ace 0x61a07ac15f0acd))) (q (q (w 0x71c1fb410383fe 0x146417c8168820f 0xd9433e41098456 0x2ce059810e8273) (w 0x51616b82cb06f9 0x136a0a5c35b0909 0x52c24841738c12 0x5ea0a5c58704be)) (q (w 0x604193417582be 0xd0418b815f01b6 0x196c0af85ef007e 0xfe07a81750476) (w 0x8ec01f861104b5 0xe340e3802e807f 0xb6404780a882eb 0x23c10281d6811f))))) (q (q (q (q (w 0x5d410f82c701f6 0x23e2d2823b071a 0x3e2054c03f033d 0x67a07cc001007e) (w 0xfc11d825d077e 0x3de01f80f681f7 0x5d60d383bf04b5 0x3dc23d417b8476)) (q (w 0x1472054c0a902f6 0x138c019c0610066 0x1dc09a80ef06ba 0x3ec25681150152) (w 0x1e401f808f0926 0x18607c803f095a 0xc4425c82f7083d 0x44c1f0843f0552))) (q (q (w 0xfc23981290aa6 0x23c00084870976 0x5ec25484b880ef 0x1974000803f00ee) (w 0x4fc14140778002 0x5d401f806a80f3 0xcc23c406b8476 0x18418c848d09ba)) (q (w 0x12b40478493022a 0x4d4077803f00ee 0x4840a5403380d6 0x1e412e81eb02ba) (w 0x154403b80610cba 0xfc1a180d9077e 0x40e8860b0a5a 0x8ec019825d011e)))) (q (q (q (w 0xf4a019c03f0006 0x59c087403f87fa 0x16e0a1805a80c3 0x14ca035c0710005) (w 0x10dc22f81c300ca 0x19626d81c5023e 0x10e0a981b10085 0x136a03bc3150321)) (q (w 0x70426d40798376 0x2a61c484da811f 0x136a07bc38b09b5 0xc5426d40f986fa) (w 0x4a615a84da81f7 0xc5a09ac36f0571 0x15bc26d414386de 0x54e20584da8297))) (q (q (w 0x136a0aec42509b5 0xde426d41678b4e 0x5ee2c784da82eb 0x136a0c0c57d09b5) (w 0x1a1426d405580aa 0x11602284da830f 0x136a0c8c1d909b5 0x33c26d419b861e)) (q (w 0x20604084da819f 0x136a04fc09f09b5 0x51426d419f8afe 0x69e2e484da828b) (w 0x136a01ac03509b5 0x6fc26d40cd819a 0x6fe2b984da8377 0x121a03bc07709b5))))))) (q (q (q (q (q (q (w 0x46c24c41c18242 0x4942f684b28237 0x3ec0cd411b8236 0x46e08d81c08387) (w 0x70625b83590971 0x170a0e2c0fb00d9 0x14414c41c78492 0xc035815a80a3)) (q (w 0x63c27d815680d7 0xe34122801a82af 0x3ce11380f282b7 0x12cc25e811b09d5) (w 0x63e22283108237 0x72619b832d0a91 0x13520e5c3370a91 0x4320e6c12f0a8e))) (q (q (w 0x2820e8c1f105ce 0x78c0f582550926 0x5e40c4818d00f2 0x2ac05f8007004a) (w 0x4d410885cd055a 0x28604a81bd012a 0x254050813502e5 0x28610881250b9a)) (q (w 0x2400180730545 0x286050828d0142 0x3f20c4c125099d 0x99c13c80030542) (w 0x25401580bf056e 0x284015800b0142 0x4bc25f40a1812a 0xb9c2aa40fd839a)))) (q (q (q (w 0x6bc0378015035a 0x15c0a983b100a2 0x1f41a3834501da 0x5cc001839b075a) (w 0x30415680ab0546 0x940158029000a 0x183416480a1018a 0xb341348267026a)) (q (w 0xcf2002c095056e 0xa8c1a38345033e 0xac0148173004a 0x3040018029075a) (w 0xb3400282c904ce 0x2540628135056e 0xdc00a40058142 0x4b430784cb01fa))) (q (q (w 0x6bc09380d7022a 0x5dc01a81530302 0x1f400181a1031a 0x14001861d075a) (w 0xadc09a82cf059a 0x7c01282c90c1a 0x31406080290056 0x3e2002c0a1012a)) (q (w 0x2e40b540158702 0x4cc065401f8232 0x1612012c2910192 0x7bc33181d5041a) (w 0x7c41ef82548053 0xde11b863c8057 0x71202bc33900d1 0x572034c0fb02f6))))) (q (q (q (q (w 0x2f4089406f82ea 0x25620a83e904aa 0x1a0a050c15109e5 0x64406f82c9014a) (w 0x19f40ac81870486 0x81412d82250002 0x19542af81ac814b 0x157c08740bd8416)) (q (w 0x316094826a8183 0x6441cf83390592 0x32605481cf03fa 0x35e2ba80d906e9) (w 0xa8a02fc05f02d1 0x92013c02d004e 0x26c164402d83e6 0x26e0b3814b03f6))) (q (q (w 0x8b4039851f0285 0x7c423840d982c2 0xe7c0e585ae81bf 0x94a076c599040e) (w 0x4c059411984fa 0x10d4065808305be 0x161420083d70792 0x3c0724013815e)) (q (w 0x3e02080cb0106 0x17ca041c1a10a9d 0x4fc0ed40af820e 0x56412d818503d6) (w 0x10242a08215044a 0x222059c1b10802 0x8a42ff827b0032 0x11c1ff80410172)))) (q (q (q (w 0x6c42c28401086a 0x86413d82de808f 0x782072c2fd0ce2 0xf841fe819d002e) (w 0x174426f40178172 0x1232083c49f0996 0x3d40da412d85d2 0x164c26c412f82be)) (q (w 0x8440fa8133821a 0x137c1158506826b 0x52e09681f50982 0x409681350996) (w 0x4b42c9413589ba 0x4b40fa810d09b2 0x54e26e821102a3 0xf64068800f0ab1))) (q (q (w 0x152c05a845f07d2 0x57609681f509be 0x137400081530996 0x4d605881350416) (w 0x4cc0a5820b02b9 0x4ce32e812d01ba 0x11a0a5c1f30969 0x193c200818f0522)) (q (w 0x672023c4b50982 0xf641808575001e 0xe0c22f845b07d2 0xcc25a84df0a96) (w 0x52c023820b0996 0x4d4096865d0266 0x164a007c12109ba 0x64012404783ea)))))) (q (q (q (q (q (w 0xf5407180d105be 0x30c10d84ef085e 0x167c115840d0822 0x2c426084df09b2) (w 0x8440fa810d02a2 0x192012c12d09ba 0x401284cb03ea 0x96107800f09ba)) (q (w 0x1082032c0fb0651 0xb2061c31d063e 0x32c0ef83110022 0x38c1ec8403087e) (w 0xec2888437085e 0x19406184d68023 0x12d4260801104da 0x1374096865d0296))) (q (q (w 0x52008c025001e 0x117c2308539055a 0x4c0d7811f086e 0x136402384df016a) (w 0x4b426e810d096a 0x374008820b001e 0x77426c4013804a 0x135c1ae8359095a)) (q (w 0x4c265800f0376 0x3e24681210022 0xf1c21980df05b9 0x4e1f2801189da) (w 0x11d200ac09b001d 0x164109829f0356 0x12b40b2834f015a 0x4dc0d6813d0012)))) (q (q (q (w 0xcec0f281470646 0x49c11283ed0492 0xbc00d82850a1e 0x17041c685a30c6a) (w 0x24c326401b801e 0x15ac27e4025815e 0x165c139822b0682 0xb4c17a84df06ce)) (q (w 0x158c33c8197031a 0x12b4024800f0666 0x3c0fd8007004a 0xd940be834a805b) (w 0x39413785d8805f 0xf94078843305be 0x11e201dc00f025a 0x30401d805f00f6))) (q (q (w 0xbc08181590306 0xb4c16a81d70496 0xa2413582bb0b52 0x7ec00380b10672) (w 0x3c26f822b0a5e 0x55c0858106805f 0x15240fe818d034a 0x794017836d011a)) (q (w 0x135c00586530372 0x7ec10880070a5e 0x50c09684c1001e 0x130401680c701b2) (w 0x84400781fb0036 0x130401681790162 0x7ec10880b10036 0x55200ac015001e))))) (q (q (q (q (w 0x38c1eb83c9081a 0x193c289840107fa 0x12d426081ef0362 0x25200dc0b10996) (w 0x1a1c25a402d88fa 0xb7415680f9035e 0x2a409683c70866 0xfc0aa402f801e)) (q (w 0x12d426081930052 0x2c408985590082 0x132c017841107ca 0x4b400a801b0162) (w 0x199433c84d8802b 0x7ec01284ad06b6 0x3fa00dc00f000e 0x79400480bf0122))) (q (q (w 0x3c00381fb036e 0x1e00a801b02f2 0x1034265819302dd 0x5425a80d707c2) (w 0xe40cb4009800e 0xd0c2c4401b8cf2 0x3c0e4801b0c16 0x132c2a281b2804b)) (q (w 0x194425a8025027e 0x1c00a800f0666 0x1e00484ad0092 0x1e003800902f1) (w 0x1a004c01900cd 0x8140ad4007807a 0x9c0a64015801e 0x19442fe832d0682)))) (q (q (q (w 0x41dd801b032e 0x14a200cc00f040a 0x127c121825d0262 0x6e00084b5022e) (w 0x8dc2f7832301b5 0x13040af809d00da 0x12426c801b095a 0x137c00782050032)) (q (w 0x3a00cc007002a 0x2ca00cc01900ee 0x130432a84b5031e 0x68c12182370c1e) (w 0x3c102812d0a36 0x12b405b8001002a 0x6400384d706ba 0x32428d8178802b))) (q (q (w 0x81431a82850676 0x1c0078187008a 0x3a00ac0150032 0x5408a800700b6) (w 0x4c06b4007891a 0x193c1278042801f 0x5606c81708027 0x46420680170bb1)) (q (w 0x8ac0d881990b42 0x66334859a802f 0x5600380150005 0x12d426580b9001d) (w 0x130426e82e7001f 0x6e00a80070006 0x46265801109b9 0xb7c26f814f086d)))))))) (q (q (q (q (q (q (w 0x44401584de804b 0x4426e84cb0822 0x4623484b50172 0x136200dc01b002a) (w 0x12d426e84cb03a2 0x2ea00ac01b002a 0x6e00382010116 0x130200cc019000d)) (q (w 0xc0a013c2e1025e 0x94c21d822f0462 0xa441b0826307de 0xabc13d84d903da) (w 0x88c265816f0622 0x10cc206843f0bfe 0x12d406b83e507c2 0x6400d80270982))) (q (q (w 0x9e0038003002a 0x862014c01b0969 0x3b426f828f002e 0x136417080070202) (w 0x5e00c80290996 0x22015c305038d 0x88c15480e101c6 0xf2421a810f033a)) (q (w 0x3cc12940098172 0x193c00981ed0b42 0x104c200840908a6 0x6c426584d90012) (w 0x5b400b80290172 0x6400d83930632 0x1c0018015004e 0x39c0a040098276)))) (q (q (q (w 0x694035836b0c7e 0x4e003800300e2 0x6a200ac171000d 0x15c04340178172) (w 0x1c00cc599040e 0x50c11680148037 0x5600380030012 0x6400a80110981)) (q (w 0x1c00481430a5e 0x354170800e8023 0x1f401084dd0146 0x284279808700c6) (w 0x8e4305829f0272 0x54008815f0c2a 0x50c00380030a5e 0x34c082400f8012))) (q (q (w 0x3c063401185ce 0x6c009400f8012 0x48c1ac81890a5e 0x3c004814300a2) (w 0xc6c03084c08013 0x68c01b813d096a 0x2400080070bda 0x18ec2f282a2801f)) (q (w 0x57c2f68237012e 0x14a200ac009000e 0xc6c09e80610342 0x2400084b50982) (w 0x1c00a84d90bda 0x142007c00f0012 0x3c00ac1150106 0x3e00380030012))))) (q (q (q (q (w 0x89418d80bd0981 0x56400085ed0412 0x50c00481a30206 0x660038003001e) (w 0x6200dc085000d 0x242f6801b00a6 0x7fc0c54019800e 0x85400b8159027e)) (q (w 0xf8c1f28407078e 0x3a40e085750362 0x50c0048001027a 0x640038003001e) (w 0x5e00380090bda 0x5600380150005 0x1c00180750011 0x50c019806c8033))) (q (q (w 0x5c00c80070006 0x26004800f002a 0x51c0fc807903c5 0x7a007c009000e) (w 0x12d424f84dd03e2 0x3c2608077002f 0x2426580070006 0x19d4206843c801f)) (q (w 0x3dc0b083e101fa 0x1407c800b021e 0x33403c84f50156 0x2400381f900ba) (w 0x660038003027a 0xd5414585e90545 0x144419d826d0cf6 0x12d41788599073a)))) (q (q (q (w 0x81c01a80a905c2 0x1c00184c1002e 0x132c0078019027a 0x11a4012400f8012) (w 0x3dc26083730996 0x58433a80f9031a 0x2ac0028073051a 0x33403c84f50016)) (q (w 0xc00481f900ba 0x5e004809b000e 0x52419a80c50015 0x3ec0df822d0a5e) (w 0x100c01640198012 0x7e07b81c28037 0x222010c0090102 0x17fc0ef827b003a))) (q (q (w 0xbf407183fd05be 0xd4410d840d009e 0x760f8822b0222 0x17fc11a827b0099) (w 0x6c21b844905be 0x137423481f1003a 0x132c25a831b0982 0x3c07780070006)) (q (w 0x2403b401b802e 0x46a012c01b003b 0xee408440278a22 0x38c07084df08f2) (w 0x9b400680270996 0x6940bf82a30ada 0xd540ac836b031a 0xac19d867b0516)))))) (q (q (q (q (w 0xb841788599073a 0xc01a80a9040e 0x942608009000e 0x3600780170036) (w 0x2c04f81290ccd 0x6fc0a48055045a 0x28c001800901f6 0x12c08a8021000e)) (q (w 0x1fa005c00d0532 0xa640058013024a 0x694095400f801a 0xbc4037839d0676) (w 0x26c01a80a9040e 0x3c0058009000e 0x1c001800d0532 0x2400f80ce8017))) (q (q (w 0xa5c31c8282801b 0x80c00480fb00aa 0xc00c800d000e 0x152006c00b000e) (w 0x82408e836b0686 0x1c00180090346 0x1774151400f8002 0xb44047802301b6)) (q (w 0xd041a180a7028a 0x66c12d81a70bee 0x33c12280f702c6 0x17b400080030012) (w 0xc42009c0070406 0x15d41f0843f0022 0x3c009860f0382 0x400385ed027a)))) (q (q (w 0x60058015001a 0x294260400d803a 0xc004800d0346 0x40058015000e) (w 0x114178833a801f 0x4006800f006a 0x6003800b0012 0x2e00380190005)) (q (w 0x1c00180690001 0xc2005c0090016 0x26400280eb042e 0x65407a85d501f2) (w 0x1c0018009000e 0xd32002c00b0002 0x140048195047a 0x80070006)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2075881 : (runProg 5 (evenMask 217) (s2075881,get4 s2075881 0) p2075881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h45 h55 h59 h61 h90 h95 h103 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u43 := (R (R (R Z4114 u45 45) u107 107) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have good : Claims4 f s2075881 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1430,Z3578,(R u1 Z9 1)⟩,⟨(R u1 Z408 1),(R u40 (R u34 Z1812 34) 40),Z3917,(R u1 Z408 1)⟩,⟨Z713,(R u48 Z2345 48),Z713,Z713⟩,⟨Z1161,Z2965,Z1161,Z1161⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1497 u95 95) u125 125),Z3639,(R u65 Z117 65)⟩,⟨Z486,(R u111 (R u103 Z2002 103) 111),Z3955,Z486⟩,⟨(R u48 (R u15 Z784 15) 48),Z2623,(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨Z1216,(R (R Z3122 u123 123) u128 128),Z1216,Z1216⟩⟩,⟨⟨(R u1 Z205 1),Z1536,Z3759,(R u1 Z205 1)⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 Z2126 34),(R (R Z4055 u45 45) u109 109),(R (R Z561 u79 79) u107 107)⟩,⟨Z935,(R u117 Z2732 117),Z935,Z935⟩,⟨(R u90 Z1271 90),Z3325,(R u90 Z1271 90),(R u90 Z1271 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1657 u95 95) u128 128),Z3866,(R u15 Z308 15)⟩,⟨(R u15 Z630 15),Z2223,Z4154,(R u15 Z630 15)⟩,⟨(R u117 Z1065 117),(R u55 (R u40 Z2869 40) 55),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3460,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1439,Z3595,(R u65 Z28 65)⟩,⟨(R u1 Z424 1),(R u98 Z1841 98),Z3924,(R u1 Z424 1)⟩,⟨Z722,(R (R Z2376 u109 109) u112 112),Z722,Z722⟩,⟨(R (R Z1180 u95 95) u119 119),(R u90 Z2995 90),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z128 65),Z1503,Z3691,(R u65 Z128 65)⟩,⟨(R Z507 u66 66),(R u48 (R u40 Z2031 40) 48),Z4017,(R Z507 u66 66)⟩,⟨(R u48 Z795 48),(R (R Z2641 u119 119) u123 123),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z3199 u61 61) u64 64),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z227 65),(R u90 Z1545 90),Z3764,(R u65 Z227 65)⟩,⟨Z588,(R u98 Z2145 98),Z4064,Z588⟩,⟨Z962,(R (R (R u117 Z2747 117) u119 119) u125 125),Z962,Z962⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3337,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z329,(R u98 Z1739 98),Z3875,Z329⟩,⟨Z652,(R u48 (R u43 Z2230 43) 48),Z4167,Z652⟩,⟨(R u18 Z1087 18),(R (R Z2907 u119 119) u128 128),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3467,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1470 u31 31) u61 61),Z3616,(R u1 Z91 1)⟩,⟨(R u65 Z443 65),(R u40 (R u34 Z1916 34) 40),Z3936,(R u65 Z443 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1187,(R u90 Z3010 90),Z1187,Z1187⟩⟩,⟨⟨Z146,Z1515,Z3718,Z146⟩,⟨(R u43 (R u15 Z519 15) 43),(R u43 Z2080 43),Z4030,(R u43 (R u15 Z519 15) 43)⟩,⟨Z817,Z2647,Z817,Z817⟩,⟨Z1248,(R (R Z3224 u125 125) u128 128),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1629 u31 31) u64 64),Z3835,(R u65 Z238 65)⟩,⟨Z609,(R u98 Z2154 98),Z4076,Z609⟩,⟨(R (R Z967 u81 81) u84 84),Z2753,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3420,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z1769 u33 33) u39 39),Z3900,(R u103 Z336 103)⟩,⟨Z681,Z2269,Z681,Z681⟩,⟨Z1135,Z2922,Z1135,Z1135⟩,⟨Z1401,Z3496,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1479,Z3632,(R u1 Z101 1)⟩,⟨(R u65 Z450 65),(R u98 Z1938 98),Z3944,(R u65 Z450 65)⟩,⟨(R u15 Z780 15),Z2594,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1197,(R (R Z3096 u59 59) u64 64),Z1197,Z1197⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1529,Z3745,(R (R Z190 u66 66) u84 84)⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R (R Z2116 u97 97) u107 107) u109 109),Z4046,(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R Z827 u79 79) u112 112),Z2690,(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨(R u90 Z1264 90),Z3317,(R u90 Z1264 90),(R u90 Z1264 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1646,Z3858,(R (R Z298 u66 66) u86 86)⟩,⟨Z618,(R u98 Z2161 98),(R (R Z4129 u45 45) u109 109),Z618⟩,⟨Z1023,(R u63 (R u55 Z2811 55) 63),Z1023,Z1023⟩,⟨Z1341,Z3439,Z1341,Z1341⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z1796 u97 97) u107 107),(R (R Z3908 u45 45) u109 109),(R Z401 u104 104)⟩,⟨Z700,(R u48 Z2341 48),Z700,Z700⟩,⟨(R u55 Z1148 55),(R (R Z2959 u123 123) u125 125),(R u55 Z1148 55),(R u55 Z1148 55)⟩,⟨(R u90 Z1423 90),Z3553,(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u90 Z1432 90),Z3579,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z411 1),(R u98 Z1828 98),Z3918,(R u1 Z411 1)⟩,⟨Z718,(R Z2354 u45 45),Z718,Z718⟩,⟨Z1167,Z2966,Z1167,Z1167⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1499 u95 95) u125 125),Z3641,(R u65 Z118 65)⟩,⟨(R u90 Z497 90),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3957,(R u90 Z497 90)⟩,⟨(R u48 (R u15 Z786 15) 48),Z2624,(R u48 (R u15 Z786 15) 48),(R u48 (R u15 Z786 15) 48)⟩,⟨Z1217,Z3177,Z1217,Z1217⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1538 90),Z3760,(R u1 Z211 1)⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 Z2134 34),Z4059,(R (R Z563 u79 79) u107 107)⟩,⟨(R Z940 u17 17),(R u117 Z2733 117),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1273,Z3327,Z1273,Z1273⟩⟩,⟨⟨(R u15 Z314 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3868,(R u15 Z314 15)⟩,⟨(R u15 Z632 15),(R u48 (R u43 Z2224 43) 48),Z4156,(R u15 Z632 15)⟩,⟨(R u117 Z1069 117),(R u40 Z2878 40),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3462,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1447,Z3613,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z426 1),(R u117 (R u103 Z1881 103) 117),Z3925,(R u1 Z426 1)⟩,⟨Z723,(R (R Z2377 u109 109) u112 112),Z723,Z723⟩,⟨(R (R Z1181 u95 95) u119 119),(R u90 Z2998 90),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),Z1504,Z3703,(R u65 Z129 65)⟩,⟨Z512,(R u40 (R Z2034 u39 39) 40),Z4019,Z512⟩,⟨(R u48 Z796 48),(R (R Z2642 u119 119) u123 123),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z3200 u61 61) u64 64),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1550 u86 86),Z3765,(R u65 Z231 65)⟩,⟨Z590,(R u98 Z2148 98),(R (R Z4069 u45 45) u109 109),Z590⟩,⟨Z963,(R (R (R u117 Z2748 117) u119 119) u125 125),Z963,Z963⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3339,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u103 Z330 103),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3881,(R u103 Z330 103)⟩,⟨(R (R Z666 u79 79) u109 109),(R u43 Z2233 43),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z1089 18),(R (R (R Z2909 u104 104) u119 119) u128 128),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1394,Z3488,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1471 u31 31) u61 61),Z3618,(R u1 Z92 1)⟩,⟨(R u65 Z446 65),(R u40 (R u34 Z1917 34) 40),Z3938,(R u65 Z446 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1190,Z3071,Z1190,Z1190⟩⟩,⟨⟨Z159,Z1516,Z3719,Z159⟩,⟨(R u43 Z522 43),(R (R Z2089 u33 33) u45 45),Z4035,(R u43 Z522 43)⟩,⟨Z820,Z2678,Z820,Z820⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z3225 u125 125) u128 128),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩⟩,⟨⟨Z275,(R (R Z1630 u31 31) u64 64),Z3840,Z275⟩,⟨Z614,(R u98 Z2157 98),Z4077,Z614⟩,⟨(R u18 Z981 18),(R u117 Z2781 117),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3432,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u103 Z342 103),(R u103 Z1778 103),Z3901,(R u103 Z342 103)⟩,⟨Z694,(R (R Z2270 u107 107) u112 112),Z694,Z694⟩,⟨(R u55 Z1136 55),(R (R Z2934 u59 59) u61 61),(R u55 Z1136 55),(R u55 Z1136 55)⟩,⟨Z1404,Z3505,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1490,Z3633,(R u1 Z103 1)⟩,⟨(R u65 Z452 65),(R u98 Z1948 98),Z3945,(R u65 Z452 65)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u55 Z2595 55),(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨Z1199,(R (R Z3118 u123 123) u128 128),Z1199,Z1199⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1530,Z3746,(R (R Z191 u66 66) u84 84)⟩,⟨Z541,Z2117,Z4048,Z541⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z2696 u84 84) u114 114),(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨(R u90 Z1265 90),Z3318,(R u90 Z1265 90),(R u90 Z1265 90)⟩⟩,⟨⟨Z300,(R (R Z1654 u95 95) u128 128),Z3860,Z300⟩,⟨(R u15 Z619 15),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R Z4130 u45 45) u109 109),(R u15 Z619 15)⟩,⟨(R (R Z1046 u17 17) u53 53),(R u63 (R u55 Z2815 55) 63),(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3445,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z402 u104 104),(R u40 (R u34 Z1800 34) 40),Z3912,(R Z402 u104 104)⟩,⟨Z701,(R u48 Z2342 48),Z701,Z701⟩,⟨(R Z1150 u31 31),(R (R Z2960 u123 123) u125 125),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u90 Z1424 90),Z3559,(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1433 90),Z3589,(R u65 Z24 65)⟩,⟨(R u1 Z421 1),(R u98 Z1839 98),Z3922,(R u1 Z421 1)⟩,⟨Z719,Z2374,Z719,Z719⟩,⟨(R (R Z1177 u95 95) u119 119),Z2977,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z125 65),Z1500,Z3642,(R u65 Z125 65)⟩,⟨Z498,(R u48 (R u40 Z2026 40) 48),Z3959,Z498⟩,⟨(R u48 (R u15 Z787 15) 48),Z2630,(R u48 (R u15 Z787 15) 48),(R u48 (R u15 Z787 15) 48)⟩,⟨Z1218,Z3196,Z1218,Z1218⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1539 90),Z3762,(R u65 Z225 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z2135 34),Z4061,(R (R Z564 u79 79) u107 107)⟩,⟨Z960,(R u117 Z2736 117),Z960,Z960⟩,⟨Z1274,Z3328,Z1274,Z1274⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1735 98),Z3873,(R u15 Z317 15)⟩,⟨(R Z643 u45 45),(R u48 (R u43 Z2228 43) 48),Z4163,(R Z643 u45 45)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2898,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3463,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1453,Z3614,Z88⟩,⟨(R u65 Z434 65),(R u117 (R u103 Z1894 103) 117),(R (R Z3930 u45 45) u109 109),(R u65 Z434 65)⟩,⟨(R u15 Z735 15),(R (R Z2378 u109 109) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1182,(R u90 Z3004 90),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1510,Z3706,(R u65 Z130 65)⟩,⟨(R u15 Z513 15),Z2064,(R (R Z4024 u45 45) u109 109),(R u15 Z513 15)⟩,⟨Z814,(R (R Z2645 u119 119) u123 123),Z814,Z814⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z3201 u61 61) u64 64),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1606,Z3823,(R u65 Z232 65)⟩,⟨Z592,(R u98 Z2151 98),Z4073,Z592⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R u117 Z2750 117) u119 119) u125 125),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3385,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z332,Z1746,Z3895,Z332⟩,⟨(R (R Z670 u79 79) u109 109),(R u48 Z2242 48),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1129,(R (R (R Z2910 u104 104) u119 119) u128 128),Z1129,Z1129⟩,⟨Z1399,Z3491,Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1473 u31 31) u61 61),Z3619,(R u1 Z99 1)⟩,⟨(R u65 Z447 65),(R u40 (R u34 Z1918 34) 40),Z3939,(R u65 Z447 65)⟩,⟨Z777,(R u117 Z2525 117),Z777,Z777⟩,⟨Z1191,(R (R Z3092 u59 59) u64 64),Z1191,Z1191⟩⟩,⟨⟨Z172,Z1520,Z3722,Z172⟩,⟨(R u43 (R u15 Z525 15) 43),Z2100,(R (R Z4040 u45 45) u109 109),(R u43 (R u15 Z525 15) 43)⟩,⟨(R (R Z825 u79 79) u112 112),Z2679,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z3226 u125 125) u128 128),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩⟩,⟨⟨Z288,(R (R Z1631 u31 31) u64 64),Z3849,Z288⟩,⟨Z615,(R u98 Z2158 98),Z4078,Z615⟩,⟨(R u18 Z982 18),(R u117 Z2782 117),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z3434,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u103 Z345 103),(R u103 Z1779 103),Z3902,(R u103 Z345 103)⟩,⟨Z695,(R (R Z2271 u107 107) u112 112),Z695,Z695⟩,⟨(R u55 Z1139 55),(R (R Z2935 u59 59) u61 61),(R u55 Z1139 55),(R u55 Z1139 55)⟩,⟨Z1413,Z3521,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1495 u95 95) u125 125),Z3635,(R u1 Z104 1)⟩,⟨Z455,(R u98 Z1950 98),Z3946,Z455⟩,⟨(R u15 Z782 15),(R u55 Z2600 55),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1200,(R (R Z3119 u123 123) u128 128),Z1200,Z1200⟩⟩,⟨⟨Z194,(R u90 Z1532 90),Z3756,Z194⟩,⟨Z546,(R u34 Z2122 34),Z4049,Z546⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R Z2697 u84 84) u114 114),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 Z1267 90),Z3321,(R u90 Z1267 90),(R u90 Z1267 90)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1655 u95 95) u128 128),Z3861,(R u15 Z302 15)⟩,⟨(R u15 Z620 15),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z4131 u45 45) u109 109),(R u15 Z620 15)⟩,⟨Z1063,(R u63 (R u55 Z2824 55) 63),Z1063,Z1063⟩,⟨(R (R Z1364 u31 31) u59 59),Z3449,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z403 u104 104),(R u40 (R u34 Z1810 34) 40),Z3914,(R Z403 u104 104)⟩,⟨Z710,(R u48 Z2343 48),Z710,Z710⟩,⟨Z1156,(R (R Z2961 u123 123) u125 125),Z1156,Z1156⟩,⟨Z1426,Z3572,Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1436 90),Z3591,(R u65 Z25 65)⟩,⟨(R u1 Z423 1),(R u98 Z1840 98),Z3923,(R u1 Z423 1)⟩,⟨Z720,Z2375,Z720,Z720⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2991 u26 26) u50 50),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z126 65),Z1502,Z3644,(R u65 Z126 65)⟩,⟨(R u90 Z501 90),(R u48 (R u40 Z2029 40) 48),Z3960,(R u90 Z501 90)⟩,⟨(R u48 Z793 48),Z2636,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1228,(R (R Z3198 u61 61) u64 64),Z1228,Z1228⟩⟩,⟨⟨(R u65 Z226 65),Z1542,Z3763,(R u65 Z226 65)⟩,⟨Z587,(R u34 Z2137 34),Z4063,Z587⟩,⟨Z961,(R u117 Z2745 117),Z961,Z961⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3333,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R Z323 u39 39),(R u98 Z1736 98),Z3874,(R Z323 u39 39)⟩,⟨Z650,(R u48 (R u43 Z2229 43) 48),Z4164,Z650⟩,⟨(R u18 Z1077 18),(R (R (R Z2906 u104 104) u119 119) u128 128),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3465,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1469 u31 31) u61 61),Z3615,(R u1 Z89 1)⟩,⟨(R u65 Z437 65),Z1905,Z3934,(R u65 Z437 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z2379 u109 109) u112 112),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1184,(R u90 Z3007 90),Z1184,Z1184⟩⟩,⟨⟨Z139,Z1514,Z3716,Z139⟩,⟨(R u15 Z518 15),(R u43 Z2067 43),Z4028,(R u15 Z518 15)⟩,⟨Z815,(R (R Z2646 u119 119) u123 123),Z815,Z815⟩,⟨Z1235,Z3220,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1617,Z3833,(R u65 Z237 65)⟩,⟨Z598,(R u98 Z2152 98),Z4075,Z598⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R u117 Z2752 117) u119 119) u125 125),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3412,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u103 Z333 103),(R u43 Z1766 43),Z3896,(R u103 Z333 103)⟩,⟨Z671,Z2265,Z671,Z671⟩,⟨(R u55 Z1133 55),Z2912,(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨Z1400,Z3495,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1478,Z3620,(R u1 Z100 1)⟩,⟨(R u65 Z449 65),(R u98 Z1937 98),Z3943,(R u65 Z449 65)⟩,⟨(R u15 Z778 15),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1192,(R (R Z3094 u59 59) u64 64),Z1192,Z1192⟩⟩,⟨⟨Z185,(R u90 Z1527 90),Z3724,Z185⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R (R Z2112 u97 97) u107 107) u109 109),Z4044,(R u43 (R u15 Z530 15) 43)⟩,⟨(R (R Z826 u79 79) u112 112),Z2681,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨(R u90 Z1262 90),(R (R Z3227 u125 125) u128 128),(R u90 Z1262 90),(R u90 Z1262 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1643,Z3854,(R (R Z296 u66 66) u86 86)⟩,⟨Z617,(R u98 Z2160 98),(R (R Z4127 u45 45) u109 109),Z617⟩,⟨(R u18 Z985 18),(R (R Z2805 u86 86) u114 114),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u90 Z1337 90),Z3437,(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨Z353,(R u103 Z1791 103),Z3903,Z353⟩,⟨Z698,Z2329,Z698,Z698⟩,⟨(R u55 Z1145 55),(R (R Z2938 u59 59) u61 61),(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨(R u90 Z1421 90),Z3543,(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1496 u95 95) u125 125),Z3637,(R u65 Z116 65)⟩,⟨(R (R Z484 u2 2) u26 26),(R u111 (R u103 Z1999 103) 111),(R (R Z3951 u45 45) u109 109),(R (R Z484 u2 2) u26 26)⟩,⟨(R u15 Z783 15),(R u55 Z2613 55),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1202,(R (R Z3120 u123 123) u128 128),Z1202,Z1202⟩⟩,⟨⟨(R u1 Z195 1),(R u90 Z1533 90),Z3758,(R u1 Z195 1)⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z2125 34),Z4050,(R (R Z560 u79 79) u107 107)⟩,⟨Z917,(R (R Z2699 u84 84) u114 114),Z917,Z917⟩,⟨(R u90 Z1268 90),Z3323,(R u90 Z1268 90),(R u90 Z1268 90)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1656 u95 95) u128 128),Z3864,(R u15 Z305 15)⟩,⟨(R u15 Z621 15),(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R Z4132 u45 45) u109 109),(R u15 Z621 15)⟩,⟨(R u117 Z1064 117),(R u55 (R u40 Z2865 40) 55),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3456,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z404 u104 104),(R u40 (R u34 Z1811 34) 40),Z3916,(R Z404 u104 104)⟩,⟨Z711,(R u48 Z2344 48),Z711,Z711⟩,⟨Z1158,(R (R Z2964 u123 123) u125 125),Z1158,Z1158⟩,⟨Z1427,Z3575,Z1427,Z1427⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2075881 ok2075881)
