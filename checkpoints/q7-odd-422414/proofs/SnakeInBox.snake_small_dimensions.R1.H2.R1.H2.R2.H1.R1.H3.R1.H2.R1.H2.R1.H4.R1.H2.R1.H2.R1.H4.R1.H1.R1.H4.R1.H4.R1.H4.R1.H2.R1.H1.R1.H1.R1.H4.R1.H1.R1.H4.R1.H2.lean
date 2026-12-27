import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2082397 : Store4 := (node (node (node (node (node (lf 155655) (lf 16443154611) (lf 3449251) (lf 15435874400)) (node (lf 5570256915) (lf 1417373) (lf 3490145) (lf 5570256915)) (node (lf 35736342749201) (lf 6241820755) (lf 15369207836) (lf 35736342749201)) (node (lf 96218878664843) (lf 132506789404841) (lf 15369420854) (lf 96218878664843))) (node (node (lf 2617434119) (lf 35737953558581) (lf 3178789) (lf 16107044970)) (node (lf 47832447000599) (lf 1728707) (lf 3424633) (lf 47832447000599)) (node (lf 319523) (lf 53332287348761) (lf 868382) (lf 319523)) (node (lf 96768768688294) (lf 1974385) (lf 131953878499386) (lf 96768768688294))) (node (node (lf 11476787339) (lf 136901614297241) (lf 3522871) (lf 11476787339)) (node (lf 119307280490633) (lf 4899528713) (lf 9664225296) (lf 119307280490633)) (node (lf 1026919682631073954) (lf 1810637) (lf 1335382) (lf 1026919682631073954)) (node (lf 97318524493969) (lf 133605831098546) (lf 1597518) (lf 97318524493969))) (node (node (lf 43433863667727) (lf 12550758555) (lf 3457359) (lf 43433863667727)) (node (lf 12550627475) (lf 6510207049) (lf 105563317338136) (lf 12550627475)) (node (lf 8486285992611741450374) (lf 57731273252903) (lf 11677728814) (lf 8486285992611741450374)) (node (lf 102816619602099) (lf 136905573990584) (lf 786510) (lf 102816619602099)))) (node (node (node (lf 1335431) (lf 1396146674501828646) (lf 3424537) (lf 16643981408)) (node (lf 12013723795) (lf 175926222979104) (lf 3506535) (lf 12013723795)) (node (lf 53328528777241) (lf 16443416787) (lf 1335326) (lf 53328528777241)) (node (lf 11879686315) (lf 136905372803273) (lf 133053121708086) (lf 11879686315))) (node (node (lf 13355835527) (lf 66524279136297) (lf 3326245) (lf 136355548954736)) (node (lf 47832447049751) (lf 1679561) (lf 3187075) (lf 47832447049751)) (node (lf 1400995) (lf 136903762026649) (lf 11677319203) (lf 1400995)) (node (lf 1450033) (lf 132506990739632) (lf 13087801408) (lf 1450033))) (node (node (lf 112710479093899) (lf 106115288604825) (lf 3440961) (lf 112710479093899)) (node (lf 7969822186296669536392) (lf 15638143177) (lf 9664462864) (lf 7969822186296669536392)) (node (lf 88859811084653856798556166) (lf 1585320401323098144) (lf 1335402) (lf 88859811084653856798556166)) (node (lf 132503030849681) (lf 16443662549) (lf 1597536) (lf 132503030849681))) (node (node (lf 6493974569610265067656) (lf 12953542829) (lf 3277139) (lf 6493974569610265067656)) (node (lf 10478164982626875817996) (lf 7584096333) (lf 133051108442136) (lf 10478164982626875817996)) (node (lf 11879653543) (lf 1612345298024710182) (lf 11677810734) (lf 11879653543)) (node (lf 133603213631667) (lf 876603) (lf 868430) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 101717107957911) (lf 3326235) (lf 16107044965)) (node (lf 46731190542357) (lf 12953526433) (lf 3457393) (lf 46731190542357)) (node (lf 53328528744465) (lf 1540279456911474758) (lf 12885426206) (lf 53328528744465)) (node (lf 1941677) (lf 9150634525732254580904) (lf 13087752250) (lf 1941677))) (node (node (lf 92919001391241) (lf 66524816023577) (lf 3506479) (lf 92919001391241)) (node (lf 100065692762246) (lf 1630279) (lf 83572547584016) (lf 100065692762246)) (node (lf 10773348927599370633250) (lf 1728667) (lf 12482723875) (lf 10773348927599370633250)) (node (lf 62126769446959) (lf 7852679251) (lf 12885729344) (lf 62126769446959))) (node (node (lf 17043571204103) (lf 7084382990303170461848) (lf 3547567) (lf 17043571204103)) (node (lf 17044376608787) (lf 112163810721930) (lf 131951059927056) (lf 17044376608787)) (node (lf 100616656707719) (lf 1876069) (lf 16644333688) (lf 100616656707719)) (node (lf 132504104607913) (lf 2039929) (lf 15436636262) (lf 132504104607913))) (node (node (lf 792721505079378056) (lf 1532077) (lf 3473751) (lf 792721505079378056)) (node (lf 1288047087694561294) (lf 1728595) (lf 95667980976156) (lf 1288047087694561294)) (node (lf 12416589993) (lf 127558852591782) (lf 102266795671606) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 16376496348) (lf 786518) (lf 8929061900174174208146)))) (node (node (node (lf 1105927) (lf 101167352135830) (lf 3440927) (lf 15435907174)) (node (lf 1237015) (lf 680003) (lf 3309941) (lf 1237015)) (node (lf 106113677893785) (lf 1777753) (lf 704542) (lf 106113677893785)) (node (lf 1360113478899417102) (lf 16175177901) (lf 12483076154) (lf 1360113478899417102))) (node (node (lf 2885902347) (lf 106115288719529) (lf 3326259) (lf 2885902347)) (node (lf 119307280507029) (lf 127007083520135) (lf 95667175669776) (lf 119307280507029)) (node (lf 1482921) (lf 53332555767837) (lf 1597603) (lf 1482921)) (node (lf 62126769446929) (lf 134706483716275) (lf 131954281152576) (lf 62126769446929))) (node (node (lf 25840603750411) (lf 3959775259) (lf 3260741) (lf 25840603750411)) (node (lf 10537361555) (lf 1062970472097464460) (lf 10200793112) (lf 10537361555)) (node (lf 127005875364007) (lf 1908965) (lf 11677491246) (lf 127005875364007)) (node (lf 1466419) (lf 1693419987324829752) (lf 16107724912) (lf 1466419))) (node (node (lf 3422724115) (lf 12953428125) (lf 3293533) (lf 3422724115)) (node (lf 53328528793629) (lf 16309199059) (lf 13087506460) (lf 53328528793629)) (node (lf 15637749897) (lf 66528037642313) (lf 12214452278) (lf 15637749897)) (node (lf 7852171285) (lf 3285391) (lf 16107044950) (lf 7852171285))))) (node (node (node (node (lf 9518817198302440800262) (lf 1515701) (lf 3482023) (lf 868448)) (node (lf 5570453523) (lf 864793395117523100) (lf 3514795) (lf 5570453523)) (node (lf 53328528793617) (lf 7852499029) (lf 10469851164) (lf 53328528793617)) (node (lf 102816082649227) (lf 136904835915977) (lf 126456051843126) (lf 102816082649227))) (node (node (lf 11208302727) (lf 66524279136309) (lf 3195173) (lf 16241279082)) (node (lf 47830836371475) (lf 1859779) (lf 3449251) (lf 47830836371475)) (node (lf 352291) (lf 66526426882073) (lf 16107044894) (lf 352291)) (node (lf 96768768688270) (lf 7584161841) (lf 133053390143546) (lf 96768768688270))) (node (node (lf 13624270987) (lf 106115288703129) (lf 3391803) (lf 13624270987)) (node (lf 119307817394313) (lf 7047028745) (lf 13087408144) (lf 119307817394313)) (node (lf 1368103) (lf 14832738461) (lf 1335392) (lf 1368103)) (node (lf 132503030849705) (lf 2007157) (lf 704579) (lf 132503030849705))) (node (node (lf 96216999387275) (lf 102816351084699) (lf 3490127) (lf 96216999387275)) (node (lf 12550627467) (lf 7584096335) (lf 10201251864) (lf 12550627467)) (node (lf 8486322021408760414342) (lf 1612345848116297798) (lf 11677769774) (lf 8486322021408760414342)) (node (lf 133602945179827) (lf 136904768684216) (lf 827470) (lf 133602945179827)))) (node (node (node (lf 1597575) (lf 1396146674501828630) (lf 3490073) (lf 15436914790)) (node (lf 14161207443) (lf 175926222913568) (lf 3211625) (lf 14161207443)) (node (lf 53328528777233) (lf 14832836821) (lf 11677319198) (lf 53328528777233)) (node (lf 1417387) (lf 136905372803241) (lf 136351656640566) (lf 1417387))) (node (node (lf 11208417415) (lf 66524279136281) (lf 3309863) (lf 136355683172466)) (node (lf 100615582834835) (lf 1876169) (lf 3219847) (lf 100615582834835)) (node (lf 1466531) (lf 136903761928345) (lf 11678277678) (lf 1466531)) (node (lf 35737416622125) (lf 16175169712) (lf 12885540928) (lf 35737416622125))) (node (node (lf 112710479126669) (lf 136902151184553) (lf 3473729) (lf 112710479126669)) (node (lf 7969822190145161576584) (lf 14564270217) (lf 15369109520) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 1859683) (lf 16107044899) (lf 100617059377319)) (node (lf 106114751766673) (lf 16443662517) (lf 1876035) (lf 106114751766673))) (node (node (lf 720655664502898824) (lf 12953542813) (lf 3342675) (lf 720655664502898824)) (node (lf 8117288054694580748428) (lf 6510190609) (lf 136349643374616) (lf 8117288054694580748428)) (node (lf 12416524455) (lf 128108608643239) (lf 131953073193006) (lf 12416524455)) (node (lf 133603213598867) (lf 2007277) (lf 16107044942) (lf 133603213598867)))) (node (node (node (lf 1335443) (lf 101717107859607) (lf 3391773) (lf 16108003440)) (node (lf 86321931657363) (lf 106115221553312) (lf 3482023) (lf 86321931657363)) (node (lf 53330676293657) (lf 1540279456911474710) (lf 548894) (lf 53330676293657)) (node (lf 1433647) (lf 9150666052578913616040) (lf 12482887738) (lf 1433647))) (node (node (lf 110511187435657) (lf 106115288719541) (lf 3522863) (lf 110511187435657)) (node (lf 1253401) (lf 56630687948871) (lf 85771570872336) (lf 1253401)) (node (lf 1384611) (lf 1663131) (lf 12483584058) (lf 1384611)) (node (lf 62125695688721) (lf 7852679219) (lf 15369502784) (lf 62125695688721))) (node (node (lf 25840603766799) (lf 9150449853405299277976) (lf 3178821) (lf 25840603766799)) (node (lf 17044376608779) (lf 761933) (lf 133050571571216) (lf 17044376608779)) (node (lf 127005875314855) (lf 860261) (lf 100067235512366) (lf 127005875314855)) (node (lf 132503030800529) (lf 1693419988130267224) (lf 868419) (lf 132503030800529))) (node (node (lf 792721505079361672) (lf 1532061) (lf 3490135) (lf 792721505079361672)) (node (lf 1318945) (lf 63227757764691) (lf 100066027552796) (lf 1318945)) (node (lf 11879653513) (lf 127008761233574) (lf 105565330604086) (lf 11879653513)) (node (lf 1482805) (lf 3162371) (lf 827478) (lf 1482805)))) (node (node (node (lf 4764803079) (lf 101167352037526) (lf 3473695) (lf 131956831289446)) (node (lf 17044108140563) (lf 811075) (lf 3342709) (lf 17044108140563)) (node (lf 106113677861009) (lf 53332287348821) (lf 786462) (lf 106113677861009)) (node (lf 1360113478899384334) (lf 132507057627309) (lf 15369453626) (lf 1360113478899384334))) (node (node (lf 9597722763) (lf 106115288719513) (lf 3359031) (lf 9597722763)) (node (lf 88520954929289) (lf 109964519030918) (lf 100065222246416) (lf 88520954929289)) (node (lf 1876137) (lf 53332555702301) (lf 639011) (lf 1876137)) (node (lf 97318524526737) (lf 134156727894226) (lf 133053792796736) (lf 97318524526737))) (node (node (lf 43432789794827) (lf 1414162721943142426) (lf 3293509) (lf 43432789794827)) (node (lf 102814874558603) (lf 5302181903) (lf 95667712540696) (lf 102814874558603)) (node (lf 127005338427527) (lf 1941733) (lf 13087653934) (lf 127005338427527)) (node (lf 63225878470707) (lf 136905641238745) (lf 16241942642) (lf 63225878470707))) (node (node (lf 1812127763) (lf 1581229) (lf 3318163) (lf 1812127763)) (node (lf 18144022437905) (lf 16309182611) (lf 10469621788) (lf 18144022437905)) (node (lf 8560118009301034123400) (lf 108807456308923179341512744) (lf 12214517814) (lf 8560118009301034123400)) (node (lf 12416622771) (lf 3293443) (lf 16241279062) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 2007221) (lf 3514795) (lf 16107044960)) (node (lf 12013707411) (lf 1581121) (lf 3539297) (lf 12013707411)) (node (lf 53330676293663) (lf 7852433429) (lf 131951865233436) (lf 53330676293663)) (node (lf 783720904639398026) (lf 136904835915945) (lf 12214681654) (lf 783720904639398026))) (node (node (lf 10134610055) (lf 35737953558553) (lf 3260709) (lf 16643981418)) (node (lf 30238650327047) (lf 11953940565911115726914) (lf 3506553) (lf 30238650327047)) (node (lf 417827) (lf 66526963769429) (lf 16241279006) (lf 417827)) (node (lf 96768768655502) (lf 1657386792527921200) (lf 136351925076026) (lf 96768768655502))) (node (node (lf 13624500363) (lf 136902151184565) (lf 3350935) (lf 13624500363)) (node (lf 119309428072601) (lf 14564270279) (lf 9664315408) (lf 119309428072601)) (node (lf 30239724216359) (lf 1810589) (lf 1876003) (lf 30239724216359)) (node (lf 106114751783057) (lf 13724904574675183108148) (lf 1597526) (lf 106114751783057))) (node (node (lf 96216999387271) (lf 102816283967642) (lf 3539279) (lf 96216999387271)) (node (lf 1286173) (lf 6510206993) (lf 10201333784) (lf 1286173)) (node (lf 1384489) (lf 1612345848116297766) (lf 15369355310) (lf 1384489)) (node (lf 133603213615283) (lf 942187) (lf 1876046) (lf 133603213615283)))) (node (node (node (lf 1204363) (lf 1396146674501730326) (lf 3522841) (lf 868453)) (node (lf 14161436819) (lf 1441187618644951072) (lf 3309929) (lf 14161436819)) (node (lf 53330676293661) (lf 16443449557) (lf 12214255646) (lf 53330676293661)) (node (lf 1450157) (lf 132506789159081) (lf 105565599039546) (lf 1450157))) (node (node (lf 13355901063) (lf 66524816023605) (lf 3359023) (lf 13355901063)) (node (lf 100615582834823) (lf 1876181) (lf 3416479) (lf 100615582834823)) (node (lf 1859747) (lf 119311240331416) (lf 12214255651) (lf 1859747)) (node (lf 35737416622121) (lf 16175136944) (lf 12885606464) (lf 35737416622121))) (node (node (lf 918828892453707914) (lf 136902151184537) (lf 3506497) (lf 918828892453707914)) (node (lf 7969822190145161560200) (lf 15638012041) (lf 126453501706256) (lf 7969822190145161560200)) (node (lf 96218610196615) (lf 1035953273856082082) (lf 16107462768) (lf 96218610196615)) (node (lf 132503030833297) (lf 16712114389) (lf 1876163) (lf 132503030833297))) (node (node (lf 792713258540826760) (lf 1581243) (lf 3359063) (lf 792713258540826760)) (node (lf 1288047087694594070) (lf 6510157841) (lf 10469228572) (lf 1288047087694594070)) (node (lf 11342766217) (lf 127558852821190) (lf 133052584837166) (lf 11342766217)) (node (lf 6863008549520194945170) (lf 2007261) (lf 16241279054) (lf 6863008549520194945170)))) (node (node (node (lf 1597587) (lf 100617327796375) (lf 3359007) (lf 16242221170)) (node (lf 99516339658901) (lf 581699) (lf 3539313) (lf 99516339658901)) (node (lf 53330676293649) (lf 1540279456911376406) (lf 1597470) (lf 53330676293649)) (node (lf 26941189316623) (lf 1941613) (lf 12482953274) (lf 26941189316623))) (node (node (lf 2885787659) (lf 101717107974297) (lf 3277107) (lf 2885787659)) (node (lf 84628054252200188107210772) (lf 47834057990151) (lf 9663922192) (lf 84628054252200188107210772)) (node (lf 1417379) (lf 120960373571738) (lf 12885426211) (lf 1417379)) (node (lf 62126769446957) (lf 7718199347) (lf 126456722931776) (lf 62126769446957))) (node (node (lf 43432789811215) (lf 1531963) (lf 3195205) (lf 43432789811215)) (node (lf 32437673631771) (lf 15906480331) (lf 136349106503696) (lf 32437673631771)) (node (lf 127004935774343) (lf 958565) (lf 102266258800686) (lf 127004935774343)) (node (lf 132504104607889) (lf 1693419988130267192) (lf 1597546) (lf 132504104607889))) (node (node (lf 1204243) (lf 12953493661) (lf 3539287) (lf 1204243)) (node (lf 18144022470681) (lf 63227757748243) (lf 102265050841116) (lf 18144022470681)) (node (lf 15637815465) (lf 1908841) (lf 12214362166) (lf 15637815465)) (node (lf 7852171315) (lf 3187075) (lf 1876054) (lf 7852171315)))) (node (node (node (lf 2617368583) (lf 100617260679318) (lf 3490079) (lf 133056342933606)) (node (lf 30238650343447) (lf 1630403) (lf 3252619) (lf 30238650343447)) (node (lf 105563922071704) (lf 53332287348809) (lf 1875998) (lf 105563922071704)) (node (lf 1360112928808026126) (lf 15906480301) (lf 126456320278586) (lf 1360112928808026126))) (node (node (lf 11476770955) (lf 101717107875993) (lf 3424567) (lf 11476770955)) (node (lf 101715631349911) (lf 598087) (lf 102264245534736) (lf 101715631349911)) (node (lf 1876141) (lf 1567303803253391388) (lf 1335374) (lf 1876141)) (node (lf 132503030849709) (lf 134156727894194) (lf 136352327729216) (lf 132503030849709))) (node (node (lf 25840603750407) (lf 12550824107) (lf 3342661) (lf 25840603750407)) (node (lf 10537361547) (lf 1504245711217672206) (lf 100065759117336) (lf 10537361547)) (node (lf 127005875298439) (lf 2007269) (lf 11677581358) (lf 127005875298439)) (node (lf 63225610002451) (lf 136905574121688) (lf 16644595832) (lf 63225610002451))) (node (node (lf 5570224147) (lf 1581213) (lf 3375457) (lf 5570224147)) (node (lf 35736342749209) (lf 1744981) (lf 10469687324) (lf 35736342749209)) (node (lf 1400875) (lf 136905372803303) (lf 12214599734) (lf 1400875)) (node (lf 1482931) (lf 3326211) (lf 16643981398) (lf 1482931))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 3547567) (lf 16241279072)) (node (lf 10403111059) (lf 35737953509409) (lf 3457383) (lf 10403111059)) (node (lf 35736342732825) (lf 14564368595) (lf 133051376877596) (lf 35736342732825)) (node (lf 837764100167843978) (lf 128108608430249) (lf 131953610063926) (lf 837764100167843978))) (node (node (lf 11208351879) (lf 66524816023607) (lf 3309861) (lf 133057014022256)) (node (lf 47830836371463) (lf 1745091) (lf 3539321) (lf 47830836371463)) (node (lf 1368227) (lf 66526963769369) (lf 16643981342) (lf 1368227)) (node (lf 96218677297294) (lf 16175169768) (lf 12885450816) (lf 96218677297294))) (node (node (lf 86321394720907) (lf 136901614280857) (lf 3375425) (lf 86321394720907)) (node (lf 6789122479188201341064) (lf 15638012103) (lf 9664380944) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 14832738461) (lf 868387) (lf 56628540203047)) (node (lf 132504104607919) (lf 16712114419) (lf 786499) (lf 132504104607919))) (node (node (lf 95667109314694) (lf 12953542837) (lf 3162451) (lf 95667109314694)) (node (lf 51129237069845) (lf 7583948817) (lf 10201415704) (lf 51129237069845)) (node (lf 7046897705) (lf 1612345848116068390) (lf 126455514972206) (lf 7046897705)) (node (lf 102816619585683) (lf 942139) (lf 15435874382) (lf 102816619585683)))) (node (node (node (lf 1335435) (lf 1396146124410372118) (lf 3244315) (lf 1876074)) (node (lf 29139004497941) (lf 12953526449) (lf 3285391) (lf 29139004497941)) (node (lf 35736342700049) (lf 14564368533) (lf 12482723870) (lf 35736342700049)) (node (lf 1417357) (lf 136904835670185) (lf 12482797626) (lf 1417357))) (node (node (lf 13356032135) (lf 66524816023593) (lf 3457327) (lf 13356032135)) (node (lf 83573018345606) (lf 1026937276964864194) (lf 3383707) (lf 83573018345606)) (node (lf 434217) (lf 1810643) (lf 12215148598) (lf 434217)) (node (lf 35737416622097) (lf 1990771) (lf 12885688384) (lf 35737416622097))) (node (node (lf 1171471) (lf 136901614182553) (lf 3522881) (lf 1171471)) (node (lf 1269787) (lf 1663051) (lf 9664544784) (lf 1269787)) (node (lf 127005338443943) (lf 1089996469384528034) (lf 16241680498) (lf 127005338443943)) (node (lf 106114751733905) (lf 16712114357) (lf 15435874371) (lf 106114751733905))) (node (node (lf 792721505079378060) (lf 1532085) (lf 3424599) (lf 792721505079378060)) (node (lf 1288047087694594062) (lf 7584096273) (lf 10940022812) (lf 1288047087694594062)) (node (lf 15637749927) (lf 127558852821158) (lf 136351119769646) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 1941725) (lf 16643981390) (lf 8929043885775664726162)))) (node (node (node (lf 873787397950750854) (lf 101167352135846) (lf 3408159) (lf 16644874360)) (node (lf 954862087519248530) (lf 614467) (lf 3277173) (lf 954862087519248530)) (node (lf 88521223381137) (lf 1540278906820018198) (lf 639006) (lf 88521223381137)) (node (lf 1360113478899417126) (lf 16175177933) (lf 12483035194) (lf 1360113478899417126))) (node (node (lf 1812062219) (lf 136901614297269) (lf 3309875) (lf 1812062219)) (node (lf 84628054252200188107210760) (lf 98531217785703672605851654) (lf 10939924496) (lf 84628054252200188107210760)) (node (lf 1417385) (lf 1810525) (lf 12886237248) (lf 1417385)) (node (lf 62126769446953) (lf 134706483716307) (lf 12885770304) (lf 62126769446953))) (node (node (lf 43433863553039) (lf 3959840795) (lf 3227973) (lf 43433863553039)) (node (lf 10404224881745549475850) (lf 15906480269) (lf 85772107743256) (lf 10404224881745549475850)) (node (lf 100617059360903) (lf 1876195) (lf 105564793733166) (lf 100617059360903)) (node (lf 8855301943827497320616) (lf 1693419988130136120) (lf 16107044931) (lf 8855301943827497320616))) (node (node (lf 1812111379) (lf 1581237) (lf 3244381) (lf 1812111379)) (node (lf 35736342749213) (lf 12470512450370236071954) (lf 105563585773596) (lf 35736342749213)) (node (lf 15637881001) (lf 66528037642343) (lf 13087719478) (lf 15637881001)) (node (lf 7852204085) (lf 3227907) (lf 868438) (lf 7852204085)))) (node (node (node (lf 4764852231) (lf 1515577) (lf 3522847) (lf 136354877866086)) (node (lf 47830836387863) (lf 1663171) (lf 3375481) (lf 47830836387863)) (node (lf 105563922071696) (lf 66526963769431) (lf 15435874334) (lf 105563922071696)) (node (lf 97318524510375) (lf 1080994217999302828) (lf 12483117114) (lf 97318524510375))) (node (node (lf 10403045515) (lf 136901614297257) (lf 3506487) (lf 10403045515)) (node (lf 119307817394327) (lf 7047028807) (lf 105562780467216) (lf 119307817394327)) (node (lf 1876149) (lf 1810645) (lf 704547) (lf 1876149)) (node (lf 106114751783081) (lf 134156727763122) (lf 639043) (lf 106114751783081))) (node (node (lf 43432789794823) (lf 12550824091) (lf 3162439) (lf 43432789794823)) (node (lf 12550643867) (lf 6510207053) (lf 102264782405656) (lf 12550643867)) (node (lf 6715398561535624495238) (lf 1892455) (lf 11677646894) (lf 6715398561535624495238)) (node (lf 92487031319405306755432466) (lf 136905574121656) (lf 704590) (lf 92487031319405306755432466))) (node (node (lf 3422773267) (lf 1482909) (lf 3440993) (lf 3422773267)) (node (lf 53328528793625) (lf 5973385299) (lf 10469769244) (lf 53328528793625)) (node (lf 102816082665643) (lf 132506789404873) (lf 12214640694) (lf 102816082665643)) (node (lf 12148170901) (lf 3350935) (lf 1876064) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ce0d981b90aad 0x6cc25c81b1097d 0x105625784148367 0x18be076862d888e) (w 0xdde30083770c11 0x113a318c4af088d 0x1014226444f880e 0x1282319c41d051a)) (q (w 0x18de22486358946 0x11fa31cc4af0859 0x127a250c4a10946 0x128c224463b895e) (w 0x121e20184868c7b 0x10ea216c6310859 0x101425246318c76 0x107e203841e894b))) (q (q (w 0x106a31dc1b10519 0x132231fc42f0926 0x5a320c1050202 0x3c2321c12b03d6) (w 0xefa322c0ff013a 0x18b40784647878e 0x502325c28b0c93 0x9cc2c6464d8486)) (q (w 0x150400b464f84fa 0x120c24046518b8a 0x1182329c44d0903 0x120c23144618926) (w 0x1006200843c88c7 0x124e06c80dd002d 0x165a221c4ad0885 0x14cc249465584e6)))) (q (q (q (w 0x5a249c0df0b22 0x5a29bc5a90a6e 0x5a2a1c5430b92 0x1932299c5910a66) (w 0x100c21745918492 0x10ee257843a885f 0xf5a326c6310419 0x18dc1eb44a5894a)) (q (w 0x196621d84468caf 0x10741068405087d 0xd6c1ae83f08cb7 0x11be251846e8cbb) (w 0x198618a865f8832 0x1062236c4af08d9 0x21c05844af8802 0x15dc29780168cc7))) (q (q (w 0x101e20384328a5f 0x17f2219c4a508e5 0x12962d6857b044e 0xaba332c1590439) (w 0xc7c2c546678682 0x1072334c57d0af6 0x89c3044405880a 0x10d220ec57d0b5e)) (q (w 0xfe621281df07f2 0x10962fa85410281 0x10a221ac4530549 0xf821ffc13107fe) (w 0xd741de4429878e 0xa2a335c3570a83 0xf1c1de466d8ca6 0x19c61e383dc8cdf))))) (q (q (q (q (w 0xdc2339c3970755 0x3c233ac14f0702 0x14742fa86778cc2 0x19ee0ac83708cf3) (w 0x19f614e82a306e5 0x5a319c63301e1 0x5a33fc52b0ab6 0x25a29ec5c10a7a)) (q (w 0xd0c07541ff83fe 0xd5c1ae83ba8687 0x1a0e0c181a28d03 0x1a160cd863f01e1) (w 0x6920b0c12702c1 0xf7a343c14b037e 0x862344c35906ba 0x1242345c0ab03ce))) (q (q (w 0xc7c2b744038806 0xdd41d644918abe 0x1a2347c3d90d1b 0xa22348c03d0082) (w 0x12a41f94693888e 0x1a5e1ba83d48d2b 0xa2a34cc1a90755 0xa0ccc199085a)) (q (w 0xf621f9c3f507e6 0x13aa1fac20d0c62 0x155a216c225044e 0xf5a318c553044e) (w 0x89c288469b8456 0x16a411385dc8d3b 0xcfe19f86668d3f 0x199e14486590415)))) (q (q (q (w 0x1a860c5818d0345 0xa22351c1c10349 0x119a21ec43d0c7a 0x18f622984678952) (w 0x1342352c3ad0b71 0x6ce0d9856b035e 0xf52268c22b0b79 0x5d41c8464d8c9a)) (q (w 0xf5a1c8c3a70756 0x76413246a78646 0x1aae10182928d53 0xa94001869508a5) (w 0x1a561df85ec88a7 0x872099c133002d 0x7a413246ad83d2 0xd361ab834c8d5f))) (q (q (w 0xd22358c2c50575 0xc841a4466d8cda 0xf740bb83e08d67 0x82c32c828c8d6b) (w 0x154c2ab856f0c62 0xecc1fc81308cb3 0x197c18943f983ea 0x7a41e046b781da)) (q (w 0x82c25780f08d73 0x195e32b82888d77 0x1a3235ec37d0759 0x8c414683d90352) (w 0x1afe06a80ec8d1b 0x1582360c1e90779 0x76410546c385c6 0x3b4257820a8d8b)))))) (q (q (q (q (q (w 0x1b1e171856a895f 0x2a4330c66101d9 0x54c1c0836e8d93 0x1b360e782928d97) (w 0x86a367c0f909e1 0xa92368c151047a 0x1b4e16f845d88ba 0x33c06f86cf01d9)) (q (w 0x11ce24184728d9f 0xa222c8c5910525 0x1b5e24286d5889e 0x582220c4510881) (w 0x1b6610b82190056 0x126236dc0a901d9 0xa941e2845b08f6 0x1b7e17c82ae8dbb))) (q (q (w 0x12e426d81d50b21 0x41408180ff0aae 0x7562b2852b01e6 0xe141b7816b07c5) (w 0x115e22b82a48a57 0xdb41b7802f0575 0x1b861e383f08b23 0xa9222dc45b0549)) (q (w 0x82a31ec2f70c7a 0x1b5c1a446e38152 0x1b9631b82888daf 0x1b9e10c802b042d) (w 0xd32042c08503fd 0x4ac0f841ff825a 0x57e093815e83e3 0xaea1a6c12d069d)))) (q (q (q (w 0x4ac0f742bb853a 0x61e094818683df 0x58a0c2c1290309 0x4ac0f64163824e) (w 0xd3e1ad839e83db 0xe4a168c29f05a1 0xa140d9439386b2 0xe7e14e86b08367)) (q (w 0xf121bdc35306f5 0x4940ef43c586aa 0xbde14c82f683bf 0xada090c1210291) (w 0x2b43684149852a 0xfe61aa83f8856f 0xa1fdc3fb0005 0xfdc00143fd87fa))) (q (q (w 0xfde21081308007 0x4c2210c4230261 0x11541524131884e 0xa9622c82a48847) (w 0x1022209c4ad0825 0x120c20544098946 0x1036228840c8817 0x1082213c4a908bd)) (q (w 0x12ac21144218956 0xe24e80028847 0xa92228c49d08ad 0x11ec23c42a5891e) (w 0xfee23d83fa88ab 0x104222bc47b08b5 0x111421c4411888a 0xff622283fc8873))))) (q (q (q (q (w 0x5a093c127002d 0x4a400b412d825a 0x4ae09580168253 0x5a09ac135002d) (w 0x153c00b44458a12 0x116e2a6801688b3 0x5a22fc4ef002d 0x152400b44798aa2)) (q (w 0x5e25b801688f7 0x502004c0090281 0x4c0a0400f801e 0x50629c81408027) (w 0xd32241c2a303fd 0xa8c096434d86ae 0x5062e68140825b 0x1162222c5150889))) (q (q (w 0x176422d44598bb6 0x117e27c845e88b7 0x11ea23cc5dd08f1 0x130c00b447b8baa) (w 0xfe609283f8802f 0x123e00780090255 0x1276132818b0309 0x10da251c44f0515)) (q (w 0xc241e0443787f6 0x6441a74309877a 0x29c05183fc8953 0x6a414544ab81e2) (w 0xa3431b83d8895b 0xeac1d381a906ea 0x4c004867e896f 0xbc41df44c3801e)))) (q (q (q (w 0xdac10b44ef83b2 0x85c0ae867e86d7 0x195a27cc1e901c6 0x27c35b45098786) (w 0x91412584c28a73 0x18b414445498aca 0x153e05083128a9b 0x11d22a8c027024d)) (q (w 0xf942b445cd8daa 0x18d4223868c8bb3 0x15b2316c419082a 0x87c14445d98bb2) (w 0x12a625483f08c6f 0x130a358c27d0aad 0x43433644c38aca 0x1ba60b3837a8da3))) (q (q (w 0x414358c6b109e1 0x75428546eb81f2 0x44c08486b083ab 0xf640fb83c48d63) (w 0xf2c1de41f787a6 0xc5403e82f68ddb 0x1ba41eb407d8622 0x108c24586e987a6)) (q (w 0x114423b833c8ddf 0x11de329834888a3 0xc4a329c42b0241 0xb1c1b746f18762) (w 0xccc24e42c786e6 0x26420f80ec8667 0x5741eb86ad094e 0x38427c867f043e))))))) (q (q (q (q (q (q (w 0xf0c1998335019e 0x142c0f486eb077e 0x9b40d4865889f3 0xccc0ec86eb0756) (w 0xcce28582d105aa 0x1bbc1e1825f077d 0xd2417082df0602 0x3e431a847d0d6e)) (q (w 0x1b3c2788419082a 0xccc19a80cf01be 0x158c27c85530152 0xfa42aa835f0ab2) (w 0x12442ec850b0ad2 0xcce1d0856f0abe 0x155c31880a90ccd 0x9c4136855303aa))) (q (q (w 0x11413281d903d2 0x155419980e3066a 0x1764285856907d2 0x756363856f0abe) (w 0x155c31881050b99 0xc4c1d0c26d0667 0x8f405744f98152 0x140a986ad042e)) (q (w 0x9c413781850986 0x154a0c2c1e904ca 0xcc4285818509f2 0x15bc0ea82f105f6) (w 0x15542ec84910abe 0xb420c2c56907d2 0xfb41df4045808a 0x17c1fd865283ab)))) (q (q (q (w 0x83c06980d10452 0x2a436d820b01e2 0x7540ec81e90aa6 0xd24242841f0882) (w 0x14a42ac850b01f2 0xd7c248855f0ade 0xcdc1f485550bb2 0x15a40c2834509e2)) (q (w 0x15a20c2c185065e 0x1ae2278c55507d2 0x614278855b03fe 0xe8418a44f98bb2) (w 0x142c27c85530152 0xacc248856f09e2 0xe862af81850ace 0x130c1c8838d074d))) (q (q (w 0xef4138826f07d6 0xccc363856503d2 0x7fc1f4855504da 0x15bc2ad850b0ad2) (w 0xe8417883110bb2 0x6142b382b30922 0x7941de41858abe 0x7a410b43338796)) (q (w 0xe8613884c28723 0x1582022c04504c9 0xbc0af4185830a 0x12461cb83f0805f) (w 0xbe1b7802f06d9 0x1642278c389055d 0xaba27cc36d058a 0x1b1a294c32b0652))))) (q (q (q (q (w 0x19241444563872e 0x16460f3821c8adf 0x93c26d80a10aa5 0xdf43634631847e) (w 0xbe295802e8ca7 0x1b82295c2fb0781 0xb4419a4659867e 0x82c31883a085a3)) (q (w 0x7640fd81e90aa6 0xe7426141fb843e 0xcfc15786e104de 0x142a1d0c5650ab6) (w 0xe8419584db013e 0xbc418383130c62 0x110423681fb077e 0xf1c18c848508fa))) (q (q (w 0x91c26143a18abe 0xeb426d839903a6 0x15ac25c86b1074e 0xe841a482e305ca) (w 0x194c1ef83e90aaa 0x17641e383190ac2 0xc4a1d0c569030a 0x10ec236820b09de)) (q (w 0x154c0898289088e 0x93c318823f09b6 0x80c2a484c30aae 0x64432983df043e) (w 0x15841d083370dc2 0x17642af83c70632 0x158c37043a1830a 0xf7c164833f055e)))) (q (q (q (w 0x11041f4855503f6 0xbc4183831108ea 0x7fc15983bb077a 0x15a42af83a10ace) (w 0x15942ad8319078e 0x7ee2b081850bb2 0xcfc15783970dc1 0x7fc1dd83a185f2)) (q (w 0x1b0c2b5837d0712 0xf1c1ee85650ab6 0x6160c285d903f6 0x5861c5837d02c1) (w 0x153a0fdc3cd055d 0x90401741ff8642 0x34c255402f87c6 0x12841a444ab81de))) (q (q (w 0x12e605480f08943 0xc52261c1910755 0xdf401744db8562 0x126622b8498805f) (w 0xe14277c24f07c5 0xf641d1828c8a17 0x15721d1c635088e 0x27435d4185830a)) (q (w 0xfc41ed83a68a93 0xd2c1b2454f872e 0xac04581268697 0x154e172857886cb) (w 0x12ea2aac2e30b0d 0x8c42c5455b85ca 0x6ac0d683f68abb 0x6ac0d6813087ef)))))) (q (q (q (q (q (w 0x4c007852e8ac3 0xeea2b1c0090b02 0x6922b2c30d060e 0x27c33b456780ca) (w 0x7de24c81f68ad3 0xa4a24cc5810ac5 0x58a2b1c1cf0492 0x190c295416382de)) (q (w 0x682295c5770a5e 0x50c0cd456b829e 0xdd40a183f48bb3 0xeaa1fac36d06e6) (w 0x2240954631837a 0xeec10081ec8ca7 0x56410d42018782 0x4a409381a68cef))) (q (q (w 0xdcc0b7815e8cff 0x5f4354415f86da 0x1a2430b46a9841e 0x9c01483728d63) (w 0x1b1e17185aa8d87 0x15e02b80610969 0x15c28b80530989 0x1b3e17185ae80af)) (q (w 0x15a2375c2e30b71 0x2a418946ef8566 0x144408184be8de7 0xb8c2f846f58b5e) (w 0x148c06a85048def 0x2a435d46f98b42 0x148c17185168df7 0xb8c0d885aa8dfb)))) (q (q (q (w 0x18428846ff874a 0x2422c47018b56 0x14ca381c615001e 0x1c162cd800f0012) (w 0x2409481270341 0x184a383c141001e 0xfc2a8461385c6 0x12f201fc1a30342)) (q (w 0x4c382455185ca 0x1c1e00987068e0b 0x1474004800f0889 0x14da384c51d0026) (w 0x60c004870b8026 0x1c2a386c5b302fe 0x1c2e2d98009001e 0x1c3e0ab80ad0439))) (q (q (w 0x992250c4a107ad 0xb1c15d47118316 0x16d415985ac8e27 0x5c40b581a08e2b) (w 0x1c6615883728e2f 0x164a38dc19107e1 0x12f42cb871d85ca 0x18c61cc86308e3f)) (q (w 0x1c862d082ef0979 0x1882363c6c70b71 0xb9426742ef85de 0x1c9617284d48e47) (w 0x131a393c2b30af1 0x1cae2ef872985ca 0x692396c14d0acd 0x194c397c0250056))))) (q (q (q (q (w 0x1cc610d82170ca7 0x61e0d28041030d 0x5c40b581370e2e 0x7340e987088e67) (w 0x1cde1be83a88e6b 0x12d239cc1710759 0x1cf628b873b85ca 0xeb239fc3e50a41)) (q (w 0x1cfc29247418716 0xe2c39c83de8e7f 0x1ce41e3873e8e73 0x1d0e0e183ac8e73) (w 0x1ce613787390e11 0x143c3a2c3e90a41 0x69239cc7390e8f 0x137a3a4c36f02ea))) (q (q (w 0x1ac23a5c5a50646 0x13923a6c5ff063e 0x18223a7c31f0646 0x13ae3a784eb0642) (w 0x1d3e2f8832709c5 0x17f23a8c1bd0759 0x139a275c4eb0e9e 0x181a3a7c6030642)) (q (w 0x6823a9c4e90642 0xb8c29147558082 0x85c04481f08eaf 0x1d540d247598436) (w 0xbbe17784ce8eab 0xab41ac832d07b9 0x146a156c2ab06ba 0x190632084b5022a)))) (q (q (q (w 0xd921a6c2a30699 0x190437a43658542 0x158e08d85628c83 0xe82247c013091d) (w 0x50424743a18542 0x166e2cd8704891f 0xd9a37ac1c90759 0xd6c1d443678566)) (q (w 0x9410d470586b2 0xdbc16383928eb7 0xe4e17285ee858f 0x11e23aec0130cfd) (w 0x185c004800f0026 0x1c4e38983728ebf 0x1c1a026c2d70099 0x14ca3b0c26904ce))) (q (q (w 0xb9c2f64763802a 0x4b2173c62709a6 0xd5c004800f0026 0x1d9e0f0848e8ecb) (w 0x3c3b4c013024d 0x52c3b0476b8282 0x34c06883fc8edb 0x1dc623983168edf)) (q (w 0x72e0e581cf0ecd 0x7a41c8802b0431 0x5443b382188ee7 0x9c3ad402b8056) (w 0x10c01d82d88eb7 0xb660ab81a68087 0x1c4a3bac159042d 0xe041d6477782a6)))))))) (q (q (q (q (q (q (q (w 0xfe070803e8ef3 0xf7a3bdc2b30a2d 0x9143b2477d8496 0x1d92122c3df0efa) (w 0x11ea11bc237047e 0x183c009800f0012 0x8f40a5821a8efb 0x4c00481288eff)) (q (w 0x3c004853c8f03 0x5023c1c5e50026 0x19cc15747858986 0x1e161e783cd0f0a) (w 0x1e1e2cd83e90ef9 0xf7a3c4c3e70b35 0xf942cf478b878e 0x138a3c6c3e70b3f))) (q (q (w 0x150a3c7c0a9013a 0x1e4600780130012 0x1e4e08581090961 0x1e3c26e809f0af5) (w 0x3ec07f84c88f1f 0x1e56007801681f7 0x1c0a3c8c5ff0f21 0x51c30f47978026)) (q (w 0x18416e47998b16 0x8323cec2b30f37 0xa1c106479f8152 0x107c220819b0972) (w 0x1843ce8465080e 0xa2a143c1470152 0x18434244658362 0x146c05485f08d0b)))) (q (q (q (w 0x10e621c849a8f3b 0xd661ae835907b9 0x1bc035817303ad 0x91c127878280d7) (w 0x5ce0f483be80df 0x86a0ebc14d0349 0x177a1eec15d015a 0x18c341449b8dee)) (q (w 0x1bde36187128d07 0x10923d0c37d07bd 0x17e23d1c1c3037a 0x13c0d247a585c6) (w 0x1ea61bf83ac8f4f 0xfa42fb47ab855e 0xfbc1d547ad8b2a 0xc96192845c8f5f))) (q (q (w 0xefa0b1c02702c5 0x105407747b1865e 0x105412b80ec8f67 0x120a3dbc4470f6b) (w 0x14a41f147ab8f56 0x1ee612783970716 0xf1c1f083410a51 0x1ef61c2878a8f77)) (q (w 0x8223dfc6350d2d 0xf120a2c229028a 0x6a40cd4209892e 0x1f0e1c282448f83) (w 0x14623e2c08d03d9 0xbec0f647c78f1e 0xe6c27847c98776 0x86a1cdc3ab075a))))) (q (q (q (q (w 0x111c04c86390bb2 0x194a278c28b0c96 0x56433b82170eaa 0x194e3aa87308bb3) (w 0x19de11a823d0849 0x1b82398c1e30dd9 0x19b41d28337072a 0x10a43c5831906ea)) (q (w 0xe0c19583e28f97 0xc6421447cd8482 0x7f410182168f9f 0x1f4e11382888fa3) (w 0xe4a336c1af0cd9 0x10dc0ef4393863e 0x1f562a684b8886f 0x55e00581570ca5))) (q (q (w 0x2400781270439 0x1f5e3b381410026 0x14ba1c9c3930691 0x34c1fd47d980c6) (w 0x3c407780a70146 0xc20780d68fb7 0x12e403085ee8007 0x1f760718264881f)) (q (w 0xf601e804100d9 0x5f4078863f0339 0x86413281430132 0xbc40b94041842e) (w 0x1f7e1f286248c7f 0x1f8624c838b0b0d 0xbdc06b841108d5 0x154c25d40818102)))) (q (q (q (w 0xa5414c831681af 0x6540d281848533 0x6560d4804f0286 0x1046092807f086d) (w 0x192a21bc7410365 0x107c36d455380a6 0x1f8e17186208e83 0x6723f2c1c10e59)) (q (w 0xe7a3f3c1430072 0x6bc2a940298052 0x1fa605480d68aa7 0x134a3f5c31f0691) (w 0x1e423f6c5ed05ca 0xe141b847ef870a 0x6560ca84b88fe3 0x1fce11280a10ccd))) (q (q (w 0xf7c18582c90659 0x6ec0d1430b87c2 0xa1c2c347f582fe 0xa1e2f585b90c36) (w 0x1576216855d09b9 0x10b621684d109c1 0x13463c780a109b1 0x27c3fbc06101e1)) (q (w 0x7040a581a48ff3 0x50400787808ff7 0xf3c12383e08f03 0x21404480c8848f) (w 0x1ad421483cd03de 0x123c1238031049e 0x1d92064c359048e 0xf3e1e3866f0d6a)))))) (q (q (q (q (q (w 0x3a3fec1cd0985 0x9bc3c847ff84e2 0x74c247479184e2 0x6bc2514801839a) (w 0x20160e983aa9007 0xa32403c1f50821 0x656227841f032a 0x86411e82350fad)) (q (w 0x202e34086149013 0x1252406c273023d 0xf7c1ba83a50946 0xe960d883c7072a) (w 0x1bcc24ac65f0971 0x1b402783a50b0e 0xd3c1dd82d705e2 0xe141c581750906))) (q (q (w 0xc6406180c507be 0x79413880c9091e 0xd6c08b80f3078e 0x140c1f2850680db) (w 0xb5404683348187 0x97c1f7834f03de 0x116216ac27104de 0x542ea834f87ca)) (q (w 0x324294800b0022 0x1b416a83970732 0x1b61ad8185022e 0x1a041dd82a30a51) (w 0x9c419783410192 0x17b216ac3c70dc2 0xb8c1d2c5e907ca 0xd340af82870d03)))) (q (q (q (w 0xb3c1d38007030a 0xcfc1f8833507b6 0xcac062839f0d12 0x38404682710192) (w 0xb540f78007002a 0x203408b806d04de 0x3143de848280db 0x19bc13783cf0eca)) (q (w 0x1bc1ef408d84e2 0x100c37f82e306ea 0x3160d8828b0896 0xa1e31083e50c4d) (w 0xf7c294838b0281 0xd3c3be42cf87c2 0x93c3ff80130012 0x3141438397059e))) (q (q (w 0xd6c0c2826f07d6 0x234062c271072a 0x1b8216ac06d01e6 0xea21a7c3c70f62) (w 0x1e5a1cac38b03a6 0x1df41f2839f8c2a 0xf3e3408287072a 0xe141b8831909b5)) (q (w 0x50c0a385e70a16 0x33c132817d032e 0x15e43c180a90db6 0x105431c846d05c6) (w 0x65e0d8828b088e 0x136e3c183950bd5 0x9bc138834f079d 0x1b6406806d05aa))))) (q (q (q (q (w 0x1e2c13883850e15 0xf942db42d583ca 0x16d416a834f8b76 0x1bec107821f028e) (w 0x106420080a903b2 0xd3a16ac5730972 0x1c0407982d5011a 0x1fba036c18500da)) (q (w 0xb560f2878b04e2 0x142e30383e50c05 0x87c0a3860105aa 0x1e740ec86fb041e) (w 0x15f425c84190802 0x142a16ac5e100c2 0x1b407982d5011a 0x1ce43ab406d830a))) (q (q (w 0x1b428d851704e2 0x2363dc839480db 0xb5626a82270975 0xbc41da83c30d29) (w 0x11d425386f307ae 0x834105819503b2 0x2a4113831f087a 0x65628b85790bde)) (q (w 0x103e2c5840f0a4d 0x12e22f3c2e30c51 0xb8c291868180c2 0x89c1448447082a) (w 0x5ea2aac5e70aaa 0x1e6401881d30702 0x83c3af821f0286 0x162c0ec81e50416)))) (q (q (q (w 0x6a417c87aa8d2b 0xfac32583bf077a 0x10041f2862b0d2a 0x103c03080a90832) (w 0x17742c585270c4a 0xe5c1cc835b030a 0xeb43408734881f 0x105431a83d906ea)) (q (w 0x89c14484470892 0xa8436f4681863e 0xe341c084830776 0xf942c483ad0d2b) (w 0x1a042c2849903a6 0xe5c207826f07d6 0xd6c0ca85550732 0xcdc23b435b830a))) (q (q (w 0x15540ca440f8512 0x2a434c864a88ef 0x15562c5852700c2 0x1262340c26f0d01) (w 0x1a04138826f100a 0xd6c23b81950aaa 0xdea36fc18501e6 0xec41e281f7025e)) (q (w 0x108c24b848b0dd2 0xacc17182df054a 0x1bcc18a83490602 0x105431a846f08fa) (w 0x12e4170831f0832 0x1c042de85730152 0x16c42d385110b56 0x125e0c280f30dbe))))))) (q (q (q (q (q (q (w 0x107436fc0610fa9 0x146c2d785e10afa 0x1b4139811f092e 0x1f5a036c18501e6) (w 0xf7c05f821b02de 0x9c413783eb07c2 0x11ea24bc2410d12 0xe9237fc45907ca)) (q (w 0xa2c22584030f96 0x9bc12084db0362 0x97c373845a89b7 0x7a4143473581c6) (w 0x148c03087350082 0x85a39ac2410d16 0x240078739824e 0xe543b381410eaf))) (q (q (w 0x9c426d82e30e6a 0x1a24079849704de 0x125e0c282410d16 0x9bc385808d0dd5) (w 0x16a4120868904e2 0x142a24bc4970b56 0x6c427844db83d2 0x1843c8808d0c0a)) (q (w 0x172428d85af0bc2 0x47c34480f3092e 0x614036824104e6 0x142e3dc83a8892f) (w 0x1e5e09686b90dfd 0xcc4071825f0dce 0xf60b4803c8f33 0x1023d5c7830a7a)))) (q (q (q (w 0xf438447b180c2 0x2ec3d587b1088a 0xe443b9821904ca 0xf634580f303d2) (w 0x1c0c3d5c3e50c1d 0x1f7c31547b98fae 0xb8c1d682868f7b 0xa1e17182868fab)) (q (w 0x1ee40b4816f0fa9 0x9bc138868b0436 0x1c4c159860a8f73 0x1d94030874d0cf2) (w 0x1872305c7090ece 0xc5418982b30762 0xdd43de831f07a6 0x6a431a846f02f6))) (q (q (w 0x184078864b0832 0xec61a687770e7e 0x2ec05682150c16 0x9c41d287b90132) (w 0x1cfa05dc0f304de 0xf405d83a50f62 0x3cc138826f0f32 0xd3a05dc68b030a)) (q (w 0x9c41378799007a 0x9cc08f81850176 0xf6036868b092e 0x2ee3cc84db0f61) (w 0x1a2c01e851b0bc2 0xf6036818501e6 0x1c2c32e831f081d 0x9c43c887d70ebe))))) (q (q (q (q (w 0x87c05e823d046a 0x3cc0368497007a 0x123c3c08264807b 0x17c401e872a80db) (w 0x9c421240bd807a 0x17d42e2826f011a 0x17c4207c5df0f4a 0xc9616f8324892f)) (q (w 0x3bc17083490ede 0x111c22684150902 0xcec19c845c89b7 0x1174192834888bb) (w 0x3bc17080a50ede 0x113420a848101e2 0x13f40308289088e 0x15ec2fe84a50a32))) (q (q (w 0x14fc2f885ad0bbe 0x2960c285c30be6 0x292192c2e108b9 0x3cc05e8117092e) (w 0xf424b4679807a 0x840cd4497817a 0x192c22384db0c72 0x17da26dc0610516)) (q (w 0x7a4389c5fb07ca 0x194407180410e57 0x109411e82b70d16 0x6c42fc87fd04de) (w 0x170c07984db0e9b 0x45c27e853f0be6 0x1e660c2851900c2 0x34c01083fd08b9)))) (q (q (q (w 0x3bc0cd82e100f6 0x192c22384150c72 0x1d34010c0610516 0x13f428c80610f32) (w 0x177c2fe80bd022e 0x17cc29f85f10b5a 0x61433c80f30b86 0x202201ec497007a)) (q (w 0x2a42a9407b8ece 0x125e2bc84c5017b 0x2a41f48553099d 0x15f206bc0d70c73) (w 0x1c7c06bc0d70c72 0x19e63d680f30c73 0x146c01e81850e7a 0x19e601e81850cf2))) (q (q (w 0x11741a4831b0da5 0x6ac0d6822107fe 0x111c23e864b0512 0x2a425c82e1082a) (w 0x163c2cc84f500c2 0x15c42c9850f0a62 0x1cf61f485e88e3f 0xacc36487cf0c45)) (q (w 0x188435e86188d93 0x87c28180d50d92 0x192c14481a90362 0xfa41f38415088e) (w 0x2a439e80610972 0xfa42c246bd8e8a 0x1c7e38f86bd0d93 0x1d3608b818501e6)))))) (q (q (q (q (q (w 0x1d342be86bd0b2d 0x19e408b818501e6 0x1b5a35ec03d0f5a 0xfe236bc31f044e) (w 0x11bc1eb86f30106 0x10640d581ad0c6a 0x89c25c86330df6 0x164c2d28061063e)) (q (w 0x89c312474d8152 0xfa420a84470512 0x1d340ca80610972 0x1bec3da86928f33) (w 0x178420e859700c2 0x11723ccc0a90f32 0x8bc11681ab07fe 0x11f4144828b0692))) (q (q (w 0xb840778415088e 0x19a4279806101aa 0x15f42bc85710b16 0x1e642bf852d0aea) (w 0x19e408b87470f5a 0xf40c280f30d7a 0x16341f485b6845f 0x8be01e822f0cf3)) (q (w 0x1af601e871d0979 0x10c420284ab0da5 0xc6c18e80610336 0x584005839a8337) (w 0x66c0d481b10b42 0x1d640a1816f0b36 0xf842148247079a 0x1a240c2831907c6)))) (q (q (q (w 0x16642c785310482 0x12ac192834882c3 0xa2a0cdc4050902 0x50c1b3431b889a) (w 0xdd41be87590b3a 0x9041f18429048e 0xeec1a5859c863b 0x1e2c1d087a106ea)) (q (w 0x168a1a5c689078e 0x86c0a1834b0b3e 0x168418e80bf0656 0x66c244831b0362) (w 0x14c412080f302c2 0x45c27a85990b1e 0x164c0c2850f00c2 0x8bc01e87ad0d7a))) (q (q (w 0xe241c58784863b 0x90434483e307c2 0xd9e02b84f08697 0xf6c38d827f091d) (w 0x2fc10c83ad0716 0xd9c0d481b30696 0x1a24079811f068a 0x47e11781850482)) (q (w 0x14a42f583970cb1 0x17b421487cb0656 0xa2c225840307ce 0xd2e12086890b82) (w 0x9041a5806109e1 0xd9e030873c8697 0x78c19b871b091d 0x86c10c834902de))))) (q (q (q (q (w 0x105418c80bf08fa 0x3bc21483c70f16 0x1a2407986f90c4e 0x1c6c16743898482) (w 0x86419b81e30a9e 0xf1c18c80bf0692 0x90434480f30852 0x2fe20a847d0c46)) (q (w 0xb3e07780d50a05 0xf9c1f48389017e 0x45c1a581b106ce 0xf40c280f3023e) (w 0xc743a2831d045e 0x47e1f48602817f 0xf405f822f8b2e 0x111c12c87b2817f))) (q (q (w 0x1f212cc28b0332 0xff4235845d057a 0x121420f87da857b 0x15841ff845d0692) (w 0x6ac0d68289045a 0x13d40cd844d0516 0x1841708551022e 0x163c2cc8593063e)) (q (w 0x1eb407985a50a62 0x15c0798258863b 0xe6e1f484ce8713 0x2fc18e8389035e) (w 0xaf21c4c03d030a 0x1afc19c80a307ce 0x178c27d831f0da2 0x1642f785bf0a76)))) (q (q (q (w 0x11b412c805d00c2 0x1661458447082a 0x189202ec3e90a05 0xa5403e42bd87d2) (w 0xfdc2b0846708ae 0xd541a983d280fb 0x49406a825a86a7 0xce41a9807d0246)) (q (w 0xb4c2f482e10a06 0x11f41448349045a 0x110c31a846f088e 0xc7c20b8419082a) (w 0xaf41f383e9059e 0xe2408b805906ce 0x1eb40c280f3063a 0xf411780bf007a))) (q (q (w 0xf433c803d0e8e 0x16608284f0807b 0x177a05fc053035e 0x45e0c28105092e) (w 0x12ac20a84470515 0x96e1c982ed08ba 0x96c0c28241017d 0x13ec0d78803090a)) (q (w 0x14ec2f18057098a 0x9cc08b85df0b7e 0xdb202bc105030a 0x1aa08bc2a3053a) (w 0x19641ce82d7072e 0x1ae214832b0a52 0x13c2f285c1074a 0x1ba12dc03d00ae))))))))) (q (q (q (q (q (q (q (q (w 0x1e0a12dc25b04e2 0x170413787fd011a 0x11942f542cf8bca 0x12e420a8447059e) (w 0x15e42ef810504b6 0x177c0ca818500ae 0xc3c0424195820a 0x3a12dc0cb018e)) (q (w 0x5d403942cf84de 0xadc138807a85af 0xc3e2f2807b815a 0xc7607180e10a79) (w 0xe4413281690d21 0x1e0c01883a503d2 0x1a2c29e827104de 0x15c0ca830f063a))) (q (q (w 0x9c43c14057807a 0x65402b823d046a 0x162c05e84d480af 0xe2c30d40bd820a) (w 0x50c0a3817b070a 0x5a4354819c82d3 0x111c14581a90362 0x106c20a8401085e)) (q (w 0x41405484b90832 0x3bc01c800282f7 0x29c0518447082a 0x4140cc864b0516) (w 0x6560d484368073 0x5a02cc06100b1 0x9c41458009035e 0x3bc20a844704de)))) (q (q (q (w 0x18406780e301c2 0x1262187c689020a 0x9940fe831d84e2 0x664325817d0152) (w 0x4c3ca417d820a 0x9bc13881998012 0x184187817d035e 0x192a187c1850d12)) (q (w 0x18418781950fd2 0x3ba0cac105030a 0xc3e08280cf0a9a 0x105425c435380c2) (w 0xa240d784470976 0x87c127835302fa 0x6140308105032a 0xf3a0bec0570e52))) (q (q (w 0x9c43b2866f018a 0x65612f810504de 0xfec22e803501d1 0x189c09883ff03ba) (w 0x2c00c808d0c22 0x25a00cc12302ca 0x198c09980c7054e 0x6410740358272)) (q (w 0x2c04685d705c2 0x2a41108169033a 0xd4005808d0b0e 0x6c40d586470186) (w 0x97c14582890352 0x10bc22381950062 0x106c20a84130802 0x38407784170832))))) (q (q (q (q (w 0xf4067833101c6 0x15c0c28061020a 0x66344817d04e6 0xd6137827100d9) (w 0x2243f0878b03dd 0x21418d80c70362 0x32418c83290336 0x14b42bf8061020a)) (q (w 0x312036c4f30aea 0x161c3f083950f16 0xc40bd806d032e 0x641378271006a) (w 0x184082803d0d12 0x5f41398057030a 0x12e42c080348033 0x4141448447082a))) (q (q (w 0x6410f824f061e 0x103c02b818500c2 0x1f4c05e401982fa 0x1b620a8447020a) (w 0xd6c23b86810aa9 0x12e2042c105030a 0x614030810500da 0x6bc010866c80db)) (q (w 0x15d427984bb0cd2 0x614036857f0a5a 0x1a6423b406d820a 0x66c226835b0516) (w 0x14b42ba84f30cd2 0x41403680850afe 0x9cc02b818500c2 0x41400c80a50032)))) (q (q (q (w 0x6bc18d401984e6 0x8c12d406d802e 0x21605686e70436 0x38c077840500d9) (w 0x142a036c105019e 0x6a40d9838b0022 0x1d9c05f8059002e 0x41403687b104e2)) (q (w 0x1a2c02b818500c2 0x6412080850d12 0x1e5a036c03d04e6 0x226345833101c6) (w 0x116c034804d0729 0x23439a406780ce 0xc40d480670022 0x9c401a805905c6))) (q (q (w 0x1a24042806d0112 0x41401e82410d16 0x641398057030a 0x18dc042808880b3) (w 0x33c0778415088e 0x614030803d020a 0x134c1f284ce80cf 0x1ec40f480bf00d3)) (q (w 0xec2036c105030a 0x26410a860b0062 0x784138806d0f72 0x41404287b103d2) (w 0x66c226406d830a 0x172c280831f0113 0x1d7c14483510a8a 0x8f411a8271006a)))))) (q (q (q (q (q (w 0x164033806d043e 0x6140308105007a 0x16600c827300ae 0xb94263808d0f49) (w 0x1ec40f08271084a 0x1a2c042865101c6 0x17142fa81050482 0x38403d865080cf)) (q (w 0x136a036c5f501c6 0x1ec2010c1050042 0x1b603681050e56 0x131c03687fd0ced) (w 0x840d881af0bf2 0x14fc27e80670bfa 0x6402c85c30be6 0x61401e805704e6))) (q (q (w 0x32c00480b08033 0xf341578033071e 0x8629483e307c2 0xf9c027806b0bd9) (w 0x17042f281050c96 0x1e0c04685eb0362 0x9fc054828100de 0x17942e0857901ae)) (q (w 0x4140c2803d0b26 0x1bfa019c0190f5a 0xa8400880150402 0x18e202bc2a30016) (w 0xe5c1434059820a 0x166c1f3870280cf 0xf3c0338021049e 0xcc40f686470502)))) (q (q (q (w 0x197402b827f01b2 0xb5c3b2406b868a 0x1e2c214866f0182 0x1b403383ce80db) (w 0x7b4010804b0686 0xd14140865d04fe 0x12c29480cc8043 0x24c00980eb0062)) (q (w 0xa0432e827f0042 0x76c22c4021868a 0x2405486bb0cde 0x1d94009848f001e) (w 0x87c127859b0932 0x9fc03582810042 0x15c1a2865d00b2 0x61401e803300c2))) (q (q (w 0x8600c87ad020a 0x1f341c7848f0db1 0x31a019c2410d12 0xcc0fd404b812a) (w 0x14a412383e307c2 0x1d62019c2410d12 0x15e1f1842902de 0x1d640078009024d)) (q (w 0x15e344842900ae 0x1e2a02cc48f0ead 0x86410d81f102de 0x4cc02480eb0172) (w 0x1a2402b8059056e 0x31a024c3470482 0x2ac009821b02da 0x12a024c0490126))))) (q (q (q (q (w 0xadc10d80090046 0x4ac39c404b815a 0x19e06e80d900af 0x9fc12086890091) (w 0xa04019804b00ce 0x11ea024c2410d12 0x4400a853307d2 0xf401080490016)) (q (w 0x1c7c0c2400b8032 0x2c00c87ad020a 0xfc410282828043 0x130c0198341072e) (w 0xcc00887628067 0xc6c0d481b10b42 0x13d403081610336 0x14c42c785990b26))) (q (q (w 0xa0a024c185020a 0xce403e871b03e6 0xd2416f82e1066e 0x105418c846f08fa) (w 0x3bc1e384290832 0x141431386110a96 0x12e0d881050df2 0x17a402585d50065)) (q (w 0x6a41b383e707d2 0x90404280490696 0x61401e800b0042 0x2e00c87ad020a) (w 0x86082874d0ae1 0x89c14487b70ccd 0x41405483e90c4a 0x1eb40c280210d92)))) (q (q (q (w 0xe4044828a8043 0x16640828061063e 0xfea019c5310b1e 0x29c051821b0fce) (w 0x107c07780f10132 0xc0c1e94039880e 0xb7c1d6845706ea 0xe424284a70692)) (q (w 0xc7c10f822d0ac2 0x6a4082806105c2 0x112431a868e8093 0x6c42d080490512) (w 0x169418f80330352 0x14c42c785990b26 0x61415e8033820a 0x1cf403082588093))) (q (q (w 0x1142025c105030a 0x1ba2033c2df0606 0xc0418183110566 0xd2416f845d067a) (w 0x122c23a8485094e 0x10841ff84550072 0xc7c10f822d0ac2 0xb840d681ab0362)) (q (w 0xd2201cc10500c2 0x1134240819b00ce 0xc7c01c82890cae 0x1834082806105c2) (w 0x1cf41f485470ba6 0x8401980490096 0x61400c87ad0016 0x78411a86d88017))))))) (q (q (q (q (q (q (w 0x8f402040198272 0xce12a86548043 0xa2420e808d0f21 0x13240d884470c0a) (w 0x12e42a9864b082a 0x17242ff857d0152 0x1a2c05d403980c2 0x178401c8791047a)) (q (w 0xe600585f1030a 0xe407b803309fd 0x2e005822f0016 0xce0bb816b06dd) (w 0x1682017c4f9005d 0x574096403985c6 0x89c2f740418906 0xec02640498af2))) (q (q (w 0xee1d5807300e2 0xe141ef40318062 0x148c0e980308097 0x145c17282e3096a) (w 0x9c4139826f0e12 0x166a018c03d0016 0x143a026c28104fe 0x1d12018c00b0062)) (q (w 0x130a018c0310016 0x1f141de4067831a 0x2c28d406b8776 0xdf4017400b8062) (w 0xc61c5878a805f 0x10fa017c02f0dd5 0xeec10782f10ee2 0x1b633783c703b2)))) (q (q (q (w 0x13dc18a80f90929 0x1b42de8273063e 0x16ac38080a90e2a 0xf942c685bb0b5a) (w 0x14442db848307d2 0x16bc2ab85b5028e 0x12fa036c00b0ae6 0xe6417283ab039a)) (q (w 0x16a4017806c80df 0xbe00585ab0b5e 0x1e84138824f0e15 0xfa42c686eb04de) (w 0x16bc017834d078e 0x2c2d585b700da 0x50c3e08070805f 0x57c1b986c30046))) (q (q (w 0xc5415882e5097e 0x106420d846f085e 0x9cc27b80f90972 0x1c042d583e90b1a) (w 0x15cc28880a90aae 0x16bc2de85ad063e 0xdec04181448047 0x7dc234848b05ee)) (q (w 0xb7c19c82a50846 0x11f4189834905c6 0x105431a840108de 0x3e417084b90832) (w 0xfa42c6827309ee 0xc7c011834d075e 0xbc2de85ad0152 0x16bc2d385b1007a))))) (q (q (q (q (w 0x1b41af85110ae6 0x155c38085ab0b6e 0x50c38c40238016 0xf63808556805f) (w 0x1c2a036c2f308a5 0x13dc13880f90042 0x7a435c82730662 0x14441f4858d0032)) (q (w 0x16bc1f285bb007a 0x155c2db80230906 0x3e427b40198016 0xf6005834e8043) (w 0x16e2038c06f0b5d 0x1c4385407b8d9e 0x86410d81e302a6 0x38c0a9803480e3))) (q (q (w 0x14dc1f4858d0722 0x1f61ee85b30156 0xf403e807100f5 0x16ac2db80190046) (w 0x9c42c640198016 0x8f411a870b07d2 0x2c2db80230032 0xb8c03785b88017)) (q (w 0x8e0c487808033 0x1e342d183e90c45 0x9dc0e88786807b 0x1e1a037c29304f6) (w 0x924121807184f6 0xfa42a8406f80de 0x1cf42c9407b8e46 0x1bc08d807b00fb)))) (q (q (q (w 0x1f8c1f4803880df 0x1bc042c07d0073 0x9dc3b2406f8016 0x9dc3c3408984f6) (w 0xaf42d2409384f6 0x2c136806e812b 0x28e0fe86ec80df 0x2a052c6c90ae1)) (q (w 0xfa42cb400b84da 0x2c037822e814f 0x50400980588017 0x1b9c05581268027) (w 0x138202cc219042e 0x1362037c10501fe 0x12a058c1050226 0x3e426b404b847e))) (q (q (w 0x42427640b981fe 0x1d6205cc0b909b2 0xeb41f5816f0d2a 0x4ec13b826d0756) (w 0x2140e8867303a2 0x9ec13b878704da 0x9b403840bb84da 0x16841f4862080e3)) (q (w 0x8cc11c8070817b 0x1a9205dc0bb00e3 0x642d540bf85c6 0x1fe42d640c18176) (w 0xbf422840c3883e 0x2fc339838d055e 0xb842dc84bf03a6 0xd2416f82e305ca)))))) (q (q (q (q (q (w 0x16c42d385b30b56 0x2c288806f0b52 0x31419085ac818b 0x9fc38580c3090a) (w 0x13842d580e50182 0x2c05d851100de 0x9bc33c40c18326 0x5e401d40c38176)) (q (w 0x16e425f81d3017e 0x30c38582e305ca 0x16ac060811d0032 0x660c9800b0176) (w 0x12ca01dc4cb0331 0x2ee3c984d70222 0x1362000c00105ed 0x12c205fc1030222))) (q (q (w 0x2fe05f84b501fe 0x224060c48f0cdd 0x2261e3871b04ee 0x10a42b2838f0659) (w 0x9435640c38f16 0x31e03086ee818b 0x1862049c26d0125 0x62064c59d07d2)) (q (w 0x243b44019850a 0x139a065c00f0282 0xdba066c4df07d2 0x1b3206bc15302ea) (w 0xf9427440d98236 0x3963a785f681bb 0x132074c20709a1 0x4ec046404d84e6)))) (q (q (q (w 0x1c841f482ee811b 0x44624180c281df 0xeea08ec77b0a3d 0x1d2c2ca41238542) (w 0x4c614c85c28257 0x5162fb832309cd 0x5762ca831f0b2d 0x5860ac867d0bb1)) (q (w 0x6820b2c0f509fd 0xc7c3024169830e 0x1c1a0b6c6290bf2 0x5742d241798472) (w 0x2541f4814482bb 0x64117412b8256 0x1e020bdc26d030a 0x52c3aa417d82fe))) (q (q (w 0x1bc0588510830f 0x65e13882ce832b 0x666132826f0e19 0x12720cdc1830fb9) (w 0x12720cec1e7010e 0x6ae00681e701c2 0x6b630e83e50c31 0x14420d7c7ab0c29)) (q (w 0xfa42ea40218042 0x16440a587808367 0x1ae4360808b06ba 0x37606e84e6839b) (w 0x84086810509d9 0x61e0e181868043 0x76e0e1814b0341 0x134a0eec7150b55))))) (q (q (q (q (w 0x44c25841ed87ca 0xbd40364113822a 0x69c0b8817c80db 0x3a43e3417d834a) (w 0xa8400a820081d3 0x10b42b941ef8546 0x139407d851a83e3 0x4142db40bf817e)) (q (w 0x7de29081f38c06 0x13dc27080f50a21 0x7ee07e84d681eb 0x44c272810f0991) (w 0x44e07b81fa821f 0x16bc27f80f70a35 0x68400540218042 0x136408384ec83f7))) (q (q (w 0x159a07ac0f50226 0x53c3f8411382b6 0x81632d87f68403 0x88602a81b90c65) (w 0x302116c4090891 0x9416c40c18eca 0x90e0b8839e8467 0x48a123c17d0309)) (q (w 0xe5c15781238546 0x96632e86e1078e 0x3a63c780e90a19 0xc5a12dc0610ad1) (w 0x58c0d1425f8cbe 0x15407841638342 0x68e17186068343 0xdca023c04701d5)))) (q (q (q (w 0x13c31940eb869a 0xa1603287ec84ff 0x2ba0c4c1890485 0x2d2121c005001a) (w 0x3b2116c63b045a 0x1de04d80b500ee 0x153204dc27d0b75 0xba436e42878462)) (q (w 0xd241bc830303f2 0x18d424083d907ae 0x18ec1168449089a 0x10e40ef41f98462) (w 0x9bc1cf41df878a 0x194c0e082e6845b 0x8b40a5871703b6 0x85a14cc2710bb6))) (q (q (w 0x67c3e8825d0312 0xa140d241898532 0x1d9c0f3814b0252 0x5fc0c185db0c2a) (w 0x1d4c2b4419f8c0e 0xacc13984e90172 0x1bdc22c861d0156 0x69410e804f004a)) (q (w 0x181c29285fb0bda 0x940a5822c804b 0x60c0bf8189033e 0x141a012c299069a) (w 0x26e07c81050136 0x8b2012c0250079 0xe6430e834d0d96 0xb8c2b486270566)))))))) (q (q (q (q (q (q (q (w 0x64274875300de 0x1494303800b00c2 0x942b685ed0bf6 0x63c0394019807a) (w 0x62603187f480e7 0x21e0f3808704c9 0xc4c0c7c3c30c7d 0x13c0308246833f)) (q (w 0x1ce0c68072845b 0x1d7c1d381750755 0x243ae418d80ce 0x15740f8400f801e) (w 0x2ec08785ae83e3 0x8fc0a586528177 0x91e02485aa821f 0xa16191809f0625))) (q (q (w 0xa6616386f70e91 0x1eb2153c0fd0da9 0x4242f842bd84ce 0x9ac12484fd09c6) (w 0xaf421281cf0526 0xaf607987ad04d2 0xaf42d6810d0be1 0x13f413987ac857b)) (q (w 0x9ac3d642bd857a 0x4542d6810b09fa 0x42e15e85f1098e 0x45620c84150745) (w 0x1fd4144804f0c91 0xb1e13687ac857b 0xf52167c1d70cfd 0x6dc0da83f90dca)))) (q (q (q (w 0x6de3df8448836b 0x120c157825d0611 0xeb43bc838d02c6 0x1c4c2fa85c502c7) (w 0x17e43d6826f0f46 0x126c2fc84910936 0x1eb413787a30f5e 0xa2216bc49b0bf2)) (q (w 0x17f425283a9036e 0xb5c1e183c707d6 0x1eb413784250f46 0x1c4c24d85f90216) (w 0x138a0dbc2c70b5a 0x17c400580610c8a 0x10542af85df0a32 0x42c2bd8289088e))) (q (q (w 0x1292085c2c70b5a 0x1094085821f0062 0xb1c389849b0bf2 0x9c43d6826f036e) (w 0x127c34640318f5a 0xbb421a410b888e 0x9a40bc41b785d6 0x18bc14441798ca6)) (q (w 0x1be03785ae858f 0x5e216bc76d0ea9 0x543b081390296 0x1d6c26582d7002e) (w 0xec0df82390d0e 0x1a200ac26704d2 0x7b201dc14b0722 0x1a6267872f0d5a))))) (q (q (q (q (w 0x26425a80fd0add 0x13c03480170b22 0x5c40be84b10306 0x12fc10f823d0e2e) (w 0x4e426580150076 0xbfc17b40158296 0x7fa00bc315062e 0x894106403b88da)) (q (w 0x97c25c4069813a 0x6f424741398152 0x6f600580ae82f3 0x7b60f381e90dfd) (w 0xe9406e80550ddd 0x2fc39f81ad0e26 0x5d400a83e30632 0xd3401180d70ff6))) (q (q (w 0x7840f481570466 0x1a240f680ad0eb6 0x3fc12d40158422 0x15b43a982b30047) (w 0x149430384e90bf6 0x72c14940d78c3a 0x146c07e806e82af 0x55c037c19509ca)) (q (w 0x31a05fc0f3017e 0x6b438980dd0e9e 0x35c0c283e50e7e 0x2b434480bf002a) (w 0x560f481ed0422 0x3ac00a81e90749 0x7b4016821503d2 0x261388008802b)))) (q (q (q (w 0x69a016c529015d 0x10c10a80150306 0xf7c01683ed07d6 0x140f3817507c6) (w 0x84434481970022 0x65c0878185002a 0x5410886890022 0x140de4011830a)) (q (w 0x79c00a80110326 0x190406d80468023 0x8200ac0f30042 0x10e136802d84e6) (w 0xeea023c1c70e09 0x52c0b440af865e 0xa3c00940bf837e 0x11c30940138e0e))) (q (q (w 0x179413d82770026 0x9ec13b80bf0026 0x5ec136822f04da 0x5ac10187808027) (w 0xc840508314808f 0x46008821a817f 0x1502013c0270189 0x62c02380c58eca)) (q (w 0x80c0b581e90d5e 0x4b415086b8808f 0x1a9c27040d78252 0x18d422382890b7a) (w 0x87206dc419082a 0x11e0f48219008e 0x8a075c18f0509 0xacc39f80dd0ea6)))))) (q (q (q (q (q (w 0x61430383a50016 0x1a413685ba8047 0x1a607884190802 0x9c41cf838b0e85) (w 0xc52087c03d04de 0x89c15981578b9a 0x162418f81ad0152 0x9438987790e7e)) (q (w 0x70c087862b074a 0x141c0868271073e 0xf4136834f04e6 0x43e0e18778804b) (w 0xf413780250c0d 0xd3c14387f8804b 0x4c389873f01ba 0x940c283a50016))) (q (q (w 0x1cdc01181ac82eb 0x6601280190e26 0x5d413980130041 0x6601e80190c56) (w 0x1a40d6802f0ad1 0x3a401180610136 0x1cfc303875301ba 0x16241d2800b0e26)) (q (w 0x61401e834d0032 0xbc3424019804a 0x3fc04f81ad0ad2 0x1d4c06e802300c2) (w 0x2c389873f0c0e 0x6a40c2834d074a 0xe9200cc0250032 0x6600c86270346)))) (q (q (q (w 0x641f282e30c05 0x8e00c83e50c42 0xb9426781d30759 0x180c1c5801907ca) (w 0x641f2877d0046 0x96138803c8047 0xf4012826f0045 0xb6c03683108047)) (q (w 0x1174255805b00be 0xb8418f834905be 0x140c22384150c06 0x183401e82730516) (w 0x121423a85d30a8e 0x641f280230c4a 0x4410b40238946 0x5406380dc8023))) (q (q (w 0xe9400587130e7e 0xfb40d5809700ae 0xf8c1ef8319061a 0xac0b78185035a) (w 0x8fc008814b02a6 0x9cc13685d5035e 0x641f282710efa 0x6b2008c03d04de)) (q (w 0x8406e8145018e 0x2c38987770e7e 0x1df4139826d069a 0x189401e826f04e2) (w 0x61400c83e50022 0x1bc200ac005074a 0x514223865708da 0x41c04c82890e26))))) (q (q (q (q (w 0x54406e821b0462 0x175400a8133056e 0x9c43be826d069e 0x1894139850304de) (w 0x6ac00c83e50022 0x1fe439f4015807a 0x111c20a83a50e26 0x8f406e81070512)) (q (w 0xd3c0c28015043e 0x9bc138877d04da 0xf9401e82730a06 0x1bbc0d640158032) (w 0x8f4019822d01ba 0x8c18f81a90ca6 0x1c4c39f86030042 0x189400a814b074a))) (q (q (w 0x17540d7834d0022 0x1df4136834f04e6 0x9bc00c83e504e2 0x3941894011807a) (w 0x1c4c3f980a1076a 0xa24223846d0166 0x41c0088585044a 0x641f282730a06)) (q (w 0x5601e826d069e 0xc2011c10d0c05 0xecc39f86670152 0x189411380230cae) (w 0x9cc281826d069e 0xf940088585007a 0x23426740238032 0xe9417182e50c42)))) (q (q (q (w 0x9bc138877d0baa 0xf94011801509ce 0xf94301803d0032 0xc7c01840238032) (w 0xe2c3f140258c4a 0x9bc138877d09de 0x8c18c801509ce 0x641f283a5007a)) (q (w 0xf940118011004a 0x641f286030032 0x4b40ac819c8023 0x441b286b90906) (w 0x60c00681bc802b 0x1dcc10c8391002a 0x38c35740198022 0xe4410c80150032))) (q (q (w 0xb1a00ac0110ee6 0x117c136853701ee 0x95424980e3088a 0x3ac2de4019819e) (w 0x13842d6823f01b6 0x11bc22382890e16 0x87c0768419082a 0x18d40cf83d68047)) (q (w 0x111c224832308da 0x144411f82890a4e 0x8c26c87090a32 0x87c136827101ea) (w 0x2b406f80150022 0x80c04380cf0032 0x5410f80110d5e 0x3140be40198132))))))) (q (q (q (q (q (w 0x98400c402382e2 0x62c01181a4804b 0x9c0128203093a 0x541098011000a) (w 0xaa416840058032 0x7540bb867b0576 0x73404584830eca 0x54101818301ae)) (q (w 0x44002818b04c2 0x90c24e40058032 0x1600c8261000a 0x12011c0c50f01) (w 0x80c0c58023047a 0x1600a80110032 0xa841ae8009024d 0x10435c83bd0666))) (q (q (w 0x5ac02380e301c2 0x5400880050d5a 0xc7c08f815c800b 0xc4a004c3d10f5a) (w 0x27c07e80158b9a 0xf1c32b80948033 0x6417883bf0786 0x143a380fd0022)) (q (w 0x33433c87ad0047 0xcfa012c21f000a 0xa8c241871b0706 0xf1c11b867106b2) (w 0x9418c812b0cde 0x96002801100e2 0x1e2c337836b0905 0x960128011004f)))) (q (q (q (w 0x1eb409582310045 0x4c33c8095019a 0x9a011c005004a 0x9601180110482) (w 0x120c01187750015 0x7cc08280a6804f 0xe6c25e402b8cf2 0x6a413f81a6805f)) (q (w 0x2ac09a87550302 0x564332870f0132 0x19e43c3802b0016 0x87c11d823d046a) (w 0x1d1c1518483004e 0x1daa013c0050046 0x2f41ba81870ea2 0xb8c1e98059042e))) (q (q (w 0x11b42e6849f043e 0xa841de835d0786 0x254004822f0782 0x8c005870f004a) (w 0x1cc4009867900fa 0xce0028011004e 0x26415986650191 0x1f401983130622)) (q (w 0x254011800b0012 0x1eb41e082f1004a 0x8e0028011004e 0x1d1c01180130055) (w 0x17427a4005800a 0xac07c827d0047 0x10c012c747045e 0xae1e383ba804f))))) (q (q (q (w 0x3a019c11709f1 0xc9c0fc400f8282 0x1060808220807b 0xd841bd82e30291) (w 0x109c17b8083041e 0xa9421a848d08d2 0xd2419d830108ae 0x744034043857e)) (q (w 0xdc3cf86e307ae 0xc01b84b8803b 0xacc02a81388007 0xc1403c81de808f) (w 0x1a6c05a820b03ea 0x103419180a10456 0x11b424f84750882 0xbc428483be80af))) (q (q (w 0x9c00885cd0626 0x18341f4859880b3 0xc7c113801480b7 0x1a61f4858e80bb) (w 0x1c6c3e1406d8ba6 0x19bc1e380890906 0x18f2038c65d0022 0x82c05f82c100f2)) (q (w 0x110423680b7016a 0xc04253849f081a 0xf0c25083d705a6 0xebc04a83bf0456) (w 0x1b402d80270022 0xc8400280a50142 0x7985e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,3189124992620875076991142087282901426303549446),(2,1499314),(4,12483240025),(5,1425561),(7,8412526041763293757582),(8,242),(9,1581239),(10,26599578134321574636158998),(11,103375628089502813068115986),(12,26599578134321574636150809),(14,34348745257497599698115149610225852366472685510671),(16,12886179873),(17,12483526684),(18,1523745),(19,33),(20,14564253839),(21,136905506963666),(22,12886433825),(23,12483428368),(24,1491030),(25,127558852821209),(26,125356876300442),(28,131953878376527),(29,15237447501882203758617),(30,164715609380834053906844411840907626881046),(31,7158178970498392998043),(32,34155069282441684479819793),(33,17678218866634086520540377054267893648052905503533182222516230),(34,918845936964616346),(35,255041945254986797511415685137),(36,1116992768381034553),(37,1121530463137489065),(38,11275575354),(43,849263441162063704976221536281),(44,53801663481281436312862742),(45,1523813),(46,299610809168290481015800201238),(51,1974445),(52,12483125315),(53,9003105606937009897652),(54,1523779),(55,12886147105),(56,136903963189426),(57,95118494408840),(59,708186330525489717430808944659),(60,74960263806596494610030617),(61,102264245854287),(62,1523790),(64,34457485285851971472023562),(66,16107651169),(73,1581224),(74,16644522104),(81,16309305525),(82,12483739702),(87,134156727894237),(88,83569393803297),(92,85772108308513),(93,864776900563828769),(94,16107651184),(96,9187573048773214306472),(97,9187573047673971089560),(100,15436562534),(101,1026919682631073959),(102,12483493912),(107,73449143448125039587704966),(108,869295894494912657),(116,12215058455),(119,131953878761569),(125,79167052046361),(133,124528251295934270784405529),(135,132506654728361),(136,9187573049872994345112),(137,1040428282691068039),(138,86744892178370621763682336),(142,126449676247070),(144,10847144907794660253702),(145,16376553667),(148,873792345753075846),(150,124804368777350),(152,22951780374),(156,26297162157928485549760526),(171,26599578080278379107713046),(175,8523413684433464967302),(176,1040432681274704047),(177,40380188997243619981138035982481088681),(178,702614320642777113),(180,837766299459616934),(182,136355548889177),(185,1099011913835569335),(188,72846193157825370428661928),(190,68915671633582329186009230),(194,1425454),(195,1085468127255666827),(196,842269349196734603),(198,1117025214578196600),(204,58035339225522719973130304),(205,102816284008587),(208,10551893412126692392977),(217,1597499),(218,20106865606043240572430364899518185490),(219,14315123814493300736017),(234,133605495554226),(235,792729753027199111),(237,1085468127255675049),(238,126456722677824),(247,133603750527158),(248,1116998272919207993),(251,12885770273),(253,96768433111193),(255,12618009843415447429145),(256,1121523314097250473),(258,195611453197918226425913270294),(260,1801504180029521972),(279,1523808),(290,9187577554575019221164),(291,1116998272918601785),(300,9187573055922724569288),(322,12618117929806504124441),(332,9150666051479267565734),(338,14794739153262386675778),(339,1950094376537677849),(342,16711983256),(347,100616656593031),(349,13423403142),(350,3793243927188003799253202512371734),(359,58639396293446314056859786),(362,9150404794861318774800),(389,1121530462466408600),(398,842273197957382198),(402,123314123386407214178123805),(415,125359158264002),(428,16711983320),(443,1117019159009239136),(505,14351864145614343323654),(506,571996609764109550677930729494),(509,14942159955973048975366),(512,3449143),(514,3514655),(517,3514649),(520,282270278373146871828672757766),(522,3383583),(526,1116998272918749241),(527,3547423),(530,98967590600790),(532,136905506881720),(537,1544801200426909752),(538,14315123807345938333762),(541,3383607),(542,170978420654112),(544,3547447),(551,3547457),(558,123314123386407213708361757),(560,3481935),(561,3514703),(563,3187027),(566,3383639),(567,3449175),(569,3514711),(572,1116972981198831736),(576,3514721),(577,1884387),(579,3481959),(583,1026919683100868776),(584,134156593627341),(588,819754099772031030),(592,36574286124867380446691360),(596,134156526518476),(598,175933739245600),(599,16926990841650492131721238),(603,72846488039968136470396960),(604,10551929453568162258958),(629,16644243545),(661,73450582312183234219262006),(663,819735405792378934),(665,837749804301860922),(668,26599578134303431016529945),(673,80273610948704),(676,16926990841650492131713038),(678,157784281120800),(685,819734303528837174),(686,1116992773347090489),(689,106114214731921),(692,26599578080260235488075790),(693,1040428282691272873),(742,188570606698528),(755,1117024657037074511),(790,86749319432977109074837529),(792,16174669997),(793,19647110820264355939139598),(794,3449209),(801,8965991420966902775942),(803,136905506832562),(805,2398292919958622093326),(806,36574286156372784414244886),(807,10536615994),(808,80273610948694),(811,4464634531777360625696),(812,9187573053174482272450),(814,1876188),(816,26599578080260235488083990),(819,2398328961401299927062),(820,136351656386614),(821,16309330098),(823,136905506963634),(824,136905507012824),(826,1085494517078286505),(828,12886425664),(833,842269899086766219),(841,226503757856800),(843,1693481561117065272),(845,13872496542762075086873),(846,864757652734271518),(847,1116999922856960055),(848,11745468558),(849,788222854663643278),(851,13872496542762007986201),(853,106115020226720),(856,15369437304),(857,12986944727638752886809),(858,136905573990569),(859,26599578134303431016529942),(861,16926990841650492131688462),(863,10551803340134145040406),(864,1099011914909311159),(866,1396214294534086678),(867,131954281029696),(875,36573585126071831024295968),(877,10551929453568162258970),(879,215425445518922518159746662431),(880,136905507045596),(881,11437373169657520209951),(885,1080969470195392576),(889,12617969311018801094687),(890,132506721837201),(893,26296202859679909463449614),(894,16106922014),(896,105557411618831),(898,16175112368),(899,8412526042313250930856),(901,864790096045736000),(904,102816283992218),(906,1035933472713662528),(914,1116971880478941263),(915,819711762869313590),(918,792729753027223687),(920,133605830877365),(921,102266997956777),(925,79171347406878),(928,15975272211238770434074),(931,1523742),(943,1116991675178483832),(946,124806650757288),(951,123615100178952994481725446),(954,1040432681274720431),(956,132506654736553),(958,98967590600810),(959,824254950418882710),(963,102266662387880),(964,837768498281513075),(965,136905507012792),(967,100065758928919),(968,12550733920),(973,12322780866295170981919),(974,6442901527),(975,11437373169657520111647),(976,1121530463808970936),(979,96768768655375),(980,132506654941360),(982,1523798),(989,75264598415572713063514265),(994,950361788171845811),(996,73753441132027985081565363),(1004,55012581810496695578968118),(1010,96218610016391),(1013,12987052816778924843040),(1017,3210026233041166532633),(1018,842269349196734606),(1019,10551893420373096783894),(1020,86441406191725022686732313),(1022,16174653585),(1024,8892357563211104788625),(1029,15369650290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082397,get4 s2082397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c40f7866b0f75 0x20e0028011049a 0x24c0e781d101dd 0x110437140878526) (w 0x14e423a805704ae 0x441d780790de6 0x1d1c00280a5004e 0x924049405787a2)) (q (w 0x87c1178057019a 0x22e12580928113 0x22c04a831f0111 0x20c1854089845e) (w 0x20e00883c700e2 0x21a02bc22b00ad 0x21e136822f0112 0x21a044c31f0941))) (q (q (w 0x14c090408b8522 0x83c1e9802f06c2 0x10441e1811b0856 0x8a41df80cd07f6) (w 0xbc403c801f0446 0x34c068801d0a62 0x12e435f86f3062a 0x110423686350db6)) (q (w 0x121423e847f083e 0x20c04a831f0692 0xd1411780230116 0x9c00883af066e) (w 0x1d1c054806d010e 0x7e002826d014a 0x14e05481a100f9 0xf5c0b380010085)))) (q (q (q (w 0xd2419c81b708ce 0x11f41e986f3062a 0x105431a840108de 0xbc01180530832) (w 0x441d7811b0232 0xc7c054806d00b6 0x1402b80a48003 0x7c0388095063e)) (q (w 0xfcc0db404384da 0x12e41a480510672 0x11b4298841f08fa 0x35406980d108ea) (w 0x14605486b70626 0xbc41df83c30001 0x464017802300a2 0xc7c02180cd0236))) (q (q (w 0x29404380270022 0x1d1c036805b000a 0x9b400f8071012a 0x62000c26d045e) (w 0x17411740198646 0x1d1c054802705e2 0x433c8005014a 0xf0c0048656803f)) (q (w 0x44113801f077e 0x2940008679004e 0x2141174009800a 0x113c144821f0f42) (w 0xf1c054831308ea 0x6443c3401f8022 0x1ad41c186590406 0x7c18c84290ce2))))) (q (q (q (q (w 0x19ac1df848305e2 0x25433783c703de 0x2943a386790012 0x401380050022) (w 0x9c413787648013 0x19bc1e386b5003f 0x58a011c0090022 0xa84275800b0386)) (q (w 0xbe00f86170952 0x11b418b82db0bdd 0x2a4145864b088e 0x69403281288087) (w 0x13540a7856b0306 0x6a40d881b9030a 0xbc24886290086 0x162c17882a107de))) (q (q (w 0xbe00f848305f6 0xef4017832f07e1 0x16f400480270022 0xc6401185270002) (w 0x13c351402f800a 0xacc023813909aa 0x187c08782988087 0xcc401a814d0086)) (q (w 0x66c23c861705e2 0x10e1db85ef05f6 0x57c0aa82710195 0xac4159861f06e6) (w 0x185c17880610272 0x10c2f781850b16 0x162c01783cb076e 0x4418c80230a4e)))) (q (q (q (w 0xbe0048027000a 0x75a021c7f70bdd 0x9bc23c875f095a 0x10c0c2819b0d42) (w 0x113c20f84b9009e 0x2a437982fb08ea 0x44293858b0b7a 0x240008027000a)) (q (w 0x1bca017c02f05e2 0xe1400f40438b9a 0xdc4162832c808f 0x1e2c00f816b049e) (w 0x8c2418307008e 0x24008802f0cde 0xfac0c685e68047 0x17bc30483bf0796))) (q (q (w 0x8e00880230c8e 0xea2017c0450669 0x9c43b283810386 0xb8c2c38045872e) (w 0xabc24182270016 0x420e81f10546 0xd741e583c90782 0x140088009077e)) (q (w 0x1baa028c02307a2 0x1440058053808a 0x7c415182af0906 0xf241e08001083a) (w 0x241df835d0796 0x8c1e880050022 0x15e34e850c80a3 0x614253841f0fed)))))) (q (q (q (q (q (w 0x2a418f805307ae 0x6d2029c5730b5e 0x1bec1b8807506ea 0x13c15d812d0c66) (w 0x53c0e081a50226 0x10426482bd0eca 0xf4412a831f02da 0x66c02286570152)) (q (w 0x12da022c6df030a 0xb8c2c3805d872e 0x114334857d00e3 0x1bf2022c3d100a6) (w 0x144428d831f00ba 0x141578051008a 0xa8c1e18001004e 0xf2c1e483c10906))) (q (q (w 0x2401183bf06ba 0xc7c32b40458022 0x401385110a36 0x9c32b40518046) (w 0x8c00883bf0786 0x18d434b837080a7 0x1b6c005841902b6 0x1761e8866909d6)) (q (w 0x14c25387410ae5 0x14028805d07ae 0xefc1e18001004e 0x4b415c80cf0046) (w 0xaa401780e301c2 0x441e084830012 0xe1c00f4051808a 0x7c4005815b06e2)))) (q (q (q (w 0x38409682b900a2 0x114154802f01c6 0xf440048001000a 0x441e084830046) (w 0xcbc017c01103aa 0x14618f85ae808b 0x110424f801d0971 0x1adc23a846d083e)) (q (w 0xebc2d380510626 0x14605482550022 0xc5c21582b30241 0x11b41fd812f0f3e) (w 0x49403f84110876 0x17c1448667088e 0x1fdc25c86db006e 0x1534029c0a904aa))) (q (q (w 0x144021831f0b8e 0x240008027075e 0x4401782f10046 0x15f4038857280a3) (w 0x160415783d10cd2 0x4013800500a2 0xbc17c82a10046 0x19d42c340518022)) (q (w 0x2c2be803505c6 0xac415985830662 0x542e6878f0622 0xbc1788009004e) (w 0x142b980510556 0xf4400286690002 0xddc0b640158046 0x1e7c1ea81430532))))) (q (q (q (q (w 0x11b40c28441093e 0x4e418b806108ea 0xbc17883d1004e 0x8c18f80150152) (w 0x5b41b6837680bb 0xac41ba831f07a2 0xdcc029871480e3 0x19342538143083e)) (q (w 0xa54158807107aa 0x12a41e183b700ba 0x40138011075e 0xbc17880230012) (w 0x2a402882a9008a 0x19d40c24045802a 0xdc40a182050f22 0xac4159860106fe))) (q (q (w 0x107c029405d8152 0x1742e3831708ea 0x9c1d780450b5e 0xbc17880090002) (w 0x5405480510022 0x169a022c023063e 0x127c25c801d0086 0x11d4236841f0882)) (q (w 0x2a402286f30d6e 0x9c00883af002a 0x8c00482550002 0x146a00ac02f05e2) (w 0x7a00ec52305c6 0xdfc3d4836d03a6 0xa8425b8397055e 0x47400e851b0e76)))) (q (q (q (w 0x1a4c23683110562 0x144428e82f905e2 0x7418f851a803b 0x240008027002a) (w 0x56008802f0046 0xf4416a82e50af9 0x1f94094401d844e 0x2c132819b006a)) (q (w 0x2400e82fb0662 0xf440f885810022 0x89c01782a10002 0x760028023002a) (w 0x66c0cc81c9059d 0xb8c02781850b72 0x33c20f84b90fee 0xc7c37986b708ea))) (q (q (w 0x107201ac0a90b5e 0x106423786f3063e 0x2a401a84bf0342 0x5402b801d0ae6) (w 0xbc15082f105f6 0x401380050022 0x2601183d10012 0x600480010b55)) (q (w 0x24011831f0bc1 0x2a402c8022802b 0xf4400285790092 0x5400080090046) (w 0x1e9a000c0090a2e 0x401840098352 0x5942724001800a 0x64424740058172))))))) (q (q (q (q (q (q (w 0x152200ac66f0dc2 0x14442b984e10e02 0x8e0c886e0803b 0x3ec013c1a10991) (w 0xd60e18178805f 0x10e2c180a90a3d 0xab4358824d0505 0xd1419f813f027a)) (q (w 0x441e3812307a2 0x92c1a28282808b 0x12610180110182 0x11342408349045d) (w 0xa2433c40518632 0x2ea028c21f00a2 0x144029c0f300e6 0xb2c024828104f6))) (q (q (w 0x11415583370656 0x1204359822e8093 0x33433c8289089a 0xb3410f833700a6) (w 0x1ad4060827b0502 0x1eb41558203078e 0x440248671008a 0x424187c880a3)) (q (w 0x14412080538022 0xf1c02486710706 0x12600880450406 0x1243c582c90851) (w 0x2022c011008a 0x91433c404983fa 0x29403583850fe6 0x3043d683c700a6)))) (q (q (q (w 0x11432e80230092 0x40ec80250022 0x8fc025811080a3 0x3041e380cd00a2) (w 0x11432e80230092 0x96401c404b8022 0x8bc025832b0652 0x12406086b500fa)) (q (w 0x4432e83c70046 0x1c9c0214045808a 0x47418983110de6 0xf1c35a40438622) (w 0x1460ec80008097 0x200bc2b5002d 0x302029c01103ca 0x10a402583590406))) (q (q (w 0xc6421485bc8097 0x87c23e83490fd6 0x15e25c86fb082a 0x190a011c0230095) (w 0x4402980cb0e5a 0x1a0c3fa81a50002 0x16601185bc8097 0x17609d813d0f0d)) (q (w 0x1ae09481b30a65 0xc52038c2e50c11 0xd2039c2b3063e 0x1d63ba816103c6) (w 0x1392001c00301d9 0x1542bc40798162 0x190c008407f8976 0x3400380010107))))) (q (q (q (q (w 0x18c23c40078bba 0x1c42f7400d80ca 0x1e003800d09aa 0x1b1c0c288010095) (w 0x15cc02b804f0e02 0x14c00081d903d2 0x144417284bf0cf2 0x362d585b30b52)) (q (w 0x15e02f876f0649 0x5e06880170edd 0x16618c831f00b1 0x1ff44008779091d) (w 0x19842dc84bf03ba 0x11bc00b82e305ca 0x16cc2d385350832 0x12e200bc5ab0b5a))) (q (q (w 0x16400b86db00ae 0xb8422e843508ce 0x40f485730152 0xce419d867900a6) (w 0xebc2d5800d066e 0x14d427b85110042 0x16bc2d685b10b4e 0x5e1388044801b)) (q (w 0x8c00a83850065 0x14c1e380af0cba 0xac40ab4033808a 0x1bc0b5801d06e2) (w 0x61400580e904a2 0xf7c10f83190062 0x804014817c803b 0x9b400e801f029e)))) (q (q (q (w 0x7a40ec805307be 0xcc1dc8357008a 0xcc02280470002 0x7e0738080803b) (w 0x7435a80170ec9 0xcc1dc804500a6 0x5bc0fd40178002 0x87c0d4878b0186)) (q (w 0x11d422782890516 0xc6400680210086 0x8c00a827304ba 0xac05782f10cba) (w 0x7a4018826d078e 0x11402980170906 0x6ec00740158002 0x78c008400f8382))) (q (q (w 0x761dd8010802f 0x42011c3bf0021 0x7ac008402983d2 0x10e29580108067) (w 0x42023c6c10021 0x1cc4008405782e6 0x17e051801080b3 0x42015c02b0021)) (q (w 0xebc008407181ae 0x21e33580108103 0x4203ac0750021 0x54008400d801a) (w 0x140c07c85208023 0x22e178801c802b 0x8634f80210111 0x1c1a046c0b90a35)))))) (q (q (q (q (q (w 0x1972049c705021e 0x140408686d7066e 0x183c1f485ff009a 0x1c2c30b8581084a) (w 0x4fc008805d008e 0x4ec09e835706ba 0x21c3e2880a808f 0x4c1368789027e)) (q (w 0x4ec09f813d008e 0x1361368044808f 0xd202ec0470e0d 0x11c0254035808e) (w 0x3e023800e8097 0x1b2023c04700e9 0x19c049407584da 0x1b40008053006a))) (q (q (w 0x1bc03086ba80cf 0x2c28981f101d2 0x61400081d90022 0x1d410385bf00ce) (w 0xdd437a84c080c3 0x121c16e836300aa 0x2a4098847108c2 0x170c14d8297052a)) (q (w 0x144a02ac0610b9e 0x122423182970f36 0xa6c2ac814706d2 0x18603085cf052a) (w 0x1562df80550a25 0x15602a80610b7d 0x1542eb82e30b8d 0xa400040558b7e)))) (q (q (q (w 0x1542ba806900c3 0x2407840558ba6 0x26227841f051a 0x14620080510415) (w 0x19e03e807b045d 0x1a600080290179 0xf2036c0550549 0x154001403d80aa)) (q (w 0x8c22086c48007 0x232011c3c3090a 0xf0c0454005800a 0xc5400d800280ab) (w 0x101423980b700ee 0x274371843f0816 0x9b41e180208007 0x7419b83450ca2))) (q (q (w 0x14bc2ee8543066a 0x4038802b04c6 0xa7c150812d00d6 0x274257401b8252) (w 0x9ac11740218456 0x5600a86028057 0x9e413a85630ef9 0x40c07f84cf09ce)) (q (w 0x560fb8521002a 0x1ae13b827b0ef9 0x36426782e50bd1 0x222035c06b0492) (w 0x140a011c3490046 0x2842fb407184fa 0x1ac27380130b0a 0xb4c036820880eb))))) (q (q (q (q (w 0xf64048808f0586 0x2d405b83490d36 0x10ec2058481093e 0x2040ec820b087e) (w 0x1b6193822b0002 0x134312807100ea 0x4c2c2806b09ce 0x13aa00ac0150c1a)) (q (w 0xbc402b404d8022 0x129c14286a70786 0x15e11882a708ea 0x1eb2035c0610129) (w 0x1ccc129407180c2 0xa400b8013008e 0x11e31687f8802f 0xe40268017030a))) (q (q (w 0x10ca00bc0010052 0x32400e80730786 0x6417880170906 0xa43a3807d013e) (w 0x5e02682310002 0x342db83e90c9d 0x4c0358071002e 0x146c02b822e801b)) (q (w 0x342d786090be2 0x36009806f0026 0x8c23e82f10075 0x11b408540138692) (w 0x764333401780e6 0x9b42b940198002 0x8e00680a4803b 0x8c074855d0031)))) (q (q (q (w 0x14c40014019801a 0x1b400a81d907d2 0x19e43a3800100b6 0x8c04a80190456) (w 0x340748031009a 0x5633a831c8007 0x15a4027804b00fd 0x61401a80150562)) (q (w 0x15e42bb8031008e 0x3c0254015803a 0x12ec0c2804f001f 0x454020803d01e2) (w 0x160a00cc5770afe 0x642c38017002a 0x4136801d03e2 0x162c286857900a6))) (q (q (w 0x3a40188081009a 0x16f200ac003001a 0x413681d90fe6 0xc1400f40178062) (w 0x127c05a81ff0d36 0x10fc21d840b08e6 0x8435d820b006e 0x8ac009800103b2)) (q (w 0xc4040804d002e 0xc12a800d01d2 0x10f42884013802a 0x40ec826d0416) (w 0x5400985270456 0xe00680e90006 0x3a009c22b00a1 0x13c0c2822f00a6)))))))) (q (q (q (q (q (w 0x106401784b90fee 0x146c2f085c90026 0x3a4001857d0c12 0x1ba001c00d0062) (w 0x42407f84ed04fa 0xac002400d8006 0xe001800d00de 0x13740f880e90ccd)) (q (w 0x33400081d90052 0x1600184e100f2 0xc002826d0199 0x50c10640038022) (w 0x2ac00d40058012 0x1dfc15b818703b6 0x110400240098006 0x7243fe805c800b))) (q (q (w 0x19c04280030016 0x7040b4400d8092 0xc0058137029e 0x4c006822e8027) (w 0x18c43c3400d80ce 0x16417180690012 0x120c001800b00fa 0x1ca004c22f001a)) (q (w 0x2a4009c00508ea 0x1f406480a5044e 0xc0058679012a 0x1d1c004800d0f5a) (w 0x260228025045e 0x1774003800f0e49 0xc4001800b063e 0x199a006c05300c2)))) (q (q (q (w 0x40ec84bf05aa 0x24030855b05ca 0x3c03287d8802b 0x1c00740178aee) (w 0x18c04140078bba 0xfd2007c00f00ca 0x3c151829d0d3e 0x3400a8017000e)) (q (w 0x14c03080030016 0x3600480010066 0x16ac2bc82470ccd 0x40ec8061001a) (w 0x5c2ad400d8012 0xcc00680a90af2 0xc00580530002 0x3600480610062))) (q (q (w 0x14c000800f0e75 0x3400ac5150a2e 0x3600480030016 0x420c800f004d) (w 0x10743ce805100a6 0x172428d85e10afa 0xc005800d002f 0x1c42006c00900c2)) (q (w 0x6ec032803f0106 0x2c0bf81890fea 0x4400640198006 0x1f943418042801b) (w 0x120c02f84990382 0x2c2bb855b0032 0x3400480610006 0x12fc16a80128033))))) (q (q (q (w 0x2a439282e5099a 0x1a7c009401b8062 0x1c00785a90ba2 0x120c02f80010036) (w 0xc00580190152 0x24030800d0062 0xc4c02a83d68003 0x142418475094e)) (q (w 0x15e4123831f0152 0x2c00085ab0bde 0x18400680310006 0xc00580150012) (w 0xc00580170012 0xb4008800900c2 0x9ec02e40018012 0x7142b1811b0d56))) (w 0x4001800b00ce 0x104da 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082397 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1323 82),Z3333,(R Z4135 u112 112)⟩,⟨(R u1 Z424 1),(R u126 (R u94 Z1546 94) 126),Z3762,(R u1 Z424 1)⟩,⟨Z785,(R u34 Z2122 34),Z3954,Z785⟩,⟨Z1052,Z2680,Z4043,Z1052⟩⟩,⟨⟨(R u1 Z102 1),Z1395,Z3488,(R Z4158 u117 117)⟩,⟨Z522,(R u98 (R u65 Z1694 65) 98),Z3860,Z522⟩,⟨(R u18 (R u1 Z833 1) 18),Z2230,(R (R Z3976 u79 79) u117 117),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2859,Z4061,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,Z3579,(R u65 Z232 65)⟩,⟨Z606,(R u34 Z1803 34),Z3904,Z606⟩,⟨(R u82 (R Z916 u66 66) 82),(R u126 (R u109 Z2363 109) 126),(R Z3996 u107 107),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1214,(R (R Z2964 u123 123) u125 125),(R Z4080 u103 103),Z1214⟩⟩,⟨⟨Z320,(R u94 Z1481 94),Z3684,Z320⟩,⟨(R u109 Z663 109),(R u40 Z2016 40),Z3925,(R u109 Z663 109)⟩,⟨Z966,Z2604,(R Z4025 u112 112),Z966⟩,⟨Z1262,(R (R Z3120 u123 123) u128 128),(R (R Z4105 u103 103) u112 112),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1363 u31 31) u59 59),Z3434,(R Z4139 u112 112)⟩,⟨(R u65 Z446 65),(R (R (R Z1629 u30 30) u31 31) u64 64),Z3791,(R u65 Z446 65)⟩,⟨Z790,(R u98 Z2151 98),(R Z3962 u79 79),Z790⟩,⟨(R u82 Z1103 82),Z2690,Z4047,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1403,Z3496,Z4163⟩,⟨Z531,(R u98 Z1735 98),Z3866,Z531⟩,⟨(R u82 (R u65 Z862 65) 82),Z2265,Z3981,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,(R (R Z2907 u119 119) u128 128),Z4066,Z1182⟩⟩,⟨⟨Z282,Z1437,Z3616,Z282⟩,⟨Z615,(R u98 Z1839 98),(R Z3909 u112 112),Z615⟩,⟨Z940,(R (R Z2458 u47 47) u64 64),(R Z4008 u117 117),Z940⟩,⟨Z1218,(R u126 Z2997 126),(R Z4086 u112 112),Z1218⟩⟩,⟨⟨Z400,(R u94 Z1528 94),Z3703,Z400⟩,⟨(R Z695 u30 30),(R u40 Z2025 40),Z3937,(R Z695 u30 30)⟩,⟨(R u82 Z997 82),(R (R Z2620 u55 55) u59 59),(R Z4029 u117 117),(R u82 Z997 82)⟩,⟨Z1274,(R u63 (R u61 Z3139 61) 63),(R (R Z4109 u103 103) u117 117),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1370,Z3449,Z4145⟩,⟨Z472,(R u94 Z1644 94),Z3829,Z472⟩,⟨Z795,(R (R Z2191 u47 47) u59 59),(R Z3966 u79 79),Z795⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2697,Z4052,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z184,Z1413,Z3542,Z184⟩,⟨(R (R Z564 u79 79) u107 107),Z1746,Z3895,(R (R Z564 u79 79) u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u111 (R u109 Z2315 109) 111),Z3985,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1191,(R u61 Z2918 61),Z4071,Z1191⟩⟩,⟨⟨Z305,Z1441,Z3620,Z305⟩,⟨Z619,(R (R Z1901 u103 103) u117 117),Z3914,Z619⟩,⟨Z951,Z2541,Z4014,Z951⟩,⟨Z1226,Z3071,Z4092,Z1226⟩⟩,⟨⟨(R Z404 u104 104),(R u126 (R u94 Z1535 94) 126),Z3721,(R Z404 u104 104)⟩,⟨(R (R Z749 u31 31) u47 47),Z2064,Z3943,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),(R (R Z2645 u119 119) u123 123),Z4034,(R u82 Z1007 82)⟩,⟨Z1286,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R Z4115 u107 107) u112 112),Z1286⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1390 u95 95) u123 123),Z3463,(R Z4153 u117 117)⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),Z3848,Z512⟩,⟨Z815,Z2223,(R (R Z3970 u79 79) u107 107),Z815⟩,⟨(R (R Z1153 u31 31) u55 55),(R u126 Z2794 126),Z4057,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1425,Z3561,(R u1 Z211 1)⟩,⟨Z595,Z1782,Z3900,Z595⟩,⟨(R u82 Z907 82),Z2342,Z3992,(R u82 Z907 82)⟩,⟨Z1202,Z2947,Z4075,Z1202⟩⟩,⟨⟨Z314,(R u61 Z1467 61),Z3637,Z314⟩,⟨(R u109 Z651 109),(R Z1955 u104 104),(R Z3919 u79 79),(R u109 Z651 109)⟩,⟨Z961,(R u98 (R u82 Z2583 82) 98),Z4020,Z961⟩,⟨Z1235,(R (R Z3096 u59 59) u64 64),Z4096,Z1235⟩⟩,⟨⟨(R u1 Z414 1),(R u94 Z1540 94),Z3747,(R u1 Z414 1)⟩,⟨Z781,(R u109 Z2096 109),Z3948,Z781⟩,⟨(R u82 Z1012 82),Z2664,(R Z4038 u103 103),(R u82 Z1012 82)⟩,⟨(R u18 Z1308 18),Z3324,(R Z4120 u107 107),(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u94 (R u82 Z1325 82) 94),Z3335,(R (R Z4136 u112 112) u117 117)⟩,⟨(R u1 Z426 1),(R u94 Z1547 94),Z3763,(R u1 Z426 1)⟩,⟨Z786,(R u34 Z2134 34),(R Z3956 u117 117),Z786⟩,⟨Z1063,Z2681,Z4044,Z1063⟩⟩,⟨⟨(R u65 Z117 65),Z1398,Z3489,(R Z4159 u117 117)⟩,⟨Z525,(R u98 (R u65 Z1695 65) 98),Z3861,Z525⟩,⟨(R u18 (R u1 Z836 1) 18),Z2233,(R Z3977 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u40 Z2878 40),Z4062,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1432,Z3591,(R u65 Z233 65)⟩,⟨Z609,(R u34 Z1815 34),Z3905,Z609⟩,⟨Z917,(R u109 Z2364 109),(R Z4000 u112 112),Z917⟩,⟨Z1215,Z2965,(R Z4081 u107 107),Z1215⟩⟩,⟨⟨Z329,Z1490,Z3686,Z329⟩,⟨(R u109 Z664 109),(R u40 Z2019 40),(R Z3929 u107 107),(R u109 Z664 109)⟩,⟨Z967,(R (R Z2615 u55 55) u59 59),Z4026,Z967⟩,⟨Z1265,(R (R Z3122 u123 123) u128 128),(R Z4106 u103 103),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1364 u31 31) u59 59),Z3437,Z4142⟩,⟨(R u65 Z447 65),(R (R (R Z1630 u30 30) u31 31) u64 64),Z3794,(R u65 Z447 65)⟩,⟨Z792,(R u98 Z2154 98),(R Z3963 u79 79),Z792⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2691,Z4048,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u65 Z128 65),Z1404,Z3505,Z4165⟩,⟨Z541,(R u98 Z1737 98),Z3868,Z541⟩,⟨(R u82 (R u65 Z864 65) 82),Z2269,Z3982,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1184,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4067 u103 103),Z1184⟩⟩,⟨⟨Z288,Z1438,Z3617,Z288⟩,⟨Z616,(R u98 Z1840 98),Z3911,Z616⟩,⟨Z948,Z2488,Z4009,Z948⟩,⟨Z1222,(R u126 Z2998 126),Z4088,Z1222⟩⟩,⟨⟨(R Z401 u104 104),(R u94 Z1529 94),Z3706,(R Z401 u104 104)⟩,⟨Z719,(R u40 Z2026 40),Z3938,Z719⟩,⟨(R u82 Z998 82),Z2624,Z4030,(R u82 Z998 82)⟩,⟨Z1280,(R u126 (R u94 Z3221 94) 126),(R Z4110 u103 103),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1375,Z3452,Z4146⟩,⟨Z486,(R (R Z1657 u95 95) u128 128),Z3830,Z486⟩,⟨Z796,(R (R Z2193 u47 47) u59 59),(R Z3967 u79 79),Z796⟩,⟨Z1129,Z2699,(R Z4053 u103 103),Z1129⟩⟩,⟨⟨Z185,Z1421,Z3543,Z185⟩,⟨Z565,Z1763,Z3896,Z565⟩,⟨(R u82 Z901 82),(R u111 (R u109 Z2317 109) 111),Z3986,(R u82 Z901 82)⟩,⟨Z1192,(R u61 Z2919 61),Z4072,Z1192⟩⟩,⟨⟨Z308,Z1446,Z3632,Z308⟩,⟨Z620,(R u40 (R u34 Z1916 34) 40),Z3915,Z620⟩,⟨Z952,(R u34 (R u18 Z2557 18) 34),Z4017,Z952⟩,⟨Z1227,(R (R Z3092 u59 59) u64 64),(R Z4093 u117 117),Z1227⟩⟩,⟨⟨(R Z405 u104 104),(R u126 (R u94 Z1536 94) 126),Z3722,(R Z405 u104 104)⟩,⟨Z777,Z2067,Z3944,Z777⟩,⟨(R u82 Z1008 82),(R (R Z2646 u119 119) u123 123),Z4035,(R u82 Z1008 82)⟩,⟨Z1288,Z3317,(R Z4116 u107 107),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1392 u95 95) u123 123),Z3464,Z4154⟩,⟨Z513,(R u34 (R u1 Z1669 1) 34),Z3849,Z513⟩,⟨Z820,Z2224,(R (R Z3972 u79 79) u112 112),Z820⟩,⟨(R (R Z1154 u31 31) u55 55),Z2795,Z4058,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),Z1426,Z3572,(R u65 Z221 65)⟩,⟨Z596,(R (R Z1794 u103 103) u107 107),Z3901,Z596⟩,⟨(R u82 Z909 82),Z2344,(R Z3993 u103 103),(R u82 Z909 82)⟩,⟨Z1211,(R (R Z2959 u123 123) u125 125),Z4076,Z1211⟩⟩,⟨⟨Z315,(R (R Z1468 u30 30) u31 31),Z3639,Z315⟩,⟨Z652,(R u40 Z1965 40),Z3922,Z652⟩,⟨Z962,(R u98 (R u82 Z2586 82) 98),Z4021,Z962⟩,⟨Z1248,Z3111,Z4098,Z1248⟩⟩,⟨⟨(R u1 Z417 1),(R u126 (R u94 Z1541 94) 126),Z3756,(R u1 Z417 1)⟩,⟨Z782,(R u109 Z2109 109),(R Z3949 u103 103),Z782⟩,⟨Z1021,Z2670,(R Z4039 u107 107),Z1021⟩,⟨(R u82 Z1316 82),Z3325,(R Z4121 u107 107),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 (R u82 Z1332 82) 94),Z3337,(R Z4137 u112 112)⟩,⟨(R u65 Z440 65),Z1606,Z3764,(R u65 Z440 65)⟩,⟨Z787,(R u34 Z2137 34),Z3957,Z787⟩,⟨(R Z1072 u117 117),Z2682,(R Z4045 u117 117),(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1400,Z3493,(R Z4160 u117 117)⟩,⟨Z529,(R u34 (R Z1729 u2 2) 34),Z3863,Z529⟩,⟨(R u18 (R u1 Z838 1) 18),Z2235,(R Z3978 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2881 u55 55) u64 64),Z4063,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1433,Z3613,(R u65 Z239 65)⟩,⟨Z610,(R u98 Z1827 98),(R Z3906 u103 103),Z610⟩,⟨Z922,(R u126 (R u109 Z2365 109) 126),Z4002,Z922⟩,⟨Z1216,(R Z2990 u62 62),(R Z4082 u107 107),Z1216⟩⟩,⟨⟨Z332,(R (R Z1499 u95 95) u125 125),Z3688,Z332⟩,⟨Z671,(R u40 Z2020 40),(R Z3931 u112 112),Z671⟩,⟨Z970,(R (R Z2616 u55 55) u59 59),Z4027,Z970⟩,⟨Z1268,(R u63 (R u61 Z3135 61) 63),(R Z4107 u103 103),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1366 u31 31) u59 59),Z3439,(R Z4143 u117 117)⟩,⟨(R u65 Z452 65),(R (R Z1631 u31 31) u64 64),Z3799,(R u65 Z452 65)⟩,⟨Z793,(R u98 Z2157 98),(R Z3964 u79 79),Z793⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2692,Z4050,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u65 Z129 65),Z1407,Z3536,(R u65 Z129 65)⟩,⟨Z546,(R u98 Z1742 98),Z3875,Z546⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2271 u107 107) u112 112),Z3983,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1187,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4068 u107 107),Z1187⟩⟩,⟨⟨(R Z298 u66 66),Z1439,Z3618,(R Z298 u66 66)⟩,⟨Z617,(R u98 Z1841 98),Z3912,Z617⟩,⟨Z949,(R Z2537 u117 117),Z4010,Z949⟩,⟨Z1224,(R u126 Z3003 126),Z4090,Z1224⟩⟩,⟨⟨(R Z402 u104 104),(R u126 (R u94 Z1530 94) 126),Z3716,(R Z402 u104 104)⟩,⟨(R (R Z747 u31 31) u47 47),(R u40 Z2029 40),(R Z3940 u79 79),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z999 82),(R (R Z2641 u119 119) u123 123),Z4031,(R u82 Z999 82)⟩,⟨Z1282,(R u126 (R u94 Z3222 94) 126),(R Z4111 u103 103),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1381,Z3460,Z4148⟩,⟨Z497,(R u34 (R u1 Z1663 1) 34),Z3832,Z497⟩,⟨Z797,(R (R Z2195 u47 47) u59 59),(R Z3968 u79 79),Z797⟩,⟨Z1135,Z2753,(R Z4054 u107 107),Z1135⟩⟩,⟨⟨(R u1 Z200 1),Z1423,Z3559,(R u1 Z200 1)⟩,⟨Z588,Z1764,(R Z3897 u79 79),Z588⟩,⟨(R u82 Z902 82),(R (R u109 Z2327 109) u125 125),Z3987,(R u82 Z902 82)⟩,⟨Z1197,(R u61 Z2931 61),Z4073,Z1197⟩⟩,⟨⟨Z309,Z1447,Z3633,Z309⟩,⟨Z621,(R u98 Z1937 98),Z3916,Z621⟩,⟨Z953,(R u34 (R u18 Z2561 18) 34),Z4018,Z953⟩,⟨Z1228,(R (R Z3093 u59 59) u64 64),(R Z4094 u117 117),Z1228⟩⟩,⟨⟨Z406,(R u94 Z1538 94),Z3724,Z406⟩,⟨Z778,Z2080,Z3945,Z778⟩,⟨(R u82 Z1009 82),Z2647,Z4036,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z3318,(R Z4117 u107 107),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1393 u95 95) u123 123),Z3465,Z4155⟩,⟨Z518,(R u98 (R u65 Z1689 65) 98),Z3854,Z518⟩,⟨(R (R Z826 u79 79) u112 112),Z2228,(R Z3974 u79 79),(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u126 Z2799 126),Z4059,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1428,Z3575,(R u65 Z226 65)⟩,⟨Z597,(R u40 (R u34 Z1800 34) 40),Z3902,Z597⟩,⟨(R u82 Z912 82),(R (R Z2354 u45 45) u62 62),(R Z3994 u103 103),(R u82 Z912 82)⟩,⟨Z1212,(R (R Z2960 u123 123) u125 125),Z4077,Z1212⟩⟩,⟨⟨Z317,(R u94 Z1478 94),Z3641,Z317⟩,⟨(R u109 Z653 109),(R (R Z1984 u47 47) u55 55),Z3923,(R u109 Z653 109)⟩,⟨Z963,(R u98 (R u82 Z2587 82) 98),(R Z4022 u103 103),Z963⟩,⟨Z1251,(R (R Z3118 u123 123) u128 128),Z4100,Z1251⟩⟩,⟨⟨(R u1 Z421 1),(R u126 (R u94 Z1542 94) 126),Z3758,(R u1 Z421 1)⟩,⟨Z783,Z2117,(R Z3950 u107 107),Z783⟩,⟨Z1023,Z2678,(R Z4041 u112 112),Z1023⟩,⟨(R u94 (R u82 Z1319 82) 94),Z3327,(R Z4122 u107 107),(R u94 (R u82 Z1319 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,Z3339,(R Z4138 u112 112)⟩,⟨(R u65 Z443 65),Z1623,Z3789,(R u65 Z443 65)⟩,⟨Z789,(R u98 Z2145 98),Z3958,Z789⟩,⟨(R Z1074 u117 117),Z2683,Z4046,(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1401,Z3495,Z4162⟩,⟨Z530,(R u98 Z1732 98),Z3864,Z530⟩,⟨(R u82 (R u65 Z859 65) 82),Z2242,(R Z3979 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4065,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1436,Z3614,Z275⟩,⟨Z612,(R u98 Z1828 98),(R Z3907 u107 107),Z612⟩,⟨Z935,(R u126 Z2375 126),(R Z4007 u117 117),Z935⟩,⟨Z1217,(R u126 Z2992 126),(R Z4085 u112 112),Z1217⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u94 Z1527 94),Z3697,(R (R Z352 u79 79) u103 103)⟩,⟨Z678,(R u40 Z2021 40),(R Z3935 u117 117),Z678⟩,⟨(R u18 Z985 18),(R (R Z2619 u55 55) u59 59),Z4028,(R u18 Z985 18)⟩,⟨Z1273,(R u63 (R u61 Z3137 61) 63),(R Z4108 u103 103),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1367 u31 31) u59 59),Z3445,(R Z4144 u117 117)⟩,⟨Z471,(R u94 Z1643 94),Z3823,Z471⟩,⟨Z794,(R u98 Z2158 98),(R Z3965 u79 79),Z794⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2693,Z4051,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u65 Z130 65),Z1412,Z3540,(R u65 Z130 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 (R Z1745 u66 66) 98),Z3881,(R (R Z560 u79 79) u107 107)⟩,⟨(R u18 Z891 18),(R u111 (R u109 Z2303 109) 111),Z3984,(R u18 Z891 18)⟩,⟨Z1190,Z2912,(R Z4070 u112 112),Z1190⟩⟩,⟨⟨Z300,Z1440,Z3619,Z300⟩,⟨Z618,Z1852,(R Z3913 u117 117),Z618⟩,⟨Z950,(R Z2539 u117 117),Z4012,Z950⟩,⟨Z1225,(R u126 Z3004 126),Z4091,Z1225⟩⟩,⟨⟨(R Z403 u104 104),(R u126 (R u94 Z1533 94) 126),Z3719,(R Z403 u104 104)⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 Z2031 40),Z3942,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),(R (R Z2642 u119 119) u123 123),Z4032,(R u82 Z1000 82)⟩,⟨Z1285,(R u126 (R u94 Z3223 94) 126),(R Z4112 u103 103),Z1285⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1389 u95 95) u123 123),Z3462,Z4150⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1666 1) 34),Z3847,(R Z510 u66 66)⟩,⟨Z814,(R (R Z2196 u47 47) u59 59),(R (R Z3969 u79 79) u103 103),Z814⟩,⟨(R (R Z1151 u31 31) u55 55),(R u126 Z2793 126),(R Z4056 u112 112),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1424,Z3560,(R u1 Z205 1)⟩,⟨Z590,Z1769,Z3899,Z590⟩,⟨(R u82 Z906 82),Z2329,Z3988,(R u82 Z906 82)⟩,⟨Z1200,Z2946,(R Z4074 u117 117),Z1200⟩⟩,⟨⟨Z310,(R u61 Z1466 61),Z3635,Z310⟩,⟨(R Z643 u45 45),(R u98 Z1950 98),Z3918,(R Z643 u45 45)⟩,⟨Z960,(R u98 (R u82 Z2577 82) 98),Z4019,Z960⟩,⟨Z1230,(R (R Z3094 u59 59) u64 64),Z4095,Z1230⟩⟩,⟨⟨(R u1 Z411 1),(R u126 (R u94 Z1539 94) 126),Z3745,(R u1 Z411 1)⟩,⟨Z780,(R Z2089 u45 45),Z3946,Z780⟩,⟨(R u82 Z1011 82),Z2652,Z4037,(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),Z3321,(R (R Z4119 u107 107) u117 117),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1394,Z3467,Z4156⟩,⟨Z519,(R u98 (R u65 Z1692 65) 98),Z3858,Z519⟩,⟨(R (R Z827 u79 79) u112 112),Z2229,(R Z3975 u79 79),(R (R Z827 u79 79) u112 112)⟩,⟨Z1156,(R Z2802 u117 117),(R Z4060 u117 117),Z1156⟩⟩,⟨⟨(R u65 Z231 65),Z1429,Z3578,(R u65 Z231 65)⟩,⟨Z598,(R u34 Z1802 34),Z3903,Z598⟩,⟨(R u82 Z914 82),(R u126 (R u109 Z2361 109) 126),(R Z3995 u107 107),(R u82 Z914 82)⟩,⟨Z1213,(R (R Z2961 u123 123) u125 125),(R Z4079 u103 103),Z1213⟩⟩,⟨⟨Z318,(R u94 Z1479 94),Z3642,Z318⟩,⟨(R u109 Z654 109),(R u40 Z2013 40),Z3924,(R u109 Z654 109)⟩,⟨Z964,Z2594,(R Z4023 u107 107),Z964⟩,⟨Z1260,(R (R Z3119 u123 123) u128 128),(R (R Z4103 u103 103) u107 107),Z1260⟩⟩,⟨⟨(R u1 Z423 1),(R u126 (R u94 Z1545 94) 126),Z3760,(R u1 Z423 1)⟩,⟨Z784,(R u34 Z2119 34),(R Z3952 u112 112),Z784⟩,⟨Z1051,Z2679,Z4042,Z1051⟩,⟨(R u82 Z1322 82),Z3328,(R Z4134 u112 112),(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
