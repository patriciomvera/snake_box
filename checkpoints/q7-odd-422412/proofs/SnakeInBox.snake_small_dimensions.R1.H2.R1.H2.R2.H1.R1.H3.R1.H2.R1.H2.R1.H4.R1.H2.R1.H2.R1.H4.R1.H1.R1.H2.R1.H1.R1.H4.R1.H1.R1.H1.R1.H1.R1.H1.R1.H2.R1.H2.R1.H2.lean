import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1639100 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139101174472861) (lf 3391851) (lf 9518817198302440800262)) (node (lf 100615582834823) (lf 981902380739747986) (lf 14630649946) (lf 100615582834823)) (node (lf 12416524455) (lf 860261) (lf 12416524455) (lf 12416524455)) (node (lf 8929061901273753084066) (lf 139104597278908) (lf 8929061901273753084066) (lf 8929061901273753084066))) (node (node (lf 9740205152083657170950) (lf 1745101) (lf 12214255632) (lf 9740205152083657170950)) (node (lf 6107389979) (lf 122610110881943) (lf 16241279088) (lf 6107389979)) (node (lf 129205167022219) (lf 131407546245323) (lf 129205167022219) (lf 129205167022219)) (node (lf 100617327796375) (lf 3457291) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1171471) (lf 6107521035) (lf 10469818396) (lf 1171471)) (node (lf 19193348118) (lf 1794139) (lf 19193348118) (lf 19193348118)) (node (lf 8707709976289488486540) (lf 16040935598) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12416622745) (lf 3522863) (lf 12416622745) (lf 12416622745))) (node (node (lf 12013756563) (lf 183623811153934) (lf 117660227125306) (lf 12013756563)) (node (lf 1876141) (lf 53332555816989) (lf 1876141) (lf 1876141)) (node (lf 106114751783085) (lf 16443662549) (lf 106114751783085) (lf 106114751783085)) (node (lf 103366643761306) (lf 3539279) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1204363) (lf 106115557105825) (lf 3482023) (lf 1204363)) (node (lf 118209782145159) (lf 14564368595) (lf 835680) (lf 118209782145159)) (node (lf 15637881001) (lf 2007269) (lf 15637881001) (lf 15637881001)) (node (lf 12685058227) (lf 1024113) (lf 12685058227) (lf 12685058227))) (node (node (lf 11476770955) (lf 6912925767) (lf 15704342544) (lf 11476770955)) (node (lf 120409073868939) (lf 999917878962077846) (lf 120409073868939) (lf 120409073868939)) (node (lf 1417261) (lf 1071986469458690250) (lf 1417261) (lf 1417261)) (node (lf 100617260679318) (lf 3375389) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3154255887) (lf 129206375243915) (lf 12483584058) (lf 3154255887)) (node (lf 106113677893785) (lf 122610379350219) (lf 106113677893785) (lf 106113677893785)) (node (lf 1360113478899384334) (lf 1990771) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 7084382990303170461848) (lf 3506487) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 46731190542357) (lf 6510223377) (lf 12483084346) (lf 46731190542357)) (node (lf 30239724216359) (lf 139103053766813) (lf 30239724216359) (lf 30239724216359)) (node (lf 32439284441139) (lf 9298262528114529304756) (lf 32439284441139) (lf 32439284441139)) (node (lf 68723570860061) (lf 3391835) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 2617319431) (lf 106115489988768) (lf 3252619) (lf 2617319431)) (node (lf 101715631349911) (lf 16443449557) (lf 16912449632) (lf 101715631349911)) (node (lf 58827831894059) (lf 1908841) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443187381) (lf 794689) (lf 16443187381) (lf 16443187381))) (node (node (lf 11476885643) (lf 7047028807) (lf 117657945423896) (lf 11476885643)) (node (lf 121506840682651) (lf 14564384981) (lf 121506840682651) (lf 121506840682651)) (node (lf 11879686315) (lf 1071985919098699946) (lf 11879686315) (lf 11879686315)) (node (lf 12416639157) (lf 3490079) (lf 12416639157) (lf 12416639157))) (node (node (lf 11678113930) (lf 1679437) (lf 1335408) (lf 11678113930)) (node (lf 1400995) (lf 121510733373595) (lf 1400995) (lf 1400995)) (node (lf 792729753094504590) (lf 1666395090623021106) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1414163272302936090) (lf 3473723) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 30238247673875) (lf 1728595) (lf 15369502784) (lf 30238247673875)) (node (lf 100616656707719) (lf 14967070935) (lf 100616656707719) (lf 100616656707719)) (node (lf 63225878470707) (lf 16376332472) (lf 63225878470707) (lf 63225878470707)) (node (lf 139101174472891) (lf 3375457) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 13355901063) (lf 811075) (lf 3416479) (lf 13355901063)) (node (lf 3959660571) (lf 1540279456911474710) (lf 16913309820) (lf 3959660571)) (node (lf 129205167038635) (lf 1925227) (lf 129205167038635) (lf 129205167038635)) (node (lf 1396146674501730326) (lf 3482023) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 15944059559947) (lf 15638143177) (lf 102265050841116) (lf 15944059559947)) (node (lf 6936696433977169445004) (lf 14564384921) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11879686285) (lf 1135037413930598572) (lf 11879686285) (lf 11879686285)) (node (lf 101717107875993) (lf 3408175) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 3422773267) (lf 15906480331) (lf 117659958689846) (lf 3422773267)) (node (lf 1384611) (lf 999920078253867162) (lf 1384611) (lf 1384611)) (node (lf 1071952929991475342) (lf 134156727894194) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103916399583387) (lf 3293509) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 30238247673863) (lf 102158438002440724053245970) (lf 917571) (lf 30238247673863)) (node (lf 1384489) (lf 63229100089443) (lf 1384489) (lf 1384489)) (node (lf 102816619585683) (lf 139104664395965) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115557138589) (lf 3424615) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1138823) (lf 9298023808194401697964) (lf 3441003) (lf 1138823)) (node (lf 118207768879239) (lf 1089988771796639890) (lf 138553095848026) (lf 118207768879239)) (node (lf 15637749927) (lf 1876195) (lf 15637749927) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 139104060407996) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 1138699) (lf 1876173) (lf 12482723856) (lf 1138699)) (node (lf 102814874558603) (lf 999917878962176198) (lf 16912449648) (lf 102814874558603)) (node (lf 6862972516324592599178) (lf 131407546245291) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101167352135846) (lf 3244301) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1140973575) (lf 7181262859) (lf 10469900316) (lf 1140973575)) (node (lf 19193348110) (lf 1558296054712647706) (lf 19193348110) (lf 19193348110)) (node (lf 1433647) (lf 7584194665) (lf 1433647) (lf 1433647)) (node (lf 106115288604825) (lf 3408183) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 14161240211) (lf 183623811121166) (lf 119859250413626) (lf 14161240211)) (node (lf 1876149) (lf 68725718605853) (lf 1876149) (lf 1876149)) (node (lf 106114751783081) (lf 139104664576181) (lf 106114751783081) (lf 106114751783081)) (node (lf 102816283967642) (lf 3162451) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1335435) (lf 106115288670369) (lf 3391859) (lf 1335435)) (node (lf 963853893275631750) (lf 14832804051) (lf 15704342624) (lf 963853893275631750)) (node (lf 1400875) (lf 1612345848116297766) (lf 1400875) (lf 1400875)) (node (lf 12148170901) (lf 1024097) (lf 12148170901) (lf 12148170901))) (node (node (lf 10403045515) (lf 6912794631) (lf 917520) (lf 10403045515)) (node (lf 981870491076804746) (lf 999917328870719638) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 3288703019) (lf 1071986469458690218) (lf 3288703019) (lf 3288703019)) (node (lf 1515577) (lf 3408159) (lf 1515577) (lf 1515577))) (node (node (lf 385039) (lf 129207314768011) (lf 786467) (lf 385039)) (node (lf 10805805208) (lf 122610379350171) (lf 10805805208) (lf 10805805208)) (node (lf 1360112928808026126) (lf 1666395641519816786) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1531963) (lf 3359035) (lf 1531963) (lf 1531963))) (node (node (lf 954862087250813074) (lf 7583965201) (lf 12483166266) (lf 954862087250813074)) (node (lf 30239724199943) (lf 139103053717661) (lf 30239724199943) (lf 30239724199943)) (node (lf 63225610018867) (lf 16443449529) (lf 63225610018867) (lf 63225610018867)) (node (lf 106115557187765) (lf 3490139) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 10134610055) (lf 106115221553312) (lf 3449251) (lf 10134610055)) (node (lf 119307817394327) (lf 14564368533) (lf 917605) (lf 119307817394327)) (node (lf 102816082665643) (lf 13282160193960214593576) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443220149) (lf 3162371) (lf 16443220149) (lf 16443220149))) (node (node (lf 13624369291) (lf 4899528713) (lf 10201333784) (lf 13624369291)) (node (lf 103914654638221) (lf 119311441764505) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992683) (lf 139104127639757) (lf 12684992683) (lf 12684992683)) (node (lf 106115288719529) (lf 3522847) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 11678113926) (lf 7315497035) (lf 16912769148) (lf 11678113926)) (node (lf 1466531) (lf 122610245066955) (lf 1466531) (lf 1466531)) (node (lf 1071953480082866342) (lf 134706483716275) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1414162721943142426) (lf 3506491) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 1677910023) (lf 63228026200147) (lf 12885819456) (lf 1677910023)) (node (lf 100617059360903) (lf 14967062742) (lf 100617059360903) (lf 100617059360903)) (node (lf 63225878437907) (lf 15571026104) (lf 63225878437907) (lf 63225878437907)) (node (lf 139100906021045) (lf 3490145) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 13356032135) (lf 11953940565911115726914) (lf 3383707) (lf 13356032135)) (node (lf 6107144219) (lf 1540279456911376406) (lf 917606) (lf 6107144219)) (node (lf 102816082649227) (lf 1630362445917470762) (lf 102816082649227) (lf 102816082649227)) (node (lf 1396146124410372118) (lf 3514795) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 24740957921293) (lf 1663051) (lf 117658213859356) (lf 24740957921293)) (node (lf 8117414157133615939724) (lf 14564368537) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 1067481769849749676) (lf 15906250925) (lf 15906250925)) (node (lf 12416639145) (lf 3440943) (lf 12416639145) (lf 12416639145))) (node (node (lf 10403111059) (lf 15906611405) (lf 12214599734) (lf 10403111059)) (node (lf 1417385) (lf 999920078253801626) (lf 1417385) (lf 1417385)) (node (lf 1450033) (lf 134156727763122) (lf 1450033) (lf 1450033)) (node (lf 102816351084699) (lf 3440975) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 47832447000599) (lf 133605361377491) (lf 14362083414) (lf 47832447000599)) (node (lf 2751782921) (lf 128658163130530) (lf 2751782921) (lf 2751782921)) (node (lf 133603213631667) (lf 139104127525053) (lf 133603213631667) (lf 133603213631667)) (node (lf 139101174472885) (lf 3457383) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 1204359) (lf 9298010295745849426076) (lf 3457387) (lf 1204359)) (node (lf 118209782161559) (lf 1089990970819895442) (lf 827488) (lf 118209782161559)) (node (lf 12416589993) (lf 1908965) (lf 12416589993) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 1958111) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 5033271307) (lf 1876181) (lf 786448) (lf 5033271307)) (node (lf 120409073885339) (lf 999917878962176150) (lf 120409073885339) (lf 120409073885339)) (node (lf 8633859947400709554314) (lf 130307900334251) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101167352135830) (lf 3457297) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 3154255887) (lf 129207314784459) (lf 138548935098396) (lf 3154255887)) (node (lf 19193315342) (lf 1558296054712582170) (lf 19193315342) (lf 19193315342)) (node (lf 1360113478899417126) (lf 7584194609) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 12953526441) (lf 3424567) (lf 12953526441) (lf 12953526441))) (node (node (lf 14161436819) (lf 6510223433) (lf 12483035194) (lf 14161436819)) (node (lf 1026919682631073954) (lf 139103053766869) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 97318457409704) (lf 16980549845) (lf 97318457409704) (lf 97318457409704)) (node (lf 1548349) (lf 3424599) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1335443) (lf 106115490054320) (lf 3424627) (lf 1335443)) (node (lf 1253401) (lf 16443416787) (lf 917600) (lf 1253401)) (node (lf 32438747504683) (lf 1612345848116068390) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443154611) (lf 925793) (lf 16443154611) (lf 16443154611))) (node (node (lf 11476787339) (lf 118210990497927) (lf 16912449552) (lf 11476787339)) (node (lf 1286173) (lf 1777753) (lf 1286173) (lf 1286173)) (node (lf 3020251149) (lf 1071986469458493610) (lf 3020251149) (lf 3020251149)) (node (lf 31339772813337) (lf 3440927) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 95667109314694) (lf 119860459298954) (lf 1335392) (lf 95667109314694)) (node (lf 811043) (lf 121510733439179) (lf 811043) (lf 811043)) (node (lf 97318524510375) (lf 1666395641519816754) (lf 97318524510375) (lf 97318524510375)) (node (lf 1414163272303001642) (lf 3391803) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 1237015) (lf 1712332) (lf 138550948364346) (lf 1237015)) (node (lf 56628540203047) (lf 139103053652125) (lf 56628540203047) (lf 56628540203047)) (node (lf 63225878454323) (lf 16376463576) (lf 63225878454323) (lf 63225878454323)) (node (lf 106115557187757) (lf 3539291) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 11208351879) (lf 614467) (lf 3187075) (lf 11208351879)) (node (lf 119307817394325) (lf 16443482325) (lf 1876080) (lf 119307817394325)) (node (lf 129204361732267) (lf 15638012073) (lf 129204361732267) (lf 129204361732267)) (node (lf 1396146674501828646) (lf 3227907) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 13624500363) (lf 14564270279) (lf 10201464856) (lf 13624500363)) (node (lf 121506840682637) (lf 14564384969) (lf 121506840682637) (lf 121506840682637)) (node (lf 15906218155) (lf 139104127639725) (lf 15906218155) (lf 15906218155)) (node (lf 106115288719513) (lf 3178789) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10035389090457605750796) (lf 5167996941) (lf 11677728814) (lf 10035389090457605750796)) (node (lf 1859747) (lf 122610245001371) (lf 1859747) (lf 1859747)) (node (lf 1071953480082866318) (lf 134706483585203) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 103916399648939) (lf 3522875) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 3691192343) (lf 63228026216531) (lf 138551351017536) (lf 3691192343)) (node (lf 6715398561535624495238) (lf 1585320401323098192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102816619602099) (lf 139104664527069) (lf 102816619602099) (lf 102816619602099)) (node (lf 139100906021037) (lf 3514795) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 13745036271623) (lf 1679561) (lf 10469212176) (lf 13745036271623)) (node (lf 50029725442067) (lf 122610110882003) (lf 15704391786) (lf 50029725442067)) (node (lf 129205167055019) (lf 1630361895557480490) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107957927) (lf 3547567) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 9887797121271134789642) (lf 6107537483) (lf 119857237147676) (lf 9887797121271134789642)) (node (lf 8117414155484147122316) (lf 14564270233) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 1135037413527748780) (lf 15906349229) (lf 15906349229)) (node (lf 106115288703129) (lf 3457327) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 12013723795) (lf 15906480269) (lf 12214730806) (lf 12013723795)) (node (lf 1482921) (lf 999919527894007962) (lf 1482921) (lf 1482921)) (node (lf 26941189333009) (lf 2007157) (lf 26941189333009) (lf 26941189333009)) (node (lf 103366643826858) (lf 3457359) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 5838921751) (lf 133605092909203) (lf 14362214486) (lf 5838921751)) (node (lf 7046832169) (lf 133056209641634) (lf 7046832169) (lf 7046832169)) (node (lf 133603213598867) (lf 139104597410012) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115557073053) (lf 3539303) (lf 106115557073053) (lf 106115557073053))))) (node (node (node (node (lf 1335431) (lf 106115557171361) (lf 3539307) (lf 1335431)) (node (lf 118209782145171) (lf 7852433491) (lf 1876064) (lf 118209782145171)) (node (lf 15637815465) (lf 1941733) (lf 15637815465) (lf 15637815465)) (node (lf 12416622771) (lf 1949918) (lf 12416622771) (lf 12416622771))) (node (node (lf 80396297311661228071944203) (lf 125358554317000) (lf 835600) (lf 80396297311661228071944203)) (node (lf 120409073868947) (lf 972895731106496662) (lf 120409073868947) (lf 120409073868947)) (node (lf 8633913990596238000266) (lf 131407411765419) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101167352037526) (lf 3490065) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 139279) (lf 120410282221707) (lf 11678277678) (lf 139279)) (node (lf 157231907782670) (lf 122610379350227) (lf 157231907782670) (lf 157231907782670)) (node (lf 1360113478899417102) (lf 7584161841) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 12953526425) (lf 3473719) (lf 12953526425) (lf 12953526425))) (node (node (lf 15944596496403) (lf 7584096337) (lf 15369453626) (lf 15944596496403)) (node (lf 1368103) (lf 139103053766861) (lf 1368103) (lf 1368103)) (node (lf 1466419) (lf 16980549813) (lf 1466419) (lf 1466419)) (node (lf 33539064504349) (lf 3359067) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 89070240874630) (lf 106115490054304) (lf 3506547) (lf 89070240874630)) (node (lf 101715094462613) (lf 14832836821) (lf 16241279072) (lf 101715094462613)) (node (lf 32438747488267) (lf 1612345298024710182) (lf 32438747488267) (lf 32438747488267)) (node (lf 12685090997) (lf 925761) (lf 12685090997) (lf 12685090997))) (node (node (lf 13624270987) (lf 13423403142) (lf 100065759117336) (lf 13624270987)) (node (lf 10478164998020038606868) (lf 53332287348761) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094042157) (lf 1062978719843958954) (lf 4094042157) (lf 4094042157)) (node (lf 106115288719541) (lf 3473695) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 9597698182) (lf 128656552321162) (lf 917539) (lf 9597698182)) (node (lf 1368227) (lf 121510733439131) (lf 1368227) (lf 1368227)) (node (lf 131403519221927) (lf 1666395641519685682) (lf 131403519221927) (lf 131403519221927)) (node (lf 1414163272303001626) (lf 3440955) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 1677910035) (lf 1712328) (lf 12885688384) (lf 1677910035)) (node (lf 100617059377319) (lf 995415378645057692) (lf 100617059377319) (lf 100617059377319)) (node (lf 32439284424723) (lf 16376463544) (lf 32439284424723) (lf 32439284424723)) (node (lf 106115557187741) (lf 3318163) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 11208417415) (lf 680003) (lf 3219847) (lf 11208417415)) (node (lf 1269787) (lf 1761367) (lf 16242221170) (lf 1269787)) (node (lf 102815948431499) (lf 128108407095464) (lf 102815948431499) (lf 102815948431499)) (node (lf 1396146674501828630) (lf 3449251) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 7453250302387237781643) (lf 15638012103) (lf 10940022812) (lf 7453250302387237781643)) (node (lf 121508719763613) (lf 119311441666201) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685025453) (lf 139104127393965) (lf 12685025453) (lf 12685025453)) (node (lf 12953526455) (lf 3195173) (lf 12953526455) (lf 12953526455))) (node (node (lf 10035389090457605750792) (lf 14832738507) (lf 11677859886) (lf 10035389090457605750792)) (node (lf 10773348927599370633250) (lf 999920078253867210) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1071953480082833550) (lf 134156727894226) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 103916399648923) (lf 3178821) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 5838675991) (lf 63228026183699) (lf 786499) (lf 5838675991)) (node (lf 783718705347707014) (lf 1859683) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 133603213615283) (lf 139104664527037) (lf 133603213615283) (lf 133603213615283)) (node (lf 139100906021021) (lf 3539297) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 40133852274697) (lf 1745097) (lf 1335312) (lf 40133852274697)) (node (lf 50031738724379) (lf 119311441748119) (lf 138554169589866) (lf 50031738724379)) (node (lf 129204361715851) (lf 131407546245347) (lf 129204361715851) (lf 129204361715851)) (node (lf 101717107957911) (lf 3211529) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 112160656171146) (lf 7181393995) (lf 10469769244) (lf 112160656171146)) (node (lf 157231907782670) (lf 977398781112287384) (lf 157231907782670) (lf 157231907782670)) (node (lf 15906218125) (lf 16040943791) (lf 15906218125) (lf 15906218125)) (node (lf 12953526453) (lf 3506479) (lf 12953526453) (lf 12953526453))) (node (node (lf 14161207443) (lf 8707854109071898132620) (lf 105565599039546) (lf 14161207443)) (node (lf 1482925) (lf 1810525) (lf 1482925) (lf 1482925)) (node (lf 62125695688721) (lf 16980549875) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366643826842) (lf 3490127) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 100615582834835) (lf 1089990970954121427) (lf 14630518874) (lf 100615582834835)) (node (lf 11879653543) (lf 827491) (lf 11879653543) (lf 11879653543)) (node (lf 6863008549520194945170) (lf 139104597409980) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 139101174472877) (lf 3309929) (lf 139101174472877) (lf 139101174472877))))))
set_option maxRecDepth 65536 in
private def p1639100 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1296212815f08a9 0xeea253c045028d 0x12a61fc83bb8826 0x89a255c02d0099) (w 0x106c1e542b7856e 0xfee1cc83fa8797 0x30c1d9c39d0765 0xe9e1fa83a6895b)) (q (w 0x512257c11d02b1 0x10241d744b181da 0x20c15444b3877a 0x12d605080c28107) (w 0xcb225bc111028d 0x30a25cc155005e 0x61c0bf44bb8966 0x4cc09a837e897b))) (q (q (w 0x130615c8372897f 0x11b2261c35f06b5 0x392262c47503de 0x7dc22f44c7837a) (w 0xfca22fc4c50402 0x10241ee43f387ea 0xf7e1fa83de87bb 0xe5c1e244c5877e)) (q (w 0xf9e20d83e6872f 0xf3220dc39b07a5 0x13261d583cd8832 0x3a20dc41b07d5) (w 0x1124007444d889a 0x131e0e184c68893 0xef2159c2b3056d 0xe6c1e442b78732)))) (q (q (q (w 0xdf20ccc3b10332 0xf921ccc3070612 0xf961d683bd8826 0xe5c1d644cb8536) (w 0xf061ce83c0899b 0x133e0ff81610421 0xec2268c2e7044d 0xae41b8439b8736)) (q (w 0x34406981dc8763 0xc1c184837e89a7 0x131e26984c709ab 0x114e24c845301c9) (w 0x77224cc35f06e1 0x134e0f6820d0262 0x77226bc1f103bd 0x136e0ef84d98062))) (q (q (w 0x73c26ec3cd0785 0xd7c1ac44df8336 0x138e20c83e889c3 0x98c272c3dd075d) (w 0xeee1dd83c489cf 0x3a1e2c4cb0189 0x26c23f4447888e 0x12cc06244cb887e)) (q (w 0x33c07b44e98292 0x11a404c844081ef 0xc14184836e8883 0x1fc0bc81a488d3) (w 0x4cc09e832c89d7 0x13be209840c89db 0x77a052c0a50195 0x52a278c187031e))))) (q (q (q (q (w 0x10541c943bb8776 0x35c00083b50727 0x13ce20c840a876b 0xf5227ac4190771) (w 0xc0c17e439d873a 0xbc19842fd81aa 0xa5417743d5805a 0x137626e819489ef)) (q (w 0x102a172c2e509a1 0xb3c0f0440b89ea 0x1016204840489a3 0x100227ac171039d) (w 0x13e61e184018832 0x100a27dc28d0505 0xf8a201c40d0826 0xe021f1c3d7082a))) (q (q (w 0x104c1fc440d83e2 0x104e147822687f3 0xda220ac033049d 0x13f61b683730322) (w 0xc5a0e4c1870391 0x13fe1b683710212 0x6a40d2810101ed 0x84c0c782108a03)) (q (w 0x41c983d68a07 0xcfc17d43938436 0x5a40b783b487af 0x36606c800e82d3) (w 0x782282c31106dd 0x4dc107450783da 0xc0c17d45098426 0xb9c12282da85f7)))) (q (q (q (w 0x20e15980828a17 0xace18a82b506d9 0x4261b6810906e1 0x143616e825705b1) (w 0xe4a20cc4190755 0xb5a11ec23d0482 0x312120c2d9082a 0x3021c9c197099a)) (q (w 0x32410744158142 0xfa620c83e88a1f 0x106611f809b0589 0x14460c6819303b9) (w 0xd62289c3330651 0x13340cb451582f6 0xa641f280c4899b 0x11541c684568533))) (q (q (w 0xa9e11782a687cb 0x6e607881b9034d 0x143a22bc1ef0a1d 0x8bc15145178402) (w 0xa8c00c82a48a33 0x146e0d582128033 0x146228ec2ad06e5 0x5c07b40198032)) (q (w 0x30228cc1a3034a 0x6dc0d3451f80fa 0x148e1af837c8a43 0xc5a292c0a103a5) (w 0x28416245278206 0xf661ec821a8a53 0xfaa10dc3e30435 0x2a416e43e387ea)))))) (q (q (q (q (q (w 0xca401a824c87d7 0x79410643f58656 0x14b602380c28a57 0x14be0d280170345) (w 0x14c602384e70185 0xbea299c1b706e1 0x34c0c242fb81aa 0x3d606780f4830b)) (q (w 0x60a1b4c30906d1 0x344091418381a6 0x49e06881268247 0x602092c0d10249) (w 0x34c0bf418181a6 0xcee183833a82ff 0xcf218bc305062d 0xc1c19c433d860e))) (q (q (w 0x12f606984bc8673 0xc4a1ebc0d507ad 0x85c13c43138602 0x6e604081b884f3) (w 0x211ec2150479 0xe840134001872a 0x35e1db80d6804f 0x9a1cac4090749)) (q (w 0x105c06b40278812 0x6208800081af 0x3a1d0c3ef07b1 0x35400740cf819e) (w 0x346068800e81ab 0x3a069c0d3001d 0x10dc00743a588a2 0x3e20f800e876f)))) (q (q (q (w 0x392003c00701c9 0x34072400b8016 0x39618183d6801b 0x73a1ebc1f1098d) (w 0x1c06943d9879a 0xc409243ef8016 0x1402f85008813 0x77c09981248823)) (q (w 0x105e004806303c6 0x30a1ecc3d90755 0xb8c20c441f89ca 0x10de02f828085c7) (w 0xd6a228c0650501 0x982263c16704e2 0x11c135841f883e 0x14d60f883828a03))) (q (q (w 0x8f2295c1ab0a55 0x56c28d423d84ee 0x146e00a80ce84ef 0x5921d0c3a107fd) (w 0xffe109820f026e 0x9e2208c0650821 0xbb4113421b8436 0x17c142427985d6)) (q (w 0x98202fc2a90546 0x7c40f045378476 0x14ee0b381968a73 0x14f609080a303c1) (w 0x14fe16d80630505 0x102220bc065082d 0x782204c1df0262 0xb6a2a0c1ed0232))))) (q (q (q (q (w 0x5ec0d14543849e 0x139627282608a8b 0x6122a3c1b70419 0x6a60d481a7030e) (w 0x152615a82b1044d 0x89a2a5c0310245 0xdc215dc2bd0576 0x14fc16b454d86d2)) (q (w 0x153e0e3820e8a7f 0xdca2a8c333044d 0x6c41b74553838e 0x914289455586ce) (w 0xcd40fa83828a27 0xd9c0f983808aaf 0xe0c0ec832e8ab3 0x766122850b0666))) (q (q (w 0x60a2adc2f1070d 0x15760ee81e100c2 0x766289838503b1 0xda2289c2fd065d) (w 0x3741b4455f8326 0x9cc11e4561862e 0x5ec08c81dc847b 0x158e172852284e7)) (q (w 0x3022b2c2fb06ad 0x96416b456780ea 0xb9c291456984b6 0xbc42b485488ad7) (w 0x8dc00c427b84f6 0xd041c345698546 0x152413d856a8adb 0xdfc0fb82ee84f7)))) (q (q (q (w 0xd622b5c35f0a46 0x832228c35708a2 0x41c18b456f83da 0x87c1b284fe8ae3) (w 0x15d619a837e8ae7 0x30a2bbc21f05dd 0x1f40624579812e 0x15f60db820e8af7)) (q (w 0x5fa2bfc2570825 0xd741a745818312 0x1dc13a82988b07 0x106e20d81d08533) (w 0xdc22c2c1670345 0x1d41c9458786ce 0x162e09d837e8b13 0xda22c6c15b0419))) (q (q (w 0x5922c7c36f0522 0xb0a2c8c0dd01be 0x46c0f04593813e 0x165e08581468b2b) (w 0x1666148828906ad 0xf122cdc1890701 0xa2421b43c580ee 0x5de0bb81dc8513)) (q (w 0x7720dec1bd041d 0x30a21bc1e100c2 0x158427f459d8136 0x6340c144fd89fa) (w 0x167e1e081468ac3 0x8ba2d0c05d01a5 0x8d615582a5046a 0xa9606880cf02b1))))))) (q (q (q (q (q (q (w 0x168e23281110915 0x69226ec4dd039d 0x3dc06e8101030a 0x96c17741018352) (w 0x108a0d4c38106fe 0x5c41a745a582be 0x16a60b881948b4f 0x86610c82ff0769)) (q (w 0xaa611c82370551 0xb6a17fc3790abd 0xfae1f582830516 0x12222afc0e70b09) (w 0xec1da458581da 0x19c05743b58072 0xd7c28a4067813a 0xcbc0ea817e813b))) (q (q (w 0xdf41bf82570312 0x75419745158666 0x16ae1be837f059a 0xb6a268c37b09a1) (w 0xe1a2d6c331070a 0x16b2169c32105a6 0x1346268838103ae 0x7541c382c70701)) (q (w 0x16ac16984d10646 0x8e4228836f097a 0x19428a82270a92 0x16641af835906ae) (w 0x5fc2d5856a85a7 0x166416980e3060e 0xd641ab80650a2a 0x7d41bf42d386be)))) (q (q (q (w 0x61c18283ef066a 0xdc4084836d097a 0xd641ab806505a6 0x96419842d386be) (w 0x161422d42598656 0x11ac04c844288a3 0xdb418284fe897b 0x13461338260860b)) (q (w 0x14560b18161000d 0x16ae0b1816107dd 0x119c00580070891 0x34406781528893) (w 0x9022d6c00b000e 0xac28d45af870a 0x112228dc15502a6 0x10dc28d4449801a))) (q (q (w 0x16b600685ac8a37 0xa1228dc51b03c1 0x7722d8c2cf0516 0x7d42ae45b3831e) (w 0x16de12d833a8b6b 0xcaa2dcc38106fe 0x61c2d945bb866a 0x16f607283588b67)) (q (w 0x93e16e850d049d 0x13c6278818303bd 0x16da286c35f06fd 0x16de1c0837f023a) (w 0x12ba0c8c1910b66 0x47419844af867e 0x17060e282128b7f 0x6460f58191041d))))) (q (q (q (q (w 0x55a2e1c1bf041d 0x16841c28013002e 0x149a2e2c1a70346 0x171e1b783710472) (w 0xa4410f852706e5 0x9ba148c5c706d2 0x832136c26d043a 0x149e0e2826f83e2)) (q (w 0xb122e4c1bb06e5 0x1411745cb847e 0xc6a02fc28500be 0x13140a4422f8222) (w 0x17360db856e898b 0x84a2e7c1b706e5 0x6122e8c1630366 0x7fc10645d380ca))) (q (q (w 0xb40a945d582c2 0x68c02e8184805b 0xcfc1c345d7834e 0x47e08f84b88bb3) (w 0x55a016c02d02ad 0xdca25cc1070206 0x83a11bc2a3046e 0xa22151c1c703de)) (q (w 0xa5417f4289853e 0x16c603185b085ff 0xfba151c0c90545 0x33410c43ef801a) (w 0x47e19f811e819b 0x86a10cc2b5046d 0x8942b94217842e 0x64606f81908437)))) (q (q (q (w 0x16ba112c4690b8d 0xc0294237867e 0xb9c0ec405180a2 0x76609a833a80a7) (w 0xc2a224c4670891 0x4d4093446785f2 0x832093c153005a 0xc1c1fa4573835e)) (q (w 0x1407b43f58446 0x8940d340f7830a 0xca401a8122830b 0x10c02b40358656) (w 0x16be13584248087 0x96619582590679 0x1454005800d0549 0x1392152c16102c6))) (q (q (w 0x77a05fc0bf047e 0x2140d2405b80b6 0x145609a81dc89cb 0x1c005800d01a9) (w 0x5d41f740d58606 0x176e00680ce8b8f 0xda22eec1610add 0x5341064369851a)) (q (w 0x17860b1820c8bbf 0xcc05545e3838a 0x13f221bc43703c2 0xcfc28d4295852a) (w 0x5ec0ee44fd823a 0xdc411c83168bcb 0x15c611c85708bcf 0xdc22f4c2d1086d)))))) (q (q (q (q (q (w 0x69a2f5c365051e 0x77200ac0150026 0xcfc1ea45ed82f2 0x21c0d243d5895e) (w 0x24c150808a8bdf 0x41c07f85cf034e 0x77c2a3820f0b8e 0x173e2c785ce8be3)) (q (w 0x3522f9c171032d 0x77a2fac1b10376 0x1c06845f783e6 0x20406545f9801a) (w 0x26421e45fb834e 0x17f606184b5087b 0xbe411784030699 0x102c0a2440382e2))) (q (q (w 0xd7c1b7440b869a 0x180611f847e8bff 0x65221ec0a10879 0xbe4076822f09f2) (w 0x7c40ee422f82e2 0x94c14383a089f3 0xd3411880fd0626 0xc2c187831d06a2)) (q (w 0xbe4088822f028a 0xf1c20283fb056e 0x5c40ca83c309e6 0x7c41bf40fd81da) (w 0x1f403a8430832b 0x34003844c845f 0x1dc22c42318016 0x12d2117c22f085e)))) (q (q (q (w 0x8c2129c1470966 0x7ec1074231890e 0x94e0228252850f 0x16ea187c0990acd) (w 0x97419e43138232 0xcf60db81a284bb 0x12321a8c04b09d1 0x165a1d0c4910712)) (q (w 0x1f423d43c7856e 0x9d42d343fb85e2 0x7740ce8152880b 0x14c19f854a885f) (w 0xd6a029c329065e 0x8a4131443182f6 0x106e20d82c484c7 0x116605080450185))) (q (q (w 0x10ea129c11104a5 0x1324063443b8132 0xd7c1c040c783a2 0x159e09d850c8a97) (w 0x165e08381050bfd 0x106209cc1390171 0xe3423d441987d2 0xf3427a45a788fa)) (q (w 0x14b604c852c8b77 0x43c07580e902d1 0x1940bf40e9821a 0x181625981468c07) (w 0x181e098813b0659 0x30c264c4c903a1 0x182e08881cc8c13 0xa46112818d0521))))) (q (q (q (q (w 0x932016c02d0b89 0x15c42ff45c5823e 0x8e413c45718932 0x183624c85ff0a96) (w 0x15562aa83670bcd 0x100418e45e781ba 0x6240c781a28c1f 0x184e02584b48c23)) (q (w 0x14fa30ac0ef0bad 0xe8a29fc3650642 0x99c21540018002 0x314259814a84cf) (w 0x11427443a38216 0x47402384288967 0x147a214c04b07ca 0xdc2266c07d099a))) (q (q (w 0xc541b946178576 0x160c1b84619844e 0x78410481548b07 0x18761c6842a8c37) (w 0x187e1c5838d0945 0xf92133c26904cd 0x12c21480970c36 0x10a62bd851f0082)) (q (w 0x186e2b781310a0d 0xdca310c61f0741 0x8e415f458f8b1e 0x188e1b8836f051e) (w 0x1dc312c04b0189 0x17e600585f88c4f 0x7061b381c106e1 0x18a6006800b0155)))) (q (q (q (w 0x77a28ac1f50a29 0xcaa315c3830596 0x18b61c280d50bf2 0x422317c3330575) (w 0xc0c06a82570576 0xd7c1c282d3065a 0x92c19646318a46 0x33c0d14633870a)) (q (w 0x18de003800b0c6b 0x12021a9c3530661 0x89a31cc4430136 0xe34239463b862a) (w 0xe3c24644738722 0x1062237c47308de 0x127402580c305c2 0xb8622186390902))) (q (q (w 0x78e2fc862903c5 0x106607684c504c5 0x1392314c38d08d5 0xe6c2ce463982ce) (w 0x7d408b81e08b3b 0xc00280aa8c7b 0x2c2e385f68c7f 0x78e1f781e28bef)) (q (w 0xdcc24c81030bad 0x18de1f786368c83 0x34231ac0d30c69 0x190e0ee84db0a5e) (w 0x52a1ddc3bb0335 0xb0a2afc1cd0abe 0xee2162c2c5047a 0x341db460f8c1e)))))))) (q (q (q (q (q (q (q (w 0xe921dbc00b000e 0x19160058007001a 0x11a41bb83330c2d 0xcac09980348c2f) (w 0x180c1ac4647870a 0x183c0a2460386ae 0x1806300811105f2 0xe0a307c21b0c31)) (q (w 0xe1419486470592 0x149608885248c33 0x119a324c1310bf1 0xe74292446781da) (w 0xbe411f831d080e 0xe3422e81710222 0x149602583ba880f 0x120417885a700fa))) (q (q (w 0x11ac0888171080e 0x101e1c6845d01da 0xb8420c82f108f9 0xa8c0ad804b04ce) (w 0x126c24e840704de 0x11bc1c6845d0942 0xd7420142e187ca 0xbcc30083b1068a)) (q (w 0x123422d80ed0582 0x11fc1fd85248583 0x3b408881710582 0x132c06142c188b6) (w 0x13a41df83fb0736 0xa8c0ad804b0292 0x3b4160846504de 0x122c247848908b6)))) (q (q (q (w 0x71c1f2846f05c2 0x12c2bd42a388de 0xa8e15186208583 0x8c2170c0990185) (w 0x26c28043458386 0x37418b43fb847e 0xd7c2ff82bd0c06 0x17f215ec1c70932)) (q (w 0xaf2201c4630096 0xaf6151846f05f6 0x101e0ff81fb01a9 0x149606f81fb0b71) (w 0xa8a2a7c1f10a9d 0xaf4237826f0ae2 0x127215ec46f038e 0x187a2bdc46b0222))) (q (q (w 0x12d423642bd857a 0x140c0ff834488db 0x6f21a2c2110426 0x90c01341bd83f6) (w 0x57407583b502d2 0x52c09781e702de 0xadc0e881d3028e 0x30c1d583af079a)) (q (w 0x10fc212804b0132 0x11dc22584850192 0x41c2ff40278222 0x119401383450386) (w 0x7fc2b340eb8916 0xd140de80eb0462 0x9e2458465004e 0x9c075c3890921))))) (q (q (q (q (w 0xa8c1f2846f091a 0x3aa013c2bd08b6 0xaf4246846f0a9e 0x10642444027804e) (w 0xfec23f82f108f6 0x122c24685af094a 0x1094064843f08b6 0x11bc013804b057a)) (q (w 0x17fc2eb402787ca 0x18da097c10701fe 0xe3424e415d801a 0x15ec25e860882d3) (w 0x12c0f2838d08d6 0x11bc01381b50a2e 0x12ec25b416f87ca 0x56c1c6846b097a))) (q (q (w 0x12c0b4816f041a 0x9c0da83e50a2e 0x4442af416f88de 0xebc15b83ab079a) (w 0x74e2d2846a837b 0x17c20b7c16f0c3d 0x2042d080a90c7a 0x13ac0f8864309aa)) (q (w 0x2141798243836a 0x186c1cd85788547 0x3fc0a485c7077e 0xa8c0d281a701ce) (w 0x9bc26a815b0096 0x9c0da83e503e2 0x5be30f816f08de 0xadc0f2858d096d)))) (q (q (q (w 0x10fa151c3af037a 0x6f415ec0c90a5a 0x8340f284250096 0x7420dec1b50426) (w 0x83c1e6809903ca 0x145c15e83b9087e 0x12424882a3096e 0x6f40ad84250712)) (q (w 0x11bc0da84650222 0xf94013848d0916 0x9bc07541bd82de 0xb2c29a40eb88de) (w 0x3fc118861b0276 0x11fc3108243034e 0x3ac212859107f6 0x12340de8457087e))) (q (q (w 0x9c0da816f0916 0xc1c323402788de 0x12842dd83aa81d7 0x117425e85ff0186) (w 0x12c083838d08d6 0x83c0f2821307fe 0x5be237851707ca 0xadc0dec5850291)) (q (w 0x12404c80c3075e 0x116c232843f084a 0x84c0ad851702de 0x17e20b7c46f07ca) (w 0x3543238259060e 0x5bc30f4243870a 0x18c20b7c16f0742 0x128408584990c5e)))))) (q (q (q (q (q (w 0xeac1e684f503a2 0x125422e84bd0186 0x7fc0fd838d08d6 0x324013820d03ca) (w 0x11bc1f2816f0096 0x73c0f380d6868b 0x8cc01080e9073e 0x51c096801101f6)) (q (w 0xadc02a80570292 0xeac1d783cd072a 0x10ac25e85310186 0x113c24984790886) (w 0x56c1c6846b08ba 0x12c064808d068a 0x11bc0b7826707ca 0x26411d85008023))) (q (q (w 0x46008861e8043 0xadc24684a50379 0x119421282bd075e 0x5bc025801108b6) (w 0x3a008c46f07ca 0xedc19883a50042 0x17e4003800d0016 0x112406a8035060e)) (q (w 0x95c27b400f870a 0x71c008402186fe 0xfd40f1401188de 0x125206bc0d5070a) (w 0x8c412c85f9071a 0x7c40f581ed01aa 0xb5421b40e9870a 0x5942a081190c0e)))) (q (q (q (w 0xe1422b80e9041a 0x71c008846f004e 0x7c430f40e988de 0x3ee23781f10742) (w 0x1304179412d8022 0xb541a9838082df 0x14e42ae81dd0596 0x10a423e41bd870a)) (q (w 0xefc1cd838d08ba 0xe140de810b028e 0x83c1f2804b0632 0x187c178820d02b6) (w 0x834083816f01ba 0x4407481c3025a 0xeba0f1c46f004e 0x188421481bd078e))) (q (q (w 0xbc40f1845b08f6 0x8340ad810702de 0x70c025812d041e 0xf9400880e901ba) (w 0x9c18c846f070a 0x35407583ee8023 0x1864183815c81d3 0x1462075c1fb080e)) (q (w 0x3ac121812d8312 0x9c00881b505e6 0x3a20b7c13708de 0x4dc0b784e50312) (w 0x11bc00881b5004e 0x3ae0ff80ea81d3 0x33a096c1b50259 0x6940d1852f00fe))))) (q (q (q (q (w 0x69c2fd85a080ff 0x108c04c841c82df 0x107a0dec4bd02be 0x131413041c38096) (w 0x5bc07381c3037a 0x13b4319823b00fe 0x4b4121813d0266 0x12c064838504ce)) (q (w 0x3ac1f280e90426 0x9c00881b505e6 0xbcc07583a108de 0x11bc0138011036a) (w 0x1094265850081d7 0x7fc11d861f091a 0x13940c4800f09da 0x84c06480eb05e2))) (q (q (w 0x440da838501d2 0x11b2007c46f004e 0xefc1cd84030716 0x3a602581490096) (w 0x10fc0f483d90bf9 0x3a423284cb0922 0x841c140e98096 0x3a40b2813b0c0e)) (q (w 0x13940d3816701ce 0xf941c282f3010a 0x8340ad850f004e 0x11bc00881b5001e) (w 0x3a621d84608043 0xf7c025826704c1 0x119415e842481d7 0x5241df839b01d6)))) (q (q (q (w 0x8ec03f816f01ce 0x4c409d86070c66 0x56c025802102ca 0x3c107850f041a) (w 0x6d4013838507ca 0x1462007c46f0022 0x354183832b03aa 0xe140f581ed02ba)) (q (w 0x46421b86068043 0xbcc272817501ae 0xd44223407f870a 0x14bc26d806d01ce) (w 0x188206bc1a50346 0x181a075c5c709aa 0x35c075854105aa 0x84106815b00fe))) (q (q (w 0xe1400784eb08ae 0x11bc00881b5004e 0x69c08184c0801f 0x3c0da82f3010a) (w 0x1882010c46f0022 0x92c06c407f8402 0x69c049864081af 0x185c19640eb81ba)) (q (w 0x52c08582610476 0x12b41d783e1056e 0x12c1c281bd0186 0x98c220412d84ce) (w 0xe6c1ef80c301d2 0x39c0968149077e 0xbc4025826701d6 0x3a606e80db040a))))))) (q (q (q (q (q (q (w 0x26429882290911 0x109423d843f0b5e 0x84c0748465091a 0x8403f82f1036a) (w 0x11bc013801107ca 0x1fc102812f001e 0x3c06d80dd036a 0x154a010c46f0022)) (q (w 0x41c07f81a70126 0x8403fc20f041a 0x11bc008800f036a 0x8340ea82588043) (w 0x5ec07f82fd04de 0xe1404284e5034e 0xda074c1b501b6 0x2a4090863304ba))) (q (q (w 0x35c06d81f101b2 0x6d427580e905e6 0x144010807f0372 0x9c00881b5001e) (w 0x136c055400f88de 0x188c1c0401183be 0x9e24a86448043 0x120201bc2290935)) (q (w 0xe0a028c46b0c26 0x6c42c3407f8162 0x35e2fc84f88157 0x173a06cc13b02c9) (w 0x37407f81070a8a 0x11a41f740e98366 0x166418a82be81d7 0xf12096c5ff0932)))) (q (q (q (w 0x11414c41338452 0x6e605880ca82df 0x69c155801b0469 0x7f410581388037) (w 0x6f623482908273 0x8e42a641c3834e 0x5d42e78317043e 0x32a0f1c1b70a32)) (q (w 0x1c2ed41e783de 0x162c2dc41e98016 0x126414483568417 0x7fc2ba421f86be) (w 0x8d61af82248467 0x68c28c80ff0419 0x69c07f85c68487 0x7c426a826f034a))) (q (q (w 0x96605081ce8497 0x3600680cf0679 0x97621c809b08c5 0x3de28c80f70bad) (w 0xa4621a82af08f9 0xb202dc05d00b5 0x6dc2e7402d870a 0xabe2f481e08557)) (q (w 0x150a029c33300a5 0x93c141828b0442 0xb2e09a85f8857b 0x49206bc3ef01ad) (w 0x6bc14342d58262 0x6942e9801a850f 0xc6612685128037 0x3ac003800b0019))))) (q (q (q (q (w 0x11a40f580e9000f 0x34a005c137036e 0x26c05f400d82f2 0x73c26385928137) (w 0x185205fc3cb07ce 0x58410640e981ba 0x6cc07440eb83fa 0xc1c1f7835881d3)) (q (w 0x4de119837f01aa 0x1162195c1fb0ae5 0x5340ee43318736 0x44c2fc414d8346) (w 0x5362e3814c868b 0xd4e0f081f50bed 0x45e1a981170bed 0x7840ef817901a1))) (q (q (w 0x104408040d18b2a 0xe2e0c6859a86a7 0x55c0ac81050689 0xe5618a85c882b3) (w 0x906120824705ad 0xd62123c29509fd 0x7261b881090392 0xa5618183070651)) (q (w 0xfa416bc0a10585 0x8fc20d4329882a 0xe7e1f485ca847f 0x8fa0bfc27d02fd) (w 0x8fe0e5849d0af6 0xd5c1ac81bf02fd 0x11fa13ec53306e2 0x8b404143598c26)))) (q (q (q (w 0x3060cc80c08107 0xc14116c21d0aed 0x16f40bf8356860b 0xbea0bfc38705f6) (w 0x6fc06a83a18466 0xd7c24c810904fa 0x9f631081cb08de 0x59c1dac2fb09c1)) (q (w 0x172c1f6839d039e 0xe76245843f013e 0x28412c84c70585 0x794239839c84b3) (w 0x9f41af828f0352 0x1592161c2df0c42 0x27c05f43b7853a 0x110c04f823e817f))) (q (q (w 0x87c0c2423f871a 0x14940bf81b705f6 0x8fc1f283b706be 0x72c16f839d0586) (w 0xd7c14781a903ca 0x12020bfc27d0c42 0x5fc11fc47f071a 0x8041c8847082ff)) (q (w 0xb0e13c848709aa 0x9f415a862102fe 0xf34271825882ff 0x9661f283590756) (w 0x42c0208075018d 0xb419684b908b6 0x8d412c85d9067e 0x27c0e285ff0ae2)))))) (q (q (q (q (q (w 0x8cc219843f0462 0xe3422140c786be 0xb5a05fc0bf04b3 0xeac03484e3042e) (w 0x14413280af00ce 0xe342498443086a 0xea41f880a105ea 0x1460e58349017e)) (q (w 0x1041e9859d0885 0x8d40ab81d1071a 0x2840e281630216 0x176419f862d065a) (w 0x7ec063805107ca 0xab414b846f0466 0x8fc0f282b906be 0x88c128825b04ae))) (q (q (w 0xa3c16f82ef0352 0x5fc13e862106be 0x188413e82b50586 0x109c076842080a3) (w 0x1a61cf80c280cf 0x62057c0b10421 0x116a05fc28b051e 0x1172063c45d071a)) (q (w 0x11920bfc49b01da 0x85e02881a98c52 0x130a0ccc1990c49 0x15241824251853a) (w 0x7c40ca84d504b6 0x18841af821708de 0x34c05180b884cb 0xaa4041808f0122)))) (q (q (q (w 0xe1428d800e8107 0x13840e4817d0106 0x82c0ec82fb027e 0x15241b6860d0b72) (w 0x20e1af81f709aa 0xcd419285b301a9 0x1834159808305a6 0x135413c835f05da)) (q (w 0x2bc29c408383ee 0x6fc09b82cb0416 0x9e430682b30106 0xbac0fb856b09aa) (w 0x85c1af826505da 0x7d413940838c42 0x126414481a4811f 0x10c417d808f0bea))) (q (q (w 0x6a41af809d02f6 0x14602886210106 0x14400c80bf00bd 0x20e1c684a08033) (w 0xeea047c15907c9 0xd84084409181da 0x7140df85ac813b 0x7c40df855c815f)) (q (w 0x13541a240b984de 0x7c429380b9037e 0x11c06240bf84de 0x4de154831681a7) (w 0x11409fc6050189 0x62c04a806a82b3 0xa405e80bb0526 0x28c00481e103be))))) (q (q (q (q (w 0x2ee0af84a6812b 0xaf20bec2af0a25 0x33a0c5c17903b6 0x69c0d280f302f2) (w 0x87c13d8498819f 0x104025808e8393 0x264266408f870a 0x63c1c041d982e2)) (q (w 0x9320fbc36706e2 0x5241f2421784ae 0x11c27380d2843f 0x1094129848a849b) (w 0x9962d9855c84a7 0x9ce07681710815 0x9fa126c07d0499 0xe54113405f80be))) (q (q (w 0x6ec077802c84f7 0xe14152815684fb 0x9fe0d985e082af 0x177413f814d0419) (w 0x146a071c0e303d6 0x53608981ed02c2 0x27213fc00f057d 0x8d40a942898b32)) (q (w 0x37c1b385b8851f 0xb3c03182808527 0x41432440638516 0x11ba082c211041e) (w 0x164410642818a12 0x171c2ea846e852f 0x3bc24a81dd033a 0x44c14985f8854b)))) (q (q (q (w 0x3bc24a82a5023a 0x7cc0fa8026854b 0x6920f9c0ef054a 0x12542e38027031e) (w 0x7b4237418f81de 0x6740de418f831e 0x63c07980d0833b 0x63c2f2819c81a3)) (q (w 0x6dc23740f383e6 0x77408980f2833b 0x33a079c18f0226 0x171c01384d90362) (w 0x63c077849501e6 0x177c2f640cf81a2 0x11bc067852081a3 0x5442d5846e819f))) (q (q (w 0x7840ee84950056 0x21c04483a481e7 0x3440c98026810f 0xe940d180ef044a) (w 0x6742ee80cf0b42 0x178c0ea815081a3 0x68c0ba85c70b56 0x34400280170026)) (q (w 0x67406784950bba 0xb8c24040d188de 0xda401684430482 0x14e42d581ef0946) (w 0xd3420783e308de 0xbf41ea849d05f2 0x46c00484950936 0x5d40b384a101a2))))))))) (q (q (q (q (q (q (q (q (w 0xbfc1ae81a303ae 0x32a0c7c19d0a8a 0x11bc0f785c10126 0x63c1b8836f020e) (w 0x11ba067c19d019e 0x125406785c70bba 0x3ca067c19d0346 0x344067811b0012)) (q (w 0x33e0ce81a302ea 0x17741128511004d 0x46c06780ef08de 0x84a067c19d01a2) (w 0x2e0db857d0016 0x10ba068c1af01c5 0x17740b0811303da 0x105c12740e3870a))) (q (q (w 0x60a053c009014e 0x77c16a81250b9a 0x151410240f383c2 0x114c2e880ef0192) (w 0x152413d411b836a 0x9b4045802f04be 0x4c02783390512 0x54c0a885d901ca)) (q (w 0x46c05980b704fa 0x80c2eb85d10b56 0x3bc0d3805d040a 0x91a027c46907de) (w 0xfac16d82dd053e 0x111418a809b0906 0xe3c23a845f0556 0x1684017842d04d6)))) (q (q (q (w 0x17403680410026 0x75c0bd81cb0946 0x54419f849f070a 0x5ec2c7810702a6) (w 0xfbc07781a7009e 0xe24067402f88d2 0xac29c81e2809f 0x15bc2ee8131009a)) (q (w 0x4c0ba817b07de 0x14e202ec19f08d2 0x1884255804d0056 0x13c01740138026) (w 0x58c2f1826f03aa 0x5d402e80db0026 0xcfc2df4013833e 0xbe277834c8057))) (q (q (w 0x11ba026c2a104fd 0x540d0817502ae 0x13e0cf8469001a 0xffc06c807f0195) (w 0x1760fa861b04de 0x15f203fc04b027d 0x5ec0f880f3014a 0x11bc310817502f2)) (q (w 0x224179804f0102 0x41c1f7409b801a 0xa6c189826f0a3a 0x11bc1d683bd0c42) (w 0x1b40ba82290c4a 0x5ec17e819f08d2 0x12241c6849a814b 0x2cc05285a68167))))) (q (q (q (q (w 0xf941c2809b0112 0xd02027c00d009e 0xc841be409b8286 0x29616c82db09f6) (w 0xa0c0f0832705b9 0x2942f5862306f2 0xdd41688512814b 0x14fc1c040b78c46)) (q (w 0x75c0ed80b70706 0xe1c310809b014a 0x2040cf817902f6 0x296006804f0112) (w 0x12bc2d5818b02a1 0xf940ba817902f6 0x67c00a81a108d2 0x294027800d0112))) (q (q (w 0x754106404f88de 0x160a052c5ab02a2 0xa641d582ad09e6 0x109413a8045018a) (w 0x123c23d843308fe 0xa440b7842a816f 0xe3421a848108fa 0x59c1f280b70106)) (q (w 0x2240bd804f00da 0x11bc23480a50102 0x67c0d0800d002a 0x22a006c17902ea) (w 0xa1200ac5490576 0x2941f2404f851a 0x6840ba81790026 0x4e237819f08d2)))) (q (q (q (w 0xe1c05e800f00d5 0xdcc18a834104f2 0xbb404a408188d2 0x16e41b28081002a) (w 0x45c0f080db0052 0x11a4001853d0146 0xd0409085128053 0xd02040c25704b6)) (q (w 0xe1c04083830666 0x5410e8221009a 0x9bc23740038006 0xcdc1f78015820e) (w 0x67c1b9846902ea 0x4ec2e6846e809b 0x50c001804d0676 0x5e400684690026))) (q (q (w 0xfba026c19f02f6 0x1342ab83330c76 0xdc41b283730706 0x4c0a181750006) (w 0x5ec0bc800d08d2 0x4840be404d833e 0x127403484808103 0x122c034847e8113)) (q (w 0x2a40258089071a 0x20416f81e1012e 0x11a4001837106ea 0x4c0a18029009a) (w 0x340bc8175033e 0x5408b402982f6 0xc1b9802903b6 0x11a4006817902f6)))))) (q (q (q (q (q (w 0x18840098143033e 0x3612485128007 0x1232001c0fb0005 0x70a009c2670b5e) (w 0x5d40bd83ef0376 0x5ec0f140158006 0x172014c0e301b6 0x38c00780db036e)) (q (w 0xc12540298052 0x7c426a83ef0366 0x52026c02902ea 0xa402681b708d2) (w 0x344077815c802b 0x2c0f382428053 0x11a42698029001e 0xa60db8015067a))) (q (q (w 0x16c1d2838d0899 0x14bc01481f109b6 0x5600a81b7034a 0xa61c2855b00a1) (w 0x58c07781b30059 0x6dc2ea8620805b 0x18440c98224809b 0x612034c20f00bb)) (q (w 0x2060d781a5031a 0xd9c15080930041 0x6bc10486210156 0x17410640218102) (w 0x6bc03481af0042 0x11a4016815c8043 0xb6010804d036e 0x84c016800f0195)))) (q (q (q (w 0x574097820d0402 0x18840db801508d2 0xadc05d8424809b 0x176088860b07a2) (w 0xebc30383dd0a6d 0x16bc0fe80d30a8e 0xe141ff80cb084a 0x12c24680db036e)) (q (w 0xbc423d807707ca 0x1a6016800f0866 0x73c1e9839b0c25 0x122c034847f0142) (w 0xf94246846500ba 0x188202ec015005a 0x138c29482df0706 0x184c30383ab0476))) (q (q (w 0x4ec0ad838504a6 0x5401683e508ca 0x1de02681e50a8e 0x11ec24582a30c4d) (w 0x1dc23f82f100d2 0x6dc1f28425008a 0x10cc00a8465009a 0x12ca034c02d001e)) (q (w 0x146203bc425094a 0x1740b3802d01b6 0x1760db804d00d2 0x5242408331077d) (w 0x175c02282e901ce 0x14341c1842b0196 0x7fc2a3815b0276 0xe34007862108d6))))) (q (q (q (q (w 0xb41f2805d0502 0x8402681b7002a 0x15f40f8800a802b 0xe2c05882ae8017) (w 0x860f884f90a72 0xb624684a509d1 0xa5a022c35f0415 0x179a026c1af03f2)) (q (w 0xc0d3405d835e 0x1a60db833d0007 0x68a040c0df0b69 0x5423740038006) (w 0x2261af8356802b 0x1552029c24500a5 0x18c1ad408b8362 0x2560f881df081a))) (q (q (w 0xc1c24b805106f9 0x135406b40978612 0x39c00140a383e2 0x56c2b8814901ee) (w 0x7fc2ea820d07ca 0x29606d80df036e 0x2a61c4838d0921 0xefc1ef85af04c5)) (q (w 0x2ae1c680a9014a 0x2de06e81b7025d 0x1b424c82ad0535 0x2ee0db81a70bae) (w 0xe1c07f814f02c9 0x2f60db800304de 0x522068c08b0461 0x39c07783e5094a)))) (q (q (q (w 0xf041de80bd0176 0x16bc13183e107b6 0x34406e80150452 0x2a605580a9071a) (w 0x7a40a480ef07c9 0x11a400340ab81ce 0xe342444007836e 0x22e06e808a8177)) (q (w 0x2f614380b7000d 0x2a405d40d38426 0x130407f81368153 0x188423d826f010a) (w 0x32c0db8003002a 0x8ac0664085871a 0x5cc011830d0616 0x18d41a3812b02da))) (q (q (w 0x5c07380ab091e 0x6940d18489046a 0x8c40b380f90bde 0x7940ff81cf03a2) (w 0x6dc23485470656 0x5e1c684650c42 0x5c05280b701a1 0xebc1e683f9056e)) (q (w 0xb8404c83ab075a 0xe34310846508f6 0x5e05680a9010a 0x84c14080bd0921) (w 0xe340db80170016 0x11c21240178712 0x6dc0694023871a 0x5e0118016810b))))))) (q (q (q (q (q (q (w 0xafa011c0470855 0x69c04982390392 0xbec24c85ff0b32 0x176400380e901de) (w 0x2960db84690baa 0x188a054c1c90259 0xc7c291856300a2 0xe1c11c83410152)) (q (w 0x175c1af84990bfe 0x2a60db8469034e 0x152404383a30019 0x3603681b708d2) (w 0xab4006813308f9 0x8740918318801b 0xafc004806105b2 0x69400d810106a6))) (q (q (w 0x17241c38341001a 0x40c1b2837706f2 0x39c112823501e2 0x8c0db84350152) (w 0x126c00a80a507ca 0x3600380b70a8e 0xf3423e8639039d 0xb8429883ab0452)) (q (w 0x3425e842b04ce 0x2dc24d854703ca 0x8c05681b7000e 0x3600b848d08d6) (w 0x83406c850d01ed 0x29400680db03fe 0x360458015036e 0x17405185790c35)))) (q (q (q (w 0x3fc0a483bf0736 0x9bc07383e502b6 0x8c0068003019e 0x87a001c017036e) (w 0x1882006c15b02c2 0x21431040038006 0xc005c00b0502 0x6dc0054003836e)) (q (w 0x6dc1b382248017 0x94000803c802f 0xf7c02a826104aa 0x6039806f074e) (w 0x341f2802d077e 0x3fc003812901d6 0x10cc106804702b6 0x32410084250b5e))) (q (q (w 0x11dc225843f002e 0xc0db838d0c42 0xd4200dc00b01ce 0x341f283bf0002) (w 0x3fc003812901d6 0x5c100820d02b6 0x12343108269008e 0x113c06484350856)) (q (w 0x2c00d844308f2 0x600181b701ce 0x175c10680d90a19 0x37c06d81ff0baa) (w 0x2a2005c069036e 0x175c00384990126 0x2c04281b7034e 0x96421f400780d2))))) (q (q (q (q (w 0xc003804d001b 0xe0008621002a 0x214001808b0149 0x1a400a86210016) (w 0x14541c140018002 0x13242fe400383ea 0x4f41f74007887a 0x2e270854b0a46)) (q (w 0x224005829d0211 0x188404b802906be 0x1622005c2f10692 0x6ac22d8433011e) (w 0x18840ff854a802b 0x5e00580d50052 0x6e2a5813d0a45 0x8e13084d10b5d))) (q (q (w 0x27200bc01708dd 0xacc2a840258562 0xa41af8523004a 0x5e00b800b0606) (w 0xbea012c0750331 0x2e310800b002e 0xa41c5825103ed 0x154a005c6210016)) (q (w 0xbec04440178576 0xb620c849a8053 0xf6024815f0831 0x972008c05b0021) (w 0x14ac27a4047887a 0xe5c1d583cd0be6 0xb3c177404d875a 0x16e1c083570516)))) (q (q (q (w 0x149a02ec1eb02ed 0x25402e83ef0b2e 0x1d420a406186be 0x7600e804280d3) (w 0x642021c5c30209 0x474015855d0042 0x20c24740218002 0x1b61c684348057)) (q (w 0x2ba037c00b070d 0x7c410684d5029a 0x13f41af85b880e7 0x18c044408383e2) (w 0xd5420640858a96 0x214283406380c6 0x7c407280830226 0xd8c2db407380e6))) (q (q (w 0x58c0b080a300ba 0x8202ec1f100e6 0x7c42dc82fd03e2 0x58c051836700ba) (w 0x8602e8001017e 0x17401081130101 0x5fc01240218002 0x54036838d08ba)) (q (w 0x6ac0f884d5014e 0x56010800107ca 0x83400a82f30ad9 0x1da00ac02103e2) (w 0x961f2838d08a2 0x12c22e817f0775 0x52012c3e5004a 0x59c06f81c70232)))))) (q (q (q (q (q (w 0x13c400280f509ae 0x7c40408131041a 0x1606d80210002 0xbca00ac06d0865) (w 0x464010856d0c56 0x140ed81f1026a 0x12fa002c0010102 0xe84044405d86be)) (q (w 0x141c0ee806306be 0x160f8800500ba 0x16e4169832500c1 0x1354000835f0a1a) (w 0x9202ec00503e2 0x32c05884d702ce 0x42c010822f0002 0x174000855d020a))) (q (q (w 0xd9c030c1f109aa 0x61c06c826e80c7 0x654010806101ba 0x6e4021406180c6) (w 0x135403081df03ba 0x42c03f404383e2 0xf940f885590aba 0x4010822f0002)) (q (w 0x28c293815b00ba 0x10e00280430ab2 0x116c212803d0919 0xf600984550912) (w 0x1574132859104dd 0xe1a030c1f10002 0x18e0218021001e 0x1644000805d0ab9)))) (q (q (q (w 0xf5c137802103e2 0xbd202ec0050086 0x167c16f83f70a3a 0x14d4009804b007a) (w 0x42c01882d50646 0x169c0b2810700ba 0x56c010800107ca 0x10c00283d704de)) (q (w 0x24424d403180c6 0xe3422e804b00fa 0x14e408583e50002 0x56202ec4d702ce) (w 0x17422d842500fa 0x42c0ad83e50002 0xf5c13780310a72 0x169c01080050086))) (q (q (w 0x15ec1c685a2800b 0xc630e84248043 0xb2021c1690915 0xb622e842b0092) (w 0xa4c10880450ab9 0x4010862103e2 0x16a02ec10b08de 0x152c12d80b105f6)) (q (w 0xa4c2ae835f0a1a 0x431081f10a72 0x174085805b88de 0x12a423340218042) (w 0x18e282805d8962 0x15742b0800905a9 0x11bc000820b0526 0x16440c0406d808a))))) (q (q (q (q (w 0x11bc000804500da 0x92036c6210286 0x31c0e3801500ea 0x59c01081430002) (w 0x96036846f041a 0x16040c080650051 0x11bc000862103e2 0x9601280298312)) (q (w 0xe5c25882770b51 0x7341e883cf056e 0x196076846f02e2 0x1b600a807509d1) (w 0x1ce237806f0009 0x8c203bc40909f1 0xc3a013c027071a 0x57c0bf407f8736))) (q (q (w 0x40a5814700ce 0xa4a033c02108de 0x7fc013408183f6 0x188423785c10422) (w 0x6ac1ae80628107 0x8541a180fd04e6 0xc04200831d0636 0x12c417c805d0772)) (q (w 0x56c01081a90166 0x9403b80450056 0xa9a022c46f0286 0x16c4008822d0c7e) (w 0x18ac001836b0162 0x135c1c38135097e 0x11bc00284f900e6 0x28402680688007)))) (q (q (q (w 0xbc411f801180ea 0x44237405d88de 0xac02e83868023 0x71c00a809b00de) (w 0xca411f406388de 0xe1c13882df058e 0xe4a037c4c30a96 0x1bc01581710096)) (q (w 0x6a403185a700f6 0x71c01380150006 0x8340d581c5037e 0x9423780450422) (w 0x406380430136 0x4063400388de 0x12c033404588de 0x5c40e683d1056e))) (q (q (w 0x841da802b0352 0xc0f881e5004a 0xe310804508de 0x9a010c315004d) (w 0xccc2094025837e 0xdbc1bf83810472 0x11bc0df81fb06ce 0x19e025806c80c7)) (q (w 0x1504036801103a5 0x6411680b10096 0x20c106838306d6 0x8fc06f81ff0466) (w 0xc31080b301da 0x2342378001018e 0x11bc0e280248033 0x9bc00881a8804b)))))))) (q (q (q (q (q (q (w 0x188411f8019004a 0x662378001018e 0x17a028c0510a45 0x15a410d81ff0042) (w 0x130415c81c1041a 0xac00c8015038e 0x66310846f00a2 0x1524106837706e1)) (q (w 0xc1c19a8333004a 0x1884001846f0032 0xdcc08380268033 0x942a480218b0e) (w 0xc18383350666 0x84310405f8c42 0x3340174021804a 0x1e403881ad079e))) (q (q (w 0x13740e7810d021e 0x27c0b8806509be 0x8240f8800d0352 0x3b431081e50402) (w 0xbe2378001018e 0xd2c02c816b0199 0xec11e82c5069e 0x154011801f0072)) (q (w 0x109400e804900ae 0xbd4242844b091a 0x13cc1d383df07e6 0x5141dc83bf09c6) (w 0xbb4197800d0216 0xbc1c182df0afe 0x41c009836f06ba 0xad4013801501f2)))) (q (q (q (w 0xab42a480630572 0x188401284690042 0x406380ed0006 0x7602f815b08de) (w 0x86400b806b0271 0xbbc113804f0ad2 0x95c00480330a92 0xe0c1b28513042e)) (q (w 0x3840ff82330262 0xac17e801d01be 0x2cc00c805f00a2 0x8fc001862108de) (w 0x8ec29481a88013 0xeac289806109c6 0x12c09f80c50216 0x18840a1838305be))) (q (q (w 0x406380750006 0x660ad801508de 0x7fc0f882fd0069 0x1884237805f0032) (w 0x3c1c2823f0006 0x66004800b0286 0x11c312804d0351 0x1d4310820103e2)) (q (w 0x542378001018e 0x7e08c80b8803b 0x834012805d0352 0x540158019003a) (w 0x50c004800f0016 0x11bc00080c70006 0x400f40098c42 0xf22005c23306be))))) (q (q (q (q (w 0x2c0d485a900fe 0xe0c01582e9001a 0x54119833506be 0x8340d581c7004a) (w 0xc05980ed0c42 0x11bc00080c70012 0x3e029850a8017 0x6623485490c1d)) (q (w 0xccc007856305f9 0x9c2348019043a 0x11bc0ff81fb004a 0x2417880030c42) (w 0x15a400b8066801f 0x840988513059a 0x143417282e7056a 0x2c0ad805f0706))) (q (q (w 0x2cc076800f09aa 0x4063800905e2 0x26001862108de 0x4c01e838d0059) (w 0x242d3814302b6 0x762005c46f0002 0x31c005820d0356 0x140d480010b4e)) (q (w 0x8cc1af802b0012 0xcd41c182e9001a 0x188423781ff0006 0x103c1f182d68017) (w 0x2c11f8275080a 0xd7c1c1802b05be 0x7fc119833506ba 0x42d38003018e)))) (q (q (q (w 0x188400480050352 0x26428f400b88de 0x8041fe800d0766 0xc4410680ed0616) (w 0x17fc2b880b305ee 0x169c063800305a6 0x2400281a90002 0x2c012846f0c42)) (q (w 0x169c16080c68007 0xe6c23780010012 0x169c03e819b0792 0x6a4001802b02e2) (w 0x31c3108009000a 0x2cc076846f0002 0xe2378001018e 0x5842f18293004d))) (q (q (w 0x16237800307ca 0xd2400880bf0351 0x4063800307ca 0x14ec261400988de) (w 0xca41d68271072e 0xb7c02d81a900d2 0xac1af854b097e 0x31c00a80750012)) (q (w 0x6ac2f18001004e 0x84410681c7037e 0x11bc00183e5000a 0x59c2de8126800b) (w 0x39c0cb835f0a1a 0x13406083970056 0x6a41878099075a 0x5403a81ab02c2)))))) (q (q (q (q (q (w 0x20401385d5038e 0x31c00183e50bc6 0x16a004c46f0002 0x2e00183e50226) (w 0x5541a78271046d 0x16241e1804109e6 0xcdc09a81710be6 0xe041c1802b06ba)) (q (w 0x2400682e90036 0x5403a800b0352 0x5842ea81ab038e 0x8fc0408027099e) (w 0x178c0008005018e 0x16237800307ca 0x31a004c5490b0d 0x11bc00085a7049a))) (q (q (w 0x169c1c6803704ce 0x16bc114824c8017 0x2cc018800b091a 0x31c19980090b4e) (w 0x9426a836706fe 0x9c2378001000a 0xc1f2846f0bc6 0x2d412b803e8013)) (q (w 0x50408f832d0706 0x133c0b08115066a 0xf94002833f0012 0x1a002c46f0006) (w 0x42c1b784b90082 0x95c2d681a9065a 0x7fc0f2822305ce 0xcfc0f881fb0402)))) (q (q (q (w 0xdec1bc800307ca 0x1e002846f040e 0x16b41b785eb0c75 0xde40fd81ff052a) (w 0x81c00183e5067e 0x26003800508de 0xf94002837b0b89 0xe1a003c0070006)) (q (w 0xcfc00480070592 0x92003c00307ca 0x1c109800503fe 0x12e42a9400788de) (w 0x542d380410572 0xf94187851f0186 0x31c1cd846f0006 0x80400680990002))) (q (q (w 0x11bc00281f10352 0xac085828e8013 0x241e984f503a2 0x31c0d4800d0132) (w 0x1c1cc85ad015e 0x8040ff81e50002 0x11bc00281f103f6 0x600183e5067e)) (q (w 0xf940008163004d 0x140fd81ff0006 0xec400a400188de 0xd7428f830f0b4e) (w 0xf3c1cd84ef069a 0x940f284f507a6 0xbe40b88201001a 0xed401580430166))))) (w 0x4002802903fe 0x804006809908de 0x6a4022846f000a 0x1884237800503e2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1639100 : (runProg 5 (evenMask 217) (s1639100,get4 s1639100 0) p1639100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h72 h79 h95 h97 h103 h112 h115 h120 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1639100 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1542,Z3803,(R (R u1 Z18 1) u2 2)⟩,⟨Z546,(R Z2112 u97 97),(R Z4129 u120 120),Z546⟩,⟨(R u82 Z998 82),(R u34 (R u18 Z2557 18) 34),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1283,(R (R Z3226 u125 125) u128 128),Z1283,Z1283⟩⟩,⟨⟨(R Z165 u2 2),(R u98 Z1739 98),(R Z3901 u72 72),(R Z165 u2 2)⟩,⟨(R u15 Z634 15),Z2203,(R Z4162 u120 120),(R u15 Z634 15)⟩,⟨Z1069,Z2729,Z1069,Z1069⟩,⟨Z1381,Z3366,Z1381,Z1381⟩⟩,⟨⟨Z300,(R u39 Z1867 39),(R Z3955 u115 115),Z300⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2276,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1126,(R (R (R Z2855 u103 103) u115 115) u120 120),Z1126,Z1126⟩,⟨(R u124 Z1436 124),Z3543,(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z4054,(R u65 Z449 65)⟩,⟨(R u82 Z912 82),Z2333,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1210,(R u124 Z2994 124),Z1210,Z1210⟩,⟨(R (R Z1497 u95 95) u125 125),Z3688,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1646,Z3830,(R u65 Z28 65)⟩,⟨Z558,(R u98 Z2145 98),(R (R Z4135 u112 112) u115 115),Z558⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R u64 (R u63 Z3266 63) 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u39 Z1763 39),(R Z3913 u72 72),(R u65 Z226 65)⟩,⟨Z664,(R Z2221 u123 123),Z664,Z664⟩,⟨Z1076,(R Z2747 u125 125),Z1076,Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),Z3451,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u39 Z310 39),Z1888,Z3986,(R u39 Z310 39)⟩,⟨Z815,Z2304,Z815,Z815⟩,⟨(R (R Z1154 u31 31) u55 55),Z2912,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1441,Z3578,Z1441,Z1441⟩⟩,⟨⟨Z472,(R u39 Z2020 39),(R Z4059 u115 115),Z472⟩,⟨Z922,Z2365,Z922,Z922⟩,⟨Z1236,Z3016,Z1236,Z1236⟩,⟨Z1510,Z3735,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1656 u95 95) u128 128),Z3854,(R u1 Z91 1)⟩,⟨Z597,(R u98 Z2157 98),(R Z4140 u112 112),Z597⟩,⟨Z1038,Z2647,Z1038,Z1038⟩,⟨(R u82 Z1329 82),(R u64 (R u63 Z3274 63) 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1802 34),Z3929,(R u65 Z237 65)⟩,⟨Z701,(R u124 Z2252 124),Z701,Z701⟩,⟨(R u82 Z1103 82),(R Z2752 u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u124 Z1424 124),Z3465,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1905,(R Z4010 u120 120),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2311,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2938 u59 59) u61 61),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3594,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z515,Z2064,Z4072,Z515⟩,⟨Z951,(R u127 Z2420 127),Z951,Z951⟩,⟨Z1248,(R (R u124 (R Z3120 u123 123) 124) u128 128),Z1248,Z1248⟩,⟨Z1530,Z3758,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1669 1) 34),Z3875,(R u65 Z129 65)⟩,⟨(R u15 Z621 15),(R (R Z2193 u47 47) u59 59),Z4152,(R u15 Z621 15)⟩,⟨Z1058,Z2700,Z1058,Z1058⟩,⟨(R (R Z1366 u31 31) u59 59),Z3335,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z249,(R u98 Z1839 98),Z3945,Z249⟩,⟨Z718,(R u124 Z2259 124),Z718,Z718⟩,⟨(R u82 Z1114 82),(R Z2801 u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1428,Z3538,Z1428,Z1428⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1937 98),Z4039,(R u1 Z423 1)⟩,⟨(R u82 Z901 82),(R Z2325 u125 125),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1181 u95 95),(R (R Z2960 u123 123) u125 125),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1481,Z3639,Z1481,Z1481⟩⟩,⟨⟨Z520,Z2088,(R Z4095 u120 120),Z520⟩,⟨Z970,Z2499,Z970,Z970⟩,⟨Z1273,Z3222,Z1273,Z1273⟩,⟨Z1538,Z3787,Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1548,Z3805,(R u65 Z24 65)⟩,⟨Z547,(R Z2114 u97 97),Z4132,Z547⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2577 82) 98),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1285,(R (R Z3227 u125 125) u128 128),Z1285,Z1285⟩⟩,⟨⟨Z194,(R u98 Z1740 98),(R Z3902 u72 72),Z194⟩,⟨Z652,(R Z2217 u123 123),(R Z4164 u120 120),Z652⟩,⟨Z1070,Z2730,Z1070,Z1070⟩,⟨(R (R Z1389 u95 95) u123 123),Z3375,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u39 Z307 39),(R u39 Z1868 39),(R Z3957 u120 120),(R u39 Z307 39)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z2299 u47 47) u61 61),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1129,(R u64 Z2870 64),Z1129,Z1129⟩,⟨Z1437,Z3574,Z1437,Z1437⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z4055,(R u65 Z450 65)⟩,⟨(R u82 Z914 82),Z2339,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1213,Z2998,Z1213,Z1213⟩,⟨(R (R Z1499 u95 95) u125 125),Z3697,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1649,Z3835,(R u65 Z29 65)⟩,⟨(R Z560 u79 79),(R u98 Z2148 98),(R Z4136 u112 112),(R Z560 u79 79)⟩,⟨Z1023,(R (R Z2616 u55 55) u59 59),Z1023,Z1023⟩,⟨(R u82 Z1322 82),(R u64 (R u63 Z3267 63) 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u39 Z1765 39),(R (R Z3914 u72 72) u120 120),(R u65 Z231 65)⟩,⟨(R Z666 u79 79),(R Z2222 u123 123),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u18 Z1077 18),(R Z2748 u125 125),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1394,Z3462,Z1394,Z1394⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1898,(R Z3999 u112 112),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z2306,(R (R (R Z825 u72 72) u79 79) u112 112),(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2933 u59 59) u61 61),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1447,Z3589,Z1447,Z1447⟩⟩,⟨⟨(R Z509 u66 66),(R u39 Z2021 39),(R Z4061 u120 120),(R Z509 u66 66)⟩,⟨Z934,Z2374,Z934,Z934⟩,⟨Z1239,(R u124 Z3113 124),Z1239,Z1239⟩,⟨Z1527,Z3739,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1657 u95 95) u128 128),Z3861,(R u65 Z125 65)⟩,⟨Z598,(R u98 Z2158 98),(R Z4145 u120 120),Z598⟩,⟨Z1051,(R Z2673 u60 60),Z1051,Z1051⟩,⟨(R u82 Z1332 82),Z3317,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1803 34),(R Z3931 u112 112),(R u65 Z238 65)⟩,⟨Z711,Z2253,Z711,Z711⟩,⟨(R u82 Z1107 82),Z2787,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1425,Z3467,Z1425,Z1425⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R u34 Z1911 34),Z4016,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2313,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1177 u95 95),Z2947,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3595,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z517 15),Z2070,(R Z4075 u120 120),(R u15 Z517 15)⟩,⟨Z960,(R (R (R Z2430 u79 79) u103 103) u112 112),Z960,Z960⟩,⟨Z1254,(R (R u124 (R Z3122 u123 123) 124) u128 128),Z1254,Z1254⟩,⟨Z1533,Z3762,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 (R Z1729 u2 2) 34),Z3881,(R u65 Z130 65)⟩,⟨(R u15 Z622 15),(R (R Z2195 u47 47) u59 59),(R (R Z4154 u115 115) u120 120),(R u15 Z622 15)⟩,⟨Z1063,(R (R Z2722 u55 55) u61 61),Z1063,Z1063⟩,⟨(R (R Z1367 u31 31) u59 59),Z3337,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z261,Z1852,Z3950,Z261⟩,⟨Z721,(R u124 Z2265 124),Z721,Z721⟩,⟨(R u82 Z1115 82),(R Z2802 u120 120),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u124 Z1429 124),Z3539,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1948 98),(R Z4041 u112 112),(R u65 Z443 65)⟩,⟨(R u82 Z906 82),(R Z2326 u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1182,(R (R Z2961 u123 123) u125 125),Z1182,Z1182⟩,⟨Z1490,Z3683,Z1490,Z1490⟩⟩,⟨⟨Z522,Z2102,(R Z4115 u112 112),Z522⟩,⟨(R u18 Z973 18),(R (R Z2537 u97 97) u115 115),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1274,Z3223,Z1274,Z1274⟩,⟨Z1539,Z3789,Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1551,Z3806,(R u65 Z25 65)⟩,⟨Z548,(R Z2115 u97 97),(R Z4133 u112 112),Z548⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1286,(R u127 Z3260 127),Z1286,Z1286⟩⟩,⟨⟨(R u1 Z201 1),(R u98 Z1742 98),(R (R Z3909 u72 72) u112 112),(R u1 Z201 1)⟩,⟨Z654,(R Z2219 u123 123),Z654,Z654⟩,⟨Z1072,Z2733,Z1072,Z1072⟩,⟨(R (R Z1390 u95 95) u123 123),Z3395,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z308 15),Z1886,Z3960,(R u15 Z308 15)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z2300 u47 47) u61 61),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u64 Z2874 64),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u124 Z1438 124),Z3575,(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨(R u65 Z452 65),(R u39 Z2016 39),(R Z4056 u112 112),(R u65 Z452 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2361,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1231 u72 72) u120 120),(R u124 Z3003 124),(R (R Z1231 u72 72) u120 120),(R (R Z1231 u72 72) u120 120)⟩,⟨Z1500,Z3719,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1654 u95 95) u128 128),Z3837,(R u65 Z31 65)⟩,⟨Z565,(R u98 Z2151 98),(R (R Z4137 u112 112) u120 120),Z565⟩,⟨Z1025,(R (R Z2619 u55 55) u59 59),Z1025,Z1025⟩,⟨(R u82 Z1323 82),(R u64 (R u63 Z3272 63) 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1781,(R Z3917 u72 72),(R u65 Z232 65)⟩,⟨Z671,Z2223,Z671,Z671⟩,⟨(R u18 Z1082 18),(R Z2750 u125 125),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1397,Z3463,Z1397,Z1397⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z1900 u97 97) u103 103),(R Z4000 u112 112),(R (R Z347 u72 72) u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2307,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1156,(R (R Z2934 u59 59) u61 61),Z1156,Z1156⟩,⟨(R (R Z1469 u31 31) u61 61),Z3591,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z512,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z4064,Z512⟩,⟨Z935,Z2375,Z935,Z935⟩,⟨Z1242,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z1242,Z1242⟩,⟨Z1528,Z3741,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1666 1) 34),Z3866,(R u65 Z126 65)⟩,⟨Z604,(R u98 Z2160 98),(R Z4146 u120 120),Z604⟩,⟨Z1053,(R u124 Z2693 124),Z1053,Z1053⟩,⟨(R (R Z1363 u31 31) u59 59),Z3321,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1827 98),(R Z3936 u120 120),(R u65 Z239 65)⟩,⟨Z712,(R u124 Z2257 124),Z712,Z712⟩,⟨(R u82 Z1109 82),Z2788,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1426,Z3488,Z1426,Z1426⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z1912 34),(R Z4025 u112 112),(R Z377 u16 16)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2317,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1179 u95 95),Z2948,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1478,Z3596,Z1478,Z1478⟩⟩,⟨⟨(R u15 Z518 15),Z2076,Z4078,(R u15 Z518 15)⟩,⟨Z964,(R (R Z2457 u16 16) u47 47),Z964,Z964⟩,⟨Z1262,Z3220,Z1262,Z1262⟩,⟨Z1535,Z3763,Z1535,Z1535⟩⟩⟩,⟨⟨⟨Z146,(R u98 Z1735 98),(R Z3896 u72 72),Z146⟩,⟨Z625,Z2197,(R Z4158 u120 120),Z625⟩,⟨Z1064,(R (R Z2726 u55 55) u61 61),Z1064,Z1064⟩,⟨Z1369,Z3339,Z1369,Z1369⟩⟩,⟨⟨(R Z272 u2 2),(R u39 Z1854 39),Z3951,(R Z272 u2 2)⟩,⟨Z722,(R u124 Z2269 124),Z722,Z722⟩,⟨(R u82 Z1120 82),(R Z2805 u120 120),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1432,Z3540,Z1432,Z1432⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1950 98),(R Z4046 u120 120),(R u65 Z446 65)⟩,⟨(R u82 Z907 82),(R Z2328 u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1188,Z2965,Z1188,Z1188⟩,⟨(R (R Z1495 u95 95) u125 125),Z3684,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z531 15),Z2106,(R Z4120 u120 120),(R u15 Z531 15)⟩,⟨(R u18 Z983 18),(R (R Z2538 u97 97) u115 115),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1280,(R (R Z3224 u125 125) u128 128),Z1280,Z1280⟩,⟨Z1540,Z3792,Z1540,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1644,Z3809,(R u65 Z26 65)⟩,⟨Z554,(R u34 Z2125 34),(R Z4134 u112 112),Z554⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z218,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3912 u72 72) u115 115),Z218⟩,⟨Z663,(R Z2220 u123 123),Z663,Z663⟩,⟨Z1074,Z2742,Z1074,Z1074⟩,⟨(R (R Z1392 u95 95) u123 123),Z3397,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1887,Z3982,(R u39 (R u15 Z309 15) 39)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2303,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u64 Z2877 64),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u124 Z1439 124),Z3577,(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨Z460,(R u39 Z2019 39),Z4058,Z460⟩,⟨Z917,Z2363,Z917,Z917⟩,⟨Z1235,(R u124 Z3004 124),Z1235,Z1235⟩,⟨Z1506,Z3733,Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1655 u95 95) u128 128),Z3840,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z594,(R u98 Z2154 98),(R Z4138 u112 112),Z594⟩,⟨Z1037,(R (R Z2620 u55 55) u59 59),Z1037,Z1037⟩,⟨(R u82 Z1325 82),(R u64 (R u63 Z3273 63) 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3923,(R u65 Z233 65)⟩,⟨(R Z694 u16 16),Z2230,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u18 Z1087 18),(R Z2751 u125 125),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1421,Z3464,Z1421,Z1421⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z1901 u97 97) u103 103),(R Z4009 u120 120),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2309,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1162,(R (R Z2935 u59 59) u61 61),Z1162,Z1162⟩,⟨(R (R Z1470 u31 31) u61 61),Z3593,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R Z4070 u112 112),(R u15 Z513 15)⟩,⟨Z948,(R Z2377 u112 112),Z948,Z948⟩,⟨Z1247,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z1247,Z1247⟩,⟨Z1529,Z3756,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1668 1) 34),Z3868,(R u65 Z128 65)⟩,⟨Z618,Z2170,Z4148,Z618⟩,⟨Z1057,(R (R Z2696 u115 115) u120 120),Z1057,Z1057⟩,⟨(R (R Z1364 u31 31) u59 59),Z3333,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z244,(R u98 Z1828 98),Z3942,Z244⟩,⟨Z713,Z2258,Z713,Z713⟩,⟨(R u82 Z1113 82),Z2799,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u124 Z1427 124),Z3489,(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1936 98),(R Z4030 u120 120),(R Z378 u16 16)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2323 u125 125),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1180 u95 95),(R (R Z2959 u123 123) u125 125),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1479,Z3632,Z1479,Z1479⟩⟩,⟨⟨(R u15 Z519 15),Z2083,(R Z4085 u112 112),(R u15 Z519 15)⟩,⟨(R Z966 u115 115),Z2488,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1268,Z3221,Z1268,Z1268⟩,⟨Z1536,Z3764,Z1536,Z1536⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z1736 98),(R Z3899 u72 72),Z159⟩,⟨Z628,Z2200,Z4161,Z628⟩,⟨Z1065,Z2727,Z1065,Z1065⟩,⟨Z1370,Z3352,Z1370,Z1370⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u39 Z1866 39),(R Z3952 u112 112),(R (R Z295 u66 66) u72 72)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R Z2271 u112 112),(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R u82 Z1121 82),(R u127 Z2847 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u124 Z1433 124),Z3542,(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨(R u65 Z447 65),Z1955,Z4050,(R u65 Z447 65)⟩,⟨(R u82 Z910 82),Z2329,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1192,(R u124 Z2992 124),Z1192,Z1192⟩,⟨(R (R Z1496 u95 95) u125 125),Z3686,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z541,(R Z2111 u97 97),(R Z4124 u112 112),Z541⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2551 18) 34),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1282,(R (R Z3225 u125 125) u128 128),Z1282,Z1282⟩,⟨Z1541,Z3799,Z1541,Z1541⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1639100 ok1639100)
