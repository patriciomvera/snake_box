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
private def s2569478 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1548469) (lf 106994141370980030466244642) (lf 10469900316)) (node (lf 5570453523) (lf 139101174472877) (lf 134156727894194) (lf 12483166266)) (node (lf 121506840682651) (lf 5436432455) (lf 3359007) (lf 138554706460786)) (node (lf 6862972516324592599178) (lf 53332287332377) (lf 3424615) (lf 6862972516324592599178))) (node (node (lf 13355835527) (lf 1581239) (lf 62129454243913) (lf 1335392)) (node (lf 47832447000599) (lf 680003) (lf 1024091) (lf 786499)) (node (lf 12886220956) (lf 1728595) (lf 3359031) (lf 12886220956)) (node (lf 1360113478899417102) (lf 6107586635) (lf 3187075) (lf 1360113478899417102))) (node (node (lf 13624254603) (lf 3959840811) (lf 131407411962027) (lf 117659421818926)) (node (lf 1253401) (lf 13423403142) (lf 139104664395965) (lf 14630518874)) (node (lf 1482925) (lf 1089990970819895442) (lf 3227973) (lf 1482925)) (node (lf 62125695688721) (lf 990912328639266970) (lf 1875984) (lf 62125695688721))) (node (node (lf 3154239499) (lf 35738221977629) (lf 16040943791) (lf 12214640694)) (node (lf 120407060603027) (lf 6107521035) (lf 3350935) (lf 15704342629)) (node (lf 2751782921) (lf 1540279456911376406) (lf 3473751) (lf 2751782921)) (node (lf 133602945179827) (lf 139103053766813) (lf 15369175064) (lf 133602945179827)))) (node (node (node (lf 1204363) (lf 170427993702438) (lf 827491) (lf 11678277678)) (node (lf 14161207443) (lf 7084401006900703232156) (lf 16443662549) (lf 117660629778496)) (node (lf 6936696433977169445004) (lf 183623811121166) (lf 3522847) (lf 6936696433977169445004)) (node (lf 7315234859) (lf 119311441764505) (lf 3228009) (lf 7315234859))) (node (node (lf 7305658333200028598407) (lf 12953493657) (lf 128108407095464) (lf 15704342563)) (node (lf 5838659591) (lf 1679561) (lf 942139) (lf 917571)) (node (lf 352291) (lf 50033618214931) (lf 3522871) (lf 352291)) (node (lf 131403384971407) (lf 122610379350219) (lf 3383707) (lf 131403384971407))) (node (node (lf 11476885643) (lf 103916399648939) (lf 1071986469458493610) (lf 15369355310)) (node (lf 10805780631) (lf 7047028807) (lf 139104597278908) (lf 128657491050586)) (node (lf 1368103) (lf 14564368595) (lf 3342663) (lf 1368103)) (node (lf 62126769446929) (lf 68725987057755) (lf 16241278992) (lf 62126769446929))) (node (node (lf 9597698182) (lf 95509714816837451367415836) (lf 1657386792527724592) (lf 12214730806)) (node (lf 120409073868947) (lf 129207314768011) (lf 3547567) (lf 16241279077)) (node (lf 1908905) (lf 122610110881943) (lf 3277145) (lf 1908905)) (node (lf 102816619585683) (lf 995415378645057692) (lf 133051108442136) (lf 102816619585683)))) (node (node (node (lf 1105927) (lf 12282388647) (lf 1908965) (lf 12483584058)) (node (lf 86321931657363) (lf 175926223011888) (lf 16980549845) (lf 15369502784)) (node (lf 8117414157133615890572) (lf 7583965261) (lf 3244331) (lf 8117414157133615890572)) (node (lf 15906218155) (lf 14564368537) (lf 3375473) (lf 15906218155))) (node (node (lf 1006739467) (lf 1581225) (lf 7181459531) (lf 16241279011)) (node (lf 118207768879251) (lf 1876173) (lf 13946297028757492023354) (lf 14362083414)) (node (lf 1400995) (lf 133605092925651) (lf 3375425) (lf 1400995)) (node (lf 1071953480082866318) (lf 121510733373595) (lf 11677319184) (lf 1071953480082866318))) (node (node (lf 112711552835723) (lf 103366643826858) (lf 68727060930637) (lf 133052584837166)) (node (lf 1946378251) (lf 15638012103) (lf 1949918) (lf 1876064)) (node (lf 100616656707719) (lf 16443449557) (lf 3440975) (lf 100616656707719)) (node (lf 105564995961000) (lf 53332555767837) (lf 95667712540696) (lf 105564995961000))) (node (node (lf 44533509398543) (lf 139101174472891) (lf 7718330419) (lf 12482797626)) (node (lf 1286173) (lf 6241755211) (lf 3490065) (lf 917606)) (node (lf 102816082665643) (lf 999917878962176150) (lf 3440993) (lf 102816082665643)) (node (lf 6863008549520194945170) (lf 14967070935) (lf 102265050841116) (lf 6863008549520194945170)))) (node (node (node (lf 2617368583) (lf 12953510069) (lf 1612345848116297766) (lf 14362001443)) (node (lf 47830433718291) (lf 12953559201) (lf 2007257) (lf 133053792796736)) (node (lf 19193315342) (lf 7583965201) (lf 3457327) (lf 19193315342)) (node (lf 15906349229) (lf 6241869907) (lf 3539313) (lf 15906349229))) (node (node (lf 5033287691) (lf 1531963) (lf 130307900334283) (lf 100067235512366)) (node (lf 118209782145159) (lf 5839069255) (lf 8389369917) (lf 128657222615126)) (node (lf 1417379) (lf 133605092909203) (lf 3522881) (lf 1417379)) (node (lf 35737416622125) (lf 120410684874907) (lf 548880) (lf 35737416622125))) (node (node (lf 3154255887) (lf 102816283967642) (lf 130307900154029) (lf 12214362166)) (node (lf 6107127819) (lf 1663051) (lf 3227907) (lf 16241279072)) (node (lf 819747502366670982) (lf 48934106587159) (lf 3277139) (lf 819747502366670982)) (node (lf 63225878470707) (lf 105181121517887267174711324) (lf 10201096216) (lf 63225878470707))) (node (node (lf 1812111379) (lf 139100906021037) (lf 134706483716275) (lf 12483076154)) (node (lf 51131384569877) (lf 15906480331) (lf 3522841) (lf 133056611369066)) (node (lf 102816082649227) (lf 1777753) (lf 3539297) (lf 102816082649227)) (node (lf 1482931) (lf 193520556802136) (lf 119857237147676) (lf 1482931))))) (node (node (node (node (lf 1138823) (lf 2007221) (lf 128658163130530) (lf 133051376877596)) (node (lf 14161191059) (lf 139101174472861) (lf 134156727763122) (lf 133053390143546)) (node (lf 103914386186389) (lf 5436399631) (lf 3440927) (lf 103914386186389)) (node (lf 8633859947400709554314) (lf 53332287234073) (lf 3457383) (lf 8633859947400709554314))) (node (node (lf 11208417415) (lf 12282306713) (lf 13282128667113555558440) (lf 1876003)) (node (lf 3691175955) (lf 811075) (lf 1024059) (lf 1876035)) (node (lf 12886220952) (lf 50033618231379) (lf 3424567) (lf 12886220952)) (node (lf 1360113478899384334) (lf 6107586587) (lf 3219847) (lf 1360113478899384334))) (node (node (lf 10403045515) (lf 3959840795) (lf 129207851638955) (lf 119858445107246)) (node (lf 1261056275853262868) (lf 14362927238) (lf 139104127525053) (lf 14630559834)) (node (lf 1876141) (lf 1744981) (lf 3260741) (lf 1876141)) (node (lf 62126769446957) (lf 999919527894007962) (lf 835600) (lf 62126769446957))) (node (node (lf 122887) (lf 68723839311925) (lf 16040935598) (lf 15369420854)) (node (lf 102814874558603) (lf 99740291233316286277107722) (lf 3449251) (lf 15705350250)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3490135) (lf 11879653543)) (node (lf 102816485367955) (lf 139103053717661) (lf 10201382936) (lf 102816485367955)))) (node (node (node (lf 1335435) (lf 170427993702422) (lf 860261) (lf 12214255651)) (node (lf 12013756563) (lf 9298023808193998979228) (lf 16443662517) (lf 119859653066816)) (node (lf 8117414157133615939732) (lf 183623408467982) (lf 3178789) (lf 8117414157133615939732)) (node (lf 11879686315) (lf 14564384969) (lf 3309929) (lf 11879686315))) (node (node (lf 9740205152083657170950) (lf 1581237) (lf 1925227) (lf 15704809578)) (node (lf 5838921751) (lf 1745097) (lf 876635) (lf 16241279043)) (node (lf 417827) (lf 63227757748243) (lf 3359035) (lf 417827)) (node (lf 792729753094504590) (lf 122610379350171) (lf 10200743952) (lf 792729753094504590))) (node (node (lf 13624369291) (lf 103916399648923) (lf 1062978719843958954) (lf 11677777966)) (node (lf 10805780629) (lf 7047159881) (lf 139104060407996) (lf 14630649946)) (node (lf 56628540203047) (lf 14832804051) (lf 3162443) (lf 56628540203047)) (node (lf 106114751783085) (lf 53332555816989) (lf 16912449552) (lf 106114751783085))) (node (node (lf 11678113930) (lf 106115557187765) (lf 1657386792259289136) (lf 133053121708086)) (node (lf 120409073868939) (lf 119860459298954) (lf 3383707) (lf 16242221170)) (node (lf 1400875) (lf 122609976631447) (lf 3244381) (lf 1400875)) (node (lf 133603213631667) (lf 1135028616763703452) (lf 138548666662936) (lf 133603213631667)))) (node (node (node (lf 1006706695) (lf 12282388631) (lf 1941733) (lf 12885426211)) (node (lf 954862087250813074) (lf 21475369020) (lf 16980549813) (lf 12885737536)) (node (lf 1812127759) (lf 6510223433) (lf 3309867) (lf 1812127759)) (node (lf 12685025453) (lf 14564270233) (lf 3457393) (lf 12685025453))) (node (node (lf 1812045835) (lf 1581209) (lf 131407546245347) (lf 16241680498)) (node (lf 100615582834823) (lf 1876181) (lf 2072701) (lf 14362124374)) (node (lf 1466531) (lf 133605361361107) (lf 3408193) (lf 1466531)) (node (lf 1071953480082833550) (lf 122610245066955) (lf 12214255632) (lf 1071953480082833550))) (node (node (lf 112711552966797) (lf 103366643826842) (lf 110016824868412175078228012) (lf 138550143057966)) (node (lf 3959660571) (lf 15638143177) (lf 3162371) (lf 835680)) (node (lf 100617059360903) (lf 16443482325) (lf 3457359) (lf 100617059360903)) (node (lf 105564995944616) (lf 68725987057741) (lf 100065759117336) (lf 105564995944616))) (node (node (lf 10035389090457605750796) (lf 103916399665309) (lf 7718199347) (lf 117660227125306)) (node (lf 33537051025429) (lf 7315497035) (lf 3522833) (lf 16241279078)) (node (lf 129204361732267) (lf 972895731106496662) (lf 3473761) (lf 129204361732267)) (node (lf 8929043885775664726162) (lf 14967062742) (lf 105563585773596) (lf 8929043885775664726162)))) (node (node (node (lf 2617434119) (lf 12282405017) (lf 1612345848116068390) (lf 14362632278)) (node (lf 1677910023) (lf 106115489988768) (lf 16376463576) (lf 138551351017536)) (node (lf 157231907782670) (lf 62128917192781) (lf 3506479) (lf 157231907782670)) (node (lf 15906218125) (lf 6241869899) (lf 3252619) (lf 15906218125))) (node (node (lf 2885902347) (lf 4094124083) (lf 130307900334251) (lf 102266258800686)) (node (lf 819738705199775878) (lf 6912925767) (lf 68726792364093) (lf 14362214486)) (node (lf 1417385) (lf 133605361344659) (lf 3547567) (lf 1417385)) (node (lf 35737416622121) (lf 999920078253867210) (lf 14362001424) (lf 35737416622121))) (node (node (lf 139279) (lf 1548349) (lf 139104127393965) (lf 117659958689846)) (node (lf 6107389979) (lf 6107537483) (lf 3285391) (lf 16912449632)) (node (lf 819750800901554310) (lf 48934106488855) (lf 3342675) (lf 819750800901554310)) (node (lf 63225610002451) (lf 139103053766869) (lf 117657945423896) (lf 63225610002451))) (node (node (lf 1812127763) (lf 139100906021021) (lf 134706483585203) (lf 15369453626)) (node (lf 10478164998020038606868) (lf 15906611405) (lf 3244315) (lf 138554169589866)) (node (lf 129205167055019) (lf 53332287348821) (lf 3228003) (lf 129205167055019)) (node (lf 12685058227) (lf 193520556802128) (lf 10469769244) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 16443220149) (lf 133056209641634) (lf 138548935098396)) (node (lf 10403111059) (lf 139100905971869) (lf 133605831098546) (lf 138550948364346)) (node (lf 121508719730843) (lf 183623811153990) (lf 3473695) (lf 121508719730843)) (node (lf 1417261) (lf 12691760790363645214744) (lf 3506535) (lf 1417261))) (node (node (lf 13355901063) (lf 1499305) (lf 13282160193960214593576) (lf 1335397)) (node (lf 5838659603) (lf 696397) (lf 942187) (lf 835651)) (node (lf 1335331) (lf 63227757764691) (lf 3473719) (lf 1335331)) (node (lf 1360112928808026126) (lf 6107521051) (lf 3309947) (lf 1360112928808026126))) (node (node (lf 11476787339) (lf 3959775259) (lf 1071986469458690250) (lf 11677728814)) (node (lf 1261056275853262856) (lf 1646665) (lf 139104597410012) (lf 15369715802)) (node (lf 1876149) (lf 6241853525) (lf 3293509) (lf 1876149)) (node (lf 35737416572945) (lf 1810525) (lf 15704342544) (lf 35737416572945))) (node (node (lf 3154239495) (lf 68723839311917) (lf 1657386792527921232) (lf 12214648886)) (node (lf 120407060603019) (lf 129207314784459) (lf 3482023) (lf 917605)) (node (lf 1384615) (lf 122610110882003) (lf 3539287) (lf 1384615)) (node (lf 133603213615283) (lf 139103053652125) (lf 128653061865496) (lf 133603213615283)))) (node (node (node (lf 1335443) (lf 170427993604118) (lf 893029) (lf 12215148598)) (node (lf 14161240211) (lf 1581121) (lf 139104664576213) (lf 12885688384)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3260709) (lf 8117414157133615939724)) (node (lf 12684992683) (lf 119311441666201) (lf 3244397) (lf 12684992683))) (node (node (lf 109962438312073) (lf 1482905) (lf 7315742795) (lf 917539)) (node (lf 84023517546404981246148614) (lf 1876169) (lf 876603) (lf 16912449603)) (node (lf 811043) (lf 102158438020455122562727954) (lf 3277117) (lf 811043)) (node (lf 1071953480082866342) (lf 121510733439179) (lf 10469212176) (lf 1071953480082866342))) (node (node (lf 13624500363) (lf 103916399583387) (lf 1071985919098699946) (lf 128654538260526)) (node (lf 1269787) (lf 5973286921) (lf 1139544861982818492) (lf 133055537627226)) (node (lf 56628540137479) (lf 16443416787) (lf 3342667) (lf 56628540137479)) (node (lf 106114751783081) (lf 68725718605853) (lf 85772107743256) (lf 106114751783081))) (node (node (lf 11678113926) (lf 106115557187757) (lf 1990771) (lf 138550679928886)) (node (lf 837755303000948874) (lf 128656552321162) (lf 3178761) (lf 16913309820)) (node (lf 90068884478223274941366282) (lf 999917878962176198) (lf 3318163) (lf 90068884478223274941366282)) (node (lf 133602945163411) (lf 1135028616763637916) (lf 95667980976156) (lf 133602945163411)))) (node (node (node (lf 2617319431) (lf 12282290327) (lf 2007269) (lf 12886237248)) (node (lf 1237015) (lf 175926223011888) (lf 9298262528114529304756) (lf 128655746220096)) (node (lf 19193348118) (lf 7584096337) (lf 3359023) (lf 19193348118)) (node (lf 11879686285) (lf 977398781112287384) (lf 3482023) (lf 11879686285))) (node (node (lf 2885787659) (lf 1384601) (lf 131407546245323) (lf 16912449571)) (node (lf 118207768879239) (lf 125358554317000) (lf 8389501021) (lf 15369683030)) (node (lf 1859747) (lf 133605361377491) (lf 3473729) (lf 1859747)) (node (lf 1071952929991475342) (lf 122610245066907) (lf 12482723856) (lf 1071952929991475342))) (node (node (lf 112161729912970) (lf 103366643761306) (lf 139104127639757) (lf 102266795671606)) (node (lf 6107144219) (lf 14564270217) (lf 3187075) (lf 15704342624)) (node (lf 819750800968704162) (lf 9003002018649834406036) (lf 3490127) (lf 819750800968704162)) (node (lf 1466419) (lf 53332555702301) (lf 102264782405656) (lf 1466419))) (node (node (lf 10035389090457605750792) (lf 139100906021045) (lf 63228563054643) (lf 119859250413626)) (node (lf 33537051025421) (lf 7315628109) (lf 3211543) (lf 16912449638)) (node (lf 102815948431499) (lf 999917878962077846) (lf 3490145) (lf 102815948431499)) (node (lf 1482805) (lf 53332555800657) (lf 10469531676) (lf 1482805)))) (node (node (node (lf 10134610055) (lf 1499317) (lf 1612345298024710182) (lf 14630469667)) (node (lf 3691192343) (lf 581699) (lf 1024115) (lf 14362001475)) (node (lf 106113677893785) (lf 62128917192777) (lf 3522863) (lf 106113677893785)) (node (lf 8707709976289488486540) (lf 51133398212635) (lf 3449251) (lf 8707709976289488486540))) (node (node (lf 5033385995) (lf 4094124075) (lf 130307900137643) (lf 105564793733166)) (node (lf 963853893275631750) (lf 98531217821732469624815622) (lf 139104664527069) (lf 133055269191766)) (node (lf 1482921) (lf 981902380739747986) (lf 3178821) (lf 1482921)) (node (lf 35737416622097) (lf 999920078253867162) (lf 14630469648) (lf 35737416622097))) (node (node (lf 3154255887) (lf 35738222026781) (lf 1067481769849749676) (lf 119858981978166)) (node (lf 85232590957988797898440714) (lf 7181279307) (lf 3293443) (lf 835685)) (node (lf 1384489) (lf 1540279456911474758) (lf 3359063) (lf 1384489)) (node (lf 92487031319405306755432466) (lf 139103053766861) (lf 119856968712216) (lf 92487031319405306755432466))) (node (node (lf 5570224147) (lf 139101174472885) (lf 133605898215603) (lf 12483084346)) (node (lf 10478164998020038606860) (lf 14832738445) (lf 3391773) (lf 16241279088)) (node (lf 129204361715851) (lf 53332287348809) (lf 3309923) (lf 129204361715851)) (node (lf 12148170901) (lf 193520556769360) (lf 15369207836) (lf 12148170901))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 1089999767986790562) (lf 11677319203)) (node (lf 12013723795) (lf 139100905906333) (lf 16980549875) (lf 12885450816)) (node (lf 121508719763613) (lf 183623811153934) (lf 3490079) (lf 121508719763613)) (node (lf 3020251149) (lf 14564384981) (lf 3539303) (lf 3020251149))) (node (node (lf 13356032135) (lf 1499289) (lf 15638012073) (lf 1335398)) (node (lf 3691175943) (lf 11953940565911115726914) (lf 942171) (lf 15704342595)) (node (lf 319523) (lf 47834460741651) (lf 3506487) (lf 319523)) (node (lf 97318524510351) (lf 122610379350227) (lf 3416479) (lf 97318524510351))) (node (node (lf 13624270987) (lf 11584825526706189451290) (lf 1071986469458690218) (lf 11677769774)) (node (lf 10268893333) (lf 5973286983) (lf 139104597409980) (lf 14630568026)) (node (lf 1026919682631073954) (lf 5973385237) (lf 3342661) (lf 1026919682631073954)) (node (lf 62126769446953) (lf 53332555817045) (lf 917520) (lf 62126769446953))) (node (node (lf 385039) (lf 68723839311901) (lf 1657386792527921200) (lf 128655075131446)) (node (lf 120409073885339) (lf 120410282221707) (lf 3514795) (lf 1876080)) (node (lf 1450153) (lf 122610110881991) (lf 3211609) (lf 1450153)) (node (lf 133602810945683) (lf 1135028616763703500) (lf 10201464856) (lf 133602810945683)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 1876195) (lf 12482723875)) (node (lf 14161436819) (lf 175926223011888) (lf 139104664576181) (lf 12885729344)) (node (lf 8117414155484147122316) (lf 6510223437) (lf 3326245) (lf 8117414155484147122316)) (node (lf 11611234445) (lf 14564384921) (lf 3285391) (lf 11611234445))) (node (node (lf 1138699) (lf 12953395353) (lf 59930564976683) (lf 1335408)) (node (lf 100615582834835) (lf 1745101) (lf 745531) (lf 119861129461846)) (node (lf 1368227) (lf 120410953392339) (lf 3350935) (lf 1368227)) (node (lf 8781442908838841073806) (lf 121510733439131) (lf 1335312) (lf 8781442908838841073806))) (node (node (lf 95118293049483) (lf 102816351084699) (lf 1941613) (lf 11677859886)) (node (lf 1946378259) (lf 14564270279) (lf 1958111) (lf 138553095848026)) (node (lf 100617059377319) (lf 14832836821) (lf 3359055) (lf 100617059377319)) (node (lf 105564995961004) (lf 68725987057749) (lf 10939990040) (lf 105564995961004))) (node (node (lf 95667109314694) (lf 106115557187741) (lf 7718330451) (lf 105565599039546)) (node (lf 981870491076804746) (lf 1679437) (lf 3457297) (lf 15704342630)) (node (lf 90068884532266470469812234) (lf 8191327264458147414166) (lf 3375457) (lf 90068884532266470469812234)) (node (lf 133603213598867) (lf 1135028616360984732) (lf 100066027552796) (lf 133603213598867)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 1612345848116297798) (lf 1335363)) (node (lf 1677910035) (lf 21475369008) (lf 2007273) (lf 12885819456)) (node (lf 19193348110) (lf 6510223377) (lf 3440943) (lf 19193348110)) (node (lf 15906250925) (lf 1794139) (lf 3506545) (lf 15906250925))) (node (node (lf 1812062219) (lf 864791196094234776) (lf 131407546245291) (lf 16912769148)) (node (lf 118209782145171) (lf 1630279) (lf 8389500989) (lf 14362132566)) (node (lf 10773348927599370633250) (lf 120410953375891) (lf 3506497) (lf 10773348927599370633250)) (node (lf 1450033) (lf 122610245001371) (lf 12885426192) (lf 1450033))) (node (node (lf 1171471) (lf 846779546229620890) (lf 139104127639725) (lf 105565330604086)) (node (lf 6107127827) (lf 15638012041) (lf 3195139) (lf 917600)) (node (lf 783718705347707014) (lf 1761367) (lf 3539279) (lf 783718705347707014)) (node (lf 63225610018867) (lf 68725987057693) (lf 105563317338136) (lf 63225610018867))) (node (node (lf 1204243) (lf 103916399599773) (lf 134706483716307) (lf 12483035194)) (node (lf 51129237069837) (lf 14832738507) (lf 3424537) (lf 15704391786)) (node (lf 129205167038635) (lf 999917328870719638) (lf 3514795) (lf 129205167038635)) (node (lf 4094074931) (lf 1585320401323098192) (lf 117658213859356) (lf 4094074931)))) (node (node (node (lf 11208351879) (lf 12953510057) (lf 1908841) (lf 14631067738)) (node (lf 5838675991) (lf 614467) (lf 1024107) (lf 14630469699)) (node (lf 10805805208) (lf 62128917192721) (lf 3277107) (lf 10805805208)) (node (lf 1433647) (lf 6241869851) (lf 3162491) (lf 1433647))) (node (node (lf 11476770955) (lf 4094124059) (lf 131407411962059) (lf 11677491246)) (node (lf 963870386017198226) (lf 118210990497927) (lf 139104664527037) (lf 138552827412566)) (node (lf 1876137) (lf 1089988771796639890) (lf 3195205) (lf 1876137)) (node (lf 62126769446959) (lf 999920078253801626) (lf 786448) (lf 62126769446959))) (node (node (lf 122891) (lf 68723839311931) (lf 1135037413527748780) (lf 12214599734)) (node (lf 102814874558611) (lf 7181393995) (lf 3326211) (lf 1876070)) (node (lf 3288670247) (lf 1540279456911474710) (lf 3424599) (lf 3288670247)) (node (lf 102816619602099) (lf 121510733389981) (lf 10201333784) (lf 102816619602099))) (node (node (lf 3422773267) (lf 106115557073053) (lf 134156727894226) (lf 128655343566906)) (node (lf 103914654638235) (lf 8707854109071898132620) (lf 3522845) (lf 16912449648)) (node (lf 129205167022219) (lf 53332287348761) (lf 3359079) (lf 129205167022219)) (node (lf 16443154611) (lf 1859683) (lf 128653330300956) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0e2df81c10c89 0x18f2382c40d08a5 0x16da383c1c10392 0x1c1e38385b1037e) (w 0x682384c3150609 0x16a42bf470b80b2 0x1c3e2d485008e1b 0x1c4e08a87118a62)) (q (w 0x14c228bc59d0a2d 0x13a429c47158b52 0xa5c27385368a73 0xe3415a47178a0e) (w 0x1c6e2d485148e33 0x15ba38ec59d0ae1 0x1c8608c871f8e1e 0x14aa391c5a90add))) (q (q (w 0x13942c1452b8b52 0x1c960b282168b07 0x142238ac7150a29 0x1ca608b872789d2) (w 0x114c2a0859b0b19 0x15dc2784453854e 0x6d2395c59709e3 0x5ac12a472d82f6)) (q (w 0x45c0d080cd0e5f 0x140627585010a2a 0x180228ac1bf052d 0x1412398c6cb0796) (w 0xdd2399c5190b2a 0x12b433a4735816a 0x36c08b47378956 0x4cc0f7800e8e73)))) (q (q (q (w 0x6c402384488e77 0x1cfe39981168e7b 0x27408c4741834a 0x1d160fc81f08e87) (w 0x1d1e0c68191098d 0x4623a4c4870905 0x1d3614a874b8e22 0x1d3e34d826f0d09)) (q (w 0x19ba3a8c229028d 0x1d3e3a7828304f6 0x15d23a9c61b001d 0x1d5e29b87558aee) (w 0x16542a9475987f6 0x15562bb85548aa7 0x138c291475b8a36 0x1d7e38f83fa8ebb))) (q (q (w 0x1d8607080e5001d 0x1d8e33a84a10d09 0x1d8630887610ce9 0x38c30fc61f001d) (w 0x1d863b080e701be 0x3a3b2c7590529 0x185400747678c6e 0x1886310800e8c2b)) (q (w 0x1d42308c611001d 0xe2438c4751845e 0x1c6619a836c8713 0x68c28cc4e50a31) (w 0x16a429047698a6a 0x8343b6c5310ed7 0x1dc627385268edf 0x13123b9c507041a))))) (q (q (q (q (w 0x157a3bac413082a 0x1de628187778b3a 0x16a42ae477b86c2 0x1dfe3ae85028efb) (w 0x1e062838771041d 0x1472306c60d001d 0x1ddc2a844e989d2 0x1e0e18483610a3b)) (q (w 0x1e1614081cb0535 0x15ba3c3c3dd0569 0x139c28347898efa 0x9ac0e6814689cf) (w 0x19cc35a861b0c82 0x18dc3a845078326 0x1e2e13682710dda 0x14340ee84db0a3d))) (q (q (w 0x1ad430d814683bb 0x147e29e82a689b7 0x186e098813304a1 0x1e362098415098d) (w 0x51a30dc61b0ea2 0x186c31bc6ed0c6e 0x143a3a8c229045e 0x6d2270c13709c2)) (q (w 0x1054240450f8086 0x94a3c8c40f0f1f 0x124128479384e2 0x1c6c2b7479584a6) (w 0x1e663ab82948f2f 0x85a3cdc33706e1 0x6b23cec12f0266 0x5ec224479f82f6)))) (q (q (q (w 0x1e8e24384808f43 0x153a3d2c7690529 0x1ea62b787a78b52 0x160420d47ab8612) (w 0x1eb6243849a8837 0xc243d7c5530a09 0x106e271841a8f63 0x148a271c5830ac1)) (q (w 0x1dec08c45178a2e 0x19fc25786c88a47 0x97430247378e6e 0x97434147b384be) (w 0x1c5c08c47b58c06 0x1ee63d881188f6f 0x133c0bc850f04a9 0x1eee304800e8a1f))) (q (q (w 0x1a223cec79d001d 0x105423f47838f06 0x1ccc08c47bd881e 0x4bc0ab47bf8346) (w 0x1f06272859282af 0x101e0258449080d 0x17ec36d83cd0d81 0x6340cc8448879b)) (q (w 0x1f160de82968f87 0x1b1a3e3c16502a9 0xdba3e4c65d0296 0x754128436f8712) (w 0x7e410082528f97 0x1f3e0b384da8f9b 0x134a28bc5170349 0x14c414a47d18b42)))))) (q (q (q (q (q (w 0x68438a82948fa7 0x135426980008fab 0x13ac290820a89a7 0x556097815489ab) (w 0x1072275c25b0e5d 0x103c20245218296 0x12c2264405826a 0x11c226472f8092)) (q (w 0x139429a4045808a 0xf6c3c344e58b26 0xf0a3c3c3bb0b27 0x82a3ebc0e9066e) (w 0x9523ecc2930eda 0x1642df47db875e 0x1f7e07483bc8fbb 0x1f8626582050989))) (q (q (w 0x1f8e0c681930361 0x132a3f2c34d067d 0x52c10447e7889e 0x152e2d0854a8fd3) (w 0x171a3f5c2710991 0x6fc3f6c64f037a 0x1c1c3f647ef833e 0x1fc619a83c28fdb)) (q (w 0xdda2c0c59d0b01 0xad23f9c023004e 0xbe417647f5869e 0x1fe602582ec8fef) (w 0xa223fdc1930511 0x4ec0e747fd83f6 0x7e411b41cf83a2 0x126c0b4842883a3)))) (q (q (q (w 0x1ffe0b281568853 0x173c0074801842e 0x200e3ae820a8b9f 0xa9c00087d10a79) (w 0x1f4623084028a7b 0x13e027827f0211 0x962402c1eb042d 0x9b412a480783d6)) (q (w 0x100e20784029013 0xfb23ccc79907f1 0xff21f5c3eb055e 0x15dc2cb43ed863e) (w 0x203619a83709017 0x203e1ee82e5077d 0x11fa1c4c3890e69 0xdfc1fc473586a6))) (q (q (w 0x109c1c5849a9023 0x5a60b4849a9027 0x20561bb82cf06e1 0x194a40bc0590b65) (w 0x77409b48198992 0x4543bc835e83bb 0x207638f83f89037 0xeec06683c5022a)) (q (w 0x207e19a83f10fe2 0x20861e182f70779 0x1212411c09f0229 0x664262482583d6) (w 0xef43fc83ba904f 0x82c3bf81188ff3 0x20ae13382929053 0xd84416c78907f9))))) (q (q (q (q (w 0x20c606d8114905f 0xc8e19483230a79 0x20ce0ff820504a1 0x45c41ac71f07f9) (w 0x20e602d8317106f 0x1dea41dc0d30229 0x20f6411809f06fe 0x15d241fc4550889)) (q (w 0x7ac240480b9016 0x108418e84649083 0x21163d483049087 0x1dc42b1484787fa) (w 0x1dfc10547718416 0x157c38e83f89093 0x4541d1835e8abf 0x14ec2d485090aba))) (q (q (w 0x2ac1d1c5790ade 0xd7c3bc81188a13 0x212e41a81148e3b 0x213624483870851) (w 0x452427c31508c9 0x5fc403477b8ef6 0x214e18a864e90a3 0x15f62be8401082d)) (q (w 0x10e442ac48908fd 0x2166257863a90af 0xf2c329827b0bd9 0x20661e488190792) (w 0x20f242dc39707e5 0x216c32183c1019a 0x174432082bb0c8a 0x21342148391069e)))) (q (q (q (w 0x213632586490912 0xfe240cc3c51031 0x151c15345098a12 0x217606681148a8f) (w 0x1132426c8571099 0x2064284485f87fe 0xe1c1b6450990b2 0x14241bc84289033)) (q (w 0x28441745098c92 0x18e4244850890c3 0x218e0f588588a13 0x142624186450a12) (w 0x15dc2b148658912 0x206443286408ac7 0x206642686430582 0x18ea432c2c106d9))) (q (q (w 0x3c07588678946 0x194c24186090116 0xf0c1dd83db06a6 0x206642b884d1032) (w 0x21a62bc85391055 0xdc2294c53b0a51 0xe1c435c36d004a 0x21be431848290db)) (q (w 0x1902438c4a10c85 0x2064246886d0a12 0x190c4388653109a 0x206643483f88a13) (w 0x82a434c6490851 0x21c631c886d8156 0xeec1a7835310d1 0x142642b8509109a))))))) (q (q (q (q (q (q (w 0x2136232880b07ed 0x219242bc24f0301 0xc54234486590d6 0x21ce250865290d3) (w 0x142415a887588aa 0x8940a348778c92 0x12442b48798916 0x17b242bc485089a)) (q (w 0x2ac425487b81ce 0x7ac433487d819a 0x10a41bc887d0c72 0x1904322864908f2) (w 0xdfc11a85d090ff 0x21e40a3863910fa 0x215c43f84830916 0xfc43208645062a))) (q (q (w 0x190c1dd83c1099e 0xbec17c860910ee 0x1154329864f08b2 0x14263248509056a) (w 0xad41a4834d0851 0x215e284864910ea 0x20b618a882d06b9 0x17442458235028d)) (q (w 0x21d61bc837f0852 0x192430482bb105a 0x193c32585090642 0x192419982b508b2) (w 0x215c32183350c82 0x452284c6450a12 0x1ddc1af482d8156 0x78424048578ae2)))) (q (q (q (w 0x150415341e18916 0x11fc24388728a83 0x21f6149863c90ef 0x18240f8887f84e2) (w 0x14dc43181fb04b6 0xf141fb85750aee 0x121c2628483098e 0xc5428484a10ca6)) (q (w 0x218e43283790c9e 0x96442580db0c75 0xddc04a8087010a 0xde443180050582) (w 0x193c2208865062a 0x121c262486390ee 0x218e43184d090ef 0xb041bb8095103d))) (q (q (w 0x18e2440c86506f2 0x207c04a809d100a 0x220425187f30c76 0xe3c2e8886506f2) (w 0xeec2c9865310ca 0xad4431864305ca 0x212a40fc6450c92 0xe3c06a85d1013a)) (q (w 0xf9421485ed06f2 0x1284329848710ee 0x121c43745ed8c92 0x17b431c84a10ca6) (w 0xfc43228643062a 0x192415a8509103e 0x1d7c42e45ed8c9e 0xf1418a80ab103f))))) (q (q (q (q (w 0x190c41082e50776 0x193c32482b50942 0x17b432286390c82 0x1c241d0835c90bb) (w 0x15bc2d4854f0aba 0x191415d831507ee 0xf142c983790c86 0x194c24388770852)) (q (w 0x17b4320864910ba 0xe8632585090c9e 0x1374210856d0af9 0xca400b80010646) (w 0xc241ae836105c2 0x16142a7855d0e12 0x15d42b785770b52 0xc8e18a82bb07ee))) (q (q (w 0x190441e82270ba1 0x192415a8821019a 0x190425086430576 0x19141d0864b0bda) (w 0x190c19186448653 0x10a41e2859306f2 0xe86329848710ee 0x191c303863f0652)) (q (w 0xbbc325842b08da 0x17b43208649056a 0x216a194c5090c9e 0xfda2aec3290bda) (w 0x21d42bac3610f12 0xf022bbc6490c12 0x15dc1e283d710f6 0x2ac251863b02ee)))) (q (q (q (w 0xaec32783150c86 0x21e424145778c96 0x18e443381eb02ee 0xb9432284490aee) (w 0xad4304855d0c86 0x14242f686410c92 0x19041d08329099e 0x191c303863f0bda)) (q (w 0x192c284842b08da 0x193c32482b505de 0xe862a282a68653 0xfea2a2c2e50775) (w 0x15de183855d8f52 0xe6c183457d80b6 0x21761c388648bdb 0xb6c2d4854f0e11))) (q (q (w 0xf241fb83230ade 0xde41a788770ca6 0x193c21482bb062a 0x192432386070c7e) (w 0x192c284842b08da 0x217432286410912 0xd3c1dd43238652 0xf0a2a7c43f0852)) (q (w 0x153c26845a981d6 0x11fc32483230c86 0x2162191c3290912 0x7ec0b4814704f2) (w 0x194c43b84c7069e 0x142432486090942 0x153e19484890906 0x20ba304c2810c79)))))) (q (q (q (q (q (w 0x21762e88859813e 0x10a418a83790722 0x192c15d86490c9e 0x190c1f886410c8a) (w 0xca424483230a9e 0x111402682ea8647 0x1c8c2bf4329888e 0x15fe13782528a9f)) (q (w 0x45a391c2bb0e11 0x1ec408b486380b6 0x4d420147b180b6 0x56e097815a8807) (w 0x7ca24ac4150929 0x4c40c041f38266 0x60e09881828303 0x7c20acc12f02b1))) (q (q (w 0x104c22e41f18266 0x117e209845e88bb 0x1fc23a2c1330e89 0xa343f647f187e2) (w 0x1f1e09787c6851b 0x5b23e8c1350fa1 0xa7415e416d8252 0xb8e14f82e2857b)) (q (w 0x108a0b7c12902dd 0x102c21244238816 0xcb6150832c884b 0x1d42096c12d0801) (w 0x4d420344018f16 0x1d461bf8860880f 0x226ec4dd0001 0x135c00044df89be)))) (q (q (q (w 0x626c800089af 0x4da26cc50b026d 0x14fc15341378a1a 0xa9e2a182a68a17) (w 0x12c2286c5a50961 0x169c27e44b18b3e 0x13de2ce84f689fb 0x13ca277c59509dd)) (q (w 0x14ec27c44f38a76 0x13fe29d84fe89f3 0x135a258c5a10961 0x168c28544d78b46) (w 0x14ee2cd857a8a17 0x229fc59b0b11 0x166c2a040018b36 0x4de2c781368a83))) (q (q (w 0x1372153c58f054d 0x15b41d044dd8ada 0x137e29784de8743 0x3a097c12f001d) (w 0x4940074135826a 0x4c6098800e824b 0x3a099c133001d 0x185c00741398272)) (q (w 0x150e312800e8a5f 0x3a2b6c627001d 0x18bc007457b8c66 0x163e315800e8b13) (w 0x51a007c5af001d 0x2c0a34007800e 0x3600681468017 0x4b620482a30259))))) (q (q (q (q (w 0x186a0a3c40f0fa1 0x124203440984e2 0x16561098744880f 0x166e00580070265) (w 0x20022cec25d0525 0x60a2cfc0050112 0x168612c8253031a 0x20b22d1c4e508d1)) (q (w 0xd2c39a45a581aa 0x12041a684848b4f 0x185e3d781168b5f 0x66422e461b8616) (w 0x99427046258992 0x18ae3e084688c4f 0xa52317c08f0679 0x1c3dd45a38b46))) (q (q (w 0xc1a319c00b001a 0x16c18c86178c2e 0x1e2e13884ca8e6b 0xa4a3e8c2b70609) (w 0x8c431947ed8a72 0x1322430c6490456 0x9ec2644867869a 0x1f463e8836c90df)) (q (w 0xd7a43ac09506e9 0x7c09748798142 0x162e1d0858a90f7 0xdc443580850f75) (w 0x21402587ba9103 0xdc443583bb077a 0x189631284c48f77 0x124426248838922)))) (q (q (q (w 0xc8416c83ba910b 0xa5c272846a910f 0x222e15d84169113 0x94a2cfc08f0b3d) (w 0x1924319488d83aa 0xf8c1f282b48c67 0x1234198847e911f 0xe400b84de891b)) (q (w 0xcb2448c309060a 0x224e1ae836100fa 0x1f419688910ab5 0xa9a03ec35d06c2) (w 0xc842ac8323058a 0x18fc323835d1126 0x15ac1ec455b8ca2 0xe417143d98a82))) (q (q (w 0x1eea2a0c309060a 0xfba2b5c3f1066a 0x15e23ddc7f101ca 0xaac3dd48938fda) (w 0xcd419182e90552 0x22560c681808f77 0xefa44bc0e50fe1 0x153244cc0eb05d2)) (q (w 0x9c412a489b9122 0x215e42b83f8913b 0xfda44fc25d0f31 0x154c2b883050736) (w 0x22861ae85610eee 0x954451c1fb03e5 0x1d7c08a48a584b2 0x22a623b84c6914f)))))))) (q (q (q (q (q (q (q (w 0x22ae0bf80e304a9 0xcfa454c8a90651 0x117a456c3bf011a 0x22be226844502ee) (w 0x9b4458c17704a9 0x22d617683be9167 0x1fe419f8009011a 0x152e2a5851e916f)) (q (w 0xafc1ba48b98a82 0x108e2c584229177 0x29619580a506c5 0x162e1c583870569) (w 0xfda45ec0490301 0xad245fc3cf06f6 0x230e1c988c18722 0x1f4616c83ad0fa1))) (q (q (w 0x18ca456c8ad0775 0x1f0c26548c58402 0x115415a48c788ae 0xff2465c4cb1193) (w 0x3841de48cd8eaa 0x20fe172883e919f 0x234622b82790995 0x234e24982750991)) (q (w 0x8942e887510c71 0xaec18a8751846a 0x16c2d848d58c82 0x192c46a864e8b63) (w 0x193446888d30c66 0x2356329863b0c8a 0x1154265824d0895 0x134246bc2e5101e)))) (q (q (q (w 0x22c0f948d987e2 0x237612888db84aa 0xa4a46fc437097e 0x132c12d85b10e96) (w 0x18e404e88d911be 0x8d4112863d0ba2 0x18cc46a816910c2 0x129432688d111a6)) (q (w 0x127432984a90c76 0x1194327474b8ca2 0x1d443194861883e 0x12f422581770ea3) (w 0xbcc430849b0926 0x18c26f854d0a82 0xc2405282d900be 0x181c31f82bb060a))) (q (q (w 0x15bc3be87a70c96 0x214c1fd85730f82 0x462430c3c50c9a 0xb441ba80950b62) (w 0x18e42d8874291ab 0x18cc11a82250ba2 0x124c25e844b02ee 0xfc43e888d50936)) (q (w 0x1c9c3d388610c82 0x214c1fd85790ade 0x10143a583c50b26 0x18ec32286430c92) (w 0x194c252864d0952 0x235a2d8c651093a 0x23043a5c83f099e 0xc5442c85d10726))))) (q (q (q (q (w 0x192c20282bb0c9e 0x1f461bc86490c82 0x162c430c4050e95 0x192a3e8c6490fa2) (w 0x190442c88c18576 0x214c1c9838b0ba2 0x16c41bc87d10b26 0x1294329863b0c9a)) (q (w 0x1924322849d0952 0x15322d8c6430ca2 0x17c03187d189be 0xaec05283090a82) (w 0x2356202844a814b 0x132a24ac2050929 0xfea46bc457050e 0x129c2d848e1862a))) (q (q (w 0x28431c45b18ca2 0x239624c848091c7 0x942473c2d106d9 0x1212474c1eb02ee) (w 0x164c43b48eb8676 0x1426324850911db 0x452477c80b07f5 0xbe41dd48f1813a)) (q (w 0xf7443b48f385f6 0x23de04a837691eb 0xcd41f888f30b15 0xdb4168886491e7) (w 0x23ee0f5825291f3 0xcd41f888e70b25 0x1932473c6490ad6 0xe2c19188fd893e)))) (q (q (q (w 0x16c42508643066a 0xc8c1c9885c91ff 0x210c2a5485d86f2 0x22fc17884b50a82) (w 0x1f042b8872307ee 0xd742b087770aa6 0x191c18a885d0642 0x12841bc86450c7e)) (q (w 0x16c432582bb0856 0x120a2b8c8ff0c82 0x193a42ec48b03ca 0x15c632988fd0ae2) (w 0x14e4257887f0c75 0xf1412d83f90af2 0x142443b84c70c86 0x19242c5838b08aa))) (q (q (w 0x15c424383790c8a 0x7ac471487f8b62 0xc8c24183930ba2 0x18ec1cc85750642) (w 0xaec1bc84af1142 0x121c32288530c96 0x21fc32085b10ae2 0x153415285408647)) (q (w 0x1e9c3be889100fa 0xfdc2ba856f0132 0x115c10087508133 0x2641e288770992) (w 0x214c2e8864b0576 0xc8c32185090726 0x18fc215887f0c82 0xde4322846d0c0e)))))) (q (q (q (q (q (w 0x2662d88571090e 0x1932191c46309a1 0x23d2284c0990956 0x21c23a8c58b11e6) (w 0x12b431d81d503d6 0xc841ae85650a52 0x100c15d847f0902 0x190c3a886410c96)) (q (w 0x121c04c864d0a12 0x16c432483790ae2 0xc542ae87088133 0x1fc416c864f0a13) (w 0x1eec1b68881056e 0x19142b5833507e2 0xc9c3e882e28ae3 0xd7401c8017054a))) (q (q (w 0x1df4384830900fa 0xfdc2ba856f0f4e 0x8cc3834017862a 0xfec2b987c108d2) (w 0xc5432388b908a2 0xdfc2e8837b06fa 0x181c23688c1002e 0x19342b886410c7e)) (q (w 0x21cc3218653093e 0x15742d880990c8a 0xe63278645062a 0x1f0445c88430c95) (w 0xc5431f86470aa6 0x1744119887c88a3 0x14d42b0855b06fe 0x12d425c846d08a2)))) (q (q (q (w 0x190446083d3079e 0x190c01c83c50ad6 0x21cc329849f0c9a 0x193c2d886450132) (w 0x131c13d83e88073 0x1192228c48710ee 0x11442adc44f11de 0x18ec21482a90556)) (q (w 0x19143248643095e 0x1576243849b083e 0x80414986090c65 0x113c29c84c704b6) (w 0x15ae1fb884d0af2 0x15c612d87590525 0x18f42b8855b098d 0x15ac1bf85d10466))) (q (q (w 0xc542ae88e70c82 0x126c20f81690c8a 0xe42d88099090e 0x664462455b8c9e) (w 0x156c1e288770992 0x26401c848702d2 0x18bc24040398b62 0x1244214409988fe)) (q (w 0x115c263455b8556 0x15ae1bf88788abb 0xad22b8c8830569 0x11a22d8c593110a) (w 0xaac1f445d19016 0x182605581188c0f 0x2142317c2f70fe9 0x2dc1b8463381d6))))) (q (q (q (q (w 0xcc442a463b8672 0x79e0f384828663 0x1196232880b07f9 0x1322323c33b119d) (w 0x27441446498926 0x19360cb84c68c97 0xad4049838d067d 0x193e0bd8402871b)) (q (w 0x2062329c17904a9 0x15e41fd47bb87ae 0x20660bd82588fa3 0x682421c4a30ca9) (w 0x7ec12c47158e2a 0x2c306484d84aa 0x952429c663001a 0x1c429487181ce))) (q (q (w 0xd441a4847e90a7 0x21e60bd825490e7 0x132243ec3490679 0x2341dd487f83f6) (w 0x27c2914881877e 0x220e0f282508a47 0x113422382f905d5 0x22863d48306910b)) (q (w 0x23aa429c66310a5 0x1202460c60d0e76 0x942462c1e50916 0x45a467c2550116) (w 0x7ac36c48e381aa 0x239e251849d0cee 0x7ca475c5930779 0x7ec14548ef83fe)))) (q (q (q (w 0xa5a47ac19311e7 0x21c099476f8ede 0x23fe16782c091fb 0xcdc480c37706e2) (w 0x241619a84849207 0xcd423f81ff0909 0x241c0f88484920f 0x5e44524909866a)) (q (w 0x4c409781b49217 0x96413581f2921b 0xbec22f490f84aa 0x244e18f85ba9223) (w 0x132426382fb07d1 0xb4c1688374922b 0x14c43b58208922f 0x125626084949233))) (q (q (w 0xddc1b8802111fd 0xefc17d844a8983 0x66422f491b85ca 0xcfc1a583be923b) (w 0x52c369491f8b52 0xf6c43388ea9243 0x112436443db8556 0x248e243884090cf)) (q (w 0x7ec225824903e1 0x115426284c705ee 0xeb4124844a924b 0x1f6a493c4c5098e) (w 0x133c1df47db8986 0xecc2684929889a 0x92c494492b886a 0x13223edc7db0992))))))) (q (q (q (q (q (q (w 0x10dc12484d1074e 0x1d14493892b0fb6 0x23c492858b0132 0x21cc243848108fe) (w 0x7c449384508fb7 0x21cc3ed81450826 0x120423f808f124a 0x9e426347db890e)) (q (w 0x10442cd892588ae 0x5a424d874503f2 0x120423f808f0fb6 0xbe422647db890e) (w 0xc542354927888e 0x119618a84649253 0x1bfc496c4a10d95 0x24c625086c0925f))) (q (q (w 0x128434549338db6 0x24de490865e926b 0x228618a88a107f9 0x99c0df80ab0e99) (w 0x1b6c2fd868d0d62 0x17ea49cc6d70cbe 0x5dc225493b84ce 0xe5411a859b08b2)) (q (w 0x7e415482b105ca 0xaec1e28016927b 0x112c267824f077e 0x104c1cb842b088a) (w 0x1ee2311c6a30c46 0xaec18a80670156 0xecc26884610072 0x1b7c35a86d10c46)))) (q (q (q (w 0xde415a86630dce 0x188e0478745127a 0xc2c02b80bf0051 0xaec1ae85610aa6) (w 0x19c18340bf86f2 0xc5410485250aa6 0x190435d86b10296 0x15aa05fc0bf0cb6)) (q (w 0x178c05086a38ee2 0x1dc635b86d30cca 0x4cc23087c7017e 0xb641d982e909a2) (w 0x2fe047832103aa 0x22e21d9c7e90071 0xc5400b88bf07a6 0x1984334865f0cda))) (q (q (w 0x15bc1d9860b0cb2 0x15843be85290aa6 0xde415d835d0aca 0xc544668526802f) (w 0x196c35d86b10766 0x22bc2308771002e 0xb3c1c982d5017e 0xcd449e8623058a)) (q (w 0x1f6c236842b072e 0x21cc1bc832103aa 0x120423f808f0e8a 0x2fe18a83fc802f) (w 0x149c3aa8933125e 0x166a16ac3790766 0xece0fc88b30462 0x1974311c4a10cd9))))) (q (q (q (q (w 0x1b1c25086f48ee3 0x11843b882d50f73 0x5c04c836509a2 0x120423f81d50fb6) (w 0x34c300401790e6 0x34c2fd42d58d02 0xb5616a84650cee 0x1eda232c3d707f1)) (q (w 0x104421447e9813a 0x22be00b88738936 0x262459c0ab1051 0x24a245fc47f1256) (w 0x233634b868d0e0e 0x1f04466828d0f6d 0x233603381190a0a 0x12c17549298072))) (q (q (w 0x22fc19a892b84aa 0x111c0cc88af0556 0x1d140bb8927089a 0x10440b481f90b36) (w 0x11fc04780170936 0x213c32f48af8902 0x14143e088290cd2 0x25401c8067022e)) (q (w 0x66412a81d5019a 0x24a245fc745089e 0x107c45f819d04da 0x10a448b809508c2) (w 0x7e42cd874502ee 0x120423f808f02d2 0x133c00b849b0822 0x24ac22548bf915e)))) (q (q (q (w 0x24a60bb81970326 0x66c225804105d5 0xaa419a8929117e 0x166c3a281770852) (w 0x11fc047816903f2 0x5c24d84110902 0x233604a88cc917f 0x46432b80ab0d11)) (q (w 0x24a629c87270526 0x155c495c315060d 0xaec185493d9252 0x24f435d893f8de2) (w 0x15c49c89290aae 0x9dc01c88cd0052 0xecc12a813304b6 0x107c16c83b905d2))) (q (q (w 0x10440fc859b02ee 0xece3e3808f0e8a 0x16623e3c8b30cd1 0x22cc35848cd8e52) (w 0x1f1c35d49298cbe 0x1f1c466884e8f8f 0x33401c80671252 0x112c227819904aa)) (q (w 0xb5c45f80990766 0x118421482ab05a2 0x10442cd8177115e 0x126c3a281f9083e) (w 0x7543ed801702d2 0x5e240847f011e 0x249c223891d04a9 0x1c8c20d855085af)))))) (q (q (q (q (q (w 0x11bc20b43b38576 0xaec3be870d06ba 0x10a626e85128837 0x1bac00580070af5) (w 0x7340e5800688df 0x7340e5859a8f8f 0x2c0038610915f 0x4bc0d646118cf6)) (q (w 0x22fe00580070262 0x6c40d6804310f5 0x1846006861090f7 0x22fa466c8cf10f5) (w 0x233412a48bf801a 0xebc1a58340919b 0x2c00686149253 0x85a49cc691000e))) (q (q (w 0x94a49ec1530166 0xf0a4a0c259031a 0xaec3444943811e 0x80412849458d26) (w 0x25260b281ac928f 0x7cc128494b82ce 0x253e13c88dc929b 0x11724a8c34b0679)) (q (w 0x1324263895385f6 0x255e22b844692ab 0x256e230895982e6 0x25760b887e304a9) (w 0x6aa4a3c1f9128d 0x18124afc16702ca 0x12024b0c3c90796 0x112c2314963828e)))) (q (q (q (w 0x19dc1e585f092cb 0x25a63d3830692cf 0xbb24b5c3391201 0x85a4b6c3c31042) (w 0x8c4003496f82a6 0x118444249718456 0x17e41eb86ce92e7 0x121c263496192c2)) (q (w 0x131c0bd895292eb 0x80c4a389538992 0x25e613a825092ef 0x42408582fd00a9) (w 0x25ce0bd897285fb 0x1132396c4610e59 0xdfc2ba497b82f6 0xf364b083cc8aeb))) (q (q (w 0x25da4b0c17b1295 0x21ac05d497784d6 0x2464148497d86e2 0xba407283be8523) (w 0xb3400a802a81cb 0xae23c8404802b 0x14761ae851d0609 0x3b2438c27b10e1)) (q (w 0x39c1de49198096 0x260614284c892ff 0x68a4c1c58b10f9 0xf1426549858eb6) (w 0x1b541bf85e4930f 0x17a41bf86d89313 0x263623084d09317 0x163a39ec17d0e79))))) (q (q (q (q (w 0x1b8c4b8800b001a 0x126a4b8c2310456 0x10541598411072a 0xae4211498f855a) (w 0x19a2205c40b053a 0x9743b24423862a 0x12561a984948ecb 0x1c62494c08d1251)) (q (w 0x11843d0471987e2 0x560b080148f43 0x25ba0b0c00d0b35 0x103c203459b8172) (w 0x25be2678900880f 0x156a39ec4610e79 0xdfc42c455b8566 0xf6e15983da90b3))) (q (q (w 0x13024bbc14112ed 0xaec2054991803a 0x1ac001806c8817 0x1b61ee874a80d7) (w 0x21823a5c0091215 0x64422e486187ba 0x184633d86109217 0xca24c9c3170b95)) (q (w 0x265615883298826 0xaec37a4997881e 0x266e18c85be9333 0x249e223892708bd) (w 0x2332486c00d1219 0x214077499d82f6 0x268604280ba933f 0x9424d1c08504a5)))) (q (q (q (w 0x5c446649a58322 0x1cae3958074934f 0x1c005800d0269 0x77c0b049a9881e) (w 0x26b6006812e9357 0x14b24d7c3190b91 0x12c0774137826e 0x94a296c8cf04aa)) (q (w 0x23324a1c0e91286 0x17424d8c17b08c2 0x101449345d1863e 0x26d619a847e9367) (w 0x137a4dbc33510d5 0xefa067c0d1019e 0x158c1b149b981ce 0x16a617485a89377))) (q (q (w 0x1fd24dec1eb04a1 0xb3e1b88377059e 0x1fd60ea825b04a1 0x1132296c3b10a59) (w 0x118402249bf88c2 0x65c22349c18e5a 0x3a443d49c3924e 0x1f615d807c938b)) (q (w 0x271e10e82251351 0x1fc24e4c27504a5 0x173a4e5c049009a 0x1c2f0800b001a) (w 0x209c26445cf8bc2 0x2c003858e8bc3 0x4c2413c6e3001a 0x1b024e6c00d000e))))))))) (q (q (q (q (q (q (q (q (w 0x9c412849cf85be 0x274e13884c693a3 0x19fa4eac08f12d9 0x176a4ebc4a9094a) (w 0x18824ecc0ab013a 0x276e005800d000e 0x27762ea809f0ce5 0x27642e9809f0cb5)) (q (w 0x52c04e85e293b3 0x276e36889da93bf 0x15b23cbc7970341 0x1b7c005800d000e) (w 0x11be006846e8dbf 0xc1a4f0c14b0f7d 0xef23adc1a10eb6 0xfc419a8821059e))) (q (q (w 0xb44169871893c7 0x2384033872085a7 0x16fc0de82948e43 0x19c18549e58d1a) (w 0x8324f4c2bb13cf 0x34c47849eb8156 0x255e0bb895693db 0x27a420e82d910bd)) (q (w 0x6fc14a49ef8576 0x27ce03387be93e3 0x1b5a4fac52913d5 0x27e60d089f7837e) (w 0x27ee0de80590f6d 0x27f61f880ab0d61 0x1abc2fb83e10991 0x104424d49ff8d7e)))) (q (q (q (w 0x1c1c34b4a01882a 0x118445e47078fde 0x1fbe222844b00da 0x60a45ec1eb0905) (w 0xc22501c1470882 0x16408b4a058576 0x189e1318626940f 0x1af2504c17b10e1)) (q (w 0xf3c2a34a0b893a 0x7242dd4a0d87a6 0x2846174844c941f 0x114a509c2d91255) (w 0xcec241445385ea 0x285e2518672942b 0x286624285af0679 0x83a50dc16302b1))) (q (q (w 0x8bc26d4a1d8292 0x474114829b04fe 0x7340e584da84ff 0x6aa13fc27f0452) (w 0x27643ec4a1f8292 0x29c2694a218cb6 0x72c0fc84da9447 0x136a512c29b039a)) (q (w 0x1322513c285050e 0x59c5134a29890e 0x113c4c34a2b8d7e 0x1d544c3c46907f6) (w 0x28b629a85370f82 0x28c618f8a2f852e 0x1afc0db8a2b0d76 0x1ac42dd8689142e))))) (q (q (q (q (w 0x285c43b86be9467 0x1afc11a8a26946b 0x12bc3574a37942e 0x28a435f4a3987c2) (w 0x7c0ac4a3b942e 0x28f60d88159835a 0x8d44b184db0e8e 0x28ec4ba84bd045a)) (q (w 0x285c35f8a33146e 0x28de0c981d29467 0x64c144813d03a5 0xc741a3853c9477) (w 0x1e6405180a70062 0x20ec08b8a2d0636 0x1864359869d0d62 0x3ec07e85310e1e))) (q (q (w 0xa5429984fd01a6 0x1aec51483c504ba 0x285c35f865b1476 0x19cc51985f70d12) (w 0x8b414440fb836e 0x285c35f84c50332 0x285c24386be8637 0xd1e4898764863b)) (q (w 0x134c08b803101f9 0x28c053872709fe 0x244c1fd88a70af2 0xd1c0e381c309b2) (w 0x97430c86b30d3a 0xc632d81f501a6 0x120c1a583a707d1 0x28a426382fb09a2)))) (q (q (q (w 0xe9c24141f5890e 0x6340ac87e2868f 0xf1401882890276 0x1aec18e89630636) (w 0x19cc2fb86890d62 0x1e8a018c0fb1466 0x28cc01881f5028e 0x28a2018ca170d7e)) (q (w 0x20c435783e11456 0x1afc14b85310e1e 0x1c3c47840fb836e 0x34c14781598a62) (w 0x6dc07d85f704ba 0x5940d940fb8cb6 0xf8451a84bf12c6 0x20c408c86af00ae))) (q (q (w 0x289c14985310e1e 0x285c35f867304b6 0x28e426441f58d12 0x1afc33981f5090e) (w 0x4520fac9d9142e 0x200a147c70f0486 0x8fc08a85030476 0x276407d81f48477)) (q (w 0x285c34480310bb6 0x1c4414940fb8ce6 0x17dc12e89ed03eb 0x19cc01885db01f6) (w 0x100a018c6890cb6 0xa3c29840fb88aa 0x276411d8a210526 0x12a435e423b8cb6)))))) (q (q (q (q (q (w 0xc418dc673051f 0x230c07d847e863b 0x289c0f88169011e 0x121c43b84c9050a) (w 0xc7435f86b50636 0x6643fe40fb942e 0xa3c24388770992 0x285c18e86bf01f6)) (q (w 0xc435e40fb8ce6 0x196c33981d503b2 0x3ec11d86888063 0x29c21440fb8ce6) (w 0xd441d816d0146 0x91c07e84ad030e 0x14cc387852b09fa 0x1a2201ac0d30a62))) (q (q (w 0x28e42fb80350526 0x67c32d86190d3a 0x28e42fb4035878a 0x3ec344803504ba) (w 0x285c35f86730062 0x276441886ae8063 0x136a01ac27f07c2 0x1afc13e82810462)) (q (w 0xa3a053c031142e 0x1afc33980a71452 0xa0426d40a7942e 0x17dc069886281f7) (w 0xfec2bc8727006a 0x1aec1e285bb063e 0x29c01886730d62 0x25d2018ca170d7e)))) (q (q (q (w 0x12a435c86bd08ae 0x128c35f4035895a 0xb2421240a78ce6 0x45a07ec419083a) (w 0x28c511416d80ce 0x61e0df86ba8147 0x190411dc0670e81 0x52c12182410062)) (q (w 0x19cc01886410cb6 0x9040c382908483 0xc4320865b0296 0x1af2018c6b70d12) (w 0x12bc25489ff090e 0x1a24018825b04ba 0xc605384b30ce6 0x136a07dc27d01f5))) (q (q (w 0x8ac11880fb006a 0xc601880a70ce6 0x7c207dc08f03e1 0x6820c3c47f0676) (w 0x89426d42418e66 0x159c1c24247843a 0x65c224427f8a16 0x804263428f8316)) (q (w 0x1cf417542918406 0x21dc0c983a905ee 0x115c0b9844912ea 0x115c0b98447080a) (w 0xc7601884d1048e 0x106635c84ad0ce5 0xc760538641063a 0x21dc212c3c511c1))))) (q (q (q (q (w 0x1af412384570853 0x1d5435d80310952 0x19cc12d82950a6e 0x1a2435d81bf0d62) (w 0xc218ec0a7063a 0xc743398035048e 0x12b435c4035814e 0x1af201ac673006a)) (q (w 0x12a43aa84570852 0x19cc14a8537048e 0x96c517431d8062 0x1aec0df8315063a) (w 0x29c20c84610c82 0xd601a86890d62 0x1c2a053c0670e71 0x1b2218ec69b037a))) (q (q (w 0x1a6a20cc49f0942 0x12743664429926a 0x13fe02d860889fb 0x98c27081c50e2d) (w 0xfec506829304ca 0x1824387856f0a62 0xa5427581a0838b 0x99618a85c684c7)) (q (w 0x1c005812f042d 0x43a270c9ab001a 0x63414544eb831e 0x372145c25304b2) (w 0x692000c00109f6 0x5ac06ec1190e66 0x142e25286fa89f7 0xd8a295c0590f7d)))) (q (q (q (w 0x1d32299c29d0542 0x17122b3c067037a 0x2124416473380b6 0x1f1401c473d8156) (w 0x1c38781710a62 0x197430f86c5105a 0x19742de873d0f96 0x37c07380ff0942)) (q (w 0x13523a0c0cd01c6 0xa4c42985310156 0x15226ac25b04ee 0x63c01f81610562) (w 0x75426a8255021e 0x1fc42d8000807f 0x14cc00c882d006e 0x1dac3be860913d6))) (q (q (w 0x4ac29880ab0e1e 0x9dc26a829310a6 0x1d0401f825304b6 0x66078823906ae) (w 0x6201fc4eb04a9 0x6611682350196 0x206a03fc13704d1 0x281437a412b8732)) (q (w 0x16c30485050aa6 0x6433685cb1326 0x4de25387008033 0x112200cc2270031) (w 0x128427e426988b2 0x135615d85208733 0xe200cc0190241 0x13ae02b806712ba))))))) (q (q (q (q (q (q (w 0xe427ec0671051 0x1d0612d825502f6 0x1d9602f80630001 0x5e23d847d002d) (w 0x9540bb849f0bfd 0xa4c2fe825b02c2 0x82c3b585311056 0x13f22fec1d50156)) (q (w 0x22343a044fd8156 0xc4c417474184b6 0x9a215cc2b906fa 0x281434947fd82ee) (w 0x16c30485050aa6 0x195c2db8803862e 0x13ae27589389063 0x6611380191061))) (q (q (w 0x9640d681d51439 0x6dc01c875d02f6 0x18243a685670a06 0x484073805b0e82) (w 0x128436a86c113fa 0x1b6c34685bf093e 0x6611380190cbe 0xfec132c31704c9)) (q (w 0x216e50286648e83 0x1b3a27fc4ff0b95 0x6209bc399026e 0x22bc3cf40198466) (w 0x1e7c49086448f3f 0x7940f7849f0daa 0x1b623cfc1490da2 0x1d74107879f093a)))) (q (q (q (w 0x1b6c02d86090a06 0x75432f80ab0b7e 0x223624f86d48f3f 0x107416c816b10bd) (w 0x52c15d89e9034a 0x244e47386da90bf 0x23ca49ac0670071 0x40412949638332)) (q (w 0x27b609089e9820e 0x17040b081710519 0x14c41fd829700e2 0x82c293876b0eaa) (w 0x1c60ea80ab1166 0xa36333849f0cd9 0x954038885302ee 0x48441881070202))) (q (q (w 0x8d41168019078a 0x17f427588b280e3 0xeac1f544eb83aa 0x8b403889e90516) (w 0x1c611982270032 0x140c3ae8921041d 0x75432280590c12 0x5ec44645fd8156)) (q (w 0x40412a85bf0bfa 0x6403886db020e 0x239c32f41078242 0x27b403886db020e) (w 0x244c3cf41078032 0x17f414c82528bfb 0x41c08e83eb0756 0x1f6200cc01900e2))))) (q (q (q (q (w 0x19c08c40718142 0x6ca14cc09f020f 0x27322fec14f02ce 0x28a40f946458016) (w 0x9ec06f810111a6 0x43c22a80548f3f 0x64400480910306 0x15651484cb03e6)) (q (w 0x16962d283cb1039 0x1e8c40ec1691351 0x2c0774831890e 0x12ac37c4913801a) (w 0x9d44ed4921894e 0x14e43e249cd84f2 0x269613c89a493d3 0x94a3dec7bd0dd5))) (q (q (w 0x39c469805580aa 0x27b643883e104f6 0xeac12a49fd8242 0x27fe13c81910bc2) (w 0x236e0a0819111b5 0x285e12887950305 0xa5429a87c110d1 0xeac1294a1d837e)) (q (w 0xd1c43b4a218996 0x1bac2374347890e 0x22c2511c4a508df 0x27f41f948b184f2) (w 0x133c00c835713fb 0x1e5e3cb83fa8033 0x1452315c62b0a09 0x289e0df8315145a)))) (q (q (q (w 0x10f6026843d0fed 0x28a426587e50782 0xf8413d80e70992 0x6fc43447f790e2) (w 0x6611380189457 0x2382516c4a50dc5 0x213a519ca2b1016 0x16f2405c8e11016)) (q (w 0x15e251ac5cb0792 0x19c13283fb0e52 0x1e5a51cc0cd0072 0x5ac01c82650e0e) (w 0x9dc3cbca3904aa 0xa9a51cc03900ce 0x1f142b482f10d1e 0x154c2988385060e))) (q (q (w 0x1c3c14e82c7068a 0x45c3d888390a0a 0x33401f4a3b862e 0x28e41e28a351476) (w 0xfe01c806704ee 0x28e40c783c5021d 0x9dc01f80e704aa 0x1b6c1f88930807f)) (q (w 0x30401f89318d62 0xfe09080cb0032 0x32e30082670dfd 0x28e630080d50d95) (w 0x23843abc7570a29 0x94407f82589477 0x8b411a81610c8a 0xfc1f9838f1402)))))) (q (q (q (q (q (w 0x3fe163827e807f 0xfec1fe82f1079e 0x155c2bc83070612 0x1afc2dd831713d2) (w 0x1a743598689079f 0x64060803f07e2 0x64498803900ce 0x24c64fe803f8242)) (q (w 0x1f4618b89e90fa1 0x27f601c80670f2d 0xa9c37484a70d85 0xd1416383850ad2) (w 0xc241fe829f05e2 0x27a42ab8579060e 0x15412a4385862e 0x8d4322405584f6))) (q (q (w 0x1543cf89a504a2 0x9ec4fe83c50996 0xe3c1168a010242 0x191202ac03f1262) (w 0x25d446a823502ee 0xb644e7844f0daa 0x1b5c4cd830708d2 0x1b444f485570b32)) (q (w 0x8b42df81bd00ba 0x9ec1f8868d0072 0x6402a86b10242 0x14042984019807e) (w 0x1b2c25586f6807f 0x1914489825880ab 0xfe01f82968a03 0x238417a842d05c5)))) (q (q (q (w 0x151a2b4ca2b1256 0x219a361c3d507a2 0xb641ce844f085e 0x45c4958a2b11c2) (w 0x1c3c3d387c10eaa 0x14c429a853702d6 0x133c0df82950faa 0xf141fd439d80ce)) (q (w 0x661138018885f 0x159a3cfc72711c5 0x16fc33b825f0156 0x71212fc6db0cbe) (w 0x71605583170572 0x19c433c85b50d0a 0x159a433c6550c1e 0x14642e5831d047a))) (q (q (w 0x2ac30485050946 0x128c336431d80ce 0x97c0338867063a 0x2ac4fd425f806a) (w 0x68218ec6550b6a 0x219e0de8567047a 0x219c2e2885f0b85 0x12b42c085190aa6)) (q (w 0x2ac30485030a0a 0x19a2433c067099e 0x21dc12d844f143a 0x219c254866b1452) (w 0x219c32f493187c2 0x48418ec31d1262 0x24c612f803507e6 0x26160a589851409))))) (q (q (q (q (w 0x24c600c89310071 0xa4c12d8a270d01 0x19c304870f0a62 0x217c34949cf8caa) (w 0x1a542c085190aa6 0x182425685030a0a 0xe402e8657099e 0x24c401a85b70cde)) (q (w 0x1b3a498c2270032 0xa1c30849fd8946 0x121c514822d02d2 0xf141e483850d0a) (w 0xe3c33a80c10fa2 0x19c2da83f106ae 0x12bc4fe4a278242 0x20c60b0883093fb))) (q (q (w 0x28a4243828702d2 0x28043e883c5070a 0xe1606089fd045a 0xd5c1c284af0b79) (w 0xe41c7806707e2 0x6401c8a27070b 0x24da090c9310242 0x141428c81a3044e)) (q (w 0x1b042df80a7037a 0xe403381210cee 0x29e49883f10032 0x1c3c2b788e10d01) (w 0x17c4033896711c6 0xf1c13f41218cea 0x1a3c41c83fb058e 0xb6c18b87b10d0e)))) (q (q (q (w 0x3042db8317060e 0xfc4345868d06ae 0x141438785530ade 0x19c345873901b6) (w 0x24c41f880a70cde 0x26a200cc0190072 0x269432240a788ae 0x236c0b0427f84a2)) (q (w 0x27aa16dc78d04fe 0xb6c26543c78eda 0xe7c09542db9452 0xf1e1e382968257) (w 0x4ae1d1812b07f1 0x248436484a50d99 0x1b260ba82548747 0x1db6001800501dd))) (q (q (w 0x32e14985150195 0x236e00589ab1391 0x1e5a280c1610a01 0x9540c7810d078a) (w 0x7143b3410d84ee 0x14bc09285430ea6 0xff2007c00f0c1a 0xf3a07fc30901fe)) (q (w 0x496033869d0d66 0x4320c7c2770d91 0x27ec2e0410d81ce 0x214c00381c58156) (w 0x17021e7c039021a 0x3412d80ab0ace 0x24408682fd10a6 0x39c01c8067001e)))))))) (q (q (q (q (q (q (q (w 0x714005400f93da 0xf3c007818f10a6 0x19c0608235024a 0x39c3e689ed0072) (w 0x1cea007c3f30032 0x3a00cc2531156 0x1f142e5400f844e 0xb6a048c70f0a62)) (q (w 0x9e4429410d91a6 0x2ac12c866d03f6 0x96c3ea874d02d6 0x4341338090824b) (w 0xa4c3e2825b0b5a 0xeac08b870f0a62 0x1d62048c067019a 0x17bc211882b07ae))) (q (q (w 0x133c259828b09d6 0x6f445985b2821b 0x63e129803f03aa 0x14c42d9870f0c11) (w 0x96c0928293037a 0x8d4048810d031e 0x24601c8067045a 0x15e41ea83d101fd)) (q (w 0xc5c4f487d10aae 0x1a7435985bb0bee 0xe403380c10122 0x3e113800f07e6) (w 0x24637f84a30d01 0x3c07fc25f0071 0xd401c83f3063a 0x116c265410d801e)))) (q (q (q (w 0x63e25185b4824b 0x1ec2086c2270219 0x34c2b3883906b6 0x17bc2d9842304ba) (w 0xe407f89cf10ce 0x89c086800f006a 0x3fe1ce86ca801f 0x3fa086c067007d)) (q (w 0x4361f8810d04b6 0x716033825b007d 0x13d415e814b0159 0xa7426f84d70a92) (w 0x6c3cc830b058e 0x36406b839f074a 0x1c6c3d381170346 0x1d3429881290e1e))) (q (q (w 0x4340e282950faa 0xe403383570182 0x2b43838038815b 0xe142fc40ad801e) (w 0x3fc1f8867504ba 0x25d206bc3f10072 0x184406cc457050e 0xe3c243822d02d2)) (q (w 0x129c09086830d0a 0xfc439b84af0942 0x2b4007803901ae 0x1f541228116801f) (w 0x75427e40ad8e2e 0x7a43fb86da81af 0x94c06b865f11ce 0xfcc07386b10072))))) (q (q (q (q (w 0x2ac2b385be81af 0x276c11180ff8cbe 0x35c12d827704e6 0x35e01c800f0d62) (w 0x3a40b58a291299 0x27dc13181a10756 0x141428c8039045a 0x197c304870f0a62)) (q (w 0x99c4f2410d801e 0x1c3c298810d0db6 0xe4033865f0c12 0x436113800f0bf6) (w 0x434113825b01fd 0x1ac401c83f301ae 0x145c10740d7801e 0x43626789ee81ff))) (q (q (w 0x45c282851913f1 0x2b4033823f047a 0x35c33b89f700ce 0xfa056c00f0072) (w 0xe3c2438169139a 0x1b6c33b803900ce 0x1b0425386d90942 0x27dc00780ad07e2)) (q (w 0x1b0201fc00f0072 0xfc1f880d7895e 0x2212007c00f015a 0x234c0f9403f899e) (w 0x230c116881c815b 0x25d43ed845708aa 0x1df403e4121890e 0x127c37b407d8f4e)))) (q (q (q (w 0x12ac37d41c58dfe 0x184212ec4190d9e 0x162212fc287050a 0x98e0058007001a) (w 0x11fc240808f0e89 0xaf64dd85268517 0x75423f820f0642 0x2ac4a287a3090e)) (q (w 0x1a6c34c83f10d12 0x12ac24f84a50d16 0x1a4c0a586950806 0x19c42f42db8c7a) (w 0x133c4ab42fd899e 0xd6e11a8938863b 0x8b4254866f063a 0xbf21c2c7db0d32))) (q (q (w 0x158427485530b06 0x27d42c342fd8aca 0x52c1c283ff09aa 0x24e21c2c6570d26) (w 0x121c090816904f2 0x1a64348838f045a 0x1a2c25784a70cde 0x4861c2868907e2)) (q (w 0x5ac2a985830219 0x52c10780ff0a4a 0x155450240ff8156 0x13541538585061e) (w 0x121419683ff0ab2 0xc8407f81d50102 0xd841b1837d06f6 0x19c17e80ab128a)))))) (q (q (q (q (q (w 0x1a2c34c83f10d12 0x48434d84a1093a 0x1a34343868f05b6 0x3c32b86930c7a) (w 0x9440ea820e801f 0x1a241f8868a8103 0x43618a869681ff 0x14f2090c553140a)) (q (w 0x89c00742a7864a 0xb6e1d484ca801f 0x209a17ec18b0c89 0x1be2192c611095a) (w 0xcb64eb8683095a 0x1af41c2c4a50d71 0x3e119800e873b 0x1c021e7c49d0a15))) (q (q (w 0xf3e1e786f9093e 0x106616f80d50e69 0x135e140827d1351 0x13a61e5875f11c5) (w 0x9fe3c6827f1441 0x7ee0fd82050901 0x81630884a30c6d 0x13ae256849f0d09)) (q (w 0x13d628083f109b5 0x13f635f849f0d71 0x172a280c37906e5 0x12b433b450b8382) (w 0xb641e045178daa 0x19fc25186fa8a7b 0x27f43b144eb89d6 0x19dc25186da8a87)))) (q (q (q (w 0x12a425187008a93 0x1a1424e86828ab3 0x12842de45598ab2 0xfc4ca86448acf) (w 0x172a2d6c9a9099e 0x1e5407745678ace 0x12bc34145c184a6 0x12a4366463d894e)) (q (w 0x1752359c63d0cea 0x17a2364c5dd095e 0x19523acc5dd094e 0x4aa3b1c65d095e) (w 0x24e2095c09f06fe 0x21dc2648199050a 0x1c30f4795890e 0x98a30fc00d0016))) (q (q (w 0xc5441a42638dce 0x1bc23e8c2990f2f 0x1b1430f47f78576 0x19bc45886948c3f) (w 0xfc4345873905be 0x45c1838689019a 0x15bc39387a70532 0x129434a42df8af2)) (q (w 0x1e5446b87398d32 0x43416f83fb078a 0x67c00785d71272 0x1e561f8868885bf) (w 0x19c112821d05bd 0x4341fe42df8442 0x1a64253868a903b 0x1a2c1bf879490a7))))) (q (q (q (q (w 0x238c07f479587fa 0x13a43ca40ff8532 0x3fc387856f021a 0x175c03382df0be6) (w 0x3fe0cf800f0442 0x1afa16fc64513a1 0x178a3cac5eb06fe 0x1f4434b485f86fe)) (q (w 0x3c11085d706fe 0xfc421447d1833e 0x3fc11087d10d12 0x1f460b087a281ff) (w 0x219e37b84ad0d01 0x2012442c2bb0a45 0x19c44248e7803a 0x2536080811e9263))) (q (q (w 0x17224b3c19f0645 0xbe41df4995862e 0x15bc18b8968934b 0x2c00389ac92d3) (w 0x19363268954935b 0x17aa2aec2810ab9 0x28124ddc5d50946 0x12742f449cf862a)) (q (w 0x279624e863693af 0x1afa39fc73f0341 0xdfc35d49ed893a 0x262435c49ef8bce) (w 0x17541bf86729313 0x17341bf85f68ce7 0x27d602e85c88b9b 0x1c1a4dbc3f1136d)))) (q (q (q (w 0x9ec12f4707833e 0x17f626785fc84bf 0x114a4d1c0871345 0x14b412a440d881a) (w 0x14b622a87ee88a7 0x247a3f7c3171409 0xabc45a49f7808e 0x22d64b6833f0696)) (q (w 0xb7a4fcc1910c89 0x24a416742df82c2 0x28fe00489f6944f 0x16d2520c2bb0cf9) (w 0x1752521c5c90952 0x1752522c5e90952 0x20ea523c5e5095a 0x154c5024a49813e))) (q (q (w 0x293618c8a049497 0x249a299c5330d39 0x7a40994a4f8332 0x294e230844694a3) (w 0x1bf452ac49d0dfd 0x296615b887494af 0xeea52dc1730361 0x12bc3634a5d866a)) (q (w 0x5842404a5f8cfa 0x157426389a90826 0x1844254846e94c3 0x1bcc254867c94c7) (w 0x19dc25486d894cb 0x29a6254868094cf 0x5c43224a6b8dfa 0x1e6e05b879a94db))))))) (q (q (q (q (q (q (w 0x236a3ffc7ff1009 0x244a537c25504f2 0x9e4075804312be 0x5e44de825904ea) (w 0x5d446d491383d6 0x96c3e9417594de 0x5ac12d87d48fa7 0x4c246dc25904a6)) (q (w 0x29be12a825303d2 0x215a516ca2d0dd5 0xf0c1df8321078a 0x5f60be8a1090af) (w 0x244c1d18405137d 0x12402580e301d6 0x26fc42089209423 0x284420784150d8a))) (q (q (w 0x2846024804b01d6 0x29c60bd81e904b1 0x29ce33784af0d15 0x1b2a53ac3e10779) (w 0x96253bc681095e 0x29e6538817b0266 0x29ee0268009123d 0x952329c65314dd)) (q (w 0x21fa53dca6f14f6 0x282c35f487f83fe 0x179425285e89417 0x1bcc25286ee94fb) (w 0x26642518a4094ff 0x1a6c1eb85f29503 0x22c04684849507 0xa9e19582a6950b)))) (q (q (q (w 0x6cc0da816714d9 0x2a1e01383748657 0x2a260bb845911a9 0x247a545c17904b1) (w 0xeea48fc00901d6 0x2dc4814a8d85ce 0xb9c07583be9207 0x14540df8768951f)) (q (w 0x2a4e19b87de9523 0x1202546ca8d0ff1 0xad20e8c16903a2 0x5fc0984a958dce) (w 0x14b40c688d4952f 0x2a6602d85ca8a5b 0xa4a3a1c05b0e85 0x103c194415982b2))) (q (q (w 0xaa415583e68653 0x1744b483fa9537 0x1d7c4314969862e 0xce40f84a9d862e) (w 0x2a860438594953f 0x2a7a551c09d0e41 0x88423f84810456 0x2a964c68038953f)) (q (w 0x452553c2bf0711 0xaa43034aa98ee6 0x22ee05c88ba8c0f 0x2aae303848710e5) (w 0xce42ca4aad93fa 0x245c20188f90902 0x280411c8aad111e 0x16564fe84870936))))) (q (q (q (q (w 0x2a92556c60710e5 0x1a2c3658aaf9476 0xf142ca80d7095e 0xdac55087488b2b) (w 0x1b5425586c086d7 0x1454272884e9563 0xe455880ff00aa 0x131c32681ad089e)) (q (w 0x7e40b082870e8e 0x100c240828b0422 0x5a450082391556 0x27f4243849b083e) (w 0x22a2145c595099e 0xa4c427825b089e 0x15e42b985390f82 0x12bc34586cb11c2))) (q (q (w 0x121c24d841f01ae 0xf9444782d106e6 0x133c1b5828b1556 0x121c500849b0b2a) (w 0xa2e4fe8239078a 0x26a41b5c55d0805 0x121c0b48a9f0456 0xa2e4fe82390516)) (q (w 0x1cda272c4030f45 0x6fc3cc45958472 0x22a644983f8909f 0x1b0412d83790d16) (w 0x121c1a78915095e 0x2a7e14583c513fa 0x157413e82310c3d 0xd3c48a84af153e)))) (q (q (q (w 0x165414589fd090e 0xe44278690953f 0x2a54230825b0506 0x223c36883290f1a) (w 0xe2c2ca8a9f07ca 0x27f41458379069e 0x2a1c3ff428b878a 0x52c2d94329900a)) (q (w 0x5c40b045958b86 0xc5c2be45c383ca 0x9542e182528afb 0x213e18a86f68b87) (w 0x1cec06f813104a1 0x7ac47249fd81c6 0x2a1e3aa88e091cb 0x233254ac1010535))) (q (q (w 0x2a7e14981b704b6 0x2aae17d82f70f41 0x2ace1a5834f10c9 0x2ad633488e10cbd) (w 0x1b6c3368aa30bd5 0xf9a55bc4a1125e 0x22f255cc2b10566 0x19a245ec34b06a6)) (q (w 0x21ca55dc6f10296 0x146a432c86508ee 0x28ec36d4a87950e 0xf14250892f0d36) (w 0xf9c2a18aab0072 0x2af612e8a9b1566 0x8cc55bcab70071 0x9741e28abd131a)))))) (q (q (q (q (q (w 0x162c1a98872957b 0xd4e55c8a9b07ce 0xd4c555800f156d 0x2af412e83c50a86) (w 0x2e454b844a956f 0xca619488650c76 0x11044de8105100d 0xfac268832911ca)) (q (w 0x2aac17b82fb1536 0x97455b88bd07ce 0x11143fe89c6820b 0xbec17b8105099e) (w 0x9742a188bd07ce 0x12dc3d24105956e 0x1a2c0df80671466 0x2aac321814b0d96))) (q (q (w 0x1b1c1a98675078a 0xa2c367825d0d82 0xd4a194c1050cba 0x2a8c36543539556) (w 0x177436083530c86 0xf1432e83290466 0xa2c082867504ba 0x1a2c51d86ca8653)) (q (w 0x2aac32186c1078a 0x19d419488bd07ce 0x884082825d0516 0x12ac33f41058652) (w 0x15e412d87ec8653 0xde41a783f9122a 0x19d21a9c677078a 0x21ca194c28b0652)))) (q (q (q (w 0x19bc243860706a6 0x113c405868086a7 0x26a424d8291083e 0x223c06c858b1026) (w 0x19ec1e2835307ca 0xd4e3ed84870cee 0xd3c48a823109ad 0xf9e243860710e6)) (q (w 0xa0c409822b14c1 0x1f6c1a983e7111e 0xa2c33d8329090e 0x1dcc0834353820a) (w 0xfae255869487cf 0x12de02d81c90f6d 0x163226bca9f052d 0x163609687050a76))) (q (q (w 0x1b5436b84190b7d 0x1a2a20cc6c10bf6 0x14e414983eb87d6 0xde420c83f90af2) (w 0x123448a887304b6 0x181c24383c50806 0x26a43e84419820a 0x1b4c0a587a48c77)) (q (w 0x190e383865f0d1a 0x15e4345879f0be5 0x19c32183f90f32 0x26a40b483790e0e) (w 0x245412d827504f2 0x263401c86071566 0x1f6c2438353078a 0x1d22321c1050832))))) (q (q (q (q (w 0x13d4124816906ca 0x9d413c82f70892 0xd5c48a83e90986 0x21ca27ac4cf090e) (w 0x190c30384f5069e 0xd4c20c87db081e 0x2ab220cc105090e 0x274c3c682fb0b16)) (q (w 0x121c1a9841904e2 0x38c0844419820a 0x2a9c06380c90266 0x233400740c9922e) (w 0x7440f780c9099e 0x242c201819b0f46 0x162c24d89550c9a 0x326243827b0f1a))) (q (q (w 0x115c21d89471351 0xf9440980c90fb6 0x9ec3c6888f090e 0x193454a889c8193) (w 0x3241158a6113f2 0x11443c6888f1026 0x10641f283e304f6 0x3260828353090e)) (q (w 0x42647d80491379 0x23a20cdc71113e1 0x87430841d184f2 0x121c06c888f1026) (w 0x2a742da43538cf6 0xd4c2f8867701aa 0xa2c1e286750652 0x271a06ac1050192)))) (q (w 0x354491840303a2 0x6ba064c1050192 0x8340db80570292 0x1c9c29482970232) (w 0xd58a72 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,14966702233),(10,1188999232510689289),(11,1094503916228755635),(12,73450914358082910672863366),(21,16443531443),(24,117660227911766),(26,117660630597718),(28,1425454),(31,8670987650769452613770),(34,1071985919098216587),(39,58337054090517623562469515),(42,15705260144),(53,1425551),(54,9335110971468977643707),(56,3210026235790281293849),(62,68623707732133950399835851584589807650),(63,2515266397298923014271456770277404),(64,93698687838172068329078806),(72,16912957552),(76,9003105606939157643476),(81,14351864157160289263626),(82,465561775549407417097021457150760245018658),(83,9335119983616571375784),(86,76473487305651705297133714),(95,193521630584920),(100,133605495619799),(101,1441290429693173807),(103,15089733908563463725062),(106,130875001411686091549237270),(107,14630518843),(108,1139544312159510685),(110,211692274780913678),(114,8670969634721742692491),(125,950361788171845811),(126,108816532138533191453835302),(127,1004403328727646255),(131,19193520150),(132,1094478076094898315),(134,105559626489920),(144,128455452347702748052455438),(146,1139531665762648237),(149,53332421566489),(150,194621209395299),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,16913416410),(156,95117554827398),(163,16040878255),(170,100067236446375),(171,95668787273862),(172,292766964819116057),(173,100067236438150),(176,1026919683100868776),(180,16376332457),(182,19193520154),(183,10994736881380184383498),(186,76472970648196653763477643),(190,8781708649257690849419),(192,837765199746654346),(193,1053937981860438154),(195,604188189753721874775044161715),(199,12483272720),(205,1292595219824869423),(226,16913350768),(231,12886352046),(232,9335147005211651268781),(238,2312442300355490579888528234397714),(240,133605830877365),(243,1099011913835520147),(248,837769598330101906),(249,1089971177462849682),(250,19260776508),(253,133605830926517),(258,1135009372759752872),(285,25841342136346),(288,1292559484488859662),(291,117660026503254),(302,16913350874),(303,1139514620849135674),(305,98967590600816),(306,794705),(308,8781708637711677890730),(319,626465065573366618506594238632),(326,138554170064950),(327,1071985917487882413),(328,16980476085),(332,157236001628185),(339,19109680895795185690677187267669344262),(348,53332153016342),(350,1400667318371532822),(359,68916963067816319242567830),(361,1094502817254269129),(362,6862891416342430941211),(363,76171108344370893549813914),(365,9335115473419337556156),(367,76472970675220451356410024),(369,12175328519691929477130),(382,1026919682966642856),(397,133055269781590),(398,9335110971469245931693),(401,15705292974),(402,1053944579467083944),(405,71939498824640145560748174),(406,16242262202),(408,133605831139541),(419,9335147005763823296690),(429,864790096045613120),(437,1139544861378617517),(439,564567761230167837053526679702),(450,128657222688854),(452,68916963040788673358667911),(454,4908907690333666459953158031581330),(460,16242131069),(462,133056612188246),(464,14942313105852063088706),(465,16242262234),(473,34155991790804699544371238),(483,391848905400516646),(486,138553096110173),(487,16913416426),(492,2515266406971510306941989988876316),(493,9335052420825128337562),(499,30239724191766),(501,128657491755072),(502,1585329197751664657),(512,869297543963680892),(513,1917155),(514,1982691),(515,8929296118144344219787),(516,1139516821147582617),(517,3874208114831176294440),(518,307042076882487431396084695084),(525,15237528576022754820183),(529,100062068351030),(530,193528878473313),(532,138553096405056),(535,193528878342224),(542,15906463915),(552,76473524271214491197866171),(553,8154375214670621786268),(558,130307833036972),(559,138554371571884),(562,1585335794821431325),(567,1089970077414260850),(582,1139544311555875029),(586,134706416558269),(600,14352125398379102158906),(603,62126769225745),(608,999917328870326415),(617,14351864145614343323654),(618,13208332681419566800943),(619,11806988166701509853249),(620,14315123789751604543522),(621,963869287847886934),(622,14942159955973048975366),(623,15089733908562725388294),(624,68915671624575129729958038),(625,2941271),(626,139104530284722),(627,3514655),(628,436899197002948622),(629,16913350842),(631,3481873),(632,3514641),(633,3547409),(635,3449113),(636,3547417),(637,770141377353924622),(638,138554170327126),(639,1288168040215273527),(640,968389381894357081),(643,64684652643872754857623598),(644,508960090381434950),(645,1134975283401990191),(646,14905527720590388707386),(647,8228094636420488282251),(650,175929444278319),(651,15704997984),(652,3481903),(654,3247018815225808371782),(655,14315123807345938333762),(656,13208332681418425950255),(657,396364600662237198),(660,3547447),(661,216198623187353617),(662,42041744294200779458342065081188589723),(663,80273610948675),(665,188030850195478),(668,3547457),(669,3252579),(670,990912328638873675),(671,3252585),(672,100957481266341228285886534),(673,16913219770),(674,8670969634721743126733),(675,15052993570294320398402),(676,16912957536),(677,12212194982943049449538),(679,2941281),(681,3481935),(682,3514703),(684,16913416378),(685,16980312277),(686,1139544861915488429),(687,188572754477144),(689,3514711),(691,16913219600),(692,500954136914577836717814940053308077883402),(693,12618009843415447429145),(694,80273610948710),(696,9335106468968929001672),(698,29319845718421472788291606),(699,436899746759131150),(701,1089951383434608754),(702,53332488568849),(703,869297544366366874),(704,3449191),(705,3481959),(708,80273610948720),(709,125358889951436),(710,37480906756652950337716268),(711,1053922586415644778),(713,1139536064883155144),(714,100058712563728),(717,968374537145409671),(718,175926223003677),(719,116010759078035),(720,8633918497494601515146),(721,4169450593402942357552),(722,3579078226250094272541),(723,133605831188693),(724,8670969634171383144587),(726,71032620132100024831377546),(727,133605831123122),(728,9335115476168116633800),(736,8043627195683594010770),(737,73450656103665879947215002),(742,7895909108658951888924),(743,810742502202212376),(744,13023910282176974159889),(752,139104597278893),(758,1504253408939999246),(766,1004403333962997902),(771,121510666248348),(772,157236001693710),(774,819735405792378934),(776,837768498281513018),(778,864771402066083904),(779,43985431379982),(781,40686628061198),(783,981883686357368922),(784,80273610948704),(785,138550679658550),(786,1139544861848600780),(787,123617277192009961460531234),(789,1292595222710714416),(791,1026942225639629000),(793,8966176086144348250251),(795,1135006073687965820),(797,9335147001362890719400),(798,16241868891),(802,1026919682631098536),(803,8966117539901095518355),(804,139102986404021),(805,30239925411854),(807,124807120543915),(809,6936818045462168944774),(825,7896044216647773003834),(849,29319661228448992318398486),(857,16242131130),(865,123314123386407213708361757),(868,119859250921496),(879,98967590600806),(897,95665095704625),(899,12885303343),(900,1504264404458881094),(901,1360113478899417105),(902,3383655),(903,3383583),(904,2629919),(905,21542158358),(906,1445681871819456526),(907,19260776496),(908,1094495120471548102),(909,3383599),(910,396364601467518990),(911,2892063),(912,508960090381213718),(913,12322934004627232448586),(914,100617260703894),(915,3547423),(916,29058351118),(917,13614057440757258764296),(918,1058448728514674830),(919,1071985919098314891),(920,981870488190722141),(921,15704342543),(922,62127373238289),(923,15705260218),(924,133056612008000),(925,1094477525801844870),(926,47832447205402),(927,216198623455821838),(928,23623114844),(929,157233853964305),(930,102266796662930),(931,139104596893867),(932,139104530088114),(933,8929066404873044705419),(934,292766964349321230),(935,851266649557827642),(936,9335147001365508333783),(937,963850593868234838),(938,3514721),(939,194071386136623),(940,133055537938456),(941,2951812344557387202574),(942,3449143),(943,157786428899408),(944,707150362641645626),(945,119859251167286),(946,222849156487367541195838472207),(947,1134987379708313724),(948,1445681871819423758),(949,3383607),(950,119857237680263),(951,292764215570382870),(952,138553096323126),(953,157783609884694),(954,16980418780),(955,3449175),(956,2810143),(957,396364600662245398),(958,3383639),(959,2547999),(960,1292563332980850710),(961,529896368500471543287483908110),(962,1139516820342284448),(963,76472970805842434749710536),(964,2892119),(965,1139540462862344379),(966,16980418748),(967,133606032556210),(968,16309330098),(969,1139516821147631770),(970,9298122867041077305433),(971,157787502682200),(972,3579082729848245289008),(973,8191340775807120760979),(974,824241204979908742),(976,1062978718233223343),(977,139104530219186),(978,2398346971951317434382),(979,3383631),(980,2892111),(981,194069171585038),(982,139104530268376),(983,2744607),(984,43985162944529),(985,1134992872366907451),(986,8929061886975671803965),(987,35737349308430),(988,16913219686),(989,563003285641371677),(990,15369650290),(991,216198623187353614),(992,3481969),(993,1071985917487980717),(994,175926222905361),(995,8412584591307564245127),(996,981884780365078567),(997,103366643761203),(998,12550840474),(999,963869288183464022),(1001,226512079429680),(1002,2398346971951317467150),(1003,8191340775256492564627),(1004,292766964819312662),(1005,1139544312159944886),(1006,6442835983),(1007,8191345281055680061587),(1008,139104060407989),(1009,1071960626908471438),(1010,1103514963975757970),(1011,139102986403949),(1012,292764215570276366),(1013,1139544860908855483),(1014,29058670652),(1015,12322888965331752198158),(1016,1094495120404332698),(1017,999917328870465671),(1018,102815746203699),(1019,7516905543),(1020,8634076146574324023500),(1021,7084401006900703273116),(1022,8781708637711678005421),(1023,8965959893570152480902),(1024,824256600021844102),(1025,7083986621301373984785),(1026,1094477526070509718),(1027,1094477526070542490),(1028,869297544030929050),(1029,508966138500882524),(1030,8966117539351138853014),(1031,9335110969269954388122),(1032,1585320401323089945),(1033,134154848641193),(1034,999917328870744214),(1035,100059182391311),(1036,1058448728716075162),(1037,396364601467551766),(1038,1585372628460961856),(1039,698111274731044886),(1040,999919527894032538),(1041,157236001456153),(1042,1094498968359362743),(1043,1053941280395296874),(1044,30239925387278),(1045,175930249584669),(1046,157236001693722),(1047,3579064714900986707990),(1048,76473524235184592519528616),(1049,134702725243050),(1050,157786428866640),(1051,436897547735482382),(1052,53332219740177),(1053,157234122432534),(1054,436896997308579865),(1055,9335124487216131956941),(1056,1099011914909311159),(1057,102266796220470),(1058,194069171617862),(1059,436897547735875654),(1060,157783609982998),(1061,436897547735482390),(1062,102816485294234),(1063,128649974784081),(1064,8966176068551893532811),(1065,133055538266176),(1066,133605831123154),(1067,549711573584510956456020467734),(1068,436896997980028953),(1069,12323244744204286869518),(1070,133604757168309),(1071,684603224963620951),(1072,9335142501614171562171),(1073,19193348113),(1075,15704998000),(1076,1657386792527863856),(1077,999917878962176135),(1078,170430141227058),(1079,1139544860908806301),(1080,1139531114798727325),(1081,16376332488),(1082,999917878962077719),(1083,139104530301148),(1084,1058449279075868826),(1085,8781442908838840983698),(1086,981904030141407378),(1087,139102986346675),(1088,999920078253801619),(1089,1094478076094881962),(1090,463919145969459214),(1091,999920078252826699),(1092,508963937866752048),(1093,1612345848116297815),(1094,15704498272),(1095,1139536064882999453),(1096,1012735900393173226457181380626),(1097,23689961532),(1098,851282595832750218),(1099,8966104026352293486731),(1100,8670969634721742938251),(1101,827043987806001474250431717394),(1102,1139516821147566234),(1103,29319845722916825340444701),(1104,508960090112999438),(1105,1089975025887764626),(1106,8929066404872709161106),(1107,436899746758737942),(1108,436899747295928380),(1109,1058449279075721355),(1110,73148203431966121018425546),(1111,68915892971992665942253714),(1112,1139539910891774106),(1113,47832447205390),(1114,599233709365912283561411625098),(1115,599233709365916789913845137612),(1116,55497419007053436558229601451265015874),(1117,8191327264457543311495),(1119,71939498793112749145948328),(1120,601707171482019217629267410998),(1121,125358889861273),(1122,133605830910133),(1123,9335124487215729164461),(1124,9335119983616638746824),(1125,76473229087281614337671356),(1126,8781496958631842013354),(1127,103366643761299),(1128,1139539913106481325),(1129,139102986395829),(1130,1090000867967975594),(1131,1139539913106366621),(1132,15973703895),(1133,56523849801464234482458638),(1134,8929070911221921120426),(1135,5132056293491953151427970235547828),(1136,193521630584924),(1137,157236269916174),(1139,8965959893569615552647),(1140,8966176069101918019757),(1141,76472970805842434749694106),(1142,9335147005764158841032),(1143,1103514961828012178),(1144,157233853972505),(1145,9298023808193931870364),(1146,9298023808193931911324),(1147,999917328870719511),(1148,1049460773465284818),(1149,1094478076094898330),(1150,98416425255046),(1151,14564253830),(1152,999917328870326406),(1153,8191340775255217168518),(1154,1094498968963571890),(1155,1094498968963571893),(1156,73450582456316567458594962),(1157,130307833036971),(1158,4827778040735130712100415426609286),(1159,73147133372170714242826386),(1160,138554371711148),(1161,626471110534501579180253347979),(1162,9335151499467107565724),(1164,914332989407846546),(1165,71032730830600308289519770),(1166,138554371571901),(1167,73148203427459771806474379),(1168,16242262107),(1170,1139544861915439277),(1171,9298230999068712468650),(1172,133055739748507),(1173,1504264404458881038),(1174,14630756464),(1175,16913219696),(1176,463919145969639449),(1177,16913219680),(1178,1425423),(1179,100062000963623),(1180,864790096045736000),(1181,702630267789516861),(1182,824256600088977543),(1183,1504263854031978510),(1184,102816283992218),(1185,8191340768108727459987),(1186,117660629655616),(1187,12550840490),(1188,1071953480082866345),(1189,130853629149353),(1190,121506840666264),(1191,76473487157030168680571050),(1192,995415378779332754),(1193,76473560948512811589664939),(1194,1139544861848338604),(1195,9335124487216131694765),(1196,9335124487216131596461),(1197,1139539913509036205),(1198,8781492448434943377550),(1199,96218677321870),(1200,1071985916481233065),(1201,9298226471827102130332),(1202,8818606641003596464298),(1203,15705292847),(1204,436899746356256785),(1205,8966117537147685855366),(1206,8634076146023963771018),(1207,1076478522535624838),(1208,128655813869674),(1209,8670987648018593210506),(1210,139104530301116),(1211,1139516821147656367),(1212,1139513522210095274),(1213,8781708649256550097071),(1214,67103352950441142543122578),(1215,8191345281055680061597),(1216,1139544860908757149),(1217,8412697201641495560338),(1218,31133049948863736691679246),(1219,911230263721065209849025527856),(1220,1053959970750283865),(1221,1089954680358510679),(1222,15772401839),(1223,15369683096),(1224,999917328870269063),(1225,138546787393617),(1226,133048558166097),(1227,130857656164570),(1228,138546787311687),(1229,7584088145),(1230,8781708628364822446255),(1231,981870491076845706),(1232,819740354534367366),(1233,103366643605651),(1234,8744756611016581292186),(1235,8781496958631842013357),(1236,124806650757288),(1237,8412557571359201657000),(1238,1026919682631073959),(1239,133048558297169),(1240,1058449279075877039),(1241,9298249015117093372074),(1242,1099011914909573335),(1243,1094495120471548039),(1244,8191345281055143190685),(1245,138550948593688),(1246,1094478076094898346),(1247,1058470170803429546),(1248,8670987630975357599883),(1249,9298230999068712509610),(1250,71939166783244619765596315),(1251,15235211436),(1252,1139513522210095258),(1253,1094495120404078731),(1254,1139514622124294240),(1255,12322934004627232448526),(1256,1139516821147631786),(1257,1139544861982597307),(1258,70730351788211268782022794),(1259,133051108532248),(1260,117659959230487),(1261,98967590600800),(1262,963872585039691799),(1263,684577383084515351),(1264,3800277003555106373646),(1265,8966144560948835467414),(1266,1135006073687965811),(1267,183623408468015),(1268,238048629874705),(1269,170430141227046),(1270,138552827338838),(1271,963853890657984601),(1272,1441214007528095791),(1273,26391433494550),(1274,133048557756431),(1275,4908892835657731624059587538313355),(1276,1067478468093370536),(1277,35737282199569),(1278,8965964399367662297222),(1279,76473561169208987493032109),(1280,1876184),(1281,1076485117055426698),(1282,1504258906229702670),(1283,157233317101585),(1284,9335110967618539217053),(1285,138554707198038),(1286,123315045737123898500644930),(1287,963832448436150321),(1288,9334894775044410663051),(1289,1504313883556061198),(1290,1099011914439475347),(1291,8633923006042299809964),(1292,8966135553199758000274),(1293,100067437764742),(1294,4169450602748791193647),(1295,792729753094307879),(1296,76473265958251212253388978),(1297,1089970077414260843),(1298,64684652639370260715405398),(1299,599231895977191869370015637654),(1300,139104530170044),(1301,13577312604388260847663),(1302,16242262245),(1303,76471494575357099667628080),(1304,76471494575357098660855825),(1305,4169450602750603173935),(1306,1135026959375114256),(1307,105565801291944),(1308,119857237327899),(1309,508960090381361199),(1310,8781469930986696687784),(1311,599230082477750442390086344843),(1312,102260420436026),(1313,16241868816),(1314,133053390454808),(1315,128655343943704),(1316,1288077326143430681),(1317,1914086472320417806),(1318,12322934004626560786446),(1319,76171108353383043224281258),(1320,842273747645841542),(1321,1062978719843737770),(1322,16912375920),(1323,16913416304),(1324,999917878961037335),(1325,8781708621766947348622),(1326,8966117539901095993546),(1327,14631256166),(1329,1089973376486047912),(1330,16241868902),(1331,16241868896),(1332,12483190896),(1333,16241868912),(1334,8412557569709665771688),(1335,6936818045460759527558),(1336,8670811988390866796691),(1337,119859653853248),(1338,9335052420824926757018),(1339,14631256176),(1340,71031291808897980798419078),(1341,4908892835657731628581331590660230),(1342,133056611680280),(1343,16242262118),(1344,138550948061255),(1345,9298023790046486437952),(1346,133605830647955),(1347,166583595704412),(1348,8929282590301354418349),(1349,842270998598467723),(1350,8634076146574324023435),(1351,8191345281055344517259),(1352,508942495175196686),(1353,8191345281056015605907),(1356,16912449551),(1358,53332488175633),(1360,12483715223),(1361,4169401060403439853593),(1362,15772401710),(1363,68916963040788673559994503),(1364,30239120113686),(1365,1058467422225785007),(1367,8670969575889682792513),(1368,15705260128),(1369,999920627741270216),(1370,193526261055542),(1373,100063074705447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569478,get4 s2569478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c4a5894709c1 0x6be43185c8820b 0xe2145c16708dd 0x19c29143298656) (w 0xd4e24481688657 0x19921f1c77906c5 0x27ca1f2c6b71166 0x8ac45f44198296)) (q (w 0x278435b44898462 0x8ac46e44e18cb6 0x1e3453644f584e2 0x9c411884f50456) (w 0x16d602d811889eb 0x190e1e588d90d99 0x1722326ca590611 0x7243a6467f8392))) (q (q (w 0xe0c2a3470580b6 0x80c11b43838702 0x12de25b85c88e9b 0xa4c3bcc711022d) (w 0x1f4603383088f3f 0x172203ac31f00e9 0x16d42e44865863e 0x1ebc49548bd8e4e)) (q (w 0x239602d85c8917f 0xa2a481c3f11205 0x90408c418b8316 0x1e5c083424180b2) (w 0x6c01d84de8517 0x45c0d181a100f6 0x19c387871b020e 0x142cf89008037)))) (q (q (q (w 0x12ec26587008343 0x12ee1e2825b089e 0x4522cfc539052d 0x1e604b80c300f2) (w 0x1e5e2ac897f026d 0x1bf448bc7350b91 0x1e1c53a82d9019a 0xd243cb82ab0dd6)) (q (w 0x248c43786b29247 0xd461a4879706a2 0x20e37580830719 0x211c1c6c2bb0de5) (w 0xb641bc86fd062a 0xcb23cbc6d90d7a 0x132c13d86b305ca 0x1e5c375858b05f2))) (q (q (w 0x2786172858a9247 0x1e5c49183cf026e 0x26e409b47978dd6 0x1bac2c549238ab2) (w 0x95421b84d093e7 0x28ac36c4a598f16 0x132c227859f0b32 0x194452c8699037e)) (q (w 0x45a52cc6fd10f2 0x6fc0338a618e2e 0xe4202897294db 0x296406686fd14da) (w 0x26e4491827b0746 0x88446f4a598f2e 0x132426884371066 0xe8c52c86990f16))))) (q (q (q (q (w 0x1e5c491827b1372 0x296622a858a91bf 0x6044f9845511a9 0x101441f4a95865a) (w 0x2a5423089f3107f 0x1acc19688ad11ae 0xd443cb892311be 0x9ec0bf825486a3)) (q (w 0x39435980e3026e 0x95c0fe808281cb 0xd24020804d021e 0x9ec547897f1372) (w 0xf3c19683a301c6 0x132a041c35101ca 0xcbc15a84550a5a 0x164c1f883bb077e))) (q (q (w 0x6c3e941fd8dd6 0x113c1798547099a 0xc1c23584690592 0xd0c1a689af0fa2) (w 0x19c2cf85990aae 0x1ba43558631037e 0xc543d583fc8593 0xd36258851e8687)) (q (w 0x27aa1a8c1bd0b91 0x1c2a258c5030eba 0x8b44c544cd8382 0xa1614286488a3f) (w 0x229c1e286430c06 0x212c267851f0d7a 0x1df41c683608a5b 0x26541fe438d8ade)))) (q (q (q (w 0x17a44c5809f071a 0x1af411386d90c87 0xe821ccc39907e2 0xae440883d507a2) (w 0x17a44c5809f071a 0x143435e8603044e 0x1ba41cb83f110e2 0x8e41cc87010d56)) (q (w 0x25e21c6c17b0856 0xe66375846f1356 0x2aac20383ab05d5 0x234418e88b10f42) (w 0xe6218ec4cf08ae 0x5ec1ccc4cf1296 0xeac265431d863a 0x9e44668255032e))) (q (q (w 0xc741d184cf0732 0xe86100818a8733 0x94c0c583ab0c91 0x17f44d5418b8742) (w 0x5c437581a70316 0x62e18e83a30732 0x1bac4d582230c85 0x148a111c6d902e2)) (q (w 0x2bc15d85e91316 0x15c00e857b0de6 0x1af426781b3042e 0x3a44e443a187e2) (w 0x53c0a9846f0af6 0x1af40c582230742 0xe8c0bc817107e2 0x1b620c5c31d0732)))))) (q (q (q (q (q (w 0x62c09b83cf071a 0x87c10c846e8317 0xa14112846e8433 0x1acc19683e111ae) (w 0x1e7a10fc18b0ab2 0x133c0a781b300ae 0xa1641c85c88447 0x1ed4111846f0a3e)) (q (w 0xfc435e82190d32 0x87c30180d30db2 0x8660c586b30d06 0x115c10fc40514a5) (w 0x1564196821902e6 0x64c16d42198316 0x88e2678457051e 0xf8430180d30509))) (q (q (w 0x1d541f685c8850b 0x113c18a84690b2e 0x147c14287e10dfa 0x6dc0b3822308de) (w 0xfc435e86d90432 0x1a0c19686b30ab2 0x1df41af418b8316 0x21412c42198642)) (q (w 0x93c45a428583d2 0x2244b642db83d2 0xc760748a7101d2 0x1a321c6c78906c1) (w 0x3a41f940ff81fe 0x664fe80188733 0xca21d0c3e30235 0xca6267805700ce)))) (q (q (q (w 0x7660ec80d30e79 0x101e24982010991 0x143601a88d309b5 0x2432321c2f705d5) (w 0x1912324c00b000e 0x1c061008169031a 0x1c2e11a822d0c89 0x195a3c4c94711b9)) (q (w 0x1e0a3cbc5d70142 0x221c1854783928a 0x14143bb855306c6 0x1e7e30480ab0a06) (w 0x17ea3d5c5930991 0x167634686770b3a 0x29f411a8a23104d 0x14dc3aa83fd06fe))) (q (q (w 0x1f4639c839d0526 0x1dbe0df809d0edd 0x135a3e9c1bf1111 0x72423444d782f6) (w 0x1f1426b8038910f 0x22261e483f889af 0x1662137c26f04a9 0x72c46648df8b3e)) (q (w 0xe52486c17104da 0x1d3424d4923801e 0x276442488f08e9b 0x1afa424c5db0cb6) (w 0x25d427e49af893e 0x1454033871493e7 0xed419e4715837e 0x94c24285af011a))))) (q (q (q (q (w 0x26c20fdc1e503f6 0x249a2d7c199032e 0x133c018817b0fb6 0x13f609d84fd13fb) (w 0x1e8c4aa82491295 0x27f427e813b090e 0x13f601884cf0276 0x64c0cb844713e5)) (q (w 0x13f426d8171147a 0x7ee267803103f6 0x249427ec4a10d7d 0x9441db802b0d5e) (w 0x1ad40c9828f0b86 0xc4201817b099e 0x9d427e86ae8057 0x20642418251076a))) (q (q (w 0xc40bd81e51066 0x252c01584da89fb 0x100c0bd84cf09fa 0x28f2015c03103f6) (w 0x100c0bd802b1292 0xae267803103f6 0x7ee1e288e10d61 0xfea27ec08f03e5)) (q (w 0x5403a4925863e 0x28c27686b107da 0x1334548803b013a 0x1864033816d13f6) (w 0x1c3c0df865b0d3a 0x14d427785310e36 0x190428a85370eaa 0x19c27040158b76)))) (q (q (q (w 0x1d632085bb0382 0x1a2403a823313b1 0x7543d14015802a 0x7ec51440758d7a) (w 0x1d54298829304b6 0x28e34485270ed6 0x1afc05180750411 0x263435c8403093e)) (q (w 0x5435e802b0cb6 0x8240bd87ca80eb 0xa5a051c76b073a 0x13863448531141e) (w 0x58c08b80570e59 0x33425386af138a 0x9d40ea84db1032 0x8240bd846104f2))) (q (q (w 0x1c3c3b5839d0146 0xc400a865b09c2 0x11b4505807508da 0x25dc3e7407580ea) (w 0x218a051c29b0f0a 0x27440ea82090efe 0x170c066840102e2 0x47c11786bf0d6a)) (q (w 0x1ae424f86bf0146 0x12ac35740a381e2 0x17dc11885c301ce 0x1ad432d85bb0146) (w 0xc400a86bd0d72 0x26ba051c075070a 0xc4051838584e2 0x2632051c0750d72))))))) (q (q (q (q (q (q (w 0x100600a80a30056 0x24340bd82711365 0x24344d944e188c2 0x28c200817b08c2) (w 0x13b603a8031002a 0x40420284530899 0x237451284ed10fe 0x1004270887904a2)) (q (w 0x1d4051817b08c2 0x274a03ac031002a 0xc642348a0b089e 0x79408b85050f82) (w 0x9442dd8833019a 0x73428384db10f2 0x24340d68057036e 0x8e40bd84610e5a))) (q (q (w 0x5240188015033e 0x8cc42440a380ea 0x1222080c0cd03aa 0x9440b881a70352) (w 0xc400a86b50202 0x26bc05184e48203 0x6aa0d3c0a30d72 0x93c04581e5115e)) (q (w 0xc400a86b5034e 0xe7408080750292 0x8c42e141018146 0xc400a81010d6a) (w 0x69e11886448203 0x6a60b8895503fe 0xe1405181010739 0x28e05186b90062)))) (q (q (q (w 0x4060a0849312a9 0x21dc312824b1349 0x170a1c2c4871452 0xa4c12d89550276) (w 0x7ec1d785790a72 0x121c3d1847f070a 0x1afc01586890d6a 0x100c25586af093e)) (q (w 0xc400a80a3073a 0x59c28641fb8856 0x5ec0d680a311a2 0x118403a81490062) (w 0x28e00a81fb0d72 0x270c268802b0809 0x524018817b035a 0x7ec35c846100ea))) (q (q (w 0xea43214401802a 0x5ec202844d1382 0xc40fd86b908c2 0x28c03a8149002a) (w 0x544c6802b0802 0x131a00ac1fb0d72 0x2015c2751066 0x23419e40318066)) (q (w 0x1aea019c34b075e 0xdf42a34015802a 0xcd40f9407586f6 0x59c17e40a3866e) (w 0x226c2a041fb8536 0x1f41ae82a5064e 0x12bc25687a70efa 0x1f615d83fd0ade))))) (q (q (q (q (w 0x1cc1fe84ef0ae5 0xeec48c83bc8537 0x233c5088588854b 0x191217ec1530ca6) (w 0xbf40bd81710202 0x98a17ec14f0dce 0x53c17e827504f2 0x53c100826285fb)) (q (w 0x1f8c23081c4864f 0x14c4387811700ae 0xbf437f80cd1056 0x9dc300826d0d2e) (w 0x201c52b433d864e 0xbf4193818d067a 0x37c071858885fb 0x5c41088250864f))) (q (q (w 0x874131421185fa 0x98a0a7c14f0422 0x8040d6894b0326 0x1bf425286f68423) (w 0x218a17ec14f100a 0x171c06684d70e22 0xbf4230821110f2 0x1a5c112826302e2)) (q (w 0x85c0a781df0442 0x894131414f829e 0x1c4c1494211843a 0xcf612d80cd05fb) (w 0x84c04a825104b2 0x1a5c1088171029e 0x2e42c4414f8442 0x2ac32b4211816e)))) (q (q (q (w 0x1d5447086d88697 0x10061e289f10a6e 0x135e39f823f0fa9 0x914270c7790529) (w 0x8f603384d7047a 0x16418f862b022d 0x90c11f87d8848b 0x8f226bc09d1552)) (q (w 0x1c3c0d7423d837e 0x2a8a0d7c2950a62 0x19c49544ed878a 0xf64178898d0ca2) (w 0x1aac42588a70702 0x14142a984b30dd2 0x17a443a8865022a 0xad416282bf154e))) (q (q (w 0x3c41cb86eb065e 0x1b6406686fd08aa 0xf844dc40838106 0x220404187e4858b) (w 0x1acc1f083bf0776 0x19421c0c32d11aa 0x101437e89bf0592 0xa0c34c8083067e)) (q (w 0xcb446a83810992 0xeec440857b077e 0x602041c6b307c2 0x20c19688d7131a) (w 0x1a62041c6b307c2 0x10d411e84cb0506 0xf844c684d10ca2 0xcb437e86b30d06)))))) (q (q (q (q (q (w 0x1ea41fe40838106 0x290c18b8a66847b 0xb2639a8a428507 0xe0633d83e11195) (w 0xcb41c084910991 0x20c25486b307c2 0x10d61a481688703 0x290a277c6b314ea)) (q (w 0xd541bc8a671072 0x13bc06683e10772 0x10d41dd43558d66 0x12fc277810306aa) (w 0x16c412f86b307c2 0xe0433d86b3055e 0x20fa081c0830952 0xb9446a818108c2))) (q (q (w 0xa1c08182b508aa 0x19ec359832d0702 0x1a02081c0830952 0x3341968aa514da) (w 0x20c25484b30e9e 0xb6416486808303 0x1acc1f08181077e 0x4620c0c0830952)) (q (w 0x1f6438781db0eca 0x12a4149809d0a62 0x76c112865483b7 0x19c431e8235148a) (w 0x3c40c084a90c1e 0x97c259874f04b6 0x132c0c0c0830952 0x82a0edc6b307c2)))) (q (q (q (w 0x140c03f875d03ae 0x274254811502b2 0x75e118812280ff 0xc6c164ca4110b1) (w 0x124c0eb8a6286ab 0xcb435983e111ae 0x42c19b809283af 0x70c03f80cd14ea)) (q (w 0x3c4118866f145e 0x183c33c83e10966 0x12a4112865502ba 0xf8446b8a6306aa) (w 0xcb434083150d66 0x299c0eb8a450952 0x40c25f82ab0926 0x298c11a808303b6))) (q (q (w 0x1acc1f088d70926 0xaa4553407f865a 0xf840c084c88107 0x187a03fc07f0d66) (w 0xfea078c46f094e 0xe9449541038bda 0x15bc39387a7022e 0x129c37e88e10af2)) (q (w 0x58c396410b80ce 0x58e0bd84610362 0x5ec230894b08dd 0x25620c0c6b30746) (w 0x118409b8181080a 0x1acc09b88d30746 0x75e12d87e68303 0x76e22784690df9))))) (q (q (q (q (w 0xe436683cb0215 0x17221aac6d90302 0x132c22786fd048a 0x1b640c0803906a2) (w 0x4dc1aa860304f6 0x42c366839f0d66 0x1b640c080390d9a 0x80c118846e8303)) (q (w 0x60442987eb11a2 0x6061d181370d66 0x5ec4ce84c3043d 0x7042e4424588c2) (w 0x91401c86fd06a3 0xe8c09b86b3036e 0x1f040ed42458302 0xf1436c83fb0ae6))) (q (q (w 0x1b320edc2450302 0xe41e286d90216 0x5ec10f410b8302 0x60443281da8303) (w 0xe8c359810b0dfa 0x1744492410b8db2 0xac1e2844f0d82 0x6dc45785bd10fe)) (q (w 0x27444ce88cf0d96 0x5ec23086c504e2 0xac51888528057 0x267436581b7026e) (w 0x129c35983a308c2 0x42c25386c10216 0xae08584a70b7a 0x1184202804512e5)))) (q (q (q (w 0x9d413c80f102c6 0x1acc1d181370056 0x9d413c80f08057 0x1e22022c1370d66) (w 0x4dc35982710442 0x129c36281a68303 0xe8c35981770216 0x5ac39f41a78456)) (q (w 0x76e46d8251019a 0x45a10fc31105c5 0x76c066825b0336 0x4520cdc1bf11b6) (w 0x69c0c041db8e3e 0x60401581ce8303 0x23540208642834f 0x5dc22b88d1033a))) (q (q (w 0x1d64116804501e2 0x52c0d386cb0ede 0x604429802b0072 0xe8c08584a70cba) (w 0x1d6411a86b3026e 0x60442986cb0ede 0x197401580390296 0x832022c10b094e)) (q (w 0x1da43e240f1813a 0x1b1a09bc1bd00b2 0x89c08584a7008a 0x29b401d8714808b) (w 0x69e12d89f0833b 0x137c2a685690d81 0x16642bc8557033a 0x25c04d869f0b3e)))))))) (q (q (q (q (q (q (q (w 0x214c0df80670f6e 0x187401580390302 0x42c25380450eb2 0xae08584a70d96) (w 0x11605583e30c11 0xa5204bc1bd0b95 0x25ea04dc25b0392 0x22142ef410b88c2)) (q (w 0x24c20c0c6d30d62 0x17a435e86511316 0x67c231419d8de6 0x9164eb85ea839f) (w 0x1a6a1aac9ef0dad 0x279a1c0c6ff037e 0x1a321cfc1070f5e 0x266c36b43a59276))) (q (q (w 0x1cbc16b43cb84ca 0x294a16bc4cf02fe 0x2364064443582f6 0xe9c04c44ef899e) (w 0x1bd2283c5a708fe 0x150a286c67d0946 0x1c0c295454187e2 0x35c33b452b8b7e)) (q (w 0x5943e6864481af 0xdfc05083608a8f 0x9c01288048ad3 0x169e00f88e6804b) (w 0x16ee142818d1345 0x151c2e8c9a90f1d 0x5940f58807031a 0x268c09845478402)))) (q (q (q (w 0x280c41245ed937a 0x2414280890b76 0x85c2a388fa8b77 0x51c3ff454783d6) (w 0x142dd8547150a 0x28641dc89648b77 0x9340cc849906ea 0x9441285470b76)) (q (w 0x12041018415000e 0x18660f5821702ca 0x1c30c88e908c5 0x105410b816509a2) (w 0x12060f584810406 0x22ec11281750f39 0x186626782b50b16 0xefc30ec2f90995))) (q (q (w 0x186231ec4cf07ba 0xb6a30cc1e90426 0x18f430c8a7b0006 0xe8c1e78a2d07b6) (w 0x133c12a88fb04a6 0x20f411385e885b7 0xb6c1ce80cd0576 0x67230cc6d914fe)) (q (w 0x27dc4af419d844e 0x92413c88b51356 0x62c26886190496 0x7a41e78a2d0746) (w 0x1a0cec19d065a 0x89418e813102e2 0x6dc0a482170356 0x10c448f8469083a))))) (q (q (q (q (w 0x1c8c02b82d9085a 0x1e9c38687c1140a 0xc54470856f0ae6 0x1be451686fd08c6) (w 0xaec19683a309a2 0xf1410e839d14fe 0x6741d186d9116e 0x29f44c5832a833b)) (q (w 0xc7600782bb0072 0xe7453f819d0316 0xcae43f81f2833b 0x2372216c141129d) (w 0x10b42648a1703fe 0xe7418e8a7e83ff 0x15ea18ec3a307e2 0xd443df443181d6))) (q (q (w 0x17a4553801486a3 0x81c154809d0156 0xd440a58a7e88c7 0x19c51684630dfa) (w 0x1bf425b873886a3 0x2a9c27a8a7d013a 0x81c1548a2d079e 0xd4619683510072)) (q (w 0x1176485842d08b9 0x81e10383510029 0xe8c18a881f1169 0x1bf41e280050006) (w 0x81c1ab86d90156 0xd5c15483a3116e 0x672103c2ab040e 0x81c33582ab0552)))) (q (q (q (w 0xd462c588ba833b 0x28b4103866b033a 0x164c2b8419d8552 0xf3c1d18a2d033a) (w 0xb640668916840f 0x132a231c8ad116a 0x1e2c39c819b1146 0x66a25bc32d079e)) (q (w 0xcb41e78739015a 0x9c40ff40ad8dfa 0x12dc22d8183015a 0xc37e820700ce) (w 0x28b40ce8593000a 0xe8c1e7832d0072 0x14e433f8294815b 0x1b64472892b0aae))) (q (q (w 0xb64477825304b6 0x1e2c39c84c5000a 0x164c37e83bf05f2 0xf3c1d18a2d033a) (w 0x19fc0d74183865a 0x237c23441af84b6 0x113c36c83150cfe 0x164c37e81af0996)) (q (w 0x3341e78a2d033a 0x13d439c83a30306 0x15c405683cf065a 0xe8c516819d0b26) (w 0x9e409240ad879e 0x166c0ef822508de 0xe8c516819d0b26 0x118c19680ad079e)))))) (q (q (q (q (q (w 0x1400186fd055e 0xe8c516819d0b26 0x66a056c207079e 0x2b4191418380ce) (w 0x6760748430815b 0xf1436c889311c1 0x674329825b0dfa 0xefc023895e835f)) (q (w 0x5d444e8739035e 0x28b41e7874b02f2 0xe41d180ad033a 0x17220d7c32d12ce) (w 0xe7437e80ab0e0a 0x1c94335825b1526 0x9e44e4846f0112 0xef404783cf04a6))) (q (q (w 0x2b40ce81af0af6 0x1d20ffc3a3065a 0xd741b182dd1122 0x15bc3d3877d060a) (w 0xc8418a88e10576 0x1be437486ab0c62 0x6bc2bd80770dfa 0xe7436c83c5015a)) (q (w 0x6744b68a7f03fe 0x1ce41d180ad035e 0xcdc4b64075865a 0xcb41d1819d00ea) (w 0x1d605681af0af6 0x9c444e81a904a5 0x259c01c80750353 0xf3c1d180ad033a)))) (q (q (q (w 0x9fa03ac32d145a 0x3a429688ef0462 0x24344aa81a9019a 0x1b6418a84cf145a) (w 0x2ac1e782710dfa 0xe7419682210cd6 0x2b61d1807507e2 0xe4007898b0515)) (q (w 0x88433580ab015a 0x1b641f8839d0dfa 0x1d2056c3a300ea 0x19fc39c419d863a) (w 0x22f20d4c6fd015a 0x6740c5866b0156 0xe8c03a83f1073a 0x12ec13c87d0833b))) (q (q (w 0xf1428f844f0996 0x16641fd83fd08d2 0x2b40d4819d0af2 0xfc41ce86d9062a) (w 0xf3c1d186fd00ea 0x102c45c4075865a 0x11ac1a283d506fa 0x155c18a88e107fa)) (q (w 0x17fc36a85990af2 0xcb449083cf04f6 0x1d425286a70dc2 0x1b5418a8986815b) (w 0x12941e786f7015a 0x5742cc857900ea 0x2b603a84a5104e 0x57615584910f55))))) (q (q (q (q (w 0x6761e288e10ded 0x132c22788690ded 0xf3c13c86d5033a 0x15e403a84a5065a) (w 0x9d4080419d8b32 0xcb41e7819d015a 0x2a407a8030815b 0x16c2da807300f6)) (q (w 0x13cc14a85c510c6 0x248405685390e4e 0x1a9c314832d0472 0x1cca018c075094a) (w 0x209a054c075094a 0x1824393819d0462 0x40405482210cce 0xcb4018869504e2))) (q (q (w 0xc61e78075094a 0x14142a98a0514fd 0xbbc05240a98c12 0xf142658a7f08ba) (w 0x1ddc2a9856f11c2 0x248428185050e1e 0x1b5437b86a70c52 0xf3c03a84a5065a)) (q (w 0x136413087d8814b 0x7cc03b876509a6 0x20b4066825303aa 0x2a402f8063014a) (w 0x13d439c81c70386 0x1b8419682391242 0xc437b86a70c52 0x199c05583cf0202)))) (q (q (q (w 0x1712052c075094a 0x1bdc05280390382 0x29603a84a50062 0x88439c81c90b89) (w 0x129401886f7014a 0x894413403180ea 0x1d42528279014b 0x2a619683cf04ea)) (q (w 0xd7a056c93114fd 0x1c405084731312 0x14c43be80c1073a 0x129405486670526) (w 0x9c439c825b00ea 0x1b52060c32d079e 0xefc17682ef0706 0x53406680cf0e96))) (q (q (w 0x5a424a80f102b2 0x1a9c31486e106f2 0x1dac13a8279104e 0x2a433382930a62) (w 0x1d4252827b0bfe 0x29fc138873904b6 0xe8c06083f1065a 0x2fc36a40c1879e)) (q (w 0x14dc3aa86f70182 0x96c03a84a50526 0xcb41e782710e72 0x2744fd85c48183) (w 0x2a433380c10072 0xf3c19682710e72 0x209a054c075094a 0x30613a8279046a))))))) (q (q (q (q (q (q (w 0xcb2078c2bb0f3d 0x2a42f283cf0182 0xf3a054c075094a 0x2b2060c0a90202) (w 0x24a4167839d1312 0x5c4265803907ba 0x94c128882713f2 0x1294054822714fa)) (q (w 0xf3c516832d00ea 0x2b606087250746 0x204406180f90525 0x14c42b786d51312) (w 0x306281870f09ee 0x25405c8115073a 0x17fc1138a7d015a 0x3a407380eb0b1e))) (q (q (w 0x12941d18253019a 0x2b619680a900ea 0xf74513414d8426 0x6a61a882b4833b) (w 0x4960ae819d024a 0xe7404f80c11045 0x17fc1128827024a 0x134416d80cd01ce)) (q (w 0xf3c1d18a7d029a 0x2a403a84a5145a 0x30619680ad03be 0x302092c2db09a1) (w 0x3ac09240c1844e 0x2b40f480c10b1e 0x1d4252832d0746 0x2b611087390152)))) (q (q (q (w 0x17140e4862b10c5 0x113c36a86f7062a 0x33405483cf0996 0xdba060c075094a) (w 0x2ac2f28015057e 0x4963338095013a 0x24a4092884f114d 0x3ac2c783dd0b26)) (q (w 0x49651680ad01d2 0x1b541e2832d019a 0x12941e783a30182 0x23bc4aa40c180ea) (w 0x1412a825302e2 0xcb405480ad0182 0x28ec37b414d879e 0xf140a68039033b))) (q (q (w 0x53603a84a50daa 0x94c22e88ef098d 0x94c4ea858e835f 0xf140ce41c38e96) (w 0x5340e180390daa 0x129405480ad0182 0x5361d1832d00ea 0xef4129808f0655)) (q (w 0xf3c1d180c1029a 0x30605680a9065a 0x1e2c46e823113f1 0x28b41e787eb0406) (w 0x30434a80ad0152 0x3061968075094a 0x1b5419683c50249 0x12941d183cf0182))))) (q (q (q (q (w 0x6ba092c0cd00ea 0x2a4092825303c6 0x3041ee832d015a 0x250a0a6c3cf0746) (w 0x94c0f9800905da 0xf3c1d180c107ba 0xcb4054814d015a 0xc5401840ad824a)) (q (w 0xfc41ce80a90dee 0x12941d180ad0daa 0x874052403180ea 0x1c3c0b64075831a) (w 0x1a52054c2930a62 0xe412d80a90442 0xc403a8807019a 0x38c489825c80eb))) (q (q (w 0x2a12054c03101d6 0x209a056c0310806 0x54c4af81ab0326 0x2a4056858f0b4e) (w 0x8743718031049a 0x5c405240a980ea 0x1d40548807014b 0x29203ac21d0062)) (q (w 0xc403a89bd043a 0x39c41585fe814b 0x1c3c37d825d0a62 0xc434a882312ea) (w 0x1ae411085e5019a 0x23ec2f680b90166 0x8ea054c0310212 0x52447d80cd02d6)))) (q (q (q (w 0x26f40c880a9100a 0x1d40528039142e 0x4242f640758062 0x2a603380dc814b) (w 0x97413882fd0d15 0xbf430a40ad84b6 0x2b4075876704e2 0x24e2056c0cd04b6)) (q (w 0x1c3c2988293044a 0x96c1388279022a 0xa4c110869a8183 0x17ac411870f0a62) (w 0x1d424f80c10d7e 0x2b405c80b304b6 0x201c4a38285019a 0x127c2558031137a))) (q (q (w 0x18da056c09500ea 0x32c01c40c1844a 0x87434d80c102e2 0x208c38785310442) (w 0x97435f85eb01ce 0x2e40568075093e 0x27e2059c0cd0166 0x8944ba81258826)) (q (w 0xc412680b3043a 0x193c3d140b3815a 0x1f342d0818d0182 0xc400180b311f6) (w 0x1d60568075093e 0x63411285d10c89 0x2b403a80a50402 0xed424040758062)))))) (q (q (q (q (q (w 0x4bc0a98403104a 0x201412e80eb01d2 0x1d601880750a8e 0x1d4056c4e50061) (w 0x19bc256869480eb 0x30620189048167 0x20a6c8110b39 0x4c079860f0ce2)) (q (w 0x314061823f006e 0x13e4149811900f2 0xd7c2b285390e4e 0x13aa000c09f1036) (w 0x5f2009c075015a 0xfc43cd403788c2 0x1e61f88a5c80eb 0x2a4a062c48708fd))) (q (q (w 0x13bc28340f387e2 0x5f6002890282db 0x10d20aec2b302b9 0x280441841918b5e) (w 0x6be1558ab2833b 0x6c20e1c2a1054d 0x20a0e3c17b08c2 0x28043804083855a)) (q (w 0x78e0758a3e83bf 0x13820d0c0b70341 0x520ffc059037a 0xe3c4db40c18182) (w 0x8ee4cc8362840f 0x13fa11fc2d90e11 0x936009828d093e 0x93211dc5650475)))) (q (q (q (w 0x1214190823b0e4e 0xc437d80ab0806 0x11211dc013051a 0xc842e282bb00b6) (w 0xc420186ef090a 0x4c146823b093e 0x4c12e80310182 0x8ee44686da8183)) (q (w 0x120a056c0ad0181 0x9c412987eb0066 0x9e413a89a88183 0x9860758a8a849b) (w 0x132213ac8bf0231 0x296c01c4285849a 0x1312153c05700ce 0x105420986eb0192))) (q (q (w 0x4c0f5873685b7 0x9c43c682de8027 0x16b44cb800a85bb 0xdfc42342df899e) (w 0xbbe16b897285db 0xc7603388290ee1 0x133c2878a1b1199 0x48c088432382f2)) (q (w 0x28d40e0875a8223 0x5cc51e412384ca 0xcb626782df0657 0xbbe1f882ef0a85) (w 0x1c54091839b0d15 0x10a2091c92f1266 0x24cc49781231476 0x5ac118806707e2))))) (q (q (q (q (w 0xe4267813b124e 0x1ea4470412385de 0x150a1a8c0671256 0xdbe1f882df02ee) (w 0xf3453b835101ad 0x1040cc8093021e 0x2416b872f05b2 0xdbc01f844d088e)) (q (w 0x3c01c812305be 0xfc419884ef05de 0x7bc242403f899e 0xfc12e40418672) (w 0x6640b0403f87e2 0x35e3d18a2910ee 0x31406b836502d1 0xfc16d84ef090e))) (q (q (w 0x192a01fc3f108da 0x35e32b85d700ce 0x43e077876d0645 0x21cc1c780930221) (w 0x12c17582a9055e 0x654201828f021e 0xfc426789a7121a 0x11e40f581ef1352)) (q (w 0x24e12a84ef007e 0xb41b483670051 0x4d4154887300d6 0x9541f8804b05d6) (w 0x25418e4029801e 0x126c43982d106e6 0x55401487fd0b16 0x26a420783f1099e)))) (q (q (q (w 0x7ac0f7847d03aa 0x11e40498039050a 0xfc20184ef007e 0xa40bb84028053) (w 0xfa014c03f1352 0x3c11b402d8806 0x23d4016832d0127 0xa14014826d04ee)) (q (w 0x13bc1f8847903d6 0xdca014c03f1352 0xaa424182c10932 0x4d4175899f0672) (w 0x9dc3e1876d0096 0xfc4267817704a2 0xfc4d480291282 0xa62a0803f0806))) (q (q (w 0xb6514819910ed 0xa2087c7e90bbd 0xfc4d484ef005a 0x4461c383528053) (w 0x21dc08888131191 0xfc20784ef090e 0x72451741118052 0x8428088368247)) (q (w 0x6423e80cd016a 0x660bd825110f2 0x14dc3d387550205 0x58c00c809b0a62) (w 0x1fa434286050bd6 0x16c0e484af09d2 0xfc25086ff0b96 0x26e1f889330052))))))))) (q (q (q (q (q (q (q (q (w 0x14dc25a87551249 0x5560e482950b46 0x96c13380190bf1 0x19d42ee816302aa) (w 0x16c0e484a30fd2 0x26c36786cb0b7a 0x44421489330ee2 0x6601f802907e2)) (q (w 0x6404dc13b138d 0x6601f80290796 0x24b20aac09d07cd 0x6562148381037e) (w 0x66633687e90bd5 0x1772087c10f0cbd 0x2ad211bc7e90942 0x19741e4859f0af2))) (q (q (w 0x6540cc810f046e 0x44403383f10852 0x6600c800f0072 0xa409d89c7007d) (w 0x6601f84030032 0x46401c805702c5 0xa41188018807f 0x6427784068033)) (q (w 0x6419c81e68053 0x17c413386848223 0x8042e041958f66 0xa4088854303ca) (w 0xa600c83f10916 0x1ee40a586230f91 0x141428c81a50223 0x5ec01c8067022e)))) (q (q (q (w 0x94c12880cd02d6 0x641f8854304e6 0x26020ccc0ad0052 0x7940cc41e7891e) (w 0xa40f383f10a86 0x62014c4ef0032 0x285200cc029043a 0xaec1ae402983de)) (q (w 0x1b1425586e28333 0xac43b825c83cf 0x8dc25f8168846f 0x79412e827902c2) (w 0x79c39b802b015a 0x324015825d1452 0x96c14942378056 0xac064825d1452))) (q (q (w 0xde405f85790a72 0x1faa11bcab1046e 0x97411b83eb090e 0x15401580c90e6e) (w 0x99e15e820e846f 0xa22142c0ab0cc9 0xaf61008a630462 0xb0632a84a90cd5)) (q (w 0x51409f814314c5 0x101417281fc85af 0x20ba0fec58b0716 0xc5453282bb00fa) (w 0x7f418d86fd14ce 0xac35586310d06 0xde416b85590062 0xbcc21081c283fb))))) (q (q (q (q (w 0x106c515806500c2 0xe450287230332 0xde4018898d14ca 0x7f425486790c1e) (w 0x15bc3be87a7062a 0x88433785730f82 0xa22030c1fd0952 0x1f84024818d00fe)) (q (w 0xf7440788d50996 0xc401582e508aa 0x18405f40658ab2 0x1942c5831b06f2) (w 0x299c34082d70442 0x1a02030c1fd0952 0x39403f40658516 0x1564018802b07c2))) (q (q (w 0x22b452c88d480ff 0xeec1df83490092 0x225446a40e585d2 0x70e17284550996) (w 0xc6c52280a100c9 0xde416b858b1186 0x263401c80610582 0x1860fe84a90062)) (q (w 0x1961ee80e50385 0x2634032806114cd 0xb5c2ac80310056 0x291418a82c880c3) (w 0x12a416b88c30d02 0x299c1f8831b03fa 0x133c41f802b00c2 0x1564018802b00c2)))) (q (q (q (w 0x1244c681c280c3 0x115446a83dd101e 0xc401582e50ab2 0x124267883e8093) (w 0x1262ac80310056 0x148c032c2bb14c9 0x29140d9837f00ae 0x298c385816502ce)) (q (w 0x133c16b803102e6 0xac53383f10636 0xff418b8a4281cb 0xdfc14c870f0ade) (w 0xc6c01c800f148a 0x6ce0158a6707e2 0x290c4ca88350e85 0x12a40c582c114ce))) (q (q (w 0x19441741c38366 0xac53383f10636 0x7f618a868080cb 0xc6c04f81c300ca) (w 0x70e0158a6707e2 0xb04055828300c9 0xc6c0e18a45044e 0x1a02032c02b07e2)) (q (w 0x19bc06a85571256 0x3541218aa881ab 0xa9c16c81491052 0x298c11188c7035a) (w 0xb0405582331296 0x1941bf8a45044e 0xfc418d84cf0062 0x101c0d9802b14ce)))))) (q (q (q (q (q (w 0x101c0d980e50ab2 0x252c05340658ab2 0x6cc07288d5137e 0xea426785590062) (w 0x20f2053c02b00ca 0xdfc20f82bb05aa 0x113c522849b14ca 0x29c148822d0926)) (q (w 0xc6c533806507c2 0x1842ac802b07e2 0xf144058a6a80cb 0x107c264844f14ce) (w 0x18424d82010522 0xd7a053c5590926 0x115c15e40d588e6 0xac15a85b102ba))) (q (q (w 0x12416b85590062 0x2912072c06500fe 0xb041fb822706fe 0xecc3d3814b0ade) (w 0xeb41b6831b0e46 0x178446a83c505b2 0x194030802b0e8e 0xc542ac803108ae)) (q (w 0x291455182c082bb 0xe424b815c8367 0x10145328a6312b6 0x299c07282d1084e) (w 0x29c2ac8031083e 0x2842ba40e594d6 0x70e51d866e82bb 0x88e34c87b50801)))) (q (q (q (w 0x1fc11184a90385 0x6ca0e1ca67078a 0x1940e182210466 0xe453383c514d6) (w 0x115c0c684cb02e6 0x156401880a714c6 0x1fc0e182a4831b 0x256c01c8a6b00ca)) (q (w 0xb0c002833f080a 0x298c22b85b10556 0x1242ac8031014e 0x5720d9c02b05ae) (w 0x29141e28a67062a 0x6cc14082330996 0x298c22b8a6b0636 0xb040188559014e))) (q (q (w 0x154c4f341b3856e 0xdc404a820d0a4a 0x6cc15f8139066e 0x16c40328061056e) (w 0xba416c82d70092 0xac22b818d11aa 0x10144ad80390296 0x29c53185590062)) (q (w 0x1d320d9ca650582 0x132c09c8281016a 0xdd41b683ad066e 0xb643918a668447) (w 0x8cc28a86988487 0x13540508471148a 0x14a42c0820d0412 0x90c2ab85510a72))))) (q (q (q (q (w 0x52c0d982230636 0x1014532895b0072 0x29ac03280610582 0x63446a82e901ca) (w 0x15640538a6308ae 0x1a62072c02b0062 0x132a0d9c66f0952 0x6cc2ac81c3034e)) (q (w 0x1d445d8138834f 0x1e9c53282430636 0x263401c81a70a62 0x19403080e50442) (w 0xb5c02485b114d6 0x115c0c688d505d2 0xc42ac80a714c6 0xc7c09140498056))) (q (q (w 0x29ac53385591486 0x6cc03f813b057a 0x12603280490462 0x52030c8430cd9) (w 0x26d201ac0350442 0xa22032c593081e 0x50c4c7878d0466 0xf842c98065028a)) (q (w 0x12bc33d4065890e 0x8c44d4407f8d8a 0x1cdc110827d0fb6 0x223c144804900ca) (w 0x124032820100fe 0x6fc2308038814f 0xde4317889f0f86 0x29c2ae8a7310e6)))) (q (q (q (w 0x12bc36586c10bf2 0x1fc4478737078a 0x29e024848700ca 0x29cc43983791151) (w 0x1cdc02484870aba 0xa24118861081cb 0x804053867701ca 0x1fc44783c504b6)) (q (w 0x156a053c04900ca 0x223c0538915069e 0x124243806500fe 0x1d240fc89a8814f) (w 0x138c1b140e5818a 0xd415d80a1082e 0x1d8c36483ff0192 0x107c10e822d0fb6))) (q (q (w 0x115c072832114be 0x5a431d80490e6e 0x4e630380a68247 0x16142b189d906c5) (w 0x1b4a0c6c2bb082e 0xffc0c686f11016 0x18ec10e822d0fb6 0xb4c07280350642)) (q (w 0x121c3d68169083e 0x16720c6c2ad0092 0x1df429c856f07f2 0x2842f141a78aca) (w 0x69c0cc835f0cca 0x8ac10e80e50642 0x6661e28049027a 0x8943ed843309a1))))))) (q (q (q (q (q (q (w 0xe2c01a81990c76 0x115c0c683790726 0x29c1568049078a 0xd7a0c6c139089e) (w 0x20442b7877d013e 0xcd4167419986fe 0xf145508199006a 0x29c15480ad055a)) (q (w 0x25d40c681390a2e 0x100c06241998092 0x291c0cc8321034f 0x6660248975031a) (w 0x89c0f8833b034d 0x63405681010332 0x40602489750272 0xab411682350c75))) (q (q (w 0xab409187ac8273 0x1cdc22b8487014e 0x1244ba810107c2 0x160c26a8aa48247) (w 0x28415d83610ac2 0x2641ff89c70ec6 0x48c1bc838b006a 0x115c52f81390d92)) (q (w 0x25d408083e10e6e 0x29c1558049090e 0x14c410c84828133 0x2843ec829303aa) (w 0xf84364876314e6 0x18ec11282310512 0xa4412d8049090e 0x29242fd41018986)))) (q (q (q (w 0x1c3c3aa83f90cee 0xd41bc85310a6e 0x1f41b041238716 0x1a4c4a2818d862a) (w 0x19bc309856f0efa 0x16740a686970d0e 0x12423681230526 0x48e1c5803506f2)) (q (w 0x48c2eb88a90bbd 0xd408082870502 0xf141bc83930716 0x26412d80a7055a) (w 0x177c5578a468247 0x16320a6c5e70bae 0x1f4c20b84670622 0x263401c82bb037e))) (q (q (w 0x145c36b86d3095a 0x1f043aa88110cee 0x14c429a85370e1a 0x107c259846d0526) (w 0x6320ccc0490f5a 0xdfc2b789450efa 0x19bc30986931022 0x66434b86870d1a)) (q (w 0x96c1e2846d029a 0x5a431d8281030a 0xab42618291090e 0x29c16980350132) (w 0x53602481230f5a 0x2514470854f082d 0x2cc34987db07fe 0x107c1e286970d1a))))) (q (q (q (q (w 0x61a0c6c0490f5a 0x61e02480ad0806 0x1d543a0888b0da5 0xa4c29885370e1a) (w 0x1eb420f83c5031a 0x1243ed83ff006a 0xb4c0a68227030e 0x18ec14087ad04b6)) (q (w 0xa44243812302d2 0x12405382ad0986 0x18ec14386070132 0x121c148812302d2) (w 0x130c05382ad0092 0xba444b40998132 0x48e5408034814f 0xd20a6c1c90b95))) (q (q (w 0x182404a80cd13c6 0x1840338721022e 0x124110898d0072 0x1c9c33d84eb0a86) (w 0x6362a488e10af2 0x13ac0c68aaf0cdd 0x53414b418d8a92 0x23842bc85390946)) (q (w 0xe455189ba829b 0x8844c6823300c2 0x244275814d0d36 0x2641e285490946) (w 0x2441e2818c829b 0x204204cc099029a 0x89c030414d871a 0x6401a80ab13ba)))) (q (q (q (w 0xa3c51e418d8092 0x89c116820502e6 0x13ac267800f046a 0x26ec339814c8333) (w 0x641e28199006a 0xea40c685490092 0xd454080990a86 0x53602480990032)) (q (w 0x63630380d90271 0x69e22b87c312e9 0x26c1bc85a50ec5 0x12400c803502d2) (w 0x6452080348137 0x5720d9c0490132 0x19dc4e3876303fa 0x5b400c8035078a))) (q (q (w 0x12404c814d090e 0x1b220aec22d0d92 0x26400c80350256 0x26c2f8412b8092) (w 0x19dc0958393111e 0x69c0ae863b02d2 0x19ec26787370cea 0x2640a6848702da)) (q (w 0x61a04dc1b30092 0x8b409c8227034e 0x1a0418a88590baa 0x6cc04d80650cee) (w 0x26400c8035099e 0x196024814d090e 0x97c3fd8a3d001d 0x230c0b48233044e)))))) (q (q (q (q (q (w 0xbdc33d84cf045a 0x1cdc21c89750886 0x264243816d0752 0x26e024814d00ca) (w 0x97c095c55b07d1 0x40209cc48702d2 0x4e41a783e901b2 0x25d404d86770ce6)) (q (w 0xea417b87370872 0x534243816d00ca 0x26400c80350cf6 0x1f2426b40658092) (w 0x252c118803914e6 0x1b2403284af099e 0x1cdc4ba843b0ec6 0x12404c848702da))) (q (q (w 0xc842af856a8137 0x271c3b1809b01ca 0x3640c686c90202 0x6401a83c5111e) (w 0x19425786c10e6e 0x2640b6840f06f2 0x1c2a04dc049090e 0xbdc1ca8449034e)) (q (w 0x24541f486070986 0x64267834f0136 0x121c0b68737081e 0x4aa04dc0490132) (w 0x112430f82f7050e 0x133c26181df0402 0x5a403284af0e6e 0x12404d84870132)))) (q (q (q (w 0x29cc1bf800081b3 0x63411583210d92 0x115c439819d01ca 0x26c0b480d912ea) (w 0x12bc00c80350d82 0x264243873700ca 0x5a407240018092 0x227c300409b890e)) (q (w 0x19c38381811476 0x10ec4a5803901ae 0x8c44e3810112ea 0x26c1bc88c301ca) (w 0xd426783c5034e 0x5b420780650032 0xea41ee83e1090e 0x41d3874903aa))) (q (q (w 0x5b420180490132 0x60248099090e 0x128c4dd899310b1 0xd4540854900ca) (w 0x26400080490032 0x150c1d4819880cb 0x603280010132 0x51409f81430409)) (q (w 0x2660c785ca80cb 0x15bc3be8a8106b9 0x144076409b87fa 0x26c18682ff00a6) (w 0xc8444084590a92 0xb9400083bf0776 0xd41bc854309d6 0x14603288c3071e))))) (q (q (q (q (w 0x133c491817304d1 0xe441c9838f00a2 0x13ac03288c305ca 0x8d410240518a86) (w 0xc54048405180a2 0x146116805080a7 0x26e4dd805310b1 0x1460288a810a92)) (q (w 0x14401a89e100f1 0x13ac2a180010092 0x4d4242405180ca 0xdc41de88fd010a) (w 0x1e419a886b05d2 0xbb44dd40d78032 0x1524029854905b2 0x402880d7006a))) (q (q (w 0x14e2a184eb0092 0x13ac02880d70245 0x36602480010a86 0x406b809b0069) (w 0x150c27580d90a92 0x9d204dc04900a2 0x152404c809100b6 0x406b80350156)) (q (w 0x1242a184eb05b2 0x89c029409180a2 0x14e06c809100c2 0x24603380ab0741) (w 0x26601c822700c2 0x1840b980910071 0xd403282270e16 0x124275805101ae)))) (q (q (q (w 0xefc06680d90136 0x402983bb0642 0x2ac1b140918a86 0x14406b80350ac6) (w 0xeec19080d909d6 0x150c024800100a6 0x39604d822700c2 0xe4230828f10f5)) (q (w 0x184072858509aa 0xd41168227040a 0x26c275805101ae 0xffc2868881077e) (w 0x1242a1800100a6 0x144024847702d2 0x150c00080530776 0x3944df809881cb))) (q (q (w 0x14406b80350122 0x33406c809b09d6 0x14c1dd8321077e 0x6642a180490002) (w 0x29ca028c0530136 0xf04364876300e2 0x1d240ea87450116 0x6401a8a2904b6)) (q (w 0x121c0b484551186 0x8943ed84390462 0xb4203863b10ee 0x12402880010eea) (w 0x434033878280a7 0x159429c82930d1a 0x14c19089d906be 0x1f6c21d81ad0072)))))))) (q (q (q (q (q (w 0x59c0b28231044a 0x96c43b84551186 0x6401a84cf1452 0x101c31d816906f2) (w 0x121c0008775005a 0x61a029c04900a2 0x1440008407090e 0x89402987370092)) (q (w 0x1dd401684070c76 0x14e02480510002 0x8943a286470511 0x2b443f81610462) (w 0x124514802d0e6e 0x14c02880010eea 0x334190881a8123 0x2661df83bb13b2))) (q (q (w 0x75429882190e91 0x29cc05080710526 0x10e404c86c90ec6 0x96c11882250fb6) (w 0x230c1bc80531452 0x11540b4858b006a 0x12424388770122 0x14e02880010eea)) (q (w 0x14c038c2010c75 0x1440168a290eea 0xa12000c0490002 0x1261af835d0576) (w 0xfe41fe83131419 0x1740e0898480a3 0x246243816880a7 0x16ca01fc299007d)))) (q (q (q (w 0x24431d409990c6 0x36618c88868137 0x1922072c1bf08d1 0x3b626787e30436) (w 0x25aa080c7f10191 0x2b2091c0050032 0x11aa095c03103ca 0x4e616582cd0e56)) (q (w 0x1d5449280f700e5 0x1c2039c31f09e2 0x1c651480911402 0xc5c02d8a4b0a09) (w 0x169c1a540f78b6a 0x1a342db8a7301ee 0x20620a6c6930d12 0x36c337897308fa))) (q (q (w 0xc2db8839019a 0xdd41bc89910d16 0x1a340a68019003a 0x1a22010c06b0042) (w 0x20dc50283790e32 0x1ae08b85050aa6 0x36e1f883351321 0x2035c10d00d5)) (q (w 0x5360228657100a 0xd640aec0f70b6d 0xc5c11e8a0482e7 0x15c0a681730b6e) (w 0x25143498689003a 0x1a3400f802101b6 0x10c07086148043 0x53639d881881c3))))) (q (q (q (q (w 0x1a6010804300d1 0x1ae34680d300d5 0x1a3402b81210a09 0x195c04a85468243) (w 0x19bc09086090232 0x17cc034806b0243 0xd5c01082c300ae 0x1ae02b812080d3)) (q (w 0x1ac090c2390001 0x1a4c010806901c2 0x185404284c080d3 0xcd41f880210086) (w 0x2035c0690d12 0x1fc4023806f029a 0x84034868900d6 0x11e01680708043))) (q (q (w 0x1a61f880190055 0x582035c26b1105 0x121c060806b0462 0x4e009802a80df) (w 0x1c609f81430649 0x286404680890a8d 0x17aa044c1eb104a 0x652046c5dd0942)) (q (w 0x111a060c25b04aa 0x217c36940e1949e 0x60613d89bc82e7 0x118407089c31361) (w 0x52c37940e182f6 0x1cfc039851a830f 0x1ce02c81c1099a 0x4620c6c0ab0d79)))) (q (q (q (w 0x19ac04e81870ee6 0x194411985e90442 0x63e11581fa830f 0x61a0cac1c10481) (w 0x15fa0c3c65113ea 0x274083419981ce 0xb641e28576833b 0xeea0d9c3c3077a)) (q (w 0x1c3c16c856f085e 0x6cc06681170c2e 0xf5c1e8834c8383 0xc421586e90d56) (w 0x1ca0e1c02b072e 0xbd420683d90312 0x39409c8345096a 0x6f418f83ed124a))) (q (w 0x15e42cc86fd00b2 0x194437486ab13d2 0x17240c386990db2 0xac01883970856) (w 0xb3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,186),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,14966702233),(9,15705260215),(10,14362787926),(11,1094503916228755635),(12,16309280983),(13,15238852613418789494818),(16,8966176086144683466816),(18,1094484123408851079),(20,1099011914439549075),(21,1982682),(22,139104530170029),(24,1982698),(25,121510397894811),(26,14362820694),(27,1058470171944280203),(28,1425454),(31,86446866914426674370256918),(32,1094498968694907027),(34,391858252256043022),(35,139104530170072),(36,1540331134025130066),(39,58337054090517623562469515),(40,123323420671525002857349186),(41,34155954825249610090799121),(42,15705260144),(44,16241770610),(48,138550948839478),(50,16913309882),(52,1827031),(53,1094480824873951402),(54,9335110971468977643707),(55,626471110534623181868555927722),(56,128658229903540),(58,986407080079843475),(60,1094495670428688586),(62,18943588268311194510422005431646044183),(63,15369715898),(64,93698687838172068329078806),(65,999917328266371207),(68,8966135553199758074039),(70,138553096077336),(72,139104530137257),(73,8228112648070554304680),(75,1134975280180764719),(76,157242377027610),(77,9335147001365306704044),(81,8080642294215360282803),(82,8965964399369407094918),(83,8966176086146227085451),(84,25841342136342),(86,1917106),(89,128655746875456),(95,193521630584920),(96,9297924710858509262909),(98,139104530219218),(100,133605495619799),(101,1441290429693173807),(103,15089733908563463725062),(106,12618090908758831423510),(107,8966176086696251818199),(108,1657386792527601681),(109,1094495120403849351),(110,211692274780913678),(112,1135036313881764015),(118,564568062502270435743052800142),(120,67103500542349300480794638),(121,990912328974688403),(123,463924093771759633),(125,950361788171845811),(126,108816532138533191453835302),(127,1004408282301333551),(128,1094496219915960474),(129,12988012083499487592462),(130,564568062428483459448483168406),(131,19193520150),(132,1094478076094898315),(133,1058470170803527855),(134,105559626489920),(135,6715299442754557706254),(136,1135026965078990887),(144,59),(145,133605092409491),(146,130304208887976),(149,15705006261),(150,194621209395299),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,35737282330641),(163,16040878255),(166,73450914353572713774268550),(167,102816619552880),(170,30239724191769),(171,95668787273862),(172,292766964819116057),(173,100067236438150),(174,7084013648398239924246),(176,1026919683100868776),(177,1058448728514699406),(180,16376332457),(182,1099011914909606109),(183,10994736881380184383498),(185,83569729544279),(186,76472970648196653763477643),(190,120410953146515),(192,9335146978823103660189),(193,842270994436988975),(197,1089993717652512882),(198,1089988765218693143),(199,1026926830530420896),(200,1058470169796796589),(202,508932599234871313),(204,986394433817034909),(205,6899883986427813683214),(206,157233854144537),(208,999917327058583699),(211,9335147006864140091565),(212,68916963040793071808077959),(215,122060623503573),(217,67103463608356794633158670),(224,8191340772500666187790),(225,599197436979070296833927888925),(226,16913350768),(227,1058448728581857422),(231,16040935471),(232,9335147005211651268781),(235,139102985756733),(236,517961789863288861),(237,23689642006),(238,2312442300355490579888528234397714),(240,133605830877365),(241,73148203427459770799480971),(243,15705350362),(249,1089971177462849682),(250,19260776508),(253,8412584595705812050080),(255,292766964282245137),(259,1094495120403931271),(264,968374535333167216),(271,99740549559798609232879626),(283,15705260247),(285,16913350752),(287,1504313883556061254),(290,138554706690072),(291,117660026503254),(294,1139535512979595432),(302,16913350874),(304,986391134678147211),(305,98967590600816),(306,794705),(307,26297162157928486757777430),(311,869297543829495962),(314,508960089173049358),(319,626465065573366618506594238632),(325,508960090112778262),(326,138554170064950),(327,1071985917487882413),(328,16980476085),(332,157236001628185),(333,29319698112926089977380876),(348,53332153016342),(352,133053390700598),(354,9335052420824390131869),(359,68916963067816319242567830),(366,9334921798841533825192),(369,12175328519691929477130),(382,35738154647574),(403,842259452384034928),(404,8412719703144877309967),(405,71939757056536980334420136),(414,103914251231254),(417,508960090112966670),(419,9335147005763823296690),(426,117657945636953),(429,864790096045613120),(437,1139544861378617517),(448,1135012667535532079),(449,123314123386405014953541657),(450,626471110756020154395644092595),(452,68916963040788673358667911),(460,1004420377198420115),(463,40686628233238),(466,864776898751496253),(483,391848905400516646),(493,9335052420825128337562),(497,1292580927314640918),(498,963870382660927502),(499,30239724191766),(513,1917155),(514,1982691),(515,16980345013),(516,1139516821147582617),(524,463901001410535446),(529,100062068351030),(530,193528878473313),(532,138553096405056),(534,9335142475223409205418),(538,1062978719843836079),(542,15906463915),(552,76473524271214491197866171),(553,8154375214670621786268),(559,138554371571884),(562,1585335794821431325),(567,1089970077414260850),(580,8781677105915471716524),(582,1139544311555875029),(586,134706416558269),(600,157785757507622),(605,1089933789302071357),(614,1360149213027319825),(618,13208332681419566800943),(621,963869287847886934),(622,14942159955973048975366),(623,15089733908562725388294),(627,3514655),(629,16913350842),(630,8153969840667520000025),(634,9335142478522279706799),(635,3449113),(637,770141377353924622),(638,1089987120515678387),(644,508960090381434950),(645,1134975283401990191),(650,175929444278319),(652,3481903),(654,3247018815225808371782),(656,13208332681418425950255),(657,396364600662237198),(660,3547447),(661,6419975897188529389590),(663,80273610948675),(665,188030850195478),(668,3547457),(669,3252579),(670,990912328638873675),(671,3252585),(674,8670969634721743126733),(675,1094477526070411414),(677,12212194982943049449538),(681,3481935),(682,3514703),(684,16913416378),(685,16980312277),(691,16913219600),(692,12618009843414642122777),(694,80273610948710),(701,1089951383434608754),(702,53332488568849),(703,869297544366366874),(704,3449191),(708,80273610948720),(709,125358889951436),(713,1139536064883155144),(714,100058712563728),(719,29058670640),(721,4169450593402942357552),(723,1094477526070321287),(724,8670969634171383144587),(730,19193315345),(733,1094506113641406611),(737,73450656103665879947215002),(742,7895909108658951888924),(743,810742502202212376),(752,139104597278893),(766,1004403333962997902),(772,157236001693710),(774,819735405792378934),(778,864771402066083904),(781,40686628061198),(782,1139531665762771132),(784,80273610948704),(786,1139544861848600780),(787,123617277192009961460531234),(791,1026942225639629000),(793,8966176086144348250251),(795,1135006073687965820),(802,1026919682631098536),(804,71939498793112199188775054),(805,30239925411854),(806,100953497265085985509793806),(825,7896044216647773003834),(849,29319661228448992318398486),(865,123314123386407213708361757),(879,98967590600806),(899,12885303343),(900,1504264404458881094),(901,125355869692057),(903,3383583),(906,62126769430570),(907,19260776496),(908,1094495120471548102),(910,396364601467518990),(912,508960090381213718),(913,12322934004627232448586),(915,3547423),(916,29058351118),(918,1058448728514674830),(920,981870488190722141),(923,15705260218),(925,1094477525801844870),(926,47832447205402),(931,139104596893867),(932,139104530088114),(935,851266649557827642),(936,9335147001365508333783),(937,963850593868234838),(938,3514721),(939,194071386136623),(942,3449143),(943,157786428899408),(944,707150362641645626),(947,1134987379708313724),(951,4169256924873861939225),(952,138553096323126),(954,16980418780),(955,3449175),(957,396364600662245398),(958,3383639),(960,1292563332980850710),(963,76472970805842434749710536),(966,16980418748),(968,16309330098),(969,1139516821147631770),(970,9298122867041077305433),(971,7084369463005371957271),(972,3579082729848245289008),(974,824241204979908742),(976,1062978718233223343),(977,139104530219186),(978,2398346971951317434382),(979,3383631),(982,139104530268376),(984,43985162944529),(987,35737349308430),(989,563003285641371677),(990,15369650290),(991,216198623187353614),(992,3481969),(993,1071985917487980717),(995,8412584591307564245127),(998,12550840474),(1002,2398346971951317467150),(1003,8191340775256492564627),(1005,1139544312159944886),(1006,6442835983),(1007,8191345281055680061587),(1012,292764215570276366),(1013,1139544860908855483),(1014,29058670652),(1015,12322888965331752198158),(1016,1094495120404332698),(1017,999917328870465671),(1018,102815746203699),(1019,7516905543),(1020,8634076146574324023500),(1023,8965959893570152480902),(1024,824256600021844102),(1025,7083986621301373984785),(1026,1094477526070509718),(1027,1094477526070542490),(1028,869297544030929050),(1029,508966138500882524),(1030,8966117539351138853014),(1031,9335110969269954388122),(1034,999917328870744214),(1035,100059182391311),(1036,1058448728716075162),(1038,1585372628460961856),(1040,999919527894032538),(1041,157236001456153),(1042,1094498968359362743),(1044,30239925387278),(1045,175930249584669),(1046,157236001693722),(1047,3579064714900986707990),(1051,436897547735482382),(1052,53332219740177),(1053,157234122432534),(1054,436896997308579865),(1056,1099011914909311159),(1058,194069171617862),(1059,436897547735875654),(1061,436897547735482390),(1062,102816485294234),(1064,8966176068551893532811),(1066,133605831123154),(1067,549711573584510956456020467734),(1068,436896997980028953),(1069,12323244744204286869518),(1070,133604757168309),(1072,9335142501614171562171),(1075,15704998000),(1077,999917878962176135),(1078,170430141227058),(1079,1139544860908806301),(1080,1139531114798727325),(1083,139104530301148),(1084,1058449279075868826),(1086,981904030141407378),(1087,139102986346675),(1092,1585335794821455960),(1100,8670969634721742938251),(1102,1139516821147566234),(1104,508960090112999438),(1106,8929066404872709161106),(1107,436899746758737942),(1108,436899747295928380),(1109,1058449279075721355),(1112,1139539910891774106),(1113,47832447205390),(1117,8191327264457543311495),(1120,601707171482019217629267410998),(1121,125358889861273),(1122,133605830910133),(1128,1139539913106481325),(1129,139102986395829),(1130,1090000867967975594),(1132,15973703895),(1133,56523849801464234482458638),(1134,8929070911221921120426),(1136,193521630584924),(1137,157236269916174),(1140,8966176069101918019757),(1141,76472970805842434749694106),(1142,9335147005764158841032),(1143,1103514961828012178),(1144,157233853972505),(1145,9298023808193931870364),(1146,9298023808193931911324),(1147,999917328870719511),(1148,1049460773465284818),(1151,14564253830),(1152,999917328870326406),(1154,1094498968963571890),(1155,1094498968963571893),(1156,73450582456316567458594962),(1158,1071962826737049773),(1159,73147133372170714242826386),(1160,138554371711148),(1165,71032730830600308289519770),(1166,138554371571901),(1171,9298230999068712468650),(1172,133055739748507),(1173,1504264404458881038),(1175,16913219696),(1176,463919145969639449),(1177,16913219680),(1178,1425423),(1179,100062000963623),(1180,864790096045736000),(1182,824256600088977543),(1183,1504263854031978510),(1184,102816283992218),(1186,117660629655616),(1189,130853629149353),(1190,121506840666264),(1192,995415378779332754),(1193,76473560948512811589664939),(1194,1139544861848338604),(1195,9335124487216131694765),(1197,1139539913509036205),(1198,8781492448434943377550),(1200,1071985916481233065),(1201,9298226471827102130332),(1204,436899746356256785),(1206,8634076146023963771018),(1207,1076478522535624838),(1208,128655813869674),(1209,8670987648018593210506),(1210,139104530301116),(1212,1139513522210095274),(1214,67103352950441142543122578),(1215,8191345281055680061597),(1217,8412697201641495560338),(1218,31133049948863736691679246),(1220,1053959970750283865),(1222,15772401839),(1224,999917328870269063),(1226,133048558166097),(1228,138546787311687),(1232,819740354534367366),(1235,8781496958631842013357),(1236,124806650757288),(1237,8412557571359201657000),(1238,1026919682631073959),(1240,1058449279075877039),(1242,1099011914909573335),(1243,1094495120471548039),(1244,8191345281055143190685),(1246,1094478076094898346),(1250,71939166783244619765596315),(1251,15235211436),(1253,1094495120404078731),(1254,1139514622124294240),(1255,12322934004627232448526),(1256,1139516821147631786),(1260,117659959230487),(1261,98967590600800),(1263,684577383084515351),(1265,8966144560948835467414),(1266,1135006073687965811),(1267,183623408468015),(1268,238048629874705),(1269,170430141227046),(1270,138552827338838),(1272,1441214007528095791),(1277,35737282199569),(1279,76473561169208987493032109),(1280,1876184),(1282,1504258906229702670),(1283,157233317101585),(1284,9335110967618539217053),(1289,1504313883556061198),(1294,4169450602748791193647),(1295,792729753094307879),(1296,76473265958251212253388978),(1300,139104530170044),(1301,13577312604388260847663),(1305,4169450602750603173935),(1307,105565801291944),(1308,119857237327899),(1309,508960090381361199),(1310,8781469930986696687784),(1318,12322934004626560786446),(1320,842273747645841542),(1322,16912375920),(1328,35737349341198),(1332,12483190896),(1335,6936818045460759527558),(1336,8670811988390866796691),(1339,14631256176),(1340,71031291808897980798419078),(1345,9298023790046486437952),(1346,133605830647955),(1347,166583595704412),(1348,8929282590301354418349),(1350,8634076146574324023435),(1352,508942495175196686),(1356,16912449551),(1358,53332488175633),(1370,193526261055542),(1373,100063074705447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569478 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce2c884bb08d1 0x1cb2072c43d0995 0x19aa00ec023003a 0x1640c58069031a) (w 0x61e09086828273 0x1640c3817b0061 0xb6439186fc830f 0x154c3798405089a)) (q (w 0xc409c81150a0a 0x4560c386d9099e 0x45608a80690d79 0xbc4171837b0a95) (w 0xc1c1fd83fd007a 0x141438785530ade 0x265415c805b0b6a 0x4e421583970d7a))) (q (q (w 0x1724018802b00d2 0x1b6408a86e90d56 0xa5403983fa807b 0xaa039c5310ade) (w 0x164018846111b2 0x23c4ca81b2822b 0x6b412c801f0af6 0x5ec0f189c500ae)) (q (w 0xf408a8001038e 0x16401884610056 0x4f413581d2803f 0x284c3d0403d8326) (w 0x168c039844f0f4e 0x7340b1869900ae 0xc402c803d08de 0x26540c9825b036e)))) (q (q (q (w 0x70a00fc6fd003e 0x1ec441c83d5058e 0x180c0668239153a 0xc400f887901ce) (w 0x17244ca802b00b2 0x185200fc6d90002 0xf611080b9016e 0x7a02cc7db003d)) (q (w 0x24342444073920a 0x16ca05bc2710f1a 0x121c4aa411580b6 0x31209cc2711362) (w 0x1faa09eca290066 0x20220c3c03308f6 0x51c09c8171027a 0x254a05bc0b704e2))) (q (q (w 0x72c16e806b091e 0x1ae13880b7039a 0x1ae035822109e9 0x88421681770061) (w 0x4e62438746816f 0x61c243836b0189 0x2dc09c880904a2 0x10ec03740b784e2)) (q (w 0x121c4ba89550fb6 0x2dc138878d0442 0x47c1f0802a80df 0x1bc11088dd03f6) (w 0x47e0fc82710f1a 0x94c128894d031d 0x47e138878d023e 0x47c469823105b9))))) (q (q (q (q (w 0x1d74040411f816e 0x46406e850302d6 0xa2c3fb40818296 0x2dc204811e8273) (w 0x4f6242801e816f 0x51e19083ff08ea 0x21da0c3c749003d 0x16c52641898192)) (q (w 0x14e18c80528317 0xc20c6c7f30369 0x2400280ad0e76 0x48e091801e831f) (w 0x16da0d9ca9d0b6d 0x7ac32b88b300b6 0x34c33780ad03aa 0xae4361405b8366))) (q (q (w 0x33e0318113019e 0x2072069c379008d 0x1822089c70f0ade 0x34c089882d019e) (w 0x2cc05681eb0cae 0x17cc02d83c51506 0x1a2434786870c26 0x19ba02dc68d0032)) (q (w 0x24e4474810d00fa 0x17f42eb821b01da 0x1a1c309846d013e 0x57400c86890d22) (w 0x1a3434483f30042 0x16c34980390032 0x89c2eb402181fe 0x1a24010837f00b7)))) (q (q (q (w 0x195a010c0190d1a 0x16dc00c86891006 0x17aa010c0210d1a 0x24a03ec5e5093e) (w 0x9342638197134e 0x6403784cf1352 0x1243f685648127 0x21bc12d83790042)) (q (w 0x5b419084c9008e 0x540378487018a 0x1bba010c01903d6 0x1be15d8999093e) (w 0x2ce41783150389 0x2cc1bf823500f9 0x1bc14680ab0476 0x7ac00a84030042))) (q (q (w 0x33e00c80ad0002 0x64c2e180cd0e79 0x5840078171147a 0xde41bf8a0100fa) (w 0x8ec06781d5099e 0x640f58015051a 0x2b4000812b0042 0x2ac11d80b30806)) (q (w 0x100c010806f051a 0x2b400081eb002a 0x1d7c2da40b38032 0x1742ca40cf862e) (w 0x34e19a801e80bb 0x7a076c1e5003d 0x120c00f40ff8916 0x57639d801e8227)))))) (q (q (q (q (q (w 0x7ca0cbc47d003d 0x11b41a041b388da 0x6f6243801e836b 0x7a0e1c333003d) (w 0xce400f41cb8676 0x77e23d801e839b 0x7a0f1c1eb003d 0x7b400f41e583de)) (q (w 0x7b63f8801e83d7 0x7a0f7c46d0809 0x214400f41f1904a 0x7ee43b801e83e7) (w 0x7a0fec805003d 0x114400f4201891a 0x82638c801e840b 0x218210cc751003d))) (q (q (w 0x242400f421b88da 0x8c6483801e8447 0x243a11ec8c5003d 0x230400f424188da) (w 0x97e23684948487 0x7a134c46d1251 0x26dc00f426b8f46 0xa064da801e84fb)) (q (w 0x7a141c841003d 0x25d400f4285937a 0xa2642e801e850f 0x7a152c9cb003d) (w 0x23a400f42a791da 0xab64f1801e8557 0x7a15cc46d11a9 0x78400f42bd9452)))) (q (q (q (w 0xb0e1a3801e83c3 0x1562163c46d11b9 0x1ffc00f42c988da 0xb362368a888597) (w 0x7a168ca85003d 0x1e400f40c98192 0x426084801e80f3 0x7a0e8c1d1003d)) (q (w 0x201c00f4017802e 0x316062801e85a7 0x23ba16ac7ad003d 0xe1400f42d788da) (w 0x5b60b6801e85b7 0x7a16fc547003d 0x11b445240a5814a 0xae236802a85c7))) (q (q (w 0x7a018c46d0061 0x11b41224207840e 0xbae2dd801e848b 0x7a176c5a7003d) (w 0x9400f42ef8f22 0xbc642a801e804b 0x7a016c02d003d 0x26c00f41a7834e)) (q (w 0x35e06b801e8137 0xb02080c101003d 0x24400f42c188da 0x6600c801e8123) (w 0x7a053c0a7003d 0xa400f40418082 0x6060c0801e8053 0x7a023c047003d))))) (q (q (q (q (w 0x18cc00f414d829a 0xbd6406801e85e7 0x7a17bc46d09f9 0x36c00f40898112) (w 0x6260c4801e81b7 0x7a049c093003d 0x2cc00f40218042 0x2ce069896c803f)) (q (w 0x211a08dc7810235 0x127433642ff862a 0xac10d8030860f 0xc1c331858b0437) (w 0xc46331858a861b 0x19a2186c30d0581 0x216a189c379017e 0x11840bd81b100ae))) (q (q (w 0x6c60db81bf0072 0x6c414a81d708d1 0x2dc32b8669062a 0x12a43e086550062) (w 0x15bc2b985390f4e 0xc3400a83130af2 0x2dc16041b1878a 0x3d414d41d7861a)) (q (w 0x4540e48a9d0f32 0xde42d9866904ca 0x17bc0d881d70cae 0xff207ac3070cbe) (w 0x8bc00541b18ade 0x2d4310400b8452 0xb4404382ac8393 0xc420ebc22300e6)))) (q (q (q (w 0x88e00c80d31042 0x197c211884507f5 0xb641118209056e 0x641de81ed078a) (w 0x34c062422381a6 0x19b40ed84648453 0xef42f780cd0452 0x641bb809512fe)) (q (w 0x82432f837901a6 0x2620edc66303ae 0xde41fc856f0e1e 0x334075824304fa) (w 0xf1433181d70446 0x108c42340998cbe 0x90c13e83790cbe 0x76c16c80eb056e))) (q (q (w 0x75c04c8079077a 0x26606980190cc6 0x1e404c82e50805 0x76e13e86630b16) (w 0x2141bb88ff05e9 0xef402581db0c1a 0x12e069801900f2 0x23dc15b81150685)) (q (w 0x18bc08080cd114e 0xc541e280d30032 0xde4331804b0cbe 0x2ad203cc6690716) (w 0x17bc41d870f0ade 0x18342d480a70caa 0x9f402583c5010a 0x6403c82f5012a))))))) (q (q (q (q (q (q (w 0x137c1c141db81a6 0xfe4187806300be 0x154c2b783050616 0x18202fc5050e1e) (w 0x195441d85ef07c2 0x17c0838639029a 0xf1432c860b0cc2 0x82404a82b70096)) (q (w 0x2c42e9807705b2 0x7b41748099026a 0x9f400c82f503b6 0x264201865f00f2) (w 0x17e29c85148097 0xb5a030c757017d 0x2dc0cc87eb01e6 0x19a431c80610cae))) (q (q (w 0xac33683e11412 0xde41608031093a 0x2612030c65f01ea 0xc5436f81bf00ce) (w 0x10d426d86630072 0x279403282810506 0x24e42098415081e 0x1b440a18145027e)) (q (w 0xf1451d40638dce 0x103c21a80390eea 0x51409f89390826 0x18c37386d10286) (w 0x81437640638002 0x1b14015807f0942 0x104c15982b100c6 0xeb4055885680c7)))) (q (q (q (w 0x840fd824b06f2 0x104c208828705aa 0x127c37680ad0da2 0x79c14084db0dc6) (w 0x198c3de813f0286 0x103c20a80310506 0x860a2806300e2 0x51417780fb0f79)) (q (w 0xb7433d82210952 0x8409f81450286 0x1ef400b86e280c7 0x8844f2849f05de) (w 0x4fc03186370042 0x172a00bc1450286 0x322010c6ff032a 0x13c0054063836a))) (q (q (w 0x88400180bb023a 0xc05d80c7002e 0x38c000400b8442 0x162c4be400b8016) (w 0xf7c031404f802e 0x5c15a4063855e 0x1c600b859280cb 0x3203cc0170711)) (q (w 0x5c003400d802e 0x1fe00b858a800f 0x230a04cc0170431 0x5c0b040c7802e) (w 0x3ee00b878681eb 0x1f1a08ec01711d5 0x5c4c1413f802e 0x51600b89aa8287))))) (q (q (q (q (w 0xa9a0a6c017059d 0x5c1564161802e 0x66600b8644832b 0xca20bac01702e9) (w 0x5c38541b5802e 0x41600b810483b7 0x26b20f3c0170c91 0x5c0d44205802e)) (q (w 0x26e00b809a8353 0x55200bc01703ad 0x75e32f85df126e 0x82634e80ab0a65) (w 0x866151829d0a41 0x88e14f829d13cd 0x15442c082190d49 0x1a8210cc63f0446))) (q (q (w 0x118446c42238e12 0x862114c0310056 0x6f4356422f931a 0x100c11b849f0502) (w 0x1a4114822f0d4e 0x142435042298432 0x8be14f829d078a 0x8bc056801f05b5)) (q (w 0x12ac24f869f0d5a 0x88a117c6a90d4e 0x1aa414f829d0aaa 0x15443bb82088447) (w 0xa7c39680570616 0x52411480010432 0xa8c1118585083a 0x1a9c104c6a5053a)))) (q (q (q (w 0x8241174243893e 0x3642dc42098002 0x7bc0188435089e 0x1ab403586870412) (w 0x8a411185970486 0x1ae10c86a90002 0x14741bf82270bb1 0xa8414f829d062a)) (q (w 0x1a8434e806b0cb2 0x20ec2fa40d98d52 0x25417980a70ce2 0x34c00c89010a5e) (w 0x29e035865902fa 0xa7413e837905fd 0x1aa406c86a1053e 0x127c06286ac82fb))) (q (q (w 0x34c05386a70806 0x1c242ab872701b2 0xa74354829f0d42 0x27c1cf40a782fa) (w 0xa7431f800f0bb2 0x4c32c40d9853e 0x1ab20bec0a700d6 0x1964112824d0942)) (q (w 0x224220828500d6 0x19640be80a70d3e 0x1eec350408980d6 0xdd435685f506f2) (w 0x8540e882ab04ee 0x1a1c0ab8027040a 0x8840be8461099e 0x196410e82250112)))))) (q (q (q (q (q (w 0x2541cf408980d6 0x118431f8089042e 0x78c14f829d02fa 0x1342044c06b0cb2) (w 0x13420abc0890032 0x55c1f940898112 0x1a7a044c089014e 0x22433880a7095e)) (q (w 0x1ddc03485328113 0xa7435487090aa2 0x412053c6a1053e 0xc4338817b0322) (w 0x22403586590952 0x2240f780a7012a 0x1a406c869c814f 0x263401840a7814e))) (q (q (w 0x6fc35440898112 0x18fc4f385570b3e 0x1a1c14f829d0112 0x29c03586590442) (w 0x29e4074812e80d7 0x1a3201bc153006e 0x662044c6db016e 0x1fe2053c21d044a)) (q (w 0x1a41f940d987de 0x55e1128006820b 0x8e43b084a10ecd 0xfca06fc0e301be) (w 0x5dc05340e38032 0x27ec21440a78026 0x7f401c8567012a 0x1c176815102c6)))) (q (q (q (w 0x604139827701be 0xac00980a7050a 0x74a009c22101ce 0x5ec4ad81ad02ce) (w 0x7bc018846101c2 0xac0f78001006e 0x91201bc2210062 0x82053c6db09da)) (q (w 0x1dbc34d824102d6 0xb243b380b5048a 0x25452a849d0cda 0x3cc05880a68043) (w 0x52c52a802b0042 0xc40f780e10072 0x127433686f50592 0xde403483708043))) (q (q (w 0xf1454381a4814f 0x246c1df816b0db6 0xdd415f806505ca 0x29541bc806900ce) (w 0xe40a580a7065e 0xb2401881ef01c2 0xac24e866d0dea 0x8405383370ece)) (q (w 0x172a010c49d0056 0x142c0d140a7940e 0x52c05385050a32 0x19c52a849d0dea) (w 0xc40f780e10072 0x19b401080cd0592 0x3ac1714021893a 0x84004817f014f))))) (q (q (q (q (w 0x8616480310056 0x246c12a891d0895 0x55a06fc17f05d2 0x1943e682e5059a) (w 0x1d9c45d886b065e 0x1274034803101be 0x8403a82c903de 0x298203ac02b06f2)) (q (w 0xdc01c80670702 0x88434d8075019a 0x1a6a010c49d0042 0x1c3c29882210196) (w 0xdc01c8067022e 0x127416480cd0026 0x96c45486da8027 0x1a6c44c88ab078a))) (q (q (w 0xb940d440378442 0x67c0d0876700eb 0xc40348021006e 0x32e164849d0056) (w 0x6843b380630351 0xb240108037033e 0xcbc24e803100d2 0x6bc1de40378056)) (q (w 0xdc1df4063865e 0xac03180cb0786 0xae201bc01300d2 0xb24018825512c6) (w 0x5ac38a8a5480c7 0x32e24e82210d36 0x144c0b780970fa9 0x41c03d80d109ba)))) (q (q (q (w 0x614298870f022e 0x95406088f30526 0x129400880cb04b2 0x1a6c16486350952) (w 0xdc30280130442 0x46035849d00ce 0x96203dc1a10ecd 0x1ec0bf82e900c6)) (q (w 0xc401580370022 0x4c164822100d2 0x2442008c49d033e 0x11843d083bf0f86) (w 0x252c51b403790f2 0xba43b38153035a 0x5ec5388879006e 0x4c008803908c2))) (q (q (w 0x1a4018802b0442 0x672008c49d0592 0x534079401383ea 0x2134171808705ee) (w 0x44164806904b2 0xde018802b05ca 0x1b6c03388a114a9 0x1fcc4c8872d0072)) (q (w 0xb6401082c900d2 0xee43b3849d0062 0xba4164803701d2 0xde24e80310056) (w 0xdc3eb8011014d 0x18e01580690592 0x19c00987f50c95 0x50413682c68027)))))))) (q (q (q (q (q (q (q (w 0xe4009869b08be 0x20c1ba8245003a 0x21ac1978065057e 0x4433680630ece) (w 0x1f5c01882b9093a 0xac03482c9006e 0x11844e2401d80fe 0x19c2348039036e)) (q (w 0xc542b988370f82 0xefc06686db017e 0x127401082fb14aa 0xdc01882b9089e) (w 0x7401580690592 0x52c03381a4803b 0x146c3aa80be806f 0x1b6c52a86f5006e))) (q (q (w 0x5ac008866d0042 0xb2424e817b0072 0x24d2008c01d0062 0x760188069131a) (w 0x24d2010c1ef0215 0xde02b812f0e5a 0xae2031c87f0365 0xc4015845505ca)) (q (w 0xae4261825480f7 0x257442681e68107 0x25e230817b02c6 0x115421d820100c9) (w 0x10422084d0814f 0x2a2060c0690056 0x25405c8abb02d6 0x304098817b0072)))) (q (q (q (w 0x50c1ba40a982fe 0x4c415f80a906ee 0xaa4060806902fe 0x24bc05381888153) (w 0xcaa053c0a90056 0x133c4b040a98276 0x32e0c784ea8183 0x2068c21d02ad)) (q (w 0xa3c0c983b710f2 0x38c00f84cf0152 0x26a449340a9801e 0x26c26780c102f6) (w 0x2a400f800101bf 0x2a61bc800f045a 0xff2097c1730d6d 0x2814097414186fe))) (q (q (w 0xcdc01581cc8287 0x2c41c7806906e2 0x15c0668096829b 0x54e304882d012f) (w 0x5dc22b83b10571 0x89410e800711a2 0x1c0a2897882af 0x42419e81f2800f)) (q (w 0x1a5c10880950002 0x5fc04141098442 0x29a407582e91132 0x424041c02b14aa) (w 0x219a084c21100d2 0x51601880ad03c6 0x24bc05381d1000d 0x20040a887f301a6))))) (q (q (q (q (w 0x1a40f1814f03fa 0x1e00081450212 0xadc06682d90c35 0x20541bb811d01f6) (w 0x294403a802a823b 0x29a403481450106 0x55c1df4075800e 0xcbc0418a5100ea)) (q (w 0x2954534801d023a 0xac03481450212 0xe2c45d4075800e 0x2954015807500e2) (w 0x1a40a2808314a2 0x171a03ac00714d2 0xe41108697026e 0x1d410b8149029e))) (q (q (w 0x514084800714d2 0x1a44c6815a800f 0x9ec0774075800e 0x29c12c808384a2) (w 0x1400180d3125e 0x42603480750fe6 0x69403c816b00f5 0x14140aa85190bce)) (q (w 0xee40108039022e 0x1c3348069019a 0x86015801d14aa 0x2954010880f00fd) (w 0x9c1ba81090056 0x1a403a80230fe6 0x15f42e340218292 0xb641e286d70047)))) (q (q (q (w 0x16a42c487d701e6 0xae2013c02b00d2 0x226417482570986 0xcdc2c4817f01d6) (w 0x1a40158a55004e 0x28e40ff85c6804f 0x95c01c825b04f6 0x1d64e886971032)) (q (w 0x14ec29f812d01f9 0x6ec0dc816f0a22 0x160428c81a3034a 0x1e647185030a0a) (w 0xe43788abb00ce 0xc9c02186010e5a 0xbc4e8869700ea 0x162449786cb014e))) (q (q (w 0x10ac00381cd01a6 0x61c49740438472 0x10e02180690b52 0x2aec03384fb04b1) (w 0x25404288190072 0x9c02185890246 0x7b2013c021000e 0x96405380730886)) (q (w 0x1400180828087 0x1d6021892f004e 0x161a03dc45503f5 0x1bc415b841d0e52) (w 0x2d40aa85e68107 0x2aec033808306ee 0x36c1ff872d0072 0x19a403480d300e6)))))) (q (q (q (q (q (w 0x3340108027000e 0x29c03a40218086 0x1a426840218042 0x9ec03c8600804f) (w 0x8e444e82550d2e 0x77c48040438956 0x92c08d84c9012a 0x1a40338043019a)) (q (w 0x4cc01781d50cd2 0x1c55d86f103ca 0x1b2c01384610072 0x8406480a7125e) (w 0x632013c02b00aa 0x11844b981971322 0xaf4497402f8006 0xdd203ac02b0192))) (q (q (w 0x179c04a82b7071e 0xb84325811b0c36 0x92c13d80431472 0x1bc455d806700ea) (w 0x1c334892f0d96 0x9c017803903aa 0x15401580a70042 0x3ac2c4402180d2)) (q (w 0x3a4000402781d2 0x4f42218258805f 0xf0c000800502ba 0x25b4004802f0396) (w 0x10e0e5802f0012 0x19c2f383550a45 0x20643fb8039001e 0xfc435d81870196)))) (q (q (q (w 0x14004815d005e 0x10e00081cb0086 0x149c27385b50b8d 0xfc435d80ab10da) (w 0x29a203ac1d500ab 0x10c03a866914a2 0x10a03ac0050012 0x25a42e3407994d2)) (q (w 0x1b5c4c680390107 0xf0c1e282d912da 0x23c03a80790fbe 0x1b5a03ac02f0012) (w 0x23c3ef83c50106 0x15433440838072 0x754002800914de 0xb640414055805e))) (q (q (w 0xbc04780550786 0x15443c803080ab 0xbc129802f0086 0x19c38388da80ab) (w 0x206413880390d2e 0x154021818f14aa 0x10e03c8075005e 0x47a02ac2eb09a1)) (q (w 0x1d64978a770042 0x1bfc01689c704d5 0x15bc1fc8889078a 0x1aec1aa88230e1e) (w 0x7ac11385e7000e 0xb636b80430d96 0x1bfc0de886f14ed 0x1b2c1e287310792))))) (q (q (q (q (w 0x57c25781dc80f3 0x614149829703ee 0x98c4f5873d0d2e 0x18b4048822d0466) (w 0x14c4281875d0dca 0xd54497882d0e1e 0x15bc03c83f906f2 0x1b5c365882d0e1e)) (q (w 0x19a402180770d76 0x8453b402d805a 0x1de05883708043 0xb602180210059) (w 0x6a03cc06b0705 0x1ac028401b80d6 0x8cc1cb807480a3 0x15fc51c406b8d96))) (q (q (w 0x5740428043005a 0xa9412c402d8b12 0x1d60168021004e 0x208444e81af07dd) (w 0x34c01382a5077a 0xb401081e50016 0x652005c01900ea 0x2e0058021004e)) (q (w 0xde436b88390b8d 0xc077800b04fa 0xb6066800b000a 0xb601680e700d5) (w 0x2084027c0b5009d 0xb403580d3032a 0x64110800b000a 0x208405c804e8017)))) (q (q (q (w 0x10c0698019032a 0x30c07c83f8805b 0x140c38784f70ade 0x13e04e815911e2) (w 0x1ae0f180b9042d 0x180402782070bcd 0x1a5c01680cd01ce 0x9f41bc86d70016)) (q (w 0x34c3f9806b0cd2 0xf14011400b8032 0x9c1e183bd05b2 0x34c00c86d70016) (w 0xfc417a400b8042 0x861bf89308033 0xfa011c3f10165 0xf8c4164027813e))) (q (q (w 0x3dc2e5402d8156 0x19b405586db0dea 0x7a01fc3f10d7e 0x1c9c0a9804f8062) (w 0x1ae05583610aca 0x20f42918097009d 0x1bfa03ac6bf1332 0x1a1403a80390516)) (q (w 0x17ac3ca8121013e 0xfc435f803f044e 0x10400b403f8db6 0x15c0e38934802f) (w 0xa4c298870f022e 0xb4c12d8193019a 0x88434d81770556 0x8741128637015a))))))) (q (q (q (q (q (q (w 0x2ac07b407583c6 0x38401c40838d7e 0xb7c4f481ef0062 0x25406685570002) (w 0x2a6407b87b1140a 0x1a6c35f82bb062e 0x20e041866d0442 0x148a042c3150381)) (q (w 0x722047c2bb06fe 0x7e408940a78162 0x205403240b18406 0x6cc12b406580d2) (w 0x1cdc05b825c8167 0x2ec0188018816b 0x8cc00482210006 0x1bc18a88588013))) (q (q (w 0x179400080b70dee 0x2405cc6b90466 0x7b44d0896e8013 0xc400180d311b2) (w 0x8cc110807f05ce 0x6aa004c0b90012 0x36c3f9813f049e 0x57407680d30046)) (q (w 0x2e405680310002 0x2d2004c04f0012 0x2600480b5846e 0xde44c480a312f9) (w 0x4ac00f80ad0442 0x28e0008031031e 0x3ac152880912e1 0x119205cc0010062)))) (q (q (q (w 0x1bec061c70f0ade 0x9f42ff8099033a 0x2e4011815d01ce 0xe42f282210cce) (w 0x401880ad0012 0xa6205cc2330146 0x39c061c5ff0186 0x2401c82330bca)) (q (w 0x25b419086a28197 0x30a06dc0a103aa 0x215c06d804d04de 0x2dc05086fb0196) (w 0x405180b90d72 0x199c0568031003e 0xe411985e50442 0xae2004c0b50012))) (q (q (w 0xea4027800102ee 0x1360de84bd0056 0x13c050c8d10001 0x177c3ca804d0147) (w 0x754414404d80d2 0x7643398a21036a 0xf844ec85cd02ca 0x177c25e825f020a)) (q (w 0x174c2ed81bd0926 0x16aa05ac069044a 0x14f205cc5df019e 0x9d417b81b30116) (w 0x30401c80670306 0x2dc2eb804f06aa 0x2d408289d90002 0x124c02685cf044a))))) (q (q (q (q (w 0x177c0348795037a 0x101c2f085ce809b 0x1114027408b82d2 0xd540f7880b089e) (w 0x107c26781050752 0x13404583c50936 0xde403485df0f2a 0x8740928284816b)) (q (w 0x1f3401982888187 0x93426380c30126 0x100a019c16d00d2 0x61c05880f5034e) (w 0x5b408283a70752 0x1340b4808b016a 0x1a41bc84cf0f2a 0x5c401c404d8bbe))) (q (q (w 0x13425982448117 0x7c3e182aa8127 0x133c058c941076e 0x8942e740b583c6) (w 0x41410e80b50187 0x1f32065c0010126 0x2e2067c289076a 0x2e603480cb13b2)) (q (w 0x9dc12a8177009d 0xf5c05c40db81ce 0x33c2e780db0b9a 0x1a408280930002) (w 0x50a026c5df009a 0x14142a980b907ea 0x37c01c810700ce 0x33c026813b003e)))) (q (q (q (w 0xde400080cb13b2 0x1a408285df0bb6 0x87400a404d8126 0x3ac0ba409380d2) (w 0x13c0ab88b08173 0x7a405c87530197 0x136c3ca827904fe 0xd411281050126)) (q (w 0x1a4026837f002a 0x32c0994093893a 0x273405c827f03d2 0x414000821d13b6) (w 0x127401f40cb8126 0x32e08280cb01bf 0x3a620383ab0f99 0x3a44ed8177058d))) (q (q (w 0x127436d89cd009e 0x24c06581050002 0x1b5c28a80388197 0x22438785310182) (w 0x13c000849d004e 0x1a404986b10196 0x6f40194089809a 0x136c05a81048067)) (q (w 0x5401a821d044a 0x224026806906fe 0x2d604480e28127 0xbf2019c033008d) (w 0x250406680e7074a 0xfc11081e30d1a 0xe438781528197 0x4e41580130a62)))))) (q (q (q (q (q (w 0xe40338081025d 0x4c346890d04da 0x36c2fd801f02ee 0x276c01f80cb0cbe) (w 0x13404f84cf0066 0x406780930d62 0xde403480b50112 0x3040eb80388027)) (q (w 0x40098225003e 0x51a009c0930112 0x52c26a820f03aa 0x13608380388067) (w 0x1d743bb80d50415 0x22605f87f68103 0x17da026c1530099 0x255c12340938f76))) (q (q (w 0x5426781ef009e 0x1a44f68069006a 0x28c1d588b0816b 0x6d404740a3809e) (w 0x32e10e82050dbe 0x15bc044c08906c1 0x9c281870f0eee 0x28c04f80130196)) (q (w 0x405a802b009e 0x25e04b80388197 0xaec49885230ef6 0x4065804f0da6) (w 0x32e05a809f0026 0x32e06580df0055 0x208c08c8299012d 0xc0449f4097813e)))) (q (q (q (w 0xd840a080bf0606 0x1c3c3bb85530ade 0x4c04b85030a0a 0x2fe0278097813e) (w 0x197c01380810a05 0x28c07480bf13b6 0x32c0158001009e 0x37c00980b5013e)) (q (w 0x34405e40278056 0xed40e589ff05be 0x78c0de81870586 0x2060348015006a) (w 0x27e03482470029 0x27c4a080e70125 0x414358808100ea 0x5401a81e30026))) (q (q (w 0x9c034868900d2 0x20610e86de806b 0x4d2049c1c305e1 0xbcc07f81e10052) (w 0xdc04789da8053 0xbcc0688029001a 0x894040801f0002 0x360138035020a)) (q (w 0x3400081e30161 0x3601384cf020a 0x9e01a80bf0001 0x1b4c01c82bb00d5) (w 0x4013865f03ae 0x360098035001a 0xfa013c3b70f85 0x414000849d016e))))) (q (q (q (q (w 0x25c00a402980d2 0x7c006822100d2 0xa600680290002 0xaec000806b0071) (w 0xa432f86d31262 0x3411080150026 0x2436a400d80d2 0x19c08580388013)) (q (w 0x179c17f834305b2 0x7bc15d804f0002 0x1a42ed80130bc6 0x38c014c00d0bbe) (w 0x30c0678000806b 0x9c4a04037801a 0xdc00081e30556 0x9e01a8029099e))) (q (q (w 0x42b287270099 0x9c2e989d906c2 0x4c2f182bb009e 0x3600680690bb6) (w 0x1fba009c0430b11 0x3d2013c5b3022a 0xea446988190182 0x64408580e1076e)) (q (w 0x3c03483f30002 0xa601881ef001a 0xd609481270349 0xe4c063845502c1) (w 0x7c41da82d2806f 0xfe01481350262 0xfc057839905bd 0x1a40f18261127a)))) (q (q (q (w 0x414006800f0052 0x1e9c18b81b0807f 0x199405480270b66 0x1a400a8029001a) (w 0x222013c001007e 0x1c3c3bb856f0152 0x3c01481530a06 0x5401380ab001a)) (q (w 0x7c0348001007e 0x62c2df401f8052 0x54c28286d70aa6 0x7c369865f009e) (w 0xfc00a800d001e 0x1822006c0690002 0xf4c1fd400f8962 0x1e4028401f861e))) (q (q (w 0xa650f8038804f 0x189201fc0830b95 0x2a34099404d85f2 0x212027c00d027a) (w 0x342684051801a 0xe4006898c80d3 0x1c9c326811880d7 0x342b787a70af2)) (q (w 0x1ec03f804680f3 0xde413e804e8103 0x34c453884b078a 0x26447c849a809f) (w 0x20e00680d3037a 0x16ca042c00d0a89 0x52c1064089899a 0xcdc03b40978a52))))))))) (q (q (q (q (q (q (q (w 0x341ba4077801a 0x27e00683768133 0xf0a051c00d077d 0x341dd40a9801a) (w 0x2c60068820815f 0x226205ac00d10d5 0x3407d40bf801a 0x30e00683da8183)) (q (w 0x2402065c00d12f9 0x344b640cf801a 0x36e00685a881ab 0x68206fc00d1371) (w 0x3407840e1801a 0x39e00681a881c7 0x362074c00d0381 0x3416240d9801a))) (q (q (w 0x3be006881481db 0xe2006c00d00a9 0x67c165403982f2 0x3860cf80e080ab) (w 0x322078c19f0a55 0x2a2040c0810106 0xe3c03b40a98642 0x1d5421281fa80ef)) (q (w 0x27c450e8537089e 0xf142278a328193 0x32412d82bd050e 0x21f44a880468193) (w 0x7e00f8026808f 0x312013c03f0de9 0x1ac018403f808e 0x3ce0bb8000808f)))) (q (q (q (w 0x207bc17f0001 0x3ac00040f982ba 0x3ee127800081d7 0x207ec24b0001) (w 0x9ec00040ff84aa 0x4260f18000820b 0x2045c08b0001 0x9c400040398072)) (q (w 0x44e12480008217 0x208ac2790001 0x4843a7411984ee 0x47e0fe8000823b) (w 0x205fc0bf0001 0x8f4000406d80da 0x48e43880008243 0x2092c7cd0001))) (q (q (w 0xa1400040db81b6 0x4a61558000824f 0x2096c9d10001 0x114c000412f939a) (w 0x15602a80008263 0x206fc0df0001 0x9340004133858e 0x4de16f8000826b)) (q (w 0x2052c0a50001 0x66c000413b85c6 0x4fe0c18000827b 0x2012c0250001) (w 0x104000412b8256 0x5063c980008083 0x20a1c2f30001 0x63c00040b7816e))))) (q (q (q (q (w 0x51e0e88000828b 0x20a7c21b0001 0x3b4000415194a2 0x36006800081db) (w 0x203ac0750001 0x2cc000400b8016 0x605c80008167 0x41407683e101c9)) (q (w 0x1cc07d80228173 0x9ac089895481cb 0x77c0b440ed837a 0x3ec41780d506f2) (w 0x2b403783150156 0x3b414681c50476 0x39400a81210332 0x1ac201808b0072))) (q (q (w 0x18740604039808e 0x196077806500e2 0x28a038c0470105 0xfe41e281fb009a) (w 0xde4024877d0ade 0x6f407f81150136 0x12620180c50642 0x13607e83af0579)) (q (w 0x99c014c0570051 0x2ac15d83790e3a 0x197c369809b02ce 0x3fc0248115025e) (w 0x540628321009a 0x4ac05681d500e2 0xe4023806b0806 0x46411a80f48093)))) (q (q (q (w 0x2c400180bb01b2 0x34c07f8023032a 0x27418a804e8007 0x3e4103807d0476) (w 0x24c00180cd01d6 0x12c00b80730462 0x11c03584030016 0x83a001c0490072)) (q (w 0x1c9c05586090052 0x127c34a40178a52 0x6dc47a8295023a 0x127c013402384b6) (w 0x5a004c23b0012 0x5e0ea85390046 0x1c241b182d90151 0x3fc00b85570aca))) (q (q (w 0x8fc05740178156 0x141419083c50aa6 0x334416802d114e 0xc540558009002e) (w 0x71411d80ad00de 0x1240018015051a 0x2b2001c06b0072 0x1ac004c0310212)) (q (w 0x51401f40038006 0x1ac201802b046e 0x1ac12e40178006 0x48a001c003002e) (w 0x7e40d940178172 0xbc075856c8047 0x21c00280ce804f 0x50405b81b305ee)))))) (q (q (q (q (q (w 0x1bd402985ca800b 0x27b424e8a550cda 0x14014c0030022 0x25140228656800b) (w 0x175a016c01500ce 0x19c06e809d03b6 0x52c018816b01e6 0xc00286570d26)) (q (w 0x2cc08a835a8073 0x2ac2eb801500ee 0xf9c32b802b013a 0x1a4c32b814b0072) (w 0x1c5201cc0050006 0xfe001803902d6 0x30c059833700c9 0x254055825b002a))) (q (q (w 0x19c00187bf0f4a 0x11600181bf0056 0x11e00a814d0275 0x178c02387170c11) (w 0x1140a580670fd2 0xc01c81bf007e 0x1f5412d80fe808b 0x279a023c003037e)) (q (w 0x153415b8309043e 0x25401d801b0132 0x14543db8a610a62 0x182c0018015037e) (w 0x6c4e7865e8037 0x205c2cf8557008e 0x1143328061007e 0xe40df84a5094e)))) (q (q (q (w 0x76c2f3401b8006 0x2aec33480f302aa 0x10c09d801b0006 0x6e018801b0056) (w 0xe0437a80ab0831 0x444f6849d0cda 0x1600280030036 0x22200dc22d0bc5)) (q (w 0x1fa400d403982d6 0x1200dc22b0d26 0x28ac32f4005824a 0x16643348291089e) (w 0xcc1b1403b8b3e 0x5ac011812c8067 0x9a42654023834a 0x1fc09980b5086e))) (q (q (w 0x1a408580b70456 0x1464011814b004e 0x7403681170a0a 0x3340f78003016e) (w 0x68a011c02b005e 0x6ca013c14b0e0e 0x1a4c09f81bf0036 0x8c01780030de2)) (q (w 0x6e00280290056 0x52c08d847109a9 0x160405580030036 0x14066882d0a06) (w 0x6a01fc00300ce 0x45c2828519004e 0x8c01f8015003a 0xa400280cd0006))))) (q (q (q (q (w 0x18c13480b48037 0xe405b802f025a 0x7408b85050a32 0xc03080cd016e) (w 0xac075802f0c1a 0xec0d9813c8047 0x205c0018669037e 0xac01780230cae)) (q (w 0xc014801b0cd2 0xae2002c031000a 0x17ba00dc2e901ee 0xf5c16c83c501be) (w 0x15e42ab892b11c2 0x18541e280be8047 0xcbc03c80e711c2 0xac0a780e900fe))) (q (q (w 0x1a5c033868d021a 0x1400180e10442 0x1e741128000804f 0x1fc109855b01ce) (w 0x74003814f027a 0x9c00180e10056 0x3fa000c011000a 0x2fc075801b0986)) (q (w 0x23c02d400781ee 0x1a4c033868d0d12 0x4c415c40118442 0x3cc08a84570142) (w 0x54409f80028037 0x344009800501a2 0x5c00380110036 0x1400080030056)))) (q (q (q (w 0x167c2ab89ce800f 0xe0436d86bf00ce 0x1c37a86ff0d36 0x141108003093a) (w 0x73c03440018002 0x60018001000b 0x7c0dd86270525 0x4341bf882e800f)) (q (w 0x1a344a285d70f2e 0xaec019401186ae 0x19c38387b68027 0x842e940178006) (w 0x6e41483e50cbe 0x544ec80170021 0x152008c0010102 0x3404080d1017a))) (q (q (w 0x440008003028e 0x2740a583e6801b 0x462eb86570d26 0x5e0df80670f6d) (w 0x45c04a80cd026d 0x19c0008003020e 0x8c336401d8006 0x2a444ef8111126e)) (q (w 0x5c28a853900ce 0x2c001800d0022 0x1c37a40178002 0x24dc0a585e30dba) (w 0x14c403387b707ce 0x7e083870f0ade 0x197c2e980070cd9 0x15bc01a801f0cc2))))))) (q (q (q (q (q (w 0x141438785190a62 0x1e03387b7020e 0x84332401f8006 0x7a010c65f0ba6) (w 0xc008801713b2 0x9404f4017801a 0x50c069803d0c2a 0x1a2425080e10d16)) (q (w 0x1a4c0018001011e 0xc34685d700ce 0x3400b800100ea 0x47c06880a4801b) (w 0x4a40b581a50292 0x14c4149825b024e 0x74282870f0a32 0x34001800100ce))) (q (q (w 0x44001400d802e 0x6fc064810e8023 0xc03380010016 0x27403e40178022) (w 0x5c1468003000e 0x6a003c011001a 0xc03380ad03aa 0x3400389d9002a)) (q (w 0x142003c00d0012 0xc369800980ce 0x404080b6801b 0x73c0014011800e) (w 0x46008801780d2 0x2684080843f0081 0x6413e80d70196 0x406980070442)))) (q (q (q (w 0x15e41fc80f08037 0xc0a5809d012e 0x7400485de803b 0xde403f8085078a) (w 0xc069800d0036 0x2600080690016 0x44110811102a9 0x23400380090006)) (q (w 0x1dc2004c0110012 0x4411080090096 0x15a2004c001000e 0x140c3bb837f0272) (w 0x4c369400d8532 0x1d743bb8581001a 0x3600182990a06 0x4e0038221002a))) (q (q (w 0x19c39083c501c5 0x4c2f385e30bbe 0x1c11080150006 0x4c006808c8027) (w 0x840038221002a 0x276400a80110006 0x1400382210012 0x115c14340058006)) (q (w 0x8b4048809b026a 0xdc003c0050002 0x26002800100b2 0x25405383c50e41) (w 0x6400580d701b6 0x14001838f01a6 0x6fc3df400d8002 0x1a3449b87dd0dae))))) (q (q (q (q (w 0xf1c02e87b68023 0x2aec0074013837e 0xc84028400f80ce 0x4c0018067005a) (w 0xc00880150006 0x3400a80ab001a 0x3e00780028033 0x3600680150032)) (q (w 0x19a440b805f0045 0x3432b865f0cda 0x12004c0090006 0x1d74019400d844e) (w 0x25c28185650b0e 0x19c34989450c12 0x2200cc0ab0006 0x4c00c4009801a))) (q (q (w 0x5400180ab001e 0x6fc3cc80108027 0xc00780190156 0x28ec334400f802a) (w 0x96c00786570cbe 0x1ec22a83c5050e 0x1c1bc838f018e 0x14000800300b2)) (q (w 0x1e42ab8102800f 0x1b3c03383150b3e 0x12e43d2400f837e 0xc5403c811111c2) (w 0xc00781bf00ce 0x2c2148005071e 0x1dc2000c9330002 0x1c00480010026)))) (w 0x12000c017001a 0x10466 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h72 h79 h92 h95 h97 h103 h112 h115 h120 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569478 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 (R u82 Z1325 82) 92),Z2513,(R Z3957 u120 120)⟩,⟨(R u1 Z426 1),Z1541,(R (R Z2960 u123 123) u125 125),(R Z4061 u120 120)⟩,⟨Z701,(R u39 Z1959 39),Z3460,Z4166⟩,⟨Z1070,Z2236,Z3787,Z1070⟩⟩,⟨⟨(R u65 Z127 65),(R u124 (R u92 Z1427 92) 124),Z2653,(R Z4000 u112 112)⟩,⟨Z522,(R u34 (R u1 Z1668 1) 34),(R u63 (R u61 Z3127 61) 63),(R Z4085 u112 112)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z2064,Z3572,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u61 Z2293 61),Z3866,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),(R u61 Z1465 61),Z2739,Z4023⟩,⟨Z565,(R (R (R Z1795 u97 97) u103 103) u115 115),Z3222,(R Z4124 u112 112)⟩,⟨(R u82 Z910 82),(R Z2115 u97 97),Z3635,(R u82 Z910 82)⟩,⟨Z1192,(R Z2327 u125 125),(R Z3911 u72 72),Z1192⟩⟩,⟨⟨(R u39 Z316 39),Z1512,(R u127 Z2847 127),Z4042⟩,⟨Z651,(R u39 Z1867 39),Z3328,Z4143⟩,⟨(R u18 Z973 18),(R (R Z2195 u47 47) u59 59),Z3721,(R u18 Z973 18)⟩,⟨Z1265,Z2365,Z3933,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3982⟩,⟨(R u65 Z447 65),Z1547,(R u124 Z2994 124),Z4068⟩,⟨Z718,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3467,Z718⟩,⟨(R u18 Z1083 18),Z2253,Z3795,(R u18 Z1083 18)⟩⟩,⟨⟨Z139,(R u92 Z1432 92),(R (R Z2696 u115 115) u120 120),Z4007⟩,⟨(R u15 Z530 15),(R u98 Z1735 98),(R u63 (R u61 Z3137 61) 63),(R Z4095 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2077,Z3579,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1171,Z2304,Z3881,Z1171⟩⟩,⟨⟨(R u65 Z237 65),Z1478,(R Z2750 u125 125),Z4027⟩,⟨(R u92 Z597 92),(R u34 Z1802 34),(R (R Z3226 u125 125) u128 128),Z4128⟩,⟨Z917,(R u98 Z2145 98),Z3651,Z917⟩,⟨Z1202,Z2332,(R Z3915 u72 72),Z1202⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1525,(R (R Z2883 u55 55) u64 64),(R Z4046 u120 120)⟩,⟨Z663,Z1898,Z3339,Z4147⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2203,Z3729,(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1273,(R Z2377 u112 112),Z3937,Z1273⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1369 92),(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨Z486,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u124 Z3003 124),Z4072⟩,⟨Z723,(R u39 Z2014 39),Z3521,Z723⟩,⟨(R u82 Z1109 82),(R u124 Z2265 124),Z3826,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 (R u92 Z1438 92) 124),(R u61 Z2717 61),Z4011⟩,⟨Z542,(R u98 Z1740 98),(R u61 Z3149 61),(R Z4115 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2093,Z3614,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1179 u95 95),Z2311,(R Z3900 u72 72),(R Z1179 u95 95)⟩⟩,⟨⟨Z283,(R (R Z1495 u95 95) u125 125),Z2767,Z4031⟩,⟨(R u15 Z620 15),(R u98 Z1828 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4134 u112 112)⟩,⟨Z951,(R u98 Z2157 98),Z3683,Z951⟩,⟨(R (R Z1233 u72 72) u120 120),Z2342,Z3922,(R (R Z1233 u72 72) u120 120)⟩⟩,⟨⟨Z363,Z1530,(R u61 Z2930 61),Z4051⟩,⟨Z671,(R u34 Z1910 34),Z3397,(R (R Z4154 u115 115) u120 120)⟩,⟨Z1051,(R Z2219 u123 123),Z3760,Z1051⟩,⟨Z1282,(R u127 Z2420 127),Z3945,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u92 Z1421 92),(R (R Z2616 u55 55) u59 59),Z3995⟩,⟨Z516,(R u92 Z1644 92),(R u124 (R u92 Z3113 92) 124),Z4076⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u39 Z2021 39),Z3540,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),(R u61 Z2282 61),Z3832,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1447,Z2732,Z4017⟩,⟨Z558,(R u39 Z1751 39),(R u61 Z3187 61),Z4119⟩,⟨(R u82 Z902 82),Z2106,Z3619,(R u82 Z902 82)⟩,⟨Z1184,Z2320,(R Z3904 u72 72),Z1184⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1499 u95 95) u125 125),Z2789,Z4036⟩,⟨(R u15 Z633 15),Z1852,Z3321,(R Z4138 u112 112)⟩,⟨(R Z967 u115 115),Z2174,Z3703,(R Z967 u115 115)⟩,⟨Z1248,Z2354,Z3926,Z1248⟩⟩,⟨⟨(R u1 Z411 1),Z1535,Z2947,Z4057⟩,⟨Z690,(R u98 Z1937 98),Z3439,Z4159⟩,⟨Z1063,Z2223,Z3764,Z1063⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3951,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 (R u82 Z1329 82) 92),(R (R Z2537 u97 97) u115 115),Z3958⟩,⟨(R u65 Z441 65),Z1542,(R (R Z2961 u123 123) u125 125),Z4062⟩,⟨Z703,(R u39 Z1965 39),Z3463,Z703⟩,⟨Z1072,Z2241,Z3789,Z1072⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1428 92),(R Z2671 u60 60),Z4002⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1669 1) 34),(R u63 (R u61 Z3128 61) 63),Z4088⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),Z2065,Z3575,(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u61 Z2295 61),Z3868,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R u61 Z1466 61),Z2745,Z4024⟩,⟨(R (R Z588 u16 16) u28 28),(R (R (R Z1798 u97 97) u103 103) u115 115),Z3223,Z4125⟩,⟨(R u82 Z912 82),Z2117,Z3637,(R u82 Z912 82)⟩,⟨Z1197,(R Z2328 u125 125),(R (R Z3912 u72 72) u115 115),Z1197⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1513,(R (R (R Z2855 u103 103) u115 115) u120 120),Z4043⟩,⟨Z652,Z1877,Z3333,Z4144⟩,⟨(R u82 Z997 82),(R (R Z2196 u47 47) u59 59),Z3722,(R u82 Z997 82)⟩,⟨Z1267,Z2374,(R Z3934 u115 115),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3983⟩,⟨(R u65 Z449 65),Z1552,(R u124 Z2995 124),Z4069⟩,⟨Z720,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3488,Z720⟩,⟨(R u82 Z1103 82),(R u124 Z2257 124),Z3799,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z165 u2 2),(R u124 (R u92 Z1433 92) 124),Z2700,Z4008⟩,⟨(R u15 Z531 15),(R u98 Z1736 98),(R u63 (R u61 Z3138 61) 63),Z4097⟩,⟨(R u18 (R u1 Z838 1) 18),Z2080,Z3589,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),Z2306,(R Z3895 u72 72),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1479,(R Z2751 u125 125),(R Z4028 u115 115)⟩,⟨(R u92 Z603 92),(R u34 Z1813 34),(R (R Z3227 u125 125) u128 128),(R Z4129 u120 120)⟩,⟨Z935,(R u98 Z2148 98),Z3661,Z935⟩,⟨Z1210,Z2333,(R Z3917 u72 72),Z1210⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1527,(R (R Z2884 u55 55) u64 64),Z4047⟩,⟨Z664,(R (R Z1900 u97 97) u103 103),Z3341,Z4148⟩,⟨Z1023,Z2209,Z3745,Z1023⟩,⟨Z1274,(R Z2378 u112 112),Z3939,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u92 Z1370 92),(R u98 (R u82 Z2586 82) 98),Z3987⟩,⟨(R Z509 u66 66),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R u124 Z3004 124),(R Z4073 u115 115)⟩,⟨(R u15 Z735 15),(R u39 Z2016 39),Z3524,(R u15 Z735 15)⟩,⟨(R u82 Z1113 82),(R u124 Z2269 124),Z3829,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z199 1),(R u124 (R u92 Z1439 92) 124),Z2727,Z4012⟩,⟨Z546,(R u98 Z1742 98),Z3177,Z4116⟩,⟨(R u82 (R u65 Z864 65) 82),Z2096,Z3615,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1180 u95 95),Z2313,(R Z3901 u72 72),(R Z1180 u95 95)⟩⟩,⟨⟨Z293,(R (R Z1496 u95 95) u125 125),Z2778,Z4033⟩,⟨(R u15 Z621 15),(R u98 Z1839 98),Z3317,(R (R Z4135 u112 112) u115 115)⟩,⟨Z960,(R u98 Z2160 98),Z3684,Z960⟩,⟨(R (R Z1234 u72 72) u120 120),Z2343,Z3923,(R (R Z1234 u72 72) u120 120)⟩⟩,⟨⟨(R Z377 u16 16),Z1532,(R u61 Z2931 61),Z4054⟩,⟨Z677,(R u34 Z1911 34),Z3399,(R Z4155 u115 115)⟩,⟨Z1053,(R Z2220 u123 123),Z3761,Z1053⟩,⟨Z1285,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3946,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u92 Z1423 92),(R (R Z2619 u55 55) u59 59),Z3996⟩,⟨(R u15 Z517 15),(R (R Z1656 u95 95) u128 128),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4078⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2025,Z3542,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1121 82),(R u61 Z2284 61),Z3854,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u61 Z1454 61),Z2733,Z4018⟩,⟨(R Z559 u79 79),(R u39 Z1763 39),Z3197,(R Z4120 u120 120)⟩,⟨(R u82 Z906 82),Z2109,Z3620,(R u82 Z906 82)⟩,⟨Z1187,(R Z2323 u125 125),(R Z3907 u72 72),Z1187⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1500,Z2799,Z4039⟩,⟨(R u15 Z634 15),(R u39 Z1854 39),Z3324,(R Z4140 u112 112)⟩,⟨(R Z969 u115 115),Z2179,Z3706,(R Z969 u115 115)⟩,⟨Z1251,Z2361,Z3929,Z1251⟩⟩,⟨⟨(R u1 Z417 1),Z1536,Z2948,Z4058⟩,⟨(R Z694 u16 16),(R u98 Z1948 98),Z3445,Z4161⟩,⟨Z1064,Z2224,Z3769,Z1064⟩,⟨(R u82 Z1319 82),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3952 u112 112),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1332 82),(R (R Z2538 u97 97) u115 115),Z3960⟩,⟨(R u65 Z443 65),Z1545,(R (R Z2964 u123 123) u125 125),Z4064⟩,⟨Z707,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3464,Z707⟩,⟨Z1076,(R Z2247 u60 60),Z3791,Z1076⟩⟩,⟨⟨(R u65 Z129 65),(R u124 (R u92 Z1429 92) 124),(R Z2673 u60 60),Z4003⟩,⟨(R u15 Z525 15),(R u34 Z1723 34),(R u63 (R u61 Z3135 61) 63),(R Z4091 u115 115)⟩,⟨Z830,Z2067,Z3577,Z830⟩,⟨(R (R Z1155 u31 31) u55 55),(R u61 Z2296 61),Z3871,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u61 Z1467 61),(R Z2747 u125 125),(R Z4025 u112 112)⟩,⟨(R (R Z590 u16 16) u28 28),Z1799,(R (R Z3224 u125 125) u128 128),Z4126⟩,⟨(R u82 Z914 82),(R u34 Z2128 34),Z3639,(R u82 Z914 82)⟩,⟨Z1199,Z2329,(R Z3913 u72 72),Z1199⟩⟩,⟨⟨(R u39 Z319 39),Z1515,(R (R Z2880 u55 55) u64 64),(R Z4044 u115 115)⟩,⟨Z653,Z1886,Z3335,(R Z4145 u120 120)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2197,Z3724,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1268,Z2375,Z3935,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3984⟩,⟨(R u65 Z450 65),Z1606,Z2997,(R Z4070 u112 112)⟩,⟨Z721,Z2011,Z3493,Z721⟩,⟨(R u82 Z1107 82),Z2258,Z3813,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R u124 (R u92 Z1436 92) 124),(R u61 Z2708 61),(R Z4009 u120 120)⟩,⟨Z536,(R u98 Z1737 98),(R u63 (R u61 Z3139 61) 63),Z4101⟩,⟨(R u18 (R u1 Z840 1) 18),Z2089,Z3602,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1177 u95 95),Z2307,(R Z3896 u72 72),(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,(R Z2752 u125 125),Z4029⟩,⟨Z618,(R u34 Z1814 34),(R Z3228 u125 125),Z4130⟩,⟨Z937,(R u98 Z2151 98),Z3670,Z937⟩,⟨Z1213,Z2339,Z3918,Z1213⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1528,Z2912,Z4049⟩,⟨(R Z665 u79 79),(R (R Z1901 u97 97) u103 103),Z3351,Z4152⟩,⟨Z1046,(R Z2217 u123 123),Z3756,Z1046⟩,⟨Z1277,(R Z2379 u112 112),Z3943,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u92 Z1375 92),(R u98 (R u82 Z2587 82) 98),Z3988⟩,⟨Z512,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3016,Z4074⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z2019 39),Z3536,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1114 82),(R Z2271 u112 112),Z3830,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u124 (R u92 Z1440 92) 124),Z2729,Z4015⟩,⟨Z547,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z3185 61),Z4117⟩,⟨(R u82 (R u65 Z866 65) 82),Z2102,Z3617,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1181 u95 95),Z2315,(R Z3902 u72 72),(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1497 u95 95) u125 125),Z2787,Z4034⟩,⟨(R u15 Z622 15),(R u98 Z1840 98),Z3318,(R Z4136 u112 112)⟩,⟨(R Z965 u115 115),Z2166,Z3686,(R Z965 u115 115)⟩,⟨Z1235,Z2344,Z3924,Z1235⟩⟩,⟨⟨(R Z378 u16 16),Z1533,Z2932,Z4055⟩,⟨Z679,(R u34 Z1922 34),Z3424,(R Z4157 u115 115)⟩,⟨Z1057,(R Z2221 u123 123),Z3762,Z1057⟩,⟨Z1288,Z2446,Z3947,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 (R u92 Z1424 92) 124),(R (R Z2620 u55 55) u59 59),Z3997⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3125 61) 63),Z4081⟩,⟨Z815,Z2028,Z3543,Z815⟩,⟨Z1126,Z2285,Z3861,Z1126⟩⟩,⟨⟨(R u1 Z212 1),(R u61 Z1456 61),Z2736,Z4019⟩,⟨(R Z560 u79 79),Z1770,Z3220,Z4121⟩,⟨(R u82 Z907 82),(R Z2112 u97 97),Z3632,(R u82 Z907 82)⟩,⟨Z1190,(R Z2325 u125 125),(R Z3908 u72 72),Z1190⟩⟩,⟨⟨(R u39 Z310 39),Z1503,(R Z2802 u120 120),Z4040⟩,⟨Z643,(R u39 Z1855 39),Z3325,(R Z4141 u115 115)⟩,⟨Z970,(R (R Z2191 u47 47) u59 59),Z3716,Z970⟩,⟨Z1260,Z2363,Z3930,Z1260⟩⟩,⟨⟨(R u1 Z421 1),Z1539,Z2958,(R Z4059 u115 115)⟩,⟨(R Z695 u16 16),(R u98 Z1949 98),Z3452,(R Z4162 u120 120)⟩,⟨Z1065,Z2228,Z3773,Z1065⟩,⟨(R u82 Z1322 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3954,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,(R Z2539 u97 97),Z3981⟩,⟨(R u65 Z446 65),Z1546,(R u124 Z2992 124),Z4065⟩,⟨Z713,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3465,Z713⟩,⟨(R u18 Z1082 18),(R u124 Z2252 124),Z3792,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u124 (R u92 Z1430 92) 124),(R u124 Z2693 124),(R Z4006 u115 115)⟩,⟨(R u15 Z529 15),(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3136 61) 63),Z4093⟩,⟨(R u18 (R u1 Z833 1) 18),Z2068,Z3578,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,Z2303,Z3875,Z1158⟩⟩,⟨⟨(R u65 Z233 65),(R Z1468 u31 31),(R Z2748 u125 125),Z4026⟩,⟨(R u92 Z594 92),(R u34 Z1801 34),(R (R Z3225 u125 125) u128 128),(R Z4127 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2132 34),Z3641,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1200,Z2330,(R (R Z3914 u72 72) u120 120),Z1200⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1516,(R (R Z2881 u55 55) u64 64),Z4045⟩,⟨Z654,Z1887,Z3337,(R Z4146 u120 120)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2201,Z3726,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1271,(R Z2376 u112 112),(R Z3936 u120 120),Z1271⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3985⟩,⟨(R u65 Z452 65),(R (R (R Z1627 u16 16) u28 28) u31 31),Z2998,Z4071⟩,⟨Z722,(R u39 Z2013 39),Z3496,Z722⟩,⟨(R u82 Z1108 82),(R u124 Z2259 124),Z3823,(R u82 Z1108 82)⟩⟩,⟨⟨Z194,(R u92 Z1437 92),Z2710,(R Z4010 u120 120)⟩,⟨Z541,(R u98 Z1739 98),(R u63 (R u61 Z3140 61) 63),Z4114⟩,⟨(R u82 (R u65 Z859 65) 82),Z2091,Z3613,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1178,Z2309,(R Z3899 u72 72),Z1178⟩⟩,⟨⟨Z281,Z1490,Z2753,(R Z4030 u120 120)⟩,⟨(R u15 Z619 15),(R u98 Z1827 98),(R u127 Z3260 127),Z4132⟩,⟨Z948,(R u98 Z2154 98),Z3680,Z948⟩,⟨(R (R Z1232 u72 72) u120 120),Z2341,Z3921,(R (R Z1232 u72 72) u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1529,(R u61 Z2929 61),Z4050⟩,⟨(R Z666 u79 79),Z1905,Z3395,(R Z4153 u115 115)⟩,⟨Z1048,Z2218,Z3758,Z1048⟩,⟨Z1280,(R Z2381 u112 112),Z3944,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3991⟩,⟨(R u15 Z513 15),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R u124 (R u92 Z3112 92) 124),(R Z4075 u120 120)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z2020 39),Z3539,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),Z2276,Z3831,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u92 Z1441 92),Z2730,Z4016⟩,⟨Z554,Z1746,(R u61 Z3186 61),(R Z4118 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2103,Z3618,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2317,(R Z3903 u72 72),Z1182⟩⟩,⟨⟨Z300,(R Z1498 u125 125),Z2788,Z4035⟩,⟨(R u15 Z631 15),(R u98 Z1841 98),Z3319,(R (R Z4137 u112 112) u120 120)⟩,⟨(R Z966 u115 115),Z2170,Z3688,(R Z966 u115 115)⟩,⟨Z1239,Z2345,Z3925,Z1239⟩⟩,⟨⟨Z406,Z1534,Z2946,(R Z4056 u112 112)⟩,⟨Z680,(R u98 Z1936 98),Z3434,(R Z4158 u120 120)⟩,⟨Z1058,(R Z2222 u123 123),Z3763,Z1058⟩,⟨(R u18 Z1293 18),(R (R Z2456 u47 47) u64 64),Z3950,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u92 Z1425 92),Z2647,Z3998⟩,⟨(R u15 Z519 15),(R u34 (R u1 Z1666 1) 34),(R u63 (R u61 Z3126 61) 63),Z4083⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z2031,Z3559,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨Z1129,(R u61 Z2286 61),Z3865,Z1129⟩⟩,⟨⟨(R u65 Z226 65),(R u61 Z1457 61),Z2738,Z4020⟩,⟨(R Z561 u79 79),Z1781,Z3221,Z4123⟩,⟨(R u82 Z909 82),(R Z2114 u97 97),Z3633,(R u82 Z909 82)⟩,⟨Z1191,(R Z2326 u125 125),(R (R Z3909 u72 72) u112 112),Z1191⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1504,(R Z2805 u120 120),(R Z4041 u112 112)⟩,⟨Z650,(R u39 Z1866 39),Z3327,(R Z4142 u115 115)⟩,⟨(R u18 Z971 18),(R (R Z2193 u47 47) u59 59),Z3719,(R u18 Z971 18)⟩,⟨Z1262,Z2364,(R Z3931 u112 112),Z1262⟩⟩,⟨⟨(R u1 Z423 1),Z1540,(R (R Z2959 u123 123) u125 125),Z4060⟩,⟨Z700,Z1955,Z3458,(R Z4164 u120 120)⟩,⟨Z1069,Z2230,Z3784,Z1069⟩,⟨(R u82 Z1323 82),Z2488,Z3956,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
