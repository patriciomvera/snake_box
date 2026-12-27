import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2538537 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 1745101) (lf 3162467) (lf 17314168838)) (node (lf 119309428007061) (lf 6241820693) (lf 1753174) (lf 119309428007061)) (node (lf 127005338443943) (lf 127558852821190) (lf 127005338443943) (lf 127005338443943)) (node (lf 133603213615283) (lf 3277077) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 94568470151309) (lf 14564270279) (lf 3187075) (lf 94568470151309)) (node (lf 12550643867) (lf 118761685926038) (lf 12550643867) (lf 12550643867)) (node (lf 8560118009301034123400) (lf 129758144512202) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16443220149) (lf 3162407) (lf 16443220149) (lf 16443220149))) (node (node (lf 1728661) (lf 15906480331) (lf 126454038577176) (lf 1728661)) (node (lf 1288046537603203086) (lf 1558296054712582170) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 15906349229) (lf 15839592624) (lf 15906349229) (lf 15906349229)) (node (lf 466969) (lf 3522875) (lf 466969) (lf 466969))) (node (node (lf 47832447000599) (lf 598033) (lf 1425454) (lf 47832447000599)) (node (lf 88521357631641) (lf 761945) (lf 88521357631641) (lf 88521357631641)) (node (lf 3288719377) (lf 16443408564) (lf 3288719377) (lf 3288719377)) (node (lf 102816283967642) (lf 3244369) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 2617368583) (lf 118211393167559) (lf 3285391) (lf 2617368583)) (node (lf 7969822190145161576596) (lf 16443416787) (lf 133056342933606) (lf 7969822190145161576596)) (node (lf 126455515512999) (lf 127008761233574) (lf 126455515512999) (lf 126455515512999)) (node (lf 16308953267) (lf 3522841) (lf 16308953267) (lf 16308953267))) (node (node (lf 43432789794827) (lf 1663051) (lf 83572547584016) (lf 43432789794827)) (node (lf 120409073901723) (lf 1777753) (lf 120409073901723) (lf 120409073901723)) (node (lf 129204361732267) (lf 15906726093) (lf 129204361732267) (lf 129204361732267)) (node (lf 1396146674501730326) (lf 3211569) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 1466523) (lf 647239) (lf 100066027552796) (lf 1466523)) (node (lf 87971601760398) (lf 120960977551514) (lf 87971601760398) (lf 87971601760398)) (node (lf 3288719375) (lf 1666395641519816754) (lf 3288719375) (lf 3288719375)) (node (lf 101716906541208) (lf 3506497) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 10671562903) (lf 120410953392339) (lf 119858981978166) (lf 10671562903)) (node (lf 88521156264080) (lf 133606435250403) (lf 88521156264080) (lf 88521156264080)) (node (lf 97318524526737) (lf 206715971371064) (lf 97318524526737) (lf 97318524526737)) (node (lf 4094124061) (lf 3490135) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 110511187435657) (lf 117661570236615) (lf 3309941) (lf 110511187435657)) (node (lf 32437673631771) (lf 1761367) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825606697) (lf 1621353597059530792) (lf 3825606697) (lf 3825606697)) (node (lf 7852171285) (lf 3440927) (lf 7852171285) (lf 7852171285))) (node (node (lf 113811198828687) (lf 129207314800843) (lf 1179664) (lf 113811198828687)) (node (lf 103914654638229) (lf 729161) (lf 103914654638229) (lf 103914654638229)) (node (lf 128654538801323) (lf 876623) (lf 128654538801323) (lf 128654538801323)) (node (lf 100617260679318) (lf 3408183) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1243039680132513813) (lf 5302181903) (lf 1277980) (lf 1243039680132513813)) (node (lf 2214846489) (lf 6241869901) (lf 2214846489) (lf 2214846489)) (node (lf 96768768688294) (lf 134156727894194) (lf 96768768688294) (lf 96768768688294)) (node (lf 1414163272303001626) (lf 3195205) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 118208171548823) (lf 14698586323) (lf 117660227125306) (lf 118208171548823)) (node (lf 1417385) (lf 1892455) (lf 1417385) (lf 1417385)) (node (lf 11879702673) (lf 3195139) (lf 11879702673) (lf 11879702673)) (node (lf 103915929829532) (lf 3440987) (lf 103915929829532) (lf 103915929829532)))) (node (node (node (lf 5033287691) (lf 729161) (lf 3424633) (lf 5033287691)) (node (lf 50029859659787) (lf 1540278906820018198) (lf 50029859659787) (lf 50029859659787)) (node (lf 11342766217) (lf 1925227) (lf 11342766217) (lf 11342766217)) (node (lf 12685090997) (lf 3195173) (lf 12685090997) (lf 12685090997))) (node (node (lf 792721505079378060) (lf 128657491869899) (lf 100065759117336) (lf 792721505079378060)) (node (lf 1302559) (lf 119311374647496) (lf 1302559) (lf 1302559)) (node (lf 11879686315) (lf 647215) (lf 11879686315) (lf 11879686315)) (node (lf 3825655849) (lf 3359035) (lf 3825655849) (lf 3825655849))) (node (node (lf 99516339658901) (lf 13893157006) (lf 117658348077086) (lf 99516339658901)) (node (lf 270365) (lf 121510666338508) (lf 270365) (lf 270365)) (node (lf 96218677297294) (lf 7852679253) (lf 96218677297294) (lf 96218677297294)) (node (lf 103916399583387) (lf 3342661) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 118209782210711) (lf 16309215443) (lf 126457662455886) (lf 118209782210711)) (node (lf 1368103) (lf 6912794663) (lf 1368103) (lf 1368103)) (node (lf 63225878470707) (lf 3449251) (lf 63225878470707) (lf 63225878470707)) (node (lf 630857) (lf 3440993) (lf 630857) (lf 630857))))) (node (node (node (node (lf 1006706695) (lf 14228750536) (lf 3309923) (lf 1006706695)) (node (lf 119309428072601) (lf 7852433429) (lf 126458467762266) (lf 119309428072601)) (node (lf 127005875314855) (lf 127558852821158) (lf 127005875314855) (lf 127005875314855)) (node (lf 16308936883) (lf 3211543) (lf 16308936883) (lf 16308936883))) (node (node (lf 112161729937549) (lf 15638012103) (lf 3219847) (lf 112161729937549)) (node (lf 14698127515) (lf 972895731106496662) (lf 14698127515) (lf 14698127515)) (node (lf 1400875) (lf 129758144512170) (lf 1400875) (lf 1400875)) (node (lf 1499191) (lf 3309863) (lf 1499191) (lf 1499191))) (node (node (lf 1269911) (lf 1062970472097464460) (lf 128653061865496) (lf 1269911)) (node (lf 720663361889681550) (lf 1558295504352788506) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1433647) (lf 1990771) (lf 1433647) (lf 1433647)) (node (lf 101717107974297) (lf 3350935) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 30238650327047) (lf 1513252360850833424) (lf 102266795671606) (lf 30238650327047)) (node (lf 88521357631633) (lf 193520221224992) (lf 88521357631633) (lf 88521357631633)) (node (lf 3288702993) (lf 7852466233) (lf 3288702993) (lf 3288702993)) (node (lf 1548349) (lf 3359063) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2617434119) (lf 127007486189767) (lf 3359091) (lf 2617434119)) (node (lf 7969822186296669536392) (lf 14832836821) (lf 1884262) (lf 7969822186296669536392)) (node (lf 126456052383911) (lf 1908841) (lf 126456052383911) (lf 126456052383911)) (node (lf 16308986035) (lf 3391773) (lf 16308986035) (lf 16308986035))) (node (node (lf 96217938927759) (lf 12175328513094859710474) (lf 85771570872336) (lf 96217938927759)) (node (lf 14698373275) (lf 729175) (lf 14698373275) (lf 14698373275)) (node (lf 129205167038635) (lf 15906726061) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135846) (lf 3162419) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1728667) (lf 647183) (lf 113260167282716) (lf 1728667)) (node (lf 87421510402190) (lf 120410617757850) (lf 87421510402190) (lf 87421510402190)) (node (lf 3154436111) (lf 1666395641519685682) (lf 3154436111) (lf 3154436111)) (node (lf 1531963) (lf 3522881) (lf 1531963) (lf 1531963))) (node (node (lf 12282175639) (lf 133605092925651) (lf 128655075131446) (lf 12282175639)) (node (lf 368681) (lf 15705358563) (lf 368681) (lf 368681)) (node (lf 11879702701) (lf 206715166064696) (lf 11879702701) (lf 11879702701)) (node (lf 4094009373) (lf 3539287) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 109962438246537) (lf 126457663258823) (lf 3342709) (lf 109962438246537)) (node (lf 50029859676187) (lf 1540279456911474758) (lf 50029859676187) (lf 50029859676187)) (node (lf 7046832169) (lf 15638257865) (lf 7046832169) (lf 7046832169)) (node (lf 12416622771) (lf 3490079) (lf 12416622771) (lf 12416622771))) (node (node (lf 113260302041231) (lf 119860593524939) (lf 85772107743256) (lf 113260302041231)) (node (lf 121508719763613) (lf 729113) (lf 121508719763613) (lf 121508719763613)) (node (lf 128655344107691) (lf 876591) (lf 128655344107691) (lf 128655344107691)) (node (lf 1515577) (lf 3424567) (lf 1515577) (lf 1515577))) (node (node (lf 10537345173) (lf 113813078204559) (lf 100066161770526) (lf 10537345173)) (node (lf 270367) (lf 6241869853) (lf 270367) (lf 270367)) (node (lf 792729753094504590) (lf 134156727763122) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1414163272302936090) (lf 3227973) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 12282224791) (lf 16309199059) (lf 128655343566906) (lf 12282224791)) (node (lf 1482921) (lf 7047274595) (lf 1482921) (lf 1482921)) (node (lf 11879686289) (lf 3293443) (lf 11879686289) (lf 11879686289)) (node (lf 175925887434784) (lf 3539291) (lf 175925887434784) (lf 175925887434784)))) (node (node (node (lf 2885902347) (lf 860233) (lf 3449251) (lf 2885902347)) (node (lf 50031738740763) (lf 118211661586583) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637749927) (lf 130307900334251) (lf 15637749927) (lf 15637749927)) (node (lf 12416622741) (lf 3227941) (lf 12416622741) (lf 12416622741))) (node (node (lf 792721505079378056) (lf 761933) (lf 113259898847256) (lf 792721505079378056)) (node (lf 1288047087694594070) (lf 119311240331416) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 12684992683) (lf 1941737) (lf 12684992683) (lf 12684992683)) (node (lf 3825655833) (lf 3391803) (lf 3825655833) (lf 3825655833))) (node (node (lf 1237015) (lf 647241) (lf 126454441230366) (lf 1237015)) (node (lf 2214797329) (lf 121510666338460) (lf 2214797329) (lf 2214797329)) (node (lf 1450033) (lf 7852679221) (lf 1450033) (lf 1450033)) (node (lf 103366643826858) (lf 3162439) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 84628054252200188107210772) (lf 16309248211) (lf 128656685744206) (lf 84628054252200188107210772)) (node (lf 56628540153895) (lf 13208337187768711561254) (lf 56628540153895) (lf 56628540153895)) (node (lf 1378164162030895155) (lf 3514795) (lf 1378164162030895155) (lf 1378164162030895155)) (node (lf 178126521466952) (lf 3490145) (lf 178126521466952) (lf 178126521466952))))) (node (node (node (node (lf 2617319431) (lf 1630279) (lf 3359079) (lf 2617319431)) (node (lf 6789122479188201341064) (lf 14564368595) (lf 1785946) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 1044962122311188646) (lf 127005875364007) (lf 127005875364007)) (node (lf 12550856883) (lf 3375385) (lf 12550856883) (lf 12550856883))) (node (node (lf 1171471) (lf 15638143177) (lf 3416479) (lf 1171471)) (node (lf 12550660251) (lf 118761685827734) (lf 12550660251) (lf 12550660251)) (node (lf 10994736874783114616842) (lf 129758144315562) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1396146674501828646) (lf 3244331) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 1466519) (lf 1695823) (lf 1245208) (lf 1466519)) (node (lf 87971601793174) (lf 120960977617098) (lf 87971601793174) (lf 87971601793174)) (node (lf 26941189316623) (lf 64329148424243) (lf 26941189316623) (lf 26941189316623)) (node (lf 101717107875993) (lf 3375425) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 47832447049751) (lf 1728595) (lf 113261912113206) (lf 47832447049751)) (node (lf 88521357598865) (lf 1859683) (lf 88521357598865) (lf 88521357598865)) (node (lf 3288670225) (lf 206715971502168) (lf 3288670225) (lf 3288670225)) (node (lf 4094124085) (lf 3408215) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 4764917767) (lf 127008023060679) (lf 3391859) (lf 4764917767)) (node (lf 7969822190145161576584) (lf 16443449557) (lf 1917034) (lf 7969822190145161576584)) (node (lf 1384489) (lf 7047274569) (lf 1384489) (lf 1384489)) (node (lf 7852171315) (lf 3359007) (lf 7852171315) (lf 7852171315))) (node (node (lf 113810124972175) (lf 129206509478091) (lf 86871082516496) (lf 113810124972175)) (node (lf 85837127663781805736280084) (lf 5973401625) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129205167055019) (lf 130307833036972) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135830) (lf 3309875) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1728691) (lf 5302214727) (lf 126454307012636) (lf 1728691)) (node (lf 1318945) (lf 1810525) (lf 1318945) (lf 1318945)) (node (lf 97318524510375) (lf 1666395090623021106) (lf 97318524510375) (lf 97318524510375)) (node (lf 33539064487963) (lf 3547567) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 14429659287) (lf 14430150867) (lf 1490998) (lf 14429659287)) (node (lf 434217) (lf 16242229475) (lf 434217) (lf 434217)) (node (lf 97318524493969) (lf 3162371) (lf 97318524493969) (lf 97318524493969)) (node (lf 103916399665309) (lf 3359067) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1812062219) (lf 126458200129735) (lf 3252619) (lf 1812062219)) (node (lf 50031738724379) (lf 1540279456911474710) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879653543) (lf 15638257833) (lf 11879653543) (lf 11879653543)) (node (lf 12685058227) (lf 3522847) (lf 12685058227) (lf 12685058227))) (node (node (lf 113261375783055) (lf 128656686547147) (lf 86871619387416) (lf 113261375783055)) (node (lf 121508719730829) (lf 119311441764505) (lf 121508719730829) (lf 121508719730829)) (node (lf 3288703019) (lf 843855) (lf 3288703019) (lf 3288703019)) (node (lf 3825655833) (lf 3506487) (lf 3825655833) (lf 3825655833))) (node (node (lf 14295441557) (lf 13893189830) (lf 102265185058846) (lf 14295441557)) (node (lf 2214830105) (lf 121510733455517) (lf 2214830105) (lf 2214830105)) (node (lf 96768768688270) (lf 133605831098546) (lf 96768768688270) (lf 96768768688270)) (node (lf 1414162721943142426) (lf 3260741) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 14429708439) (lf 133605361377491) (lf 1523770) (lf 14429708439)) (node (lf 1482925) (lf 7047274567) (lf 1482925) (lf 1482925)) (node (lf 11879653521) (lf 3326211) (lf 11879653521) (lf 11879653521)) (node (lf 175925887369248) (lf 3318163) (lf 175925887369248) (lf 175925887369248)))) (node (node (node (lf 5033385995) (lf 598025) (lf 3506553) (lf 5033385995)) (node (lf 10671595675) (lf 118761685926086) (lf 10671595675) (lf 10671595675)) (node (lf 12416589993) (lf 130307900137643) (lf 12416589993) (lf 12416589993)) (node (lf 16443187381) (lf 3309861) (lf 16443187381) (lf 16443187381))) (node (node (lf 792721505079361672) (lf 630797) (lf 117657945423896) (lf 792721505079361672)) (node (lf 1288047087694594062) (lf 1558296054712647754) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 15906218155) (lf 1941681) (lf 15906218155) (lf 15906218155)) (node (lf 3825639449) (lf 3440955) (lf 3825639449) (lf 3825639449))) (node (node (lf 30238650343447) (lf 647185) (lf 128653464518686) (lf 30238650343447)) (node (lf 270361) (lf 121510666272924) (lf 270361) (lf 270361)) (node (lf 3288719405) (lf 1675403390463148084) (lf 3288719405) (lf 3288719405)) (node (lf 103366643826842) (lf 3342663) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 84628054252200188107210760) (lf 7852466261) (lf 1687630) (lf 84628054252200188107210760)) (node (lf 10847144907794660253702) (lf 128108608413863) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 102816619602099) (lf 3547567) (lf 102816619602099) (lf 102816619602099)) (node (lf 1679561) (lf 3514795) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1543626759) (lf 12027736546106405347334) (lf 3211625) (lf 1543626759)) (node (lf 7969714099905612644488) (lf 14832804051) (lf 128658296356966) (lf 7969714099905612644488)) (node (lf 100067236446375) (lf 127558852591782) (lf 100067236446375) (lf 100067236446375)) (node (lf 133603213631667) (lf 3490073) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 17043571204107) (lf 14564270217) (lf 3383707) (lf 17043571204107)) (node (lf 14698143899) (lf 118211594469526) (lf 14698143899) (lf 14698143899)) (node (lf 102816082665643) (lf 129207784521898) (lf 102816082665643) (lf 102816082665643)) (node (lf 1396146674501828630) (lf 3309867) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 1728663) (lf 647243) (lf 86871887822876) (lf 1728663)) (node (lf 87971601793166) (lf 120960977617050) (lf 87971601793166) (lf 87971601793166)) (node (lf 3288719399) (lf 63228563054643) (lf 3288719399) (lf 3288719399)) (node (lf 101717040857256) (lf 3440961) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 10256777044238889312262) (lf 63228026216531) (lf 117659958689846) (lf 10256777044238889312262)) (node (lf 88521290514576) (lf 194620672491619) (lf 88521290514576) (lf 88521290514576)) (node (lf 11215841098488869093392) (lf 206715971502136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 4094124077) (lf 3424599) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 92919001391241) (lf 127008023109831) (lf 3424627) (lf 92919001391241)) (node (lf 1269787) (lf 16443482325) (lf 1982578) (lf 1269787)) (node (lf 3288670247) (lf 7047274537) (lf 3288670247) (lf 3288670247)) (node (lf 3825639445) (lf 3408159) (lf 3825639445) (lf 3825639445))) (node (node (lf 113811198713999) (lf 129207314784459) (lf 100065222246416) (lf 113811198713999)) (node (lf 85837127663781805736280076) (lf 5973401625) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102266259734699) (lf 876647) (lf 102266259734699) (lf 102266259734699)) (node (lf 101167352037526) (lf 3359031) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 945853788618670228) (lf 5302214671) (lf 128653330300956) (lf 945853788618670228)) (node (lf 2214846493) (lf 6241869909) (lf 2214846493) (lf 2214846493)) (node (lf 96218744414351) (lf 134156727894226) (lf 96218744414351) (lf 96218744414351)) (node (lf 1414163272303001642) (lf 3178821) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 100615985504407) (lf 133605361361107) (lf 113262180548666) (lf 100615985504407)) (node (lf 160532187676712) (lf 16242262243) (lf 160532187676712) (lf 160532187676712)) (node (lf 11879702697) (lf 3187075) (lf 11879702697) (lf 11879702697)) (node (lf 103916399599773) (lf 3391835) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 2885804043) (lf 598087) (lf 3375481) (lf 2885804043)) (node (lf 32437673615371) (lf 1540279456911376406) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416524455) (lf 128108541313192) (lf 12416524455) (lf 12416524455)) (node (lf 16443154611) (lf 3178789) (lf 16443154611) (lf 16443154611))) (node (node (lf 1187857) (lf 128657491853515) (lf 95667712540696) (lf 1187857)) (node (lf 8117414155484147122316) (lf 119311441666201) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3288702989) (lf 843823) (lf 3288702989) (lf 3288702989)) (node (lf 466999) (lf 3522871) (lf 466999) (lf 466999))) (node (node (lf 12147990677) (lf 13893189774) (lf 113260301500446) (lf 12147990677)) (node (lf 2214830097) (lf 121510733389981) (lf 2214830097) (lf 2214830097)) (node (lf 96768768655502) (lf 2007157) (lf 96768768655502) (lf 96768768655502)) (node (lf 103916399648939) (lf 3293509) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14429905047) (lf 14698602707) (lf 117661569302606) (lf 14429905047)) (node (lf 12081004712) (lf 7047274535) (lf 12081004712) (lf 12081004712)) (node (lf 1466419) (lf 3350935) (lf 1466419) (lf 1466419)) (node (lf 175925618933792) (lf 3375457) (lf 175925618933792) (lf 175925618933792)))) (node (node (node (lf 95118293082253) (lf 7047028745) (lf 3539321) (lf 95118293082253)) (node (lf 120407194837147) (lf 972895731106496662) (lf 120407194837147) (lf 120407194837147)) (node (lf 15637881001) (lf 129207851638955) (lf 15637881001) (lf 15637881001)) (node (lf 12685058197) (lf 3326245) (lf 12685058197) (lf 12685058197))) (node (node (lf 1466517) (lf 14832738507) (lf 119856968712216) (lf 1466517)) (node (lf 1288047087694561294) (lf 1558296054712647706) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 12685025453) (lf 1908913) (lf 12685025453) (lf 12685025453)) (node (lf 466985) (lf 3506491) (lf 466985) (lf 466985))) (node (node (lf 47830836387863) (lf 630801) (lf 1294366) (lf 47830836387863)) (node (lf 270353) (lf 121510263619740) (lf 270353) (lf 270353)) (node (lf 3288719401) (lf 134706483601589) (lf 3288719401) (lf 3288719401)) (node (lf 103366643761306) (lf 3342667) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 119307817394325) (lf 5973385237) (lf 126458199326806) (lf 119307817394325)) (node (lf 100617059377319) (lf 127008828350631) (lf 100617059377319) (lf 100617059377319)) (node (lf 12550840499) (lf 3178773) (lf 12550840499) (lf 12550840499)) (node (lf 1745097) (lf 3539297) (lf 1745097) (lf 1745097))))))
set_option maxRecDepth 65536 in
private def p2538537 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe32202c4270809 0x12461e2838d884e 0xacc22044938176 0x125604d80ba8883) (w 0xf2a24bc04303b9 0xdec1e443cb86fa 0x106224cc39303ee 0x12761e3849b8836)) (q (w 0x80a24fc2e90601 0x106c1fc42b7856e 0xe341fb44198832 0x128e21384168943) (w 0xfdc1dcc4270771 0xf5c1fa839c894b 0x12a60fd84a781de 0xb12251c4a3075d))) (q (q (w 0x83c12a44ab8462 0x12be13a82c4895b 0x12c603581890359 0xe52259c22d04ad) (w 0x26c05e839586fa 0x12de0968158896b 0x96225cc1870359 0x10c06344bb840a)) (q (w 0x2940ee44bd8192 0xb412c44bf8316 0x130e05382c68983 0x34c262c09b0179) (w 0xc1c08f81aa898f 0x10841d544c98206 0x132e0db81a48757 0x2fa266c19d06c1)))) (q (q (q (w 0xf12267c0d100ba 0x41418144d18772 0x135601880c689a7 0xf241fdc3fd07f5) (w 0xde61bc83b289af 0x109c1f643b38352 0xeea26cc3f707db 0xad415b43bb884a)) (q (w 0xebe21383ae856f 0xf1224ec49d06d1 0x13760d484db875e 0x6a426fc37b0769) (w 0x106c1f344e18726 0xa5c271c39107cf 0xf8e21383e289cb 0x6c2273c3790721))) (q (q (w 0xdec1c944e9820a 0xe4e1e781fa86f7 0xdde0778377073d 0x63e0fd818f094d) (w 0xe7e0ef804903b5 0x1a406244a7824e 0x7d2276c0a509d7 0x9dc15044ef89ae)) (q (w 0x13ce01880ca89e3 0xf9427ac42507dd 0x13de174835487cb 0x96227cc20f04b1) (w 0xc5418344fb8412 0x4140ac44fd8202 0x116c19a845689ff 0x115c198845c8a03))))) (q (q (q (q (w 0x14160f484508a07 0x11fa283c499017d 0xa8223bc477066a 0xc92284c2b504da) (w 0x7da285c13b0282 0x106c207450d82c2 0x102e213840a881f 0x106e20684250761)) (q (w 0x772213c09d0189 0x742287c1930332 0xdb2288c1f309a2 0x41cb85138842) (w 0xd641b4451581de 0x146615983688a2f 0x4a206c4250819 0xdb40004227844e))) (q (q (w 0x128c1b5436d86de 0x4e4099436f8352 0xdf61be83c08a37 0x95a1e0c1bb0a31) (w 0x6dc0fb45198462 0x3e409181588a3b 0x2ac13b82ca8a3f 0x148e10482548a43)) (q (w 0xa7e15b806d053d 0x552292c0ab058d 0x552293c13b027e 0x5e40e84529822a) (w 0x14b61ab83688a57 0xc12297c2310595 0x6740e443058616 0x14ce13a82ca8a63)))) (q (q (q (w 0x42608481170359 0x32a29ac28b0405 0x3c40e44537814e 0x14ee15783688a73) (w 0xf3a084c1090361 0xf3e0fd80010a26 0x6c2289c1a106c1 0x13bc171453d830e)) (q (w 0xb6c10082dc89df 0xb1c147834e85b7 0x8c412a426f84de 0x2ec25082e285bb) (w 0xb2c11f82c68943 0x150602f80ba8a7f 0xbb22a1c18706a9 0x10941c7454585fe))) (q (q (w 0x69c27380be8a8f 0x127624e81f28a93 0x76a1f7c54707dd 0x13922a3c1970342) (w 0x152e2a0805f055a 0x9a610182690465 0x5622a6c20f054d 0x136417145298a52)) (q (w 0xf0c1ef44d9857e 0x8ae000822b06ea 0xfa2072c0e50191 0x139c0d343df89be) (w 0x19427280ba87d3 0x139618a830289bf 0xf640fd454f8206 0x154603b82a087b3)))))) (q (q (q (q (q (w 0xeda2a9c0450541 0x19405d43b7879a 0xf5c1fa84108aab 0xa52208c1fb06ba) (w 0x6b22abc3f907ce 0xf4c0fd4559808e 0x156e04d82c087a7 0xd821ebc3d703f5)) (q (w 0x65e1a78355032e 0xa721b0c065034d 0xa3c289455d841e 0x142603685088abf) (w 0x21b9c3730001 0xdc4000437586ea 0xdc61cb80ee8003 0x3ba1cbc39901dd))) (q (q (w 0xe7407743998736 0xe6e1e881fa81df 0xe2a0fdc3d503f5 0xff41c3438b884a) (w 0xe261e68388870f 0xf6a1cec4210801 0x10841d043cd8842 0x621180008743)) (q (w 0xe6a1cbc423072d 0x10541cc439b8846 0xf4620a83d28733 0xdca0fdc40903f5) (w 0xfd41eb437387ea 0xdd61e1837487a7 0x7ca1e1c0d10a95 0xc3c25443d583d2)))) (q (q (q (w 0x4ec09843d7861a 0xeb2098c1e103ba 0x126c1b5413b86e6 0xd441448354875b) (w 0xf6e1f782c28513 0x6b21f7c2650a99 0xa521fac18900e6 0x101c18843fd80c2)) (q (w 0x22a200c3970623 0x23c2aa40138026 0x101e06c84ee8117 0xa72204c0dd03e5) (w 0xc0214ec2a5008e 0xba420ac20d0626 0x108e17481968843 0xc82212c20d060d))) (q (q (w 0xb8a254c329045e 0x4822a5c1f309ae 0x88c1814121801e 0x155c17145618612) (w 0x101e0f484068aaf 0x6b22b1c04b0591 0x61c0d545658092 0xb5c16a82028acf)) (q (w 0xe641d2812485ab 0xe66194832085af 0xb1a162c5630589 0x6140d843a58146) (w 0x15ae0c381dc8ad3 0x31a2b6c22d04a9 0x9522b7c02d01c6 0x83c18045718452))))) (q (q (q (q (w 0xf740fc82068ae7 0x3400e83750456 0xa5414982bd057e 0x4be09e812e803b) (w 0x4f60b383970751 0xb220b3c2ad07f9 0x3410341f985aa 0xa92006c2950526)) (q (w 0x81e2ae820f008e 0xa7200ec2670039 0x82c12a42098412 0xa7611884ac8457) (w 0xafe1a481770359 0x12aa1cbc22d0731 0x15321ccc2310ac6 0x106417143a980ee))) (q (q (w 0xff603280be87bb 0x154211fc23f0a69 0x2ac165441984f2 0x9e4150455184f6) (w 0x158e11b84ac8abb 0x15d60fe82010571 0x722bbc18b03c1 0xb8c1fb83e307da)) (q (w 0x15e61668398803b 0x15321d2c27b0749 0x30a2bdc04b0086 0x99c14940c3813a) (w 0x15fe12a82050afb 0x3122c0c18b03b9 0x1742a4458380e6 0x161e01680c88b0b)))) (q (q (q (w 0x37422980690871 0xcc4232458981a6 0x9fc0c7446b88d6 0x2b40888137047a) (w 0x162421340ad815e 0x364069844908a6 0x27427540af819a 0xb2a09bc0e10223)) (q (w 0x974217418f84f6 0x9fe09681e0847b 0x552217c2e9064d 0xd02275c1d30246) (w 0x7042a54589865a 0x57c1b8458b8566 0x6f40f9415d82ba 0x6540f0415f83ca))) (q (q (w 0xa141a741bd83be 0x4b40ef458d851a 0x1646174858c8b1f 0x164e05380690195) (w 0x5622a2c3430a89 0xc0a28dc1570a36 0xc412c45958202 0xb0c1f282928b2f)) (q (w 0xc8c120823287cb 0x42a2ccc3270467 0x4040a8459b8236 0x80c14582c68b3b) (w 0x14de03a85368b3f 0x7da2d0c19503e1 0x88410944dd89ba 0xd52109c2a70542))))))) (q (q (q (q (q (q (w 0x14fc2cf45a384ea 0x169608281ae8b3f 0x41a26ec1b509b9 0x41e18083090236) (w 0xc8208dc30f0a29 0x312097c327025e 0x83c184430180ea 0xc861078106861f)) (q (w 0x6921a5c1790695 0x88c152451582f2 0x8342cf45a7844a 0xa822cfc2a70542) (w 0x6aa145c26d0516 0x11c1a945a9808a 0x88e11182148b57 0x119224ec3570939))) (q (q (w 0x19414a423d847a 0x16b6195832288cb 0xe9a2d7c0650a91 0x49c07b45b186e6) (w 0xd4414484cc8b67 0x1a405280ca8b6b 0xf761ee83688b6f 0x8422dcc04d0595)) (q (w 0x1242c145bb8ac2 0x6640ed45bd8362 0x47408b81508b7f 0x14fc01882348b83) (w 0x149c0ef45c38596 0x64c2df45c5824e 0x171e16984508b7f 0x84a2e4c09d0601)))) (q (q (q (w 0x29418045cb84f2 0xb2c29f82348603 0x9dc2e18536846b 0x32a29bc12d0152) (w 0x171c2424035806a 0xd6c1eb848a8b87 0x1736007803a8b8f 0xc9a2ccc12d0b31)) (q (w 0x4a42d645cf825a 0x3c409985c08b5b 0x894110849e8267 0x139608084e48ba3) (w 0x16f22e9c2b30879 0xaac2e945bd80e6 0x7f411b82568ba7 0xb3416385c2846f))) (q (q (w 0x34c06f842c8bab 0x171e1ac85c6885b 0x127a2c5c0dd0b15 0xbf42cd45d78422) (w 0x97612e843085fb 0x6540d6459b88fa 0x176e04e85828bb3 0x177603981890361)) (q (w 0x8562cb82370429 0x31211bc5710585 0x16ec184457180de 0x13cc03985648b2f) (w 0x4a40a8456580e6 0x906120832c8b77 0x3da2efc1870b69 0x16e40ee45e182fa))))) (q (q (q (q (w 0x4b41cf45b98156 0x179613a834e8bc7 0x14d22f3c17102a9 0x88615082a70442) (w 0x6b2182c2050609 0x4140d5453580ee 0xabc030836e8bd3 0x1e42d242af8376)) (q (w 0x17ae0bc81a686df 0x16fe2df85c101ed 0x17b619b8333090d 0x17be07c812302a1) (w 0x10f6032805d0879 0x10f421c805f08cd 0x10f603281a880bf 0x492191c33d0645))) (q (q (w 0xcf60e781d10036 0xd2a233c0450b55 0x61c1a9434b84ce 0x3d607a85388b57) (w 0x12f2204c1c10811 0x16a42d244bd8056 0x11c25c4539820a 0x77225cc5df0a86)) (q (w 0x3f22a1c0a102fe 0x9ec29240fd8016 0x31e01580c68b53 0xc9218ec31d04ad) (w 0x1462194c329045a 0x940ab45df8062 0x17ce031836c8be3 0x2120a9c12302a5)))) (q (q (q (w 0x54a113c089044e 0xe841b84153804a 0x4be118812e86e3 0x3bc173835b0691) (w 0x17c22c43498806 0x100e2da81ac8743 0xd7200fc01f0071 0xe61b3836b04fa)) (q (w 0x9f60ca81990355 0x147209dc13b02f5 0x55c230435d82c2 0x9407c814506cf) (w 0xfa42aa414582b6 0x4b423043e980ca 0x14761f1846488b3 0x17d619c833708f1))) (q (q (w 0x552049c0930941 0x10e2250c12702d2 0x10d22fbc1b70382 0x17e6148805f00c2) (w 0x603380010705 0x10f2033c2d30125 0x5cc00f409389b6 0x34c04981f6803f)) (q (w 0xe440a383b282e7 0x36406f842a8707 0x6dc155836a8767 0x17ee0f680f6887b) (w 0x36422545fd83de 0x5e4133834c8bff 0x4e609c80f68c03 0x117a142c2850571)))))) (q (q (q (q (q (w 0x10d215cc475098a 0x111221ac0d301ba 0xae424246038566 0x11d404d84848573) (w 0xaee10082ba8c0b 0x150a303c3370915 0x68c2fc460983da 0x125e02284968bf3)) (q (w 0xd3a2ecc1990bb1 0x33c033434f85d2 0x33e155847080cf 0x11c6246832f0915) (w 0x552305c33508f9 0xaac240431d863a 0x183e04881d08c1b 0x122a308c33108f1))) (q (q (w 0x61429a460b8c16 0x18560c485348c27 0xeb61c882f50759 0x160a278c07709e1) (w 0x1dc084461781c6 0x14142a54109830a 0x32c0d9809d0b86 0x152e03c80310aca)) (q (w 0x6c2072c02b01c9 0x6140ee4565809a 0x99416685568c33 0x1202164c2cb0592) (w 0x186e15482ab0542 0x4b430ec18503c1 0x8a425d83e48c3f 0x34c22343e584ae)))) (q (q (q (w 0x34c22b444781b2 0x12ee069845a88af 0xf0a275c37d09d5 0x46a1d6c541075a) (w 0xb041b580070032 0xfb424d84c7092a 0xfe40f381e5072a 0xb8c2c583ff07ee)) (q (w 0xbea08dc1c10136 0x8140ea82c3068e 0x95c12c81230452 0x7dc0ad814502aa) (w 0xf2c1be83ed080a 0x941b5841f082e 0xdd4013826285f7 0xc341e883d907c2))) (q (q (w 0x131c24a800705f6 0xb3c16881c10136 0x82410140278236 0x98e2848209856e) (w 0x72217dc07309e5 0x13c07f819b0102 0x9e430a84190362 0x15c2040c0770312)) (q (w 0x17b4230430d81c2 0xdd6197845c868f 0x11c21e1c60708c1 0x8da1e8c3c30c3e) (w 0x94262838f09ea 0x81422f809b07ca 0x941f2423784ce 0x117c15c809b07c3))))) (q (q (q (q (w 0x8dc2be83eb072a 0xaac19a847d05f6 0x120413383c308ea 0x1016247848b07a2) (w 0xda417981b3057d 0x6400042bf86ca 0x156c08d8495000e 0x11f417d845f0572)) (q (w 0xe5414881a3066a 0xb8c1fb83ed07fe 0x98a000c4750916 0x9c01284450966) (w 0x171c1b540078572 0x11140e881c103ce 0x8b41618263068a 0x6fc1b540198452))) (q (q (w 0x9e1ad85c706ee 0x9c0f3816303e9 0xbc218826107b2 0xf1415f801904ae) (w 0xeec27a840d0936 0x1c1c78391071a 0x11f417d845f0136 0xb3c168848b066a)) (q (w 0x1dc23a84710002 0xf441e18405091e 0x5ac19583408003 0x70c2d680f68033) (w 0x3fc17684710c06 0x186c02685650a6a 0xf0c20280770002 0xd4c02a84cc8003)))) (q (q (q (w 0x99403584b1009e 0x62408d84d9088a 0x7041d640278136 0x58e1ed84c480ab) (w 0xf9419280250452 0x3dc132832b0252 0x14c0e181c5009e 0x154222806b0962)) (q (w 0x117c04d80270b86 0xcd4238847d05f6 0xf4423a81890902 0xaac24583c30002) (w 0xf0c00080810902 0x5bc07f81508003 0x60008484804f 0xcdc19c812f08f1))) (q (q (w 0xf441a3846105da 0x13c424040538002 0x156202ac2a90556 0x11c2b241bf809a) (w 0x95c1658327029e 0x122c19a847d0462 0x402982ed08e2 0x14c13d82c680a7)) (q (w 0x8c40c7422d8002 0xcdc19c85ed08f2 0x63e000805308c2 0xfd41a9828f0999) (w 0x94423c42918312 0xa5c23b425185ea 0x16c05f82510102 0x133411881ad08be)))))))) (q (q (q (q (q (q (q (w 0xd5c14782eb06ca 0x624148835306aa 0xfe41ca83e30936 0xb3417183ff07ee) (w 0x402a80010596 0x94630884868103 0x8b40c7827b0101 0x186a000c00100a6)) (q (w 0x552029c0430096 0xc8c19382a704a6 0x4b42cc80430096 0x7423f40818212) (w 0xcdc19c84830912 0x8a41608484831f 0x63c230812d064e 0x170c17183f707da))) (q (q (w 0xbb418c808f0142 0xbb423880810c1a 0x20600080ab0002 0x170c26c8267091d) (w 0x9425a83ea831f 0x11f411b83e50526 0x123c22f833504ce 0x11d40c7809d0916)) (q (w 0x2042428481011e 0x79c2e3418f8002 0x10241b4836b05a2 0x111424d83c50236) (w 0x1c0e18391071a 0x117c0d980ff01ee 0x16b42a581ad0362 0x123c23a833708c2)))) (q (q (q (w 0x12423882ed0916 0x10c0c78213048a 0x121400080810096 0x74a003c00100a6) (w 0xb3409182e3094a 0x11f411884ab064e 0x122c23a83350a0a 0xbb4047804b0146)) (q (w 0x11c4040800700aa 0xcd423d40078002 0x116a029c251065e 0x10c201405586ea) (w 0xbac00380010092 0x12402583548103 0x3dc18b80188237 0x67426680ff03fe))) (q (q (w 0x12c0d681b106a6 0x41e180490086 0x10a2000c0070102 0x160a003c0df01ba) (w 0xcdc25d4019819a 0x423080190103 0xcd4016844a831f 0x36406f844d0856)) (q (w 0x334021809d0192 0x118206fc18f0002 0x20600080df0102 0x98c18e82230681) (w 0x140401784b304b2 0x5c421a80d300aa 0x400c8081085a 0x32401583b28033))))) (q (q (q (q (w 0x1560668043013a 0x7a06fc02f0bcd 0x34c07b8501005e 0x6c40d680ff0386) (w 0x10b422380490086 0x33400c8055086a 0x1492000c0810002 0x17e41d0401984ee)) (q (w 0x20606b842880ab 0x35e06a80db0855 0x10ca06dc0750ab9 0x1172040c0d70102) (w 0x37422140d781a6 0x63e198848c81ff 0x3ec0d4419d88fa 0x5c40ab41b98372))) (q (q (w 0x84e27080ba83a7 0x77c0ee81810b65 0x88e05085808303 0xe7a116c33908c1) (w 0x2f211bc1f303c6 0xb041f983950496 0x1dc0d84247848e 0x6cc0bb851084a3)) (q (w 0x98e08285a50362 0x114a148c15508c1 0xa6202ac05f00aa 0x4a4177405f89c6) (w 0x4a60b481510b2e 0xd0214cc0910179 0xa041e742bf8636 0xbce13b854c8503)))) (q (q (q (w 0x40c18a81c50241 0x70e0e180f68243 0xc0a0e2c1050611 0x17c0604317867e) (w 0xc760b784608183 0x8da0b1c09b02c5 0xc8e2308237825a 0x542192c4990179)) (q (w 0x1464175432b8216 0xcd60898400865f 0x11942f583630695 0xf9c1f983b700ca) (w 0xcfe13383f1081e 0xe4a1a3c04504fd 0x7ca1a5c25f04c2 0x9fc23043638926))) (q (q (w 0xdd60b7859c86cb 0xe8614b83df0bd5 0x45425b43ad80c2 0x32a08ac12d02aa) (w 0x17c1fe4155892e 0x5ac07b405f80ca 0x5f401381510787 0x114414c845e82fb)) (q (w 0x143c07b429988ea 0x4142cb4117822e 0xab4030829687a3 0x135402180c8855b) (w 0x40c2b443d98062 0xf7e199846087b7 0xf9615484190c19 0x16ac0d9835707b9)))))) (q (q (q (q (q (w 0x12c0d685c3088e 0x10c05580a1014a 0x10d424e43f1830e 0x159c03584670366) (w 0x61c08284e905f6 0x12e217dc56b03c6 0x61c17d813105d2 0x9e403b82a6830f)) (q (w 0xfc40c342fb841e 0x61e23e800107ca 0x14721f2c2ab05c5 0x27430b43f184ca) (w 0x4860ba812087eb 0xcb20bac0310429 0x47c18341418282 0xc1e15583dc842b))) (q (q (w 0xf92196c1b708a5 0x100e0f9840189ae 0x17c2202c4db0995 0x174234440982b6) (w 0xf04236440d887e 0x1284230440f888a 0x42e08581568833 0xf0a214c50508e9)) (q (w 0x5dc27443c382de 0x7540bc848e8857 0xa8402182c6887f 0x864056444384ea) (w 0x5a40b680f6815b 0x75c2e0808482d3 0x140a01fc045007e 0x5a42e64085805e)))) (q (q (q (w 0xfc050827f010a 0xfe0668447001e 0xfc01d85e30109 0x10d40668169001e) (w 0x17f42a1400f81e6 0x3da01dc00f088e 0x3c2fe803b094e 0x66c043400f888e)) (q (w 0x8542b3403b811a 0x92414b403f8206 0xb8a042c39107ce 0xfdc0fa81f3015a) (w 0xe3c1c6838b078a 0x10c274408783d2 0xba408d408d8312 0x9ac15a82a0815b))) (q (q (w 0xa242c6855282d3 0x364219416d84d6 0x75e10e82808337 0x65a0fac06901c9) (w 0x62c13f419784de 0x16442e88202842b 0x9ae0e984608433 0x6bc0d8811f0bc1)) (q (w 0x6be055861c823f 0x14ba0d8c3db05d9 0x163a137c0470086 0x65a14bc27f0b42) (w 0x170a0cbc11b04f6 0x13e215ac2cd058a 0x84121438b805a 0xc427c40218472))))) (q (q (q (q (w 0x90e0dd81a88473 0x2fa092c5b10249 0x5ca042c0850496 0x64c2744173836e) (w 0x10ce082856887b7 0xbf60ab82fd04b1 0x17a40ed813f0b7d 0xd4a09fc10502a2)) (q (w 0x2742b741db8a62 0x12f421b83390876 0xb3c1688392886f 0x10d421b819a8727) (w 0x123a003c0cd000e 0x864221419b8b46 0xd561aa848e886f 0x123a146c28d0a25))) (q (q (w 0x172c247443b8aee 0xa2428985808887 0xd460c5811b06a2 0xd7e211835f069d) (w 0x123a229c16b0b75 0x60c247427584ea 0xd4e1a9848e8307 0x123a174c2e9091d)) (q (w 0xd0c177418b8316 0x9ce139848e85df 0x123a13dc27b091d 0x624247427984f2) (w 0x116e25f848e8313 0xbb222ec533091d 0x14f424742ed8686 0x108e211848e88cb)))) (q (q (q (w 0x123a210c421091d 0xa242474477893e 0x11e62a8848e8513 0x123a1d2c3a5091d) (w 0x1744247447b8b02 0x120e2da848e88ff 0x123a243c5d7091d 0x159c24744898bca)) (q (w 0x119e233848e8927 0x123a217c42f091d 0xd3c24744998b52 0x46e08d848e869f) (w 0x123a111c223091d 0x604247449d895e 0x36e06d848e8303 0x123a094c3430251))) (q (q (w 0x15ac247449f89ee 0x61e0c3848e8943 0x123a17dc2fb091d 0xd0c21f403f807e) (w 0x2b6056848e887f 0x6c210cc219091d 0x85424741b18686 0x5b60b6848e842b)) (q (w 0x123a0b4c169091d 0x65c247408d811a 0xd0e2ee848e832f 0x123a0edc1db091d) (w 0xd442474437886e 0xd7e1af848e86a3 0x2cc29f828b05bd 0xf0c0a8428b8032))))))) (q (q (q (q (q (q (w 0xa2c2cc82a70a8a 0x1341cf830109e6 0x1d405281bd03c2 0x1394029428b891a) (w 0x1d4279817f01ee 0x4b41778127014a 0x1fc074448f8516 0x13e02780b10542)) (q (w 0xac180848f03ba 0x1fe05280750196 0xcec2fe82db0041 0x105418184e50406) (w 0x9b402681dd00a6 0x14dc0a782ef00fe 0x13cc1458127025a 0x29403a80cb0056))) (q (q (w 0x11ec13c804e8043 0xac18080210316 0x8605280750196 0x294279833108f9) (w 0x167a010c0750042 0x1142027c0a704ee 0x3342e4407f81aa 0x56c27583fe8163)) (q (w 0x17aa06ac4ef05c6 0x2da136c3c5075e 0x7f415d405780ae 0x6660cc81c6816f) (w 0x95c17e82410681 0x49c19541c7805e 0x3f40d2424181e2 0x1fc00340fd834e)))) (q (q (q (w 0x95e06c844c80ff 0x1802145c33908f9 0x59a15dc5150836 0x53c0aa416784ce) (w 0x3da16dc0a5073e 0x6dc0f942fd82de 0xc418b81568603 0x2940de432b85de)) (q (w 0x105603984328677 0x78c1d783c50601 0x3e423681550352 0x3342db85f70656) (w 0x32c1a3805b07b2 0x55620a8031014a 0x4b4195c2ef0b2d 0x2940de83c2868f))) (q (q (w 0xd1e0aa834702a2 0x4040a7833b01ed 0x9fc0ce433b868e 0x6560aa80a5032a) (w 0x3dc08082fd02ad 0xb6c25b4195832a 0x9fc0aa819c84ff 0x556230833b032a)) (q (w 0xdaa0cac4010601 0x64c241427f8c1a 0x90e03082428327 0x8ec03d81d700f9) (w 0x8ee2af835283af 0x8620e6c1cd06c1 0x10da10cc2e9072e 0x12a42448203051e))))) (q (q (q (q (w 0xb52147c2e90842 0x9d411884ab0a46 0x2b413d852e85b7 0xcee1ab846685fb) (w 0x13cc0238045093d 0x10060b78156868f 0x183a063c0e3018d 0x8ac0fc441583d2)) (q (w 0x2ec047852e8843 0xb1a219c05b008e 0xb54117c22f04d2 0x102405f426983f2) (w 0x10261e5839503ee 0x2f2215c05b0855 0x100221bc0290132 0x17ec0c041018202))) (q (q (w 0xda41ad83348803 0x6f407b435b86d6 0x45609681150b8a 0x882096c23108b9) (w 0x1042110c2d9050e 0x15ca143c2d1059e 0xbca112c207044a 0xfd401a407780ee)) (q (w 0x108a01ac073013a 0x5b6174827902da 0x141a16cc56d056d 0x30a179c0bf0706) (w 0x5bc2c440c381c6 0x23c08a40f181e2 0x5be1fe8555004a 0xe0e0d384e70175)))) (q (q (q (w 0xe7a208c5a70849 0x110a212c1ef0256 0x124021819b065e 0x414129851a8337) (w 0x9b41ea432f838a 0xd0e082834284db 0xff202bc5d900ad 0xa1a221c3010922)) (q (w 0xfdc1b482e3031a 0xe441c682170936 0x85e2aa84df07d2 0xb8c0c6821b050d) (w 0x126c1fb836906d6 0x2ec1c18391071a 0x11761e281f2889b 0xd4c1db8177034d))) (q (q (w 0x452241c35707fe 0xcb42014489814a 0x100e13a82c6865b 0x117a1e7c517079d) (w 0x146c230448f81a6 0xda41a281a6893f 0x28430c44a5836e 0x79c0f5847508a2)) (q (w 0xbc0e941eb83c6 0x6c0e844a7820a 0x5c16b401b839e 0xc1688280802f) (w 0x1f403d82e3043a 0x541da838707f6 0x3442c281a70706 0x2640eb401580ba)))))) (q (q (q (q (q (w 0x2ec26782e30006 0xe1c1bd83fb00fa 0x1362001c05d01a2 0x5ec04c82d1068a) (w 0xe041d5836d03f6 0x14141805106fe 0x34403e807b043e 0xf3c09d4005831a)) (q (w 0x26400482d10436 0xffc05d84cf05c6 0x141c28389071a 0xf041b581a9031a) (w 0x54001841d076a 0xe15980d100ba 0xecc21680cd0221 0x112a002c0dd000e))) (q (q (w 0x7d42308339084e 0x36400380cd00d2 0x322004c00501ba 0x37400380cd00d2) (w 0x260048005005a 0x115200ac0690185 0x15cc0ce405181a6 0xebc20b836b0616)) (q (w 0x1d4027406985de 0x6ec02e8382809f 0x30e1ed85a48133 0x346265851f03a9) (w 0xc0204cc1790131 0xe4a09dc52b09a2 0xdec21b825b0be6 0x132c2f781d482f7)))) (q (q (q (w 0x14ba0c6c3b5077e 0x4e2051c2770146 0x4e60ab8159023a 0xb40abc3390bfd) (w 0x1c41d980e508c2 0x1c406680c900fe 0x1182038c0b100fe 0x1c424740b181be)) (q (w 0x3260b8846080e3 0x113a06fc0e30b91 0x35c07f80d90222 0xf6423040d9819a) (w 0x96410283a081c7 0x1d415040e585c2 0x120c18340ff84ee 0xedc0d341a985c6))) (q (q (w 0x7460b58460834f 0x1182093c12708c1 0x9241d641d78b8a 0xbd417c82ae83f7) (w 0x64410e82868437 0x1ec03e82e30a76 0xf8c1c483f7082e 0x1ee03082ad07d6)) (q (w 0x60208ac11508c1 0xa520c8c40103de 0x126c1bc83e7094a 0x9261e88460843f) (w 0x11ba140c5cf08c1 0xa0e03280cf010a 0x5be0b78491046d 0xc2c1b584a30a29))))) (q (q (q (q (w 0x5ae0b58240846f 0xfda09cc1390b49 0x85a0d4c1a907e2 0x6242744217836e) (w 0xa56032846c8483 0x4e2156c37101f9 0x84209cc1050186 0x4140e2856102da)) (q (w 0x94430642d785d2 0x7540f3817706b6 0x6cc09181f303ee 0x96c0b8853902a2) (w 0xeec24d83c504ba 0x12541c78391071a 0x11d404d810505e2 0x4f212ec33908c2))) (q (q (w 0xcc0868325006e 0x79407b80250366 0x30c09c85a503ce 0x114c12e805b04c6) (w 0x26c08282450172 0x123419c846108ea 0x43c156425d8662 0xf241da81f70a2a)) (q (w 0xe0c0f381e502f6 0x11b40bc81b70276 0x11d404d8339048e 0x70a0bdc2f104ba) (w 0x41409085390252 0x93c12680c08243 0x2bc032833f0586 0x144133809b0242)))) (q (q (q (w 0x1c4240842d086a 0x118412280b902f6 0xb5c0ce40518672 0xa0c24040c188c2) (w 0xcc4239846302da 0x91419c80510182 0x111402e844c8243 0x5b430641298c06)) (q (w 0x5b4240417b889a 0x6dc04d817b00ca 0x304090846d031e 0x306122833900a2) (w 0x165407b80470075 0x11fc18980110846 0x4617485ad03fe 0x64c14280470111))) (q (q (w 0xc5407b835f00b2 0xba42d68011090e 0x1c4066843501ae 0x144060842d088e) (w 0x118419882450172 0x15fa008c4850672 0x58c1c8822907ce 0xaac1f08267098a)) (q (w 0xea201dc2670136 0x8a4012816304ca 0x14610784ad04b2 0x14401dc03b0901) (w 0x146008847d08ea 0x26402cc2d90889 0x1c6103820f08da 0x3e40db80690995))))))))) (q (q (q (q (q (q (q (q (w 0x11b41778179061e 0xec10380710552 0x11f402884750136 0x4423e403b8022) (w 0x82c18984768023 0xe5c0c482890406 0xbec008405185d2 0x16c12040698076)) (q (w 0xc42038c1050812 0x984143839b01da 0xdac17182cf05a2 0xffc20f860d06d2) (w 0x14e40d980710862 0x1232038c2f1094e 0x1a4038808987be 0x1a601d801100a2))) (q (q (w 0x58c132806d0a99 0x96405b8229004a 0x83c1038563095a 0xec103821908ea) (w 0x85c23640118022 0x120404d806d8c1a 0xec008847500d2 0x3e411b4011890a)) (q (w 0x81c18785730552 0x1a605c84568077 0x71a008c0d30021 0x7e0178171003e) (w 0x81c067407187be 0x81c24040998552 0x118205bc2a90556 0x41428d40c18272)))) (q (q (q (w 0x1ae03584e8819f 0x3da067c02f019d 0x16c09e80c3021a 0x7cc20481eb03ca) (w 0x14e422981b303ee 0xf2c01b8143020a 0x486145846081db 0x3dc165831f0a9d)) (q (w 0x16c04780c30aca 0x4e60828507064a 0xd6c13f82a909e1 0x58e0f381e5066a) (w 0xee405f842b039d 0x5ee0f983c5071a 0x11f412d81630271 0x940d9812302f6))) (q (q (w 0x74c20f853902a2 0x414076817108a6 0x166c23a801105e2 0x106c07e40ed8242) (w 0x7e2090c3a30692 0x54c21f4139845e 0xb5409c808f064a 0x16c24084510822)) (q (w 0x17ac1b0841501f2 0xf141d783b90996 0x4e60db817903ee 0x16c152820d04d1) (w 0x9fc154824b0a92 0xebc20b825b06b6 0x4f4089810f0a2a 0xdc17881e703ca))))) (q (q (q (q (w 0x114404781b702f2 0xdcc09041138122 0x73c005810f026a 0xebc1dc84cb0bd6) (w 0x25c0898301078a 0x6dc0bc831905e2 0x10fc0148124812f 0xec41bd83bb017a)) (q (w 0x4f40878515076a 0xe0c0f381e500c6 0xc6409c80970276 0x5e42308171006e) (w 0x11d419c846d036e 0x11f400880ed0b36 0xa416b822c8053 0xa541558084806f))) (q (q (w 0x441478481006e 0x14ba014c47d0052 0x41427485650092 0x12616a8398806f) (w 0x2f401b814908c1 0xb3420380870866 0x12422882c50122 0xa7424082ab08ea)) (q (w 0xa400882310456 0xb241c8808a806f 0xa742408065043e 0x126118809908c6) (w 0x5e40db808f07d1 0x18e214846d03f2 0x18c042c19508d9 0x12414e84810af2)))) (q (q (q (w 0x44118822b006e 0x19410f40378052 0xa401b82fc8093 0x1592014c0d30022) (w 0xa40ce40378536 0x11b40db803a80c7 0x22e16a82c48077 0x2460d985390111)) (q (w 0x941ca808b0531 0xc2c13f851b083e 0x134c082832f0416 0xbbc05c8077038a) (w 0xf9203bc0910112 0xfe4012808b81ca 0x5e403280490b5e 0x1dc0db846c8093))) (q (q (w 0x24601480630022 0x126155804908d9 0x11d401d84810122 0xa4031807705de) (w 0x33c1ef40778022 0x18c038842d01ae 0x35c2168447019a 0x1c603b80290172)) (q (w 0x9ec0c4806b03b5 0xa404485390266 0xf72035c0710022 0x15ec20182cd0676) (w 0x81c13a82a90a9a 0xaac0d483e480ef 0xe94214408980ca 0xb1a048c06506c6)))))) (q (q (q (q (q (w 0x6dc048808f04f6 0x1dc2408089059a 0x1ac031846d036e 0x46069801100e2) (w 0xc941bd815b0319 0x3ec00b4063898a 0xebc1dc84cb03aa 0x26c0db806280d7)) (q (w 0xebc1dc80d080c7 0x1de008860a80e3 0xde403181450995 0xc9c091843f077a) (w 0x43c00b406382f2 0xdf426284cb087e 0x7940bc8395076e 0x18a00bc13b03ce))) (q (q (w 0x5c1f9855b0452 0xf12031c4610632 0x6dc19281f700d6 0x10c4017810a80d7) (w 0xf4c077810d02ca 0xb3c1eb836b0562 0x5c031841f05a2 0x7940f3806b02b6)) (q (w 0x11b40bc81b70276 0x181419b84610002 0x4417684850916 0x5e23a80770632) (w 0x14bc214808f0275 0x12424082770146 0x5c000846d036e 0x11c403b801108ea)))) (q (q (q (w 0x13ec10140178022 0xddc2098038805f 0xbe0b4802e8073 0xba024c57907c9) (w 0xae405d802500b6 0xe2017c6050172 0x126c10981b905ee 0x186c296403986f2)) (q (w 0xe402d827906a6 0x7dc0ad818d02ee 0xe341bd849b078a 0xcdc23081b70722) (w 0xe60f381e50916 0xae401780250965 0xe422e402f8172 0x6dc302802f071a))) (q (q (w 0x182c238800108da 0xe60368480805f 0x12143028129005e 0x11d4000846d036e) (w 0x2f2017c011002e 0xb340cd8025010e 0x4b424e8451011e 0x1552031c23105b6)) (q (w 0x11b40db8301039a 0xf2c1ca83b70002 0x18c240804907fe 0x44017860b08e2) (w 0x460698475002e 0x5e023804506a9 0x1102017c3df01b1 0x7ea031c2a9040e))))) (q (q (q (q (w 0xbdc28a406b8376 0x111424581bb06d6 0xfe424d83ff076e 0x11140b3848480db) (w 0x1114035847c80ef 0x18e03185d280d7 0x1182043c15108c1 0x414230408982b2)) (q (w 0xae01584608123 0x118204bc14f08c1 0x53423040318062 0x26e29384608133) (w 0x1182051c52908c1 0x50c08340b989fa 0x33e0a18320817b 0x1182068c59908c1))) (q (q (w 0x13cc23040d38b5a 0x39627f846081af 0x1182076c17508c1 0x16fc23040ef86de) (w 0x416272846081f7 0x4ba083c1430211 0x9c23041098286 0x42e30f8460804f)) (q (w 0x4c2086c18108c1 0x178c230410f8286 0x4862c784608227 0x1182091c37508c1) (w 0x5f423041258bd2 0x3e00784608253 0x1182096c3c308c1 0x7d4230412f8912)))) (q (q (q (w 0x4ce10a84608263 0x1182046c08d08c1 0x4fc2304135852e 0x4f622984608273) (w 0x118206ac0d508c1 0x5ac230413f8472 0x5360e38460828b 0x1182010c02108c1)) (q (w 0x404230414f868e 0x5460c884608203 0x118201ac1430069 0xd0c23040f181e2) (w 0x31e063846082a7 0x1182061c0c308c1 0x177c230415982de 0xbe0a1802e82b7))) (q (q (w 0x118200fc01f08c1 0x1804174407180e2 0x4422f414385ca 0x38607080e282c7) (w 0x38e02d808f01ad 0x1c09881110765 0x596066811181ba 0x822024c3fb0091)) (q (w 0x97c1eb416782d2 0x180c218835906d6 0x105c07080df081e 0x1c421481e703ca) (w 0x1d406b808f0276 0x5e401881b70346 0x38c09d407188ea 0x6dc228850504da))))))) (q (q (q (q (q (q (w 0x1b4030808a81c7 0x183407180e1088a 0xc40db80710902 0x352036c48b08ea) (w 0x36c28285c30552 0x35c047809d014e 0x170a038c03100ea 0xf540ca83c90092)) (q (w 0x1260db84510a0a 0x56c242821b00f5 0x183402480e1088a 0x122c03680710902) (w 0x181c0b181b708ea 0xb400a406d8c16 0x1419b85f504ae 0x1b40b280dd000e))) (q (q (w 0x274063400582c6 0x560b38444800f 0xfac0da8061034d 0x117a036c077088a) (w 0xcf2038c0050052 0xe8c1d380fd01d6 0x4fc2cd407b86e6 0x56c036408b81be)) (q (w 0x5e4155813700d6 0x1ea035c08b0902 0x14542f5801b0016 0xc041e283af0772) (w 0xc640db806b0852 0x11d40bc800505e2 0x4c403f400b80e2 0x594005401b8766)))) (q (q (q (w 0x3e4182400b80e2 0x132c1498143087a 0xebc1f1840b0936 0xaea035c3c5078e) (w 0x5741ce82e7028e 0x1ac18081f703ca 0x5e4178831904ce 0x27c210406b836e)) (q (w 0x1d41f7406d8462 0xd741e2840b069a 0x1ec260843080f7 0x68c107803b05ca) (w 0x1b4242403b82f2 0x1204306804900d6 0x1c4002828b0076 0x117a005c4750016))) (q (q (w 0xa4005803b8012 0x8cc217400b800a 0x165c02380cb012e 0x65c07b814f06be) (w 0x34c082816d015a 0x82c05e404985d2 0x9cc1a7406b8406 0xaac0db836906ae)) (q (w 0x2c002816d0902 0x7dc0a381a480db 0x1b420f83cb076e 0x124174828902ee) (w 0x14005802908be 0xe5c035406d836e 0xce4174806d08fa 0xa422f81a30092))))) (q (q (q (q (w 0xea005c0050016 0x16002800b0052 0x164a005c031093d 0x79c19a40298062) (w 0x1ae00284708077 0x140a036c3330919 0x3342168447003e 0xa42e14071805e)) (q (w 0x67409b8429032a 0x87401d4029800a 0xf1403e830102be 0x13741da83af070e) (w 0x1840db8243055e 0xec07c800a8077 0x4fc2408029088a 0x140ce845f016e))) (q (q (w 0x11d4008806b05e2 0x1c2005c00500da 0x2c066802f0222 0x1600880050346) (w 0x1cc060400b88da 0x400540118062 0x2c00881628053 0xbfc2b240118052)) (q (w 0x1cc05382dd0a5e 0x58c01480110212 0x7240118056805f 0x20c11080e901ea) (w 0x12c08180c50ada 0x15341c58565037e 0xa4107820700f2 0x32011c02f02c6)))) (q (q (q (w 0xd2c1e283cd07c6 0x5840e081f704c2 0xfd41868431088a 0x99c16785c3013a) (w 0x441228485003a 0xbc0b1831905e2 0xa405b80230902 0x144014400d8016)) (q (w 0x42006c00b001a 0x161a006c00d00da 0x3341d9807f00de 0x1405780cd0bb6) (w 0x8f2006c163001a 0x11b2008c00d000a 0x58c015826b0122 0xc7c0134023800a))) (q (q (w 0x159412480f70596 0x1cc02780a70186 0x2440b1800d027a 0xee04181c8805f) (w 0x3bc06185bd01fe 0xbbc2a7824900f2 0x8c0088091005e 0x8e0148163001a)) (q (w 0x7a4169809501a9 0x11a421c84490566 0x1c135809108c6 0x58c002802b0262) (w 0xc5415f854e800f 0x30c07b812d004e 0x2440b1813d00e6 0x30c01d85bc804f)))))) (q (q (q (q (q (w 0x1e407780370542 0xbbc2a783090492 0x1c0088091004e 0xa40b1800d0046) (w 0x1c006828a800f 0x142ed80ae800f 0x58a008c0cd02c6 0x4600380110036)) (q (w 0x440b1800d0069 0x160028007015e 0x1c008800d02ad 0x2c0148153000a) (w 0x16006828b02c6 0x8c423c40078396 0x8c414082ed000a 0x13411a400b800a))) (q (q (w 0x12006c00503c2 0x7b4002401182fe 0x8e09580048037 0x12013c4590009) (w 0x2ac00240298316 0xd60548004805f 0x1201bc0a50009 0x77c002403b8142)) (q (w 0x1460ee8004809f 0x1202bc1e10009 0x6140024061824e 0x1be0f7800480d7) (w 0x12038c1d90009 0x1194002407989da 0x1f62a3800480f7 0x1203fc5250009)))) (q (q (q (w 0xe7c00240838876 0x2562b480048117 0x1204ec0d10009 0x143c002409f83ae) (w 0x29624b80048143 0x12053c4930009 0x3ec00240a98b72 0x2be30480048157)) (q (w 0x1205bc4990009 0x41c00240bd8832 0x30e30980048183 0x12063c10b0009) (w 0x88c00240cb8c32 0x356086800481a3 0x1206dc10f0009 0x48400240dd8226))) (q (q (w 0x3861b2800481bf 0x12071c4a10009 0x61c00240198032 0x3be094800481d7) (w 0x1207ac1170009 0xfc002400f801e 0x3ee1918004807f 0x1207ec12f0009)) (q (w 0x6c400240ff823e 0x4260998004820f 0x12085c1af0009 0xd44002410d826a) (w 0x44609c8004821f 0x12089c1bd0009 0x11ec0024117828a 0x860108004823f))))) (q (q (q (q (w 0x12090c1550009 0x1484002412782a2 0x45608a80048253 0x12095c4250009) (w 0x1c001412f88b6 0x160ac80048007 0x44c04f80a301ed 0x27e0138470800f)) (q (w 0xf2051c02f00ad 0x4640f880b50166 0x4b407b807f010e 0x37c0898033009a) (w 0x45c051802f022a 0x2e238800b013e 0x2a01ec0c90299 0x9408a400b8002))) (q (q (w 0x1fe05d80bf011e 0x23c15182530229 0x8a415e82c104ca 0x94c026829e813f) (w 0x170c01d811501c2 0x17422282b7013e 0xe341f6807f00b6 0x3ec00283c50902)) (q (w 0x11b40138329036e 0x9c1768327090a 0x16c0b3840c813f 0xf14240838d00fe) (w 0x11a40db80fb000a 0x52002c0270652 0xe3403f805b00ba 0xe40db80fb078a)))) (q (q (q (w 0x14041808f0652 0x11b40058027013e 0x2c4216400588be 0x272002c027000a) (w 0x14305400b85da 0x5605780f6800b 0x16000800508e1 0x130c06280b30219)) (q (w 0x38406f804d008a 0xbb4238803501a6 0xc407e4039800a 0x84076400b8016) (w 0xe4005805300b7 0x5c06b400b800a 0x2c01a810905d6 0xd40848053000a))) (q (q (w 0x42200bc0050016 0x2e0058005006e 0x14c002801700b6 0x9ec11d40058016) (w 0x9ec11a400b816e 0x4a411f8018802f 0xcb200cc207044a 0x941298443056a)) (q (w 0x24a01ac3670612 0x3e422f8301036e 0x41407b80af006a 0x78c030802705de) (w 0x1404c8316806b 0x120401a846c8073 0x9c17780190072 0x25c12c4035800a)))))))) (q (q (q (q (q (q (w 0x21201cc20f061e 0x3dc05780538b86 0x12040f18061020a 0xd401382ef0072) (w 0x3dc008800500a2 0xbbc0308005020a 0x46013819d004e 0x4422381050029)) (q (w 0x14013806105de 0x56221832c8023 0x111c2ea846d0902 0x4f406982ff054e) (w 0x1140f180f70256 0x37c0898025009a 0x14091811501c2 0x14c24040358022))) (q (q (w 0x16e008805680a7 0x1204166801508d9 0x1340128019058e 0x34027800703c6) (w 0x15340ce400785de 0x3dc022806f00a6 0x13c08981e3009a 0x1402d80070246)) (q (w 0x1a2003c0350022 0x10b4007801f0662 0x3606680d9088e 0xd4a003c035000e) (w 0x3e13c8207051a 0x89c02a80630aad 0x39c1a9846704ca 0x49c0d0819f0b86)))) (q (q (q (w 0x120403080f70332 0x99402f846c8023 0x3c4100851306a6 0xc5405c8025040a) (w 0xf417880110202 0x3c2408061004e 0x47c014845f0016 0x5c005c005000e)) (q (w 0xd4a007c007004e 0xd02008c1a104f2 0x144c10080158282 0xc5418e827906a6) (w 0x184002801101ee 0x46013800700a2 0x5e2e1819508d5 0x2e410881fd0029))) (q (q (w 0x6c07b8315063a 0x3c0088481002e 0x9c002805103c6 0xa4006800b00c2) (w 0xc02005c007004e 0x2c041400d880a 0x2e0178007800e 0x1941c882ab043d)) (q (w 0x117c240846d0aaa 0x1c04780050072 0x672007c02705de 0x111a007c00f004e) (w 0x1c00780118076 0xe341fb83e4801f 0x1204236845f0aaa 0x344017857b0b86))))) (q (q (q (q (w 0x3c0038071011e 0x5e013819d000a 0x3c00b80d1088d 0xa9a007c00700e2) (w 0x1200bc0430096 0x78c02940198af6 0x7e01d80dd0037 0x66003802f0032)) (q (w 0x22404380c90065 0x7c04e80170a8a 0x1c00780190016 0xbc00d808a8017) (w 0x14007857b0076 0x2c0ce8017800e 0x12005c0070022 0x110c2364019815a))) (q (q (w 0xbfc15385030902 0x46c021804b03c6 0x21c148808b004a 0x3c00580050032) (w 0xd4a00bc017000e 0x3dc0c1807d0096 0x14091801703a2 0x44003800f0016)) (q (w 0x144c2334007800e 0x3dc01f821103fe 0x29c03d80e30142 0x94403080eb048a) (w 0x292005c0910312 0xc0c07b80ff04fa 0x9c03082ef0a9e 0x3e00280070122)))) (q (q (q (w 0x3bc0e880ab0249 0x1c048800f010e 0x234005400f800a 0x1c00781890222) (w 0x26c0274007800a 0x11c06b400b8062 0x4601b8006801f 0x3200bc02b0179)) (q (w 0x38423681e302ee 0x74404380f90116 0x674010812100c2 0x8409080610016) (w 0x13c03780808017 0x5c00580cd00f2 0x1409080610022 0x4ba005c0070042))) (q (q (w 0xc410881fd002a 0x40418a831d0172 0x124010806101ee 0x3600380050016) (w 0x1c00680370105 0x3c0ce400d8016 0x3540c181a106a6 0x2c024800d01e6)) (q (w 0x1c01b8007000a 0x31c018832a8017 0x484030801101ca 0x2c04880070042) (w 0x1c0058153000a 0x1e3038005800a 0x13e4005c28b0009 0xa006c025000e)))))) (q (q (q (q (w 0x12140da805d00ce 0x83c10382a900b2 0xe003800b053a 0xe44032860d043d) (w 0xe001848107fa 0x52400681730901 0xe00280030296 0x5ca006c1b705e5)) (q (w 0x194006814b0292 0x1417780cf0902 0x117c003800b0006 0x1ac06d400388da) (w 0x304002400d800a 0x15ec05081c8801f 0xadc03584c90186 0xc10782070ada))) (q (q (w 0x1234001800f0016 0x6b2007c0050666 0xbc137809501ea 0x46035810b0046) (w 0x6ac18d811d0681 0x3dc08183150a9e 0x32c057805700de 0x183400e85c30076)) (q (w 0x440358481090a 0x141998337048a 0x40058003001e 0x14199848d0006) (w 0x15c18f82548007 0xe2478002801f 0x15d407980a10025 0x3a416f81f103fa)))) (q (q (q (w 0x104062850b0166 0x2a4016827704e2 0x14bc13782310732 0x1cc00140118a32) (w 0x1534026800e8027 0x122c00280cf041e 0x1419b800300ea 0x33c2f6400f8016)) (q (w 0x2c002800f05de 0x183400e8484801f 0x11b200ac4810b86 0x14341e283e300ee) (w 0x15bc09b85f70862 0xccc19c8337002a 0x2c00280030902 0x3c00580030022))) (q (w 0x2e0028333091a 0x3dc083854f0001 0x32c02b85d90046 0x34005801300d6) (w 0xdc00140018016 0x600180090002 0x1b400082e9021d 0x7000a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2538537 : (runProg 5 (evenMask 217) (s2538537,get4 s2538537 0) p2538537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h62 h67 h69 h73 h95 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u32 := (R (R (R Z4078 u62 62) u96 96) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u60 := (R (R (R Z4167 u62 62) u124 124) u126 126)
  have good : Claims4 f s2538537 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u98 Z1739 98),Z3765,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z607,(R u34 Z2135 34),(R (R Z4123 u62 62) u126 126),Z607⟩,⟨Z950,(R (R Z2641 u119 119) u123 123),Z950,Z950⟩,⟨Z1268,Z3417,Z1268,Z1268⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u98 Z1827 98),Z3866,(R (R Z294 u66 66) u69 69)⟩,⟨(R u73 Z650 73),(R (R Z2219 u111 111) u123 123),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨Z1021,(R (R Z2747 u119 119) u125 125),Z1021,Z1021⟩,⟨(R u82 Z1332 82),Z3498,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u98 Z1937 98),Z3934,(R u73 (R u65 Z441 65) 73)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2300 u47 47) u61 61),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1120 82),(R u120 (R (R Z2908 u104 104) u119 119) 120),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3596,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩,⟨⟨Z522,(R u48 (R u40 Z2029 40) 48),(R (R Z4033 u62 62) u126 126),Z522⟩,⟨Z804,(R u48 (R u40 Z2446 40) 48),Z804,Z804⟩,⟨(R u32 Z1190 32),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3691,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1777,Z3823,(R u1 Z100 1)⟩,⟨Z614,(R u98 Z2151 98),Z4155,Z614⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2646 u119 119) u123 123),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u73 Z1277 73),Z3439,(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩,⟨⟨Z315,Z1852,Z3895,Z315⟩,⟨Z660,Z2223,Z660,Z660⟩,⟨Z1053,(R u120 Z2782 120),Z1053,Z1053⟩,⟨(R (R Z1366 u31 31) u59 59),Z3546,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u55 (R u40 Z1964 40) 55),Z3944,(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2326 u111 111) u125 125),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u55 Z1139 55),(R (R Z2934 u59 59) u61 61),(R u55 Z1139 55),(R u55 Z1139 55)⟩,⟨(R (R Z1446 u96 96) u124 124),Z3618,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R u73 Z539 73),Z2091,Z4040,(R u73 Z539 73)⟩,⟨(R (R Z829 u96 96) u112 112),Z2525,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨Z1211,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z1211,Z1211⟩,⟨(R u32 Z1503 32),Z3722,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1794 u67 67) u97 97),Z3848,Z185⟩,⟨Z621,Z2170,Z621,Z621⟩,⟨(R u18 Z981 18),(R (R Z2670 u50 50) u56 56),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u18 Z1308 18),Z3463,(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨Z346,Z1892,(R (R Z3917 u62 62) u126 126),Z346⟩,⟨Z709,(R u60 (R u48 Z2240 48) 60),Z709,Z709⟩,⟨(R (R Z1072 u69 69) u81 81),(R u63 (R u55 Z2820 55) 63),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3574,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u55 Z1977 55),(R (R Z3960 u62 62) u126 126),(R (R Z484 u2 2) u9 9)⟩,⟨(R u48 Z784 48),(R u48 Z2331 48),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2960 u123 123) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3633,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z545,(R u73 Z2097 73),Z4054,Z545⟩,⟨(R u82 Z906 82),Z2594,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u120 Z1218 120),Z3319,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3737,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u40 (R u34 Z1810 34) 40),Z3860,(R u1 Z207 1)⟩,⟨Z633,(R (R Z2196 u47 47) u59 59),Z633,Z633⟩,⟨(R u82 Z999 82),Z2700,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1325 82),Z3489,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1904 u69 69) u97 97),Z3923,(R Z403 u104 104)⟩,⟨Z724,(R (R Z2270 u112 112) u124 124),Z724,Z724⟩,⟨(R u82 Z1103 82),(R u63 (R u55 Z2826 55) 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 Z1403 60),Z3589,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨Z497,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3970,Z497⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2376 u112 112) u126 126),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u60 Z2968 60),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1481,Z3641,Z1481,Z1481⟩⟩,⟨⟨Z557,(R u73 Z2106 73),Z4108,Z557⟩,⟨Z917,(R u55 Z2613 55),Z917,Z917⟩,⟨Z1248,Z3333,Z1248,Z1248⟩,⟨(R u34 Z1719 34),Z3760,(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3773,(R u1 Z89 1)⟩,⟨Z610,(R u34 Z2137 34),Z4127,Z610⟩,⟨Z952,(R (R Z2642 u119 119) u123 123),Z952,Z952⟩,⟨(R u73 Z1271 73),Z3424,(R u73 Z1271 73),(R u73 Z1271 73)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z1828 98),Z3868,(R (R Z296 u66 66) u69 69)⟩,⟨(R u73 Z651 73),(R Z2220 u123 123),(R u73 Z651 73),(R u73 Z651 73)⟩,⟨Z1023,(R (R Z2748 u119 119) u125 125),Z1023,Z1023⟩,⟨Z1341,Z3505,Z1341,Z1341⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1955 u104 104),Z3935,(R u73 (R u65 Z443 65) 73)⟩,⟨(R Z772 u111 111),(R (R Z2302 u47 47) u61 61),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1129,Z2912,Z1129,Z1129⟩,⟨Z1423,Z3613,Z1423,Z1423⟩⟩,⟨⟨Z529,(R (R u40 Z2034 40) u56 56),Z4034,Z529⟩,⟨Z805,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z805,Z805⟩,⟨(R u32 Z1196 32),(R u60 Z3087 60),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1500,Z3716,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1778,Z3833,(R u1 Z102 1)⟩,⟨Z615,(R u98 Z2154 98),(R (R Z4157 u62 62) u126 126),Z615⟩,⟨(R (R Z967 u67 67) u81 81),Z2647,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u73 Z1280 73),Z3452,(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩,⟨⟨Z334,(R Z1875 u33 33),Z3896,Z334⟩,⟨(R u73 Z663 73),(R u60 (R u48 Z2229 48) 60),(R u73 Z663 73),(R u73 Z663 73)⟩,⟨Z1058,(R u120 Z2783 120),Z1058,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),Z3553,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u55 (R u40 Z1968 40) 55),Z3949,(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2328 u111 111) u125 125),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u55 Z1148 55),(R (R Z2935 u59 59) u61 61),(R u55 Z1148 55),(R u55 Z1148 55)⟩,⟨Z1447,Z3619,Z1447,Z1447⟩⟩,⟨⟨(R u73 Z541 73),Z2093,Z4045,(R u73 Z541 73)⟩,⟨(R u18 Z890 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u120 Z1212 120),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u32 Z1514 32),Z3724,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1795 u67 67) u97 97),Z3849,(R (R Z190 u66 66) u67 67)⟩,⟨Z622,(R (R Z2191 u47 47) u59 59),Z622,Z622⟩,⟨(R u18 Z983 18),(R u120 Z2679 120),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),Z3465,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1900 u69 69) u97 97),Z3918,(R (R Z348 u67 67) u69 69)⟩,⟨Z713,(R u60 (R u48 Z2242 48) 60),Z713,Z713⟩,⟨(R (R Z1074 u69 69) u81 81),(R u63 (R u55 Z2821 55) 63),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1394,Z3575,Z1394,Z1394⟩⟩,⟨⟨(R u73 Z486 73),Z1997,Z3964,(R u73 Z486 73)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2333 48),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1178 u119 119),(R (R Z2961 u123 123) u125 125),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3635,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u73 Z550 73),(R u73 Z2100 73),Z4060,(R u73 Z550 73)⟩,⟨(R u82 Z907 82),(R u55 Z2595 55),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u120 Z1224 120),Z3325,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3741,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u40 (R u34 Z1811 34) 40),Z3861,(R u1 Z211 1)⟩,⟨Z634,Z2211,Z634,Z634⟩,⟨(R u82 Z1000 82),Z2733,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1328 82),Z3491,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R Z404 u104 104),(R u40 (R u34 Z1916 34) 40),Z3928,(R Z404 u104 104)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2275 u112 112) u124 124),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1107 82),(R u128 (R u120 Z2896 120) 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u60 Z1404 60),Z3591,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z512,(R u48 (R u40 Z2016 40) 48),Z3975,Z512⟩,⟨(R u32 Z794 32),(R (R Z2378 u112 112) u126 126),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1182,(R u60 Z2969 60),Z1182,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),Z3642,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z588,(R u73 Z2109 73),Z4109,Z588⟩,⟨Z926,(R Z2618 u59 59),Z926,Z926⟩,⟨(R (R Z1260 u9 9) u17 17),Z3337,(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3762,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1746,Z3784,(R u1 Z91 1)⟩,⟨Z612,(R u98 Z2145 98),(R (R Z4132 u62 62) u126 126),Z612⟩,⟨Z961,(R Z2643 u119 119),Z961,Z961⟩,⟨(R u73 Z1273 73),Z3432,(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩,⟨⟨Z300,(R u98 Z1839 98),Z3875,Z300⟩,⟨(R u73 Z656 73),(R (R Z2221 u111 111) u123 123),(R u73 Z656 73),(R u73 Z656 73)⟩,⟨(R Z1046 u17 17),(R (R Z2750 u119 119) u125 125),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3521,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1958,(R (R Z3939 u62 62) u126 126),(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2323 u111 111) u125 125),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1135,Z2922,Z1135,Z1135⟩,⟨Z1428,Z3614,Z1428,Z1428⟩⟩,⟨⟨Z531,Z2064,Z4038,Z531⟩,⟨Z808,Z2488,Z808,Z808⟩,⟨(R u32 Z1199 32),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u32 Z1501 32),Z3718,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1780,Z3835,(R u1 Z103 1)⟩,⟨Z616,(R u98 Z2157 98),(R (R Z4161 u62 62) u126 126),Z616⟩,⟨Z970,(R u60 Z2655 60),Z970,Z970⟩,⟨(R u18 Z1297 18),Z3460,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z335,Z1881,Z3897,Z335⟩,⟨Z694,(R u48 Z2230 48),Z694,Z694⟩,⟨Z1064,(R (R Z2804 u114 114) u126 126),Z1064,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),Z3560,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u55 Z1970 55),Z3955,(R u73 (R u65 Z452 65) 73)⟩,⟨Z777,Z2329,Z777,Z777⟩,⟨Z1156,(R (R Z2938 u59 59) u61 61),Z1156,Z1156⟩,⟨Z1453,Z3620,Z1453,Z1453⟩⟩,⟨⟨(R u73 Z542 73),(R u73 Z2094 73),(R (R Z4049 u62 62) u126 126),(R u73 Z542 73)⟩,⟨(R u18 Z891 18),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1214,Z3317,Z1214,Z1214⟩,⟨Z1532,Z3733,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1796 u67 67) u97 97),Z3854,(R u1 Z205 1)⟩,⟨Z628,(R (R Z2193 u47 47) u59 59),Z628,Z628⟩,⟨(R u82 Z997 82),(R u120 Z2680 120),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),Z3467,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1901 u69 69) u97 97),Z3919,(R (R Z349 u67 67) u69 69)⟩,⟨Z717,Z2253,Z717,Z717⟩,⟨(R u18 Z1077 18),(R u63 (R u55 Z2823 55) 63),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u32 Z1400 32),Z3578,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u73 Z489 73),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3965,(R u73 Z489 73)⟩,⟨(R u32 Z789 32),Z2362,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2964 u123 123) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3637,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u73 Z551 73),Z2102,(R (R Z4064 u62 62) u126 126),(R u73 Z551 73)⟩,⟨(R u82 Z910 82),(R u55 Z2600 55),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u120 Z1227 120),Z3327,(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3756,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u40 (R u34 Z1812 34) 40),Z3863,(R u1 Z212 1)⟩,⟨(R u73 Z645 73),(R (R Z2217 u111 111) u123 123),(R u73 Z645 73),(R u73 Z645 73)⟩,⟨(R u82 Z1007 82),Z2736,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z3495,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z405 u104 104),(R u40 (R u34 Z1918 34) 40),Z3929,(R Z405 u104 104)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2297 u47 47) u61 61),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1109 82),(R u128 (R u120 Z2900 120) 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1406 32),Z3593,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨Z518,(R u48 (R u40 Z2020 40) 48),Z3976,Z518⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2379 u112 112) u126 126),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1184 32),(R (R Z2990 u50 50) u62 62),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3651,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z590,(R u34 Z2131 34),(R (R Z4113 u62 62) u126 126),Z590⟩,⟨(R Z940 u17 17),Z2630,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1262,Z3339,Z1262,Z1262⟩,⟨(R u98 Z1735 98),Z3763,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1769 u33 33),Z3794,(R u1 Z99 1)⟩,⟨Z613,(R u98 Z2148 98),Z4153,Z613⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2645 u119 119) u123 123),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1274,Z3437,Z1274,Z1274⟩⟩,⟨⟨Z302,(R u98 Z1840 98),Z3881,Z302⟩,⟨(R u73 Z657 73),(R (R Z2222 u111 111) u123 123),(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1051,(R (R Z2752 u119 119) u125 125),Z1051,Z1051⟩,⟨(R (R Z1364 u31 31) u59 59),Z3524,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u55 (R u40 Z1961 40) 55),Z3940,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2325 u111 111) u125 125),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u55 Z1136 55),Z2932,(R u55 Z1136 55),(R u55 Z1136 55)⟩,⟨(R (R Z1442 u96 96) u124 124),Z3616,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨(R Z536 u9 9),Z2076,Z4039,(R Z536 u9 9)⟩,⟨(R (R Z827 u96 96) u112 112),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R Z1205 u56 56),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u32 Z1502 32),Z3719,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨Z184,Z1789,Z3837,Z184⟩,⟨Z618,(R u98 Z2160 98),(R (R Z4166 u62 62) u126 126),Z618⟩,⟨(R u18 Z971 18),(R u60 Z2656 60),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u18 Z1302 18),Z3462,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨Z336,Z1886,Z3901,Z336⟩,⟨Z695,(R u60 Z2233 60),Z695,Z695⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 (R u55 Z2817 55) 63),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3572,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z455 73),(R u55 Z1974 55),Z3956,(R u73 Z455 73)⟩,⟨(R u48 Z781 48),(R u48 Z2330 48),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1167,(R (R Z2959 u123 123) u125 125),Z1167,Z1167⟩,⟨(R (R Z1469 u31 31) u61 61),Z3632,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z544,Z2096,Z4053,Z544⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u120 Z1215 120),Z3318,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1534,Z3735,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u40 (R u34 Z1800 34) 40),Z3858,(R u1 Z206 1)⟩,⟨Z632,(R (R Z2195 u47 47) u59 59),Z632,Z632⟩,⟨(R u82 Z998 82),(R (R Z2697 u114 114) u124 124),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),Z3488,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z353,(R (R Z1903 u69 69) u97 97),Z3922,Z353⟩,⟨Z722,Z2258,Z722,Z722⟩,⟨(R u18 Z1088 18),(R u63 (R u55 Z2824 55) 63),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z3579,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨(R u73 Z491 73),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3969,(R u73 Z491 73)⟩,⟨(R u32 Z791 32),Z2364,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2965,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1478,Z3639,Z1478,Z1478⟩⟩,⟨⟨(R u73 Z554 73),(R u73 Z2103 73),Z4103,(R u73 Z554 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u55 Z2601 55),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,Z3328,Z1235,Z1235⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3758,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨Z287,(R u34 Z1815 34),Z3864,Z287⟩,⟨Z648,(R Z2218 u111 111),Z648,Z648⟩,⟨(R u82 Z1011 82),Z2745,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1331 82),Z3496,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u98 Z1936 98),Z3930,(R u73 (R u65 Z440 65) 73)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2299 u47 47) u61 61),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1113 82),(R u128 (R u120 Z2903 120) 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z3595,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩⟩,⟨⟨Z519,(R u48 (R u40 Z2026 40) 48),(R (R Z3980 u62 62) u126 126),Z519⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2381 u112 112) u126 126),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1187 32),Z3001,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3670,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z604,(R u34 Z2132 34),Z4118,Z604⟩,⟨Z948,Z2636,Z948,Z948⟩,⟨(R u73 Z1267 73),Z3412,(R u73 Z1267 73),(R u73 Z1267 73)⟩,⟨(R u98 Z1736 98),Z3764,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2538537 ok2538537)
