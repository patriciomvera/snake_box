import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7084382990303170461848) (lf 139104396091565) (lf 15704809578)) (node (lf 30238650327047) (lf 127007083520135) (lf 14020102025498824769596) (lf 126458199326806)) (node (lf 811043) (lf 118211795902611) (lf 3457359) (lf 811043)) (node (lf 96768768688294) (lf 106994141370980030466244642) (lf 117657408552976) (lf 96768768688294))) (node (node (lf 13745036271623) (lf 33539064504349) (lf 1666395641519816754) (lf 102266795671606)) (node (lf 10330573028832560988168) (lf 58829979639883) (lf 3326211) (lf 133057014022256)) (node (lf 56628540203047) (lf 16443416787) (lf 3342691) (lf 56628540203047)) (node (lf 92487031319405306755432466) (lf 128108608643271) (lf 119856968712216) (lf 92487031319405306755432466))) (node (node (lf 5301985297) (lf 1581215) (lf 112434676557187076642734132) (lf 119859250413626)) (node (lf 50031738707979) (lf 1679437) (lf 3309861) (lf 50031738707979)) (node (lf 12416524455) (lf 118211594469526) (lf 3482023) (lf 12416524455)) (node (lf 12685090997) (lf 136905372803273) (lf 131951865233436) (lf 12685090997))) (node (node (lf 14161207443) (lf 11953940565911115726914) (lf 13872528070710125199448) (lf 16644571256)) (node (lf 1302679) (lf 1974477) (lf 3522871) (lf 1302679)) (node (lf 4094009387) (lf 120410617757850) (lf 3416479) (lf 4094009387)) (node (lf 100617327796375) (lf 129207784521898) (lf 131951999451166) (lf 100617327796375)))) (node (node (node (lf 1204363) (lf 32439015923739) (lf 62129722695729) (lf 12886327342)) (node (lf 118207768879239) (lf 127008023044231) (lf 139104597409980) (lf 136353804124246)) (node (lf 1859747) (lf 133605361377491) (lf 3359063) (lf 1859747)) (node (lf 62125695688721) (lf 133056612294818) (lf 133050571571216) (lf 62125695688721))) (node (node (lf 221195) (lf 68723570860061) (lf 133605898215603) (lf 117659958689846)) (node (lf 1269787) (lf 120410416455883) (lf 3482023) (lf 138554706460786)) (node (lf 127005875314855) (lf 1761367) (lf 3457383) (lf 127005875314855)) (node (lf 133603213631667) (lf 127558852821158) (lf 133051108442136) (lf 133603213631667))) (node (node (lf 3154370567) (lf 1499311) (lf 139104664576213) (lf 133053390143546)) (node (lf 120407194820755) (lf 15906480331) (lf 3309867) (lf 120407194820755)) (node (lf 1400875) (lf 48934106505241) (lf 3424627) (lf 1400875)) (node (lf 1499191) (lf 1117024664621220008) (lf 10940039198) (lf 1499191))) (node (node (lf 15944596496403) (lf 14228750536) (lf 136905641238713) (lf 14630469699)) (node (lf 1581215) (lf 1974417) (lf 3440955) (lf 1581215)) (node (lf 11879686315) (lf 120410617757850) (lf 3441023) (lf 11879686315)) (node (lf 66524279136309) (lf 62129722712109) (lf 11677319203) (lf 66524279136309)))) (node (node (node (lf 188423) (lf 1414162721943142426) (lf 1657395039200673840) (lf 119858445107246)) (node (lf 118209782210711) (lf 7047028807) (lf 25636634718) (lf 131956025983066)) (node (lf 1417385) (lf 981902380739747986) (lf 3539287) (lf 1417385)) (node (lf 132504104607913) (lf 958565) (lf 86871619387416) (lf 132504104607913))) (node (node (lf 5033517067) (lf 139101174472877) (lf 1099011914909499570) (lf 131953610063926)) (node (lf 50029725442067) (lf 120410282221707) (lf 3375385) (lf 50029725442067)) (node (lf 127005875298439) (lf 52232641470535) (lf 3457387) (lf 127005875298439)) (node (lf 1482805) (lf 66528037642343) (lf 95667980976156) (lf 1482805))) (node (node (lf 3422740499) (lf 1581245) (lf 139104933028021) (lf 13825998926)) (node (lf 10537361557) (lf 13893198023) (lf 3457327) (lf 10537361557)) (node (lf 58827831894059) (lf 1794139) (lf 3375481) (lf 58827831894059)) (node (lf 1396146674501828646) (lf 1630362445917470762) (lf 12886196254) (lf 1396146674501828646))) (node (node (lf 17044108140563) (lf 56630687948871) (lf 136905574121656) (lf 16643981379)) (node (lf 12953264273) (lf 63227623530515) (lf 3547567) (lf 12953264273)) (node (lf 12685025453) (lf 6376087583) (lf 83572547584016) (lf 12685025453)) (node (lf 66524279021593) (lf 110016824881924623227781164) (lf 12482723875) (lf 66524279021593)))) (node (node (node (lf 11208417415) (lf 12550824091) (lf 1990771) (lf 131953073193006)) (node (lf 7896026205551489900678) (lf 1908937) (lf 3162371) (lf 16241279077)) (node (lf 1368103) (lf 5973385299) (lf 3318163) (lf 1368103)) (node (lf 63225878454323) (lf 1612345848116297798) (lf 12886147096) (lf 63225878454323))) (node (node (lf 13624369291) (lf 7084401006900703232156) (lf 66528306159669) (lf 12886425658)) (node (lf 50029859659795) (lf 129207314768011) (lf 3490079) (lf 50029859659795)) (node (lf 1384489) (lf 12617996333166656798742) (lf 3342701) (lf 1384489)) (node (lf 12416622771) (lf 132506789404873) (lf 113260167282716) (lf 12416622771))) (node (node (lf 10403094675) (lf 581699) (lf 1117027414004367540) (lf 15436611686)) (node (lf 1302559) (lf 1695945) (lf 3408183) (lf 1302559)) (node (lf 129204227498123) (lf 12765570287955624935450) (lf 3187075) (lf 129204227498123)) (node (lf 12416639155) (lf 130307900137643) (lf 119857371365406) (lf 12416639155))) (node (node (lf 47832447000599) (lf 118211393167559) (lf 68727329366077) (lf 133054732320846)) (node (lf 864778000343957648) (lf 102158438002440724053245970) (lf 3342661) (lf 864778000343957648)) (node (lf 1433647) (lf 1859683) (lf 100065222246416) (lf 1433647)) (node (lf 136901614297241) (lf 139104127639757) (lf 13825761358) (lf 136901614297241))))) (node (node (node (node (lf 1138823) (lf 33539064487979) (lf 1135039063399416012) (lf 16241680498)) (node (lf 47830836371463) (lf 127008023109831) (lf 14020102025498287898684) (lf 128657222615126)) (node (lf 1368227) (lf 133605361361107) (lf 3162451) (lf 1368227)) (node (lf 1450033) (lf 133606435250403) (lf 119856431841296) (lf 1450033))) (node (node (lf 40133852274697) (lf 68723570860085) (lf 1666395641519685682) (lf 12886392886)) (node (lf 12416393367) (lf 50033081278475) (lf 3350935) (lf 136355548954736)) (node (lf 56628540137479) (lf 14295916693) (lf 3359079) (lf 56628540137479)) (node (lf 133602945179827) (lf 128108608643239) (lf 126454038577176) (lf 133602945179827))) (node (node (lf 3154370571) (lf 1532087) (lf 139104933028083) (lf 126456320278586)) (node (lf 120407194837147) (lf 7315497035) (lf 3326245) (lf 120407194837147)) (node (lf 15637749927) (lf 14430126230) (lf 3539313) (lf 15637749927)) (node (lf 12416622741) (lf 136905372803241) (lf 133051376877596) (lf 12416622741))) (node (node (lf 12013756563) (lf 1679561) (lf 13872528070710125199416) (lf 16913006716)) (node (lf 1302685) (lf 1679505) (lf 3211577) (lf 1302685)) (node (lf 7315234859) (lf 14698561690) (lf 3359103) (lf 7315234859)) (node (lf 12282290327) (lf 1941613) (lf 133051511095326) (lf 12282290327)))) (node (node (node (lf 1335435) (lf 1414163272303001642) (lf 1657395039200706664) (lf 11677491246)) (node (lf 118208171532435) (lf 963883583378350214) (lf 16980541628) (lf 138552827412566)) (node (lf 10773348927599370633250) (lf 120410953375891) (lf 3424599) (lf 10773348927599370633250)) (node (lf 62125695672337) (lf 827491) (lf 136349106503696) (lf 62125695672337))) (node (node (lf 352267) (lf 139101174472891) (lf 134156727894226) (lf 119858981978166)) (node (lf 32437673631771) (lf 129206509478091) (lf 3514795) (lf 32437673631771)) (node (lf 127004935774343) (lf 52232775721043) (lf 3506535) (lf 127004935774343)) (node (lf 133602945163411) (lf 127558852591782) (lf 136349643374616) (lf 133602945163411))) (node (node (lf 5301854215) (lf 1499295) (lf 139104664576181) (lf 136351925076026)) (node (lf 120407194820747) (lf 1941709) (lf 3359023) (lf 120407194820747)) (node (lf 32438747504683) (lf 66526426882073) (lf 3539315) (lf 32438747504683)) (node (lf 31339772796967) (lf 1925227) (lf 95668115193886) (lf 31339772796967))) (node (node (lf 46731190542357) (lf 1630279) (lf 16712106216) (lf 15435874371)) (node (lf 1286297) (lf 1080977173958426768) (lf 3473723) (lf 1286297)) (node (lf 12684992683) (lf 68725718605853) (lf 3473791) (lf 12684992683)) (node (lf 66524279136297) (lf 68726792478765) (lf 11678277678) (lf 66524279136297)))) (node (node (node (lf 319495) (lf 12685107379) (lf 16175177961) (lf 11677769774)) (node (lf 118209782145159) (lf 7047159881) (lf 8658067577) (lf 133055537627226)) (node (lf 1482921) (lf 1089988771796639890) (lf 3359067) (lf 1482921)) (node (lf 8855301943827363070096) (lf 1892455) (lf 95667712540696) (lf 8855301943827363070096))) (node (node (lf 11476770955) (lf 139101174472861) (lf 133605831098546) (lf 133053121708086)) (node (lf 32437539397643) (lf 129207314800843) (lf 3408159) (lf 32437539397643)) (node (lf 6715398561535624495238) (lf 52232641470487) (lf 3539307) (lf 6715398561535624495238)) (node (lf 4094074931) (lf 62129454243913) (lf 100066027552796) (lf 4094074931))) (node (node (lf 5570224147) (lf 12953526449) (lf 136905641074869) (lf 14362869846)) (node (lf 12684861595) (lf 13893189830) (lf 3522863) (lf 12684861595)) (node (lf 90067113590792198824411146) (lf 51133398278171) (lf 3424633) (lf 90067113590792198824411146)) (node (lf 1396146674501828630) (lf 1630362445917274154) (lf 10603749406) (lf 1396146674501828630))) (node (node (lf 17044108140551) (lf 47834057990151) (lf 16712007864) (lf 117661569302606)) (node (lf 1253521) (lf 63228026216531) (lf 3178821) (lf 1253521)) (node (lf 15906250925) (lf 6376054863) (lf 85771570872336) (lf 15906250925)) (node (lf 11511025036863824265240) (lf 139104396091627) (lf 12483584058) (lf 11511025036863824265240)))) (node (node (node (lf 13355901063) (lf 12550758555) (lf 64329148424243) (lf 133052584837166)) (node (lf 7896026205551422750854) (lf 1663051) (lf 3187075) (lf 16643981413)) (node (lf 30239724216359) (lf 6241820755) (lf 3514795) (lf 30239724216359)) (node (lf 63225475784723) (lf 1612345848116297766) (lf 10201096216) (lf 63225475784723))) (node (node (lf 13624500363) (lf 1581243) (lf 68727329415253) (lf 12482797626)) (node (lf 32437673615371) (lf 981897982156300426) (lf 3522847) (lf 32437673615371)) (node (lf 3825541159) (lf 12617996332616565440534) (lf 3375473) (lf 3825541159)) (node (lf 12685058227) (lf 132506789404841) (lf 117658213859356) (lf 12685058227))) (node (node (lf 12013707411) (lf 614467) (lf 1135041812513849524) (lf 15705047146)) (node (lf 2080595991) (lf 13893181585) (lf 3424567) (lf 2080595991)) (node (lf 129204361715851) (lf 12765570287405265141786) (lf 3219847) (lf 129204361715851)) (node (lf 101717107957927) (lf 129758144512202) (lf 10604027934) (lf 101717107957927))) (node (node (lf 30238650327059) (lf 127007486189767) (lf 68727329235005) (lf 136353267253326)) (node (lf 319523) (lf 102158438020455122562727954) (lf 3342663) (lf 319523)) (node (lf 3288719403) (lf 63229100089443) (lf 102264245534736) (lf 3288719403)) (node (lf 136901614280857) (lf 139104127639725) (lf 14362632278) (lf 136901614280857))))) (node (node (node (node (lf 1204359) (lf 33539064487963) (lf 1080994218401956012) (lf 100067235512366)) (node (lf 47832447049751) (lf 118211393151111) (lf 139104664527037) (lf 131955757547606)) (node (lf 1400995) (lf 120410819158163) (lf 3293523) (lf 1400995)) (node (lf 62125695688749) (lf 128658297348258) (lf 128652524994576) (lf 62125695688749))) (node (node (lf 900812294652559497) (lf 33539064438813) (lf 1666395090623021106) (lf 12214362166)) (node (lf 12416393365) (lf 58829979607051) (lf 3416479) (lf 138554572243056)) (node (lf 88859811084653856798556166) (lf 16443416725) (lf 3408231) (lf 88859811084653856798556166)) (node (lf 133603213615283) (lf 127008828350631) (lf 128653061865496) (lf 133603213615283))) (node (node (lf 5301854219) (lf 1532079) (lf 136905641320661) (lf 128655343566906)) (node (lf 120407060603027) (lf 7315628109) (lf 3211559) (lf 120407060603027)) (node (lf 12416589993) (lf 14430027926) (lf 3359091) (lf 12416589993)) (node (lf 16443187381) (lf 1080992019110232232) (lf 136349911810076) (lf 16443187381))) (node (node (lf 14161240211) (lf 1745097) (lf 13872528070710125068344) (lf 13825065027)) (node (lf 1302681) (lf 1974473) (lf 3359035) (lf 1302681)) (node (lf 4094042157) (lf 14698496154) (lf 3383707) (lf 4094042157)) (node (lf 828762948696850582) (lf 68727060930667) (lf 136350046027806) (lf 828762948696850582)))) (node (node (node (lf 1335443) (lf 1414163272303001626) (lf 13577380161132188991536) (lf 113261375242286)) (node (lf 118209782145171) (lf 1035941177416278150) (lf 16980476092) (lf 126458467762266)) (node (lf 1417379) (lf 133605092909203) (lf 3473751) (lf 1417379)) (node (lf 132503030849709) (lf 860261) (lf 138548129792016) (lf 132503030849709))) (node (node (lf 614411) (lf 139100906021037) (lf 134156727894194) (lf 126456051843126)) (node (lf 50029859676187) (lf 113813212455051) (lf 3547567) (lf 50029859676187)) (node (lf 127005875364007) (lf 52232775721031) (lf 3359083) (lf 127005875364007)) (node (lf 133603213598867) (lf 127008761233574) (lf 138548666662936) (lf 133603213598867))) (node (node (lf 5301985287) (lf 1433759) (lf 134706483601589) (lf 138550948364346)) (node (lf 120409073868939) (lf 1695823) (lf 3408175) (lf 120409073868939)) (node (lf 58827831877675) (lf 66526426865689) (lf 3178869) (lf 58827831877675)) (node (lf 31339772698647) (lf 59930564976683) (lf 100066161770526) (lf 31339772698647))) (node (node (lf 117108525703317) (lf 47834058006599) (lf 136905574121656) (lf 15704342595)) (node (lf 1286289) (lf 1728595) (lf 3522875) (lf 1286289)) (node (lf 11611234445) (lf 6376087639) (lf 3506559) (lf 11611234445)) (node (lf 66524279136281) (lf 68727060930637) (lf 12214255651) (lf 66524279136281)))) (node (node (node (lf 581639) (lf 12685107355) (lf 16175177905) (lf 126455514972206)) (node (lf 6715326495144419672198) (lf 1646791) (lf 8658067569) (lf 136354072559706)) (node (lf 1482925) (lf 1089990970819895442) (lf 3391835) (lf 1482925)) (node (lf 1466419) (lf 57731273482279) (lf 100065759117336) (lf 1466419))) (node (node (lf 13624254603) (lf 139100905971869) (lf 2007157) (lf 136351656640566)) (node (lf 50031738724379) (lf 120410416439435) (lf 3440927) (lf 50031738724379)) (node (lf 8486322021408760414342) (lf 12617996333166656897094) (lf 3178861) (lf 8486322021408760414342)) (node (lf 4094107701) (lf 66527500754985) (lf 102265050841116) (lf 4094107701))) (node (node (lf 3422773267) (lf 1581241) (lf 139104664330421) (lf 14631305306)) (node (lf 103914386186389) (lf 1695949) (lf 3309875) (lf 103914386186389)) (node (lf 129204361732267) (lf 12765570287955625001034) (lf 3449251) (lf 129204361732267)) (node (lf 1396146674501730326) (lf 1630361895557480490) (lf 113260301500446) (lf 1396146674501730326))) (node (node (lf 30238650343447) (lf 56630687883271) (lf 2072701) (lf 119860592590926)) (node (lf 1581209) (lf 50033618214931) (lf 3227973) (lf 1581209)) (node (lf 15906349229) (lf 6376054815) (lf 86871082516496) (lf 15906349229)) (node (lf 11511308765289616048152) (lf 132507057873101) (lf 1572899) (lf 11511308765289616048152)))) (node (node (node (lf 13356032135) (lf 102816351084699) (lf 63228563054643) (lf 136351119769646)) (node (lf 48932092846103) (lf 50033081294923) (lf 3195139) (lf 131956831289446)) (node (lf 56628540153895) (lf 7852433491) (lf 3162467) (lf 56628540153895)) (node (lf 32439284424723) (lf 1612345848116068390) (lf 113259898847256) (lf 32439284424723))) (node (node (lf 3154370577) (lf 1581239) (lf 68727329415221) (lf 113262180548666)) (node (lf 50031738740763) (lf 1053955576194228362) (lf 3178789) (lf 50031738740763)) (node (lf 7046832169) (lf 118211661586583) (lf 3441009) (lf 7046832169)) (node (lf 12148170901) (lf 136904835915977) (lf 119857237147676) (lf 12148170901))) (node (node (lf 10403111059) (lf 680003) (lf 1135043461982617780) (lf 16107700336)) (node (lf 1288081172555055126) (lf 1974479) (lf 3473719) (lf 1288081172555055126)) (node (lf 129205167022219) (lf 120410684874907) (lf 3375485) (lf 129205167022219)) (node (lf 12282388647) (lf 129758144512170) (lf 126454441230366) (lf 12282388647))) (node (node (lf 47830836371475) (lf 127008023060679) (lf 14020102025498824900700) (lf 138552290541646)) (node (lf 352291) (lf 120410953392339) (lf 3342667) (lf 352291)) (node (lf 1360113478899417126) (lf 106993846205060452603936802) (lf 12886081552) (lf 1360113478899417126)) (node (lf 136902151184537) (lf 130307900154029) (lf 14631067738) (lf 136902151184537))))) (node (node (node (node (lf 1335431) (lf 33539064422427) (lf 1135039063399170220) (lf 102266258800686)) (node (lf 47832446984199) (lf 127007486173319) (lf 16980541676) (lf 133055269191766)) (node (lf 1466531) (lf 133604958691475) (lf 3342675) (lf 1466531)) (node (lf 62125695688745) (lf 133056343859362) (lf 131951059927056) (lf 62125695688745))) (node (node (lf 1138699) (lf 68723570860077) (lf 134706483585203) (lf 113261912113206)) (node (lf 828746454143238280) (lf 99739700883462732043010058) (lf 3449251) (lf 136355683172466)) (node (lf 127005338443943) (lf 134154714497172) (lf 3424615) (lf 127005338443943)) (node (lf 133602810945683) (lf 127558852821190) (lf 131951596797976) (lf 133602810945683))) (node (node (lf 5301985291) (lf 1532063) (lf 136905641320629) (lf 131953878499386)) (node (lf 120407060603019) (lf 1679563) (lf 3309863) (lf 120407060603019)) (node (lf 15637881001) (lf 118211594469526) (lf 3391859) (lf 15637881001)) (node (lf 16443220149) (lf 1117020816129196200) (lf 10603487262) (lf 16443220149))) (node (node (lf 14161436819) (lf 1745101) (lf 13872528070709319761976) (lf 14362001475)) (node (lf 1302673) (lf 1646737) (lf 3391803) (lf 1302673)) (node (lf 7315267629) (lf 120410617757850) (lf 3408255) (lf 7315267629)) (node (lf 1515577) (lf 62129722712141) (lf 138549069316126) (lf 1515577)))) (node (node (node (lf 89070240874630) (lf 1414163272302936090) (lf 1657395039200706608) (lf 117659421818926)) (node (lf 118208171532423) (lf 1035945575462789254) (lf 1056863) (lf 128657491050586)) (node (lf 1482915) (lf 133605361344659) (lf 3490135) (lf 1482915)) (node (lf 132503030849705) (lf 893029) (lf 85772107743256) (lf 132503030849705))) (node (node (lf 2885902347) (lf 139101174472885) (lf 134156727763122) (lf 128655075131446)) (node (lf 32437539397651) (lf 129207314784459) (lf 3383707) (lf 32437539397651)) (node (lf 127005338427527) (lf 52232775720983) (lf 3391851) (lf 127005338427527)) (node (lf 6863008549520194945170) (lf 1908841) (lf 86871887822876) (lf 6863008549520194945170))) (node (node (lf 5301985311) (lf 864793395251757214) (lf 139104933028053) (lf 1572931)) (node (lf 6862900449933387776138) (lf 1504253957890457670) (lf 3440943) (lf 6862900449933387776138)) (node (lf 32438747488267) (lf 66526426767385) (lf 3252619) (lf 32438747488267)) (node (lf 30239992635415) (lf 1630362445917470794) (lf 102265185058846) (lf 30239992635415))) (node (node (lf 1237015) (lf 56630151028807) (lf 16712106168) (lf 16241279043)) (node (lf 1581213) (lf 50033618231379) (lf 3350935) (lf 1581213)) (node (lf 15906218155) (lf 6376087631) (lf 3539327) (lf 15906218155)) (node (lf 66524279119897) (lf 68727060930605) (lf 12215148598) (lf 66524279119897)))) (node (node (node (lf 13355786375) (lf 12550824107) (lf 132506990739632) (lf 128654538260526)) (node (lf 7896026205551489900690) (lf 15638012103) (lf 8658034801) (lf 138553095848026)) (node (lf 98967590600866) (lf 1744981) (lf 3490139) (lf 98967590600866)) (node (lf 32439284441139) (lf 57731273252903) (lf 102264782405656) (lf 32439284441139))) (node (node (lf 11476885643) (lf 139100905906333) (lf 68727597867123) (lf 138550679928886)) (node (lf 32437673615379) (lf 129206509461643) (lf 3473695) (lf 32437673615379)) (node (lf 8486322024707295297670) (lf 12617996333166656897046) (lf 3244397) (lf 8486322024707295297670)) (node (lf 7852204085) (lf 136905372803303) (lf 12886179868) (lf 7852204085))) (node (node (lf 5570256915) (lf 12953559225) (lf 1135043461982863540) (lf 1572965)) (node (lf 846763051944411276) (lf 13893214353) (lf 3359031) (lf 846763051944411276)) (node (lf 129205167038635) (lf 12765570287955625000986) (lf 3473785) (lf 129205167038635)) (node (lf 1396146124410372118) (lf 130307900334283) (lf 117658348077086) (lf 1396146124410372118))) (node (node (lf 47830836387863) (lf 98530627489893313900199942) (lf 68727329366109) (lf 131955220676686)) (node (lf 1581201) (lf 102157552558725185994768402) (lf 3293509) (lf 1581201)) (node (lf 15906218125) (lf 6375989279) (lf 95667175669776) (lf 15906218125)) (node (lf 136902151184567) (lf 132507057873069) (lf 1573027) (lf 136902151184567)))) (node (node (node (lf 891803995751907463) (lf 1548349) (lf 1666395641519816786) (lf 138550143057966)) (node (lf 10330573028832560988180) (lf 58829979623499) (lf 3293443) (lf 136354877866086)) (node (lf 30239724199943) (lf 7852499029) (lf 3309923) (lf 30239724199943)) (node (lf 63225878470707) (lf 1612345298024710182) (lf 117657945423896) (lf 63225878470707))) (node (node (lf 5301854225) (lf 1581231) (lf 68727597867061) (lf 117660227125306)) (node (lf 50031738707987) (lf 1053962173263995018) (lf 3195173) (lf 50031738707987)) (node (lf 7046897705) (lf 14430126278) (lf 3457393) (lf 7046897705)) (node (lf 16443154611) (lf 136904835915945) (lf 126454307012636) (lf 16443154611))) (node (node (lf 12013723795) (lf 811075) (lf 2039929) (lf 16241918066)) (node (lf 1302683) (lf 1695889) (lf 3506487) (lf 1302683)) (node (lf 6862972516324592599178) (lf 14698561738) (lf 3391869) (lf 6862972516324592599178)) (node (lf 12282388631) (lf 129758144315562) (lf 128653464518686) (lf 12282388631))) (node (node (lf 47832446984211) (lf 118210990497927) (lf 14020102025498824900668) (lf 119861129461846)) (node (lf 417827) (lf 133605092925651) (lf 3408207) (lf 417827)) (node (lf 11745452199) (lf 106994141352965631956762658) (lf 113259361976336) (lf 11745452199)) (node (lf 136901614182553) (lf 139104396091597) (lf 15436374118) (lf 136901614182553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1822355c309067d 0x1abe2be86ad8312 0x1ac612c825f0731 0x1ace07d81010735) (w 0xcfa35ac29505a5 0x1abc20846b784d6 0x1aee2b285228d73 0x372267c555099d)) (q (w 0x15542a946bd817a 0x154c2aa853c8d7f 0x1b061c183a68aa7 0x1242230c3b108c1) (w 0x1542361c4af0ac6 0x15942b146c58aca 0xe6435d85508d8f 0x1392364c3b108c2))) (q (q (w 0x146426044e58aca 0x1b2e130810b09ee 0xe7c366c4a90a51 0x1b1e36385508d9f) (w 0x1b4e23086d18922 0xd7a26bc6c509ad 0x50c1e446c58566 0x9a4156800e8dab)) (q (w 0x14ea156c279050a 0xb6c13446d78aca 0x12b425d42d785ae 0x1b660a483dc85b7) (w 0x124236dc12102f9 0x12b42b746dd8ada 0xafa25dc4bb0922 0xd1236fc00f061e)))) (q (q (q (w 0xec435c46e18112 0x41c0d6800e8d73 0x1b8e14a8344835b 0x148e20586d70a45) (w 0x1222372c1b9035d 0x172a373c16b02de 0x3a374c241047e 0x12bc2ae45fb8bf6)) (q (w 0x1bb62a085008dd7 0x129c26d46ef8ad6 0x1bc61b685d8894f 0x139a289c5650a25) (w 0x1bce25984e78ac2 0x15722fec5fd001d 0x17dc00745138a26 0x17ce2f9800e8deb))) (q (q (w 0xd9237bc5690921 0x12a426846f98552 0x1bee16a826889a3 0xdd434546fd8ca2) (w 0xdd433946ff8bce 0xdd432946738baa 0xdcc2eb47018ba2 0x3a339c67306ee)) (q (w 0x832064c0c90196 0x12ac26f4703832a 0x142a382c4b903aa 0x1c2625a87078aaa) (w 0x14262a885650a11 0x3a385c4a70969 0x12b426945ef8bde 0x12ae25584b889a7))))) (q (q (q (q (w 0x42c271855b097d 0x1c3627982608973 0x128e08584a30985 0xd0a261c44308dd) (w 0x18c007470f8616 0x1c4e221842c8e23 0x145238ac38307b9 0x124c2f347178ac2)) (q (w 0x1c6e17082688e33 0x11bc239844f0782 0x1c7e221846a8e3b 0x1a02390c4970cc1) (w 0x1432391c685076e 0x133c26d47258d9a 0x172c1ba860e899f 0x18341bb85ca89b7))) (q (q (w 0x1bc637885d68e4f 0x1bc41ba83710cfd 0x1bc615a835e8cff 0x1a562f283710d29) (w 0x19ea394c3b10739 0x1a2233dc5e506ee 0x3a344c5e506ea 0x17e4007472b8bd6)) (q (w 0x1cb61bd85de8bf3 0xa641e3472f8bc6 0x2ac2df43c7882e 0x15b2398c6430bba) (w 0x12a429f456d8a36 0x5ac0ba83de8e67 0x1cde16584068e6b 0x83a39cc5650a59)))) (q (q (q (w 0x152239dc22902a2 0x1cf627485498aaa 0x1512296c6d70a59 0x1cfe29d86d78aca) (w 0x1d062a3856109b1 0xf4a375c6eb0a89 0x3a3a1c40f0a5a 0x12623a2c08f0116)) (q (w 0x425e87478ab2 0x10dc2f247498216 0x1d362b085468e97 0x1d3e210874103a5) (w 0x1364232832f03a5 0x151c25784a50aa2 0x1192197c48f0a8a 0xccc19581d309ae))) (q (q (w 0xcbe247832f0846 0xcce2a385610a49 0x226bc74b0bcd 0xa3a24cc49b0932) (w 0x10dc211449b852a 0x126e24d82d28a4b 0xe7a256c4ad09d9 0x4241c345458242)) (q (w 0x1396272855c870f 0xb4a254c4a909b9 0xe41f04547856e 0xacc169474b806e) (w 0x1d4e3a084228ea3 0xf723aac437065d 0x10d4243475787e6 0x1d6e10f848a8eb3)))))) (q (q (q (q (q (w 0xfcc243475d886a 0x1d860cf84248ebf 0x121a298c5410a61 0x14a23b1c48d038e) (w 0x67c10644a98952 0x1d9e2b0852e8ecb 0x82a3b4c3210625 0x1564281476b895a)) (q (w 0x1db6227848a8a07 0xd9403280cb0de9 0x1c0400e876f86be 0x19541b986510566) (w 0xacc169865306da 0xdb432a83730ca2 0xebc23547718ca6 0x1dce35c84110cc2))) (q (q (w 0x194c1b982d30ca1 0x7406483648eeb 0x194c1b686550e02 0x19823bbc5f70eea) (w 0x1ae4330477983da 0xe9c2438659089e 0xf941d783790cc6 0x103c20883d507c6)) (q (w 0x12bc252853b0a5e 0x1abc0be84cb099a 0xb740a882690cba 0x18e430482d905be) (w 0x123c00e8247049a 0x1dc432d87010232 0x19543bb82a90536 0x194c1b9865106da)))) (q (q (q (w 0x9a413d83a6894b 0xaa436f83050712 0x50c1b182b5001e 0x92c1268133026e) (w 0x1c042fb84a50192 0xdcc32887770ee2 0x1296329836d0caa 0x195415a870f001d)) (q (w 0x1952266c5d106e2 0x174437a8371056a 0x1332046c091011a 0x12942fb808d0496) (w 0xddc12585d0811b 0x2360468651099b 0xd12297c2d10689 0x23436fc019003a))) (q (q (w 0xc241b4408d894a 0x1dde1f2840e8ee3 0xb4a3bdc5550a4d 0xb6437e477d8506) (w 0xd7c17e86fd8ca2 0x92c2e883710caa 0x236252808d099a 0x4da266c2290b6d)) (q (w 0x1e06141877f849a 0x129404685f7067e 0xd7c32a83710ba2 0x6400e83408f07) (w 0x1e0e25287830f0b 0x17443c280c906d1 0x19441bb836f0caa 0xda625285f70f06))))) (q (q (q (q (w 0x174436f878105a5 0x19541b783710ca2 0x23425285f705fa 0x17421b4c6fd06d2) (w 0xdbc32a83770ede 0xda625286df06d2 0xac413446df85a2 0xd0c18582fd0dea)) (q (w 0x74126813704fa 0xcf41b141378bee 0x174432a80c9026e 0x1b7c328837706de) (w 0xda404684a50bee 0xc2c19f40c9803a 0xd0209bc0c9094a 0x19541b786fd0602))) (q (q (w 0x3242528745026e 0x1952180c5f7001e 0xc042e88371026e 0x1bf209bc5f7001e) (w 0xa641d3430186ee 0xcfc18483890efe 0x23413283010ba2 0xae42fb84a50192)) (q (w 0x4dc1b4836f0caa 0x1b7e02086088683 0xd061a082d90ca1 0x4ca0c9c1150325) (w 0xe241d38143049a 0x17443bf833f05fe 0xad437e865506e2 0x12942fb82cd056e)))) (q (q (q (w 0xda409b80c9011a 0x9a417e833e811b 0x12941b786550562 0xda409b83410192) (w 0x4dc0468650826f 0x3241a284a4811b 0x15f2046c08d0032 0x326073824d0dbe)) (q (w 0x1d0a09bc0410ca1 0x8e4246866307ca 0x44408986af080a 0xb6416e80250cba) (w 0x544046848f003e 0x7e31c865b0c12 0xd741a380df0e01 0x9601c82c7057e))) (q (q (w 0xb1c01c82d10579 0xdbc32a4025804a 0x23615582af0ca2 0xdcc1ae83430ca5) (w 0xd0601c86510576 0x19541b6852f0ca5 0x2341a082b306bb 0xa141a34025804a)) (q (w 0xafe16382be811b 0xb1c1a0c29504d1 0x3242e84369868a 0xab41a244a586ee) (w 0xd0c2fb82fd0616 0x5f2156c4a50ca2 0x3a267c1d5099e 0xb4437e801f060a))))))) (q (q (q (q (q (q (w 0xd8c15a829b0bee 0x38c07380e50566 0x19441548247049a 0x941568701094a) (w 0x7e252865106ba 0x1dd2012c3e10cb5 0x116a156c01f068a 0xd762358473038a)) (q (w 0x1296357848f0ee5 0x5f40a481510049 0x14ec09084af0996 0x18e430486af0c46) (w 0x91c126824b094a 0x196417f8321070e 0x1bf400f82830686 0xb7432e82df055a))) (q (q (w 0x37c1b240258ca2 0x194c1b682ad8caa 0xab2012c01f004a 0x7e00f802506de) (w 0x195437e82fd0685 0x1744380837106ee 0xdec32d401f803e 0x6c19f40258cb2)) (q (w 0xcfa156c05d0dea 0xab41b144a585a2 0xe41af42ad803e 0x1742156c2ad06c6) (w 0x12be06583018602 0xddc265c0e10ba1 0x12bc1b282b50ca2 0x12be15682fd003e)))) (q (q (q (w 0xbf425787450601 0xab600f85f7055a 0xc061ce84a903a9 0xf12257c3af08e5) (w 0xf16235846f028e 0x195400f83710995 0x93430442ad855a 0xab407087008997)) (q (w 0x4cc1d4401f803e 0x14be16c86fa855b 0xf6c1f0816f0e6d 0x43a384f28bef) (w 0x8c01084f384c2 0x27c050806b00d2 0x65c0ce87488043 0x1a617282688047))) (q (q (w 0x183a035c21f0919 0x83204fc60d06e6 0xdb430840a1895a 0xc241a142e58c1e) (w 0x1b7e157836486e7 0x11ba37dc30306c5 0x15e2380c46b028e 0x1d163028743807a)) (q (w 0xb240ba83d70809 0x1d1e24584870856 0x1dbe1ba807701b9 0x12ca3b9c3a5070d) (w 0x1b1c23247758ac2 0x1dfe21b86c78922 0xd543c0c7170acd 0xa8c27947838922))))) (q (q (q (q (w 0xa541d5429d853a 0xe0c21547858532 0xd7c01c82bc8f0f 0x5d408b42bd86c6) (w 0x11bc38084870382 0x99407682ea8f13 0x824212478b84ce 0x64420b420987aa)) (q (w 0x1e3e1f283ce8f1b 0x13ca3bac7750a29 0x1242177c2f505de 0x1e462a084f38ad6) (w 0xb8403445298a52 0x1e0e24a878280d3 0xd1a3c9c0ab01b9 0xfe41ed47958506))) (q (q (w 0xf223ccc2ab0f2f 0x1134222811707ee 0x1b603685b08f37 0x3743cec70b03a5) (w 0x1e861f9861e8f3f 0x6e43d1c3f7022d 0x1e962378701078a 0x125c24987a10c31)) (q (w 0x1e9e1dd83a88f43 0x35c2d847a98252 0x11f423f836b043e 0x12442b6850e8f57) (w 0x1af23d6c3390adb 0x159c24847af8976 0x157c2b085668f63 0x13e413047b38922)))) (q (q (q (w 0x1ed62ae847e89f3 0x45c203812b0f4d 0x1ede00e83a88f4f 0x1e9c088879b074e) (w 0xe0c215844d0892 0x12ec06e47b984ce 0x90c3d786068977 0x1bc04885cb06e2)) (q (w 0x14a41cc47bb8686 0xf12294c6190762 0x1e8e0d287010f46 0x1e8e3d186e508dd) (w 0x1114217834300be 0x148e29183988f7b 0xec40b783e106f2 0x9ac16e8619080e))) (q (q (w 0x99c1f18449067e 0xec429147bf8c2a 0xcfc13582dd0c32 0x18743df842b06f2) (w 0xf8c2f587bb0f7a 0x11aa3ddc6110c2a 0xa3c16947bd8826 0x1e94217428f8f76)) (q (w 0x143a3ddc5eb088a 0x2143d6450f8a36 0x1efe37486088f5b 0x1efa3e0c15d0359) (w 0x9c41b787ad8f5a 0x1eb430247c38c1a 0x1854306827106de 0x1f1611e86088f5b)))))) (q (q (q (q (q (w 0x1eb2294c5290c29 0xa3419f860f0f8a 0x18223e3c611051e 0x1b419347c981ea) (w 0x164a3e5c36b00db 0x1f1c3e6c34b0f92 0xcfc30787bb0c3a 0x172a147c28f051a)) (q (w 0x1f1e2bb87bb807e 0x1f3e30680f301ca 0x8443e8c4ad0add 0xd7c14747d38922) (w 0x17c15b800e851f 0x1f5619f8343051a 0x172a3ebc6d30c31 0x157423e47d9848e))) (q (q (w 0x16c42b1836b0aca 0x5d40bb80d70922 0xb74007840700c6 0x187c1f185eb056e) (w 0xe43d987aa8fb7 0xb943ed82bb006a 0x10cc13383e30c22 0x112430f8325086a)) (q (w 0xd8a3edc3d70856 0x1f543ed82b90e22 0xa3c1eb85eb0866 0x11842a9840a851f) (w 0x154e30a86190762 0x15bc270c4f109c1 0x7b43eac49103a6 0x6c1a147db80f2)))) (q (q (q (w 0xb742a947dd867e 0x111430e843507c6 0x18222a9c6150f86 0x101c08a81af0476) (w 0x1f0e00285eb05ba 0x18142a9842f0f5a 0x183c23a82670f8a 0x154e14786110fba)) (q (w 0x1eb622287cd0c39 0x18741a587cf0b25 0x1eb421787c30f46 0x11d400282670bd6) (w 0x1f1414787dd0c1e 0x2f405045538aa6 0x92c24885cb0ade 0x84c0dd8607035e))) (q (q (w 0x6542f5848b043e 0x112421780050143 0x187c3ee82e5051e 0x154e308828f0aa6) (w 0x154a3d1c2290419 0x1f140d747ad86be 0x1bec22685eb0432 0x1eb41eb842b0866)) (q (w 0xa3e14780050aa6 0x6ba2a9c21d02bd 0x1f0420381170f52 0x18123d6c38302de) (w 0x78409947c383ae 0x1f3e1c1879b0752 0xea40ef81190f85 0x1f3c08884070776))))) (q (q (q (q (w 0x1eac2af856109b2 0x1eb41f080350072 0xd0c037805f001e 0x17ac3dc826707c6) (w 0x654192844d086a 0x10ac224861f0866 0x3a2afc28f0706 0xa2c09982b70356)) (q (w 0x1e6c1f083a70752 0x1e6e1c1811102de 0xeec1d382dd0515 0x157c3cd8407022e) (w 0x17ac3dc82670c22 0x10ac2248433089a 0x1c422afc28f0706 0x157c37d835f0072))) (q (q (w 0xa3c1c187b90866 0xe0c3d2428f8bd6 0x1874222842b085e 0xa3e2f5828f0f42) (w 0xa363ee828d067d 0x157e2d880e30b95 0xa3c388c2cb04d1 0x154e01b8552851f)) (q (w 0x172a3cdc35f0c21 0xc841e247a581ca 0x14fe3c8853e8f57 0x21406e47918816) (w 0x1ee617f87108f5b 0xb2c3d5c7ab04d1 0xc843de47c3851e 0xa3c3e183f504d2)))) (q (q (q (w 0x18641d887908f87 0xc0c17f82e507c6 0x1e8414782cb04d2 0x1e4630a87c30c3a) (w 0xd2c01f87a50b25 0x15a42aa850b066a 0xba413885770922 0xb9430782dd0c1a)) (q (w 0xfd4134830305fe 0x1f0c30e87a10f22 0x1e4630a828f05da 0xd6a3d2c3b10731) (w 0x20c03e829d01b6 0x155428a850b0676 0x20e2b385690ac2 0x11ca3e1c1d908dd))) (q (q (w 0x1f3e1df83a90282 0x111c13483fd022d 0xe0c3e7846f0642 0x1f860af83e08fbf) (w 0xea23f1c1d90859 0x122a3f2c3bf0252 0xd923c4c4430f12 0xb241fe83e10aa6)) (q (w 0x154e1c1830304d2 0x17ac3ef82550c11 0x9823efc28f0f22 0xadc14544f589ea) (w 0xe9c1d4801d001e 0x4440b783c907c2 0xea400e828a8fcf 0xeb23f5c3a70fd3)))))))) (q (q (q (q (q (q (q (w 0x1b541d647ed850e 0x1ee414746d5874e 0x10b405084068f73 0x99c18383210fce) (w 0xb9414785eb0e22 0x1e441c187b906a2 0xf243db47b98fbe 0x117401b8113001e)) (q (w 0xfe421683e106ca 0xc3c13485530592 0x1b543dc86110606 0xe0c14785eb0fbe) (w 0xedc23545538f22 0x1ee615d87e08f6f 0xc14581330759 0x45c0d181a50f72))) (q (q (w 0xb741c187eb0776 0xc0c17f8321085a 0x154c1fb83f504d2 0x1e441c1828f0bd6) (w 0x9a4190846a8aa7 0x125430c83f5076e 0x1e8430e87890c3e 0xa3c2f587910aa6)) (q (w 0x7b407a8592851f 0x1efa2a9c6050c12 0x121a3c4c211017a 0x14bc14647918886) (w 0x1ee605e82108f43 0x1f7e24a87910c3d 0x181a3f0c0e90c11 0x73c2e58789048e)))) (q (q (q (w 0x48c177833b010a 0x5241cc839f0766 0xa8c1ed83df06f2 0x149c28082cf0536) (w 0x15542a084ed0a16 0x15bc2b4856b09e2 0x184c2f4860b0922 0x27c30282690582)) (q (w 0x183c297860d04e2 0xa3c30c87df0f42 0xabc1af41238c2a 0x9a40918611039f) (w 0x13dc13041238f8a 0x10d41bc842a84c3 0x154429384610732 0x158c2b485650aaa))) (q (q (w 0x1172151c3b1092e 0xb062158433037e 0x187424b82a30921 0xbbe36884668547) (w 0xb8c07a853f0d71 0x125c151834b0b26 0x1834138860f0c3a 0x1e8430782e50a5e)) (q (w 0x48c1348615039e 0x181a091c71b0c32 0x6540a482170f12 0x119e28d85168547) (w 0x11ba27bc7d90c0d 0x145e304850184aa 0x145a28dc7d10921 0x74a2a0c123088a))))) (q (q (q (q (w 0x1f5c30a456b810a 0xf6c1bc85288da3 0xa3413582d105ba 0x14ec35c471b867e) (w 0x158c2c9856501ea 0x185436884910696 0x1e2616f86d18c32 0x3dc30447a185ba)) (q (w 0x1efa3e8c26705d6 0xba43ebc577007e 0x1f9e30687d98fa2 0xa3c38d860f0f42) (w 0x48c21a85410c3a 0xd7c1b886108e37 0xa3407082d10b96 0x27a3d0c343067e))) (q (q (w 0x1e863d082e50d8a 0x1f14302471b8e36 0x2d427b47c58fb6 0xd6403684f7815a) (w 0xa8c1ef829b0f96 0x13c42b084ed0a2a 0x12442c9856f0ace 0x48c21781950f8a)) (q (w 0xa3c2a0871b0c3a 0x146c106406d8c1e 0x1f16243861e8a37 0x1b638d828f00da) (w 0xa3413582dd0a51 0x150430e806d067e 0x1b638d842b06f2 0x34406f8219019d)))) (q (q (q (w 0xd7c1b1805b0572 0x48c0368611064e 0x1efa036c71b085e 0x1b2068c61106e2) (w 0xec15d406d8f42 0x121a294c3dd07b6 0x124c30f871b8892 0x48c2a0861d00da)) (q (w 0x1e041ab406d851e 0x9c416741238922 0x4441e487ea8a83 0x874007815f0fba) (w 0xec15d836300c6 0x4441e482ac843b 0x6b4007815f0356 0x111436a821d050e))) (q (q (w 0xec219842b04ce 0xba406f87c6843b 0xec30682bb06c6 0x17ac133821d05ba) (w 0xab61638268843b 0x1c541c183db043a 0xcfa036c28f00da 0x3a43dd421d8506)) (q (w 0x158c2b2853b0d72 0x1bbe37784908bd7 0x1e0630480f70aed 0xb8c24885eb0aed) (w 0x125c30e45eb86de 0x13b415147a18fbe 0xf74248856f09e2 0x1b4308828f0852)))))) (q (q (q (q (q (w 0xa4c04187be8547 0x142c29383350732 0x9c424885690aaa 0x185430985e90c16) (w 0xd5c27b85b08107 0x1b4435c847701de 0x18641d882df0816 0x14542b185650a76)) (q (w 0xb7424885670ac2 0xb743d5861d0c2a 0x183c17680830c1a 0xde4134831705ca) (w 0x10b4243861f0c22 0xa3c13483210546 0xe12041c2e500da 0x40c09942938212))) (q (q (w 0xa8e08483888267 0x4d20afc10502bd 0x41c0d741358206 0xe1608386e4835f) (w 0xa9a1c4c49708c1 0xe4422042a784b6 0x68607f81a08883 0xbea1f8c38f07e1)) (q (w 0x97417b42fb84ba 0xbe612e82f885ef 0x49207ec0fd02a5 0x96413b412581f6) (w 0x9de080837e82a7 0xe021bec10106f9 0xdc435e437f8202 0x118624b86c88703)))) (q (q (q (w 0x1e9a14ec25b0539 0x127c0004477800e 0x12862508000893f 0x42a000c49d0001) (w 0x12fc085449d897a 0x42e260810a897b 0x1472248c56f0921 0x156c00044bf8ab2)) (q (w 0x12f62ad84bc8003 0x1412260c54f09e9 0x146424f44ed8a32 0x98628c8260893f) (w 0x3a250c4ef0941 0x43c00741038206 0x426084800e821f 0x3a082c105001d))) (q (q (w 0x4340074107820e 0x13be2e4800e821b 0x3a278c5ff001d 0x180400744f58c06) (w 0x1e0038116801f 0x45a005c00b022d 0x97c13b400d801a 0x9de12f837c822f)) (q (w 0x45a1bec25f06fd 0xe2c13b41178716 0xdf61c5837c84ef 0xe621bfc3750f59) (w 0xde403c833b0e4a 0x14a42c9860504e2 0xebc0fe81f70c1a 0x1824235846f05ba))))) (q (q (q (q (w 0x124c24a861d0c32 0xc0c17282ed0106 0x187c30a82ff0c1e 0x1b41348321090e) (w 0xb8c3eb4083851e 0x7f616a860c83ef 0x20e04181f783ee 0x18620fec36f03f9)) (q (w 0x142e3d0850585c2 0x11bc09882170709 0xb7414386d5075a 0xc8415d8105085a) (w 0xec1348303060e 0x146609881ae8a2b 0x1b438a82c70a29 0x20c147838307b6))) (q (q (w 0xa3e15085408107 0x102c1f183e50f89 0x145604186170762 0x147630c87ab0c3a) (w 0x149e16e828f0c19 0x10aa2a0c0b50f45 0x1f422a7c0830526 0x13cc37685270f12)) (q (w 0x1854308860f05ca 0x154a2aac61f0926 0xdc423185cb0122 0x14ec29e86c30d7e) (w 0x18641d883e50816 0x15541a1828d05ba 0x111430f861d0926 0x18542a784350892)))) (q (q (q (w 0x20c30b861104d2 0x1ccc293851c8123 0x20c30b84f30dda 0x9a417f860f0642) (w 0x944245451d8c2a 0x153e249861f0c12 0x15561b580ef0b61 0xa8438b83550c12)) (q (w 0x121c30684ff0c3e 0x1eac3de82dd0a4e 0x185428e854f0c3a 0xbb404186170c22) (w 0xbfc172860f0642 0x136a048c2690122 0xb7416f86d101be 0x41c24987dd0c1e))) (q (q (w 0x111415a861f0c3a 0xd7c15e84350892 0x1bec219842b00c6 0xa4c13480910606) (w 0x1c08340918106 0x145430c44ff8016 0x7f4279873305c2 0x187430a86110122)) (q (w 0x145617083c483fb 0x121a0fec1fd0122 0x125c30f861907fe 0xfc306451d8926) (w 0x145430e45278aee 0x7f604881fd0a3a 0xb5430c85eb0c19 0x1bbc147451585c2))))))) (q (q (q (q (q (q (w 0x1834146836f0c1e 0x185c308861505aa 0x1ba2147c0830122 0x145430e451d807e) (w 0x145604886110c2a 0x8ec357853f081d 0xd6c10383d28a9f 0x157438b876708fe)) (q (w 0x153c30386c30f62 0x18341f2836f0542 0xb8c17082d50c32 0x24428a84430c3e) (w 0x10d404186170c22 0xa3e0fe828f05da 0x24430e84970a09 0x187c24a85048a2b))) (q (q (w 0x141604885150886 0xa3a26ac49f09a9 0xcda0fec1fd0a0a 0x832147c4650a12) (w 0x37c3dd44658156 0xb542bb83650c1a 0x2440fe82e3058e 0x7f6165850a8123)) (q (w 0xdfa282c4e103a5 0xc842194509815a 0x124c30e450b885a 0x145622484450c3e) (w 0x1f6205fc0bf01f9 0x6ba07ec269059a 0x103c356823d0476 0x28429d861f07ca)))) (q (q (q (w 0x16c30c85770d86 0xc9c16e82df037a 0x9a40418617085e 0x13ca050c0fd0c1a) (w 0x185c30c878f0a62 0x1d1a2acc2dd0a9f 0xa6c2ac861f05ba 0x20c050861106be)) (q (w 0x28607e860d06f2 0x103c23e85550d59 0x1e6c2aac53b0aba 0x153c361829b0ab3) (w 0xb7c30c857707ca 0x10d422482dd0c3e 0xde407e860d0142 0x28604182690c2e))) (q (q (w 0x156207ec7e704d1 0x15dc1f282d10d86 0xb7416f86190daa 0x1124222861f01fa) (w 0x185c050842b086a 0x286041809104d2 0x1c3426480bf0931 0x9b40b182c504c2)) (q (w 0xd541ad802b04e6 0x119c16783cf07aa 0x13cc36e86ed0a62 0xa842f4860b0c26) (w 0xd2c0428020817f 0x18142a985930b62 0x8f407a80ef0c3a 0xebc356846b0f7e))))) (q (q (q (q (w 0xa7c152840b081e 0x182c309854f07ca 0x14ec25886190bd2 0x1012010c6170d86) (w 0x58e243848b02ea 0x127c05880b90abd 0xd6c28f82730052 0x1bb42338117059e)) (q (w 0x182c27986dd017e 0x106430682a10bd2 0x183c18b83930c2e 0x128c21f861c8163) (w 0xebc09e818b08d6 0x45c205840f0a42 0x1b0c010853b0aaa 0x185c1f285e90c26))) (q (q (w 0x58c2bb861f0c32 0x183c05882dd05be 0xc0c17f83210c22 0xe4c20c80a105da) (w 0x86041809104d2 0xdbc17f82bd0c21 0xd8a04fc60d013e 0xb9426d80a181be)) (q (w 0xbfc17240b1843a 0x8404f80b10606 0x8613480910106 0x27e16f86af081d) (w 0x2d4241851306b1 0x1eda058c22906d6 0xfc3c040b9888a 0x8205fc7e10b96)))) (q (q (q (w 0x1284283402183ee 0x34003872a83ef 0xbb421742618016 0x9ce176836284db) (w 0xb1c1af429f8152 0x149a162c309054b 0x186437482dd05d2 0x1e82172c4970c12)) (q (w 0x20c30c81630806 0x20e01082690a2a 0x20c05c82e50c39 0x7f4048802104d2) (w 0x1e414740218042 0x2460f684628107 0x12042a0841b06ad 0x1574273871703fb))) (q (q (w 0x2d411486c30f62 0x16c40778608851f 0x1d40cf879e85cb 0x164c30285530c0e) (w 0x3d4374823d0476 0x187417284f70c12 0x101a172c0210c36 0xf6c201c3e102de)) (q (w 0x20e0f68082880b 0x106e12180750c09 0xd0c3ee805d0e55 0xbf41af83630072) (w 0x1efa258c269087f 0xb6c3e485930ede 0x13261b180a90922 0x1efc03b856d066d)))))) (q (q (q (q (q (w 0x132417687c90b26 0x1874258860f0f9a 0x136a172c2e50c22 0x182406880e9087e) (w 0x13263f084da8963 0xb9613484b105c9 0xa3c25d841b0c0d 0x982147c0ad06d6)) (q (w 0x121c24583fb0382 0x106e227870108de 0x3bc2c9828f0b61 0x18243f085cb01ea) (w 0x106c30d861f051f 0x1844147861a8963 0x113c0b1428f8042 0x12c4147861f09ef))) (q (q (w 0x3f416e86110042 0x145a010c26905ca 0x12ba147c6c50642 0x27e04f840b04aa) (w 0x187c257c44f090d 0x14ec04f83e307ca 0x186414786170d86 0x9a401080fd05ba)) (q (w 0xa6c1af402185ca 0xacc202409f85da 0xa3e176834281fb 0xb960f3843508dd) (w 0x7f61b580b503f9 0x344134843f0991 0xdac1ab40218042 0x71c22c40d1815a)))) (q (q (q (w 0x14e20e3c487091a 0x18418a44058946 0x9f421fc345067e 0xde4210445984ca) (w 0x132613e83a68963 0x105a289c27d0689 0xbfc1a145158532 0x149e1c182c08a2f)) (q (w 0x10aa29cc38307b5 0xd922a7c44905fe 0xabc1ed45538572 0x9ac1a2455587ea) (w 0x149c132806c8ab3 0xeb414b83a880db 0x157e14483448ab7 0xc4a2b0c295067d))) (q (q (w 0x73c189c36500ca 0x1c0a2b1c267055e 0x15961b1842f0152 0x159e15d80090621) (w 0x71a2b4c2ed0845 0x10d4236456d87fe 0x157e047855e8adf 0xea41d3801d0265)) (q (w 0x164e1fa83da8aef 0x13222d8c3bd074d 0xf041ae44c9877a 0xc4c1af45c984ca) (w 0xfec39a848c8627 0x17ae1fc82688bd3 0x3141b145ff891a 0x180e15787968c03))))) (q (q (q (q (w 0x1816132829906b9 0x181e37b8549083d 0xf0c20b814508e5 0x99c010461387e6) (w 0x1f3c2bb402184ca 0x185e18784328c2b 0x6ba30dc1750915 0x6e403181d90432)) (q (w 0x1d406e41d9885e 0x1ae6164835e8d5b 0x7f235ec4010911 0x99c18941fd8452) (w 0xa0c1d346c981fa 0xaa615483128da3 0xf12372c16f02bd 0x1b12377c265089e))) (q (q (w 0x13dc13447038642 0xaa613382a889ef 0x1b22257c4af04d1 0xfe40e346c98566) (w 0x9e421f470d84d2 0xaac2c9471784ca 0x1c9621b84808b27 0x4761da811d0735)) (q (w 0x122a0e5c1cb08c5 0xc1c13442338466 0x1cae222842a876b 0x6ec0d7473585fe) (w 0x1dbe1dd878c8e8f 0x18023c0c28705a5 0xa0c2a34601861e 0xd14030821c8f13)))) (q (q (q (w 0x1743ca478d8506 0x99c2b6479580ca 0xefc0ff84728adb 0x16c613d85b08f2f) (w 0x14ba3cdc3b10821 0x1e7e05f860d0042 0x18323d0c25508e5 0x12b410740bf817e)) (q (w 0x1e8e16e86188c1b 0x125430f841b09ed 0x14bc16c82dd0c32 0x125c3d1441b85aa) (w 0x1e7c05f841b0c3a 0x106e1c186d4817f 0x186600c80610205 0xf82142c2850689))) (q (q (w 0x8a4241461d8706 0x15e601f85788c3f 0x1c006800b0bdd 0x1dce20c87728f3f) (w 0x1e8e1b2806506bd 0xea23d3c2410b99 0xe0c20147ab824e 0x111c21644038a72)) (q (w 0x1bc28247ad834a 0x1eee11485ae8a0b 0x102a3dec19f0841 0xccc20f473f8e7e) (w 0x1efe1f1840e8667 0x79c20f874103a9 0x1d062358473086a 0x4440b881350301))))))))) (q (q (q (q (q (q (q (q (w 0x18641a241358472 0x12a41cf47c5867e 0x6341e344a983aa 0x17c08347c78222) (w 0x1f2e0df81ae8f93 0xb4a3e6c4330856 0xc2421942bf857e 0x10ac0df84328fa3)) (q (w 0x6bc21947d78612 0x4ca3ebc3090fae 0x4ce1d383ad0286 0x1b961f086e507b5) (w 0xe7a3ecc2830759 0x90400f47df84d6 0x1f9e13e82688fc3 0x107a3f7c2830265))) (q (q (w 0x1cf421147f186f6 0x1fd60cf84228fe7 0x1fde14d83e307bd 0x5f23fcc74d0845) (w 0x67c0e8417d89a6 0x1ff614183448ff7 0x8023ffc2830755 0x11bc38081c104ae)) (q (w 0x1d560cf87549003 0x82a401c3b70751 0x1952111c1970446 0xdb61b6867f0482) (w 0x201600182b70935 0x1222403c37b0841 0x6e427f83fb045a 0x19c2378701070a)))) (q (q (q (w 0x2026221842d0856 0xb261ee82c907c1 0x202e020804f0ae9 0x202c2ea803d0afd) (w 0x178405585c09017 0xfdc1ee480d8c8e 0x1c8c1bf85e0901f 0x1c2c0e847238c62)) (q (w 0x179a385c6310e46 0x12ac205837f092a 0x74426e84df0e66 0x16cc1b5878289bf) (w 0x194a391c62b0c6e 0x1c2c33f872309be 0x41c14383ad0232 0xa6c1d78195056e))) (q (q (w 0xa2c09944df8726 0x198a385c2bb0006 0x1374399840b092a 0x1702391c72303a2) (w 0x1c8c34885e1015a 0xa6c1d7819509be 0xa1c1d681190cfe 0x35c38582b7020e)) (q (w 0x91c122823b0432 0x9a439a83030646 0x79c1768809078a 0xf8c1f082c9101e) (w 0x55c1ee817702ea 0x11bc0dc84ff070a 0x10ac033846b0e02 0x6e62358299085a))))) (q (q (q (q (w 0x174226fc76b0921 0x13d2391c651009e 0x17ca27ac00b000e 0x17ce006800b000e) (w 0x34003800b09dd 0x2c00686f48ed7 0x156c1454783800e 0x204e1c183ac9023)) (q (w 0x205632c82710ca5 0xf7230dc61b090d 0x115a40bc15507f6 0xdec3164457891a) (w 0x9b621a826c8c5b 0x9a240cc3e50bbd 0x1daa171c2e305ce 0x55440742e782de))) (q (q (w 0x10361d8840c9037 0x105a40ec295074d 0xe8419f481f876e 0x203c1d181809043) (w 0x17421d1c41702d6 0x208e200848d0462 0x1742412c039019d 0x113c03448278476)) (q (w 0x20ae22787009053 0x11bc22881c10915 0xa841ac482d88a2 0xcce1998398905f) (w 0xf5c0dc87c30859 0xe0c3f181b89063 0x20ce0a883d08fc7 0x1b9241ac23d0ba1)))) (q (q (q (w 0x4a409381af0012 0x111c3e0876b0253 0x20de1c1842b0866 0x111c41cc7cf0ed5) (w 0xb2c29c483b8706 0x1daa41fc2b7107b 0x100c40481a30fca 0x19c27782b7107e)) (q (w 0xe0c41d842d0f6e 0xaac1da483b850e 0x5bc0ac853909de 0xed613d82871076) (w 0xadc134830709dd 0xe0c1da83e10592 0xea21dac27b050e 0x20dc3b5883b877e))) (q (q (w 0xb24155853907fa 0x10ac222844704d2 0x9ec1438383076a 0xaae155883c876b) (w 0x35a1fec2dd0805 0x82c41ec5af043e 0x1ec43e984e7016a 0xff41f985e1092e)) (q (w 0x1f0401b80330b9e 0xadc29c83e10292 0xc1c2ec867f09de 0x142c0ca83030646) (w 0x4a41d440338706 0x5bc3e0876b0776 0xe0c29c83e10806 0x5d406b85ae8253)))))) (q (q (q (q (q (w 0xf8c20380b102ee 0xb4409443fd8bce 0xcc215844d0892 0x179415582690a16) (w 0xa0c143827b076a 0xd0c14540338706 0x57c093855b0557 0xec01983830ed6)) (q (w 0x15dc14b82aa876b 0x17c1da811102aa 0x1403381a70356 0x57a1dac0330706) (w 0xaea41fc1110492 0x2106019803b058e 0x82c3ddc0d70f75 0x1ec43e984e70152))) (q (q (w 0x20fc3b5816d02d6 0x11240d785e70926 0xc0c215844d064a 0x19cc42082af04d2) (w 0xed427782890502 0x179401983830b9e 0x85c0ca803b0292 0xa2c002831082db)) (q (w 0xa2418684ee876b 0x9a415783b4907f 0x14a418784ee9083 0x20fc42082630502) (w 0xec0b684330a16 0x5b6019838307b2 0x210e18782b909dd 0x17c15545678ace)))) (q (q (q (w 0x203c1e442ab800a 0xa2423b87eb0222 0x113422482ab09de 0xcc15c83030856) (w 0xa54134850b07ba 0xaae1c1816d0592 0x11f423f836b1079 0xc9424986c30aba)) (q (w 0x153c21585e7086a 0xd401c828b05fe 0x176415d836f0006 0xf8c14a82690556) (w 0xe0c0b683dd0592 0x5b62f280330baa 0x153c215844d0251 0xe0c133850b05fe))) (q (q (w 0xc14587110253 0xaae0b685390066 0x20fc09485eb0581 0x5b429c83830512) (w 0xed41fc82c08253 0x100a192c38304d2 0xed613385390826 0xcd428687330815)) (q (w 0xc8c05385910696 0x10ac24b814705da 0xfcc22485e10792 0x5c00d8325076a) (w 0x175c3f5828b075e 0x17641b782ab0252 0xcc2ea826b0706 0x5b429c83e30bca))))) (q (q (q (q (w 0x11342248476802f 0x1c4413383030856 0x14e40b780330516 0x5c1c1816d07c2) (w 0x1dc401b8128814f 0x5b41f08017014e 0x20a00bc2950706 0x5bc41c40838696)) (q (w 0xa042b3853907c2 0x1114019838304c6 0xb9a053c017088e 0x1fac1648539077e) (w 0x20fc05382691082 0x111c22280330706 0x7441b40a7802e 0x5bc3b583bf0752))) (q (q (w 0x4a600b83830a72 0x15dc00e81ab09dd 0xb1c09441478752 0x111c22282690592) (w 0x11fa094c383002e 0x5dc0ba855d0f76 0xf7424a86c307c6 0x51c40d81550bc2)) (q (w 0x173c41c83830222 0x13bc0d6806300b6 0xef413e82810ce6 0x111c05384330252) (w 0x5c0198383086a 0x68c0dc405b8bce 0x4a61c180a7885a 0x10b403387c3035d)))) (q (q (q (w 0x6e20a3c3830856 0x10b409481470352 0x16e00b838300b6 0x1dac1fd86e70e29) (w 0x202421681a30fca 0xf82094c3830886 0x16c0ac83dd1062 0x51e1c180170252)) (q (w 0xef42ad81db08e5 0xb240a3844504d2 0x68c3f2876b02b2 0xe0c00b812900b6) (w 0xef41228614828f 0x6bc3e082c904d2 0xc1c18445088e 0x5c094805b0012))) (q (q (w 0xe0c0a381b9028e 0x9f42b34147802e 0xcc1f082c904d2 0x5c094805b0006) (w 0xe0c0a3850b0866 0xcc0ac88388067 0x16c0a3842d088e 0x5e1c180170252)) (q (w 0xce1fa83b904d1 0xcc1e482630805 0x142c223805b8896 0x4cc3b581a3085a) (w 0xec0ad81590a72 0xe0c1d681430006 0x13ba0a3c0170d82 0x10b40af8067025e))))))) (q (q (q (q (q (q (w 0x56622387ad0856 0x694277812f02bd 0x5b6215842d00ce 0x5640b6844d00b5) (w 0x50c0b783d90ed6 0x5c3608383075a 0x90c0af405b828e 0x209c0af4177825a)) (q (w 0x17420d6c147022a 0x20c2c881db81ea 0x210c18685d70cfe 0x17340d6812f09de) (w 0x179c176849302ee 0x10d4226844b0582 0x4540ac816d0bca 0x51c00b8383075a))) (q (q (w 0x4ca041c05b0a72 0xc841888005106a 0x50c041876b02aa 0xe0c00b83ad0d82) (w 0x5b628c84ee82b3 0x1f140ac417780ce 0x11741de8269055e 0x51c0bb842d0a16)) (q (w 0x11d40ab805b0a72 0xeb40a180830ed6 0x56600b86c10706 0x5b400281ab0265) (w 0x16c246416d875a 0x10cc0ac85e702d6 0x55c0a3815502da 0xeb40a180830ed6)))) (q (q (q (w 0x16e00b86c10706 0xfcc041c2990791 0x1b041d681430252 0xe0c02d83dd002e) (w 0x4b412281ae8253 0x50c0414147822a 0xe0c00b86c1075a 0x9a422281b882ab)) (q (w 0xb2400b86c1077a 0xff20abc38300b6 0x6a42e7816d0072 0xc8c1b685d902ae) (w 0x10ac0a385d70606 0x9a4222850b0e6a 0x125408a8155077a 0xeb436085e1080e))) (q (q (w 0xa6c16483dd002e 0x179c1c1805b07c2 0xb7438541478252 0xd401c80d682ab) (w 0x16bc0aa812f09de 0xc0c2ec867f0162 0x6f421585cf05fe 0x124c0d181a50376)) (q (w 0x17943b5850b089a 0xedc1dc880f0066 0x50c09485e7028e 0xb2400b86c1075a) (w 0xf741f183e10536 0x142a01ac38300b6 0x203c019876b034e 0x5c36083ad0286))))) (q (q (q (q (w 0xd41c1805b07ba 0x994222841a8067 0xb041de82688163 0x10ac3b583fb0162) (w 0xeb40a18067034e 0xb241ee80170d82 0xcc01a838300b6 0x1dac1fd845c806b)) (q (w 0x45422584068163 0x142c13483bd0162 0xb240198035085a 0xeb40a1805b07ba) (w 0x5e1c180170d82 0x13ca019c1e30689 0xbaa01ac37b0d9e 0x11fa02dc26504ce))) (q (q (w 0xa5c14640b18dd6 0xba440540d7867e 0x1f2a0a3c2dd0253 0xd0c215805f03be) (w 0x178a0aac50b05fe 0xfe42464157802e 0x122c22a826882b3 0x5b608a87370596)) (q (w 0x1dda0bbc2df0e89 0x3427f41a3892a 0x69e2498724834b 0x1b4a068c37101a1) (w 0x124c3bf41a9892e 0x25c0028098835b 0x142c22e842c812f 0x1b041c187e88133)))) (q (q (q (w 0x78e1bd839a837b 0xf2214bc2b306c9 0x7ca155c3a90ab6 0x57a0f9c4bd09c6) (w 0xee1ee83db0076 0x1ad20afc229034d 0xb2420342c18566 0x8e424542e787ba)) (q (w 0xc8e40883ac861b 0xd6a192c7330f7d 0x10dc34543358542 0x10d4218436d8d0e) (w 0x7c60f886ca876b 0xff620084570d79 0x1c005800d0211 0x112e00681028863))) (q (q (w 0x118a226c32108b5 0x115c24444558762 0x116e227846e88af 0x15d222ec29908e5) (w 0x1ecc0d344778312 0x9b424041a78926 0x1b0c233855d06ae 0x9c42ea426d8dba)) (q (w 0x178c00b85de86af 0x11f60cf81d2802f 0x842058c0b10841 0xd7c05482ed0fe6) (w 0x1c007421186ca 0x412007c00d0016 0x105a240c00d000e 0x1232236c46d090a)))))) (q (q (q (q (q (w 0x1216227826907fe 0x12241ff845b04d1 0xf0623983c1090a 0x15da1ffc0ab0b79) (w 0xebc2b74485876e 0x15241cd8421097b 0x13a41bd81210d9a 0x121410584f109d6)) (q (w 0x67c0e4817902a2 0x138c11f826089c7 0x17cc10f8757001e 0x1c4c27a81050456) (w 0x2c0038431034a 0xf041178231001a 0x3411e879e801b 0x361e0822f0462))) (q (q (w 0x11b2007c0bd07fd 0xf0400681910786 0x12220c8c257001b 0x94c20b425788d2) (w 0x36006819104ae 0x34209882908d5 0x21403a859e801b 0x94e09083008323)) (q (w 0x95e31081510c5d 0x16ba130c06f0685 0x1752180c0b5017a 0x16d21e0c36f06e2) (w 0x1dc31443ff815a 0x124220bc1910b2a 0x1254279417d82fa 0x11b604281d488d3)))) (q (q (q (w 0x75a271c0ab0d59 0x1dd406844e9833a 0x13ae17987f481a3 0x20ca278c6af0cb9) (w 0xae41f044f587ca 0x45e28f811689ff 0x128a28cc12f0fd9 0xe6a0f4c1eb03d2)) (q (w 0x14c41e845678242 0x167e15987a28adf 0x20ea2dac0bb0931 0x7ec23745eb824e) (w 0x183630684908be7 0x185633982b30cfd 0xf3624183cd06b1 0x1262345c0b900d1))) (q (q (w 0x5240c040818102 0x1af622187008d5f 0x1b2e0dd81bf0915 0x122a2b4c4350ad1) (w 0x89424e46cf8886 0x1b9e24b84548da7 0x742375c23f0ca5 0x75a385c1eb0236)) (q (w 0x2dc2da472581b6 0x47c08d849d0b6b 0x82c1118725044e 0x124425684e10fa6) (w 0xf407b85808447 0x20603d80808e4b 0x194c2eb87250c1d 0x46c011460f8dd6))))) (q (q (q (q (w 0x1bae0a5814f023e 0x207a26fc15109bd 0x12fc13b472587c6 0x90430744bf893a) (w 0xe0c404460f8ca6 0x124021849e8e6b 0x1dae03381ae8e6f 0x42a3b8c4170bad)) (q (w 0xdc1b247778e6e 0xacc372877f87c2 0x5a40b983de8f3f 0x5ce0a8820a82d3) (w 0xfc23d6c37b0849 0x11442454405880a 0x1eee16886d48f67 0x68230bc1ab0c2d))) (q (q (w 0xfc32841a189aa 0x96412e833a89ab 0x3fc02a81a08f7f 0x686138854480ab) (w 0x109e21384290371 0x10a60ba8171103d 0x16323e0c03d0b0d 0xf42b947c3807a)) (q (w 0x1f961df83aa8f97 0x16623f4c03d0b15 0x1e42c847798ef2 0x15f2194c329082e) (w 0x13c2f14137826e 0x120600584808fdb 0x17ca3f9c03d0b11 0xf42be445188a2)))) (q (q (q (w 0x14fc20845f38ba2 0x1fd615c83de8a7f 0x146a408c03d0af5 0xedc239481b832a) (w 0x20c60df81a4904f 0xe1241ac19f0a35 0x19e215842d00ce 0x1e0a0fac4b903e9)) (q (w 0x1c8c30441ff83fe 0xd9e1768366870b 0x78a25cc1510f71 0x8c41fe46098242) (w 0x11de23b85e08f73 0x1e0a41bc7c10bc1 0xfcc3b74235846a 0x20e602786508edf))) (q (q (w 0x1ee241dc1a50e25 0xfcc01d47b9822a 0x20fe04186d0907b 0xa0c10e8321087d) (w 0x5760ae83e0887f 0x112e00580070895 0x16f229fc3b10a7d 0xf822dec7930702)) (q (w 0xe424d4841820a 0x13c60bc84f09087 0x1ee2194c1c90651 0x125c20647b9801a) (w 0xff608a83fc881b 0x1012375c0ff0dd5 0x3fc011438f871e 0x3fe1b7882e8047)))))))) (q (q (q (q (q (q (q (w 0x12021b7c44902c5 0xd5c2ee416f82de 0x1016055881086af 0x2fa3dfc7bf0ccd) (w 0x13ec0a948118492 0x13ee184828c82a7 0x1b443ec8143107d 0x20be184835e8da3)) (q (w 0x57a232c22908c9 0xfc2bd415f86d6 0x164401f8570907f 0xc0400785d8908b) (w 0xb9e08282e6801f 0x13fa180c0c706c9 0xbfc217484782b6 0x195419a86509093))) (q (q (w 0xbcc3d643358cb6 0x1d5c0b583fc8f5b 0xfdc3e3484b907a 0x1d5c0b5883c8f8f) (w 0x205640a8650909b 0x10ca427c1c10471 0x14ba031c06300ca 0x186c18640658606)) (q (w 0x177c1ba8682861b 0x1be637c84f68d07 0xf042ec83770ce9 0x19d6069848a8783) (w 0xcca428c23d003d 0x1c9a195c32b065a 0xddc33b432d9016 0xddc2ce43338bc2)))) (q (q (q (w 0xdc42ee46778b22 0xdc42f3468d8d1a 0xddc2fc46978d2e 0xddc33e45f989de) (w 0xdc42fe467d8bce 0xdc42f045fd89de 0xdc42e547278d22 0x112442445cb8c22)) (q (w 0x16841b885908c23 0x214e22283c49093 0x13ba28bc5170a5d 0x1772277c5fb06ea) (w 0x17822fdc68106ea 0x1fc2340c68506ea 0x11842a883310dae 0x1cbc26b832b0712))) (q (q (w 0x1a241ba83b10bc6 0x1bc43b481628657 0x2433f86730552 0xe2606683648663) (w 0xd7a195c32b0d05 0xdc42ef4461894a 0xdc42c144a58d1e 0xac6158835e8b07)) (q (w 0x1a162f183770cf1 0x178a347c2fd0519 0x14ba349c69306e2 0x14b420548558dde) (w 0x1fc2296c48f079e 0x1cfe24783e50e7e 0x1c9c0c4858308ed 0xc9619283de8b07))))) (q (q (q (q (w 0x173a3f8c60505d5 0xaf231ec63d06ee 0xddc2ba42b18562 0xae41af457f8afe) (w 0xbf42974857857a 0x11dc1ba858090b3 0x173a2c0c6810312 0x189a31fc63f06ea)) (q (w 0xdde42885cd06ee 0x2fa152c2a50579 0x2176405885b847e 0xa9417e82e3003e) (w 0x8ec00f485f8ce6 0x215c02e85f890c3 0x1f741a185f986c6 0x19cc170806905fa))) (q (q (w 0xd0c0e785f890c7 0xf7a2fcc6730fba 0xb1c16582110292 0x219607a801e8423) (w 0x19de1bb81ed0cee 0x9a42a585050dc5 0x10dc0cf82110a4a 0x18f4122832c8a0b)) (q (w 0x19ec33b8505065b 0xb8c17683770d0a 0x19cc42f85f905fa 0x152e077801e8a0b) (w 0xf7c01b821b019e 0x1fc416382cb0dbe 0xc2c17e82e30a0a 0x217c33988630bf2)))) (q (q (q (w 0x40425f421b88ea 0x62c1c683b10872 0x102c2118425027a 0x1364399874d081e) (w 0x1b8c037847d09ba 0x71c386867707c6 0x19cc1e5848f0cf6 0xddc0cf82e30afe)) (q (w 0x1d64108418b8d0a 0x10d43a942118596 0x1bc23581e708fa 0x9a4371829908ba) (w 0x1a140cf818b0422 0xbb4431833306ee 0x86c33e85f905fa 0xb8c196867310be))) (q (q (w 0x19cc42f85f905fa 0x122c115801e8317 0x14f435f8463086a 0x21942c84211891e) (w 0x17343aa821b83da 0x18a2196c85106ea 0xcce42885cd06ea 0x178a1bbc3750bc5)) (q (w 0x183c31f8375065a 0xf941bd852c865b 0x2164230818a871b 0x10dc1bb44238316) (w 0xd7a1b6c6ff06da 0xb7415182d90f76 0xe2427743778316 0x1b541c4c28705a2)))))) (q (q (q (q (q (w 0x14bc16c8377060a 0x62c21182dd0546 0xe3404f873e86ef 0x1a0419583b10d0e) (w 0xdb437f818b05ba 0x27e21186830d12 0x27c2fd83770659 0x27e21186890dfe)) (q (w 0x1e8c19683890ea1 0xe1c0c584230c2a 0xb74344809f0d92 0x27e21186ff0316) (w 0xdd40a886e9003d 0x2184195c60f0c7e 0x102c29d873907a6 0xa6c16883a7075e))) (q (q (w 0x1a041f2848f06be 0x95400f432d85ba 0xc143b4836d88de 0x27c37f852f065a) (w 0x62c21186830546 0x12b41148764865b 0x1e3c07785330b5e 0xdd42f1872f003e)) (q (w 0x1a0c199860f0c7e 0xd7c054829b10c2 0x1bfc16e868106c6 0x108c19685fb0316) (w 0xc143b483c486ef 0xb7416c832d06ee 0x27c211818b0a5e 0xc14381836c860b)))) (q (q (q (w 0x27e0c5852f013e 0xc9c21a821b065d 0x67c2a580cf00b2 0x183c31f83750bc6) (w 0x108c344852f0666 0xc8443083630316 0x14bc16a833102c6 0x62c211809f05ba)) (q (w 0x1d9439e842480b3 0x1d2c2f18379033e 0x183c31f80cf06ea 0x34c10a80a90666) (w 0xd94176848b043e 0x1b1438180d38f46 0x108c29780590c2a 0x1b1202cc09f0316))) (q (q (w 0x13dc227861501a6 0x108c297809f00b2 0x62c16e82d905aa 0x17341b8862a80b3) (w 0x72c403409f90a2 0x1aec36b86bf0736 0xdec205853b0a7a 0x1b441f2868d0762)) (q (w 0x129415182dd0e4e 0x27c1e0867f091e 0x1643498695086e 0x19041b885ce81a7) (w 0x21241d780908317 0x17f43e286e10756 0x1e34141809f091e 0x15443c4867f0782))))) (q (q (q (q (w 0xde4176841f0dae 0x1a4c33f86d1043a 0x24602c83c10d2a 0x27c0f688651091) (w 0x172c11f801e8397 0x1ccc2088583042b 0x123c0e584630aae 0xb7c048868d0762)) (q (w 0x1a4c34b843701a6 0xf0416e87270d2a 0x28c04a409180b2 0x1f641a2846f0032) (w 0x2144141843f0f1a 0x62a069c67f0782 0x12a409085cb048a 0x11cc0f3874f033e))) (q (q (w 0x1bc1358523075e 0x10d41908343067e 0x34c34683c506f6 0x123c25282a307ca) (w 0x181434b809f0d26 0xf0433f852f0e4e 0x19fc21f836c8437 0x52419242838782)) (q (w 0x160c0ea84cf09ba 0x1c9c04f848f0242 0xb442fb43058d1a 0xe1c1e28321067e) (w 0xb74297821b0506 0xf0433f80910c0a 0x1adc3d2409180b2 0xc8423185510d76)))) (q (q (q (w 0x14bc2478163086a 0xdec04882d50396 0x1a341d88693094a 0x1a54151867f0da2) (w 0x1641e082dd0e4e 0x86c06988548437 0x2441e082a305ba 0xf5c3be40d380b2)) (q (w 0xb74368843f090e 0xf04048867f01a6 0x1d6c105421b80b2 0x62c231819f086a) (w 0x14f410884ad0d7e 0xf8c0a4840b0a86 0x1a4c24783db07c2 0xec41c381cb013e))) (q (q (w 0x1c9c34a821b0d1a 0xf0404880d305ba 0x94400f40d380b2 0xb4419f83210916) (w 0x24433f852f01a6 0x2152069c0590782 0x24416e80d30506 0xa9202cc0590782)) (q (w 0x24602c830908c2 0x7c2c0823f09b5 0x123c39c853b081e 0x864285401f8d02) (w 0x1e3c1e983790656 0xa6c34083e5003e 0x14bc181836306be 0x19cc16e805905be))))))) (q (q (q (q (q (q (w 0x7e04886830dfe 0x14ba069c3290ee1 0x62e16e82d506de 0x16400f80910ce6) (w 0xc2436285f8803f 0x1b12048c01f00b2 0x7c048867300ca 0x6541da401f80b2)) (q (w 0x72c24781d308c6 0x150c29e84e10d7e 0xf9434a83b10816 0x1a5c346829310a6) (w 0xbfc1b7806f043a 0xb5429785170e4e 0x123c25282dd05b2 0x7c33f809f0782))) (q (q (w 0x72c34a406580b2 0x14bc17f821d10a6 0xf0416e82d90cfe 0x852048c01f00b2) (w 0x8741688091060a 0x145c17f806f067e 0x19416e82df0a5e 0x16400f867f0782)) (q (w 0x42408682e6803f 0x196065855280b3 0x1882048c7e70d55 0x27e31785b30e76) (w 0xa3200fc7e1003d 0x11ca086c0b905fe 0x1f3c1db84530402 0x9cc29241cb8f6e)))) (q (q (q (w 0x8563bc86228423 0x9b210cc03f0ae5 0x86e05a801f1036 0x1744136c03f0af9) (w 0x2042152c6510507 0x8a410d42e7809e 0xc1624a865c8437 0xc9623583a10855)) (q (w 0x1972194c8190bc1 0x7c361432b8e42 0x8543ea8622865b 0x1c1406e432f803e) (w 0xfcc28a4331803e 0x179424b85e08667 0x1a7c24b869c86db 0x49e09387e486df))) (q (q (w 0xdc6144812f0759 0x1c8a182c3050cc5 0x7c0914375848e 0xdde1f9848c8247) (w 0x15021c4c4311075 0x3720afc15f09ca 0x7c1ac40dd803e 0xd5600f835486b3)) (q (w 0xcea19cc01f0671 0x7c19b433b803e 0xd6e00f835a866f 0x6b2167c01f059d) (w 0x7c3c941ad803e 0xe8600f87d4871b 0x1b1a1d3c01f0fb5 0x7c24843b5803e))))) (q (q (q (q (w 0xf4e00f86f68783 0x1b7220fc01f0f61 0x7c2794423803e 0x114e00f87d2887f) (w 0x7f2230c01f0975 0x7c01a41fd803e 0x123e00f8606806b 0x1ab20d4c01f0351)) (q (w 0x7c0d34491803e 0x129600f851a834f 0x11a2254c01f09c5 0x7c1e64469803e) (w 0x12ee00f84de879b 0x5f2111c01f0445 0x7c306417d803e 0x133e00f8834897f))) (q (q (w 0xbba26cc01f0b79 0x7c3df42ef803e 0xcd600f833489b7 0x1eba26ec01f0a7d) (w 0x10428e401f803e 0x19e417485890cbe 0x143c19c44df85ba 0x105c06985cc89c7)) (q (w 0x188c0fc859881a7 0x140220bc08500ee 0x862272c069088a 0xcec28882db0a12) (w 0x3e4052832705da 0x1140258054814b 0xe0406e856b0d62 0x143416d84e10d9a)))) (q (q (q (w 0xc9c176833b0a22 0x3ac10081b10386 0x9c40f38623014a 0xe0441f40558ba2) (w 0xe2c009829c814b 0xe7416782f50692 0xcec19c86b30732 0x12dc383877b0dda)) (q (w 0x90c2cc80a5096a 0x174420b805503f2 0xebc2378701062e 0x156138844508d6) (w 0x94c052c24d017d 0x1664125862300f2 0x79c1d7805501ca 0x9c423582e908de))) (q (q (w 0x194c32880b90cb2 0xb74086844509ca 0x15626f806904ca 0x195418181d906c5) (w 0x1a4222846f00aa 0x2fa02ac4df09ca 0x8a40b940b9826e 0x198c32d85b70c72)) (q (w 0x436384833a81f3 0x2fc07b82dd1015 0x14a20b9c241047e 0xffa0d8c2e10826) (w 0x2fa0e1c0dd0702 0x71410041d9848a 0x80607987f283f3 0x198a10cc15108a5)))))) (q (q (q (q (w 0xbcc0914253886e 0xa763ba835a8247 0x135417ac2dd0609 0xc5e18282e90afa) (w 0x174405cc24d0171 0xc1417482f5062e 0x2fc01e85d085eb 0xc5e16e832a860b)) (q (w 0x1e0a1a4c6f306fd 0x1c04237861b0382 0x14bc17a844f0916 0x1e43114317862e) (w 0xc5c32843998b32 0xb8e171826c87ff 0x105e2db80ed04d9 0x16c24580f31001))) (q (q (w 0xcac18b82e3089e 0x75a02dc2e705ea 0xc5c05c42e3833e 0x16e02d85d101ce) (w 0x9b205cc0d708d5 0x16c06485d105d2 0x1f3c30982a280b7 0xffa064c3c30e3e)) (q (w 0x70c320405b80b6 0xb1c29441c389b2 0x15241e9426d87b6 0xb7432842f58842) (w 0xcae40e87ea862f 0xcda1e1c733087d 0x86a1ffc34b00ee 0x143c19d421b86d6)))) (w 0x13663fc841e89ab 0x26fc0ad0921 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,139104932995265),(7,981871590654828571),(11,1040418382992457758),(15,576510784042164246),(16,117109666349102),(17,2028404386284037923462673126735878),(18,1053968769527734371),(25,118210789040295),(26,4722884455657577693222),(29,8707921672960638042284),(42,16712081522),(44,9298240006262598221958),(45,1572993),(49,133605830647955),(50,129207314407563),(51,9003105606937009922230),(52,1974484),(53,16980475965),(54,623996742166823858300951838766),(64,117570471175457090184601610),(65,136355549880488),(70,968389382498336903),(72,8966158071747718054092),(75,963870386419859607),(76,9298276039463032750258),(79,6369256027706776000641441565368346),(80,14698561695),(82,1302574),(83,9187577560622870315189),(88,316950433269082905973854011442),(92,9187577553474702426318),(95,1425454),(100,1139547611097522345),(104,10588994098295986184221),(105,963870386419859479),(107,1049465171444646094),(110,157232243359766),(124,777502515631795554164232568879),(126,76171182131347190535807180),(127,12765628834750780792858),(129,91819019944070),(130,94018043199622),(131,98416089710726),(132,124804368777350),(133,14905419600110310195234),(134,1292580927314640918),(135,99515601338502),(139,222109000056931),(142,13208413748962376736809),(145,4722884447410435317786),(146,10847144907794660253702),(147,1121523314097250473),(148,132504976867375),(153,8523413684433464967302),(154,38219199569457789082617262005680308358),(155,113262583742511),(163,16174530607),(169,15052930516600733884422),(170,1094498968695120058),(171,1058472916629209118),(172,139103993176252),(174,1058470170803527819),(175,37783396492986988307562525),(177,1139544862251368652),(180,129206173704365),(182,1080994216120123573),(183,130304208887976),(185,1974465),(187,932345190101205023),(190,576487143736950822),(197,139104530284751),(200,963853886832238615),(201,8855301946026721869968),(208,108202661326189092844003375),(209,1657393389933256752),(210,98968060395688),(211,563016481593065532),(212,544999334170386520),(214,563016481593032760),(215,837769598330101906),(216,8892389117548708970702),(220,9187577560622870315190),(222,73450914556265487358607560),(225,10552519497145680912406),(227,1139547061408858324),(229,616566985868164850988013240472),(231,129207314825421),(236,1531950),(237,10604453918),(241,13208386729564038815782),(244,123617129618052973334986786),(248,164713282643592123120496281013406914592793),(249,247605237042488134778759692312),(250,297135834677144667480610062360),(251,12507189738243388162054),(252,9039769388963176186008),(254,7708172398800220013494626989596701),(255,9187343341552718413977),(256,1089955230113980447),(260,7505387856700126030729720984199195),(264,111833718681880553656836146),(266,1116998272919207993),(268,4722848400468722704410),(269,8965694149300729634845),(270,127008023134415),(273,174245343079359018887799839951105105870879),(281,139104597057693),(282,9334917296340881178781),(297,1135012667334762611),(299,8633913996085943459883),(304,14430126103),(310,1062978719844090062),(313,14698102867),(315,194620672491619),(321,105563720646735),(322,118211392749703),(326,1035946125889749192),(327,14429634643),(329,15705358563),(331,129207314800794),(334,1292583126337929242),(335,14697521179),(337,16242262243),(338,113262583857296),(339,12175256455500821782538),(340,1089991520709894349),(341,9150666051479267508390),(342,14228742344),(344,1053962723422486667),(350,1053962723422486732),(351,1053962173465280650),(352,129207314800841),(354,133605361377485),(356,129207784546474),(359,183623744045126),(363,14228775057),(365,3547423),(369,11437499272096353927190),(370,16711065657),(371,12281569311),(375,576527279736946744),(378,576524531696156722),(379,12470404365078758055954),(380,12470512451469814947858),(381,12470512453668838203410),(384,120410080518283),(386,105564794503185),(390,9335151485171711508636),(393,1089991520709935306),(395,16174809166),(401,8523413693231168536710),(402,9187577560622601748679),(404,8855491084563197567006),(405,1044962122311319758),(406,3383424),(407,74960485185570016955088918),(408,2066283055127776673814),(409,1139543212648112304),(410,104580717454789901032243226),(411,1540279456911474710),(412,1540279456911376406),(413,1540278906820018198),(416,14228750535),(420,1418681715068755994),(426,1558296054712647754),(427,8486430102296889712670),(428,1558296054712582170),(429,1558295504352788506),(430,1135044011537268948),(435,120410080493651),(436,118211728728214),(438,1117024659587473438),(439,1117024664419311718),(440,1040455773166362759),(441,133605361377430),(442,113262584094767),(443,139104396075196),(446,194621209395299),(447,1288077325875011610),(448,1288079525166702614),(450,113262583988382),(451,16242229475),(452,9335174031206992150696),(454,1288061931101593622),(455,307042983687456028022492430370),(460,864791194214522903),(464,576491542320398358),(465,596758434229920705695758803117),(467,4722911466257004249113),(474,576527280542253112),(480,3539072),(481,3022976),(482,1121530463741853896),(483,9150670557827942449320),(486,63145347830456800377835441619514777626),(489,3440768),(504,13429788193594314162220),(510,9335169527061702738093),(511,12618117929806504124441),(513,76171292834334579537576138),(514,6862837339606898417691),(518,13577348635934797389872),(523,105558418120732),(525,74962367014719950362837190),(527,3408000),(529,3506304),(531,9187573052623585460403),(532,1121528813870096557),(536,124806650757288),(543,3473536),(544,13724936103172250435636),(549,98967590600871),(550,1135041812513841332),(552,139104932503705),(553,576493191252230170),(554,113643749955257346237980728),(555,9335169527061367193780),(556,1089998118048161993),(557,139104932765880),(558,16711753912),(560,70370824765462),(562,11585118260681968443421),(563,3514715),(564,28455182449),(566,11437373169657520111647),(571,8855148803289835233310),(574,11437499272096421175318),(576,98967590625448),(578,75264524642109965081100456),(583,576524531696156754),(584,1288059732078313497),(588,14351864145614343323654),(589,1035945575932575878),(590,14315123789751604543522),(591,14942159955973048975366),(592,15089733908562725388294),(593,15089887040847405711394),(594,576493741612089370),(595,3449143),(596,10551803352778528759833),(597,3514655),(598,3547451),(599,1139547610761756872),(600,1666456664482406450),(604,94904624852840169098043423),(605,4722848401019082522671),(606,136901546647657),(607,576493741612023834),(608,14647165200672710262850),(609,139104933011640),(612,1121523315976626377),(613,12886204462),(614,864776898751209531),(615,4722884429816101527578),(616,3481903),(617,3547439),(618,1932092074401251350),(619,9298275992726473170974),(620,576524531696025650),(621,188030850195478),(622,576527280341049392),(623,10551947467966604615705),(624,3547447),(625,1932092624492609558),(627,3416379),(628,11437247068317056942099),(629,111829918476942290041921591),(630,3318099),(632,1080969473349263407),(634,109412398870107956040917039),(635,9335174029561348849864),(636,15052993570294320398402),(637,8966153568148090634440),(639,1058470171944239243),(641,3187027),(645,133605831123122),(647,3514711),(649,127008023060630),(650,132506990485680),(651,133605092876438),(652,1040455772629491847),(658,13651153631026661179442),(659,76171477315286115515269330),(660,8707921672962785788108),(663,1736911),(664,3481963),(668,1094504467595583690),(672,11585118278274758623261),(674,13208332681418425950255),(675,129206509420683),(676,3449203),(679,1139544311555875029),(682,1085496717980950733),(684,14429634631),(685,127008761258150),(687,127008022716551),(688,14430126281),(689,1090000317138518221),(690,94909679945351480543248443),(691,13208337187768711438383),(692,1666466566462398514),(693,11437373169657520209951),(694,1139547061408899277),(695,1914089222441812010),(699,8560329705972183711912),(700,819734302320672799),(713,1085496717980852429),(719,129207314800787),(728,1121523315976560841),(730,117570471193471488694116358),(740,1135044011537342665),(756,139103993151661),(757,1121523315976298665),(759,819735405792378934),(761,105563720646703),(767,1139539912569716924),(768,133605360902291),(769,1139539913509396685),(772,108203104088588605979025455),(775,1753174),(776,1139544310817661106),(779,1094498968963309715),(780,116009685147786),(781,16980541613),(782,1094503917571096746),(783,114852675792881974466011165),(790,8486321992267675230262),(826,139104596762779),(837,136905507086567),(839,8486488680436583743688),(853,133605361377478),(855,96768768655403),(858,13893189833),(860,130306826453197),(862,139104933011625),(864,1094503917638443206),(866,129207314825423),(869,16980025523),(870,3481959),(871,139104933011644),(872,9150666051479267893455),(873,960671695881713977011655163933),(876,129758144512043),(877,11142297321521979711530),(879,129207314784410),(882,8670987639222433071242),(883,13872496542763753201720),(884,12952387614),(885,247607957310063223079140941863),(886,3481935),(887,1139547611030405333),(888,120410617798795),(890,105562915291270),(892,626472924366164547868888203418),(893,133605361361050),(894,14228652110),(896,16712106153),(897,1103511116020621519),(899,3449175),(901,11437526291494759424041),(902,9335169527061300281544),(903,120410952876179),(904,15906537672),(905,1139547611231699122),(906,1094504467595583658),(907,1089990971021189321),(908,1134993976173994014),(909,139104530301141),(910,139104932995256),(911,139104933011688),(913,113262583857199),(914,1121528813869989997),(916,13208413754460270542886),(917,1121529913046376658),(918,8633787858466026315806),(920,8486340030308973068315),(921,3481969),(922,9335174031210683621558),(923,14942159963120948469778),(928,616564261504849560192244039702),(929,819734300642893855),(930,819750799357165599),(931,851282596369686674),(932,2028404384168011861222355525255174),(934,3416435),(936,129207314800838),(939,1139543212648317098),(941,16980541501),(942,16979501117),(943,139104597450987),(944,13651108582383788974135),(945,16980476085),(946,11585073225236054728730),(947,3416427),(948,1103514963975757970),(949,950361788171845811),(950,139104932765884),(951,9335137998015349399721),(953,124807925784691),(955,2028404384168122559704495900844050),(957,3449191),(958,127008023109834),(959,1058470171944501387),(960,127007486197895),(962,15503794342),(963,1099011915513651410),(965,131955691208861),(966,127008023109779),(967,13356005721448725102666),(968,139104933011692),(970,1040449725315375251),(971,136904701190297),(972,1139539913509298381),(973,13577380165530571038768),(974,1292563883072307222),(975,8670987648569691291822),(976,16712007873),(977,14698496147),(978,13208413754460270772294),(979,106115086336030),(980,1085494518957400233),(981,1044962122311000233),(982,111829881547431942942285874),(985,139104932561077),(986,15200693646216236204092),(987,136905574195431),(988,1139543762806513837),(990,13651113095330338922551),(992,1080943082922696735),(993,1134986279256449055),(994,118210788909194),(995,9150670557278186627245),(996,98416425255046),(997,702640709861367836),(998,8966135548799832473746),(999,136904701657257),(1000,1094498968963571890),(1003,73450582456316567458594962),(1004,1040455773166624934),(1006,14430126215),(1007,1612398074918617126),(1009,9187577560622870356153),(1012,1116971880478531615),(1014,1089957978893312047),(1015,69823804979453883109982342),(1018,1062978719373934731),(1019,129204025663563),(1021,11437499272096421175334),(1022,127008023109782),(1023,1044962121573064870),(1024,1121530460318908568),(1025,1121528813870399654),(1026,1058472370632253579),(1028,9335174031210683580598),(1029,113260302041135),(1030,8855274911783164182555),(1031,1085496717980573866),(1032,1499182),(1033,1094503917571063974),(1034,1035945575865385031),(1035,1139539913509036205),(1039,1121528814205984944),(1040,1049465722005807314),(1041,1139543208487010334),(1042,7490215850328657715346),(1043,136905372786872),(1044,139104933028081),(1045,139104932765865),(1046,16980582581),(1047,133605361377482),(1048,134702188298408),(1049,13355929156955920621615),(1051,1080950781652107311),(1052,113262582947871),(1054,76473450479738993033724076),(1056,8670987639219748421766),(1057,8486466158036507517062),(1058,711652313672572952),(1059,1058470171944280203),(1061,626472622208528154501192302766),(1062,76473450479738993235148974),(1063,7084401006901038776476),(1065,9187573055373639852232),(1066,1139547611030405327),(1067,986403780941152395),(1068,120410953375951),(1069,1581102),(1070,113262650966160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ca272c05b0845 0x10fa0fcc46b03f2 0xcb43da446b8a62 0x14ba277c3e5092a) (w 0x1792279c48b089e 0x5343a445018e32 0x1184107802b0022 0x108a015c41f09ce)) (q (w 0xd8a271c27109c6 0x107a282c35f104a 0x11ac1ea450980b6 0x44420083c687ab) (w 0x11ae0cf8452878f 0xbea068c0d109bd 0xcee19c833b0632 0x5ae246816b07b9))) (q (q (w 0x212a1eec2410cbd 0x15435344df870e 0x15624a84930d42 0x1fb222ec25508b9) (w 0x143611f80bf07ba 0x178c25482010b51 0x8f4319864907ba 0xb6c32f823f017e)) (q (w 0x3bc2e142018782 0x8a100c65f0402 0x1bac10782250086 0x74c0ea811b023e) (w 0x19bc00686a703da 0x1d411f80bf0d32 0x129c25984e70156 0x3d42d484a9096a)))) (q (q (q (w 0x8f431983dd0bc6 0x13ca0e9c0ef0b86 0x1a9c297844f1002 0x3d40e986a1092e) (w 0x8f410080550d52 0x192432f850d0cf2 0x74e159877e80ab 0xbd2100c075003d)) (q (w 0xc8418a42f586f6 0x1e419c431588de 0xf7600188428673 0x1782259c2c705a5) (w 0x1704323838d01d2 0x143601e836c89e7 0x140407b84930fd1 0x3a428087c301d2))) (q (q (w 0x125c3e0449381ee 0xb7c2be45018fd2 0x197c3d686548a23 0x146e32d86590ca6) (w 0x196c32c82f50cbd 0x4bc2ad42f580b6 0x147617e8362825f 0x148e2248303085d)) (q (w 0x10aa02ac23b00a9 0x3418b44438886 0x5ce0b9805a862f 0x215a158c6f10561) (w 0x994429452d8de2 0x137624b84dc8a67 0x6c2197c05b065d 0x1ad438841b185ba))))) (q (q (q (q (w 0x162c24b85868a7b 0x171424b85c08a7f 0x191c24b864a8a87 0xc9622283248a97) (w 0x19521fac3f504d9 0x12ac2e886390702 0x5d43c845538846 0x84c24541758d9e)) (q (w 0xcfc14a82690892 0xf6c0b783e08aaf 0xd3c0f781f082df 0xad418041ef869a) (w 0xc06176833683e3 0x10ca053c447014d 0xd8c3e4805d0212 0xc243ee82b90686))) (q (q (w 0x29c0b74337905e 0x34c1a584e2814f 0x57a1a6c5910bae 0x14041b6415f833e) (w 0x19643cd8660869f 0x12fa1f0c05b0cba 0x1d74275444782a2 0x139e3a684e70eca)) (q (w 0x15fe1f9871b00d1 0x1606135841b1029 0xa8421f8531079d 0xa8602d86550cb6) (w 0x160e2f2834b0b21 0x16262d9823d0b6d 0x13c40d1458b83da 0x162c2c741a38cba)))) (q (q (q (w 0x16a620c85c88b17 0xe6a03fc07f09d1 0x5aa09fc13f0276 0x7041c4416b87f6) (w 0xe2636784c30d7a 0x156a031c38300c5 0x13a61c1827d0f8a 0x11ba1fac55507e9)) (q (w 0x18b4317406780ce 0x170e0a886da8b7b 0x13c20bac1750711 0x1b121c4c2df05ba) (w 0x2f41ad44f18606 0x92c124830486b7 0xc1611e82df0afa 0x2321e1c3c30821))) (q (q (w 0x44c0c940938126 0x172607a85b68327 0xfc08c87ff0b71 0x16bc2b9807503aa) (w 0x13842db80e901ee 0xebc22a85bf0782 0x125c196855108c6 0x163c1a585bb086e)) (q (w 0x17142e4858b035a 0x1cdc08b41ad8b12 0x1dda08bc1510db6 0x13d408b8185030e) (w 0x4cc19e87cc822f 0x112c218880288ab 0x1fbc00c828489eb 0x158414642858fb2)))))) (q (q (q (q (q (w 0x9a4192833e851b 0x12440f6879c864b 0x124011449180ea 0x15602a865e8ac3) (w 0xce22b9c1ed03a9 0xb7419543398696 0x11e42104589876e 0x16e605a85b68b17)) (q (w 0x1092104c29b0411 0x1264260819b05e2 0xfc41c785350a6e 0x540b3813d0812) (w 0x78c0be8291005a 0x107c3a6843f0d9a 0x561bd83d50586 0xb602a83090ac9))) (q (q (w 0x13ba09ec0e91089 0x8ec2cc4167886e 0x3a4422859c8337 0x78e2cc82dd01ee) (w 0xb7403482ff0519 0x3dc09e428d80aa 0x17c0ef81ae827b 0xbfc36583430aae)) (q (w 0x77e03482e10c22 0x4f62ce813d0b31 0xa4624a82290949 0x14cc2d68055033e) (w 0x8f42ca85a710aa 0x3a42c880ab0a5e 0x78c09e80ef0b1e 0xb0e0cd85970b32)))) (q (q (q (w 0x12d40f384a708f9 0xbfc0e1831500aa 0x1ff410e806f05fa 0x3a42c882c30f1a) (w 0x165409e852f01de 0x66c2cb8599047a 0x168400f85908387 0x87403782fd01d2)) (q (w 0x66c2cb852f0ffa 0x16ac0f185a7092e 0x4f609e85990386 0x3dc2b8818910b5) (w 0xec4196853b0822 0x169c24b813d0b46 0x16640e185ab03c6 0x133c1a984d8827b))) (q (q (w 0x62621b819f034e 0x1520cdc81300a9 0x54411141a79012 0x65c0ce81168387) (w 0x70c2698531033e 0x15208bc3c1087e 0xa7c26c41978fa2 0x11820e1c19f08d6)) (q (w 0x16a0f1c7cb080a 0x12542c342238482 0x12542f042c38b1a 0xb0e161803d0bce) (w 0x8f431884970c69 0x1d409e42f180b6 0x3a407b82c2827b 0xe3e219805486a7))))) (q (q (q (q (w 0x16c16e82410251 0xde420e838e8253 0xb2c27b43f185da 0x4a402d848d08ba) (w 0x14fa202c05b04a2 0x101402d803d01ee 0x88c1b644118252 0x101609484050822)) (q (w 0x4a4202835300b5 0x1e841de85fe8253 0x4a412a825108b6 0x3a407b82c300b6) (w 0xb0a1a9c17300b6 0x3dc074817310aa 0x3dc405835300b6 0x16a0b9c05b01d2))) (q (q (w 0xd4e0b982c38926 0x16c07b83770a01 0x101602d822f0252 0x88e111837706d9) (w 0x88a208c4970b4d 0x8bc0b98129080a 0xd3a111c35300b6 0x5cc02d824101ee)) (q (w 0x10c411d883c845f 0xd3e094817900b6 0x8bc1a7823106ed 0xb0c111812900b6) (w 0x10442d5422382e6 0x14fc120850c845f 0x88c1a9876f02e6 0x16c07b805b0252)))) (q (q (q (w 0x53c0a585608587 0x10c0c280228297 0x1a6c0a586db0092 0x7b40eb86a30ce2) (w 0x12dc19884a709a2 0x48425480ab096a 0xdb403a823b0a96 0x10e178805b0482)) (q (w 0x16c02180ef0a85 0x5cc1b782230272 0x8ac26f40438586 0x8ba024c3770afe) (w 0xd4c16180490086 0x4a40bc805b02e6 0x642021c05b01ea 0x10c42d4049827a))) (q (q (w 0x59c32e404380b6 0xf0a02dc6630cb6 0x3442e041298086 0x1a942d386910c62) (w 0x6c40de40d18bc2 0x1c5402a41398706 0x52e1848054827b 0x1520a7c42d00a9)) (q (w 0x10bc02a41678856 0x6161c1805482e7 0x1520c8c4190545 0x10c23142238892) (w 0x8be17f80548457 0x152151c30300a9 0xc3c02a42c3860e 0xbfe021840e85e3))))))) (q (q (q (q (q (q (w 0x120a181c0430815 0x10c23f43078086 0xc3e22280548613 0x1da20d5c1ab00a9) (w 0x10641c343318832 0xd4e20c835c869f 0xe821aec6fb00a9 0x10c1d3436d8086)) (q (w 0xe0e38d805486df 0x152162c2c500a9 0x10640e343878a4e 0xe862a78054838f) (w 0xcb21d3c6c100a9 0x10c1da432d8086 0xf0602183c0876b 0x107a1e1c04307a5))) (q (q (w 0x10c21143d38086 0x102e021843e880b 0x152207c04308a5 0x142c02a406d80da) (w 0x107602184608823 0x820fec04303f9 0x14e402a40218086 0x108e20c8458883f)) (q (w 0x152215c6ab00a9 0x1064189442d8aca 0x10be20c85628627 0x152219c4190e19) (w 0x106438b441b8836 0x11163008054887f 0x152224c7d700a9 0x100c02a41b98372)))) (q (q (q (w 0xd602180348807 0x123a229c7e300a9 0x1c4c02a44598086 0x26604c805488b7) (w 0xff20dec1bd00a9 0x55402a43fd8832 0x115e20c845682ab 0x152058c0430161)) (q (w 0x10c252445d8f9a 0xdce1b9805488c3 0x12ea1e6c0430799 0x130c02a44638086) (w 0x120e39a805488ff 0x5f2247c61d00a9 0x10c25f417d8086 0x125602184ce8927))) (q (q (w 0x15224bc78700a9 0x10643dc44a589f6 0xbbe02182ee894f 0x15225ac0430c3d) (w 0x106442544b78c2e 0x7e021801e8977 0x15225fc4190ad9 0x20bc02a44c18a2e)) (q (w 0x24604880548987 0x86e02a80430435 0x48a213c42700a9 0x110c02a41238086) (w 0x133e38f80548887 0x11aa226c4190899 0x10c015446b8086 0x80602182008057))))) (q (q (q (q (w 0xf52268c04309c5 0x106428d43d58086 0x62e0c5805489bf 0xbd218ac4190629) (w 0x1a2c02a42f58832 0xaa620c82a889c7 0x15220cc04309b1 0x1cac02a44d98a46)) (q (w 0xcde19b805489ef 0x8621a6c0430699 0x10c2a942198086 0x14062c0805489f7) (w 0x152053c0a700a9 0x10c22344e989d2 0x18e0318054888f 0x152192c32500a9))) (q (q (w 0x5d402a445588aa 0x19e033805482eb 0x52278c4f100a9 0x77c02a40158086) (w 0x626021818883bf 0x70a08bc043022d 0x10c0f141c38086 0x15609c80548087)) (q (w 0x174431c84b90cb5 0xf3410741398caa 0x78e05a836b0452 0xf36205837b0add) (w 0x17742ef872d1065 0x142e07a80488973 0x191432186090c41 0x188c0cf82f48a1b)))) (q (q (q (w 0x196c30486228a2f 0x67c10c451b8cb2 0x149e38383c28a47 0x10720b9c19502e5) (w 0x9142bb45338152 0xf1e0b883c68a6b 0x100429bc38300d1 0x14fe414861a8a73)) (q (w 0x14e429f83c707f9 0x1d941a4860e878f 0x141415e80a90f2a 0x2fc126882306c6) (w 0x9a4231861b0642 0x12fc253819f0cb6 0x145411b822d043e 0xff40b88401078e))) (q (q (w 0x129c31c85390a7e 0x14e429f83fd045a 0xf1c20083a2849b 0x14fc1fe8171049a) (w 0x8b412742bd8a72 0x72415e853f07fa 0xc840508539094e 0x1d7c28a84bf04d2)) (q (w 0xff40b8824d0802 0x115a050c5390a7e 0x123208ac115045a 0x8b611b81718802) (w 0x44440f818d0909 0x8de2b38658831b 0x5c2126c6cd0815 0x1fec2e741718462)))))) (q (q (q (q (q (w 0xb341ba423188da 0x18e412280bf062e 0x45431c42bd82e2 0xaf60b882bd0802) (w 0x1d5c24484350a2d 0x11ac24a8149043e 0x10040e48655016a 0xaf41a780a102e2)) (q (w 0x2d60b8822d0b6e 0xff421a84b10319 0x195215ec4010912 0x87c3b283178b72) (w 0x8b40e4819f057a 0x15241e084ad016a 0x2860b880a10786 0x63421483770321))) (q (q (w 0x28431c418d8802 0x72405a818d022a 0x100429b81710802 0x2d627083c08143) (w 0xdca08ac11f03ad 0x17e224819700be 0x23413f82890949 0x1732046c14b068e)) (q (w 0x234037808f083a 0x2360a583630152 0x2342f7805d06e5 0x52c26183630072) (w 0x17621a81728073 0x36406980f30af1 0x15241e140398072 0x23e06481f8811b)))) (q (q (q (w 0x1062064c4d50809 0x16c330417185e6 0x5ce266866280b7 0x1254091847b0831) (w 0xf32091c19f05e6 0x2f414e418d87ca 0xa8c134422d8702 0x1d4425981910f0a)) (q (w 0x60c1f0427f875a 0xa76196853b0302 0xaf616e838907c1 0x19121a4c32d0a76) (w 0xe340a4864d031a 0x16dc14e8731101a 0x58c1a480bf048a 0x12ac16e80eb01ba))) (q (q (w 0x3d419082a3080a 0x25c03784b30a5e 0x26c00d87510032 0x25c0ed830500c2) (w 0x6c00c827f060a 0x6e18280610136 0x14bc19080a308dd 0x6e18280970036)) (q (w 0x16da04dc1730c71 0x1bc07580dd015a 0x17441e0865505b6 0xc1404b801b01ea) (w 0x18e411686548037 0xcf442c82be812f 0x13742f240ad8036 0x3d437a40dd88ee))))) (q (q (q (q (w 0x5ce1828061012a 0x1d44122823f09f5 0xe240948836831b 0x11da0edc2dd05be) (w 0x8ec06881290086 0xb7c24381db01de 0x1f641d783d705ba 0x3742ee40d18756)) (q (w 0x3bc11d804309e6 0x101429d84ab057a 0x2fc06883c5065a 0xc840b98089031a) (w 0xb6416f852f05ba 0x1864056875105a6 0xcf418282ed00de 0x1fbc1a440898036))) (q (q (w 0x8bc2a380bf0322 0x3d419e80030a5e 0xc140448003012a 0xc52056c01b00c2) (w 0x14bc17e822f0146 0xc04a801b015a 0x2b603083050112 0x3d42e88245012d)) (q (w 0x2b416988590536 0xcf40448003012a 0xbb403783050036 0x5b200dc0e100c2) (w 0x1d1c08985770826 0x56c208815d035e 0x123c0c2841f020a 0x164c1fa406184ca)))) (q (q (q (w 0x126411086d28113 0x67c05980af08c6 0x25608d811f0a46 0xbea04bc0790ae5) (w 0x32418c805703ee 0xa4025827109a2 0xeac2ee4029883a 0x4641358397075e)) (q (w 0x7b404b833905de 0x143c1e084e10b22 0x117c2eb8583080a 0x199c04284da80af) (w 0x2fc0a883d4812f 0x2b631d825f04b6 0x2ce10e801b0ff9 0x1d82068c23f0c9d))) (q (q (w 0xd6a06ec25d04be 0x372070c25d04b6 0xe7a06ec63b011a 0x96412f8121049a) (w 0x97c12c85448237 0x47c059866a823f 0x1c1c3bd8665012e 0x182c2e983c3009e)) (q (w 0x46c335415d848e 0x3f416583da8237 0x1bb416740fd8566 0x5b612d82590816) (w 0x1e7a06ec15d01b9 0x6141424173830a 0x182c0e4811b031b 0x19b406e816d0cca)))))))) (q (q (q (q (q (q (q (w 0x166a08dc15d015a 0x199c26d807901ca 0x1b1203cc5270236 0x384334811b8296) (w 0x19ac08f852b08ce 0x149c3368097031a 0x1e42e980ad01ba 0x57431d816d0cca)) (q (w 0x1e606881c90c16 0x1e4312823d0c9d 0x14bc187808280f3 0x4f416483f70576) (w 0x6fc10b81a502de 0x50c0b3838f08ba 0x6140028003074e 0x106a04bc19b0262))) (q (q (w 0x99420884270362 0x106a056c3a7030a 0xc44274826905c2 0xc0028097015a) (w 0xab2002c19b0262 0x6e41de80a7061e 0xe9c0a18185000a 0x9a2002c19b0262)) (q (w 0x5fc0aa82c90532 0x4cc1d3819b048a 0x13da04bc005030a 0x14bc0d880830586) (w 0x3460a181030576 0x2422e80ad0621 0x5fc24782c901a2 0x4cc1d3819b048a)))) (q (q (q (w 0x25e04b8005030a 0x66c0c281dd071d 0x6140ee8410815b 0xc4206ec0970336) (w 0x66c05680dd0066 0x1b92019c009012e 0xf24131824301a2 0x141d38143030a)) (q (w 0xcc0cd8097025a 0xef415680a6815b 0x2b2068c143030a 0x66c0c280d10362) (w 0x6ac08140ad874e 0x25c01980ad0822 0x160c2819b000a 0x140c282c90681))) (q (q (w 0xc3c229846e8067 0xadc0de40978066 0xaac1e4801d0206 0x760c284070222) (w 0xb7415d80030515 0x4f4161822f003a 0x99400282c9091e 0x2b604b81850066)) (q (w 0x11740368247028d 0x20c43d483bb0f56 0x59c0198411101e 0x1b604b80ad030a) (w 0xf240f0853508b9 0x7408883430556 0x123c09e806d080e 0x104413280050592))))) (q (q (q (q (w 0x2b404b81850066 0x1b616882ba803b 0xb24247801d0012 0x8e200ec185000a) (w 0x94410982d10f16 0xfec111848b0d96 0xcc208801d0eae 0x140c2813d091e)) (q (w 0x3dc111830c803b 0xa54175826901da 0x4a432e40338d96 0x841d48389075e) (w 0x414030815b03ba 0x125c24582c304a2 0xa1c13d82690446 0xf640c282170066))) (q (q (w 0x141fc83f3003a 0x8420883408043 0x86002818507f2 0xe0c019c52f04d9) (w 0xca010c1850042 0xb442944033830a 0x61420f803304ce 0x85c0aa4005800a)) (q (w 0x104420182dd00aa 0x840c2826504ce 0xce00e800507b2 0x15601987110009) (w 0x8413180690805 0xcc00e800507b2 0xb941b6400580aa 0x39c09b401d8832)))) (q (q (q (w 0xb3402785d10043 0xd943d180ce8067 0x1860c2809880ab 0xa241a3814b0009) (w 0x2b61b98004812f 0x1e402680470931 0x65421a814e809b 0x64144819a819f)) (q (w 0x21420e4019812e 0x34604580ac812f 0x128206ec079093d 0x1e427c40e180f2) (w 0x41603c84988207 0x202000c0790001 0x1e4011408180f2 0x47e03c85b48047))) (q (q (w 0x7ba015c0790055 0x1e408b412980f2 0x5603c8014822f 0xa204ac0790129) (w 0x1741b6402980f2 0xa8c297405d876a 0x4b615a836480f3 0x4b406380790a09)) (q (w 0x4c600482430496 0xf7c1f1817b05fd 0x124c22387330cb6 0x18e4331823d08d2) (w 0xad412480bf0cba 0x2a411e809b05ba 0x4ce0f8812d006e 0x4ce09980cd0259)))))) (q (q (q (q (q (w 0xd7c17e82d70be5 0x2fc125823d056a 0x1e7c16e8162826f 0x6ec0e081e5074a) (w 0x31c11e848b061a 0xb4c18983210552 0x4cc1af801b07ba 0xad40988243026e)) (q (w 0x123200dc249025a 0xbf429e8763026a 0x8fc063824506be 0xad43be801b006e) (w 0x125431141318006 0x26c05481338c72 0x6c11f82450262 0xd9415a84c3018e))) (q (q (w 0x26c0994131856a 0xd7c151833102c6 0x2416e852f05aa 0x2a415a81310036) (w 0x4d6063823f019a 0x436042810d06fd 0x101c18682df0325 0x604381841502d2)) (q (w 0x123c3b982cb0a7a 0x8fc09a81d307be 0xdc15a849b05a6 0x4c400180cd018e) (w 0x46a001c2b506ca 0x46e0e98805069e 0x1d142c285230af5 0xf72098c0bf007a)))) (q (q (q (w 0x6c098813580be 0xa4c09680cd0152 0x4d2098c0030236 0x4b4066811b0526) (w 0xf9c15341358036 0x38441983d509fa 0x18bc31882570c42 0x21403e85ed0b7a)) (q (w 0x1aa03ec3d30ece 0x20cc107863707c6 0x18bc12b809f0c42 0x12b406380a90b7a) (w 0x3341e987670782 0x2fc08d801b025a 0x54c01a406b8006 0x143409080e10766))) (q (q (w 0x148c32386430be2 0x1694078865a806b 0x1ac03d8075006a 0x10743bd801100fa) (w 0xb3409881350786 0x2fc054802706a2 0x33408d82dd0006 0xcea01ac01b025a)) (q (w 0x8c28182750022 0x143c0c3860f093a 0x17c0d9819d02ca 0x103c223840502fa) (w 0x17840a881210a46 0x171c2ef85dd0b9e 0xa4c1a885cd0bb6 0x9c08d82dd006a))))) (q (q (q (q (w 0x2a400180bf0036 0x8e09680cb019a 0x1094013c2ed0d89 0x177c0e98379011a) (w 0xc05f8523033e 0x173c00d85cd0152 0xd609680cd0196 0x179c26c853d0919)) (q (w 0x86410f8229032a 0x173c01a8017088e 0x2a400180bf0b5e 0x8c06580cd018e) (w 0xac200bc2b5025a 0xad4247852f0546 0xd6011812d006e 0x95c310875b0925))) (q (q (w 0xd7c1768331021a 0x2a400180bf0012 0x183c00b82d304d6 0x6c15a80230efa) (w 0x2609680cd006a 0x188431b82290925 0x25c05f82570b66 0x31c05480030012)) (q (w 0x1df43078017019a 0x6c09682b50046 0x2a4013810c8013 0x183c00b82d304d6) (w 0x4b415a80090efa 0xc00b81770046 0x167c42040038036 0x1e8c00181090006)))) (q (q (q (w 0x5e2ac87288013 0x83200dc7231021 0x1172011c20b005e 0x56c3fa4027830a) (w 0xd6045870e805f 0x1eda01bc3950841 0x1242035c827038a 0x1c406e407b833e)) (q (w 0x195405e863880e3 0x22e0af81ac80fb 0x752046c26108f9 0x5e090801700de) (w 0x25e08481070131 0x26618580c506c1 0x40a007c00f0929 0x43c04b409f8946))) (q (q (w 0x136026849c812f 0x24619282650121 0xfc205ec127017d 0x4840d081d7032a) (w 0x49406e84c6818f 0x67c17986408197 0x13140228000819b 0x11f40eb81eb024a)) (q (w 0x61e084e1033e 0xc8a078c08505c5 0xe43134007800e 0x3842904039810a) (w 0x524249410386fa 0xa940798048821b 0x13c05f82490c46 0xba4152410f803e))))))) (q (q (q (q (q (q (w 0x2b4307411b81b2 0x183a092c06f010a 0xf428841278166 0x4c612480bf025b) (w 0x20424e41358236 0x4de07985988103 0x195406c810f0ca1 0x214093410f8c72)) (q (w 0x4c4311801f024f 0x4f631c8655021e 0x15f2000c04b0001 0xc841b1404b826e) (w 0x12fc19982690ebe 0x51e05482968287 0x6a004c7810011 0x18643c2401b81b2))) (q (q (w 0xd8c1b484330572 0x9a0a7c51d06ca 0x9e1ae82a300c6 0xa64195406380d2) (w 0x54e0c2860304d2 0xd9402a87030ce9 0x55600182b30a5e 0x15f2004c2b30011)) (q (w 0xfc02540f381e6 0x53c054807b0097 0xdc437a407b8cc2 0x73c1b1852d018a) (w 0x108417685b706f2 0x198c21b852508ca 0xf042a484ad00f6 0x67c330813d0786)))) (q (q (q (w 0x203dc6390c46 0x183c042841d016e 0x2fc408862300f6 0x18e42fa83931072) (w 0x1bd2000c6510cc2 0xe142808847025e 0xe1c17682f10192 0x18c092860f02a6)) (q (w 0x6c311805f004e 0x36409e8001030a 0x1e8c3c086f48003 0x4f400082b30006) (w 0x92422380be8003 0x1ee1b9860e80c7 0x1ea00dc1310035 0xcba062c06f010a))) (q (q (w 0x12a402541258092 0x194431c812f882e 0x6c20284ab0c46 0x496092862282b7) (w 0x183a0aec0eb0b6d 0x11f42b5806f0686 0x10d4016860e82bf 0x26c05584ef06fe)) (q (w 0xb633186390b6e 0x16da0b2c2dd02b5 0x21425580eb071a 0x1b443078405024a) (w 0x40c8815b02ca 0x6c3118639033e 0x1e3c1bc8518824b 0xd94222829b0dea))))) (q (q (q (q (w 0x12ac25680a9005a 0xf0420e80bf0a62 0x197408b8469080a 0x2140c5866305ba) (w 0x188c09280b30c1e 0x17d432b86390cb6 0x409e815b0006 0x10d40e1401b8036)) (q (w 0x4f635780be824b 0x12720adc2ed0411 0xfac1e8411f823e 0x12423e414d829a) (w 0x16dc0c7823482cb 0x2a403e80ab0286 0x5241bb821f0926 0xd3c25d87570f8e))) (q (q (w 0x7ca0a1c01b0c72 0x81c0b0841d0102 0x4fc1e783cd0062 0x2060da83c30ef6) (w 0x59e054836500f9 0x1074085807300e1 0x204018820702c2 0x1dec09f83cf079a)) (q (w 0xaa018c1b50786 0x107423080510332 0x59c0ad83628057 0x122a028c0a900fa) (w 0xf3410182f5086a 0x1c610f865b0cb2 0xf8c039c48d0cc5 0x18e410f80710103)))) (q (q (q (w 0x1c633181430036 0xf0c2a480510c71 0x4ca028c5090ece 0x196c038805100c6) (w 0x6c31c8143004a 0xa5c03e40638cc6 0xec418140718152 0x14ec32c86610cba)) (q (w 0x50e00d8063065a 0xd8c2438321038d 0x124a0adc0a900fa 0x56c040821f0db2) (w 0x18e41a7814307c6 0x4f2040c01b0cc6 0x103441983cd0306 0xac09f822a827b))) (q (q (w 0x1cc243821f086a 0x464028813d07c6 0x204012865b0736 0x14ec2a8877b0ece) (w 0xcb41e185090762 0x17d433180630cba 0x196433086390cae 0x814108402b8036)) (q (w 0x18e05484370612 0x1662039c2dd0235 0xfbc094808181d6 0x2ac2db806307da) (w 0x18e432b85f500fa 0xf0c2a4832d0aba 0x19540fe815c80c7 0x119c196855d0c72)))))) (q (q (q (q (q (w 0x46e20283c1095a 0x3f4328803f01e5 0x107404e85990236 0x19740d486e700c6) (w 0x11d432c834f00e6 0x1544330802b086e 0x145a031c01b065a 0xac21b8063026a)) (q (w 0x1ce00d86390cc2 0x16c37383e50061 0x9432d80730cba 0x14242a8876700c6) (w 0x18e432b85f5065a 0x10dc23a801b0cb2 0xa2015c6610056 0x41c0cb403181b6))) (q (q (w 0x12dc001814b0126 0x214260860e80b7 0x1bc08781310c46 0xac31c8655003e) (w 0xbe403b813680c7 0x14c18d80e10a0e 0xa9419a80ff008a 0x1f42fa80d90ca2)) (q (w 0x195400f80110cb6 0x4620284670c72 0x11602788110071 0x17d419b80310c1d) (w 0x114307403186a2 0xc420e806f06e6 0x6c32c802b0ca2 0x13c437e404580c6)))) (q (q (q (w 0xac022804f859a 0x16c02f404580c6 0x16e182862280a7 0x17a039c0a906c5) (w 0x12a049c65105ce 0x24c307802900ee 0xd4432c85f50ca2 0xbb41ff80808097)) (q (w 0x1ce05580730b6e 0x183c039837f00b5 0x12ac287804b00a6 0x18c0228293080a) (w 0x6c01586390cc2 0xd643fb83068037 0x1edc22683428057 0x12e4268376808b))) (q (q (w 0x1bc08c82ed0e81 0x9f428983ab067e 0x3544274053877a 0xbf419383fb08de) (w 0x12bc227876d0a3a 0x180c264805b84d2 0x58c35c848680c7 0x1084212843505da)) (q (w 0x4ec07d80ca80e7 0x206013815280ef 0x2460a582c50121 0x11f405b807703ad) (w 0x15541344077833e 0x40a049c185004e 0x4843ef409d8202 0x1bc01c807a8157))))) (q (q (q (q (w 0x17c014860e8073 0x10c28587428053 0x2fc11e80ef01ee 0xdec2c54043847e) (w 0x151203dc5dd0972 0xdec0908015802a 0xf0c3bd85dd0972 0x171c2ed83d30ece)) (q (w 0x7a404640cb82a2 0xbb430782770a42 0x14940b88421044e 0x67c1c984370312) (w 0xf0c2a483c109c2 0x5600a8832811b 0x67c231807b0195 0xf4c3b383c30a92))) (q (q (w 0x894057804c80f7 0x67c23185230442 0x21c06380c8809b 0x684023807f013a) (w 0x13841e5812104e2 0x11e1e1877b0782 0x118c04ec75d0385 0x67c11f80bf02a2)) (q (w 0x116c3b5844281ab 0x36e12a847e81b3 0xdda070c0410dd1 0x32c37440ff84a2) (w 0x32e02184750b9e 0x8aa03dc07b0dd1 0x67c21b87fb006e 0x3860708574806f)))) (q (q (q (w 0x5a080c75b001d 0xf041e184e10ef6 0xbba00bc0430dd2 0xec400b860f0696) (w 0x16440f680430bba 0x10c2f285e101ea 0xc02a40178482 0x202c37440038566)) (q (w 0x2172001c0ef0006 0x5c12080f710aa 0x1cb426b87bc8207 0x16ba083c5cf0bba) (w 0x43e2ec81e301de 0x8a42ec800f0435 0x3dc001800f8b5e 0x10c2e785e701de))) (q (q (w 0xa6c1b340038482 0x12543c784250152 0xf0c2a4872d033e 0x19c2ef83d30ece) (w 0x8a42ec84ef086a 0x177c07785af03c6 0x173c2f085dd0bce 0x119c1498043047a)) (q (w 0x15741e084ad080a 0x5c1208003065a 0x32c2ef40038206 0xe8403440178086) (w 0x175407a834d002e 0x10c2ee85e505ba 0xc07f8293047a 0xb7400140178482))))))))) (q (q (q (q (q (q (q (w 0xcdc10d85d880cf 0xd342d781ed006e 0x152407a80ef0b22 0xcb41e184e10aa2) (w 0x179403385d50782 0x8f42e785dd0bce 0x19e12080170086 0x8f407a805f0699)) (q (w 0xb742ea810f0086 0x12b42ae8549020e 0xf0419683c308ce 0x179c2f285df080a) (w 0xa4c02185cf0bba 0x5c00180670482 0x16a43478068802f 0x1ba2033c00d066e))) (q (q (w 0x34c1ab80c9018e 0x1dec03380c78c1e 0xf041e1800f09c2 0x3d407782dd0baa) (w 0x8f42e785dd0bce 0x19e120800d0086 0x10c2e7807b0bbd 0x1ec02f80c680f7)) (q (w 0x78c2ec82dd0baa 0x12b42ae877b0b5e 0x3d4077846709c2 0x10141e0832d0786) (w 0x173c2ee85e70bbe 0xa4c0068043047a 0xc00b824100ce 0x36180805c8007)))) (q (q (q (w 0x5e2f280b300ad 0xc07a80f710ba 0x5e412740578086 0x19e0bc857680bb) (w 0xea03dc1790dc9 0x5e43cf403b82f2 0x12e0bc804a818f 0x2fa065c5eb017d)) (q (w 0x5e422a40ff902e 0xbe01780be8207 0x7205fc17902e5 0x10c4003401d85e6) (w 0x41e0748154800f 0x177c02b80d501b5 0x10c08380e90b9e 0x67c231885a80af))) (q (q (w 0x35403c842c81ab 0x8a425684ef086a 0x178407785af0782 0x2402185df0b9e) (w 0x90402185e705ba 0x40202bc00300ae 0x3bc00740798466 0x13ac21a80790bce)) (q (w 0x173c2ec80b30c1e 0x141e185490086 0x3e12080570006 0x2cc30780d30039) (w 0x3d40c5819f002e 0x157425a4017847a 0x3bc2d7832d06d6 0x176400b85e70652))))) (q (q (q (q (w 0xc00785cf00ae 0xe12082dd0086 0xc2ea80f701c1 0x10c3d382410086) (w 0x6c2e84003847a 0xc31c400f8006 0x76052800e802f 0x1b9c3fd80cf03a1)) (q (w 0xf04270832d0aa2 0xec4090839b06f2 0x852021c3c30ef6 0x1974021805781ca) (w 0x10e00181c90cb2 0xfcc025834f0a6d 0x7400780170086 0xdac086802a8087))) (q (q (w 0xcb42ae8655062e 0xae2db840508ce 0x3941cc83730ca5 0x1bc071809b0056) (w 0x15440e4803703aa 0x15241e084e1065a 0x198c32c86390786 0x196409080570006)) (q (w 0x7400781c90006 0xc330400f8086 0x1c41bf400f801e 0x15a406b402b8006) (w 0x10fa01bc47308de 0x1e6437782690582 0xac2e84043869e 0xc02e402b8006)))) (q (q (q (w 0x1bbc13440578392 0x15342204071887e 0xc7c0db8087020a 0x75c03f80c106aa) (w 0x139c17984eb03a2 0x196432a819f0242 0x11d400186390bea 0x119c1e084e107a6)) (q (w 0xa6c1e18549080a 0x1c4307880500f6 0x117c1a780c70f32 0xe2c2104071801e) (w 0x11c32840798722 0x11e00186390cb2 0xf0416d80a50055 0x10e00780430c1e))) (q (q (w 0x79c0b2845103fd 0x3fc05280370ba2 0x1f203fc19f069e 0x2141bf80c9053e) (w 0x1f600183c105b6 0x1f4060c0a50ba1 0x18e403f860f102a 0x15241e084e10006)) (q (w 0x10e021800f0786 0xdfc00980fb023d 0x10c0ba407d81e2 0x3cc1cc4043801e) (w 0x79c01b860f0082 0x194409087fb03ae 0x13840e4807f8cb2 0x67c1e185490782)))))) (q (q (q (q (q (w 0x10c0018071002e 0xebc11b4071801e 0x1c40d38379099e 0xc02183c30ef6) (w 0x1062021c00f0392 0x9ac176839d097a 0x75c03783450686 0xf0c3bd83c109c2)) (q (w 0xd1413c83c480e3 0xd0c1768419086a 0x11f4037856b0c1e 0x67c00783c109c2) (w 0x10740a386548193 0x734038401f803e 0x67c015860f003e 0x196400783c105b6))) (q (q (w 0xae0f380030ba2 0x322038c0030e45 0xc2e886390056 0x194407682828057) (w 0x174423285b70056 0x10c3318639033e 0xae00183c1095a 0x38c2db40c9814a)) (q (w 0x34e32a8541019f 0x31e00180c70cc6 0xdc30780e50731 0x1fec0eb81e7018e) (w 0x67c01586590242 0x10c0e48003002e 0xf0425684e1069e 0x3c06483c30a92)))) (q (q (q (w 0xac001804e8057 0x19640188650806f 0xdc01c841d0006 0xc2e8802b0392) (w 0x86c0ae85988063 0xc33186550402 0xc400b802b0086 0x2aa018c0030ba2)) (q (w 0x183c02f842b06f2 0x7240018659008e 0x29401b83c30ef6 0x33a01bc02b0062) (w 0xc33186550436 0xac0188017006e 0xc616e802b8086 0xac17480a50549))) (q (q (w 0x1fa01bc0030062 0xf0427081c90006 0x3c01883c30a92 0x3e01b8017033e) (w 0xdc14680470c1d 0x3e018802b001e 0xae32a83170245 0x3c00180010ba1)) (q (w 0xc2e84031814a 0xe606f814e806f 0x3c00080e3006d 0x39c17540438006) (w 0x108a023c43304ce 0xe605980470072 0x1494148829f0ca9 0xdc01c86630116))))) (q (q (q (q (w 0xf0c2a48661033e 0x3c00080170cba 0xe600180430b6e 0x183c1b780e50b31) (w 0xdc33080390087 0x67c001800f0002 0x10d43af4037802e 0x152402583790842)) (q (w 0x157c37a40398786 0x23432a803500ca 0x3c1e580390cc6 0x18e40cf86570bea) (w 0xdc01880430006 0x3c00085d10cc2 0xde0018639033e 0x40a01cc0870229))) (q (q (w 0x61400c80ad01a2 0x1405f80808033 0x40ab80310032 0xdc0e4800f0006) (w 0x44c0d780608033 0xe1c1dc82f100ce 0x2940c280270126 0xc6001800102ae)) (q (w 0xa040958083074d 0x25c15782690ab6 0xe1c178806500f6 0x29400280270062) (w 0xc00081570032 0xdc0e4800f030a 0xc029805a8003 0x2f200cc00f0002)))) (q (q (q (w 0x17a408484310512 0xbc3b180550132 0x17400c83f9055e 0x7240018001001e) (w 0x113c30d402f86f2 0x9a2018c42304d2 0xde400c40379056 0x3c000800300c6)) (q (w 0xde21180368033 0x152421080cd08b1 0xacc00340438786 0x1f3c416844b02de) (w 0x1e001806302d6 0x112c0b7806d0759 0x2e3e7882d0016 0xec3b180cb0901))) (q (q (w 0x1c00583f90592 0x1e14134400782d6 0x11cc3808141089e 0x30c11c400b877e) (w 0x10bc36f8159005e 0x1c00184310016 0x2e000800f105a 0x79c08c80b50461)) (q (w 0x11cc307878501ca 0x9a400c83bd03f2 0x186c2f4844f055e 0x4001800b0222) (w 0x10c2005c1c9001e 0x10d40214019905a 0xdc380860f005f 0x4005800706f2))))))) (q (q (q (q (q (q (w 0xc1524037801e 0x8e407680b301c6 0x6401b811302b2 0xc0078001000e) (w 0xde4021860e8077 0xfe424384350016 0x40038019006e 0x186a00cc03b001e)) (q (w 0xc43078379005e 0x4003800b0032 0xb1c2f44007801e 0x11c2003c019000e) (w 0x79c21a82ed1042 0x67c23e8421084a 0x15241e084e106f2 0x109417682610786))) (q (q (w 0xf0c2a4819f06f2 0x1744093801e8017 0x13d200cc00f0006 0x7e413879703f6) (w 0x198a00cc019002d 0x5c00c80e30056 0x2cc30780070006 0x105a004c00f0012)) (q (w 0x67c1e084ad08ca 0x18e433186510ba2 0x6600480070006 0x2c2af84ff00b1) (w 0x9cc212400b806a 0xe406e851f04ee 0x2a40a4800b0c1e 0x4cc1058023015e)))) (q (q (q (w 0x724071809b0b6e 0x17d400783930796 0x138431c819f000e 0xf0c2a483c1095a) (w 0x29406980010006 0x198c0cf83c1095a 0x6400380030c72 0xde439280b08017)) (q (w 0x7e40e5809b028a 0xfc2e880e501c6 0x198c328857d033e 0x240e480030c72) (w 0x209c1a987b7086a 0x3c1db800705d2 0xcaa003c00b0002 0x29c1578269077a))) (q (q (w 0x9c04880fd0f9e 0x40c28483000a 0x1600381c9001e 0xe9c044830f0681) (w 0x61400283b70372 0x7240078001000e 0x94028837e8003 0xb6c00185d10cb6)) (q (w 0x1ca002c0010782 0xf0c2a48003004a 0x1e00b819f0002 0x3ac1b080490a65) (w 0x109414d85b705da 0x196c012878f08ca 0xc331865d0182 0xf0c2a483c1095a))))) (q (q (q (q (w 0x67c00083d30ece 0xf12003c007002e 0x1eb421a860f087e 0x196c012801b0842) (w 0xc32c85d10caa 0x29400083c30a92 0x2600b819f000e 0x47421c826f013d)) (q (w 0xc7405c86610f4a 0x10d41f483e705da 0x145c15084df084a 0x1974328865b004a) (w 0x1dec0e485f50cb2 0xf0c2a4819f00f2 0x5c00380010006 0x102441940078012))) (q (q (w 0x196c012851b0b86 0x18e40e486590cba 0x1dec1e084d30006 0x41e987670786) (w 0xe641974007800e 0x2636880e50c1e 0xdfc05d801300ed 0x183c06080f1010a)) (q (w 0x138416d83930166 0x4bc060400b8782 0x2c32883c105b6 0x2e0018639000e) (w 0x198a007c1250915 0x5442318139013a 0x196c2e8819f022e 0x18e42fa86570cba)))) (q (q (q (w 0x2c1e084ad0006 0x13406740138002 0x1984004870b0ca2 0xf0427081910392) (w 0x17d41e1854900f2 0xc5a004c19f0cb6 0x2a42d880e30df2 0x104076857c8033)) (q (w 0x64328800f062e 0x148c231821f0012 0x644001865b02a2 0x4c000800b000e) (w 0x3e2003c017033e 0xf04256800301c6 0x67c00980010016 0x1eca003c007002e))) (q (q (w 0x2622d80d90376 0x2e00381750039 0x16dc01681e30ca9 0x196c32e8017000e) (w 0xb6c196855d0cc6 0x101423383c1095a 0x3ac007c0030002 0x4e001800b0182)) (q (w 0xd7407682830df9 0x80420e86550152 0x1c2e8800f0092 0x132c0018599002e) (w 0x2e001800b0026 0x1c0c5400f80ae 0x2c00180210002 0x39c0d14007801e)))))) (q (q (q (q (q (w 0x3c001865b0cc6 0x4005832d0a76 0x2542db4007800e 0x195c2fa87fb01c6) (w 0x1a005c3c109c2 0xd2c006400f83be 0x2c007860f0732 0x143c07282150b32)) (q (w 0x19842e8801d09ca 0x40e486390cb6 0x52005c0030036 0x196401281510242) (w 0x1d9c3bd85f50cb6 0x15240cf807907a6 0xa3c307400d8786 0x940528005084a))) (q (q (w 0xf0c2a480010006 0x138423e806f033e 0xc00680170782 0x1600b84750002) (w 0x140f3871d000d 0x72414980090016 0x23a002c00b0002 0xc00283b7003e)) (q (w 0x2c00380a10392 0x198412982f4800b 0x2e0cf815e8013 0x13b420e80b705ed) (w 0x1f408580750402 0xbb4005813f03ea 0x10ec21e814d084a 0x196401286630ba2)))) (q (q (q (w 0xb6c2fa865b05ea 0x1d9c3bd83c109c2 0x67c03c845f07a6 0x20ca005c3c30a92) (w 0x94006846308f2 0xf4c3b3865b05ea 0x132c005400d833e 0xc31c819f0012)) (q (w 0x5a004c001000a 0x240008003001a 0x2e16e80068013 0x441a880c50051) (w 0x19642e8800b0ca2 0xa4c0e480030bea 0x294004c0090002 0xc16e8020801b))) (q (q (w 0x26004800d000e 0xc00580330ca1 0x28c022400b803a 0x209c034806b0396) (w 0x72400181910b12 0x400280090016 0x2400584e3000e 0xc3114001800e)) (q (w 0x1640880018002 0x1742003c24b0001 0x1c0028003025a 0x4125800500e2) (w 0x2001c1d90003 0x8ec0004005848e 0x428887228003 0x42e88003007a))))) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h95 h97 h108 h110 h112 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u104 := (R (R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u40 := (R u104 Z2011 104)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1441,Z2794,Z4008⟩,⟨Z529,Z1782,(R Z3200 u61 61),Z4118⟩,⟨(R u18 (R u1 Z840 1) 18),Z2094,Z3684,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1178 u71 71) u119 119),Z2513,Z3907,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨Z146,Z1506,(R (R Z2934 u59 59) u61 61),Z4034⟩,⟨(R Z590 u16 16),Z1866,Z3327,Z4162⟩,⟨Z935,(R u98 Z2151 98),Z3774,Z935⟩,⟨Z1260,Z2623,Z3930,Z1260⟩⟩,⟨⟨(R u7 Z310 7),(R u127 (R u95 Z1589 95) 127),Z2991,Z4055⟩,⟨Z638,Z1905,Z3495,Z638⟩,⟨(R u82 Z998 82),(R (R Z2218 u108 108) u111 111),Z3830,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z2690,Z3957,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),(R Z3092 u59 59),(R Z4077 u32 32)⟩,⟨(R u95 (R u80 Z756 80) 95),(R u112 (R u104 Z2051 104) 112),Z3579,(R u95 (R u80 Z756 80) 95)⟩,⟨(R u18 Z1081 18),(R (R Z2324 u110 110) u111 111),Z3875,(R u18 Z1081 18)⟩,⟨Z1381,(R (R Z2752 u119 119) u125 125),Z3977,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1464,Z2872,(R Z4019 u32 32)⟩,⟨Z547,Z1792,(R (R Z3225 u125 125) u128 128),Z4122⟩,⟨(R u82 (R u65 Z866 65) 82),Z2102,Z3716,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,(R (R Z2539 u97 97) u114 114),Z3915,Z1192⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1510,Z2958,Z4039⟩,⟨Z618,Z1880,Z3335,Z4166⟩,⟨Z952,Z2170,Z3789,Z952⟩,⟨Z1274,(R (R Z2642 u119 119) u123 123),Z3937,Z1274⟩⟩,⟨⟨(R u7 Z317 7),(R u127 (R u95 Z1597 95) 127),Z2997,Z4062⟩,⟨Z657,(R u98 Z1937 98),Z3524,Z657⟩,⟨Z1023,Z2232,Z3837,Z1023⟩,⟨Z1341,(R Z2699 u114 114),Z3962,Z1341⟩⟩,⟨⟨Z460,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3112,Z4083⟩,⟨(R u112 (R u80 Z813 80) 112),(R u112 (R u104 Z2057 104) 112),Z3593,(R u112 (R u80 Z813 80) 112)⟩,⟨(R u82 Z1103 82),(R (R Z2328 u111 111) u125 125),Z3883,(R u82 Z1103 82)⟩,⟨Z1398,Z2757,Z3981,Z1398⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1473 u31 31) u61 61),(R (R Z2884 u40 40) u55 55),Z4024⟩,⟨Z557,(R u34 Z1802 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4129⟩,⟨(R u82 Z906 82),(R Z2112 u97 97),Z3724,(R u82 Z906 82)⟩,⟨Z1226,(R u34 (R u18 Z2561 18) 34),Z3919,Z1226⟩⟩,⟨⟨(R u1 Z213 1),Z1541,(R Z2962 u123 123),Z4046⟩,⟨Z625,Z1887,Z3432,Z625⟩,⟨Z963,Z2181,Z3806,Z963⟩,⟨Z1288,Z2652,Z3943,Z1288⟩⟩,⟨⟨(R u1 Z420 1),(R u95 (R u80 Z1635 80) 95),Z3004,(R Z4067 u32 32)⟩,⟨(R u80 Z698 80),(R u104 Z1985 104),Z3540,(R u80 Z698 80)⟩,⟨Z1038,Z2276,Z3858,Z1038⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2722 u55 55) u61 61),(R Z3966 u32 32),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z513,Z1763,(R (R Z3121 u108 108) u123 123),Z4099⟩,⟨(R u80 Z820 80),Z2074,Z3620,(R u80 Z820 80)⟩,⟨(R u82 Z1113 82),(R u63 Z2398 63),Z3895,(R u82 Z1113 82)⟩,⟨Z1414,Z2779,Z3985,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u95 Z1485 95),Z2912,Z4030⟩,⟨Z563,(R u104 (R u98 Z1837 98) 104),Z3317,Z4147⟩,⟨Z917,(R u34 Z2119 34),Z3756,Z917⟩,⟨Z1242,(R (R Z2615 u55 55) u59 59),(R Z3925 u32 32),Z1242⟩⟩,⟨⟨(R u65 Z238 65),Z1547,Z2969,(R Z4050 u32 32)⟩,⟨Z631,Z1898,Z3465,Z631⟩,⟨Z970,(R Z2195 u59 59),Z3817,Z970⟩,⟨(R u82 Z1316 82),Z2679,Z3949,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),(R Z3015 u114 114),(R Z4073 u32 32)⟩,⟨Z724,(R u112 (R u104 Z2042 104) 112),Z3574,Z724⟩,⟨Z1059,(R Z2300 u61 61),Z3866,Z1059⟩,⟨(R u95 Z1368 95),Z2736,Z3971,(R u95 Z1368 95)⟩⟩,⟨⟨Z522,Z1777,Z3195,Z4111⟩,⟨(R u80 Z824 80),Z2088,Z3641,(R u80 Z824 80)⟩,⟨Z1129,Z2488,Z3901,Z1129⟩,⟨Z1430,Z2787,Z3994,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1452,(R Z2800 u114 114),Z4012⟩,⟨Z530,Z1789,(R Z3201 u61 61),Z4119⟩,⟨(R u82 (R u65 Z859 65) 82),Z2096,Z3697,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2525,Z3908,Z1182⟩⟩,⟨⟨Z159,Z1507,(R (R Z2935 u59 59) u61 61),(R Z4035 u32 32)⟩,⟨(R u80 Z597 80),Z1867,Z3328,Z4163⟩,⟨Z937,(R u98 Z2152 98),Z3784,Z937⟩,⟨Z1265,Z2624,Z3934,Z1265⟩⟩,⟨⟨(R u7 Z314 7),(R u127 (R u95 Z1592 95) 127),Z2992,Z4059⟩,⟨Z648,(R u34 Z1911 34),Z3496,Z648⟩,⟨(R u82 Z1000 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3832,(R u82 Z1000 82)⟩,⟨(R u82 Z1328 82),Z2691,Z3958,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1735 98),(R Z3093 u59 59),(R Z4078 u32 32)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u112 (R u104 Z2052 104) 112),Z3582,(R u112 (R u80 Z807 80) 112)⟩,⟨(R u18 Z1083 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3880,(R u18 Z1083 18)⟩,⟨(R u95 Z1384 95),Z2753,Z3978,(R u95 Z1384 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1469 u31 31) u61 61),(R (R Z2880 u40 40) u55 55),Z4020⟩,⟨Z551,(R Z1794 u97 97),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4123⟩,⟨(R u18 (R Z900 u2 2) 18),Z2103,Z3719,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1198,(R u34 (R u18 Z2551 18) 34),Z3916,Z1198⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1530,(R (R Z2959 u123 123) u125 125),Z4040⟩,⟨Z621,Z1881,Z3337,Z621⟩,⟨Z953,Z2171,Z3791,Z953⟩,⟨Z1277,(R (R Z2645 u119 119) u123 123),Z3938,Z1277⟩⟩,⟨⟨(R u7 Z318 7),(R u127 (R u95 Z1598 95) 127),Z2998,Z4063⟩,⟨Z659,(R u104 (R u98 Z1943 98) 104),Z3536,Z659⟩,⟨Z1025,Z2233,Z3841,Z1025⟩,⟨Z1343,Z2700,Z3963,Z1343⟩⟩,⟨⟨Z472,Z1746,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4091⟩,⟨(R u112 (R u80 Z816 80) 112),(R u104 Z2060 104),Z3594,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u82 Z1107 82),Z2339,Z3884,(R u82 Z1107 82)⟩,⟨Z1403,Z2762,Z3982,Z1403⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u95 Z1474 95),(R u104 Z2897 104),Z4026⟩,⟨Z558,(R u34 Z1813 34),(R u63 Z3265 63),Z4130⟩,⟨(R u82 Z907 82),(R Z2114 u97 97),Z3733,(R u82 Z907 82)⟩,⟨Z1234,Z2594,Z3922,Z1234⟩⟩,⟨⟨(R u65 Z226 65),Z1542,(R (R Z2964 u123 123) u125 125),Z4047⟩,⟨Z626,Z1892,Z3462,Z626⟩,⟨Z964,Z2183,Z3809,Z964⟩,⟨(R u18 Z1293 18),Z2653,Z3944,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u95 Z1637 95),Z3007,(R Z4068 u32 32)⟩,⟨(R u80 Z700 80),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3543,(R u80 Z700 80)⟩,⟨Z1044,Z2283,Z3860,Z1044⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3967,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z517,Z1764,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4103⟩,⟨(R u112 (R u80 Z821 80) 112),Z2076,Z3632,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u82 Z1115 82),(R u63 Z2399 63),Z3896,(R u82 Z1115 82)⟩,⟨(R Z1415 u32 32),Z2781,Z3986,(R Z1415 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u95 Z1487 95),Z2922,Z4031⟩,⟨Z564,Z1852,Z3318,Z4149⟩,⟨Z922,(R u34 Z2122 34),Z3763,Z922⟩,⟨Z1245,(R (R Z2616 u55 55) u59 59),Z3926,Z1245⟩⟩,⟨⟨(R u65 Z239 65),(R u127 (R u95 Z1583 95) 127),Z2971,Z4051⟩,⟨Z632,(R Z1900 u97 97),Z3467,Z632⟩,⟨(R u18 Z972 18),(R Z2196 u59 59),Z3826,(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),Z2680,Z3950,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R Z3016 u114 114),(R Z4074 u32 32)⟩,⟨(R u7 Z735 7),(R u104 Z2044 104),Z3575,(R u7 Z735 7)⟩,⟨Z1065,(R Z2302 u61 61),Z3868,Z1065⟩,⟨Z1369,(R (R Z2747 u119 119) u125 125),Z3973,Z1369⟩⟩,⟨⟨Z524,Z1778,Z3196,Z4112⟩,⟨(R u18 (R u1 Z833 1) 18),Z2089,Z3651,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u7 Z1132 7),Z2499,Z3902,(R u7 Z1132 7)⟩,⟨Z1436,Z2788,Z3996,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1453,(R Z2802 u114 114),Z4017⟩,⟨Z531,Z1790,Z3221,Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),Z2097,Z3704,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1186,(R (R Z2537 u97 97) u114 114),Z3913,Z1186⟩⟩,⟨⟨(R Z193 u66 66),Z1508,(R (R Z2938 u59 59) u61 61),Z4036⟩,⟨(R u80 Z603 80),Z1872,Z3331,Z4164⟩,⟨Z940,(R u98 Z2163 98),Z3786,Z940⟩,⟨Z1268,Z2636,Z3935,Z1268⟩⟩,⟨⟨(R u7 Z315 7),(R u127 (R u95 Z1594 95) 127),Z2994,Z4060⟩,⟨Z651,(R u34 Z1922 34),Z3500,Z651⟩,⟨(R u82 Z1007 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3833,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R Z2696 u114 114),Z3959,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1736 98),(R Z3094 u59 59),Z4079⟩,⟨(R u112 (R u80 Z810 80) 112),(R u112 (R u104 Z2054 104) 112),Z3589,(R u112 (R u80 Z810 80) 112)⟩,⟨(R u18 Z1087 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3881,(R u18 Z1087 18)⟩,⟨(R Z1391 u123 123),Z2755,Z3979,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1470 u31 31) u61 61),(R Z2881 u55 55),Z4022⟩,⟨Z554,(R Z1795 u97 97),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4127⟩,⟨(R u82 Z902 82),Z2106,Z3721,(R u82 Z902 82)⟩,⟨Z1212,(R u34 (R u18 Z2557 18) 34),Z3917,Z1212⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1535,(R (R Z2960 u123 123) u125 125),Z4044⟩,⟨Z622,Z1882,Z3339,Z622⟩,⟨Z961,Z2175,Z3801,Z961⟩,⟨Z1280,(R (R Z2646 u119 119) u123 123),Z3939,Z1280⟩⟩,⟨⟨(R u7 Z319 7),(R u127 (R u95 Z1599 95) 127),Z3001,Z4064⟩,⟨Z664,Z1958,Z3538,Z664⟩,⟨Z1032,Z2239,Z3842,Z1032⟩,⟨Z1349,Z2710,Z3964,Z1349⟩⟩,⟨⟨Z498,Z1751,(R (R Z3119 u123 123) u128 128),Z4093⟩,⟨(R u112 (R u80 Z818 80) 112),Z2064,Z3596,(R u112 (R u80 Z818 80) 112)⟩,⟨(R u82 Z1108 82),(R u63 Z2394 63),Z3885,(R u82 Z1108 82)⟩,⟨Z1404,Z2767,Z3983,Z1404⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u95 Z1476 95),(R u104 Z2901 104),Z4028⟩,⟨Z559,(R u104 (R u98 Z1826 98) 104),(R u63 Z3266 63),Z4131⟩,⟨(R u82 Z910 82),(R Z2115 u97 97),Z3735,(R u82 Z910 82)⟩,⟨Z1235,Z2598,Z3923,Z1235⟩⟩,⟨⟨(R u65 Z227 65),Z1545,Z2965,Z4048⟩,⟨Z628,Z1893,Z3463,Z628⟩,⟨Z967,(R Z2191 u59 59),Z3810,Z967⟩,⟨(R u18 Z1299 18),Z2656,Z3945,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u95 (R u80 Z1638 80) 95),Z3010,(R Z4069 u32 32)⟩,⟨Z703,(R u112 (R u104 Z2039 104) 112),Z3560,Z703⟩,⟨Z1053,(R Z2297 u61 61),Z3861,Z1053⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3969,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z518,Z1766,Z3177,Z4104⟩,⟨(R u112 (R u80 Z822 80) 112),Z2077,Z3635,(R u112 (R u80 Z822 80) 112)⟩,⟨(R u82 Z1120 82),(R u63 Z2401 63),Z3897,(R u82 Z1120 82)⟩,⟨(R Z1420 u32 32),Z2782,(R Z3987 u32 32),(R Z1420 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1490,Z2932,Z4032⟩,⟨Z575,Z1854,Z3319,Z4154⟩,⟨Z926,(R u34 Z2125 34),Z3765,Z926⟩,⟨Z1247,(R (R Z2619 u55 55) u59 59),Z3928,Z1247⟩⟩,⟨⟨(R u7 Z308 7),(R u127 (R u95 Z1586 95) 127),Z2972,Z4053⟩,⟨Z634,(R Z1901 u97 97),Z3488,Z634⟩,⟨(R u18 Z983 18),Z2211,Z3828,(R u18 Z983 18)⟩,⟨(R u82 Z1322 82),Z2681,Z3951,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),(R Z3017 u114 114),(R Z4075 u32 32)⟩,⟨(R (R Z747 u16 16) u31 31),(R u112 (R u104 Z2045 104) 112),Z3577,(R (R Z747 u16 16) u31 31)⟩,⟨Z1069,Z2320,Z3873,Z1069⟩,⟨(R u95 Z1378 95),(R (R Z2748 u119 119) u125 125),Z3975,(R u95 Z1378 95)⟩⟩,⟨⟨Z525,Z1780,(R Z3198 u61 61),Z4113⟩,⟨(R u18 (R u1 Z836 1) 18),Z2091,Z3670,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2511,(R Z3903 u32 32),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1439,Z2789,Z3998,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1455,(R Z2805 u114 114),Z4018⟩,⟨Z532,Z1791,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4121⟩,⟨(R u82 (R u65 Z864 65) 82),Z2100,Z3706,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1189,(R (R Z2538 u97 97) u114 114),Z3914,Z1189⟩⟩,⟨⟨Z194,Z1509,Z2948,Z4038⟩,⟨(R Z615 u108 108),Z1874,Z3333,Z4165⟩,⟨Z950,(R (R Z2166 u108 108) u110 110),Z3787,Z950⟩,⟨Z1271,(R (R Z2641 u119 119) u123 123),Z3936,Z1271⟩⟩,⟨⟨(R u7 Z316 7),(R u127 (R u95 Z1595 95) 127),Z2995,Z4061⟩,⟨Z653,(R u104 (R u98 Z1932 98) 104),Z3505,Z653⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3835,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R Z2697 u114 114),Z3961,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1739 98),(R Z3096 u59 59),Z4081⟩,⟨(R u112 (R u80 Z812 80) 112),(R u112 (R u104 Z2055 104) 112),Z3591,(R u112 (R u80 Z812 80) 112)⟩,⟨(R u18 Z1089 18),(R (R Z2327 u110 110) u125 125),Z3882,(R u18 Z1089 18)⟩,⟨Z1394,Z2756,Z3980,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1471 u31 31) u61 61),(R (R Z2883 u40 40) u55 55),Z4023⟩,⟨Z556,(R Z1796 u97 97),(R u63 Z3235 63),Z4128⟩,⟨(R u82 Z903 82),Z2109,Z3722,(R u82 Z903 82)⟩,⟨Z1215,(R u34 (R u18 Z2560 18) 34),Z3918,Z1215⟩⟩,⟨⟨(R u1 Z211 1),Z1539,(R (R Z2961 u123 123) u125 125),Z4045⟩,⟨Z624,Z1886,Z3341,Z624⟩,⟨Z962,Z2177,Z3803,Z962⟩,⟨Z1282,Z2647,Z3940,Z1282⟩⟩,⟨⟨(R u7 Z320 7),(R u95 Z1600 95),Z3003,(R Z4065 u32 32)⟩,⟨Z665,(R (R Z1979 u40 40) u55 55),Z3539,Z665⟩,⟨Z1037,Z2243,Z3854,Z1037⟩,⟨Z1355,(R (R Z2721 u55 55) u61 61),Z3965,Z1355⟩⟩,⟨⟨Z512,Z1752,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4097⟩,⟨(R u112 (R u80 Z819 80) 112),Z2065,Z3613,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u82 Z1109 82),(R u63 Z2396 63),Z3886,(R u82 Z1109 82)⟩,⟨Z1410,Z2768,Z3984,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u95 Z1484 95),(R (R Z2907 u119 119) u128 128),Z4029⟩,⟨Z561,(R u98 Z1828 98),(R u63 Z3269 63),Z4132⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2117,Z3739,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1236,Z2604,Z3924,Z1236⟩⟩,⟨⟨(R u65 Z237 65),Z1546,Z2966,Z4049⟩,⟨Z630,Z1894,Z3464,Z630⟩,⟨Z969,(R Z2193 u59 59),Z3813,Z969⟩,⟨(R u18 Z1303 18),Z2678,(R Z3946 u32 32),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u80 Z1644 80),(R Z3013 u114 114),(R Z4071 u32 32)⟩,⟨(R Z722 u110 110),(R u104 Z2041 104),Z3572,(R Z722 u110 110)⟩,⟨Z1058,(R Z2299 u61 61),Z3862,Z1058⟩,⟨(R (R Z1367 u31 31) u59 59),Z2732,Z3970,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z519,Z1768,Z3194,Z4110⟩,⟨(R u112 (R u80 Z823 80) 112),Z2086,Z3639,(R u112 (R u80 Z823 80) 112)⟩,⟨(R u82 Z1121 82),(R u63 Z2402 63),Z3900,(R u82 Z1121 82)⟩,⟨Z1427,Z2783,(R Z3988 u32 32),Z1427⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1500,(R (R Z2933 u59 59) u61 61),Z4033⟩,⟨(R Z588 u16 16),Z1860,Z3325,Z4156⟩,⟨Z934,(R u34 Z2134 34),Z3773,Z934⟩,⟨Z1248,(R (R Z2620 u55 55) u59 59),Z3929,Z1248⟩⟩,⟨⟨(R u7 Z309 7),(R u127 (R u95 Z1588 95) 127),Z2978,Z4054⟩,⟨Z637,(R Z1903 u97 97),Z3489,Z637⟩,⟨(R u18 Z985 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3829,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),Z2682,Z3955,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z3071,(R Z4076 u32 32)⟩,⟨(R u95 (R u80 Z753 80) 95),(R u112 (R u104 Z2046 104) 112),Z3578,(R u95 (R u80 Z753 80) 95)⟩,⟨Z1070,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3874,Z1070⟩,⟨(R u95 Z1379 95),(R (R Z2750 u119 119) u125 125),Z3976,(R u95 Z1379 95)⟩⟩,⟨⟨Z528,Z1781,(R Z3199 u61 61),Z4114⟩,⟨(R u18 (R u1 Z838 1) 18),Z2093,Z3682,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u95 Z1166 95),Z2512,Z3906,(R u95 Z1166 95)⟩,⟨Z1440,Z2793,Z4006,Z1440⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
