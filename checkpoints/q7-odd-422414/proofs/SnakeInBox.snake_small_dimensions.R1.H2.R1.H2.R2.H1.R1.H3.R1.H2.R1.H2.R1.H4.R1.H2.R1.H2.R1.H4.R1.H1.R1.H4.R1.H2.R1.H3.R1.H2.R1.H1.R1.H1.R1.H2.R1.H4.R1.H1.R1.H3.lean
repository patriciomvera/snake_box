import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2522839 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 368681) (lf 5436416071) (lf 132506789224625)) (node (node (lf 96216999387271) (lf 14630469699) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 16175079633) (lf 3522841)) (node (lf 47830836371475) (lf 7852171315) (lf 51133398212635) (lf 3408215)) (node (lf 121508719730829) (lf 68723570860077) (lf 123709555343520) (lf 102264245534736))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 30239724199943) (lf 15638143177) (lf 112434528969722038816768052)) (node (node (lf 82208726765350394861289480) (lf 15369715802) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 97318524510375) (lf 102157552558725185994768402) (lf 3326245)) (node (lf 1269787) (lf 9002857885867424759956) (lf 68725987057755) (lf 3539297)) (node (lf 720663361889681550) (lf 139100906021021) (lf 1908903) (lf 12482723864))) (node (node (node (lf 2885787659) (lf 12885426230) (lf 2885787659) (lf 2885787659)) (lf 12416524455) (lf 7315628109) (lf 1711436585662906428)) (node (node (lf 3422724115) (lf 1876088) (lf 3422724115) (lf 3422724115)) (lf 106114751783085) (lf 7852433429) (lf 3408183)) (node (lf 87421711769739) (lf 66524816023605) (lf 139103053766869) (lf 3482023)) (node (lf 18143888220177) (lf 1441187618913452064) (lf 15906463915) (lf 102265050841116))) (node (node (node (lf 15944059559947) (lf 15369453626) (lf 15944059559947) (lf 15944059559947)) (lf 102816082649227) (lf 114362766901390) (lf 3350935)) (node (lf 7748434236364146507923) (lf 7084346957107568115856) (lf 1777753) (lf 3547567)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3539321)) (node (lf 106113677893777) (lf 696393) (lf 16980484269) (lf 105563719991326)))) (node (node (node (node (lf 1204363) (lf 704547) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 7047094345) (lf 132506722107568)) (node (node (lf 11745239183) (lf 983107) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 123709085556881) (lf 3522845)) (node (lf 47832447049751) (lf 4094074901) (lf 1558295504352788506) (lf 3359067)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 827491) (lf 123154966773776))) (node (node (node (lf 10134610055) (lf 105564793733166) (lf 10134610055) (lf 10134610055)) (lf 11745419399) (lf 1486229663507824650) (lf 138554908639444)) (node (node (lf 97317584773263) (lf 138553095848026) (lf 97317584773263) (lf 97317584773263)) (lf 96768768688270) (lf 14228807826) (lf 3326247)) (node (lf 50029725442067) (lf 1396146674501730326) (lf 51133398229021) (lf 3342691)) (node (lf 87421510402190) (lf 139101174472877) (lf 15235342503) (lf 14630469656))) (node (node (node (lf 2885902347) (lf 15033172022) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 14832738507) (lf 139104597410012)) (node (node (lf 5570224147) (lf 16107110512) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 14295916693) (lf 3211577)) (node (lf 120407060603027) (lf 66524279021593) (lf 139103053766813) (lf 3506547)) (node (lf 53328528777233) (lf 106115557105825) (lf 129757540335786) (lf 119857237147676))) (node (node (node (lf 918820095555379338) (lf 138550948364346) (lf 918820095555379338) (lf 918820095555379338)) (lf 6862972516324592599178) (lf 1712209) (lf 3547567)) (node (lf 10182981059645284720658) (lf 32439284441139) (lf 53332287348761) (lf 3342661)) (node (lf 8043618172539877081226) (lf 846779546229620890) (lf 1585320401323098192) (lf 3391869)) (node (lf 864779649745649808) (lf 1876169) (lf 925743) (lf 123155906297886)))) (node (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 7047028745) (lf 1666395641519816754)) (node (node (lf 96217938911367) (lf 827478) (lf 96217938911367) (lf 96217938911367)) (lf 26941189349415) (lf 132505178546321) (lf 3473695)) (node (lf 10134634630) (lf 12685058227) (lf 120960977617098) (lf 3539291)) (node (lf 10551681742394114621454) (lf 106115557187765) (lf 1876195) (lf 9664659472))) (node (node (node (lf 13355901063) (lf 123156980039726) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 14698504331) (lf 1693419988130267224)) (node (node (lf 6493974569610265067656) (lf 15033319520) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622125) (lf 6241820755) (lf 3326251)) (node (lf 32437673615379) (lf 66524279136309) (lf 68725987057693) (lf 3342697)) (node (lf 35736342749213) (lf 7084401006900703232156) (lf 66528037642313) (lf 933912))) (node (node (node (lf 9597722763) (lf 933942) (lf 9597722763) (lf 9597722763)) (lf 8560118009301034123400) (lf 14027432077) (lf 1139544861982818492)) (node (node (lf 10134659219) (lf 16912449656) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 16443482325) (lf 3506491)) (node (lf 102815008776339) (lf 12886417576) (lf 123709890863261) (lf 3309941)) (node (lf 53330676293657) (lf 106115490054304) (lf 68727060930637) (lf 10469916700))) (node (node (node (lf 17043571204107) (lf 123158187999296) (lf 17043571204107) (lf 17043571204107)) (lf 3288702989) (lf 62128917192721) (lf 3457297)) (node (lf 117110136348821) (lf 63225610002451) (lf 66526963769417) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 1585320401054597152) (lf 3539325)) (node (lf 319523) (lf 125358554317000) (lf 7584194641) (lf 10604134430)))) (node (node (node (node (lf 2617368583) (lf 933923) (lf 2617368583) (lf 2617368583)) (lf 1026919682631073954) (lf 13490512009) (lf 68727597867123)) (node (node (lf 6420178585566483398790) (lf 983126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3154468903) (lf 63227757764691) (lf 3195173)) (node (lf 48932092911641) (lf 12416622741) (lf 120410617757850) (lf 3408225)) (node (lf 1288046537603203086) (lf 103916399665309) (lf 1908963) (lf 286744))) (node (node (node (lf 22541666230281) (lf 11677876270) (lf 22541666230281) (lf 22541666230281)) (lf 3825541129) (lf 6241755211) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 16108003440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688721) (lf 7852466261) (lf 3277107)) (node (lf 50031738740763) (lf 31339772715033) (lf 123709890978005) (lf 3244399)) (node (lf 53328528793625) (lf 9298023808193998979228) (lf 16175145129) (lf 10469269532))) (node (node (node (lf 13624270987) (lf 12482797626) (lf 13624270987) (lf 13624270987)) (lf 10994466657705893576714) (lf 14027415751) (lf 3227907)) (node (lf 14161207443) (lf 106114751733905) (lf 1540279456911474758) (lf 3408193)) (node (lf 120409073901723) (lf 33539064422427) (lf 8265136760400524181660) (lf 3408249)) (node (lf 123705863954589) (lf 614467) (lf 16980517101) (lf 10940039198))) (node (node (node (lf 9961448974183116652550) (lf 12885835840) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11879686315) (lf 14027432081) (lf 3326229)) (node (lf 30238650343447) (lf 98968060313746) (lf 15034163412) (lf 3342667)) (node (lf 103914386186381) (lf 35738222026781) (lf 123709622460577) (lf 86871082516496)) (node (lf 1368227) (lf 13490512007) (lf 7583965233) (lf 11678277678))))) (node (node (node (node (node (lf 1138823) (lf 12885426211) (lf 1138823) (lf 1138823)) (lf 434217) (lf 5973286983) (lf 132506990739664)) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (lf 11879686285) (lf 15101206673) (lf 3244315)) (node (lf 47832446984211) (lf 4094107701) (lf 1558296054712647754) (lf 3424599)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 1013430876934635680) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (lf 10846892702916925472774) (lf 14564270217) (lf 112434676543674628493180980)) (node (node (lf 82209907429036952849072140) (lf 131956025983066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524510351) (lf 102158438002440724053245970) (lf 3162407)) (node (lf 32437673631771) (lf 11437233557518980268054) (lf 53332555816989) (lf 3162467)) (node (lf 87971601793174) (lf 106115557138589) (lf 15637995687) (lf 12885426200))) (node (node (node (lf 1812062219) (lf 548918) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 6241755149) (lf 1711436585126035516)) (node (node (lf 5570207763) (lf 16912449637) (lf 5570207763) (lf 5570207763)) (lf 97318524526737) (lf 14564368595) (lf 3424567)) (node (lf 102815008792731) (lf 35737953443865) (lf 121510733455517) (lf 3359091)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 15235375275) (lf 105563585773596))) (node (node (node (lf 24740957921293) (lf 131953878499386) (lf 24740957921293) (lf 24740957921293)) (lf 12550791339) (lf 13960298638) (lf 3416479)) (node (lf 1220629) (lf 8855234388183685070992) (lf 53332287348821) (lf 3178821)) (node (lf 8043618172539944263826) (lf 103916399648939) (lf 1843297) (lf 3187075)) (node (lf 123705863938193) (lf 11953940565911115726914) (lf 139104396091597) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 1335382) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 5436416009) (lf 1085497268139327664)) (node (node (lf 96217938911371) (lf 16912449603) (lf 96217938911371) (lf 96217938911371)) (lf 15906218125) (lf 132505178579089) (lf 3359007)) (node (lf 47832446984199) (lf 7852236853) (lf 121510733439179) (lf 3391835)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 860261) (lf 15369109520))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (lf 783718705347707014) (lf 1679563) (lf 138554908639412)) (node (node (lf 114910844559503) (lf 15033213024) (lf 114910844559503) (lf 114910844559503)) (lf 96768768655502) (lf 14631461010) (lf 3375401)) (node (lf 32437539397643) (lf 1396146124410372118) (lf 68725718605853) (lf 3178857)) (node (lf 1318945) (lf 139101174472861) (lf 1630375) (lf 15033171992))) (node (node (node (lf 5033385995) (lf 827446) (lf 5033385995) (lf 5033385995)) (lf 12416524425) (lf 15906480331) (lf 139104597409980)) (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 132503030849705) (lf 14832836821) (lf 3359035)) (node (lf 102814874558603) (lf 94298575369917379513745432) (lf 139103322218709) (lf 3539315)) (node (lf 53330676293661) (lf 106115288670369) (lf 15839346858) (lf 123155772080156))) (node (node (node (lf 918828891648401546) (lf 12885450816) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094009387) (lf 53331750395921) (lf 3383707)) (node (lf 10182981059645553156114) (lf 63225610018867) (lf 66526426882121) (lf 3162439)) (node (lf 1286173) (lf 103366643826858) (lf 12986944727638820388896) (lf 3416479)) (node (lf 1008894837821505680) (lf 1745101) (lf 24562761774) (lf 10604027934)))) (node (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (lf 1482925) (lf 14027399367) (lf 1666395641519685682)) (node (node (lf 10671480967) (lf 1876054) (lf 10671480967) (lf 10671480967)) (lf 3288719403) (lf 132506252353681) (lf 3490079)) (node (lf 10604437638) (lf 12148170901) (lf 120960977617050) (lf 3277149)) (node (lf 1288047087694594070) (lf 106115557187757) (lf 1908965) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 11677769774) (lf 13356032135) (lf 13356032135)) (lf 7046766631) (lf 1663115) (lf 1693419988130267192)) (node (node (lf 7674566190327676371080) (lf 15033368672) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622121) (lf 7852433491) (lf 3359023)) (node (lf 50029859659795) (lf 35737953558569) (lf 68725718556701) (lf 3244397)) (node (lf 53328528793629) (lf 9298023808194401697948) (lf 66528037642281) (lf 983064))) (node (node (node (lf 10403029131) (lf 983094) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 15906611405) (lf 3162371)) (node (lf 12013707411) (lf 106114751766673) (lf 16443416725) (lf 3522875)) (node (lf 120407194820755) (lf 1531963) (lf 139103322218653) (lf 3342709)) (node (lf 53330676293649) (lf 106115489988768) (lf 68727060930605) (lf 10469965852))) (node (node (node (lf 17043571204103) (lf 12885729344) (lf 17043571204103) (lf 17043571204103)) (lf 7315267629) (lf 12396716473473078755400) (lf 3178773)) (node (lf 116560313360530) (lf 92484965266054652776169490) (lf 66526963769369) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 12986944727638820388896) (lf 3383707)) (node (lf 352291) (lf 1630279) (lf 7584194609) (lf 10604183582)))) (node (node (node (node (lf 4764852231) (lf 1335410) (lf 4764852231) (lf 4764852231)) (lf 1368103) (lf 14564335817) (lf 66528306159701)) (node (node (lf 1187857) (lf 16912449622) (lf 1187857) (lf 1187857)) (lf 3154468879) (lf 63228026200147) (lf 3227941)) (node (lf 84628054252200188107210772) (lf 16443187381) (lf 1810525) (lf 3440993)) (node (lf 88521357615255) (lf 139100906021045) (lf 15638225095) (lf 1335320))) (node (node (node (lf 40133852274697) (lf 11677925422) (lf 40133852274697) (lf 40133852274697)) (lf 7046897705) (lf 5167996941) (lf 68727329235005)) (node (node (lf 1204243) (lf 933989) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 5973385237) (lf 3309875)) (node (lf 50031738707979) (lf 66524279136297) (lf 123709890977997) (lf 3285391)) (node (lf 35736342749201) (lf 1581121) (lf 1080992018976014504) (lf 10940022812))) (node (node (node (lf 11476885643) (lf 12482953274) (lf 11476885643) (lf 11476885643)) (lf 102816082665643) (lf 14027415695) (lf 3285391)) (node (lf 12013756563) (lf 132504104607913) (lf 1540279456911474710) (lf 3440961)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 9298167940976811344028) (lf 3424633)) (node (lf 106113677910161) (lf 680003) (lf 16175177933) (lf 95668115193886))) (node (node (node (lf 87420906365067) (lf 12885884992) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 15101206729) (lf 3375385)) (node (lf 47830836387863) (lf 1482805) (lf 14564360392) (lf 3293521)) (node (lf 121506572230797) (lf 68723839311931) (lf 123709823844560) (lf 10939924496)) (node (lf 1400995) (lf 13490512007) (lf 62129722695729) (lf 442403))))) (node (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 7047028807) (lf 132506990739632)) (node (node (lf 96217938927759) (lf 16107044931) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 16174948497) (lf 3391773)) (node (lf 30238650327047) (lf 3825639445) (lf 1558296054712647706) (lf 3490135)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 1859683) (lf 9664380944))) (node (node (node (lf 10134560903) (lf 11677384750) (lf 10134560903) (lf 10134560903)) (lf 10846928731713944436742) (lf 15638012041) (lf 112434676557187076642734132)) (node (node (lf 82209907429036952849072136) (lf 14630666330) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524477583) (lf 102158438020455122562727954) (lf 3211559)) (node (lf 50029859676187) (lf 1396146674501828646) (lf 51133398294557) (lf 3228003)) (node (lf 87971601793166) (lf 139101174472885) (lf 1859783) (lf 548888))) (node (node (node (lf 2885804043) (lf 704566) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 7315496973) (lf 139104664527069)) (node (node (lf 1812127763) (lf 16913309820) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 14832804051) (lf 3506487)) (node (lf 120407194837147) (lf 66524816023593) (lf 139103053766861) (lf 3391859)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 15839543498) (lf 10469531676))) (node (node (node (lf 42333143965709) (lf 12483182650) (lf 42333143965709) (lf 42333143965709)) (lf 11745452171) (lf 13960265870) (lf 3449251)) (node (lf 15944596496403) (lf 8855301943827363070096) (lf 53332287348809) (lf 3260741)) (node (lf 8043618172539944263818) (lf 103916399583387) (lf 53332555800657) (lf 3219847)) (node (lf 123708011454621) (lf 1679561) (lf 139104396091565) (lf 10603905054)))) (node (node (node (node (lf 1335443) (lf 14630469667) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 7047159881) (lf 64329148424243)) (node (node (lf 10671480971) (lf 14630469718) (lf 10671480971) (lf 10671480971)) (lf 8707709976289488486540) (lf 132506252353737) (lf 3408159)) (node (lf 86871553228934) (lf 7852171285) (lf 121510733373595) (lf 3440987)) (node (lf 8117414157133615890572) (lf 68723570810909) (lf 893029) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 11677646894) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 14698520779) (lf 134705476960436)) (node (node (lf 114910844559501) (lf 15369764960) (lf 114910844559501) (lf 114910844559501)) (lf 96218677297294) (lf 1744981) (lf 3244331)) (node (lf 50029725442059) (lf 1515577) (lf 68725987057749) (lf 3211625)) (node (lf 18144022470681) (lf 139100905971869) (lf 127558517047462) (lf 1875992))) (node (node (node (lf 5033517067) (lf 1876022) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 14832771277) (lf 139104597278908)) (node (node (lf 5570256915) (lf 983154) (lf 5570256915) (lf 5570256915)) (lf 106114751783057) (lf 16443449557) (lf 3391803)) (node (lf 120407060603019) (lf 12886417588) (lf 123709890928797) (lf 3178869)) (node (lf 35736342700049) (lf 869298094524989600) (lf 15168258218) (lf 15369207836))) (node (node (node (lf 918828892453707914) (lf 12885606464) (lf 918828892453707914) (lf 918828892453707914)) (lf 3020251149) (lf 62128917192777) (lf 3391755)) (node (lf 99516339626131) (lf 32439284424723) (lf 66526426882073) (lf 3211591)) (node (lf 51129237069845) (lf 103366643826842) (lf 1585320401323098144) (lf 3441021)) (node (lf 1008911880453062800) (lf 1876173) (lf 1974385) (lf 15369224222)))) (node (node (node (node (lf 2617319431) (lf 16107044899) (lf 2617319431) (lf 2617319431)) (lf 1876141) (lf 14564270279) (lf 1666395090623021106)) (node (node (lf 11745222791) (lf 16107044950) (lf 11745222791) (lf 11745222791)) (lf 3288719399) (lf 8855446076609772716176) (lf 3522847)) (node (lf 48932092846103) (lf 16443154611) (lf 120960977551514) (lf 3318163)) (node (lf 1288047087694594062) (lf 106115557187741) (lf 1941733) (lf 10469212184))) (node (node (node (lf 7305658333200028598407) (lf 15369355310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825606697) (lf 14698504331) (lf 1693419988130136120)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622097) (lf 5704933397) (lf 3440943)) (node (lf 32437673615371) (lf 35737953558553) (lf 68725718491165) (lf 3309933)) (node (lf 18144022437905) (lf 9298023808194401632412) (lf 13282160193960214593576) (lf 16912449560))) (node (node (node (lf 10403045515) (lf 16912449590) (lf 10403045515) (lf 10403045515)) (lf 32438747504683) (lf 14832738445) (lf 3187075)) (node (lf 10403111059) (lf 132504104607917) (lf 9003002018649834406036) (lf 3350935)) (node (lf 102815008776331) (lf 33539064487979) (lf 139103053717661) (lf 3252619)) (node (lf 88521357631633) (lf 106115221553312) (lf 68726792233005) (lf 138548935098396))) (node (node (node (lf 25840603766799) (lf 15369502784) (lf 25840603766799) (lf 25840603766799)) (lf 4094009357) (lf 15101206733) (lf 3227925)) (node (lf 1237015) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3244363)) (node (lf 103914654638235) (lf 35738222026805) (lf 123709890961617) (lf 9663873040)) (node (lf 417827) (lf 1468213065706651654) (lf 7584161873) (lf 138549069316126)))) (node (node (node (node (lf 2617434119) (lf 983075) (lf 2617434119) (lf 2617434119)) (lf 30239724216359) (lf 15638077641) (lf 68727597867093)) (node (node (lf 44533509398541) (lf 123159932829786) (lf 44533509398541) (lf 44533509398541)) (lf 3154436111) (lf 63228026216531) (lf 3260709)) (node (lf 84628054252200188107210760) (lf 12685058197) (lf 53332555817045) (lf 3490145)) (node (lf 88521357615247) (lf 103916399599773) (lf 15638225063) (lf 11677319192))) (node (node (node (lf 110512261177481) (lf 138550143057966) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678582280) (lf 6241787981) (lf 1711436585663037532)) (node (node (lf 1543675923) (lf 1876082) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 7852499029) (lf 3326259)) (node (lf 85232590957988797898440714) (lf 66524279136281) (lf 139103322218715) (lf 3309935)) (node (lf 53328528793617) (lf 35738222010417) (lf 15906660555) (lf 95667980976156))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 11745468587) (lf 13624729743) (lf 3293443)) (node (lf 14161240211) (lf 132503030800529) (lf 1540279456911376406) (lf 3506497)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 9298167940976811278492) (lf 3449251)) (node (lf 123705863954577) (lf 811075) (lf 16175177901) (lf 10603642910))) (node (node (node (lf 9731956875) (lf 138551351017536) (lf 9731956875) (lf 9731956875)) (lf 11611234445) (lf 16174948553) (lf 3424537)) (node (lf 47832447000599) (lf 3825639475) (lf 15034163400) (lf 3162451)) (node (lf 121508719730843) (lf 68723570860085) (lf 123709823844512) (lf 95667175669776)) (node (lf 1466531) (lf 1630343) (lf 132507057856689) (lf 1335350))))) (node (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 5973352521) (lf 132506990543024)) (node (node (lf 10671497359) (lf 933955) (lf 10671497359) (lf 10671497359)) (lf 12684992653) (lf 132506252353741) (lf 3490077)) (node (lf 47830836371463) (lf 7852204085) (lf 1558296054712582170) (lf 3539287)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 1594329250314862626) (lf 119856431841296))) (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (lf 11745435815) (lf 1663051) (lf 139104664330421)) (node (node (lf 114908697059469) (lf 14630715482) (lf 114908697059469) (lf 114908697059469)) (lf 96768768688294) (lf 120410819158163) (lf 3309863)) (node (lf 32437539397651) (lf 1396146674501828630) (lf 68725718605901) (lf 3309923)) (node (lf 87971601760398) (lf 106115557073053) (lf 1859751) (lf 704536))) (node (node (node (lf 5033287691) (lf 14630469686) (lf 5033287691) (lf 5033287691)) (lf 11879653513) (lf 14027432139) (lf 139104664527037)) (node (node (lf 3422740499) (lf 16107061360) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 16443416787) (lf 3522871)) (node (lf 102814874558611) (lf 66524816023577) (lf 121510733389981) (lf 3424627)) (node (lf 35736342732817) (lf 106115557171361) (lf 15839543466) (lf 10469687324))) (node (node (node (lf 86321394720907) (lf 12483231802) (lf 86321394720907) (lf 86321394720907)) (lf 12550758539) (lf 13557612686) (lf 3514795)) (node (lf 46731190542357) (lf 1466419) (lf 66526963769431) (lf 3293509)) (node (lf 8043618171440365453450) (lf 102816351084699) (lf 53332555800609) (lf 3375485)) (node (lf 123708011454609) (lf 1745097) (lf 9298240007367613317292) (lf 119857371365406)))) (node (node (node (node (lf 89070240874630) (lf 14631067738) (lf 89070240874630) (lf 89070240874630)) (lf 1482921) (lf 5973286921) (lf 1666395641519816786)) (node (node (lf 11745222795) (lf 15033172054) (lf 11745222795) (lf 11745222795)) (lf 1433647) (lf 123709085524113) (lf 3440927)) (node (lf 10604437650) (lf 12416622771) (lf 120410684874907) (lf 3490139)) (node (lf 1302559) (lf 68723570745373) (lf 958565) (lf 9664610320))) (node (node (node (lf 11208417415) (lf 119858445107246) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 1794251) (lf 66528305946681)) (node (node (lf 114910844690577) (lf 131956428636256) (lf 114910844690577) (lf 114910844690577)) (lf 1450033) (lf 5973385299) (lf 3309867)) (node (lf 50031738724379) (lf 35737953558581) (lf 68725987057741) (lf 3309929)) (node (lf 18144022470673) (lf 139100905906333) (lf 1908841) (lf 16107044888))) (node (node (node (lf 80396297311661228071944203) (lf 16107044918) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15637749897) (lf 15906513101) (lf 139104060407996)) (node (node (lf 5570453523) (lf 16912449650) (lf 5570453523) (lf 5570453523)) (lf 132504104607919) (lf 14564368533) (lf 3440955)) (node (lf 120409073885339) (lf 12416614568) (lf 139103322218701) (lf 3277173)) (node (lf 53328528744465) (lf 106115490054320) (lf 1941613) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 119859653066816) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 53331750363153) (lf 3244303)) (node (lf 117108525670547) (lf 63225878470707) (lf 66526963769429) (lf 3260743)) (node (lf 51131384569877) (lf 103366643761306) (lf 1585320401323032608) (lf 3506557)) (node (lf 1335331) (lf 1876181) (lf 7584194665) (lf 131951999451166)))) (node (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (lf 1876149) (lf 15638012103) (lf 2007157)) (node (node (lf 11745353871) (lf 933974) (lf 11745353871) (lf 11745353871)) (lf 3288719375) (lf 1728595) (lf 3178789)) (node (lf 48932092846101) (lf 12685090997) (lf 990912328639266970) (lf 3375457)) (node (lf 1288047087694561294) (lf 139101174472891) (lf 2007269) (lf 10603446296))) (node (node (node (lf 40133315338247) (lf 131953073193006) (lf 40133315338247) (lf 40133315338247)) (lf 7046832169) (lf 5436448843) (lf 1693419987324829752)) (node (node (lf 7674638256168252850312) (lf 16107044965) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446959) (lf 6241853525) (lf 3162419)) (node (lf 50029859659787) (lf 66524816023607) (lf 105181121531399715324264476) (lf 3342701)) (node (lf 35736342749209) (lf 9298010295745849426076) (lf 16175145161) (lf 86871887822876))) (node (node (node (lf 11476787339) (lf 105565599039546) (lf 11476787339) (lf 11476787339)) (lf 32438747488267) (lf 15906480269) (lf 3195139)) (node (lf 12013723795) (lf 132503030833297) (lf 48934106587159) (lf 3375425)) (node (lf 120407194820747) (lf 33539064487963) (lf 139103053652125) (lf 3375481)) (node (lf 106113677910173) (lf 581699) (lf 13429734148748914294828) (lf 10603487262))) (node (node (node (lf 25840603750411) (lf 131954281152576) (lf 25840603750411) (lf 25840603750411)) (lf 7315365933) (lf 16174948557) (lf 3277077)) (node (lf 17044108140563) (lf 102816485367955) (lf 123159866671304) (lf 3260747)) (node (lf 121506840682651) (lf 35738222026797) (lf 123709890896033) (lf 85771570872336)) (node (lf 811043) (lf 1646791) (lf 7584161841) (lf 11677319203)))) (node (node (node (node (lf 4764917767) (lf 1335416) (lf 4764917767) (lf 4764917767)) (lf 30239321546759) (lf 14027399305) (lf 68727597867061)) (node (node (lf 44533509398537) (lf 14630559834) (lf 44533509398537) (lf 44533509398537)) (lf 11142049619144025096206) (lf 50033618214931) (lf 3309861)) (node (lf 84628054252200188107194376) (lf 16443220149) (lf 53332555817037) (lf 3514795)) (node (lf 88521357582479) (lf 139100906021037) (lf 1908935) (lf 442392))) (node (node (node (lf 109962438189190) (lf 12482723894) (lf 109962438189190) (lf 109962438189190)) (lf 11879653543) (lf 7315529805) (lf 1711436585663037500)) (node (node (lf 1812111379) (lf 983141) (lf 1812111379) (lf 1812111379)) (lf 62126769446929) (lf 6241820693) (lf 3359031)) (node (lf 87421711769747) (lf 35737953542169) (lf 123709890977949) (lf 3342703)) (node (lf 53330676293663) (lf 1441187618913452080) (lf 15906660523) (lf 10469425180))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (lf 12550774955) (lf 13960298694) (lf 3326211)) (node (lf 14161436819) (lf 132504104607889) (lf 1540278906820018198) (lf 3522881)) (node (lf 6862900449933387776138) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3506553)) (node (lf 123708011454623) (lf 630857) (lf 16980484301) (lf 102265185058846))) (node (node (node (lf 87420906365063) (lf 704579) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 14027399313) (lf 3490073)) (node (lf 30238650327059) (lf 3557187605) (lf 1794139) (lf 3359063)) (node (lf 121508719763613) (lf 33539064438813) (lf 123709823778976) (lf 9664118800)) (node (lf 1859747) (lf 1646665) (lf 132507057660081) (lf 12482723875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae615c82bf1051 0xae43be82b70f05 0x234e20d83f08573 0x2356233841308c5) (w 0x1b5c345c7730d15 0x1ad246cc19311af 0x1dcc36b46b58eba 0x22bc27987ae91b7)) (q (w 0x4e40c948dd9192 0x238602b809891bf 0x1b7a471c47908c5 0x199c36e46df8cd2) (w 0x1d6a472c693078a 0x23a636d88e78eba 0x23b61e288eb8c66 0x1d82477c13910bd))) (q (q (w 0x23c634a86350cd2 0x1c6a359c7730d65 0x23d63ad88f38eba 0x1c5a47bc6350ae2) (w 0x1dcc3ab48f98d16 0x23f63b9871691f7 0x1c5c365c7730d95 0x11c43bc48ff86be)) (q (w 0x23a41e249018fde 0x23ec35f49038c6a 0x241627987a691f7 0x234a483c42f0a21) (w 0x242e2328909888e 0x243623c847f07e1 0xab234ac6690d29 0x13b43d5490f84c6)))) (q (q (q (w 0x228c29187ce9223 0x245609f81a49227 0x245e1e285f90ae1 0x237a48cc3f308cd) (w 0x5441b6491b8212 0x1f6c13187de923b 0x11c40e78570923f 0x248e04b82aa9243)) (q (w 0x119a492c1390329 0x6ec3c4490b9216 0x139c4824927837e 0x1192494c1ab0ae2) (w 0x7740d3492b8906 0x1ade3b186b6925b 0xefa497c3370649 0x1642e5493186f6))) (q (q (w 0x6e407c81969267 0x24de36586d6926b 0x77c0d3493986b6 0x24f634781969277) (w 0x21bc438853d10f9 0x25062ec8602927f 0x19d24a1c42f0f91 0x130c48446758eaa)) (q (w 0x1454289857d0afe 0xf0c46b8196928b 0x21f41ca8868928f 0xeac1d088569293) (w 0x1dac38c49499292 0x12042c0494b8ed2 0x253e04b81a4929b 0x20924a8c80b001d))))) (q (q (q (q (w 0x19ac3b34953812e 0x255e38f871c92ab 0x12342c049598dba 0x257633286c292b7) (w 0x23e42b7495f8652 0x1da43b586d892c3 0x1c224b2c3c312c7 0x25a638b89678ee6)) (q (w 0x1b324b5c6670da1 0x25be346896d8ed6 0x3a4b5c96b0e1d 0x259c3b3480f901e) (w 0x25ce2a488b492e3 0x3a4bac823001d 0x204c0074805900a 0x2006400800e9027))) (q (q (w 0x81433b873b0d39 0x1984374497781d2 0xfc24bcc6a107c6 0x153c2a5897b88f6) (w 0x25fe2be858112fb 0xfc24bdc53b12f5 0xf4a4c0c54f0a96 0xea43278983850a)) (q (w 0x261e4ac83c2930b 0x58a4c4c097105d 0xfc20b1c1650012 0x1dcc35f416588ea) (w 0x263647486349317 0xca44c7c98b0dad 0x264e33386c49323 0x19224cac6930652)))) (q (q (q (w 0x1c0a4cbc5950b2e 0x266e34789998eba 0x1dcc37f499d89ba 0x1a3a4d0c757133f) (w 0x264c19549a392ba 0x1ff400749a58d26 0x269e16083d28ffb 0x21144d4c3371131)) (q (w 0x15141f849ab90da 0x26be2738852935b 0x26ce42489b1908a 0x1da24dac99f0e2d) (w 0x199c34947698ed6 0x1bfe46d86fe8d27 0x212443883371165 0x199c38e856e936f))) (q (q (w 0xe4416382188ccf 0x216c449880b105a 0x2340d249b98502 0xaa24dec1551377) (w 0x196c35c49bf812e 0x86232dc69d05ea 0xf8a405c8931016 0x165c32549c18dc6)) (q (w 0x208c10c49c38b2a 0x17a44654823918a 0x271e2f485b4938b 0x198610286610d41) (w 0x692350c4310a29 0xe5c1b649c98116 0x27360ac81a89397 0x6a24e7c263054d)))))) (q (q (q (q (q (w 0x274e0aa89d18116 0x6a24eac2630b95 0x25b436049d7812e 0xcac4edc35d13b3) (w 0x277e0a981a293bb 0x1c2a4f0c153001d 0x279638089e38ed6 0x1d7449e49e78a0a)) (q (w 0x1ad4361493d8d86 0x1b0e16a83d28d6b 0x16404c49e98752 0x65a4f5c46508be) (w 0xde43ea49ed933a 0xde443249ef86f6 0xe2c41e49f18fa2 0x23940cb49f38f7a))) (q (q (w 0x1fe63fc800e93eb 0x27de3e581251139 0x27e620d84210c11 0x20ea4fdc05d0b95) (w 0x27fe41689fd89ce 0x1f2c45a852b1139 0x9ec14485ca9403 0x165422785e69407)) (q (w 0xf9c1f58494940b 0xd3c12283d2940f 0x1192504c31b069a 0x83c1a64a0b87fa) (w 0x84c1a7434d86a2 0xad41e24351841a 0x1b36366835a941b 0x1b3c3a3c75d0e8d)))) (q (q (q (w 0x1dce3b98742941f 0x258c1e04a118dae 0x190250ac6411427 0x1dac3604a1792c6) (w 0xdaa50dc7451433 0x25543a14a1d85ce 0x287e18b83b692ab 0x1d6c32086650ed9)) (q (w 0x1d6e23484648ccb 0x2886187831706d9 0x1e9a511c7690eb1 0x1ad41924a2583a2) (w 0x289e3b186528d6b 0x28a610280010d2e 0x18d230dc61b0c69 0x18643f94a2b89e6))) (q (q (w 0x1d163b58744945b 0x225c44d86191131 0x19ac3a18610945f 0x1b5c3a1c2e70cd7) (w 0x22cc19e87aa9463 0x28b651687f49467 0x194e32a86530001 0x195600180090221)) (q (w 0x23322b9c4f30ae5 0xca4195833d05de 0x28de32a81a8946b 0x28da51cc03108c9) (w 0x18643094a3782ae 0xd6c4ec832a9477 0x15862628560947b 0x28fe19a83370f65))))) (q (q (q (q (w 0x20a2520c93706bd 0xfc2521c825066e 0x19a43694a4588fa 0x1b4e2e786428cd3) (w 0x28aa523c6190c81 0x1b2c3b34a2b867a 0x292e04981a69493 0x293602d805d0b99)) (q (w 0x1732527c42f08cd 0xf1202cc05700b2 0x17642e34a51866e 0x193c268855894a7) (w 0x295e13182a894ab 0x193252aca550c95 0x192252cc61706e6 0xcf43d34a5b8bb2))) (q (q (w 0x297e19b87e094bb 0x692530c2ef0c29 0x26b2531c05b00ae 0x299628889ad8a82) (w 0xf04533c98f064d 0x27664ec835a94d3 0xc7c3244a6b946a 0xa141544a6d8c9e)) (q (w 0xa041544a6f84fe 0x8fc1544a7184f6 0x29d602d82ac94e7 0x2c253bc2ef06b9) (w 0x11f42324a7985b2 0x29f62db860294f7 0x193a53fc5cf0c05 0x1d8c37e4a8189a2)))) (q (q (q (w 0x1284541c6e30dfb 0x185c31a4a8587c6 0x1bce3b186f2950f 0x229a544c1df0345) (w 0x14e44bd49e193c2 0x2a2e2be858112f7 0x1fe2546c4810af5 0x54c547c093012e)) (q (w 0x69c0d180551312 0x2a462d785ac9313 0x942549c3970c99 0x1e32128c419082e) (w 0xadc54ac837056a 0xae454a4a97851e 0x2a6619e887a952b 0x2a6e049802f0351))) (q (q (w 0x1f0a54ec53b07e1 0x132c1f84a9f8706 0x2a8e04b84629543 0x1b0412986630d99) (w 0x1b3610982e48cc7 0x15fa552c4cd07e1 0x12043034aa783b2 0x2aae20a83f09553)) (q (w 0x2a7250cca190e15 0x13b431a4a9d8a72 0xab2557c619155b 0x11ec0b24ab184ca) (w 0x2814144898282cb 0x2ace04b84669307 0x3a55ac48108bd 0xc5c1e9479b8f36))))))) (q (q (q (q (q (q (w 0x84c1718ab787aa 0x289c3714ab9841e 0x28a2513c3e30002 0x3a55dc2e905da) (w 0x9141a74207840e 0x2afe1e983d1157b 0x692246c48d07e1 0x11342be4ac180f6)) (q (w 0xfac27d8ac38b02 0x35449d4ac587ca 0x25e41024ac7834a 0x15fc20d857c92f3) (w 0x2b2e1b9864e9593 0x1f1a566c4cd0c91 0xfc2567c88d025e 0x15b201ec211007a))) (q (q (w 0xfac2ae4987930e 0x11c42b8455b8ab6 0x2b46217845e8abb 0x1dfa569c53d0c99) (w 0x2b5e4128ad580ea 0x81256cc64d1079 0x23e42b6465b8cb6 0x2b7607d819295b7)) (q (w 0x47256fc76b0d19 0xc9a1a4c0390692 0x127417785051432 0x2b744b7835e9433) (w 0x24f41934ae18246 0x2b8e1c583c0927b 0xf02572c3150c59 0x5641b6498d931a)))) (q (q (q (w 0x2ba616d860495cf 0x92c0138419007d 0x13744da8570804f 0x1c2e56f870a8833) (w 0x2b7e09c850711be 0x2bae15785af0c11 0x2bb61a383c50c6e 0xdaa243c4870919)) (q (w 0x15c2246c315063e 0x2bc60ca8aef91f2 0x1e52579c1230325 0xfa57ac775035e) (w 0x8e05c80b50046 0xab257bc5210a0d 0xac4f54a7394e6 0x1542314af988ca))) (q (q (w 0x25a42b64afb80ba 0x17dc3194afd8a0a 0x197c36a86f895ff 0x1712580c0010852) (w 0x21c2324b038bbe 0x2c1e0a281a4960b 0x1c12584c1b90f39 0x2c2e19389939326)) (q (w 0xc9a586c2e7064d 0x2c3e0c989a39346 0x15b2588c5d91079 0x65a381c70311e6) (w 0x2c4e26d88f39336 0x64a577caef0325 0x2c56084899d933a 0x1e7258bc4f30ad9))))) (q (q (q (q (w 0xf4258cc77d039e 0xe843de4b1b8756 0x1484291883d163b 0x146c2908ad9163f) (w 0x2c2658487da95b3 0x1e72374c6e907c5 0x23f435f4b2189da 0x23f604681a88d7f)) (q (w 0x15ba4b1c9630c85 0xcf43ce4b2388d2 0x6ac0d14b25904a 0x1c1638f8704964f) (w 0x2ca639086df15c5 0x1f6a363c6e10d8d 0xb422f4b2b824a 0xe0c1ae402d88c6))) (q (q (w 0x182412683d4965b 0x12040164b2f85b6 0x1c7c3b786429663 0x1b1c195471d8e3a) (w 0x1df404387da9667 0x2cde270857a966b 0x64a59cc9690add 0x1d8c3714b3b8212)) (q (w 0x136a371c3e30e46 0x2cfe38d8b3d9332 0x14425a0c0871611 0x141a5a1c42d0a76) (w 0x26d42b44b458272 0x1b9c1f14b4789ba 0x2d260ef8ac28dcf 0x2cd60df81d31669)))) (q (q (q (w 0x4e40928b1d104d 0x2a0e54183e2963b 0x1c3a5a5c3c31051 0x236c384470f8e3e) (w 0x236e08483268e13 0xf3a594cb290ad9 0x132c2c04b4d86e6 0x14e44834b4f8afe)) (q (w 0x2d4e1ca836c96a3 0x10ac1f84b558286 0x2d662d7863096af 0x19025adc4690ae1) (w 0x6b456e4a499492 0x8ae0fc822a96bb 0x18b2314c5970c51 0x7f417c462d8b2e))) (q (q (w 0x9a60fd826885f3 0x16ea315c5970c55 0x16542f345bb8b26 0x2a561dd8a948bcf) (w 0x2b92547c08d151d 0x7cc12c4ae58b2e 0x16d62c585b484b3 0x10a2311c58f0c45)) (q (w 0x163c312442987b2 0x18862c786208c4b 0xbca17ac1f505e9 0x16342eb42f383ea) (w 0x12961ed84a48baf 0x128a250c3db0941 0x7c411244a387b6 0x88e0f88222844b)))))) (q (q (q (q (q (w 0x161a1fac3d707e9 0x162c4e3458783ee 0x2d7e0458ab0938f 0x27825b0ca5d1131) (w 0x23451b49e1903e 0x2c061ec8b00946f 0x25b1c1b511bd 0x197c000465d8cba)) (q (w 0x195e32b80008cbf 0x13a000c6590001 0x1a5c102404f8cda 0x19b634c82048cb3) (w 0x81234bc69b0409 0x1a7c10246998d3a 0x8f6355823c840b 0x17aa1f1c6e507c5))) (q (q (w 0x1cf42f5469b8e72 0x17ae39f85ea8d3b 0x13a342c76b0d09 0x1d7433e404f8ed6) (w 0x19c63a086708cfb 0x1a1a33fc71f0cfd 0x1b8434046878e3e 0x1a2637086888d03)) (q (w 0x1baa34fc7630e45 0x1d8c35146ab8ec6 0x195e3b286568d47 0x1c92336c7650cd9) (w 0x1d5400046e18eaa 0x1a5e3aa86968003 0x1bda372c73b0ddd 0x1cec34c46eb8e76)))) (q (q (q (w 0xf8e39d83e28d33 0x1972377c7150df5 0x1c54373465d8e2a 0x19e636a86788dcf) (w 0x1ac2354c6d50d51 0x1b5435e46b18daa 0x197e36a865e8d7b 0x3a0fcc1f9001d)) (q (w 0x7fc007420b8416 0x7be0f7800e83ff 0x3a0fdc1fb001d 0x82400741fd83fa) (w 0x1b56403800e8413 0x3a37bc7d9001d 0x205c00746fb9036 0x1c7e3dd800e8e2b))) (q (q (w 0x3a391c81f001d 0x1c10c400f8ef6 0x2e0058218800f 0x161a006c00d0431) (w 0x2b9210cc58907ba 0x16c4fd4587898e 0x1ce60d68ae08e4b 0x7e239dc3f308bd)) (q (w 0x25b41ae473d8066 0x1d060978b2c8e7f 0x1d56005800703f9 0x2b8a3aec3790781) (w 0xa40884763868e 0x1dae36f83c28ecb 0x1aea3bdc70b0329 0x2c2c26d46bb8cba))))) (q (q (q (q (w 0x18d44d084da8f77 0x209459281090fb3 0x1cfe39f868c900f 0x2cea40bc6c7064d) (w 0x4840d2481b824a 0x27ee0ca87da903f 0x141a1c4c3890cc1 0x4bc570c64312e2)) (q (w 0xf02596c3830a56 0x3ca5b2c37b068e 0x6140c480d1063a 0x197c39440f38346) (w 0xc760f1857e8313 0x18da5b3c5510912 0x16bc5b4c3c511d2 0x2dae3038603055e))) (q (q (w 0x2c00680070ff1 0x2dbe002816696db 0x1ef45b8c12515b9 0x2dce0d581e50f3a) (w 0x2cf634784ed1679 0x2d325bac3970c9d 0xdcc1e94b4d865a 0x116c40f850696ef)) (q (w 0x141a40fc5c5084e 0x109c417881f1656 0x173c31e481f8b8a 0x25c64b885049657) (w 0x14145bcc9e509b5 0x2dee24e84ed01f6 0x914241835105c5 0x19041b983d107a6)))) (q (q (q (w 0x20ec41e86190a36 0x20e441a83f10a96 0x161440f4b7d8aee 0x1d9c4b387730c1e) (w 0x1ef428d898316fa 0x1864416849d0aee 0x152c2a6883b107a 0x20d41f88539105e)) (q (w 0x2bfc1df481f9072 0x1dc43b686df11ce 0x20a452189f30c82 0x18642a6851b103e) (w 0x152c41e88391076 0x207e41b883507e2 0x1f6c3ce84ed100d 0x285c571480783be))) (q (q (w 0x1274403882913e6 0x2d3c4168b250356 0x20bc2a687bd0a36 0x152c41e86190a72) (w 0x20e441d881f100f 0x1f6240fc83507e2 0xcb41e847d981fa 0x207c240880693e7)) (q (w 0x20e441a83f11076 0x207e3858504900f 0x1f6c3ce812515ba 0x190257fc1ab03be) (w 0x25c61c1812f12e2 0x1d045bec60d0a09 0x1bfc1e24b7f8c82 0x13b41a380fb09b6)))))))) (q (q (q (q (q (q (q (w 0xae4414879d0fb6 0x6ac0f181e503b2 0x1e740928b7a9703 0x61a5c1c1dd0fb6) (w 0x49432687bd09a6 0x1712269c121163a 0x193258ec5850b9e 0xbbc5874b85898e)) (q (w 0xe2c4b28640970f 0x19324b2c6190a56 0x71c4b24b898742 0x2e3613f85e69717) (w 0x1e725c7c5c50b9a 0x19043b886df0ec6 0x1864414852b0716 0x3ec59e47638356))) (q (q (w 0x1f6c24e8b73167b 0x20b45b9c79d03be 0x2e4e07e84da9723 0x1b5c4cf879d09da) (w 0xae44128b25078a 0x20a40d5849d0906 0x20b441c88371722 0x20ec403857b0afa)) (q (w 0x2e5e01581f8972b 0x20943ecc33d0fb1 0x3f417787ba9733 0xe5c4138825067a) (w 0x12745cc8619107a 0x136c37f83be8f77 0x209424180fd0572 0xdcc3dd8829068e)))) (q (q (q (w 0x2e6430c883d0c9a 0x20dc41d8807169e 0x12743ce84cd09c2 0x20d41f88b95105a) (w 0x199431a46ff9072 0x136c07e88248ccb 0xf0436b899f0f77 0x20f41a3864d06e6)) (q (w 0x1ef45c887631052 0x127437f81ab1702 0x1384266882d0f3a 0x20d41f88837172a) (w 0x1bfe41c883b100e 0x2c4a5c8c6e70e5d 0x2e5627680fb036a 0x2d3a5cdc8071519))) (q (q (w 0x1bfc41a83f10902 0xf0452c8634973b 0x1c1c4cf86df0eae 0x175c3738734973f) (w 0x19b439685b48e6b 0x6260c482188e5b 0x285e571852b142d 0x2dac58886191731)) (q (w 0x12745b98829068e 0x13842bc882d0f3a 0x1bfc5ce81ab1736 0x145237fc8391076) (w 0x2c7431f4b11885e 0x1b643b987690c1e 0xe2c1e1842f0dae 0x2c4258ec1ab0c32))))) (q (q (q (q (w 0x1c1c34a8add0242 0x293a5cdc0fb09b6 0x20f45cf84d907e6 0x20a415c8347163a) (w 0x2e6c3ed81df151e 0x129c5c087bd0f3a 0x2c842418907092e 0x15f42bd81ab105a)) (q (w 0x20e4403883507e2 0xb43fc4b1d906e 0x20ea57dc50f15f6 0x2c7637f882f163a) (w 0x2c86193860d0c69 0x2c764038a8d1639 0x241a5c0c1b515b9 0x20bc58e84c38986))) (q (q (w 0x201c41a83f10dfe 0x201e29589708dff 0xcb431f837307a1 0x1d9c31886350bde) (w 0x54c3fc49718eae 0xe4c1e94b1d82ae 0x12744164b9b85aa 0x2e3e2178b8e973b)) (q (w 0x18125d0c1211675 0x4bc5bf4ba38bba 0x14ac2824b7f8a56 0xc7c3274ba5824a) (w 0x193c18f862c974f 0x20d45b6431f8c92 0x2ea60e5898696db 0x193a251ca830945)))) (q (q (q (w 0x16d258fc51b163e 0x155c1f84bab8476 0x2ebe3278bad8aaa 0xf02566c4cb1599) (w 0xeac1e94bb183a2 0x1ccc2eb4bb39052 0x18f42d78a7e8e67 0xb7c1e94bb58c62)) (q (w 0x1df43de83ab176f 0x7440e781c51052 0x8643084bb98356 0x105c20986029777) (w 0x181c20e8604977b 0x2f0616f8608977f 0x1f6a5dccbb90f39 0xf440eb879d01f6))) (q (q (w 0x137406484a49787 0x2eac31a40c989b2 0x7841e944a58c62 0x2f160e2879c9757) (w 0x12825e1c3ab1785 0x2f1e308860f019e 0x2f262ed842d0b89 0x2f2e0f082df07a9)) (q (w 0x15b2252c3df0949 0x2f3e3208bcd9296 0x2f461e089590ad9 0x1ef2541ca83178d) (w 0x5743504bc5978a 0x2f1e35382228d43 0xdba5e9c50d06d9 0x2cfc2b64bd5872e)))))) (q (q (q (q (q (w 0x2ea61bc8ba8967f 0xdbc5ebc31105f1 0x64a5edc37117b3 0x10844a04bdd92c2) (w 0xcf41934bdf8836 0x145406e84a897c3 0x14ec2168b4317c7 0x97c1b74b4387d6)) (q (w 0x239c5da4be58726 0x150c1f84bb58ed2 0x114c5c645438a8e 0x9625c6c5c50b9a) (w 0x15ba356c6970d5a 0x14c41c1871d8e3a 0x2fa62ed85c497cf 0x234a5f5c2ef104d))) (q (q (w 0x1442469c4cb089a 0xdec1e04be397c6 0x2fbe1bd83c297db 0x193a581c42d1605) (w 0xbe25f8c5e1073e 0x2fce1b5836f01b6 0x17845fac3af0c9d 0x2fe62d7894097ef)) (q (w 0x2fee1f383eb0dfd 0x25025fec59b0b89 0xebc5b64bff890e 0xdec4c34b6d875a) (w 0x148c5fb87bc9803 0x25a42834c038a36 0x30164b3850292d3 0x64a603c4690c0d)))) (q (q (q (w 0x255c2b84c0981f2 0x303622683f09817 0x15a431e846914fd 0x29fe29087170ece) (w 0x1cea607c5e50c95 0xe0c5bf473b884e 0x21c0ea81a496ff 0x4bc3ed87bd1823)) (q (w 0x140a609c1210272 0x267c4b384d90e76 0x2e341f58be28e77 0x21c0d24c15971e) (w 0x1ef43be8145182f 0x6e40e281cf0fb6 0x306e3ce8c198356 0x2a3e0378a8f13f5))) (q (q (w 0x2c0437883df07e9 0x7c02580c50cbe 0x136c26c85030a0a 0x48458e89fa87bf) (w 0x1bc26c84970a32 0x117c231802d07e6 0x2c7613f826893f7 0x1fe260ec22f12f1)) (q (w 0x10a23fcc08300fa 0x1892379c9c10de6 0x307e30786150602 0x1b9c3a787270432) (w 0x131c483474f87c6 0x13a45c94c2189a2 0x30562178c149727 0xfd2611c5430a29))))) (q (q (q (q (w 0x309626d84d9003e 0x186431885ef0c79 0xfc42ef831e984f 0xf7e24e83de9853) (w 0x1c6a53fcb5914fd 0x2ed62b68719176a 0x1734615c05708c5 0x2b3427b4c2d8866)) (q (w 0x29fa27bc5d917be 0x132c2614a7f8eae 0x30be1fb845e8987 0x1c6c3b488e7184d) (w 0xf12618c5690e32 0x2fa22fbc6370bee 0x37457d4be98856 0x2bee21789070a2a))) (q (q (w 0x37426c8a8f1231 0x241c28a84970242 0x7ac1ea4919885e 0x23d647a856c951f) (w 0x20f2619c3e70ab1 0x288c3184b2b9656 0x30c42f885f50c7a 0x30642b64c318c32)) (q (w 0x12743af882f12ae 0x20943ce8b991456 0x20e441d882d13fe 0x18341934c359062) (w 0x3f419e8b93186f 0x1c5c4cf87210d8e 0x30ee08481969873 0x20e441d8c390f39)))) (q (q (q (w 0x30e64128831105a 0x1d5c39dc49d0e75 0x306431b882f187b 0x11a42fa879d067a) (w 0x30d461c856d0ad2 0x20e441d8837104a 0x306641889ff105a 0x16bc4a08b2b0c05)) (q (w 0x1d9c2b4863108d2 0x17aa595c7170eae 0x190413b83030cc2 0x17b43fb88330c7a) (w 0x18c411d87190ed2 0x30d638d88e70c6a 0x30e64d68c2114b5 0xfc461c83df105d))) (q (q (w 0x20f44a0847708fa 0x239c31885af186a 0x1fdc41588350e36 0x20e45958967133e) (w 0x30fe60d882e986b 0x15b42b484690e76 0x2cae41c8b2b186a 0xf7e4b3899f07bd)) (q (w 0x26b423e8c3f13f5 0x267c1ef882f085e 0x20d439087170d2a 0x1fde41c87f71056) (w 0x296c3fb8bb90ad9 0x2cac30b8619107a 0x20b441c883b1832 0x8aa3fbc83113fe))))))) (q (q (q (q (q (q (w 0x1d4431049fb8056 0x112455046218dce 0x3d40d38b089543 0x12e43104b098356) (w 0x10cc23144b98616 0x190c25c863c8c43 0x238e21588e28973 0x2912595c42b08bd)) (q (w 0x2b341f84a4588ee 0x6925dcc5d917be 0x180a60cc46700ba 0xa241e94c358b7a) (w 0xf4a620c2d50c0e 0x109c2334c4383ae 0x311e2dc8ae8988b 0x31262b683df0e2d))) (q (q (w 0x15c2625c5f10c85 0xfcc3ad4c4d89ce 0x313e1fe84668eb7 0x1c5c34a899f1231) (w 0x11a441885710e42 0x24663fb851b15f6 0x29a61bd82ef14d1 0x20b2628c62b09a9)) (q (w 0x20f4290882f1232 0x20b44fe87f71062 0x10cc1344c539062 0x2c7c62ac5c50b8e) (w 0xae258fc5d91806 0x259c1e185091826 0x20a439087170dbe 0xbcc609877c9807)))) (q (q (q (w 0x15741a083370196 0x1c6c48b85090c2a 0x266436f89e30e8a 0x86461287070e02) (w 0x270435e869f0d56 0x127441588330dd2 0x245c2368570922f 0xeac41388291806)) (q (w 0x146c3268ad906e6 0x148c3de851d0a3e 0x314c24e88310fee 0x185c5cc879c904f) (w 0x117c213883b104e 0x20bc41c882d093a 0x1aac6124827906e 0x2f0c52149179382))) (q (q (w 0x136c62985230f7a 0x245c2d88637065a 0x1fdc28f851d133e 0x20ec41b88331056) (w 0x20bc416849d0e2e 0x15c438d88e71072 0x16c6418882708d2 0x209e1b983ab1695)) (q (w 0x1d3c31886170c9a 0x15c423685f50bf2 0x1b7c3a2871b0eae 0x1c1c3808999133e) (w 0x20cc2d883f309b2 0x147c31c851b1056 0x1fdc29187bd0a3a 0x20e4416849d1062))))) (q (q (q (q (w 0x11b641b8c53105e 0x209a2d8c7050e91 0x1d2c30286df055e 0x185c5b6860f0b72) (w 0x176452d85850c9e 0x1ef428d846d163e 0x127441887f70a46 0x314c4178839105a)) (q (w 0xfac2f1831e88db 0x20b44fe846c863f 0x27fc48c446d9062 0x11b6416846d1062) (w 0xfc23a7c23f0455 0x148461f4827889e 0x20c43fb846d107a 0x245e24e84da9067))) (q (q (w 0x142248cc82d1612 0x27f62318427173a 0x4842698c110fb5 0x136438089e313fa) (w 0xfdc41683f1093a 0x118c232842b07e6 0x146c5a081ab106a 0x1ef4419846d0ace)) (q (w 0x20c43fb882f0a46 0x20c42368b191072 0x2cd40558bb289a7 0xc9c56c8bea8157) (w 0x2c9431a8b090c2e 0x20ec41286c70eae 0x159c48c8707133e 0x2ac418846d0fee)))) (q (q (q (w 0x1ef4419846d0356 0x20e441887f70a46 0x11b458c882f09a6 0x127426c40ab9062) (w 0x11b460d80aa89a7 0x127441c40ab9062 0x65c34689e30a06 0x11b641687db01f6)) (q (w 0x1cec3ab8767184d 0x20d40558bfb02ca 0x20a45e08839106e 0x109c3ed846d036e) (w 0x119422f806f010e 0x20ec3ce882d105e 0x146c29f8421082a 0x2d9c2bf84e10dfe))) (q (q (w 0x20d45fd81650b02 0x11b605581e3107a 0x1bfa2b3c6191319 0x118c23284150856) (w 0x20d40558bfb02ca 0x3ec24e8b128fef 0x20e4270882d1067 0x1e7441787f700de)) (q (w 0x6ac0ec87db15f6 0x2fec0b2857b0afe 0x1f623fbc8350156 0x209441c8619093a) (w 0x20ec270883d105e 0x160429f882d0f3a 0x2ac5fd81650fee 0x279426f4919906a)))))) (q (q (q (q (q (w 0xfdc232498d8a06 0x1bfc41a8bfb02ca 0x2e5441d49fd8156 0x20bc3be882d093a) (w 0x27f441c806f0fb6 0x14fc48c81d90f3a 0x11b405587f70aa2 0x15fc562855e88db)) (q (w 0x20d40558bfb02ca 0x25ac1af477d88da 0x2bfc3b1883a8fef 0x20bc295877d093a) (w 0x2ac41687bd107a 0x1054568446d88da 0x13ea3bec6ff0ec7 0x1df40558bfb07ca))) (q (q (w 0x20d40558bfb02ca 0xfdc568477d88da 0x15ec29d86ff107b 0x20d45fd81650efa) (w 0x11b641c80ab08da 0x1eea37fc9811851 0x2dcc4148347173e 0x1384236857f0356)) (q (w 0x20b424e879d1076 0x20d40558bfb02ca 0x1c344cc87ba8efb 0x109c3be851b0a06) (w 0x20b43ce845f093a 0x2fec0b286ff082a 0x1384055846d106a 0xf123bec82f1072)))) (q (q (q (w 0x140c38886df164a 0xae41fb845f084e 0x12745b98b831052 0x6ac417883b105a) (w 0x20e44c0851b0b02 0x1df42bd85530f7a 0x2ac41a8bfb02ca 0x2ffa3ddc83708da)) (q (w 0x1df42bd89810b6e 0x20d42368bfb02ca 0x2bea3bec7bb0156 0x594236877d0a7a) (w 0x2ae055883517f6 0x24f2236c1b51065 0x3f450c477d81f2 0x14c40e48bce8f77))) (q (q (w 0x20d604381a69053 0x1412013c027016d 0x7443cf4837825e 0x21541d087be9077) (w 0x300248cc5210a46 0x9942e549fd8a42 0xc14061897693ff 0x8d413881170976)) (q (w 0xf0c0b981710a0a 0x1b7c34489670782 0x30e1bc87210e2e 0x1e7a08bc13f0ff9) (w 0x14c45944305839a 0xe2c29889868977 0x214c276879e8d13 0x254e2f4895292ef))))) (q (q (q (q (w 0xdc250cc34710a5 0x7143cf4a4384c6 0x2bee0e1879e95b3 0x45a57fc2530551) (w 0x258c5f741178282 0x2c26133837092c7 0x2f4258cc4e91089 0x197a58fc4f3068e)) (q (w 0x1902592c131026a 0x2ca61c283c1060e 0x2cd615882b30cb1 0x2d061bd8a4117dd) (w 0x2d2e2a8854d07e1 0xcfc1e04b6d8af6 0xacc102433f86ea 0x56428c4b738562))) (q (q (w 0xdbc18883709707 0x3400587fc9733 0x254c2324b9d909a 0x2f0e0a7836e9767) (w 0x1d3a5e7cad1108d 0x16b23a7c02b054a 0x180c3a78bd18b7a 0x1dfa5f5c45f0c12)) (q (w 0x1f74044885108da 0x213c2f48953104a 0x117c217884717d6 0x1e7c422890b00de) (w 0xf9c21084150836 0x20a2236c4e1109a 0x14845da4beb8706 0x148c57e4bb58c32)))) (q (q (q (w 0x2e760038b9c97f7 0x21025ffc1b90f3d 0x73c0e8877f1782 0x239c31885af0f3e) (w 0x14845da863d0eda 0x1d9a5dac61909c2 0x11925e0c63d0e76 0x7643ee883300de)) (q (w 0x6ac5e0852b0f7e 0x21242bf879f108a 0x21542658619176a 0x173c2ed85d907e2) (w 0x214423684e1109a 0x1efc55387dc9783 0x148429581371092 0x197428185090a36))) (q (q (w 0x31c2e28727084e 0x184c00f85850432 0x127426984db0c1e 0x1dcc42287fb1086) (w 0x18c43ab899f12ce 0x16bc42884e10c32 0x2a9e4298bc10c06 0x2ee418f898109ed)) (q (w 0x11b44268aa710aa 0x2a9e3a7846489ef 0x2f3a5e0c5a1054d 0xa8c2e544f789ee) (w 0xeb45398b9c9803 0x2b343268bf70b82 0x148429188550f7e 0x211c26684cb109a))))))))) (q (q (q (q (q (q (q (q (w 0x2e543cf4c038986 0x1dfc4298845093a 0x2ecc03780890fba 0xfc4261884708ca) (w 0x21442f488251656 0x213423684f7109e 0x2ece2908c4889ef 0x20cc3cf4c13837a)) (q (w 0x309e04082aa9837 0x1e7a614c61916b1 0xb441544c3f81f6 0x315e131836e98a7) (w 0x211430c83df14fd 0x296c42a88530a42 0xf7e42887fb1086 0x120442488d309c2))) (q (q (w 0xfc42618847099a 0x11b427b8c5988ee 0x12746024c5b909a 0x300c2b488450e2e) (w 0x130c423842709c2 0x13dc2348c0390a2 0x242c2f4882508ce 0x213462d884f12a6)) (q (w 0x3d45bc8508980b 0x6940d3849d0242 0x30144248579108a 0x130c213884710a2) (w 0x213c4a9890b08ce 0x13dc270884d18b6 0x6141ce806a92a7 0x4843df883f030e)))) (q (q (q (w 0x10cc56e8b7116c6 0x1bc38384670d2a 0x214424e883309b6 0x21143cf81b501f6) (w 0x59423a877f099e 0x234c27085790906 0x254c3ee884d09ee 0x1dfc609885496c7)) (q (w 0x17a4427848514b6 0x116c6018825108a 0x11a427087fb1086 0x2144266884d11a6) (w 0x21145d9885496f3 0x12143bf81bd14b6 0x20925d9c7fb1086 0x213c24a85e90112))) (q (q (w 0x21445bc84671766 0x13dc469846d09c2 0x21244a987dd109a 0x2de626683eb16c6) (w 0x20fc492806f1215 0x209439089d50d2a 0x1dfc2f481bd0aba 0x11dc2278479109e)) (q (w 0x138442683f11212 0x254c3ee84f708da 0x113e5b1884916f2 0x25423cc5e91049) (w 0x37423b87fd109e 0x145448583f100aa 0x11b4261842f120e 0x11de42684f711a6))))) (q (q (q (q (w 0x113e23b844f108d 0xaa223bc6010555 0x168423b44f7858a 0x1686047846688ef) (w 0x994484c5ab0559 0x1732485c08f089e 0x2d8e15689538b52 0x306a5bcc3110c99)) (q (w 0x2e943df81850356 0x134c24e870113c6 0x132c26784c3108e 0x176442883f110aa) (w 0x11b442685cb0bb6 0x154037843307e6 0x188404687dd00a2 0x17a4427844f108a))) (q (q (w 0x30ac270890b104a 0x17a44278c590866 0x11b4426890b104a 0x2ece29085689217) (w 0x25c431a83471081 0x213c429879f0c32 0x2ecc42484810af2 0x1d5c38b84e108d2)) (q (w 0x1e7c5b288408af3 0x7940d58b6590a6 0x1dfa601c4cb0afe 0x1bcc3ee846f1822) (w 0x48409c813b086e 0x14845d985050a06 0x12b42bc8c031092 0x1b7c24e884b1086)))) (q (q (q (w 0x2dfc3df899f0e2e 0x278c3b487070cd2 0xfcc27084d30e02 0x16942e2413b889e) (w 0x134c24e89e696ff 0x11b41f584fa980b 0x140c2138b7e9827 0x7944b84b7f8a42)) (q (w 0xd1c37088410d36 0x186430786350432 0x2dfc42488530f3e 0x1d144f1849d051e) (w 0x134c4cf87570e02 0xfcc27084c3108e 0xfc45668855089e 0x25c6426846d1826))) (q (q (w 0x12044298c290c05 0x109c5fe4b7f89c2 0x148423485030c06 0x213c5bf88491766) (w 0x12744b888250bd2 0x1d5c38b870113c6 0x130c42384d3133e 0x215422783f309c2)) (q (w 0x11b460983f1159a 0x21545d287bf109a 0x1c044f1849d159a 0xfc4261884709a6) (w 0x1384426846d1826 0x25c622783f310a2 0xbca5bfc5c10559 0xbf43948c030d7a)))))) (q (q (q (q (q (w 0x183c31a88490432 0x214c30c8bb50c26 0x242c1fe87fd0176 0x1d5c3a287070dbe) (w 0x1efc4b885cf133e 0x1c044f1849d174a 0x2144270884509a6 0x130c423844f07e6)) (q (w 0x21342368c1307e2 0x12045d9884885e7 0x267c38b82f308d2 0x130c423884509a6) (w 0x21342368c1307e2 0x113c1f9885109c2 0x41c0238b0085e7 0x64c0ca80bb0a4e))) (q (q (w 0x6ac3fe8c050a12 0x62c0c683fd0242 0xbcc2f3828b0512 0x1fec31c8ba50f7e) (w 0x127426784cb1216 0x1c044f187070d2a 0xfc4261884709a6 0x1384426846d1826)) (q (w 0x25c422783f310a2 0x6fc29b428b908a 0x1bac083871311be 0x10e402684291602) (w 0x4e4602850906be 0xe841d5883f1082 0x1a5424e87fb02d6 0x1c044f187070cd2)))) (q (q (q (w 0xbce1b9885509a6 0x1efc0928b5d0f3d 0xff43fe80bb05e6 0x1a5414588550c9a) (w 0x138442284d30e0e 0x12b4485844f07e6 0x130c42384cd0996 0x21342368c1307e2)) (q (w 0x24a442440bb90a2 0x4bc0d287bf03b2 0x118c1af84690242 0x2b343268b7f06e6) (w 0x98c41f813b10aa 0x214c2d582ad04a6 0x19a426684cb012e 0x134c4cf87170e0e))) (q (q (w 0x211c05d87dd108a 0x11b460983f10986 0xfcc42884e1109a 0x2bb4420413b889e) (w 0x15fc0ef81ab0f3e 0xf7c2bc88531092 0x1c1c36f84cd0996 0x2114269899f0eae)) (q (w 0x130c42380bb0fba 0x2144270846d07e2 0x2ee442a844f07e6 0x4ec41285e9109e) (w 0x144205dc84d1826 0x27b209dc51501ba 0x148431e428b81f6 0xbf60ec81a485e7))))) (q (q (q (q (w 0x25c23243df8286 0x11b628d856c889f 0x149e28489e509b1 0x1ff229bc4cd09f5) (w 0x13f22bcc15502a2 0x2c227cc4f907ce 0x2e7227ec3d302f2 0x120c2bf46bd909a)) (q (w 0x1c4e08b8c108dd7 0x1c4e3898bff0fb9 0x1c4e3898ad90f7d 0xb34485c479109d) (w 0x119427e848512e3 0x30440d38031004a 0x6e40e287dd0f7e 0x210438980830f3e))) (q (q (w 0x160227ec1ab1076 0x2124389c4830176 0x2aaa27ec1ab09fa 0x20ee23184650892) (w 0xaaa4f6c3a307a1 0xe8c35e4aab8112 0x10940114b5d874e 0x442011c0b9049e)) (q (w 0x76c1ea424f8062 0x2dfe11382a6884b 0x2e761b780db06d5 0x1aa5d9c2810c0d) (w 0x2ed60c28187050e 0x18b25fec1250329 0x7243db4bff898e 0x30164d685129807)))) (q (q (q (w 0x117a609c2ef0c21 0xc5417c4c1b88fa 0x35c01481fc9853 0x316652083c29857) (w 0xa0462dc3110771 0x317e4c883c498bb 0x3032630c0d703f9 0x303628c8515098a)) (q (w 0xab2631c26117b5 0x317a632c1fb03f2 0x23460c4c67866a 0xde40e383c29833) (w 0x173458e85c498d3 0x31ae2388784963b 0x3032636c5490f8d 0x104e23384630826))) (q (q (w 0x1852637c42f0b99 0x114c2ac4c71892e 0x184a639c64d0c96 0x1b2c1ae4c75941e) (w 0x31e6177861298ef 0xc9263dc44d0929 0x16245144c7d85de 0x262c1924c7f87ba)) (q (w 0x11c44634c818dae 0x54c06c81a89907 0x288e511863e990b 0x29ea262c4c50951) (w 0x2e1460243f987f2 0x59253dc3e70a82 0x1ea25c2c5810a9a 0x24c5054c0589da))))))) (q (q (q (q (q (q (w 0x3226550857e990f 0x692645c6191151 0x18c5144c8d8282 0x3940b84c8f80c2) (w 0x112c2e640e58252 0x42426d41298b8e 0x1f840de87829923 0x50c0d14c9390e2)) (q (w 0x325e298856c992b 0x24f264cc5dd0b8d 0x5dc2af4c9b8212 0x1e5a64ec57b0b02) (w 0xb3443c4c9f89d2 0x1c37d4ca18f1e 0x1a651c8bd0016 0x2002652c2c70582))) (q (q (w 0x2006430800b000e 0x1c0fd81f9054d 0x1545cb4ca78016 0x2bf25cbc2a9054e) (w 0x344004ca9893a 0x14ac32788549003 0x5541b74cab8a36 0x32be5ce8b96995b)) (q (w 0xdba653c00d194d 0x2c37b4caf995e 0x1fb400687ed000e 0x192c268862c9963) (w 0x18ca65ac64f1967 0x344024a239446 0x32de43a80070016 0x32e604580910415)))) (q (q (q (w 0x18d2403c619100d 0x37c28c4cbb91ea 0x32fe18b836a997b 0x33061228241054d) (w 0xe7c2f08cb317e1 0x2fc61cf8bf28bc3 0xab2540ca810c59 0x29c41b74cb384ba)) (q (w 0xc3c65f4cc384b6 0x2a06540862a997f 0x331629085230fa9 0x217c0aa81511025) (w 0x332628d857a998f 0x1f4c665c4f30f29 0x229c27987a8999b 0x217c29187c0999f))) (q (q (w 0x334e2ec860499a3 0x15442bf84510319 0x335e0ac836e99ab 0x336651082f906d9) (w 0x33143e485311151 0x1e4c30c878e998b 0x337630c88a499b7 0x5540d2805706dd)) (q (w 0x694615836c99bf 0x1c0e38189169857 0x2c405b845100d9 0x30ae66f8c2a99c3) (w 0x1dfa369c7690da5 0x98c65f4cdf8382 0xe4417b836899c7 0xa8c16082c7001a))))) (q (q (q (q (w 0x61c22a806a99cb 0x32fc1e841838306 0x98c2e644558722 0x69c017890e99cf) (w 0x33ae071832099d3 0xe4c1c88cc1194d 0xf941f3855e99db 0x28066628a0099df)) (q (w 0xf42677ccef1591 0xaaa671c39119c6 0x32041df4cf18452 0x122424783f09903) (w 0xa401782aa8913 0xb2c1628cb099e7 0x26044d6855899eb 0x33de2688bad089a))) (q (q (w 0x145264cc25d1931 0x2f0a21ac435029a 0xe5c1e74cf98742 0x17645d38a5a99f7) (w 0x192c67b864e974f 0x33f60e8879699ef 0x192a67fc4870af5 0x340e1b98d018bb2)) (q (w 0xfc2682c48503d5 0x12046824d078922 0x342621085ba9a0b 0x1e5a685c5210fcd) (w 0x1fba686c7b7038a 0x34462ec8d0f8bd2 0xfc23ecc4ed0fb1 0x1f6a689c5db0b6e)))) (q (q (q (w 0x10bc2314d159a1e 0x14e409d86f69a2f 0x119c0b2808f012a 0x346621787ed15a2) (w 0x346e241808908c5 0xece1d982130769 0x1e821dac1df0b01 0x16ea68ec86709da)) (q (w 0x139c4884d1f883a 0x1ecc27488b29223 0x24144474d219222 0x348e276887a920b) (w 0x34960a9815703f1 0x349e69089051131 0x22c2694c9550c7d 0xa9a695c7b109d2))) (q (q (w 0x1e5a02bc2ab00ae 0x16c430a4d2d81fa 0xaaa2d8c49d122e 0x3022697c2490486) (w 0x1ac437c4d31835a 0x1de40e987e88df3 0xb6435e4927924e 0x14fc4a24d3385a6)) (q (w 0x34de0da879e9a6b 0x38c17386170641 0x1da40b8835d0c82 0x34e61c1868512da) (w 0xfc261fcc3f1089 0x34dc3ee4d3b8c4e 0x1fe604487f89a6f 0x2412493c9271925)))))) (q (q (q (q (q (w 0x343aa49059222 0x24460d68b708eab 0x17820fbc1f718fd 0x165468945e18426) (w 0x128e1ed84a296e3 0x20ea379c3d90de5 0xfbc53d483b8996 0x1a260e5868894f7)) (q (w 0x43e08780050225 0x318a089c8d31075 0x74458f4c638012 0x30e09780c2963f) (w 0x1e6000866f00f1 0x346a337c8611001 0xe2c50a4801885e 0x324e29e813a98ff))) (q (q (w 0x60a689c02f034d 0x241d180ed027e 0x148c0978ca881db 0x2dbe0018b6e8307) (w 0x181269ec42f0825 0x149a69fc5930b2a 0x149e23183f3084e 0x2e5a6a0c1c50f85)) (q (w 0x1b241a54d4380b6 0x22c646434b8cda 0x2c6e0eb8b1a8d93 0xfe2646c1d713d9) (w 0x21449643f98126 0x25404786f6925b 0x351e04a8a389a8b 0x179a6a4c1cf0f2d)))) (q (q (q (w 0x3192094c5c70252 0x32940058d4b801a 0x1c8a652c2c1058e 0x2304003800b001a) (w 0x227448b888e9a9b 0x22c26a8c8b11a9f 0x186444d4d5383be 0x98c6574d55912e)) (q (w 0x23d647a86369aaf 0x329a6acc25d054d 0xdb26adc3930722 0x14f45ba4d5d81aa) (w 0x35862ec8b749abf 0x1e5a6b1c49d0c1d 0x2a046074d6589da 0x14ac5bd4c0f8bca))) (q (q (w 0x18644624d67824a 0x328a462c8c1117a 0x3439189750c32 0x231646280070016) (w 0x1c005800d03fd 0x340fc4d698b22 0x232c30c88c69ad7 0x1f4429588a49adb)) (q (w 0x132426383209adf 0x131e30c88528643 0x2e741b7805d02c1 0x35c64bb88448993) (w 0x32f60ad8cbd06d9 0x11826b9c095189d 0x1452502ca050b52 0x1840b94d75829e))))) (q (q (q (q (w 0x11c42b740618096 0x20604082ac9aef 0xda61ca814706d1 0x23da6bcc4ed122d) (w 0xfcc5484d7b88e2 0x35f628684c89523 0xdac1b8805514e1 0x4a414285c69aff)) (q (w 0x360e4cf8d789b03 0x291a4aac955148d 0x18224a5c56d1296 0xb6c5544d858902) (w 0x36261638b7e9b0f 0x1fbc2f4891f0fb6 0x247e1ca8d0c8fb7 0x18242e784690e39))) (q (q (w 0x362e16d85b90c0a 0xdcc1a9891f0fb6 0x14c41c983911962 0x1edc1cb87f50fd2) (w 0x56c5cb47db872a 0x36361318d88923f 0x18426c7c2ef064d 0x343cd4d299a52)) (q (w 0x1eb400387ad0016 0x125c63a83609b23 0x31d628a85110242 0x2e724bcc23912f1) (w 0x1c0fd4d9384b6 0x48c3e44d95801a 0x36663a3868e9b2f 0xdaa6cbc1391b2d)))) (q (q (q (w 0xe5c3254d9b872e 0x86c12982a69b3b 0x245c4da856a9b3f 0x21122b5c0fd09d2) (w 0x1e9a6d0c7a70efa 0x204a6d1c10901f2 0x3696005800d000e 0x1e243e581c10f55)) (q (w 0x7240e287749b4f 0x61c029806a9b53 0x4e46044dab831a 0x4bc09c87b69813) (w 0x1f7c07d885a9b5b 0x368c61f4daf8f42 0x6d40dc8788987f 0x36ce005800e9b63))) (q (q (w 0x36922b4c4f30ad1 0x346514da5915a 0x36d619e87b09947 0x34c26dbc4850c11) (w 0x42419448f191e2 0x36ee0918d309b73 0x68a6dec1db07a5 0x6dc3d54dbf8052)) (q (w 0x370e07e8c669b83 0x371619a81b70781 0xd6c1ae804904b1 0x37266e088709b8f) (w 0xca2266c4cd0c51 0x25b44ae835f0532 0x27d26e5c68d0d1e 0x31e26e6c2b500ea)))))))) (q (q (q (q (q (q (q (w 0x29144a04c79893a 0x166c5954dcf8c52 0x176453e83f117d2 0x37463148a451b9e) (w 0xae654b82b910ed 0x314a54bc2cd07a5 0xb4c1e94dd3810a 0x113c20a83b49bab)) (q (w 0x1fde3fb8506876b 0x375e4228c3f170d 0x6926ecc0750329 0x2fbc4364ddb83be) (w 0x160415781ab03ca 0x2ad420b84150c12 0x1f9434589249bbb 0x37740ec888d0dae))) (q (q (w 0x6ac231806f0a7e 0x377655a84150b02 0x6460918c3f0321 0x2fbc43681df0fca) (w 0x190c3b886df0d2a 0x1bc6ee87c70706 0x146c1578bbd0b9e 0x10542c081ab19fe)) (q (w 0x2ad41f884170c12 0x33fe449848708c6 0x1b9a6eec0750fc9 0x10bc4464ddf8a5a) (w 0xe161c283889bc3 0x50c1c4cc2b0345 0x14b43744c2b8fca 0x14bc6ef452d8a5e)))) (q (q (q (w 0x378e04283de9bbf 0x746e382010445 0x262c6c782ef18fa 0x741114de58d96) (w 0x37a661f87e49bcf 0x37ae19d83310cc1 0x35fa6f6c1431821 0x51c4a84d7f84c2)) (q (w 0x37c62138b449bdf 0x37ce0a181d90711 0x1e9a588c14f1621 0x4ec4a84df5836e) (w 0x1484483888c9bef 0x94c1b04df98a36 0xe7c1cd880a9bf7 0x225c6aa8c129bfb))) (q (q (w 0x37fe0418a0a9827 0x88a700c0850349 0x380e32c86a38d46 0x8a44a84e05803a) (w 0x382651587a69c0f 0x4ea705c08f0551 0x2c7c3d34e0d885e 0x383e0478950963f)) (q (w 0xd6a560c1411581 0xb2708c611141e 0x1dcc541402d885e 0x13bc27885210a5e) (w 0xf042b38a150dae 0x1f421884629507 0x50c0eb83889c27 0x37143d34e15872a))))) (q (q (q (q (w 0x10bc5984e178dae 0x1cce34b87329663 0x202a70cc4930c0d 0x2bda70dc2cb058a) (w 0x109c217888d0272 0x176c21585ca9c3b 0x38862ee880a9c3f 0x197435386af1bc9)) (q (w 0x7407f8de58092 0xc946c7835b06ba 0x385c177898b0d96 0x225c1bd880910fe) (w 0x176c21685ca9c2f 0x161463885189c47 0x48409c85cd111a 0x259c3b9835d1c3a))) (q (q (w 0x26a470b4c718d96 0x160270bc84510da 0x385c3f24e1d8906 0x15342444e17851e) (w 0x64a712c5810afa 0x146c5464e27987e 0x35542b38a1509c2 0x216a714c8970c72)) (q (w 0xbf45674e179c2e 0x4844eb4e2b8242 0x1b2c6c7835d01ea 0x7e2716c2ef1316) (w 0x6941558cf301aa 0x24c40d582af034e 0xdec71686d70782 0x746f24e2f812e)))) (q (q (q (w 0x31f41ae835b018a 0x1b5c4c586cb1b1e 0x21fc4d582ef0782 0x21b41bd88451012) (w 0x38c62d38a4c9bcb 0x38bc0d28e3396be 0x26a40d58897012e 0xa3c42288971bca)) (q (w 0x7343d349a990da 0x38be02d89509bcb 0x1f1c71ac1c30f4d 0x38e610d832a9c6f) (w 0x26a670b89a910b5 0x3541548cf31c5d 0xf0471686d69c2f 0x38be61f88de9c5b))) (q (q (w 0x1a3271dc6d10d26 0x9942e646d38da6 0x38fe1d3880a9c7b 0x6541af806f15fd) (w 0x14fc0f2894495ff 0x224c09081230f8e 0x390e120880a9c83 0x27b456283191b55)) (q (w 0x391610d82a693db 0x2bfe34a866915fd 0x10dc24d84070de5 0x14142b6856f009a) (w 0x278c38b836115ee 0x38bc346868b12da 0x211417788910a42 0x38ec1ae44078272)))))) (q (q (q (q (q (w 0x216c09c884505de 0xf441968dd68937 0xe0c3e38e2f83ca 0x101c447849b06e6) (w 0x3002203c85b0272 0x28bc69484670b9e 0x305421785850b4a 0x126e44b8639059e)) (q (w 0x224c600c06f1a79 0xd6c6cf8a349a53 0x1a34347896d12ba 0x94c10d8a6a946b) (w 0x24d403782a90556 0x21143d38c3f146a 0x389a51ac84505de 0x39041ae86d10d26))) (q (q (w 0xbbc24d8a35111e 0x101c446885b108a 0xcf447b449b912e 0x22645178a359a4e) (w 0x22543c284710f4e 0x29ae44782cf059a 0x375c6d081211a51 0x225c17783cf065a)) (q (w 0x38ba694c85b108a 0x1f1c6948a6b1c82 0x223424d83730706 0x225c31c885b080e) (w 0x28f2203c7e5108a 0xaa415582530436 0x28f61d18e3e8937 0x61e1e88319030d)))) (q (q (q (w 0x287c192827b1c89 0x287e1e983d5065a 0x1e9a203c4071351 0x25bc0cc4a6b8372) (w 0x6d43d34d2986be 0x276a6d0c2cd0f0a 0x18e43e38a1f0246 0x276e1e9837310b6)) (q (w 0x30fc66086631b1d 0x225c17789db147a 0xf4c1b9885b108a 0x1f946d083d5065a) (w 0x101e4d484070356 0x198e4478d271af5 0xab468f85c30b59 0xbc64389db9ae6))) (q (q (w 0x2b1c49d8111049e 0x1e9c19e866303be 0x18e44228899145e 0xb3c2038895012e) (w 0x26a416382cd0f0a 0x28f6295888c943f 0x31f26bdc2411245 0x255c4ae856d022a)) (q (w 0x86c1ad86d10d9e 0xaa4155849b04a6 0x1e9c2988383012e 0x77c0eb888f0f8e) (w 0x29c4721449b85de 0xf5455b80970556 0x225c24d8e2787a6 0x101c4d4884510b6))))) (q (q (q (q (w 0x276c6a3449b943e 0x354088824f005e 0xb1c04b81a5034e 0x101c4d48e27059e) (w 0x1e12203c49b0356 0x299c6e2449b810a 0x21143d38c3f066a 0x276e373869c9353)) (q (w 0x202a50fc2cd1755 0xf4416382c1061e 0x73c3d34a6787a6 0x16e46694bab8f0a) (w 0x1d5c11b86329c4f 0x38ee0b2857a9c5f 0x128a71fc523106d 0x39441b843b01ce))) (q (q (w 0x1a144f1817302e2 0x39e259862481cb 0x10ee1b9864d1135 0x24bc6c782331c09) (w 0x224444c89ab0c66 0x211444b82ef1012 0x185c436837506ee 0x1b6c4c588e70876)) (q (w 0x26ac1e2443b8dae 0x21b4157828f0876 0x741178e028877 0xddc177892f1b1e) (w 0x1704233422f86ea 0x189617788968947 0x1f92702c84510b6 0x21b421d89a99352)))) (q (q (q (w 0x145c2e082a88877 0x24f46eb806f0242 0x1b1434988df111a 0x1d1430b8613092e) (w 0x211461f8d8f0d82 0x225c326864f10b6 0xcd44d483730876 0x226c422885b0f4e)) (q (w 0x38143f2886d080e 0x12bc21b8a268877 0x15bc07f8105008a 0xd845a285050ada) (w 0x259c4ab8193032a 0x1b5c36e868b0d96 0x12bc60e40458272 0x1414191856d06ee))) (q (q (w 0x371419f83c5086e 0x2f744f1895d0e2e 0x1a34347868b008a 0x223c09c88df15be) (w 0x2eb42a9888d07fe 0x224c448887f0a92 0x11619a851b1012 0xde4091873f1b75)) (q (w 0x1e9c61f80450f8e 0x211442d8e050876 0x1f9443684071136 0x11643687e51bea) (w 0xc8e0228e2d112d 0x21b442287a7066a 0x38ac63b433f90b6 0x7441df888f0dae))))))) (q (q (q (q (q (q (w 0x225c17787a7066a 0x1e140428b07055e 0x69221dc1ab1bca 0x223c496873f9c2e) (w 0x2140d587a703a2 0xcfc21d8de50f0a 0x216c422886d008a 0x10ee0908dfa867f)) (q (w 0x86c04b89d7055a 0xbbc6c78c7d01ea 0x1b5c4c586cb112e 0x1e9c19a82af078a) (w 0x22542348aec9353 0x1b5c3ab89210ae2 0x31f4362898b12ae 0x349c04b82ab0436))) (q (q (w 0x223c3d383351132 0x225c0ec81d50f0a 0x211443680451352 0x1cfc0d34aed90b6) (w 0x2bb460ec0970e7f 0x114436885b1352 0x133c0c649a9908a 0x15f42bf8489015a)) (q (w 0x1e9c0e8888f15db 0x37943c281ab1126 0x37943c280850e7e 0xcfc1b989a90356) (w 0xc8a19fc04510da 0x211419a885b06f2 0x1f1c43687a70386 0x367c1ad4323867e)))) (q (q (q (w 0x19540b3433f98fa 0x77449681a501aa 0xc8c203889b0a7a 0x226239fc045010a) (w 0x2efa4d4c86d163e 0x8bc1e24b1f8bb2 0x1c8444b86df0d8e 0x22644d48d270ada)) (q (w 0x74414788091122 0x21b43d38335111e 0x226c42d8553108a 0x8be191851b080e) (w 0x146c4478d271751 0x216c11787c70646 0x225a5d4c2af10da 0x31a436b86cb14ee))) (q (q (w 0x14f439f8acf0f0a 0x226c42282af1752 0x1f1c1bc8323080e 0x2ea6436885b045e) (w 0xc8c28d89a9111d 0x216c11787c706f2 0x94c4df49a990da 0xf0436b86cb06be)) (q (w 0x1cfc5678785038e 0x226c4d589a90a7a 0xde41918045080e 0x21b442d822f0f8e) (w 0x1b2c53b40459752 0x1afc6c7422f8dae 0x349c44b833d0aba 0x226442287a7187e))))) (q (q (q (q (w 0xb343c282cf112a 0x198a191c88f1b42 0x118a39fc64d0c2e 0x27b24d4c8d518f6) (w 0x375c44b49ed83ca 0x1f1c5dfc1231753 0x29746d082cd13da 0x202c1d287e50646)) (q (w 0x211444c82c1058e 0x14f45678ba893db 0xc8c52e89ed0aa6 0x226442287e51b42) (w 0x36ac22b818c8647 0x75c18d83190ca2 0x198a22bc3a51636 0x724326861716c2))) (q (q (w 0xe9444c84570f8e 0x225a22bc785111e 0x1c8407a86c71b1e 0x32e40e78573034e) (w 0x75c076832d0f4e 0x146c3c284711636 0x198e04b89a88ae7 0x22345678507084e)) (q (w 0x7242b7871712ce 0x1e14238851b0f8e 0x198a4f6c88f112a 0x15cc331c9ed085e) (w 0xb1c405888f08ae 0xb3c44a82cd0582 0x11ec1da44579132 0xf4418d864d1302)))) (q (q (q (w 0xe94191845703be 0x224c16382c11016 0x101c44d884510b6 0xc6c3264323808a) (w 0x115e1268cd2876b 0x15ce22b873f1129 0xd443c283b51016 0xf4c1e781e1065a)) (q (w 0x2264203889b0756 0x1cfe022888f14d6 0x27b61d283b5079d 0x17643908b230c0d) (w 0x216c091852315fe 0x144422d8d2e9647 0x191c5ff8ae90c0e 0x29ac591888d14b6))) (q (q (w 0xea44058373111e 0x2aac635856e95d3 0x148c57f82270e42 0x37da57fc123111e) (w 0x15c155842f012a 0x202c57f888d044e 0x29ac1b989ed0752 0x27b45748895111e)) (q (w 0x114191873f0f8e 0x15e42d84071136 0x185c3d38d2711e1 0x48c44c88450c9a) (w 0x101c44d873f0f8e 0x1141e7832d10b6 0x226a02bc32300ae 0x23da39fc40714b6)))))) (q (q (q (q (q (w 0x1cfc30b8647180e 0xf540d58b611a4e 0x202c44c888f08ae 0x226c02289ed0752) (w 0x2dfa323c845080e 0x144c5ff86490b82 0x202c0908acf0a2a 0x1c843348a768c93)) (q (w 0x1e14693855d112e 0x192460e888f03b6 0xea41d58373108a 0x71442d8647112a) (w 0x15c3f289ed0f4e 0x226c1d587c70646 0x191e4478045080e 0x2d843c28573069d))) (q (q (w 0xf4c1e78dbd0356 0x15c3f289ed0c8e 0x114203889b108a 0x216a02bc3231132) (w 0xeac3e381ad177e 0x101c44d87a7067a 0x1f944228899008a 0x226452e8ba88ae7)) (q (w 0x1f1c09181ab108a 0xc8c2b983d303ca 0x216c3f28057008a 0xea46bd880a8ae7) (w 0x77c55b83d507a6 0x101c44d80570ae6 0x223202bc323008a 0x1a5446f8dbb18da)))) (q (q (q (w 0x30fc693856d0e42 0x223c28d88450f4e 0x101c44d885b14d6 0x248a2b9c88f00ae) (w 0xe941d4880b044e 0x16bc66986628c8f 0x15b438d88e70c6e 0x6ac0eb8b611a4e)) (q (w 0x1f9432383d31b7a 0x211442d888f0ae6 0x226402284071136 0x15ce02b851b0646) (w 0x1a3456f8dd701c9 0x1f946988c3f035a 0x1e9c28d88451122 0x3940ef8c1c81cb))) (q (q (w 0x21141b987a7067a 0x1f1c1918899008a 0x2234449898107fe 0x154c42d853d159e) (w 0x15c203889b0ae6 0x77c5d487e481cb 0x3941e98a5d0356 0x15cc2a9853d159e)) (q (w 0x211442d832300ae 0x226402284071136 0x15e1d4880a808b 0x13bc10c852f0dc5) (w 0x159c5418a1509e2 0x21fc44b8d55144a 0xdec447889b1122 0x22644d5885b1136))))) (q (q (q (q (w 0x16bc6db40e590da 0x138428d86648647 0x38a40d585810afe 0x21b444c89ab1aaa) (w 0x17a444a84811136 0x114c1f84407905a 0x182a2b9c60713f2 0x101c07240238046)) (q (w 0x226c022886d06f6 0x276419240e590b6 0x191e4228625080f 0x1cac324c4f1138d) (w 0x239c34f86350c66 0xd6c70886cf0432 0x874517889705de 0x223c42d88450c8e))) (q (q (w 0x191e44c8045105a 0x13c4277852f0e69 0x1d9c31a8a470c7e 0x225c1778c710eae) (w 0x191c1298255145e 0x216c422889110fe 0x20b42f4889b111e 0x211452e8899008a)) (q (w 0x24f2277c8990fca 0x1e1419e80750c4a 0x6ac0f087a7187e 0xa7a278c899108a) (w 0x1924319452f8d6a 0x304c3b987570c6a 0x198439487310432 0xdf41c088091122)))) (q (q (w 0xc8a312cd551136 0x1d5c3c2863305be 0xc94297898b00ea 0x35541778625043a) (w 0x394422885b112e 0x17a444a888f0fca 0x13bc44c8045105a 0x1f1c278837313e6)) (q (w 0x1f9444d84ef0706 0x216c022882d01ca 0x3fc08281888647 0x1a4c3a281991826) (w 0x202443f86c50d82 0x9e3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(17,72846488431829688939323532),(19,62871485257364752311656590),(22,14698545287),(30,954875282531164297),(34,12483682390),(39,126033247002113479417102347),(43,9334921799941045420118),(44,15167774859),(48,703177750375228977241928114187),(60,163421989087055435124835434502),(64,788223404419457159),(85,1425454),(93,1777718),(97,58654213782778251633642296189116481565),(100,846853145309220565352855535686),(114,138551351525462),(115,13724936103172250427444),(118,477899565403894972799394144400),(121,66498742218955219549765772),(135,1294487),(137,125359158403214),(139,716158662817660982),(148,1135039062660710570),(157,120960977551507),(177,981886983952629915),(178,125359426797777),(193,284755528844466903999347687453),(195,66498041368793302982434970),(196,3652752582862803386374),(200,10551803340134145040398),(247,80273610948643),(251,29922832695026112912244742),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(268,2900067),(273,1324083581899038726),(274,1324087979945549830),(277,95668787273862),(279,11843327642267988451354),(286,124523196595302106745061384),(295,13355901074),(296,7416487435123968778406),(300,1342097980676988938),(308,837765199746654346),(325,26599578080260235488075790),(348,8855301942176215605295),(377,14020088509751603503195),(378,11289920815357093109778),(380,12081062034),(382,1013397337870123150),(386,35737752051729),(398,1013430876397346961),(399,139104395952333),(400,7859263338288086687922),(401,76170591614823057766875178),(415,52178486817342868605389232924977979442),(420,693282995252667918627511648273),(421,2028399433919380983149711151349784),(422,1573049),(424,1515693),(436,7121285483450149871763),(450,123617277192009961460531234),(452,846779545021571226),(473,1135012671898730652),(474,1139531664621772981),(495,1013412731167154318),(497,14794739153262386675778),(506,179225227747334),(508,132504641331335),(515,18136064262251954405982246),(521,1026941125120966798),(524,29319698144468883111936022),(530,869295894964723857),(532,181424519471114),(538,120960977182859),(541,1414224301640867890),(551,114362498277535),(554,869297544567799968),(555,1139543209292464297),(566,1585388571379564576),(571,1085495617328111758),(572,11677868086),(579,1085492869623087313),(580,1026944424327389329),(582,134702725243050),(589,788217355561517072),(592,12470404365078758055954),(593,130305416847502),(594,113652309244507547402698829),(604,517249969341432039186687935647780430217282),(605,37782510927659966457446429),(609,14698619093),(610,14832787602),(611,68727329415222),(612,65893947393870761792094364),(614,16913440985),(617,12618090910408166268998),(631,9298167921731330293820),(632,51678849802966208369229590949974360074),(635,1085463729074946190),(636,1835225),(638,9731227681),(659,515043205641529215043431448602),(662,123315045737123898500644930),(667,16443449544),(673,1026942225773822109),(685,1135030266232520860),(686,12987016787981636993041),(688,9298167940976341516444),(691,309521584070535900715876286496),(692,12987052816778924785689),(693,2332717292596215012942302222221337),(697,72846193342493848220860592),(700,842260551895662646),(707,16443400371),(720,111063963394187),(728,34760233285634986286137366),(730,1621357445551554600),(733,131957033337000),(747,1639371844329504812),(752,16980074669),(755,1135039063399170220),(757,27381334062),(763,931027628072796158036596424736),(781,13872496542212319518776),(784,13959807115),(785,13724936101522781667380),(786,41873136278973253625845228034519851048),(788,16913440980),(789,16913440948),(790,16443408564),(809,14351864145614343323654),(810,1237131),(811,14499438098204019736582),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(819,1932097572630560800),(820,3547451),(821,1860050425496748082),(822,14499591230488700059682),(823,837768498281513018),(824,3481873),(826,3252501),(828,3350805),(830,3449113),(831,3514649),(832,3547417),(834,3416349),(835,3514653),(836,4612122915974116933661),(837,3383583),(841,3514655),(842,3547423),(843,14647165183078376472610),(844,14794739135668052885538),(845,26576027694),(846,27112898606),(847,3187043),(848,120960977428619),(849,1751925546499235846),(852,3350823),(853,3187015),(854,247603725590029681966163705866),(856,3350827),(857,3383599),(859,3186995),(861,11326598117525976858630),(862,98967590600758),(863,2892087),(865,1085473625686253728),(867,3547447),(868,788217906391654539),(869,3383611),(870,8855301946026721869968),(873,1292663393572585532),(874,80273610948675),(879,3547457),(880,3252579),(882,3285319),(883,14942313105852063088706),(884,15052993570294320398402),(885,123709823385745),(887,3318097),(889,3689727158897085054986),(891,711649014735487006),(892,2711851),(893,80273610948722),(894,3187027),(895,1139536065151533256),(897,284755528881373903497283764246),(898,3514711),(900,2842945),(901,2842911),(903,3514715),(905,123705796730934),(906,1080944184179867760),(910,37782916796576829731733536),(911,702641815480746012),(913,80273610948728),(914,15838961803),(918,277330306792363168098576302114),(921,277331515718200797126260490274),(922,277331515718236839119298248748),(924,26296350451642499535708185),(925,124829265238709666251997271),(926,109412615340170),(928,11585118278274758623261),(929,1860085060180271202),(930,3416435),(931,3449203),(935,11879637135),(938,1026919683100868776),(941,9530122311),(942,11806208973589243494429),(945,120411087569097),(946,10134634639),(948,3416445),(949,1950094376806252576),(953,3383667),(957,1562766664964194318),(958,16926990841650492131713038),(973,80273610948632),(989,2332704912893443004169322554933273),(1004,4464634531228745654297),(1005,8265010643666361106462),(1019,27808651491857247890653210),(1020,80274080784430),(1022,80273610948662),(1024,123709756399761),(1026,864771402066083904),(1027,37783396492986989851140125),(1029,98967590600790),(1031,981864992377716826),(1033,1008886590141939808),(1035,1950089428668399638),(1037,86441553801710807428620317),(1039,1292583676697788442),(1041,1135006073687965820),(1043,1067478470241165512),(1044,37783211944479808718872593),(1049,284753715345052483775252078606),(1050,87971601760401),(1051,12765561280206010277917),(1053,1026942225639669902),(1054,14698545353),(1122,1135006073687965813),(1129,125359158403281),(1130,13557637262),(1131,2629919),(1132,1445673074652561430),(1133,11437373169657520209951),(1134,131956428636249),(1135,10551947470165694996502),(1136,6420237140058287759494),(1137,13758505102),(1138,1292568830941724704),(1139,3449209),(1140,3088705),(1141,1445722008624889912),(1142,36574286156377732283760672),(1143,8264979067335235330075),(1145,1544752266454679566),(1146,36573843403009611417452576),(1147,36574286124865180886564896),(1148,2892063),(1149,3088695),(1150,87421510402187),(1151,1589803657770385434),(1152,8855148803293056737310),(1153,36574286084320138245832736),(1154,15033376857),(1155,14765744338),(1156,109413152407694),(1157,16107552822),(1158,125358554357905),(1159,102816082608270),(1160,10551947485558790660121),(1161,8855419025868775497821),(1162,720663362090983566),(1163,12618090910408166268950),(1164,6973711486325084610614),(1165,86441553801713007995387935),(1166,846779546229530771),(1167,8080516174183870578843),(1168,12987016787981636935697),(1170,10551947470165694996494),(1171,1008911880251637793),(1172,1585355587641417808),(1173,123708346867854),(1174,1013406134097330321),(1175,11437526296992653131814),(1176,11806479192865622130736),(1177,129753781756043),(1178,10551974489564368805902),(1179,2629947),(1180,1445688469694595114),(1181,1013416029701980302),(1182,16926990841650492131688462),(1183,8154325639884241059904),(1184,139104396050640),(1185,111610899939356),(1186,8412728728488691105946),(1187,19647258394216945615552526),(1188,851266649557827642),(1189,309521584070576447957808676896),(1190,132506252411040),(1191,96218006151322),(1192,80273610948694),(1193,111064030462119),(1194,13688047119174080364604),(1195,3514721),(1196,2892097),(1197,1085491219751575712),(1198,3449143),(1199,1896046233139855382),(1200,1292586425543950368),(1201,309517654212968340240143351840),(1202,309521584070549411513952895005),(1203,3383643),(1204,1589821252104175642),(1205,2842939),(1206,3416379),(1207,2580767),(1208,1080970025320456246),(1209,8265136760946588352608),(1210,1134987379708313724),(1211,5973401654),(1212,16617053857906804222971016431100248073),(1213,1026944424931451089),(1214,1139536065151606993),(1215,1139536065151565984),(1216,1139536065151606984),(1217,9298240007366338158752),(1218,1139531664957218976),(1219,29319845722916825407553568),(1220,720663361620754478),(1221,3383607),(1222,27808651550416138681237526),(1223,2629943),(1224,1445686270402805782),(1225,2810167),(1226,1292563883072208918),(1227,16980418780),(1228,3449175),(1229,2810143),(1230,26599578080260235488083990),(1231,3383639),(1232,3088727),(1233,1292563883072307222),(1234,1292563332980850710),(1235,869298093920985248),(1236,8855446083206707806350),(1237,12885606457),(1238,1139536064883155144),(1239,53332287348790),(1240,6510288950),(1241,15033114678),(1242,2892119),(1243,123158187999289),(1244,7121294490094010843182),(1245,87971601793163),(1246,102815075917963),(1247,96768768688287),(1248,14315123807345938333762),(1249,16980418748),(1250,138554572242991),(1251,1621353595046060072),(1252,788217906391629963),(1253,1139516821147631770),(1254,986391133402873998),(1255,102816149790886),(1256,788217356300238987),(1257,842269348257251467),(1258,129755929600175),(1259,96217939001494),(1261,33853612676368513775452206),(1262,18136064257745605194104854),(1263,986376289995899027),(1264,5866762749257175728218),(1265,3416411),(1266,2842967),(1267,1544785255830536218),(1268,1139543209829310624),(1269,7674737343057508827270),(1271,1134992872366907451),(1272,837755300248821821),(1274,19647110820264355939139598),(1275,8265123215508995563547),(1277,95668787273871),(1278,309514329630174497402702397472),(1279,129755929501835),(1280,1135030266030686301),(1281,13557538989),(1282,623994324093787655415600046222),(1283,1080987070167130256),(1284,134702792384672),(1285,13959807111),(1286,11806208971939372072977),(1287,3039547),(1288,3039553),(1289,1715907196183052320),(1290,37783211921949166198521888),(1291,309520072027714081350872203293),(1292,35737953550361),(1293,3039543),(1294,103366643761203),(1295,869298093920854161),(1296,102816753819802),(1297,37783396497499936803749944),(1299,2028448957264014187361744988487686),(1300,2028404384168011861222355525255174),(1301,13872496542762679066649),(1302,1134993975368638494),(1303,16912392278),(1304,1445753894462185570),(1305,123151745228855),(1306,554633711885975223935969787929),(1307,14698143883),(1308,114359343890567),(1309,13651153631026661179442),(1310,981853444485333021),(1311,4362543159),(1312,1445688469694529562),(1313,102816284008602),(1314,132506453704913),(1315,14020088512500852293692),(1316,1418702609883824188),(1317,87971601760391),(1318,15167873163),(1319,14698463374),(1320,11806461178466844147744),(1321,139104396001450),(1322,76473265962754263198695580),(1323,102816149790862),(1324,139102985822269),(1325,139104597450972),(1326,66526225309751),(1327,7084261359569871495198),(1328,13651108582383788974135),(1329,94018982895755),(1330,9335079442422691348680),(1331,7121289987599868624982),(1332,309519768837001462063827255318),(1334,139104060407989),(1335,130303873360014),(1336,103915594293390),(1337,96218677321870),(1338,788221204657979531),(1339,11585073225236054728730),(1340,58336906516558436010918024),(1341,1139531116543705242),(1342,132506990543049),(1343,1020135434764016145685138858072),(1344,134706013634740),(1346,2028463815567242959403672777801746),(1347,1693488158186602552),(1348,1013416029702013078),(1349,1026944424797208736),(1350,132506252443864),(1351,67706967170390784734363792),(1352,124255954870343),(1353,1139544860908855483),(1354,1080959577744744497),(1355,869298093920878737),(1356,864726316652879897),(1357,91819892490375),(1358,1026944424931451080),(1359,7084252354570109820987),(1360,1026942225639629000),(1361,114362766712991),(1362,1103507267595632840),(1363,114362498293927),(1364,132506990682288),(1365,96768768655505),(1366,13872496542762007986201),(1367,113643639274792352479641625),(1368,96218408665227),(1369,111063963394207),(1370,132506252296390),(1371,106115020226720),(1372,8855306449626147848336),(1373,16616688732438838669006218255830958086),(1374,12416614577),(1375,106115490021536),(1376,720663362090967179),(1377,123709555318944),(1378,15101173920),(1379,8301904115868982468750),(1380,123709823721632),(1381,139104060407869),(1382,139104060383445),(1384,14698545350),(1385,1139544861244612796),(1386,648548036309671951),(1387,783705503623798799),(1388,53329938096157),(1389,1292586425544015904),(1390,10551929440923711389721),(1392,37782916774058281436413978),(1393,11806479192865420607517),(1394,16443408563),(1395,986391685037965471),(1397,132505110650929),(1398,564568668108900894724743995537),(1399,29319698112917294823981078),(1400,29319698112917294823981070),(1401,10551803340134145040406),(1402,702640708921843736),(1403,12765709902292852490266),(1404,7674737343058112921744),(1405,35737752051741),(1406,29319845736440270149648410),(1408,2804242887868810346502),(1409,139103389311181),(1410,114362498146449),(1411,986376289995956366),(1412,102816283836555),(1413,1544765462205054998),(1414,1396214294534086678),(1415,16926990841650492131721238),(1416,120960977428637),(1417,26599578134303431016497166),(1418,26599578080272879938953242),(1419,12987052816778924392473),(1420,53332287078425),(1421,1139516820946149533),(1422,1017924578943811722),(1423,139104395796656),(1424,7626953570371634206016490371997718),(1426,123615100291544634567647238),(1427,87421510402081),(1428,114859759342597481028821024),(1429,13960323270),(1430,4612172457219889520669),(1431,1085481872358973600),(1432,132506252435591),(1433,1950088878576943126),(1434,117269494144196338226946082),(1435,123709823778905),(1436,1562802403186180128),(1437,10551929453568162258970),(1438,10588976081698453446681),(1439,29319845722928921511723030),(1440,37781330205425513064038426),(1441,15101288653),(1442,12765561280205473407007),(1443,29319845722928921377816598),(1444,1013428677173059743),(1445,1026944424931295389),(1446,106114683740217),(1447,123709354016928),(1448,123709756711122),(1449,869297544366366874),(1450,869297544366383261),(1451,125358554308808),(1452,1693481561117065304),(1453,1585381974309797920),(1454,869298643206905910),(1455,96218408804491),(1456,5771829303),(1457,909836537881247886),(1458,11806780967026004770848),(1459,123708816728209),(1460,36573843362462369216593952),(1461,596758433233301074223644999712),(1462,8412728726288929980573),(1463,981886983818403975),(1464,132507057856724),(1465,122105197422654854925770786),(1466,1139540462862344379),(1467,106114684551229),(1468,1139544860908757171),(1469,299616249518986732073845473305),(1470,104576400452743212436971546),(1471,96768768688297),(1472,10551929440373620023313),(1473,986403780672577695),(1474,8412728729038245593245),(1475,284744042757759830836367278102),(1476,1139544860908806301),(1477,309521584070549411513952870417),(1478,1135039062661112010),(1479,1135039062661095628),(1480,13318999627365622546498),(1481,12618009843415447429145),(1482,36573216146123571549315086),(1483,792729753094414482),(1484,102816485294234),(1485,1085473625619144864),(1486,103366643761299),(1487,849303339624973870246088081440),(1488,10552235715936553009183),(1489,132506721845421),(1490,12765709898993713274909),(1491,139104395952309),(1493,79171347464225),(1494,1139536064882999453),(1495,9335115476166841434269),(1496,11806353092076122865689),(1497,1085497266528559277),(1498,544755278406032920444406988938),(1499,1085473625686147217),(1500,1139543212178481356),(1501,1666526483470770226),(1502,132506990485703),(1504,128104917229738),(1505,986391685037899933),(1506,783712103579369505),(1507,1819479540909793286),(1508,132506319544525),(1509,1085473625417687185),(1510,1715924790516842528),(1511,114362497581110),(1512,1067480668660351142),(1513,8154447280511064170674),(1514,1139516821147566234),(1515,12685041810),(1516,842271548018737298),(1517,102815746965650),(1518,29319845686869884500394006),(1519,139104395927753),(1520,11437526291494759243798),(1521,120960977633482),(1522,106115422855322),(1523,37782916796570231252451357),(1524,16175087821),(1525,37783211944479808651763729),(1526,11806479192865622130720),(1527,11806479192865622065184),(1528,1139513522142945450),(1529,103366643843242),(1530,1139540462862180509),(1531,139102986281117),(1532,139104395853929),(1533,29319808829438021958082586),(1534,10551947455322220896270),(1536,125359023669263),(1537,5829873742162616893457),(1538,981851245260775511),(1540,86441553675610017862246425),(1541,1932097572362125344),(1542,8412701700842472407194),(1543,1139543209493823661),(1544,87421711761553),(1545,111834936018355785027772471),(1546,138554573078747),(1547,87971601793169),(1548,108862389870731),(1549,132504708784326),(1551,921139219441970303187357958226),(1552,16443465941),(1553,8412701696994047139994),(1554,12619041168280206852168),(1555,792729752825897095),(1556,16443138194),(1557,6936818032816576708638),(1558,15168307339),(1559,13960298697),(1560,37783396492999085485949016),(1561,8265136760399987286172),(1562,1085495068780527819),(1563,93696068076206599713513494),(1564,9335137994166253560008),(1565,10551929453568162258958),(1566,113948932862178003679641687),(1567,253975),(1568,1085481872359006368),(1569,869298093987979421),(1570,13288718411),(1571,132506990420137),(1572,2332717292596215017449750878502944),(1573,14020088508101262188604),(1574,12987052816778589241376),(1575,13557153927),(1576,76170444176008701803921556),(1577,1085463728873414798),(1578,1062973769357050028),(1579,103366643802266),(1580,19647258443765338347929626),(1581,9298023808193931870364),(1582,9298023808193931911324),(1583,19647110851798349893599254),(1584,98416425255046),(1585,102816082509963),(1586,788210208669253766),(1587,19647073926779507122053142),(1588,11806208973588706598929),(1591,15168397482),(1593,76473561110659443088392348),(1594,544759813427198308464242081834),(1596,111829918476942290041921591),(1598,11437499272096421175334),(1599,37783211921949165929889821),(1600,19647258430258388293517350),(1601,1080926589241925649),(1602,986404327542382734),(1603,13959946375),(1604,68917073730262514229903520),(1605,9298140864396686942298),(1606,869295895300268189),(1607,16616688715103144019930474951534026758),(1608,12617969311018801094687),(1609,1139534415481356435),(1610,842261101920100502),(1611,12987070831177165439005),(1612,132506319184045),(1613,26296202859679909463449614),(1614,623989789920938291659305222299),(1615,711622073411887134),(1616,797233348962942992),(1617,1026919682631073906),(1618,8412584591307564245134),(1619,8412526042313250930856),(1620,284755528881373903497283764250),(1621,8707709930654252056605),(1622,846779545692659851),(1623,846779546095444138),(1624,810742502202261534),(1625,96218878623886),(1626,139104060145844),(1627,864790096045736000),(1628,815247750492995727),(1629,36574286124867380446691360),(1630,986399381686542483),(1631,102816753819818),(1632,101716571013289),(1633,842269349196808334),(1634,1135026963334570077),(1635,8264857502583775559738),(1636,123709555343453),(1637,702628068833566748),(1638,85768417255452),(1639,119853277724761),(1640,8264979100320718872634),(1641,139104396050608),(1642,8301958174457740894356),(1643,986391685037899935),(1644,846779546699251858),(1645,1134986279055695888),(1646,981853446364635226),(1647,648548035370131481),(1648,435806883542358030672054009992),(1649,869297544567840928),(1650,564558995484809328130700501135),(1651,124258371461295),(1652,6899870501473763836039),(1653,9002857885867424759829),(1654,564558995558641345920847175850),(1655,9298172442926029996188),(1656,96768768458887),(1657,96768768532615),(1658,8892141388779454971934),(1659,9335115476167445512380),(1660,1139531114798727325),(1661,1139516821147680944),(1662,711622071800832030),(1663,596755108835244948028352282683),(1664,139104597450940),(1665,139104597450813),(1666,1085482419967213724),(1667,8892357580805304320145),(1668,131957033476264),(1669,8043492053604476100638),(1670,711654509541335070),(1671,131951998918686),(1672,1139541008456212510),(1673,752189109372567687),(1674,131953073569822),(1675,14698545294),(1676,8302021230351088861214),(1677,123708615549073),(1678,102260554784826),(1679,131957033410728),(1680,15033114711),(1681,864740062561566745),(1682,986380138286637190),(1683,1835097),(1684,18136064199188363872485390),(1685,123152953450583),(1686,711616573571579927),(1687,128104850071694),(1688,10551785325185745502233),(1689,869293696008462390),(1690,8412728727934975844506),(1691,86865042743313),(1692,69289822828910869351608530264234631194),(1693,9335156008563756302517),(1694,125359023669390),(1695,16175112368),(1696,7084252339176946802713),(1697,792729752087707787),(1698,788216806007496734),(1699,114360954577031),(1700,711622069653323793),(1701,564555066033151200969620537478),(1702,98967590600824),(1703,103371422700243763445039126),(1704,12618581872587074895894),(1705,869283249439785056),(1706,138546586230870),(1707,103366643810479),(1708,96768768712870),(1709,68915893012529460567990440),(1710,846779546229465235),(1711,9335115474518849102011),(1712,1139543211641413819),(1713,13651113095330339184727),(1714,711635267551420446),(1715,309521584070549423607439925273),(1716,124806650757288),(1717,68915413320611904489603206),(1718,1135039055613829232),(1719,981870489063276637),(1720,729142),(1721,13557424263),(1722,990912328102273181),(1723,12987016787981905428497),(1724,103367622207080622914215958),(1726,547230857286301562250231775387),(1727,842270998598623371),(1728,1135039062660751530),(1729,124826055505240290765250582),(1730,132506722246832),(1731,1085497267669442729),(1732,106114617524393),(1733,596745435841912198558795661344),(1734,106115422871721),(1735,11437499272096421175318),(1736,98967590600728),(1737,846779546028318867),(1738,8412526040113959207050),(1739,981870484633411611),(1740,3039519),(1741,1139516821147631786),(1742,1139544861982597307),(1745,3691241495),(1746,1008905284121591904),(1747,1008892088102420513),(1748,79171347030045),(1749,544755279439118145865691332752),(1750,711654509138894875),(1751,102265185058839),(1752,1008885483583037465),(1753,564555065922452710034360025104),(1754,66528104357943),(1755,132506721845393),(1756,11437373169657520111647),(1757,10551803352778528759833),(1758,869298093987979409),(1759,720663361889624199),(1760,1008859097451470879),(1761,26296534901072137126412313),(1762,11806208974138932191257),(1763,94911671369464737698267180),(1764,1008911876089978911),(1765,710595718614070529746301829142),(1766,19647110815760756311769105),(1767,1103514415428042964),(1768,134706349506772),(1769,1085463728873529489),(1770,869298093786661009),(1772,10551749296938616569873),(1773,1013416029702013070),(1774,711616023278788623),(1775,122408351372412926619615298),(1776,13623836758),(1777,8301877102517555536017),(1778,47283362340881),(1779,1324083581899038743),(1780,10603905047),(1781,123617129618052973334986786),(1782,102815008792721),(1783,6899789433930282745942),(1784,12766061180315008196639),(1785,1013413282802032797),(1786,47283362340895),(1788,945824647734861910),(1790,1139514622124294230),(1791,13959831687),(1792,788217906391629969),(1793,247603725590029680316829155334),(1795,788221753809780822),(1796,13872496542762679320631),(1797,96768768688267),(1798,14765744275),(1799,788210208736329814),(1801,120410483073163),(1802,106115422740637),(1804,1085497267669303441),(1805,1085466478122491990),(1806,123709554950289),(1807,16174915754),(1808,1085497814405152854),(1809,132505849667754),(1810,8412728726285708402833),(1811,139104395591849),(1815,15200662116067015270441),(1816,11208450187),(1817,96217939009675),(1818,47283362340893),(1819,85767678861345),(1820,1396207697397170198),(1821,1026944424864317652),(1822,124258371362955),(1823,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522839,get4 s2522839 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522839 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc082833b1451 0x225c278832b18fa 0xa6412b835906aa 0xe041be83230536) (w 0x2024448887f09de 0x1f9444d884510b6 0xc8e44c8045105a 0x101c4c58e2f0c49)) (q (w 0x355414a829318fa 0xc8c52e889705de 0x223c42d88451132 0x36da191c045105a) (w 0x874192435985be 0x13845ac44ef8676 0x146c2e78a8d0c06 0x239c3b38a470c7e))) (q (q (w 0x12041ad86cf0d96 0x30d457c85ac8a5f 0x33fc16f85b707ee 0x15fc2a8857309f6) (w 0x1f1c0f28b4f0b02 0x2254240889b1126 0x7da323c82d0bd2 0x41460983310676)) (q (w 0x27743a38c7d01fe 0x95c12a86cf09e2 0x14bc53b829b0532 0x355432383830246) (w 0x22543f2889b1132 0x225c177882d0bd2 0x11442d8323108a 0x349c5f5410581ca)))) (q (q (q (w 0x76c0eb87850f8e 0x23ec6c741f7911e 0xc8e19e8a2b04af 0xcee0d180f50f4e) (w 0x291c1c08deb0c49 0x86424b87291bf2 0x1d9c2778c130c26 0x1b3c365895d0e8e)) (q (w 0x355444d88091122 0x29fa278c89705de 0x31f4446898b1a4e 0xf443e3832d028a) (w 0xd841b983830532 0xcec09084f114ee 0xbbc44785e9112a 0x22646aa81f7112e))) (q (q (w 0x11441688451136 0x7de072810510b6 0x2bda19dc5210c81 0x1a7c10c44f192ce) (w 0x304c323c6590c4b 0x1b1c3b982fb09de 0xb543b887671016 0x146c2b98a4705b6)) (q (w 0x14bc5a7857f04aa 0x17a444a8481129a 0xbbc40488931122 0x77c6aa889b112e) (w 0x225212ac899108a 0x19842a685b3090e 0x1384394857d0b02 0x304c31a86330432))))) (q (q (q (q (w 0x1b044c587450eae 0x2024449889118fa 0x1f1c0ef837d0702 0x225c6aa8a5d0706) (w 0x10344e3452f9136 0x1dcc3ab86350c66 0x192410c8c128c93 0x198439487311aaa)) (q (w 0xdf452e852f043a 0x224444c82550702 0x7dc422889b1012 0x20b442d80e5020a) (w 0xa4c20340e5808a 0x216c44b82ef1902 0x416022882d108a 0xa5414c8939077d))) (q (q (w 0x216c082889705de 0x26ac022882d108a 0x39c30a410590da 0x39e3a982190c22) (w 0x15545d685b71b9d 0x22542ec864f0c96 0x11441688930bd2 0xde43e3837301ca)) (q (w 0x416436885b020a 0x374202bc3a500ad 0x15c327864b09a2 0x17a444a85d9188e) (w 0x394022882d1126 0x17a44164045820a 0x39639480e680af 0x15fa073c5d90c0d)))) (q (q (q (w 0x7de0ee81058926 0x1baa12ac4930639 0x132c2b9431d83ce 0x101e4c0857c86fb) (w 0x173402c805b0825 0x9e414285ca80b3 0x122e2458d068a5f 0x15ce16e82d71015)) (q (w 0x115a324c3170c95 0xc6c32444578596 0x198e2488a7c8c93 0x12462db84910c11) (w 0x1f92332c663175d 0x379443646b59bea 0x1f4430c87d48dc7 0x1d4e19b87be8e7f))) (q (q (w 0xbd2404c49d1475 0x148445346bb8d76 0xe7435e48f191a2 0xad452849238732) (w 0x276624e86129273 0x15b24eec37318ad 0x25415649ed8c76 0x27e62dc8db693e7)) (q (w 0xdb41b8827b0771 0x4341813c944b 0x1b9c21f86428003 0x137a09ec32f16e6) (w 0x1aea21fc3d707b6 0x33c2065c1f50196 0xaf41e24683812a 0x4244d18b3a8d77)))))) (q (q (q (q (q (w 0x291e0478a729453 0x243a040c2630101 0x1afc1934a518436 0x29ae29087028d7f) (w 0x1e5a53fc5e90f5d 0x1e7a541c79f1936 0x1e8a50cca3f1432 0x23d254cca3f1532)) (q (w 0x30fc69648f58a42 0x4dc21b86f2959f 0x365256fc5030ade 0x148c56d4ae98016) (w 0x2c0b04adb9036 0x2d5c2e24af9801a 0x1bb637683f495ff 0x134a591c5d90f19))) (q (q (w 0x17644574b5787e6 0x22f46514b598bd2 0x35a457485c696e7 0x1e4419b877e9753) (w 0xf0c1e082b5175f 0x161c2e08516977f 0x53c326836d0c9e 0x145e67c85490742)) (q (w 0x1e1a565c51b1595 0x1fd25f5c7930a42 0x1540b04bff9a16 0x1f3c09288a2980f) (w 0x2ba457c83709827 0xcac14c836095f3 0xd7c14983c2983b 0x1a34345896d0dae)))) (q (q (q (w 0x163c2c586308527 0x31ae11f8604986b 0x211a5fccbf910ed 0x36e2636c88d0212) (w 0xb5c5d4498f931e 0x1c1a16bc5d901ce 0x263c1e24b339666 0x257a5d4c1bf131f)) (q (w 0x37ba4afc68f052a 0x140b04c718296 0x1d5457c4c778006 0x14b61c2852c95f3) (w 0x31ee003800d1b65 0x5a6001800502d1 0x20fa640c5211195 0x146c5d34ca38272))) (q (q (w 0xb7616e89f899e3 0x27e619b84e70c6d 0x202a67cc8d30309 0x1d4c3e94cff8732) (w 0x1c006871e8ea7 0x3438a4d078016 0x1852685c00b000e 0xca2696c2ef093a)) (q (w 0x1f0a6bdc21b01ea 0x148c3e14d958366 0x368614486049b3f 0x35a26d9c27915d1) (w 0x1dda6dbc3a9074a 0xb8a6e7c1b3037a 0x1de26e8c20f0426 0x2bca601cdcf1806))))) (q (q (q (q (w 0x165462a4dcf8366 0x37960d787ca9baf 0x375256dc1b315b5 0x6e43d14dd58726) (w 0x6fc67e4def837e 0x6e40d9879499fb 0x176462341b39a1a 0x11b638b846c9a1b)) (q (w 0x219a685c8b91a15 0x219a6fbc8a70272 0xb4c6de4df989e6 0x38165748d9a9bf7) (w 0x1dda63dc78b18f5 0x36a66d48795039e 0x38466c881c51a0d 0x1e821d4c3a91bf5))) (q (q (w 0x14c43e94df99bf2 0x1ed4274889a9bf7 0xb4c16f8d0a9c2f 0x37ee6fd88d09a17) (w 0x37663c28dd90fc9 0x1dd26a4c1bd1a91 0x35266a487790372 0x73c3d485210f69)) (q (w 0x7143e74e2997d6 0x7143e64e2b8f5e 0x1902708ce111b22 0x190644d88991aaa) (w 0x2c72169c2d30799 0x7845db4b1d885e 0x38be03a88329c5b 0x237a62ac5d918a9)))) (q (q (q (w 0x1e02720c9171336 0x64c03a87870272 0x168c3044e43832e 0x391e2f488c89c8b) (w 0x35ae00580071ad5 0x245a668ccd110b9 0x7ec2e64e498e0a 0x341e3e68d069c97)) (q (w 0x158628a85610a31 0xfac2168b8d17c5 0xb4e1c982d2971b 0x39363d784e91129) (w 0x9a24ddc1411375 0x17a47154a6394c6 0xb546d083d29c9f 0x2d420f803e9b43))) (q (q (w 0xe9c361403f8162 0x1b0e04b8d44883f 0x342a15cc28f0571 0x2d644184d0b85b2) (w 0x2b060ea8ac096b3 0x3b26a2c0d71ab9 0x84c60740ed8426 0x1cd62c68734981f)) (q (w 0x37322c6c58d0e65 0x7d455d47338376 0x35766be836e9577 0x2b1a6bec1d7160d) (w 0x75c0764ac783be 0xdf669f837c81db 0x2e3225dc1cb0975 0x11343054b8d9792))))))) (q (q (q (q (q (q (w 0x134c43f444d88a6 0x1e6a305c3d7110e 0x1dda5e4c71f038a 0x2ba26e6c7870a46) (w 0x1d54702427f84fe 0x2fee0978bfa9c0b 0x39463c081cf0f41 0xd6a729c5e9115d)) (q (w 0x53c5a9426f84de 0x1e4427687749cab 0x2b4c610862c9caf 0x16045a784fa8c5b) (w 0x396e68e885a9cb3 0x396272ec5e9118d 0x12042bf4e5f8902 0x1e1c0da87a89cc3))) (q (q (w 0x1dda732c7e71cc7 0x6bc5fe4e67836a 0x1e3c45287d100ea 0x2bd43cb4e698fe2) (w 0x1fbc0d687ce95eb 0xe4c1c88d4c9cd7 0xe4c1c88b729cdb 0x2f0e1ca8bc29cdf)) (q (w 0x399e57a81ad1ccd 0x4a2738c43f10fd 0x139c42f4e738512 0x14ac39f485b90b6) (w 0x18fc66e86430c7e 0x337609d86fa8e7f 0x300c3c48de50fd1 0x22d4273889a9807)))) (q (q (q (w 0x39d6290856c9bcb 0x1eba4d3c3a7134d 0x6b43e54e6b9cd6 0x39e666687ca9cef) (w 0xf3a73dc25306bd 0x1a273ec3a70582 0x17a4055406988a2 0x3a06091835c9cff)) (q (w 0x6b43e84e838706 0x6b43d94e858f62 0x1edc0e087789d0f 0xd6a57ace6715ea) (w 0x139c6d24e6784a6 0x241a744c80b1a9a 0x219a745c4970a36 0x148c4534e8d90b6))) (q (q (w 0x36b46cb87e69d1f 0x3a4e0de855c9d23 0xfa74ac1fb0251 0x1f8201fc2a904fa) (w 0x1e0a13ecdef19fa 0x7443d04e97839e 0x2f3419d4e9990ae 0x148c381433b8a42)) (q (w 0x3a6e04381a8979b 0x145424b851b167d 0x1f43104b3f8a32 0x3a5e74b87a280fb) (w 0x1bca6cacd950fc1 0x1bce28385050966 0x1c6c36f88e70bed 0x17d45b445f78e42))))) (q (q (q (q (w 0x17de2fb85710bf2 0x1eda5b4cd9f10dd 0x36566ca81cb037e 0x1c8a6cfc097034d) (w 0x1aea74ec15102aa 0x9ec6074345868a 0x7b235dcc5514a6 0xdec4a54c5582fe)) (q (w 0x2de618a8b789d3f 0x117a750c42f0a31 0x14c43e14ea3948a 0x139c4a54ea590fa) (w 0x3aa61c1894a9d4f 0x74e0e981d10ee9 0x314a03ec48500f9 0x12147094eab8112))) (q (q (w 0x10bc6068ad09c27 0x3abe5208c689d5b 0x3872758c3fd149d 0x3ace0f3831d0226) (w 0x375a75ac17515a5 0x23f26ebc591042a 0x25c63248fd82ae 0xfac2258be29d6f)) (q (w 0x164c2ca86028897 0x188604686209d73 0x29da509ca130c7d 0x48453b4a0f941e) (w 0x3af61b98a769d77 0x262567cacf1bd1 0x37a661685cd0546 0x1dd275fc4c90b99)))) (q (q (q (w 0x70c3d64ec1838e 0x70c0e687769d87 0x3b0676087949d8b 0x3b1e3c681cd0f5d) (w 0x3a560ff82091d29 0x2cc05b828300d9 0x5440aa87148507 0x2b1c088893a9d93)) (q (w 0x3b3601785ac9d97 0x622767c0930351 0x3b147604ed187ba 0x2a6654c88409d83) (w 0x3b160dd81b10eed 0x1c2c769c1390a09 0x36c43f44ed591be 0x1ea26d8cd490f56))) (q (q (w 0x1f8276bc7e70372 0x3b663e187a3035a 0x1fda76dc1b70f29 0x256a76ec12f0706) (w 0x236276fcb4b03b2 0x1e226e2cdc501f2 0x74e0e987ab039a 0x1dfa770cbb71b61)) (q (w 0x2ada771cb5d1c5a 0x6dc3ba4ee585be 0x1602774c1bb1dcf 0x6c476d4eeb891e) (w 0x2d164f18b449db7 0x21c43e581b10fd1 0x37043f44d959b2a 0x64a13ec27d10e2)))))) (q (q (q (q (q (w 0xb442484995932a 0x30ce1f28c328923 0x21c21a0c3410cb1 0x3baa6e0c1d31d2e) (w 0x2a5c6d84e9783ce 0x28641e24eeb8356 0x1e5c0e187b69ddb 0x34c276cced91db6)) (q (w 0x8a46134eef824a 0x51c0fd8b96984f 0x3a6442f4ef18296 0x52c0a381fe9d33) (w 0xabc1b98cae9de7 0x3e43d74ef58782 0xf4455c8abc9def 0x6e43d04ab987a6))) (q (q (w 0x123c0ee8580957b 0x3b0e76187cc9df3 0x3bee3db81c70ef1 0x1fca77acef50789) (w 0x3bea77ec8b3037e 0x3ec3d84ec59d8a 0x30fc56787dc9df7 0x3bfe16780aa959f)) (q (w 0x3b72243c591090d 0x4bc3fb4edd8a56 0x266e4cd84de9e03 0x20da781c1e5083d) (w 0x37743c24f0592d6 0x3afe1318ebe9bbb 0x1f4445281d5160d 0x15c2783c5310a42)))) (q (q (q (w 0x235c5f64f0992b2 0x235c0ca4f0b924a 0x1602786c12318d2 0x13cc3d84f0f86fa) (w 0x3c4e15f878e9e23 0x1ec278ac1d10f61 0x3345134f178686 0x2fc51340cd8962)) (q (w 0x17945d94a27897e 0x3c267848a0c9767 0x3dc08d80bf0325 0x1fc03d86fa817f) (w 0x1e3c0e787b080f7 0xed455f40f79582 0x3c6e58d8f198756 0x6ac28d8f07119e))) (q (q (w 0x3c1e3d881cf0f1e 0xc640c680ad1bfd 0x2b658d83d3157e 0x15a421384f10e2d) (w 0x23346ff846908ce 0x22943d880ad119e 0x2b60d28b070242 0xe8c0bc8a7916e5)) (q (w 0x17a441c44f1874e 0x2c453cc2cd0ad3 0x2edc05688c702f6 0x940188f0709e2) (w 0x6ac03d86fb034a 0x73c3c78f1510f2 0x3042012c0f70f62 0x73c3c7802501aa))))) (q (q (q (q (w 0x7143d840258f62 0x2dca012c0250fa2 0x6e43d840ad85b2 0x1372012c0250fe2) (w 0x1ec0d340f787e6 0x1e3c3e881a3027e 0x6e40e781c50fe2 0x960d580250f62)) (q (w 0x231a03dc0ad07a9 0x3a5c5a540ad8ad2 0xdf42bf417b8afa 0x3c1e16f849309e3) (w 0x29e405c818107a5 0x231c72c857f0846 0x22c40d5817b1e0e 0x22c424188bd004a))) (q (q (w 0x113c055417b804a 0x15fc5a584150bd2 0x9445881ab117a 0x5ec3c781b50fe2) (w 0xe8c65241818f62 0x133c0888dab19e6 0x11d40b28ac71276 0x17a405589a7012e)) (q (w 0x1fc401288b10356 0x1ec40bd878f036a 0x60645e818111a6 0x22c40c08e61118d) (w 0xdf24d3c1ab004a 0x306437d4a7985b6 0x29e45b980ed07f2 0x269c2ba8b4b082a)))) (q (q (q (w 0x22f40c088c7083e 0x1fc401288b10356 0x1ec40bd878f036a 0x6065c2857c82f7) (w 0x22c40d588bd02f6 0x21c759417b804a 0x1fc401288b1117a 0x1f440e0878f1d0a)) (q (w 0x2c220bdc7b102f6 0x4e4452457582aa 0x2c260048d42934f 0x380406a8cf30df5) (w 0x9445881ab125a 0x7343c781b70fe2 0x5ec43c82af0f62 0x7dc1be8ede970b))) (q (q (w 0x20e415b88c70926 0x1fc445e82af170a 0x1e3c01288b1036e 0x1ec40e187d1039a) (w 0x2c1215bc17b10f2 0x2e162448ef9082a 0x22c445e854d1696 0x1e3c0db87f1004a)) (q (w 0x1ec40e187d1039a 0x39726a1c17b10f2 0x6dc3f88d4303ee 0x7343c780251162) (w 0x39860bd88790f62 0x2bb62a983ad15d9 0x233c1bd8a411261 0xb241298b7315da)))))))) (q (q (q (q (q (q (q (w 0x33cc19a82ad1966 0x48437d8851005e 0x378c70080d510ca 0x39840558085125a) (w 0x1f440d588bd056e 0x1fc40e6878f0386 0x5ec43c87b1036e 0x2d2a15bc0251162)) (q (w 0x612496c57d1df2 0x133c15b80670282 0x24b46a1857f0912 0x70c3f8878f0fa2) (w 0x21e43d881b7039a 0x6ac01288b102f6 0x98c5394025917a 0x5ee0dc87f080cf))) (q (q (w 0x616347895d1b71 0x325215bc41b0ec5 0x245c437441b83b2 0x2bb63b986148ec7) (w 0x32564f9808f03f9 0x1e8a6a1c1b50f45 0x26845564d239a46 0x2bb657687169bc7)) (q (w 0x378e6bc86191bc5 0x398638089e30a05 0x28a2759c99b0331 0xbbc5144edf8246) (w 0x3c564c984dc9e0f 0x31e278ec49d0a11 0xb2c0554a0f941e 0x1c2e38585089e3f)))) (q (q (q (w 0x352a254cc850951 0x2fca005c00b000e 0x25bc59d4d4b997e 0x494385881a9e43) (w 0x3c9615680aa9e47 0x3c9e3d180fd1081 0x3ca63d980fd10a5 0xc7a54cca191531)) (q (w 0x78c2be431f8a9e 0xbbc1954f2b8aa6 0x77477c84069e5b 0x154c0ec857c9e5f) (w 0x101e4ad84069e63 0x15ec3228a7d1301 0x2fd62f28bf48c8b 0x3cce09c870b1249))) (q (q (w 0x33da79ac49d0a09 0x6dc6334f378bb2 0x6dc6e24f3981f2 0x3bd61318ef49b8b) (w 0x1be621486f904b1 0x1424135804d0872 0x1c3c1b0835d1da6 0x18543a587490cd2)) (q (w 0x6dc56e404d8272 0x3cf628d85049e77 0x17342e7842715c1 0x48429585a70b8e) (w 0xc441cd83711136 0x224c11f82a50016 0x2b86140826306e6 0x6c40e3849b0fc9))))) (q (q (q (q (w 0x2ff404b87e48937 0x126c1e186d70d16 0xdcc57082ad00de 0x26e443682af04c6) (w 0x3a8224dc353051e 0x1141b88ae181be 0x1a2c3f281950242 0x1bc43683c30dae)) (q (w 0x3cfe242860697fb 0xb3c6578ced07a9 0x169c1564ced84c6 0x27542e3845b1e83) (w 0x22542f480ab04c6 0x3d0e2a585771306 0xafc44c8b8b112d 0x3d0c43684830f0a))) (q (q (w 0x22342a687c7112a 0x12042a5889b0a72 0x10341788a849e87 0x184430785330a6a) (w 0x126c32085670c66 0x21fc44888971aaa 0x1b5c3b9889b1132 0x1b6c47386d90ed2)) (q (w 0x71c1578373077e 0xdac1cc839b0f8e 0xb3c436858504c6 0x14ce70d82d10f0a) (w 0xb742b98e211e7d 0x11a42b7888e8a6b 0x35a2542c6091b0a 0x21b4542839305b6)))) (q (q (q (w 0x1e1442285991272 0x2e8c4054a858a6a 0x386c1538b7f0b3a 0x2cbc6b44ba384c6) (w 0x21b444783930902 0x14d43c281c70392 0x2e8c4168a850356 0x14d60e087a6838f)) (q (w 0x2a160d58df51855 0x124c0fb8a790b01 0x7140d6888f0fca 0xe5440587c70f4e) (w 0xb7c6ea8bb7156e 0x7da53cc0450356 0x223c3f284931e1e 0x21b40d581d1036e))) (q (q (w 0x21b2597c7a714f2 0x15cc1cc8a79150a 0x21b471b8045165e 0xb3402b457394f2) (w 0x6ac2b98895156e 0x1f940438dda8ae7 0x1f1c0e2888f035a 0xb643d383d3072a)) (q (w 0x1146ea85731016 0x1fc0584a798356 0x5540a8806d12a2 0x223c3f28ac514f2) (w 0x1f1c3d381c5035a 0xf4c1ea83950496 0x37542b9880b05b2 0x21b2058c1ab008a)))))) (q (q (q (q (q (w 0x1f1a2b9c0b11c6a 0x21b435a85731822 0x50c35a4a798162 0x2c4436804514f2) (w 0x223a058c5730f8e 0xf7a2b9c0b11756 0x1f9402281431b7e 0x1e9c0e081b50f8e)) (q (w 0x15cc05887850356 0x15ce29a87c687bf 0x44235ac1ab157d 0x31c43f281a301da) (w 0x14d43d387c7036a 0x2c43c281ab0d6a 0x15ca1efc04507be 0x1e1402283df072a))) (q (q (w 0x2c43c286e30162 0xf7e1ce8cfe8163 0x1822053c0a719f1 0xe541b745358b72) (w 0xe4c1608cae8ae7 0xe4c40546b584b6 0xa146ab43938722 0x20f41f846e38512)) (q (w 0x29e606f82f8907b 0x262c19282631439 0x2a1636b8ef4943b 0x2b1605883a1143a) (w 0x2a12597c5230a0d 0x15c43689ab0162 0x126c5bf4bab808a 0x1bc4874c2b84c6)))) (q (q (q (w 0x247c3f2823f032a 0x484615888d02b2 0xe6c173880b1486 0x28741928263073e) (w 0x1f1c5d5868b1316 0x15c42280b1158a 0x28764d5886d008a 0x5742178d7312a1)) (q (w 0x8a44f94ac582b6 0x14ac5be8c7e9757 0x22345d58c710f8e 0xb9c5218121158a) (w 0x1b5c4c58967064a 0x226c05882631dea 0x21b444b89ab143a 0x28760228057108a))) (q (q (w 0xe4a562c39715cd 0x6543f24b7d9b1a 0x1bc65c86951857 0x169c308890f0e96) (w 0x2e742c280b1145e 0xdac1738c570242 0x1ad413185ed0252 0x2df41318bf3112e)) (q (w 0x31c650e804500ae 0x5540ce8e070559 0x33e62d3890e9973 0x14f438b8d77111d) (w 0x1540ca81610d16 0x146c09080b100de 0x33e42e64cff8fca 0x2e7465c8cff1aba))))) (q (q (q (q (w 0x5dc65782cd0f0a 0x98c1b58a6718ae 0xdac5f98c7116f2 0x15c50e826316fa) (w 0x27cc4a84a1d808a 0x26e462b8b9d00aa 0xd4c131890f054e 0x86c0228057051e)) (q (w 0x2ff444649b9943a 0x2f5c3e3849b012e 0x26e405883730742 0x98c15382af121e) (w 0x15c50e821b008a 0x84c04082e48937 0x2fcc02a8951041e 0x26e42f68c57173a))) (q (q (w 0x11413182a7121e 0x299e02b8a1d0436 0x6544a880910fc9 0x2f5c521812100aa) (w 0x287410d890f00de 0x26ac77a86d70d16 0x2c402b89b910da 0x30aa5beca67008a)) (q (w 0x2ff6058812102a2 0xb9c24d8d550c21 0x299c5be8bfd1486 0x86c487806f112e) (w 0x1dcc3458899143a 0x21b44d58ef50dae 0x11405880571372 0x2ff45214c2b8b0a)))) (q (q (q (w 0x36045338b7d0936 0x3bd436b868b1856 0x243c153806f1356 0x86c4dc886d04c6) (w 0x1142f68057143a 0x9841b540578162 0x8a4497895105ce 0x27cc70742618436)) (q (w 0x1234325449b855a 0x98c52949b98736 0x299e3248cb4943b 0x11211bc2370e59) (w 0x1cb602b8895143a 0xdcc1c989ab1445 0x1142d785fd195e 0x28762e78057112a))) (q (q (w 0x17342ff845b14ad 0x126a511c2630b8e 0x18fc1b98b9d04c2 0x1b5c36c898b0ed2) (w 0xb3c43689ab078a 0x173c42280b1055e 0x225402282630b8e 0x288c304426180ae)) (q (w 0x171c1308b7f143a 0x15c44a804504c6 0x26ac4758ae284c3 0x98224dc0b110da) (w 0x1cb444d88991aaa 0x182422d85cc84c3 0x223c179888c8e5b 0xf14518853285e7))))))) (q (q (q (q (q (q (w 0xabc167886d1356 0x15c44a88450162 0x28f2299c0450b0a 0x1f1c5218a15123e) (w 0xf7c188886d1356 0x14cc65783730726 0x225c058889b1aaa 0x22545d18899041e)) (q (w 0x114130826300ae 0x14cc2ec89b88a67 0x1141308ba304c6 0x141a130c057112a) (w 0x128437381210a52 0xb9c17884af06e2 0x1cbc37e86110c1e 0x18cc20685b50e56))) (q (q (w 0x109c43f88910c6a 0x223c7a18486881b 0x185c52d851b0ade 0x255c44c89ab081a) (w 0x1b744b3877311ce 0x11a41e186d70db6 0x2504157886d0f8e 0x389c62383730742)) (q (w 0x202c5f9822d0b72 0x211405889b917e2 0x1142e58585112e 0x103602b88950bb2) (w 0x33dc24582e1163d 0xabc2d788ec890f 0x121c245c6070c06 0x224c05888991356)))) (q (q (q (w 0x193c268861710da 0x15c44a85d90c96 0x83c2ec8cb4890f 0x296c610888c8943) (w 0x223c2b7851b0a46 0x1b744ab8481148a 0xdcc1d083c30f8e 0x16e44a084690942)) (q (w 0xabc43688930162 0x202c1cd84868943 0x12847134487808a 0x15c44a8261090e) (w 0x1036022840d04be 0x180a243c8931489 0x134424384a18b32 0x17642068b751b3a))) (q (q (w 0x103602b8895008a 0x1d9a243c33d1975 0x16fc31e836b0e86 0x2252257c5850b9e) (w 0x2802250c0570942 0x37646468cd703be 0x1844257874b0d2a 0xb9c16f88991aaa)) (q (w 0xdac1e783d10242 0x2c42df8d4b06de 0x20b444b8057112a 0x103444d858504c2) (w 0x28d43d344af808a 0x355424080b1111e 0x12bc250889908d2 0x103402b8895108a))))) (q (q (q (q (w 0x16fc623880a8943 0x22542508bf304be 0x223a250c04500ae 0x255c0e38d850a62) (w 0x18fc3b8876f0dbe 0x1f1c2e788991aaa 0xe542dc8c4705b6 0x12841b983930722)) (q (w 0x226c02b8895008a 0x355450941c7881a 0x128644d80b1066e 0x2c4447890511ed) (w 0x71c4368845066e 0x11a4240840d1aaa 0xbca257c057112a 0x1d643b48ad1156a))) (q (q (w 0x22542d7859b0c66 0x2a3448242f380ae 0x18f431a851b09c2 0x1b6436d876911ce) (w 0xbcc30482af078a 0x12bc24585cf0b7a 0x2c444c89ab1aaa 0x103444d8057112a)) (q (w 0x1f1a0e3c1c710da 0x1484298888d1aea 0x150c58842f38a36 0x173c517863c881b) (w 0x15bc38c87691136 0x120444784690162 0x3822257c057112a 0x1c6c47388991aaa)))) (q (q (q (w 0x103444685210ade 0x223c23488450162 0x224c79b889b0902 0x15c44a804508fa) (w 0x3d45b08b0c8a67 0x4943f281a906da 0x116c44685070242 0x1b1c4b38427085e)) (q (w 0x12bc39087170b8a 0x14cc3e385310ade 0x21140588f371136 0x11f423481c71126) (w 0x15c44a8481111e 0xe5c4364533808a 0x1da444c86411272 0x15bc39087190dbe))) (q (q (w 0x19061b980b10a46 0x14842d684af18d5 0xe841ef889b0b72 0x116444686410f8e) (w 0x71c4228045085e 0x223c242878508d2 0x20b402b88950902 0x226a1efc53304c2)) (q (w 0x17142ec84af05e6 0x114240888f07be 0xf7e0e38057112a 0x118a22ccaa70b59) (w 0xdb42e081511bd2 0xff44a882f7173a 0x202c1c98c2d08b2 0xa140e3835905b6)))))) (q (q (q (q (q (w 0x15c44a86090c06 0x14846f04285808a 0x1384546888f05e6 0x239c31e86350a36) (w 0xf1436c86db0ed2 0x11444c8d551356 0x226c02b88950162 0x250414284af90da)) (q (w 0x180c30485cf055e 0xa161ef8057112a 0x185c6aa8dfd0c95 0x2b3a245c0b10916) (w 0x1484194888f1be6 0x12bc446863d052a 0x1d6420686c70ed2 0x18cc1b987c70ec2))) (q (q (w 0x226c6aa84a10936 0x26ac24585cf0bb2 0x224c422804510da 0x16bc1ef8261105a) (w 0xa1444c85b70b72 0x376224dc057112a 0x48444781e703be 0x202c2e08a2105e6)) (q (w 0x1da431e85dd1a96 0x18cc3b087590d2a 0x20b4058889b1aaa 0xf4c44c85af04c2) (w 0xcb41ef86070b9e 0xa142dc8393079e 0x17640228057112a 0xf7c02b88950c0e)))) (q (q (q (w 0x12863138d9c85e7 0x321c4a882f71239 0x2c461f8196895f 0x239c52e86328a67) (w 0x355442285330d1e 0x10cc25787e51bba 0xe4c2d7882d0b8a 0xb5440584a11132)) (q (w 0xbcc2fe82df0b72 0x71c1ef82850936 0x11402b889504c2 0xbcc2fe8afe84c3) (w 0xa142db81c71126 0x71e1308057112a 0x21b44d58b710915 0x16e444c8261038e))) (q (q (w 0xf7c02b8895008a 0x17643244057850a 0x26cc298894a838f 0xe6465342619092) (w 0x18bc63c4285873a 0x1b1c0848c911b1e 0x1c343a389990e22 0xbc63042f3893a)) (q (w 0x36ca1c9c90f1486 0xf7e1e983d1048a 0x192c1c985d91ba1 0x336417c8c2919f6) (w 0x122e1cb836d01ae 0x93c245805f08cd 0xe5c5ea836d01ae 0x3a8202fc1db033e))))) (q (q (q (q (w 0x136c423848b892e 0x267c07a80570e06 0x1e7c58c8c970e2e 0x77c42485310356) (w 0x17c42a81d70f7e 0x4bc283405f90a2 0x119c5278427108e 0x267c4b384dd07e6)) (q (w 0x2c642b6449b907e 0x3d424d8056895f 0x2c640eb87bf033e 0x1e7c257871700be) (w 0x17e0d581df1092 0x15e44eb8c630725 0x34bc172419f812e 0x13a42b8449b8c02))) (q (q (w 0x25c1c989d6895f 0x15c44da89168727 0x32ac3df453389d2 0x17e0eb83c900be) (w 0x211c02f849b0b59 0x2bc52785c30b82 0x351c4f9846704f2 0x69454d803119e6)) (q (w 0x347a02fc09713ae 0x9e62d686011a5e 0x33cc6a3849b8b86 0xc4233802f13e6) (w 0x12545514579812e 0x177c2e085d911aa 0x2c644fe88550c9e 0x5d442488410f3e)))) (q (q (q (w 0x7640bb81d703aa 0x14001884702ce 0x15e40d381ab00be 0x20fc15582af13e6) (w 0x3aba0b3c097121e 0x17f642085df86f2 0x26a450384a90a21 0x1dfc2fe82cf03be)) (q (w 0x51468b87bf015e 0xabc41f8167085e 0x27cc155890f04a6 0x15e40d3805f0242) (w 0x281c639405f812e 0x12a64b4856e82cf 0x242202fc22900bd 0x2b1c4244511812e))) (q (q (w 0x1e7c17285330af3 0x69407a81ab015e 0x15c4288a7313ae 0x29bc527884708d2) (w 0xab42d385c70bfe 0x10cc3fe89bf089e 0x17c04b851108ce 0xb9449485788bfb)) (q (w 0x69c4b380af0e2e 0x17f409080d50a12 0x29bc2ff87fd093a 0x109c2198469108e) (w 0x214442980570b8e 0x169c233844f149e 0x26fc1568a730a22 0x2ce2288c05f012e))))))))) (q (q (q (q (q (q (q (q (w 0x15e642385230356 0x15e4282849d10a1 0x48402b88470a46 0x69c08b87bf02a6) (w 0x144413287fd01aa 0x177a2bcc09700be 0x1dfc4278841057e 0x21240ee84811276)) (q (w 0x3543df81a70af2 0x20fc04b8121022e 0x9943fe8253033e 0x45e234805f0a22) (w 0xde4634812f1481 0x213c4208847057e 0x376c3bf87bf120e 0x7740ec85770902))) (q (q (w 0x14cc4284579907e 0x6ac07a88470f3e 0x15e44248d3d0bfb 0x275c0d280d900ae) (w 0x25c4268469022e 0x9943fe8253033e 0x2cba08bc05f0a22 0x167c4a04579825e)) (q (w 0x11c473a884f10aa 0x15e43df8c110efe 0x1c044cf89e30e2e 0x26c402b84dd0bfa) (w 0xfcc41f80f50336 0x29520cdc1ab108e 0x3b74780885506e6 0x212442387bf0a46)))) (q (q (q (w 0x275c0cd81a48bfb 0x20fc42485fd027e 0x9943fe8253033e 0x109c68b846500be) (w 0x45c23185c10856 0x24520cdc511012e 0x2ec66445fd83b2 0x17f43df83791e02)) (q (w 0x109c0cd8ac71082 0x45c68b8463108e 0x144412982650ffa 0x25c02f819f107e) (w 0x45e5d3885480bf 0x27520cdc0bb0af9 0xaf41a0419f8bb2 0xaee1e183c10576))) (q (q (w 0xaf6235846f1381 0x34a21a0c4151541 0x161c1b6451186e6 0x14f41cb8a930a26) (w 0x161e46c83c08a27 0x39822fec49d1679 0x1f9a320c4d3093a 0x1d0e26984dd18da)) (q (w 0x1e9e433833710ad 0x1fc4416cb1510a1 0x1fc40128c3a911b 0x4e4431489390a2) (w 0x37bc438489b9146 0x15d41338bd891b3 0x23b61fd85ac91d7 0x2dfa484c96f1d05))))) (q (q (q (q (w 0x264c6c7491d8596 0x3f4494c4dd123f 0x338c6e8493b89da 0x3f42994969956e) (w 0x217442f87a110ca 0x26c619a87b09357 0x8124dac0fd0f61 0x42444b49d586ea)) (q (w 0x28762198e3c93e7 0x2912511cdbb0f61 0x1b2517c47d1872 0x14605b80b900a2) (w 0x2dca02cc42f00b1 0x2dca05bc2d505b6 0xf4c1e882450636 0x39c12489408173))) (q (q (w 0x28c621788d485ab 0xf7a51ac1d91591 0xdbc0eb8b1b1442 0x367251ec1430742) (w 0x3e44fa4a419852 0x25c4494a55866a 0x45608a87b094bb 0x98c2e6845d0b59)) (q (w 0x29be06d8c0688bb 0x29042ec8dd105f1 0xf4418783de9483 0x2a9e1578e269543) (w 0x2aa563c2671959 0x266c61d4aff84c6 0x234c1be4b0d8212 0x2c46162875486fb)))) (q (q (q (w 0x1e1a46cc1b711b1 0x1d8c4364b2f922e 0x2ce65ff87e88ec7 0x171a59ecbc51061) (w 0x1c0c4514b6184c6 0x12742908ed496e3 0x2e8e2738c9696fb 0x2f160d58ee51b61)) (q (w 0x13725ecc8dd167d 0x2ffe2748bfd81fa 0x25c4a780d5034d 0x1ae437283f4980f) (w 0x10ac2d28ea28d73 0x942372c3eb17d2 0x3a8c1f886090b46 0x2c244a74251948a))) (q (q (w 0x35722d1c1db059a 0x366c5ea8b7902ee 0x111c2324609872e 0x2424579444788ce) (w 0x2c262f488629213 0x377241ac1db1069 0x26025bcc0751cae 0x3ae44bf857f17be)) (q (w 0x2242324be98902 0x30ae2408eb89853 0x3722616c49709b1 0xfdc2274c399bde) (w 0x84c5f84c6b88fa 0x56c0ae86fa97e3 0x32ae1cf8b7298e3 0x6a2656c4e70ad9)))))) (q (q (q (q (q (w 0x165413f4cb99a8a 0x1f840d7878284ff 0x112a0d7cec50f86 0x6dc52a444b88a6) (w 0x1b8e3718b6088a7 0x33da1becd3f06f9 0xb5416b4a559386 0x2c0e5818b8c85af)) (q (w 0x3c320f9c1f30d59 0x162c11b46ad8362 0x24ee19e893a846f 0x2de2372c3ed0dc9) (w 0xf6c0664b79831e 0x24b60ea892c819b 0x23aa22ec45d121d 0x83401f48eb8012))) (q (q (w 0x19162cb8644807f 0x4f2379c58f0de5 0x21c231413d877a 0x16742e443bd8906) (w 0x177449984f68b3b 0xb0c01f44f784ba 0xb0e5cf84da807f 0x35a22e4c4e71975)) (q (w 0x1f72499c39f0736 0x25646564a5f94be 0x332630b8a92971b 0x209e46a882708c5) (w 0x1f2a66cc1e50af9 0x29c41e94cf7825e 0xa240114cf98582 0x270c7024023850e)))) (q (q (q (w 0x2e043d84287872e 0x1fca67fc7f10f1e 0x1a62694c7e71012 0x1ea234cc2b31652) (w 0x15bc2748e170a42 0x39dc3d54d458ae2 0x2c5c3f94d558366 0x1dec2824b178fd2)) (q (w 0x1e841a388668ef7 0x36061ca8abe9abb 0x1fca6cdcefd10f5 0x1e9c41f4db394be) (w 0x21dc19b88c88f4f 0xcdc5f64dbb909e 0x1f041c588689b93 0xb2c5884dd993de))) (q (q (w 0x325664a82ac9623 0x14626eec2b50f0d 0x258a262c515098a 0x1aac395496386f6) (w 0x9de13b858c8e57 0x7c063804b1601 0x171413f85cc803f 0xef46448e1c8097)) (q (w 0x2012063ccef0906 0x15ba13fc15702a6 0xe0c12985c591fe 0x25ec43e82ad10e2) (w 0x299423480330a36 0x345c527890711aa 0x25c43a81ab085e 0x1f0c0ac88570242))))) (q (q (q (q (w 0x293a47fcea1028a 0x23fc5258c898062 0x9fc75048ff812e 0x32244eb48ff91fe) (w 0x23fc04b8c85100a 0x23fc2878c4e9913 0x104a13fc09704fe 0x21d413f8c890862)) (q (w 0x25ac1b0427f812e 0x21e424e82ef0a12 0x243c436825310ae 0x109c402802f055a) (w 0x9fc4378ab31832 0x21040d28121180e 0x2d7a13fc097034e 0x201402e805b12a6))) (q (q (w 0x694603827f0062 0x1cf213fc097034e 0x1812287c90f02a2 0x9e239ec9bf0b82) (w 0x171a150c5c30542 0x17fc15082ad0b4e 0x113c23b8ab30e7a 0x35bc4674477812e)) (q (w 0x1e5c1a387f28e7b 0x53e0a78d3490db 0x154c7958ac91549 0x25ae1678d8491ff) (w 0x15c552c49d0fb1 0x313e3f98a2d0f2e 0x1eb2644cebf0155 0xdaa6b7c7cd035a)))) (q (q (q (w 0xf12537c36f14de 0x36b43e04de18362 0x21d44c04de9824a 0x154c3e689809bdf) (w 0x365c6f4885c9beb 0xb6401e80509b2f 0x14640f8192807b 0x29da29ac2db0a69)) (q (w 0x1a344b68d8f169a 0x31e240fc68f12ba 0x1d144b68a7714b2 0x2d361d58abe94b3) (w 0x389a651cca3108d 0x347c2c04de98596 0x35943f94d099a12 0xfd435586729acb))) (q (q (w 0x12d417f803b01d6 0x33c33e811b023a 0x13b40cb8b950d1e 0x5c33e811c85ff) (w 0x1df40cb82ff0d1e 0xbfe19e84ed01f2 0x20da25ac33d0f7d 0x37f624e891713ca)) (q (w 0x136a25ac4b50f29 0x30de4cf898b186e 0x1e543d581cb0f45 0x70e0e187ca9c0b) (w 0x381e4248a290fd1 0xade26182b707e1 0x130e0378a5110ad 0x1b1c49a88df0652))))))) (q (q (q (q (q (q (w 0x17d431b4a518d2a 0x1c843b08e098ae2 0x21ec4208a9914a2 0x383e2f480ab0f46) (w 0x383c2348bf910f9 0x1d842b88e750c6e 0x21ec2798a510e42 0x3e42b188d91532)) (q (w 0x2528c7a31082 0xca46c780190086 0x1b1c49a8193017e 0x18d43b086950d02) (w 0x250443e8619192e 0x200c435857108d2 0x3e42b188d909e6 0xca46c784c28003))) (q (q (w 0x3e434a86c7126a 0x1e0c09d87f8817f 0x21dc490842f1a2e 0x11a428d85af0002) (w 0x1d842b8856d0c6e 0x294443780bf0e42 0x210443d84f3051e 0x1e8c2b188d91532)) (q (w 0x2fe037877c8003 0x21f44a085f510ed 0x28ac31b86190b5e 0x130e23484f30ec2) (w 0x1dc2fac40b144d 0x47408d83290032 0x1a0436389350326 0x15b421e84c30d2a)))) (q (q (q (w 0x200c43588730ae2 0x3e42b188d909e6 0x24d414e832880ef 0x1dc39086950d8e) (w 0x1e8c07c80010156 0x654c884110f6 0xb8203bca4906bd 0x1e0a261c0e705aa)) (q (w 0x3b4a3fccee91a86 0x1682439c49d05e6 0x186463c48d98866 0x250679b89409493) (w 0x29460a28dbf160d 0x2c1e24e81390a11 0x1ec25fcc5e910ed 0x350e3f888971e76))) (q (q (w 0x1854308849d1915 0x22ec6b188909917 0x163e2c78589113e 0x1e1c3c888090f25) (w 0x1e3403a87ee9013 0x1fc457788b09123 0x1ecc0db87f295df 0x28e60148a389ac7)) (q (w 0x3a824ffc43313fd 0x1eda6dfc0d901aa 0x316c62b4e0f9db6 0x83c3664e179486) (w 0xfcc0378b0c8d9b 0x1f1c27687949c37 0x38d630b85c89c43 0x1b5c26b87731475))))) (q (q (q (q (w 0x17ec31f4e3794d2 0x2eac38f45fb877e 0x3052350c6a104c6 0x241c24b860f0b0a) (w 0x17b431a87570ee6 0x332c3e986190c72 0x18e428d8a01096a 0x30c238fc7cb0fa6)) (q (w 0x1f4c3e5871f1cf2 0x2d440b2883c8e3f 0x30542c2860f092e 0x12d431a483d9686) (w 0x7c2824ccb8c32 0x1274281891709a6 0x1f1c41e87c913b2 0x18f42e887b90f9a))) (q (q (w 0x267c4b387730ed2 0x17b466587570eb2 0x1f4c30c871f0c72 0x7c71087d2803f) (w 0x12d45578794803f 0x134e3b98757096b 0x1f34524883d0f91 0x134c3e386190c72)) (q (w 0x17b43e087bf0f8e 0x1d6673985c689a7 0x1efc30c8aa50f29 0x250c09d86a0907b) (w 0x1f1c269883d0f92 0x7c28d85e90f7a 0x4a200fc7d30e3e 0x17e438e44d38dc6)))) (q (q (q (w 0x3e43d946a18be6 0x1c761e48d5a8dc7 0x15a38fc4f311e9 0x1ec43dec6190b92) (w 0x23c23e3c5210e3e 0x21ea41ec51b174e 0x2f4422f48f59ac6 0x16de2db83f714fa)) (q (w 0x12045a78e1f07e2 0x25342bf883b0e9e 0x21e23a7c8bd0902 0x250e0f281e31e26) (w 0x2f4621784811545 0x2ac2269c26309a5 0x15402e8725140a 0x2e741b78bab03fe))) (q (q (w 0x98c35a8d8d1cde 0x3ce43d846b589a6 0xabc156821b10a2 0x1fc41318caf14de) (w 0x27cc428472590f2 0x1b5c3458193195f 0x1e3a665c8790786 0xabc15f8a570112)) (q (w 0x6c439283731996 0x1f4409088790fe2 0x358e0a886fa8e4b 0x31c4779872502aa) (w 0x24404586fa8e4b 0x2e0e2178b828117 0x116c5f2853516e5 0x94427c8c509c3f)))))) (q (q (q (q (q (w 0x176c5f98b73078e 0x2dc45e8be50b96 0x75c2ad8e1f17aa 0x2a245c181a317aa) (w 0x35c06981a902a2 0x35e53c82f902a2 0x156c27c84d51489 0x1bec52084ab190e)) (q (w 0x77c0ed836f02aa 0x323466b83d1079e 0xc54187831305ee 0x35e45e80d70722) (w 0x39d2128c1df0711 0x1b1445288cf12ae 0xd3c1938ea11c4e 0x29e444b8d2b01fa))) (q (q (w 0x214419683cb061e 0xd9c12888b105ce 0xd8c55087b10356 0x1afa189c8bd01ae) (w 0x348407e8c97067a 0x290444b88cf119a 0x94445882e710a2 0x1ec40ed81ab06ce)) (q (w 0x22f455081d70fa2 0xc4c1e780b705ee 0x20e472e80d706c6 0x94619e88cc81af) (w 0x6ac42887b10efa 0x1fc43c7807505ce 0x1ec2189c83901ae 0xf5419683638efa)))) (q (q (q (w 0x21442f488c7016e 0x1e3c189802500ea 0x35c3f882e71072 0xb4c03d40b785ee) (w 0x3a1405f8ce080f7 0xb641258d810f62 0x3754428832d16e6 0x3a84452407b80f6)) (q (w 0xc9c36286931dde 0x7843e8825101f2 0x37c05b87b100f6 0x214400480db05ee) (w 0x1ee06b87f105ce 0x3bbc05bcd3d1149 0x1a4c3c781e10fa2 0x1df4362806f00ea))) (q (q (w 0x214407c88bd064e 0x1fc41e882510356 0x214441c82e701ae 0x1ec17c830f17ae) (w 0x36e1fe86fa817f 0x233205fc0bf0f61 0x64c347895d17c2 0x11540d587b101f2)) (q (w 0x35c3f882e710a2 0xd9c090807b05f2 0xcf44d1407b817e 0xb205fc0f91a62) (w 0x2d543e840d788d2 0x2b14467424b838a 0xb4e2918531114a 0xe5c4c280b91525))))) (q (q (q (q (w 0x109217cc51b0e7a 0x2c140ed8087004e 0xc4e1ca8e2c804f 0x1c7c1e981e71161) (w 0x233c4668e6f067a 0xc4c74285d905ba 0x12142d780270fe2 0x21441ac82df1e7e)) (q (w 0x27aa013c8a50f62 0x233463b84ed01ee 0x1a3c4cc889706da 0x63c07c8eef1a0a) (w 0x9c45287b110a2 0x3de3e8807b015a 0x15d46438d6306d9 0x6746228506878f))) (q (q (w 0x2d1c1f9836d0242 0x225c4b38d2b01fa 0xf1c234856f0e2e 0x1fc40ef88b105a6) (w 0x22943d8885101ee 0x3de3e881ab00f6 0x39a2169cd8b1161 0xb4c0ef8d870da6)) (q (w 0xe5c73788cf0e7a 0x2b401380f706e6 0x225a07bc1ab1072 0x35844678e751a56) (w 0x1a2c38b8b5302ee 0x1fc44588075126a 0x6ac07b81d703ca 0x1e3c45287b110a2)))) (q (q (q (w 0x20e403d80ad004e 0xbd401d86b881ef 0x136c26e8221019e 0xca4193861f023a) (w 0x32ec34086c7133e 0x23343908717067a 0x225c69580fd0ada 0x22c43d8835310a2)) (q (w 0xe5c05c8d00878f 0x9c3c783c7119e 0x2b407b8b9b1072 0xe5405c8b88878f) (w 0x146c29082f9119e 0x2e6c45288b1078e 0x2ad217cc0ad01ee 0x29f41fb83c78b82))) (q (q (w 0xdf43a784559cb2 0x12ae240857f0b02 0x352207bc0ad01ee 0x3dc45882f90496) (w 0x2b43d8807b004e 0x3de125817a804f 0x22c407b853105a5 0x233c72a87d10f62)) (q (w 0xdb473783731396 0x3de056802700f6 0x3dc0bdc5b91b09 0x1ec1b68e6f05b6) (w 0x2cc405640f7815a 0x2b607b802718e2 0x225c2348d2b0ae1 0x2b4458802d0497)))))))) (q (q (q (q (q (q (q (w 0x6b40c9868b0e2e 0x56463887f101f2 0x39543e880f70242 0x1ec403d8851004e) (w 0x154c05c864c804f 0x4e46ed87f080f7 0x10dc23940ad8242 0x28c377804f0076)) (q (w 0x323c1028abb0142 0xdfc110821d052a 0xca417682e906aa 0x233419e80bf1b96) (w 0x1a442f4895d0ce2 0x3e403a868d0d1e 0x1fc43e88e691b5a 0x6ac0ef81e50f62))) (q (q (w 0x214445d88871032 0xee3c78563114a 0xdf41c18e7b0e9d 0x2fa44a6857f119e) (w 0x25b42f488c70902 0x4e43e88e690d1a 0x2232027c7f1114a 0x1ec444b80a185fe)) (q (w 0x253427088cd004a 0x1d442885e9118e 0x4e4027816b0fe2 0xec3c788a50fe2) (w 0x298c3a784f0809f 0x231c240894d1882 0x2194027803b0bd2 0xdf201dc839004e)))) (q (q (q (w 0xc742f488c705be 0x20e401d81e71c3a 0x1ec419e87c68077 0x16bc2ec88cd119e) (w 0x231c16f83591e7e 0x13e01288510bd2 0x311c23e8db714a9 0x176405cc5990c06)) (q (w 0x20e42f488c70d76 0x1cac2da40f7804e 0x1c7c110840507ea 0xcf41a48bff0652) (w 0x1b1c34084e701fa 0x32b438b899f0e42 0x1e3c46687b10a42 0x3dc46785e9009e))) (q (q (w 0x22c445288511072 0xee44b80250076 0x345c47085a518dd 0x10bc2408b31156a) (w 0x24145ad8ad0809f 0x22c401285a5119a 0x81602c8b1c81ef 0x17a4463804f01ee)) (q (w 0x1d40cb868b0e2e 0x20e445e818f01f2 0xec012802710a2 0x2cfc458404f8136) (w 0x54c2768dbf1512 0x293c07e80930df6 0x16944668897146e 0x214445e842f040a))))) (q (q (q (q (w 0xb4e01d8025004e 0x1fc2176c09f0239 0x3002027c04f05a6 0x22f40c981970242) (w 0x169456842f9804a 0x1c5c10280f70906 0x1fc407c82f90d16 0x22f4027878f05a6)) (q (w 0x9e01d802710a2 0xee44b84e71199 0x225a013c0270f61 0x1bf41f084050192) (w 0xacc1858659046e 0x2ec431a86370562 0x1b7c4cf88e7078a 0x206439087170e36))) (q (q (w 0x13fc0e888391176 0x13cc0138879068e 0xb466e404f8ad2 0x15b428d80c9885e) (w 0x7442428e13009e 0x231c279802710f2 0x13e46687b10ad2 0x3aa07bc4f31199)) (q (w 0x187408e811f017a 0x19dc57182370822 0x1a641a3871f0c6a 0x39c46788cd1652) (w 0x22ec40c82af0562 0x1b7c2f688a51072 0x1c643b487210d02 0x7442b6871b11ce)))) (q (q (q (w 0x233211bc02710f2 0x8dc1e282b1868e 0x7442b687210dbe 0xb5a11bc02710f2) (w 0x146c29088cf174e 0x121445288bd046e 0x1ec407b88391cba 0xac443c404f809e)) (q (w 0x2e444e340f7804e 0x233431a8637097a 0x1b7447389570ada 0xec07b8a0d0db6) (w 0x22ec443846b08de 0x9c43c87b103a2 0x8de41c804f0f1e 0x7441a384f31e11))) (q (q (w 0x8dc169c8cd0567 0x9c43c87b11072 0x188a11bc04f0f1e 0x19e43a880eb0976) (w 0x2f431a86e90dce 0x47408f88cd097e 0x11ac237803b0ada 0xe410188bb110e)) (q (w 0x255c36d867d11ce 0x7443c78a0d0dba 0x1ec402782370686 0xb4c01388791072) (w 0x21e441c804f0f1e 0x225a027c7b1004e 0x2ff205ec7b109da 0x47e2d6885107e6)))))) (q (q (q (q (q (w 0x47c2de85a508bd 0x2dac36b899f112e 0x16bc6c2823f0902 0x283436d88e70c6e) (w 0x9c43c87b1039a 0x22c446680bd1072 0x17746c282e1009e 0x2f431b8b6b0b5e)) (q (w 0x283436d88e7119a 0x1ec43c781cd1072 0x22c4240802710f2 0x39743d880f7009e) (w 0xd044a640bd9072 0x7741de8b0503ee 0x114c42840f78926 0x25342bf883b00de))) (q (q (w 0x3dc3f888790926 0x2444422411f917a 0x1a2c3d888a51dde 0x105c6c241f78fe2) (w 0x345c5688a9d0152 0x22f407b849303ee 0x13c45881e30fa2 0x4946a141f7817a)) (q (w 0x1f440fb80c9114a 0x3dc3f8811f03c6 0xf1436b868b00fa 0x21e43d88025117a) (w 0x22c405e8493004e 0x1cfc46640f7809e 0x1b640fb87690192 0x1f44571838b0dae)))) (q (q (q (w 0x9c43c802503c6 0x181c2e780e7119e 0x1f424980f7055e 0x47e05e804f1162) (w 0x47c0fbc4f11299 0x13c45880bd0926 0x20e472e80f7055e 0x9c43c87b10562)) (q (w 0x130c5d98c0e804f 0x2b0456389f0809f 0xa8455940bd86e6 0xc401782ad089e) (w 0x35405e86fb19e6 0x2147008879034e 0x2f61b98027152e 0x319c172822d1c05))) (q (q (w 0x33cc01788511966 0x22ec40c80110122 0xafc1dd8027051e 0x3de07a878f118e) (w 0x9c07b8c070df5 0x68c09f808a81ef 0xddc1ba80f7034e 0x94013886513e2)) (q (w 0x22c67486fa81ef 0x47e0138c5702a2 0x16fc2e082791545 0x1bec127802f055a) (w 0x9c60380270116 0xf4c504864b1b3e 0x47c07b887907a2 0x1ec405e8373004e))))) (q (q (q (q (w 0x2d7c71889c8817b 0x274205ec027017a 0x2d7c2d38655149a 0x24142fb40f7804e) (w 0x76445888cd1432 0x2f401288c713e2 0x80e11486fa823f 0xab408f8c5702a2)) (q (w 0x3de07b8373004e 0x23341a384f30bed 0x944f881d91162 0x315c0ce80f6823f) (w 0xdcc013811f04c6 0x3de05e87b1118e 0x113a08fc097004d 0xfcc30b8a4f02ce))) (q (q (w 0x233420c833d11ee 0x47c44b80fd1a56 0x21443c788b108e2 0x21e40ed81d703be) (w 0x9c3d880bd01ee 0x2f601288c706e6 0x3de00983570195 0x2eac505849b08cd)) (q (w 0x25434183fd0452 0x219446f88a4823f 0x125c0908c571d42 0x9c0848c911676) (w 0x10c18480f682cf 0x2cec08d811d064e 0x1a5434086c71126 0x21440848025110e)))) (q (q (q (w 0x5c35140f78fe2 0x188c08e83290e9a 0xc2c259867d12ba 0x18dc31a868f0b66) (w 0x1d840b38c9109ba 0x13b419e80f70e0e 0x941b98027051e 0x1ec43f888510212)) (q (w 0x231c31c88cd112e 0x18246714017817a 0x2f61318ce717e6 0x168207bcc63004d) (w 0x17402a890f0b52 0xf0c43c4237949a 0xbc014890e84f3 0x318406a8a428563))) (q (q (w 0xac601382b10df6 0x9c158823701ee 0x8de19e832881ef 0x1bea158c11f004d) (w 0x9c158810d16be 0x4340178110821b 0x4461318026821b 0x1bc52182e706c5)) (q (w 0x4460888027055a 0x642158c5a71931 0x15ba169ce8312de 0x1a4c51142d78a62) (w 0x94c1af88510da2 0x48c1c180270552 0x219446787d10fe2 0x1a2c6578af285f3))))))) (q (q (w 0xabc1c183c30dae 0x22c419081648613 0x1cf429889071a2e 0x1a341738d390a36) (w 0x21444f98af31212 0x21e465283cb0792 0x9c45e82f90612 0x1fc409188cf0356)) (q (w 0x337217cc8650fa2 0x1cf42178095011e 0xf245b98d390a36 0x21e416382c10796) (w 0x6ac01382af0786 0xc2646787d10706 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,864754356883816479),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(11,139104327974973),(15,702630269064978460),(17,72845455328593169156931729),(18,933921),(19,1425522),(22,14698545287),(29,7651205209),(30,4300385880692834866341770484220049),(31,6457139636504540332166),(34,1523798),(37,124258371403944),(38,284755831075894770665110487071),(39,9335137983169325023376),(40,27808651527870649867649046),(43,86),(44,125359493963915),(47,11745353782),(48,703177750375228977241928114187),(51,102816082632846),(52,941338093692231818),(59,37783211921946417352228890),(60,163421989087055435124835434502),(61,626465669077045725740605350002),(62,16174424203),(64,842269348726972551),(69,788217355763310706),(80,14433678018910560008568842642496652789860884684814),(83,4624926718781908451817054773846159),(85,1425454),(86,68009198436109168320929819),(88,704545),(91,1026905386966204506),(92,1139543212715434177),(93,1777718),(94,76472896888244706743804062),(95,36572035410387666330664985),(97,58654213782778251633642296189116481565),(99,623990696873566398271783665809),(100,990912328504524914),(101,282270278373146871828672757766),(102,2028471242300489109506482273075206),(107,14697947217),(109,109411205988466),(114,123324084749819053097779250),(115,139104395854000),(118,7121258451406152687760),(121,66498742218955219549765772),(123,12550594674),(130,1085491220019675281),(134,10134634610),(135,1294487),(136,463039750796356845773101727775),(137,125359158403214),(138,62678135939095),(139,1085488468623065142),(143,1433735),(148,1135039062660710570),(157,120960977551507),(158,284361177655804617240852458975203837999482091549876258),(167,8412728727936787808413),(177,981886983952629915),(178,125359426797777),(179,6937292242975062298408178883493919),(180,981886983952621703),(189,132506252083369),(192,1026944424595423389),(193,284755528844466903999347687453),(194,10588822942266880737311),(195,66498041368793302982434970),(196,3652752582862803386374),(200,10551803340134145040398),(205,123709823385654),(207,1139543210433405103),(215,864778000343892001),(217,86871888371745),(225,8264843959344669401113),(227,139104395665589),(233,123154966519841),(247,80273610948643),(249,30225064158939170161885194),(251,1085491219214500000),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(257,788221753809780850),(258,1026944974552776878),(259,92918531571846),(260,95117554827398),(261,99515601338502),(268,2900067),(273,1324083581899038726),(274,1324087979945549830),(277,95668787273862),(279,11843327642267988451354),(283,11437526291493953937430),(286,124523196595302106745061384),(293,12987516749114671636512),(295,13355901074),(296,62675988439065),(298,1085491220019650705),(299,13909362977973501091862),(300,1342097980676988938),(304,554634920996343333100349292573),(308,837765199746654346),(311,11585046203638290464813),(315,33853944681724795848818722),(316,11806780960978757877792),(318,123158188507169),(319,864787346461286464),(321,515044717463179285298995609736),(322,68915745429563624255717533),(323,9334921798841533825192),(325,26599578080260235488075790),(329,86742825904327641916506138),(336,63173864344768345200222350),(344,132502896615591),(345,36573585072016539659739153),(347,125359024185548),(348,1080969473349263407),(349,7870367244415686452791706793541649),(350,117269494288329120636485649),(353,42041297796418856933272514776873041942),(361,37781108803955435071840270),(362,139104395853993),(363,12987070831176628568093),(366,16174620817),(374,5679292590952196048860084468629521),(377,859166961513258265664530341919),(378,11289920815357093109778),(380,76169189549683469855080562),(382,1013397337870123150),(383,20106338181686479762271913085130383374),(386,35737752051729),(388,69292500275337189117550443926741540890),(393,1085473625619013777),(398,123709823656081),(399,139104395993293),(401,299616552599018869327990562838),(413,37783211944481459865616416),(415,52178486817342868605389232924977979442),(418,11806461178465904492561),(421,2028399433919380983149711151349784),(422,1573049),(424,1515693),(428,132506721984657),(436,7121285483450149871763),(446,132505983983792),(450,123617277192009961460531234),(452,846779545021571226),(457,842269348257284234),(468,1139516820207952017),(473,1135012671898730652),(474,1139531664621772981),(478,123708615418001),(483,1085497817425297579),(495,8412584595705812050080),(497,14794739153262386675778),(508,132504641331335),(515,9335137994166656237728),(518,1026941124987019421),(521,1026941125120966798),(525,1013412731167154326),(527,1085473624679514269),(530,869295894964723857),(532,181424519471114),(538,120960977182859),(541,1414224301640867890),(543,188022327369750),(547,13758939278),(549,15906595021),(550,1085495068377850032),(553,2398324453952106733582),(554,1085491219214459040),(555,1139543209292456105),(556,1044959372324159665),(558,1044959370914685094),(566,1855604549021794336),(571,132504440135839),(572,11677868086),(579,299616551934913580619228512281),(580,1026944424327389329),(581,14698102867),(582,134702725243050),(584,132504641462417),(592,9335115467920034455733),(593,130305416847502),(594,113652309244507547402698829),(596,29319845736435871566266394),(597,132506251952242),(599,12986944724889504055321),(602,113644782990942621395509276),(604,517249969341432039186687935647780430217282),(610,120410080493714),(611,68727329415222),(612,65893947393870761792094364),(614,16913440985),(617,1135039062660833455),(631,11437526291494759424041),(635,132502896615563),(636,1835225),(638,9731227681),(647,60150959396328725181218954),(648,57123921881760154756759566),(649,9335065931622668263578),(651,139102919286941),(659,515043205641529215043431448602),(662,20771215915288153484462613428554760226),(663,13557440685),(665,284755528844462396549617623062),(666,132505111371945),(667,16443449544),(673,1026942225773822109),(685,1135030266232520860),(686,12987016787981636993041),(688,76170591763467142023053466),(691,309521584070535900715876286496),(693,2332717292596215012942302222221337),(697,869297543829495962),(700,12765583798203610259485),(707,19647258430245742634549270),(710,33853944681719847509622818),(711,24832065637),(718,1062977618721456295),(720,111063963394187),(721,869290946021433483),(728,34760233285634986286137366),(731,132505111437478),(733,131957033337000),(738,240188175866964210011030683674),(740,36574286124867380379582496),(747,1639371844329504812),(751,19647221500734295620403217),(752,16980074669),(755,1135039063399170220),(757,27381334062),(762,136128400686889749762659555718424179056646),(763,36574175444400737622622240),(765,7708107968795989421022639869624376),(766,86744892187379471762055193),(772,626459019985033346628990541982),(773,188022595977283),(781,13872496542212319518776),(784,13959946379),(786,3186787),(788,16913440980),(789,16913440948),(790,1139534415481241780),(800,34760011924706101771714630),(802,9335156015711991300304),(803,3689794699695275442210),(804,139104060121269),(809,14351864145614343323654),(810,1237131),(811,14499438098204019736582),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,132506990485649),(818,76473450484243692306800785),(819,1932097572630560800),(820,3547451),(821,1860050425496748082),(822,14499591230488700059682),(823,837768498281513018),(824,3481873),(826,3252501),(830,3449113),(831,3514649),(832,3547417),(833,11812593799),(834,3416349),(835,3514653),(836,4612122915974116933661),(837,3383583),(841,3514655),(842,3547423),(843,14647165183078376472610),(845,26576027694),(846,27112898606),(847,3187043),(848,37783101264017565484982304),(852,3350823),(853,3187015),(854,19647221500728248306376718),(856,3350827),(857,3383599),(858,9298239983175605805170),(859,3186995),(861,1139543212044009646),(862,98967590600758),(865,96217066496030),(867,3547447),(868,788217906391654539),(869,3383611),(870,1080969475833340048),(874,80273610948675),(879,3547457),(880,3252579),(881,65974388908055),(882,1974477),(883,14942313105852063088706),(884,15052993570294320398402),(885,123709823385745),(886,215509111463942),(889,856689871660317657048476237834),(891,711649014735487006),(892,2804242894467625213962),(893,80273610948722),(895,1139536065151533256),(897,284755528881373903497283764246),(898,3514711),(900,2842945),(901,1292583126337929242),(903,3514715),(905,123705796730934),(906,1080944184179867760),(910,68915893012529460500824225),(913,80273610948728),(914,562082813174774645727895109745),(918,8892375602898180325519),(921,2398328957001978265617),(922,33853944717761840547381292),(924,26296350451642499535708185),(925,124829265238709666251997271),(926,1135026963334709341),(928,11585118278274758623261),(929,103371201069098900751310918),(930,3416435),(931,3449203),(937,85766269509660),(938,1026919683100868776),(940,1135039062660849834),(941,9530122311),(942,11806208973589243494429),(945,103371201222221288081719318),(946,10134634639),(948,3416445),(949,1950094376806252576),(953,3383667),(957,27808651527870649867649038),(958,16926990841650492131713038),(973,80273610948632),(979,105565598990393),(989,2332704912893443004169322554933273),(990,37783396492990289057087520),(1004,4464634531228745654297),(1005,8265010643666361106462),(1019,27808651491857247890653210),(1020,105562780213279),(1022,80273610948662),(1024,123709756399761),(1026,864771402066083904),(1027,37783396492986989851140125),(1028,916151799441246122774821748752),(1029,98967590600790),(1031,981864992377716826),(1033,1008886590141939808),(1035,1950089428668399638),(1037,86441553801710807428620317),(1039,710635919714376543991970873366),(1041,1135006073687965820),(1043,1067478470241108110),(1044,37783211944479808718872593),(1046,34457632877825556996153370),(1049,284753715345052483775252078606),(1050,106113543618705),(1051,12765561280206010277917),(1053,1026942225639669902),(1054,8892312527760626819165),(1069,1008908579233275962),(1078,86865781137438),(1081,299616249518986732075724759071),(1094,47756776128791258840956954),(1096,8855148803294063091727),(1097,1288116362497679374),(1101,8855419042361449373723),(1122,1135006073687965813),(1129,125359158403281),(1130,13557637262),(1131,2629919),(1132,13288988811),(1133,11437373169657520209951),(1134,131956428636249),(1135,10551947470165694996502),(1137,13758505102),(1138,1292568830941724704),(1139,3449209),(1140,3088705),(1141,102815008768139),(1142,1044959371854135431),(1143,8264979067335235330075),(1144,1135026960918650973),(1145,1544752266454679566),(1146,105563720450081),(1147,36574286124865180886564896),(1148,2892063),(1149,3088695),(1150,120407194779787),(1151,626471714997582534824546246801),(1152,8855148803293056737310),(1153,36574286084320138245832736),(1155,14765744338),(1156,37781108803955435071840278),(1157,16107552822),(1158,125358554357905),(1159,102816082608270),(1161,8855419025868775497821),(1162,720663362090983566),(1163,12618090910408166268950),(1164,6973711486325084610614),(1165,86441553801713007995387935),(1166,132502896591017),(1167,12654984380961251581974),(1168,12987016787981636935697),(1169,851283145185796150),(1170,10551947470165694996494),(1171,1008911880251637793),(1172,284752808613717738307371589654),(1173,123708346867854),(1174,8412728726285641293969),(1175,11437526296992653131814),(1176,11806479192865622130736),(1177,1139535512979595432),(1178,10551974489564368805902),(1179,2629947),(1180,96718529974000387191210001),(1181,36574249186331140179812377),(1182,16926990841650492131688462),(1183,8154325639884241059904),(1184,9335137996365880688828),(1185,8301759999028618993713),(1186,8412728728488691105946),(1187,19647258394216945615552526),(1188,851266649557827642),(1189,309521584070576447957808676896),(1190,132506252411040),(1191,96218006151322),(1192,80273610948694),(1193,111064030462119),(1194,13688047119174080364604),(1195,3514721),(1196,2892097),(1197,1085491219751575712),(1198,3449143),(1199,10588683330128273858582),(1200,1292586425543950368),(1201,37782916774043986778521632),(1202,309521584070549411513952895005),(1203,3383643),(1204,8855306452925152493712),(1205,1085495068646187183),(1206,3416379),(1207,2580767),(1208,1080970025320456246),(1209,8265136760946588352608),(1210,1134987379708313724),(1211,5973401654),(1212,16617053857906804222971016431100248073),(1213,1026944424931451089),(1214,1139536065151606993),(1215,1139536065151565984),(1216,1139536065151606984),(1217,9298240007366338158752),(1219,29319845722916825407553568),(1220,720663361620754478),(1221,3383607),(1222,27808651550416138681237526),(1223,215421213946507966182341214239),(1224,1445686270402805782),(1225,2810167),(1226,16926990787607296603275286),(1227,16980418780),(1228,3449175),(1229,1292580927314640918),(1230,26599578080260235488083990),(1231,3383639),(1232,3088727),(1234,1292563332980850710),(1235,981847394889228315),(1236,8855446083206707806350),(1237,554663030919600013016721448992),(1238,1139536064883155144),(1239,53332287348790),(1240,62676525326391),(1241,15033114678),(1242,62678001704983),(1243,123158187999289),(1244,1139540460647653546),(1245,87971601817739),(1246,102815075917963),(1247,96768768688287),(1248,14315123807345938333762),(1249,16980418748),(1250,138554572242991),(1251,1621353595046060072),(1254,986391133402873998),(1255,102816149790886),(1256,788217356300238987),(1257,842269348257251467),(1258,1000285777286429109445917474850),(1259,96217939001494),(1260,13651113095329869389874),(1261,33853612676368513775452206),(1262,102816082509885),(1263,986376289995899027),(1264,5866762749257175728218),(1265,3416411),(1266,2842967),(1267,1544785255830536218),(1268,1139543209829310624),(1270,106390084339080283384422432),(1271,1134992872366907451),(1272,837755300248821821),(1273,62675854024727),(1274,19647110820264355939139598),(1275,8265123215508995563547),(1276,113643491624268673533354039),(1277,95668787273871),(1278,309514329630174497402702397472),(1279,15839125643),(1280,1135030266030686301),(1281,13557538989),(1282,623994324093787655415600046222),(1283,1080987070167130256),(1285,13959807111),(1286,11806208971939372072977),(1287,287236849089221411937397956634),(1288,3039553),(1289,37783211994006760236449824),(1290,37783211921949166198521888),(1291,309520072027714081350872203293),(1292,532537),(1293,3039543),(1294,15168037003),(1295,869298093920854161),(1296,102816753819802),(1298,76169411027718040785748122),(1299,16617236399593237087901235419493253126),(1300,26296202859679909463449626),(1301,13872496542762679066649),(1302,1134993975368638494),(1303,1139543212178497745),(1304,14698487950),(1305,123151745228855),(1306,1013430875927601309),(1307,14698143883),(1308,13959880839),(1309,13651153631026661179442),(1310,9335079428127496331421),(1311,4362543159),(1313,102816284008602),(1314,132506453704913),(1315,96218677321867),(1316,916113412467674390415538610231),(1317,87971601760391),(1318,15167873163),(1319,14698463374),(1320,986376289995956359),(1321,139104396001450),(1322,1139540462124204220),(1323,102816149790862),(1324,8458391268877788209022059355234330),(1325,139104597450972),(1326,10552325818719385870350),(1327,864777997994369054),(1328,13651108582383788974135),(1330,9335079442422691348680),(1331,139104060145849),(1332,309519768837001462063827255318),(1333,309519770017737215563647942678),(1334,139104060407989),(1335,65893393987035604224016527),(1336,103915594293390),(1337,96218677321870),(1338,788221204657979531),(1339,11585073225236054728730),(1340,14161445043),(1341,1139531116543705242),(1342,132506990543049),(1343,16106512408),(1344,134706013634740),(1345,47755779860475746933997582),(1346,15200959386078618779680),(1347,1693488158186602552),(1348,1013416029702013078),(1349,1026944424797208736),(1350,132506252443864),(1351,67706967170390784734363792),(1352,124255954870343),(1353,1139544860908855483),(1354,1080959577744744497),(1355,869298093920878737),(1356,1572921),(1357,91819892490375),(1358,1026944424931451080),(1359,7084252354570109820987),(1360,8412584595705744941216),(1361,114362766712991),(1362,36574286205931623916429337),(1363,139104395534385),(1364,132506990682288),(1365,96768768655505),(1366,13872496542762007986201),(1367,113643639274792352479641625),(1368,96218408665227),(1369,111063963394207),(1370,132506252296390),(1371,106115020226720),(1372,8855306453474438545552),(1374,837722860897443871),(1375,106115490021536),(1377,123709555318944),(1380,123709823721632),(1381,139104059367485),(1382,139104060383445),(1383,1294359),(1384,14698545350),(1385,1139544861244612796),(1386,648548036309671951),(1387,783705503623798799),(1388,53329938096157),(1389,29319808829440772280672285),(1390,10551929440923711389721),(1391,3925402122354525820595195740100050861515071515),(1392,120408536989843),(1394,16443408563),(1395,986391685037965471),(1396,1026919682631098536),(1397,132505110650929),(1398,1589833896957722674),(1399,554644894375979150562807726102),(1400,29319698112917294823981070),(1401,10551803340134145040406),(1402,86871888756769),(1403,12765709902292852490266),(1404,564566551271195428713596698780),(1405,35737752051741),(1406,29319845736440270149648410),(1407,12550758446),(1408,2804242887868810346502),(1409,15168397517),(1410,114362498146449),(1411,104576326557677776622018591),(1412,131953878057007),(1413,1544765462205054998),(1414,26297162157928485549760526),(1415,16926990841650492131721238),(1416,8892357563211104788655),(1417,26599578134303431016497166),(1418,26599578080272879938953242),(1419,106393736979051710060412953),(1420,53332287078425),(1421,1139516820946149533),(1422,1017933924792647818),(1423,139104395796656),(1424,7626953570371634206016490371997718),(1425,1139541007517220880),(1426,123615100291544634567647238),(1427,87421510402081),(1428,114859759342597481028821024),(1429,13960323270),(1430,4612172457219889520669),(1431,846816878641549360890871201808),(1432,132506252435591),(1433,1544764912113598486),(1434,117269494144196338226946082),(1435,123709823778905),(1436,9298167939323516395550),(1437,10551929453568162258970),(1438,1008901984511967265),(1439,542278793642921171429886263318),(1440,37781330205425513064038426),(1441,15101288653),(1442,15384998938672229736479),(1444,1013428677173059743),(1445,1026944424931295389),(1446,1139516820677722269),(1447,123709354016928),(1448,123709756711122),(1451,12618469225971206258775),(1452,1139541012886437984),(1453,1585381974309797920),(1454,869298643206905910),(1455,96218408804491),(1456,129757540212911),(1457,909836537881247886),(1458,11806780967026004770848),(1459,123708816728209),(1460,8043645193034236928064),(1461,596758433233301074223644999712),(1462,8412728726288929980573),(1463,981886983818403975),(1464,39881261723601134788936035002602487830),(1465,98967590600818),(1466,1139540462862344379),(1467,106114684551229),(1468,648567277763158031),(1469,299616249518986732073845473305),(1470,2535585955985303265378411156332566),(1471,96768768688297),(1472,10551929440373620023313),(1474,8412728724089436627089),(1475,284744042757759830836367278102),(1477,309521584070549411513952870417),(1478,11843354684208932642848),(1479,1135039062661095628),(1481,12618009843415447429145),(1482,36573216146123571549315086),(1483,792729753094414482),(1484,102816485294234),(1486,103366643761299),(1487,849303339624973870246088081440),(1488,10552235715936553009183),(1489,106390084357094681826557981),(1490,12765709898993713274909),(1491,139104395952309),(1492,240186664156269352916145717279),(1493,11745443975),(1494,1139536064882999453),(1495,79169199742992),(1498,544755278406032920444406988938),(1499,1085473625686147217),(1500,1139543212178481356),(1501,1666526483470770226),(1502,132506990485703),(1503,11806564761258609205280),(1504,128104917229738),(1505,986394433816969373),(1506,8892339555959554949153),(1507,1819479540909793286),(1508,5756041752418271895585),(1509,1085473625417687185),(1510,284755528844466903997535723542),(1511,114362497581110),(1512,1085491219952689311),(1513,8154447280511064170674),(1515,12685041810),(1516,39881383675577487804277906364797550614),(1517,102815746965650),(1518,29319845686869884500394006),(1519,139104395927753),(1521,120960977633482),(1522,106115422855322),(1523,37782916796570231252451357),(1524,139104395993248),(1525,9298140877039728304144),(1526,11806479192865622130720),(1527,11806479192865622065184),(1528,139100771688618),(1529,103366643843242),(1530,1139543211641249949),(1531,139102986281117),(1532,131954280759343),(1533,29319808829438023770046493),(1534,12617969311017995788313),(1536,125359023669263),(1537,1008893188419747873),(1538,981851245260775511),(1539,96218006151315),(1540,86441553675610017862246425),(1541,1932097572362125344),(1542,8412701700842472407194),(1543,139104395690157),(1544,87421711761553),(1545,8855419025868774957083),(1546,138554573078747),(1547,87971601793169),(1548,108862389870731),(1549,132504708784326),(1550,777520038599202472565867233302),(1551,921139219441970303187357958226),(1552,16443465941),(1553,8412701696994047139994),(1554,12619041168280206852168),(1555,96768768483463),(1556,114362498277521),(1557,16175112417),(1558,1540347076943732806),(1559,13960298697),(1560,37783396492999085485949016),(1561,1008927827197239452),(1562,206716307021912),(1563,1022573837773095336522956595222),(1564,123158187483167),(1565,10551929453568162258958),(1566,113948932862178003679641687),(1567,253975),(1569,869298093987979421),(1570,13288718411),(1571,132506990420137),(1572,2332717292596215017449750878502944),(1573,14020088508101262188604),(1574,12987052816778589241376),(1575,9297870645118764507166),(1577,1085463728873414798),(1578,8265136746105329164432),(1579,103366643802266),(1580,19647258443765338347929626),(1581,9298023808193931870364),(1582,9298023808193931911324),(1583,19647110851798349893599254),(1584,98416425255046),(1585,102816082509963),(1586,788210208669253766),(1587,19647073926779507122053142),(1588,11806208973588706598929),(1589,132504641462431),(1590,119852807479319),(1592,986391133134307442),(1593,76473561110659443088392348),(1594,544759813427198308464242081834),(1595,981871590655615111),(1596,111829918476942290041921591),(1597,810742502202146832),(1598,11437499272096421175334),(1599,37783211921949165929889821),(1600,9298239938639344410715),(1601,1080926589241925649),(1602,986404327542382734),(1603,13959946375),(1604,68312352435422230622732334),(1605,916151799441142539984130727986),(1607,16616688715103144019930474951534026758),(1608,12617969311018801094687),(1609,1139534415481356435),(1610,806240551976616082),(1612,132506319184045),(1613,26296202859679909463449614),(1614,623989789920938291659305222299),(1615,711622073411887134),(1616,797233348962942992),(1617,981886976972283931),(1618,8412584591307564245134),(1619,8412526042313250930856),(1620,284755528881373903497283764250),(1621,9334903784443024310386),(1622,12987052816778924843040),(1623,7650664471),(1624,810742502202261534),(1626,139104060145844),(1627,864790096045736000),(1628,6936818032266620067982),(1629,36574286124867380446691360),(1630,986399381686542483),(1631,102816753819818),(1632,101716571013289),(1633,842269349196808334),(1634,1135026963334570077),(1635,8264857502583775559738),(1636,1139531664957333621),(1637,58032645469393374232698906),(1638,85768417255452),(1639,119853277724761),(1640,8265123232005697019962),(1641,139104396050608),(1642,8301958174457740894356),(1643,986391685037899935),(1644,1013430876934512797),(1645,1134986279055695888),(1647,648548035370131481),(1649,869297544567840928),(1650,564558995484809328130700501135),(1651,124258371461295),(1653,9002857885867424759829),(1654,8892357570358467223712),(1655,9298172442926029996188),(1656,139104395632733),(1657,96768768532615),(1658,8892141388779454971934),(1659,8264843959346414444571),(1660,869290946961080462),(1661,1139516821147680944),(1662,86867928686625),(1663,10552249258075476385818),(1664,139104597450940),(1665,139104597450813),(1667,810742502202245148),(1668,1080992018774425760),(1669,869293696008462448),(1670,139104395731113),(1671,131951998918686),(1672,1139541008456212510),(1673,752189109372567687),(1674,131953073569822),(1675,14698545294),(1676,8302021230351088861214),(1677,123708615549073),(1678,102260554784826),(1679,131957033410728),(1680,15033114711),(1681,105559089668160),(1682,986380138286637190),(1683,1835097),(1684,916141521358084541188770512926),(1685,123152953450583),(1686,111829881506892948957519927),(1687,128104850071694),(1689,869293696008462390),(1690,8412728727934975844506),(1691,86865042743313),(1693,9335156008563756302517),(1694,125359023669390),(1695,16175112368),(1696,7084252339176946802713),(1698,106394770266938567907999776),(1699,114360954577031),(1700,86871083065377),(1701,103366643884202),(1702,98967590600824),(1703,103371422700243763445039126),(1704,12618581872587074895894),(1705,869283249439785056),(1706,1008893188418838559),(1707,103366643810479),(1708,96768768712870),(1709,68915893012529460567990440),(1710,102258943934521),(1711,9335115474518849102011),(1712,1139543211641413819),(1713,6899798441129537486962),(1714,86867391995934),(1715,309521584070549423607439925273),(1716,124806650757288),(1717,1026919682631073959),(1718,1135039055613829232),(1719,125904550633503),(1720,729142),(1721,13557424263),(1722,990912328102273181),(1723,12987016787981905428497),(1724,103367622207080622914215958),(1725,1396207703839670327),(1726,986394431937814670),(1727,842270998598623371),(1729,124826055505240290765250582),(1730,132506722246832),(1732,106114617524393),(1734,106115422871721),(1735,11437499272096421175318),(1736,98967590600728),(1737,846779546028318867),(1738,1008911880251736097),(1739,8043618172539943247899),(1740,3039519),(1741,1008911880251441185),(1742,1139544861982597307),(1744,1085495066498539680),(1745,3691241495),(1746,1008905284121591904),(1747,1008892088102420513),(1748,85771571437601),(1749,544755279439118145865691332752),(1751,102265185058839),(1752,123155906691105),(1753,105563719933982),(1754,66528104357943),(1755,1139535513248047272),(1756,11437373169657520111647),(1757,131954281152569),(1758,869298093987979409),(1759,14698078355),(1760,123158188392481),(1761,26296534901072137126412313),(1762,2398346975798534291481),(1763,94911671369464737698267180),(1764,96718677800160054364004384),(1766,8043483056850581823504),(1767,10551974491763392094230),(1768,1080963428250927248),(1769,1085463728873529489),(1771,15369453742),(1772,1135009371148263485),(1773,1013416029702013070),(1774,8043428983966091583535),(1775,122408351372412926619615298),(1776,11806208971939439173661),(1777,309521584070549423609117614102),(1778,1135030259722166361),(1779,1324083581899038743),(1780,139104395583657),(1781,123617129618052973334986786),(1782,102815008792721),(1783,9335065932722649694272),(1784,12766061180315008196639),(1785,1013413282802032797),(1786,1139534415615557660),(1787,981886981401468955),(1788,102261091672122),(1789,1134992876058189917),(1790,284754017687192385712879280150),(1791,13959831687),(1792,788217906391629969),(1794,1008911880116510744),(1795,554644893711891847116704972826),(1796,931037299479353080019339903008),(1797,96768768688267),(1798,14765744275),(1799,711654507393851420),(1800,6641602578040792817697),(1802,106115422740637),(1803,76169411027715291604025498),(1804,1085497267669303441),(1805,60149335686491133622616095),(1806,123709554950289),(1809,132505849667754),(1810,8412728726285708402833),(1811,139104395591849),(1812,9298140877039728304161),(1813,1080949679992872993),(1815,2332702436106670014641409597054993),(1817,96217939009675),(1818,74051171000361621890990112),(1819,3579439765654531617179110517549393493321203744),(1820,1396207697397170198),(1821,1026944424864317652),(1823,12765583798204147130397),(1824,284753715345052498618726211606),(1825,708167595791243854139286085654),(1826,1085481872761684135),(1827,16107110447),(1828,15827824379233628250134),(1829,1017924576259162246),(1830,131948912320601),(1831,1080949678985830433),(1832,837748702038147105),(1833,131956428505135),(1834,986394433817034909),(1836,123709018407072),(1837,12482977850),(1839,132506252279968),(1841,981863889644036127),(1842,981871589849776161),(1843,1414224295265525810),(1845,1080950782457413665),(1846,869298644482064504),(1847,869298644482064498),(1848,22951780374),(1850,12987070831177367224352),(1854,869295894897729693),(1855,1425521),(1856,11584825526706189361181),(1857,11585118260681968443421),(1859,65972912513053),(1860,1008905284121591897),(1861,14697603155),(1862,123157785288762),(1863,981850695974756381),(1864,981871590654828571),(1865,12987016787981636984849),(1866,1135039057291722886),(1867,1013428676904624273),(1868,1008911882129981473),(1869,87421510402193),(1870,842260551895662712),(1871,2535600816706162261670369016897568),(1872,14698561690),(1874,9298023790046486437952),(1875,309521584070576447957741568032),(1876,2535600816706162261670368614023197),(1877,132502896590993),(1878,1026941124987109530),(1880,14698004615),(1881,26297162157915291007500302),(1882,76473561115163589048770715),(1883,788217355763269766),(1885,11585253399457786454071),(1886,11585406521845049909274),(1888,85771571175457),(1889,125904550895649),(1891,1080943082922844193),(1892,8855279415932480438384),(1893,1013416029701914758),(1894,1044959371652685959),(1895,87421510402183),(1896,445875056015392774),(1898,27808651527885493341773846),(1899,981871586695659553),(1900,105563720744993),(1903,215419400557778545337688121373),(1904,72846045642424522569400353),(1905,8892199930625599651856),(1907,648554082684100624),(1909,8265010643115799986209),(1910,175926222913568),(1912,6899875013319594303622),(1913,1022419930287661190),(1914,11806758476516061282336),(1915,1080925486911315991),(1916,1013428676904345745),(1917,62678001508375),(1919,132504104607790),(1920,27808651491857247890653213),(1921,1085491218207842461),(1922,11621863147636018077725),(1923,284752505349182113926925770778),(1925,309512515282083774287235506190),(1928,66528104685657),(1930,1400667868462891030),(1931,62676525326377),(1932,9335043399330343157917),(1933,9335043399328665428125),(1934,12765664862997775466522),(1935,132503030800430),(1936,11621840609843316252698),(1937,225331384312115152915699851293),(1938,93469629595694),(1939,105558955261975),(1940,8053776407),(1941,1139534415279661201),(1942,11437499272096353927190),(1943,9335079445721628532881),(1944,1139534415279677597),(1945,27506087995559712257204238),(1946,12765664863547799822362),(1947,9335137994165582364860),(1948,2398324453952576544793),(1950,1558366973212639258),(1951,132506990280849),(1952,124806315196558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522839 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c406e847b1819 0x14c448380c9085e 0x233c45e851b0e7a 0xe43d840c98fa2) (w 0x17c42f981f3014a 0x5cc321826d0082 0x9c14788bb0192 0xe63e888cf0356)) (q (w 0x9642eb86b10e6d 0x190c136804100ca 0xe4064825982e6 0x224047878f0df6) (w 0x19c43b48685051e 0xc24153802b0d22 0xd7c129868b0dae 0xe0c091868d12da))) (q (q (w 0x214417480270322 0x233c3e8806f05a6 0x219417c87f10356 0x14c45e888b08057) (w 0x9c3e888cf0e7a 0x1a143b482588073 0xaa415783c30db2 0x22c2064c28f04a6)) (q (w 0x2742e7856f1552 0x255c3b381730c86 0x1b4436582af0d0e 0xe0c064835f0bbe) (w 0x3cfa04ec8c7004e 0xb4424284630b82 0x326013809718a6 0x2de090812f016d)))) (q (q (q (w 0xe4064878f013a 0x21943e881ab117a 0x9c0158097119e 0x944194409d918e) (w 0x3262b787210d8e 0x225a128ce4508c9 0x94423480c901fa 0xb3c155821b10a2)) (q (w 0x22c43d88039004e 0x6ac04e887903be 0x231c0158027012e 0xabc16782788073) (w 0x15bc6a98878813b 0x1b7c38b80c98786 0x141c2f8871112ce 0x229439e812f165a))) (q (q (w 0x6ac23184271a2e 0xabc01380970706 0x2da128c8cf0fa2 0x19437c40b7917a) (w 0xd7c283826d0082 0x1a144b689e302e6 0x1b6438c80c88083 0x2eac69240658356)) (q (w 0x22941298d3d055a 0x1944b6804106be 0x2dc0d5828f117a 0x36a064c027012e) (w 0x34f45278c8502ae 0x32428d873d120e 0x94423480af0f1e 0x1f441c188bd055e))))) (q (q (q (q (w 0x3260138097119e 0x1e3c15f80b71681 0x6ac0ef81dd10f2 0x19206dc027012e) (w 0x1b2c4b687671896 0x2dc0d5835f0d42 0x94c06d88b10a62 0x25c01c80c90552)) (q (w 0x21943e88383004e 0x2ff2015c02b119e 0x3004452403989da 0x3e46048121032e) (w 0x5a2032c8bd1b8a 0x1bea064c0951d62 0x123206dc149029a 0xabc5bf416984c6))) (q (q (w 0x65434586d70786 0x19c037819d0fe2 0x83c10683b104c6 0xdcc09081ab004e) (w 0x32aa128c87902ea 0x2040f442598736 0x9c0ba8c710452 0xdcc1578cca8103)) (q (w 0x17cc199858c84db 0xf0c5948271088a 0x1b5c0b986431dea 0x1a3434586850ed2) (w 0x295c037819510a2 0x1fc4040873d04da 0xdcc09081ab1032 0x9c43c81750fa2)))) (q (q (q (w 0x2061288259119e 0x5440aa82030559 0x9c1318081033a 0x28ac27989ec8103) (w 0x23343d881e51162 0x21e43e8885107a6 0xd7c1b9837b0706 0x1a2c4b688e70e2e)) (q (w 0xaa0b9c68d0d1e 0x4340d3417583ca 0x33fc04b8c07021b 0x80e013831d112e) (w 0x3a419c821f0479 0x2c0401b86750d2e 0x127c18686f30dea 0x5c444b80610852))) (q (q (w 0x12b43e885070a0a 0x5945a588a50f1e 0x206423d897b0906 0xde28d88bd1176) (w 0x1bc04b81950fe1 0x20ec2c04061804e 0x17442f7803681d3 0x120446385d30be6)) (q (w 0x190c03b806101d2 0x214445e82030a36 0x1a1c31c835302ea 0x1d9c368870f0d26) (w 0x1fc201bc35f0d96 0x1bc04b88970142 0x11ec2c080e909c2 0x233466a8dab1696)))))) (q (q (q (q (q (w 0x32845b987b10632 0x2a5c3e882c1058e 0xdcc1c183d307a2 0xeec4288175006e) (w 0x18e41a98027117a 0x21e454c83c0806f 0xdec1af86cb0dae 0x32201bc03710f2)) (q (w 0x4ec28a86fb028a 0x1484452842f086a 0x64a03bc0270a36 0x75c08640a193e6) (w 0x2843f880c981da 0x15bc390869500c2 0x1712086c85100ee 0x4343e883830a62))) (q (q (w 0x32844638b7308e2 0xb0416782c7059a 0xdc4588353004e 0xd3c73e410d8776) (w 0x4340b9806082e3 0x5c61098170843f 0x28455b81d70fe1 0x89c0b8817316e6)) (q (w 0x2144013821f0556 0x1a4c0304171821a 0xd7c1db86d114e2 0xac1c183d3156e) (w 0x18e41a981710fa2 0x1f42086c10d004e 0x231c350853100ee 0x5c612e802680ef)))) (q (q (q (w 0x34f4527803301b5 0x9cc2c64033917a 0x2ca42b78643086e 0xf0411a8af70a42) (w 0x1f4423482d681b7 0x36c45280331a2e 0x18415580770bda 0x1c3c4ab86d70ece)) (q (w 0xd7c36886cb0d26 0x21e45a0837b055e 0x206401b88b1021a 0x15ba019c353004e) (w 0x90c2348b7319e2 0xaa40b88cd301ce 0x1a4c01380610556 0x274013407792ae))) (q (q (w 0x181c2e08462813b 0x22c403084810552 0x1a4c36b809d00ee 0x233c1af86d10d96) (w 0x3cda03bc0270066 0x3cda06dc8bd08fa 0x36c073410d963e 0x5c608680e681b7)) (q (w 0x194206dc37301b5 0x11f45228bad0c4e 0xb145b988bd0bfe 0x2eb20b9c0270596) (w 0x2dcc45e8ba714fa 0x87e01382cb058a 0x21e44f881730bb2 0x1dc1b980db059e))))) (q (q (q (q (w 0xcc4678353004e 0x36e77d8aee80ef 0xcc467801718b1 0x8d6157887900ee) (w 0x2dcc1d281e500f5 0x1ee01382c70582 0x23347888db511ed 0xe94428864d0c2e)) (q (w 0x233c16382c116e6 0x1dc46384710066 0x9c11a83bb1942 0x233c00b835e847b) (w 0x35dc39086690066 0x231c458823d0a36 0x8d41dd8ca100ee 0x44c4bf423d804e))) (q (q (w 0x1a4c0ef80970406 0xd7c39c86d10fe2 0x225c3d88027117a 0x1ec3e88077002e) (w 0xcc4678235047a 0x32841678c8280f7 0x2ea2089c02710f2 0xdc4324235866e)) (q (w 0xde013825304c6 0x219206dc18f01b5 0x940138ef517da 0x16ac232423d866e) (w 0x11c43c780891556 0x1e3a121c469004e 0x11a401384711852 0x9c0378a5c84a3)))) (q (q (q (w 0x9c64a98ab284db 0x15bc08989f10785 0x1c444b386df0e2e 0x10bc45285790a46) (w 0x25c1568271084e 0xd4c1578025004e 0x1c2457b411382d6 0x169423b427397de)) (q (w 0x28642fb427994a6 0xec13c88c7119a 0x9c0128273119e 0xb340648ca484e7) (w 0x10bc452827310f2 0x25c1568271084e 0x1f441578027117a 0x9403d82530226))) (q (q (w 0xeb40b9821e80f7 0xb2c1628b730bb2 0x2eac6b140c9804e 0x3dc4e9826313ae) (w 0x15744634113804e 0x233c36e80c912ae 0x21e419a89fd078a 0x1f4460881d70f1e)) (q (w 0x3a844a780b7114a 0xabc0128027012e 0x44c432807b0242 0x21443d888971a56) (w 0x9c4eb856301b2 0x44c432807b0242 0x1bec1258d4682e7 0x86c36e8b5f12ae))))))) (q (q (q (q (q (q (w 0x21e419a8c67078a 0x2dc42887d103ae 0x6a40d280f50f62 0x1ec09081730116) (w 0x9c157811310ca 0x15c203dc563004a 0x19fc4ab811d013e 0x225c1948d2b0d8a)) (q (w 0x3d44288c67066a 0x86c3d88563004a 0x9c03d80970556 0x4fc34186fa813f) (w 0x44e01389bf04ca 0x75c3c7809f10f1 0x44c4eb894f1822 0x382204fc07b004e))) (q (q (w 0x1b3c19e895711ce 0x21441af88cd0da2 0x233c463803b002e 0x1f4405b803300ee) (w 0x941318865013e 0x25c4df82530f62 0x276a019c07b004e 0x1004121843d0962)) (q (w 0x137426d8571195a 0x1a3c34589990e2e 0x9c14788bb110e 0x229203dc897004a) (w 0x16ac4328139149e 0x65c03782ab14ae 0x2144084807b1676 0x9c01d8897119a)))) (q (q (q (w 0x1ee01987f1004a 0x22f469e89a70141 0x103c4bc409f804a 0x15bc25b844304ea) (w 0x19c457880a3014a 0x65434587170d22 0x233c78b852c8143 0x221c40c851b174e)) (q (w 0xb141658b731176 0xabc1678879078a 0x1e3c2378025013a 0x44e03d802705a2) (w 0xb3c43c8f170789 0x1ec1578025004e 0x12e4317863c82e7 0x27c210fc8bb110e))) (q (q (w 0x3242ec864b02d2 0x9dc10f88cf0193 0x11ac089856d02e6 0xf141b980a108de) (w 0x1da436b8717013a 0x20640ca868d0d16 0x1fc401288bb110e 0x21e42f682af0066)) (q (w 0xbec168878f059e 0x9c16282cb16e6 0x32443c40a180f6 0xb141658b73059e) (w 0x3261b9807b004e 0x32446783850bd5 0xa3c45d8819013a 0xb3c43c85ed004a))))) (q (q (q (q (w 0x64a04ec07b004e 0x27436b868b022a 0x3c5c01987f1004a 0x1ec01382cf10f2) (w 0x34ac07c88448227 0x1a2c0c985630f62 0x21e408983c50dae 0x1ec1578027059e)) (q (w 0x44e01987f1004a 0x39d42348d171149 0x27208ac0250ae2 0x1c8436f83c51e2e) (w 0x21e41578025022a 0x27603d8027059e 0x2e9c064851b130d 0x1bc089809d119e))) (q (q (w 0xb1443c8b730142 0x9401382cf0596 0x225a04ec07b055e 0x1fc42b1802501b6) (w 0x20b444b40a18066 0x94050825107e6 0x27446380330fe2 0x10bc297403b8076)) (q (w 0x315c4328139114a 0xcc3f880270502 0x27601d812100f6 0x2860198caf0fe1) (w 0x251a064c3f71835 0xb1c033887900de 0xdc41b9831116e6 0x94013826318ae)))) (q (q (q (w 0x1ec15780330fe2 0x28404e803b0242 0x172c06485e68143 0x308c15185470a92) (w 0x22942178d3d0a2a 0x219409181390fa2 0x9c45e809d0142 0x48403d80330fe2)) (q (w 0x1d6c2b840338076 0x1a2c4cc871709ba 0xa2c3f8403b8d1e 0x118c55183f300de) (w 0x1ec40b2842b1656 0x9c01288bd09c2 0x225c01988b107d6 0x2db40158ac280f7))) (q (q (w 0xf9401988b1117a 0xf9445e81650dfe 0x1ec01988b107d6 0x4e43458b8080f7) (w 0x1e3c3d887f10dae 0x250c0f181d917de 0xcc45880250056 0x167204ec8cf10ca)) (q (w 0x3d0409440a188b6 0x940568cf9006e 0xcc45888cf004e 0x4e404b87f081b7) (w 0x116c2e580370227 0x233c432802501b6 0x9c0ba85811306 0x80a06dc0331162)))))) (q (q (q (q (q (w 0xfc426580410d1a 0x1cf4677812f022b 0xdcc5b983a30fa2 0xf4465082c1058e) (w 0x94013828f07aa 0x22c445e84ff0776 0xe0c08a41298066 0x22f43e8873d19de)) (q (w 0x233c0128027051e 0x45627f80331162 0x1a343f884271689 0x1054030809708be) (w 0x146c4698b4b01d2 0x9c45e81151b56 0xb3401988b1004a 0x2adc18b83191942))) (q (q (w 0x9401b8cc116e6 0xd441dd88cf004e 0x36c43281750252 0x36e01988b100f6) (w 0x9c06d81130159 0x2b643280331162 0x2a2c45288bd056d 0x22f40ba80ad114a)) (q (w 0x1ee03d80331162 0x16a409080370559 0x9c45e8a4f1a7a 0x9b401988b1004a) (w 0xafc5f786d70d16 0x22c44008c150f1e 0x219444b80270066 0x9403d8879119e)))) (q (q (q (w 0x253c3f840ad918e 0x36e01381210272 0x1fc41568d7b034d 0x1a2c4c5891b00c2) (w 0x214411e83370dae 0x229404e80db006e 0x233c03d8879015a 0x9c01988b1004a)) (q (w 0x231c4668865112e 0x86c1578dc280f7 0x94c15689bf0f62 0x246c030835f0fe2) (w 0xf0436b868b0d96 0x225c0138025066e 0xab415082aa813b 0xfcc10d846708ca))) (q (q (w 0x3b2c3f8888d132a 0x225c3d880fd004a 0x9c01988b110a2 0x58c07180e0815b) (w 0x5ac08d82e7092e 0xbfc33e8a29172a 0x1fc4087888d0df6 0x25c047878f0d1e)) (q (w 0x2b4037808900c2 0x1ec427680fd067a 0x225c012809d10f2 0x13fc013885110ca) (w 0x1fc40ec87d080c3 0x18409c812f01b6 0xcc4588027023e 0x1ec00b88cd10ca))))) (q (q (q (q (w 0x1642d285a080c3 0x47c2178c930df6 0x22f403d8061114a 0x18601988b1004e) (w 0x2e744a3839710f1 0xabc3f886fb0212 0x273c55985a100de 0x339c2d385a5121e)) (q (w 0x9c1318897004a 0x4443f8407b90a2 0x117404b83370e4a 0x89c03388790492) (w 0x2e7412c839716fe 0x47c03d84330df6 0x214400b8263004a 0x231c01388cd00c2))) (q (q (w 0x1b5c345826c802f 0x23342d3823d121e 0x21e426988cf112e 0x18401380170d6a) (w 0x26d4193401790a2 0xcdc1e286d71316 0xabc16782e710f2 0x98c0128d5706d6)) (q (w 0x2446b14061804e 0x2cec3f889d3034e 0x9401381210102 0xac4153407b81ee) (w 0x290c5cc8b731622 0x8f436b868b00f6 0x96473788cf10f2 0x2474466885100c2)))) (q (q (q (w 0x225c01388bd04c6 0x169c3964061802e 0x9c15482a71782 0x6a43f8407b802e) (w 0xa941948db901ea 0xab2040c0270436 0x225c03d808104da 0xf0436b898b0d16)) (q (w 0x9442888cd066e 0x1ee013887906e6 0x20618f8bb9080d 0x674045813f0766) (w 0xcc4588027117a 0xab42d58476813b 0x48459d87f1013a 0x1a2c030889700f6))) (q (q (w 0x233419b83c10dae 0x944288017004e 0x1f4203dc87906e6 0xcc45882fd016e) (w 0x9412980770242 0x27c3f8409d90ca 0xf0436b868b013a 0xdcc42888cd066e)) (q (w 0x94c03b812110f2 0x2194012801700f6 0x1b5c345826d00c2 0x9446683370782) (w 0x214443c8373112e 0xe8c0bd8b7280ef 0xb3c01988b11e06 0x1ee00b802700ee)))))))) (q (q (q (q (q (q (q (w 0x1841db8e2716e5 0x5c0138077059e 0xac55b409d80f6 0x284303409f874a) (w 0x177453882a70c0a 0x1ec04f809d04ba 0x5c0138077059e 0x1a4303407780c2)) (q (w 0xb142ee828d1c32 0x1cf2034c4f704ba 0x190c04580f513be 0x262c3b488930652) (w 0xf0436b86d90d16 0x214455485cf1362 0xa9c154821b00de 0x233c1c18897004a))) (q (q (w 0xf4c43c87d110ca 0x18445e81710056 0x1dc01988b1002e 0xdf44ad407b804e) (w 0x4bc4528945153a 0xac03d80370242 0x9445e8171119e 0x219401988b1002e)) (q (w 0xde3e8807700c2 0x2ee468085770c89 0x22f40158ba7063e 0xdc1658b7300c2) (w 0x22c400b807700d2 0x22c2015c0270066 0x33aa03dc033129a 0x3f4193811b05ce)))) (q (q (q (w 0x138426687b1069a 0x2144466833700f6 0x19f436b898b112e 0x9415783c30db6) (w 0x2dcc167887913e2 0xdc03b80690596 0x22c400b802b0102 0x18445e80270066)) (q (w 0x22c42558016804f 0x267c0b3402b8066 0x3bb427686d70d16 0x225c0128851119a) (w 0x7643f887b100ee 0x9c01581e510f2 0x19201bc0331162 0xd1c42883c111ae))) (q (q (w 0x5c4467837b119a 0x1fc443c8037055e 0x1ec401581d903ca 0x1844328077004e) (w 0x22c401288bd002e 0xe5c05e40178066 0x1344314402583be 0x9e2408a8d0c8a)) (q (w 0x17645ef8acd09f5 0x1b1c334833e8057 0x4fc608403385de 0x121403e8dff0f36) (w 0xde3ce85e90f5e 0xab458282a108cd 0x1e6c679802f0062 0x380404281a701aa))))) (q (q (q (q (w 0x7ea01bc0370d92 0x2702030c141027e 0x3812032c51d0a3e 0x1eac67e83bb006e) (w 0xe2201bc1ab03a6 0xd6a034c1430742 0x1de1778c7d0522 0x2a5c03dca7f0f39)) (q (w 0x245c3d44081976e 0x281c28784648117 0x2f4286819d18e6 0x5dc526802519ce) (w 0x96549839718ae 0x9413185a71929 0xe5c131836b173a 0xb1c1438ce3059a))) (q (q (w 0xb1c1438169059e 0xf3c1318d4a804b 0x2fc2012c397004a 0x7ea012c02504b6) (w 0x6f4459409d87f6 0x33ea04fc7f30f22 0xe5c5f98d4b1ba2 0x2b60e38abe8143)) (q (w 0x12542e08c3316e9 0x6742328467088e 0x270c51e836d06d6 0x7f205bc1db072e) (w 0x2b9c47e8ecf15c2 0x3f442740bd82b2 0x71c14340d58f5e 0xb7c1ac83cf049a)))) (q (q (q (w 0xbfc14540db872e 0x146c66440e180ea 0x5642178b3e81c7 0x1efc00b8bcd108e) (w 0x25dc1cb89c3147a 0x146c6b040f780ae 0x15742b6884f021f 0x2b5c0cb868b0e2e)) (q (w 0x1dfc0e780f70fba 0x1e7c02b8977004a 0x3dc06d890a81ef 0x25a206dc0250bc2) (w 0x6ac27e8abf17d2 0x17a442740f7872e 0x20cc1f98bce8223 0x77c3ee8ad70516))) (q (q (w 0x944858be90902 0x5c3cf805712ee 0x3de06d884901ee 0x212407b81e70e25) (w 0x71c4b440db81b6 0x3de1cb83d1157e 0x77c42485231891 0x20d43bf81c101ee)) (q (w 0x28f442387bf002e 0x36c07a8acf017a 0x210c3fd83971386 0x2f63cf805712ee) (w 0x36e0ac8cbd0989 0xdb40908b3b1a21 0x1a54363832705ce 0x16b41f984dd0e0e)))))) (q (q (q (q (q (w 0x9346a58a670b7e 0xb641e7832d0482 0x2c5a07bc0ab072e 0x2c544cf87970e2e) (w 0x255c58b411389ba 0xca44ca86c50f2e 0x16b468f845e822b 0xfcc08a821b0253)) (q (w 0x17042df851b0226 0x32fc32481211526 0x6ac1968a210636 0x44e0f3828703b6) (w 0x118208ac5c10c11 0x304a0b1c99d07e6 0x15c68b81630bd2 0x58e01280ab1a4e))) (q (q (w 0x112418a8bd30ab1 0x4545ba864b0942 0x2a40b14115872e 0x4540898cfb015e) (w 0x349c56780f7050e 0x15c01280bd0356 0x79c0f081db0bc2 0x2f3468b87e6822b)) (q (w 0x2bc08a87e90f6e 0x7840898cfb0152 0x349c56780f7002e 0x2f40d581e703b6) (w 0x2a62f08057004a 0x2a416f81c7079d 0x349c56780f7050e 0xe5c02b81e703b6)))) (q (q (q (w 0x6ac05e85e1004a 0x2a9407187028153 0x1fcc3f487e7015f 0x2c8c6ce40e38f2e) (w 0x2a94419861700ea 0x3dc070878681ef 0x1e4471788a681c3 0x1d447940e181c2)) (q (w 0x3de3d48775122e 0x5ac28b80e301c2 0x9402b81eb0156 0x17b405481ab017a) (w 0x1f22071c0171a4e 0x2a4a057c7d3015e 0x44e30b8c3708da 0xcf4089810f1975))) (q (q (w 0x28f40578bcd114e 0x1ea2057c3971386 0x28f40578795179a 0x3582057c3971386) (w 0xb9c1b681211e7a 0x127436389e3064e 0x354444e87070e02 0xe5c02b80af1466)) (q (w 0x5c69381ab017a 0x17046ce40af81c6 0x2b9c66b80db062a 0x2be1cb80e3015e) (w 0x17840578d0d050d 0x48465487a8815f 0x146c18a836d15ce 0xa1c00b8d611a02))))) (q (q (q (q (w 0x2b3c07e87ab1a1a 0xe5c02b8d27015e 0x2be0d580bd0bc2 0xac013c0271a01) (w 0x229a057c0af072e 0x137c24e87a909da 0x13b43f940e389ba 0x3442087ca83127a)) (q (w 0x38c38386951876 0x32d42df85ad07e6 0x3744171823f0492 0x39243f34115802e) (w 0xc9c49e810f0d8a 0xe5c08a83cf065a 0x2242087c0a1002e 0xd9c289810f0bd2))) (q (q (w 0x178402b82e70142 0x2f405780a90356 0x77c56780250156 0x2de403a8b2e821f) (w 0xf3c2518a6682c7 0x2641f98163022a 0x2bc0548c7701c6 0x77c56780ab03ca)) (q (w 0x178400b836b04ce 0x2cec3478999004a 0xe5c087836d0242 0x45605e81ab00ae) (w 0x18b431385c117c5 0xe5c29e8ad31abe 0x58c08a8d0e82c7 0x77c055810f06d6)))) (q (q (q (w 0x43e0578025072e 0x4562ae8dcd0ad9 0x58e3d580fd1aa1 0x58c2b681151225) (w 0x3b220b3c70512ae 0x2ac2f480b707fa 0x2dc205bc39706da 0x5a645780d51226)) (q (w 0x6220b9c5e9105d 0x40c3cc8795025a 0x2e4c57e86150216 0x5cc24e89170c16) (w 0x4b600b8d2700ae 0x12743d48a2b114d 0x146c54986170c26 0x45438b899f025a))) (q (q (w 0x59c3a4875f004a 0x5c0b480bd0152 0x6ac057810f1a4e 0x17a4418412d80ae) (w 0x2dc1738169025a 0x270c02b8d15147a 0x349c0d58025072e 0x2de00b80af021e)) (q (w 0x29ec2e08ae50c95 0x7ac0ac8ae701b6 0xe5c05080b70a2e 0x43c05780a9004a) (w 0x3dc2f480e08143 0x349c0d58057002e 0x9405e80ab187e 0x2840c781eb02d6))))))) (q (q (q (q (q (q (w 0x7ac28b80a9021e 0x2a408780a1031e 0x15b431b88b28143 0x16b447387170b5e) (w 0xfcc347868b0436 0x355458a8b3b132a 0x7140898cba8153 0x1e5c3f987e90f6e)) (q (w 0x145c5738acf0152 0xc3c19680bd00ae 0x28842df8121002e 0x2a4c28d8649197e) (w 0xf4455f8d270636 0x3b32057c3970142 0x7ec03f81a7049e 0x28f40a88c330b76))) (q (q (w 0x71c55c82451386 0x16c1e985bf1526 0x192465f831b1442 0x1fe1cb83d1157e) (w 0x265404081b916b1 0x2eb205bc3d1065a 0x4a42cf81fb11da 0x2a40a380b70436)) (q (w 0x2bc03f8acf1a22 0x2f44e180571a4e 0x2ae4122832d0156 0x17042df8121038e) (w 0x288402d83d3004a 0x2a4c28d8649197e 0x2841e88abf0636 0xfdc2d6407f872e)))) (q (q (q (w 0x270c63b822b1302 0x192465f8a210b7e 0xc6c5698a930aa6 0x71c1e982451a12) (w 0xe5c05083d1157e 0x2602054c07f004a 0x344c115409d813a 0x54404e85ad13f6)) (q (w 0x16fc03f8d090152 0x2884324805b1526 0x32fc12281c70636 0x2841e883d3157e) (w 0x9601283971386 0x7da03fc4e11299 0x1204231409d8902 0x2a640f81928143))) (q (q (w 0x2be45a856b1151 0xc741f683ef0abd 0x38e464a40b7818e 0x39b41b58b9d05ce) (w 0x1a3c4ae88531b1a 0x3a1c3e940bd84c6 0x2dfc1cd8ca6818f 0x109c15788d11406)) (q (w 0x127478e83c3174a 0x23045ce801706e6 0x2f44f186d710f6 0x42459d868d0d16) (w 0x229c063889910a6 0x51c0ad87f30fa6 0x196a06dc12102a2 0xcbc24e80cf070e))))) (q (q (q (q (w 0xcac26f83c30666 0x25744cc86d710f6 0x2654347868b017a 0x86c1f981091676) (w 0x1f4c156846710a6 0x17444c80c7114e 0x1fcc0ae814b011e 0x22fc5d58e9d0e46)) (q (w 0xabc1a98121103a 0x39b454c405d972e 0x25c0cb87f2817b 0x2f419440cf80de) (w 0x86c1e186d71316 0xdcc15482ad055e 0x2f64298e6d10f6 0x86c19582e706e1))) (q (q (w 0x251c4ae82af054e 0x1c8c3f9868f01b6 0x23c04b8095019e 0xdcc42980bd00de) (w 0x2f662b8e6d10f6 0x2f402ec0db00b9 0x1bc4ee8946817b 0x339443d81bb055e)) (q (w 0x1c8c46080db054e 0x25c3f98a47012a 0x38653980890f22 0x1fcc07086e310a5) (w 0x1eca070ca73012e 0x1b1434980cf036a 0xdc417386e30656 0x2243c880970fe6)))) (q (q (q (w 0x25439180db0436 0x3844298a4714e6 0x31c37180bc819f 0x214c4eb839d0fe6) (w 0xdc45cc8c611a9a 0x1400480db173a 0x25410440bd819e 0x35341408a711c16)) (q (w 0x2f40678b9906de 0x3f43d9405d80ba 0x2f6131805c812b 0x3c9a067ca430155) (w 0x1e8a06dc0fd006e 0x138426d4037806e 0x1fd449887de81c3 0x11446d540f78fc2))) (q (q (w 0x43e18c8317031a 0x1e5a089cee70ef1 0x44e08981cd0376 0x1fd2094c2c51ab1) (w 0x2ebc3c1412d8706 0x5ae74788b282cf 0x27420b9cf050e81 0x262c6c741418282)) (q (w 0x178c69d41758dae 0x5de10b864f0c9a 0x5ee44e84e7114d 0x15ba078c0f10315) (w 0x1f4c2918bfb0186 0x22fc40e88b310f6 0x38fc3e940c390ce 0x26940cc41899166)))))) (q (q (q (q (q (w 0x6362fe8adc8317 0x21020d4ccdf0f3d 0x77c54c41bb95f6 0xfc422880f2838f) (w 0x19540538bb481e7 0x68c07983eb099e 0x14fc51a857f05fa 0xaaa053c1d9028a)) (q (w 0x3ce11382c9010a 0x26043df81c51091 0x242a0e9c84d175a 0x1efc1d58bb7143e) (w 0x73c0e288410efe 0x3be20fbc1ab03a2 0x6b43bf87dd0176 0x21242a987bf0382))) (q (q (w 0x74e3cf81d303ee 0x1f7442480bb1e5d 0x21343df81ad038a 0xed469941f78f3e) (w 0x80e1d58b1b1b7a 0x74442480bb1e55 0x1e7c0e982031082 0x23fc326420383ee)) (q (w 0x21244208b670756 0x80c3ee81b9036e 0x6ac426879f03ee 0x34dc3bf41f783a6) (w 0x6ac78c420383ee 0x74e1018b1b03a6 0x1dfc0e983051081 0x7043cf41d383ee)))) (q (q (q (w 0x7dc3bf81d30f7e 0x1f740d6879e83a7 0x80e56c884883ef 0x71442481ab0335) (w 0x1efa0cdc7bf0f3e 0x2ec5a442038406 0x123c01e421f8406 0xd3c05b8a9d0a72)) (q (w 0x21341ea8ab706a2 0x80c0cd81d30356 0xb7c08840b7843e 0x6a405b82cd104a) (w 0x6ec3df81f70f7e 0x21340c040b78f7e 0x66e05d80b70356 0x2afc5ae80f308f1))) (q (q (w 0x6e43ee81cf0efe 0x21240e888410356 0x3ce05b879f0336 0x9340798359109d) (w 0x34cc55f83d516ba 0x7440e788410efe 0x2dc0d5819b1092 0xe8c62140f38f3e)) (q (w 0x7440dc88410fba 0x6a6079879f016e 0x7343ee892d0efd 0x2ec55b8841036e) (w 0x6ac42681a91092 0x6a6079879f016e 0x1dfc42480bb1259 0x6dc0e681d10fba))))) (q (q (q (q (w 0x6ee3cf80b7109a 0x73c3bf8ee312e1 0x6ec420819b1092 0x83c3cf80b70352) (w 0x78c71240b781e6 0x315a079c84d0176 0x14da0cdc0671246 0x2d920d4c97f1592)) (q (w 0x6a432641bb816e 0x2aa0d4c1e50756 0x2b3c39981f798ae 0x37c446a42038fba) (w 0x3c2c36b806f12ce 0x1f74101883f0376 0x211c2c081d902fe 0x153442a847b193a))) (q (q (w 0x154c5a585510a7e 0x1dfc05b884d0a36 0x2a6442080bb01e6 0x66c69e8ca28377) (w 0x64c4fa812100de 0x3bb436b868b159e 0x1f742f482bf0156 0x210454c81d9109e)) (q (w 0x213466c857d151a 0x2ec079877f016e 0x11ec0f2858081e7 0x2ec0798b4b0376) (w 0x17cc31f40f3909a 0x6ee0f28b4c8337 0x171a101cbbd15a1 0xa0413d8cd30b32)))) (q (q (q (w 0x1f7a10fc5e5181e 0x217442f885b15b6 0x2aa11ec0570f82 0x33dc44e42419932) (w 0x1f4c09788a68487 0x93616781708497 0x9461938de70649 0x1fa212cc3a5176d)) (q (w 0x96e6aa81b38366 0x6ac12d83ab1dc1 0x3bac73f426584fa 0x99413e88af0756) (w 0x1f4a133c18f0aa6 0x9b63e487c110e6 0x6b43d08dfd0f51 0x2bd474b84e104da))) (q (q (w 0x2c46aa81d31b46 0x26040c78ed9004a 0x63c6aa853d0a36 0x6e413341ad9ade) (w 0x2ac1328a7f035a 0x154c13e83ab1dd6 0x3ada0d6c18f035a 0x301c60c8267823e)) (q (w 0x1ebc2f480ab07ee 0x364418d8d0084db 0xf4c122826d13d2 0xdc1f883ab1636) (w 0x9c60d587970f5a 0x6ac13280ad1635 0x2c2a056c5530756 0x2c6c1778917065a))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc43188a311ba 0x24843c34273804a 0x1c144ab8d4f122e 0x9de728885e84eb) (w 0x363c3628d2704e9 0x2a5c1e8832d04ee 0x6ac13985e90156 0x74c07e80250756)) (q (w 0x155c13880ad0162 0x6b42a985550a92 0x9e654c8d8e815b 0x349c3b181d11a9d) (w 0x36c13c86c50e0a 0x124405540db8162 0x3a6406d80b684f3 0x15542a4855704e2))) (q (q (w 0x1a42a980ad035a 0x154c0d580ad04fa 0x36e0e881c2815b 0xdc06d8d4110e1) (w 0x7045c2878281b7 0x21d43e187a31bde 0x2b406d854b1db2 0x195402981a08387)) (q (w 0x14e04382830166 0x3cbc21184890356 0x3b0406d8ed91d86 0x153c0e18ec31302) (w 0x2ce05680db0a96 0x3cbc244842300a5 0x2b40d580539302 0x37f20d0c54f0a96)))) (q (q (q (w 0x4bc07e87bb0232 0xa1c33780b10233 0x85c10887ad0f9a 0xea40e980ad0a36) (w 0x14a0d0c1a10166 0x2b40d581a11142 0x14e2a7853d0a96 0x1e1c3e481c10f51)) (q (w 0x9408c87808343 0x146c0e081d30162 0x2b429e81a10166 0x9c619e87d28387) (w 0x1b143828d790fa5 0x3f43e082711b1e 0x74c0e180b1004a 0x14f402981a10166))) (q (q (w 0x2fa41364053815a 0x6ac02987ad1302 0x9408c87de80a7 0x1e5c3f387b70162) (w 0x6b428d853d00a6 0x14e05981d3015a 0x38ac0d0c5e91679 0x6ac1d28259152e)) (q (w 0x3844486803c8387 0x7143e681ab0386 0x6cc1d483e707ca 0x2cc0d680ad00a6) (w 0xb64196842484db 0x70c3638e111b1e 0x3f43e089170e0e 0x1f240588025199a))))) (q (q (q (q (w 0x7143e6826d135a 0x14c0d983a903a6 0x70e05981ad015a 0x22ba01ec47f0079) (w 0xe9412c8a970342 0x26b42a2803d1b4a 0x217c08c889d0a82 0x146c0d580b1004a)) (q (w 0x6b40d983a903a6 0x70c3e588ad0166 0x3af208cc0ad00a6 0x4bc38880810cd2) (w 0x38420d0c49d106e 0x151404083a5007a 0x6843d48541135a 0x1e5405880250f42))) (q (q (w 0xea408c87ad0f56 0x6cc0e9851b0356 0x2cc0d680ad00a6 0x2066d48da6807b) (w 0xf60568053007a 0x14e63d81c91a0d 0x2b624e89e7122d 0x4660a4814d0ff9)) (q (w 0x1f620d0cd2f0015 0x3f46c741ad8c32 0x70e424885f0367 0x72663e8a1b1a59) (w 0x31220e9c9551491 0x554631425989ce 0x218c5fd87ce84db 0x245c1778b3284e3)))) (q (q (q (w 0xab213dc4e10176 0x70a048c0910452 0x15b40b142838d8e 0x2e4a143c70512ae) (w 0x146c381428b893a 0xa4647888b2851b 0x16540a88b991ad5 0x169c1318b6103f2)) (q (w 0x7e613682270452 0x7e60fc8097121d 0x347a136c3370781 0xff42d686010492) (w 0x7e405542a1990e 0xa9624e81ac83f3 0x21f2154c1ad0f55 0x265a156cdd9153e))) (q (q (w 0x253c3f642b18a7a 0x228455287ac8583 0x23144268057171e 0x23041f68591002e) (w 0xb1610b82150422 0x30ac45c42c78bda 0x2d8473f42c7858e 0x30ac78088b910c2)) (q (w 0x12c2e3842704a6 0x37d41088591042e 0x165c325837307d2 0x22844cb851b0b2a) (w 0x3842158c2c70562 0x22b410a8211042e 0x16542cb864b0756 0x94c2e342c78562)))))) (q (q (q (q (q (w 0x32b4390866906b6 0x5c17788c11016 0x164410b884d058e 0xac445682150422) (w 0x16542cb864b06e6 0xb1e43089970a36 0x1fdc09c82c11bad 0x12c2e3842704a6)) (q (w 0xdcc1088591042e 0x146c2ca85970c96 0x15244508861132e 0xb1c1d8817d02fe) (w 0x165c3258215042e 0x9b20bec9970b2a 0x10bc025417f971a 0x265c0be83a10ab2))) (q (q (w 0x8442c882170c96 0x16541f783ed0b2e 0x28ac3d6404b8562 0x1c6c47388c5109a) (w 0x85410b8e890ae2 0xb1430184690422 0x22b446085950b26 0x375a0bec04b0562)) (q (w 0x14c0de87ed1c2a 0x85c16f82cf0f16 0xac445682150422 0x7443d640539a7e) (w 0x22b41628053196e 0x854108804b0562 0x17da025c17d042e 0xf4a029c33709ce)))) (q (q (q (w 0x268431b417d872a 0x4e4385421189b6 0x2a541e1421591be 0xac66f288d0842f) (w 0xab61568dd910ad 0xb063c48beb0add 0x1f7a000c0010fc1 0x85441f42c5957a)) (q (w 0x291451c42c7908e 0x351444e42d38096 0x18dc30c82b085af 0x10b45f142d98c66) (w 0x12c1f842e387d6 0xbe6025897e85d3 0x2a2a17ec04b1301 0x12c4d642ff8096))) (q (q (w 0x5960258164860b 0x1a006c04b0019 0x12c5dc40078096 0xc2e02585428613) (w 0x104a186c04b1759 0x12c3aa430f8096 0xc560258a648623 0x291218bc04b12f5)) (q (w 0x12c67243198096 0xc860258ca68637 0x199219cc04b1ab5 0x12c57c433f8096) (w 0xd0e0258ae88683 0x3ab21a4c04b1845 0x12c54e434d8096 0xd560258b4a86a3))))) (q (q (q (q (w 0x3cda005c04b0015 0x12c20343578096 0xa16025828486bf 0x20ea1b1c04b0819) (w 0x12c69a43678096 0xe160258cec86fb 0x24321c3c04b07bd 0x12c51743a38096)) (q (w 0x16602580588753 0x53a1d8c04b104d 0x12c69e414f8096 0x3a602580e88767) (w 0x2502086c04b0219 0x12c71d43b58096 0xf2e025871c8793 0x2a82102c04b0409))) (q (q (w 0x12c15b43df8096 0x5c60258170856f 0x25f2053c04b014d 0x12c0d443e18096) (w 0x60602581808353 0x682126c04b0499 0x3f411b404b8096 0x46c2fa811c8343)) (q (w 0x6a43fa4237887a 0x6a63cb80171bc6 0x154c3fa8de3002d 0x18ca0d4c7970352) (w 0xdcc3f087570bf6 0x183c62b85730ee6 0x134c5d585851de6 0x2ac30c863904c6)))) (q (q (q (w 0x1db436d87ef0bd2 0x3dc1bd819a87cf 0x1db436d86390fc2 0x2b3c0d440f78fbe) (w 0x186424e83e701ee 0x2ce43db87e50fde 0x3de31c84ff0a56 0x305437b85a91561)) (q (w 0x4ec361846707fa 0x18e407b87e7085e 0x1fbc2f480ab0a36 0x1fa46d8866681ef) (w 0x2b4468c86c508d2 0x24ec19e83f3064e 0x1f7c1778797159e 0x5c02b813b0a36))) (q (q (w 0x1fcc3ee8089085e 0xc6c19c419b812e 0x66c6c6815b197a 0x2d8c527419b885e) (w 0x14ca0cdc42f0336 0x24043cb87e5159e 0x21fc0848e708353 0xce627682108637)) (q (w 0x1c1421f80fd0f49 0xf7417786150e92 0xdcc0b843e787b6 0xcdc1e2826d055e) (w 0xf6c1ee8a6087d3 0xfbe16e800c87db 0xfc643f83e7002d 0xfa43e281cb1105))))))) (q (q (q (q (q (q (w 0x220436f85170a7a 0xf5c26c86410e0e 0x21fc44483db07b2 0x216400b802510d6) (w 0x1e920e5c51b07e2 0x1d5c54343f589da 0x13640e5899f14b6 0x94435833707ea)) (q (w 0x21fc44483db07ae 0x1e920e5c3f110b2 0x21fc0e5888b035a 0x72e00b83db1112) (w 0x20aa1ebc43b0b99 0xfc60e588850bd2 0x5a1fac7171d25 0x3c721f6c74907da))) (q (q (w 0x220443f831b13ca 0xf640a8815b0fc6 0x18541738a430242 0xf6c1ee8749002e) (w 0xfee1f883ed10b2 0x291c48789331409 0x35fc4ff8a1d0866 0xdac1fd86d5011e)) (q (w 0x5c5d5861505ce 0x1d241f6885904c6 0xfc40e583db07ba 0x14240ae88808397) (w 0xf765d581210daa 0xf6c1ec82631486 0xfb61f881cb0e1e 0x2f5c13183dd18ad)))) (q (q (q (w 0xfc41ed83d907da 0x21fa1eec1cb0e1e 0xf761ee885907ce 0x4840a985091101) (w 0x39c43f180f513ae 0xfc41ed83d90636 0xf740e5870f0e0a 0xb2c15541cb802e)) (q (w 0xc6e1bc8e808597 0x2a321ecc0c90691 0x72c42143db86a2 0x22d401288708397) (w 0xfdc21582e887bb 0xb2e11382ca87cf 0x57a1f6c8e50329 0x2a1f8c5150276))) (q (q (w 0x98c0338cc31732 0x98e77b884e80cf 0x1e8c3c181b50fc1 0x5141be43fb8226) (w 0x7360e68a0c86fb 0x213c4648dc910c5 0x15a202c8cb10ee 0xf1436b898b1b72)) (q (w 0x27d2203c29d052e 0x98c206c19712be 0xeec6dd884f080e 0x6dc6f687ee84c7) (w 0x3aa2203c7af1d8e 0x484033440f8a62 0x104e61d8b3b00de 0x106645780d517b1))))) (q (q (q (q (w 0x108e1ce825f17e5 0x1f3c3f780bf1191 0x4843d7886305de 0x213c0ad814902a6) (w 0x3ce43d740bf802e 0x6fc72a8876884b 0x22bc61d87ef1cd6 0x117c187816500de)) (q (w 0x129c26f83f30fde 0x1a4c05f8519092e 0x37c3f781090e0a 0x225405f842f0a32) (w 0x15bc4574429909e 0x137a215c46902ca 0x10ac22f83f301aa 0x129c28d81a30356))) (q (q (w 0x146428a849701b2 0x255c3828895017e 0x262214c42f0852 0x2b4423f842b164e) (w 0x2fc004800507ee 0xe0c3348e66885b 0x112c465874b0b96 0xba418286150f9e)) (q (w 0x2c7421685850692 0x146c00b88630012 0xc3c25380d9092e 0x2bb2216c0bf0a16) (w 0x2c7424b842d0b0a 0x2fc0048e0d1d42 0x10b600b886305de 0x2243c681bd0831)))) (q (q (q (w 0x142c29f830f115e 0x2372219c9d70fde 0x6d458984e10792 0x125c3c688950f5e) (w 0x275c3f78109094e 0x10d644a80d9017e 0x117a21bc0890765 0x1a2c1f987170856)) (q (w 0x10cc7358c3b161a 0x125c21a851b0a16 0x3644eb87ef112a 0x10ae05f84a7086e) (w 0x2fc215806f0765 0x2641d9442b909e 0x10ac05f8009000a 0x85c21486dc8867))) (q (q (w 0x10cc57383730856 0x2a2420c421781be 0x10cc217821710ee 0x85e44a80d9017e) (w 0xecc5688e1b0fdd 0x395442788351cd6 0x10661d18895092e 0x10a61d98e1b15a1)) (q (w 0x21c4e64435892e 0x10d42038e6a886f 0x106443b84370fde 0x129c06c80bf0746) (w 0xe8e427889501be 0xe8c2198b27042d 0x10b206cc0d9017e 0x3a8442780d90856)))))) (q (q (q (q (q (w 0x25bc18d40bf817e 0x5d43ae40d99b9e 0x73c608878c82eb 0x35413942178f5e) (w 0xf1218dc895109e 0xcd436f868105da 0x245c29988770e0e 0x253c07a884f03ae)) (q (w 0x1ebc05f88a313ae 0xd1c60f42ed827e 0x1c0436f8745078a 0x1d4410c8c250e0e) (w 0xaf4373869f0d56 0x232215ec1cb08de 0x21dc15c82bd0566 0x147429088cb0636))) (q (q (w 0xbb40558c490a3e 0x63c45b88150f1a 0x39342b1849d0f5e 0x5c09f8217112a) (w 0x30440e580bf1146 0xcd40e64217827e 0x2d346b687d8839b 0x73443b80ed1192)) (q (w 0x138448b87070dbe 0x228c24e87af0302 0x2ac06a884f017e 0x5c3c681d9180e) (w 0x304444a8217115e 0x2d3c1f34217827e 0x77424183bd160a 0x3d40a88e9a8567)))) (q (q (q (w 0x244c715870304e2 0x127415988af11ba 0x2fc4518017112a 0x23740b442bd842e) (w 0x1e340e080bf112a 0x5d2176c7cf0f5e 0x3842be431b866a 0x1eec362851b0e0a)) (q (w 0x2322070c49d1b1e 0x21dc0ef80e1067a 0x1e340e0812f0636 0x6b446440e1909e) (w 0x213c012812f9196 0x3540708863093a 0x85c3e782bd05da 0x228c3d78017112a))) (q (q (w 0x360c46443a3817e 0xe4c05581cd0dae 0x38443183a310ee 0x1ebc004884f01aa) (w 0x1f3c05f88a3112a 0x85c15e82ed0f1a 0x3f407041cd802e 0x7347648863109e)) (q (w 0x85c3e782bd05da 0x2fc4518005112a 0x30ea070c0170f5e 0x2aa0e6c26d11ae) (w 0x154c097406780ce 0x225424e87af109e 0x4be05f88a3002e 0x59409080ef1769))))) (q (q (q (q (w 0x1a542bf8b8108ea 0x15f427089170e0e 0x243c68895025e 0x1ebc00b80bf1146) (w 0x213c07087ef1b46 0x120c1b386ea81df 0x228c3f7883300de 0x2884685412f89c2)) (q (w 0x226c1ca817d07a2 0x3843f780bf0242 0x2b428d86ea82cb 0x4bc0db887702ca) (w 0x3843f78da309c2 0x5c3d7884f01de 0x3bc70e80bf1146 0x226c5c340ef912a))) (q (q (w 0x104c3f7412f90c6 0x1a2c542416581c2 0x4bc39980ab02ca 0x21dc0f1878d066a) (w 0x368c07781ab03ca 0x3843f78017109e 0x3be44a87af017e 0x119c04c828f0d39)) (q (w 0x100c2bd86e70906 0x14a421384e107e6 0x245c26f851b0a4a 0x1424e8f351e3a) (w 0x1f3c45188b70012 0x1a3c4cc868d13c6 0x2fc0778c130326 0x22540e580e10fde)))) (q (q (q (w 0x368c07080ef1cd6 0x213c077c0e10fde 0x72c32e4165802e 0xaf60e5865e842f) (w 0x1b9a176c1cb07c5 0x72c4e043678396 0xe8e0e586e88727 0x195a1dec1cb0ca5)) (q (w 0x72c62443d18396 0xf9e0e58b2487c7 0x1cd2203c1cb191d 0x72c6ef44138396) (w 0x4f60e5813c8833 0x289a065c1cb0195 0x72c03c442b8396 0x1960e5806480f3))) (q (q (w 0x8da12cc1cb04b1 0xd4c02241cb8396 0x10b60c78d54846f 0x43a219c18f1b2d) (w 0x84c211410f8426 0x58e0b1888e8427 0x16842d58a75061d 0x2cea047c431011e)) (q (w 0x1312187c1091336 0x2582004c4310012 0x108e2148c3b08d2 0x96a214c2f10655) (w 0x10d60048157029a 0x53421a848315e9 0x2402a846302ae 0x344409644358862)))))))) (q (q (q (q (q (w 0x4b63a5866914ee 0x2d443fa8be70fd1 0x4b430a8497062a 0x172c2c285cf0762) (w 0x23c05582ef00b2 0x11a446a805b0242 0x10c43ee843508c6 0x1f7c0a687b700aa)) (q (w 0x1fc4004815d02ae 0x242202cc00902ae 0x1f2c42f88b505de 0x241c5a8851b17ba) (w 0x4241878497062a 0x23540ae814d0242 0x118c234846707e6 0x15c00b8059086a))) (q (q (w 0x10c402d85cb0762 0x44202cc00900aa 0x442096c0ab0142 0x21245f388550752) (w 0x1643df883f025a 0x11a421a85cb0b9e 0x53402a815d08c6 0x23c055800900b6)) (q (w 0x383472540098862 0x4ec00481ff0012 0xbc41de839280ab 0x2c8202cc3270c36) (w 0x3a42bf405b866e 0x4b629e8ba6811f 0x1261ad804906b9 0x4ba0a6c22f0785)))) (q (q (q (w 0x4be3d7833501f2 0x102c009851f0855 0x47408d856d0ae2 0x10c362867f12ae) (w 0x6e43be8327161e 0x4dc0e5415781f2 0x24d42b685710026 0x1a4c4ab811d0326)) (q (w 0x4e07c81b90cfe 0x4dc28f860d15f9 0x1adc1de82ed05ea 0x130407586730cee) (w 0x46c20880150182 0x5618081b9023a 0x147c20480590195 0x15b42b881370032))) (q (q (w 0x1a2c3908193126a 0xc0400a867b0d02 0x1b1451586370652 0x3e40ab80130ebe) (w 0xd3a009c4f30372 0x5a00ac245021e 0x2c6c1e98015007a 0x35246d481ab0756)) (q (w 0xc8200ac5631b82 0x10bc02a4059956e 0x3ada065c02d0183 0x25c60389bb1a26) (w 0x3ada075c1ab1b52 0x168c017c835005e 0x7140d587c3180e 0x26ec017410f83a2))))) (q (q (q (w 0x3ac087827f180e 0x9fa017c1d10356 0x6ac04282ab059a 0x301c4dd8266810b) (w 0xbc0428da90356 0xb34555402f83a2 0x89c01f8058810b 0x21416680890452)) (q (w 0xbc13e8db1007f 0x32c2017c5630356 0x3cfc16e85dd178a 0x9f46d887ef05be) (w 0xd3a042c0ab0bd2 0xb7c5e58ab705ba 0x2b41398c8081d7 0x228c02b8e4d002e))) (w 0x30446be80f50242 0x158c0758087106a 0x75c0ab0bd2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,864777997592043584),(3,98967590600839),(4,1794187),(5,810744151738220686),(6,98967590600851),(7,657604719695413264),(9,164713282907300581937537245383196120678425),(10,1139525614354309153),(11,114),(15,702630269064978460),(17,72845455328593169156931729),(18,16980123835),(19,1139543211977146556),(21,16980517081),(22,14698545287),(23,96213777260569),(25,1072109273214080734491128037431),(27,123158187483160),(28,12618117929805699014681),(29,86745666869564125003120662),(30,139103052914721),(31,106114617442449),(32,69287875487295499042946359508211023889),(34,1523798),(36,1414163272303001611),(37,1049437680969285774),(38,284755831075894770665110487071),(39,9335137983169325023376),(40,27808651527870649867649046),(41,36574175444400187866800160),(42,120960977551494),(43,86),(44,7121235942205115662496),(45,7626953570371634206016490975977494),(46,102816082641016),(47,11745353782),(48,770202957992124550),(50,14315123814493904920648),(51,102814673125422),(52,1139513520800653469),(59,6369444173129812637842476311650351),(60,13903901385238838151036934),(61,16107552792),(62,16174424203),(63,132506251952217),(64,123155772473377),(66,1008901984646078494),(69,103371200875429273299779606),(71,123709018079374),(72,96218677239943),(74,65976536588311),(78,132506252083360),(79,1008893187614244897),(80,132506252296334),(83,1013430327245529245),(84,3914940843157395123115444261830678),(85,1425454),(86,34760011924706101771321366),(87,343041848662060286301341744304889037848601),(88,704545),(89,1139532214645448737),(91,442401),(92,1139543212715434177),(93,1777718),(94,12550791288),(95,131956093378672),(96,14765744262),(97,4543735176413866297702988122816544),(99,85769960300575),(100,16174891209),(101,14765744336),(102,2028471242300489109506482273075206),(103,102816283836462),(106,131948912238615),(107,14697947217),(108,29318849468124207614500886),(109,123158188490785),(112,131952066846832),(113,12618554794363857715222),(114,123324084749819053097779250),(115,139104395854000),(116,1013431426153185422),(117,3914935905001343260502953619283998),(118,7121258451406152687760),(119,8855450546118566215735),(120,66498779238556251163148428),(121,15100780598),(123,8519206292509740666384859980562462),(130,1085491220019675281),(134,1139543210903175344),(136,16106569775),(137,86871082803233),(138,871575679870109442291643645984),(139,1085488468623065142),(140,986374640459890742),(143,1433735),(148,132502896615590),(150,1139543211977171125),(151,4868318102952823195203302232162335),(157,120960977551507),(158,34712057819312087065533747433459632737751801389090),(160,788217356501565579),(166,284745856294081232413839851546),(167,1013430325232271517),(177,12618581872587074895927),(178,131956496031856),(179,105562780409872),(180,4868332967906213823234318222942240),(181,1008926171352244253),(184,139104395690160),(185,37782326473739374294351901),(186,284745856257174233466464870422),(187,9335137989766931775669),(189,1008926169338945623),(190,869297544232173725),(191,299610809352780439751368302624),(192,123709554950301),(193,284755528844466903999347687453),(194,10588822942266880737311),(195,66498041368793302982434970),(196,104580348240637964166250555),(197,16624574865262352122691598),(198,299616249482075199291347124249),(200,10551803340134145040398),(205,8080543195231543255070),(207,1139543210433405103),(208,11437526309087280939033),(212,594258976740037570321900109854),(214,37783396492984790827851801),(215,864778000343892001),(217,93695994163116321169399833),(221,1139534413736345757),(225,767590531065540951830738436121),(227,123705863954489),(228,284755831075917288663650066470),(230,299607786041985620508739362830),(233,2535600816705977789725482202652727),(247,80273610948643),(249,30225064158939170161885194),(251,103366643630126),(252,102815881224238),(253,94018043199622),(254,98416089710726),(255,124804368777350),(257,1085497267266912457),(258,124259512303790),(259,92918531571846),(260,95117554827398),(261,99515601338502),(264,36573843362474465589395478),(265,12550774941),(266,27506087995559712257204246),(267,1823976541990764550),(268,2900067),(271,16980517037),(273,1324083581899038726),(274,1324087979945549830),(277,95668787273862),(282,299610809168213914324107051039),(283,704571),(286,554663030919919810375934492727),(288,132506319167534),(289,8265123215508995792923),(293,981870488727281691),(294,1139543209829433519),(295,13355901074),(296,93702597957880921314410536),(298,1085491220019650705),(299,13909362977973501091862),(300,299616249703458678613349777440),(301,123155906789409),(304,554634920996343333100349292573),(305,8854941594276132552735),(306,1139543211909562401),(307,96217938935946),(308,837765199746654346),(310,11806461178467179749408),(311,11585046203638290464813),(312,4868238865723254535751849076211744),(314,71284395073502714359833636393569165334),(315,1008908580776525857),(316,132504641216558),(317,65588468875105984730939414),(318,123158188507169),(319,864787346461286464),(321,1072123780729744499455922995225),(322,6973711529761297465501),(323,1062220261595949490784665264160),(325,103367400765086945107173401),(326,547204257560530228344279793686),(328,1135030266030391389),(329,86742825904327641916506138),(336,1017910833706164359),(338,37783396492986990186651673),(340,554634920996343352893773594679),(342,1135012671697158205),(344,138553498501209),(345,15100797073),(347,14698619084),(348,1080969473349263407),(349,7870367244415686452791706793541649),(350,1841990940500246534),(352,871585958248666644077842006032),(353,42041297796418856933272514776873041942),(354,837756398619541537),(355,539798075204637204262395568150),(357,132502896582798),(361,132505379463303),(362,139104395853993),(363,871585958248666614391498211360),(364,113648325211661136739237944),(366,16174620817),(369,14765744333),(372,14228750536),(377,859166961513258265664530341919),(380,139103322177696),(382,139103322218696),(383,123709756735648),(386,139103053766856),(388,139104395927756),(389,121510733349021),(390,139103053611165),(391,26297162157928485549760538),(392,98968060395688),(393,1085473625619013777),(394,1139531116342493384),(395,123709890978001),(396,16174973137),(397,284745856257169717222252421142),(398,123709823656081),(399,139104395993293),(400,810744701695393960),(401,299616552599018869327990562838),(412,36573843357968115437871126),(413,37783211944481459865616416),(415,9335137998562219237521),(416,65893357062023359596052636),(417,98967590625448),(418,11806461178465904492561),(420,986399382491603098),(421,2028399433919380983149711151349784),(422,120409946636442),(424,123709890977992),(426,123709890822301),(427,1139543210903273660),(428,132506721984657),(431,1139543211977146528),(433,120409946546333),(435,1824012830304206920),(436,7121285483450149871763),(446,1013430323420323997),(450,1085473625619161248),(451,869298094256513184),(452,846779545021571226),(465,1837523629186318408),(468,139104395944145),(473,14698102926),(474,1139543212446777532),(478,1751918947952836614),(483,1085497817425297579),(484,123709823844564),(485,7121294495597542572193),(488,1769933346462318598),(491,11585573202866460909618),(492,1085487920276807834),(493,1085491219953025224),(494,1008909129190473792),(495,869298094189404320),(496,139103322218705),(497,284755528881373903497283780640),(499,15089702383366206349318),(500,96723400707105666021908512),(502,19647110820264355939172366),(503,1085466477786718353),(504,66499000662538279307149450),(506,15200626076826783178769),(508,132504641331335),(509,105563720646689),(514,96723363809152959758860320),(515,2028369718219765427300904573444102),(518,160949132097927575430135726094),(519,309521584070576445756839034909),(521,4132561611054912176172),(524,14942425704640249831496),(525,1013412731167154326),(527,1085473624679514269),(529,36390740115879210503304710186944684046),(530,72539681540314476992315423),(532,11437499269896189689875),(534,123155771564063),(537,981886983817388059),(547,13758939278),(550,1085495068377850032),(553,2398324453952106733582),(554,1085491219214459040),(555,1139543209292456105),(556,1044959372324159665),(579,299616551934913580619228512281),(581,14698102867),(594,113652309244507547402698829),(596,29319845736435871566266394),(599,12986944724889504055321),(602,113644782990942621395509276),(610,120410080493714),(611,68727329415222),(612,65893947393870761792094364),(617,1135039062660833455),(631,11437526291494759424041),(636,1835225),(648,57123921881760154756759566),(659,515043205641529215043431448602),(663,13557440685),(665,284755528844462396549617623062),(666,132505111371945),(685,1135030266232520860),(688,76170591763467142023053466),(691,309521584070535900715876286496),(707,19647258430245742634549270),(710,33853944681719847509622818),(711,24832065637),(728,34760233285634986286137366),(731,132505111437478),(740,36574286124867380379582496),(752,16980074669),(763,36574175444400737622622240),(784,13959946379),(786,3186787),(789,16913440948),(803,3689794699695275442210),(810,1237131),(816,15089887040847405711394),(817,132506990485649),(820,3547451),(821,1860050425496748082),(822,14499591230488700059682),(823,837768498281513018),(824,3481873),(831,3514649),(836,4612122915974116933661),(837,3383583),(841,3514655),(842,3547423),(845,26576027694),(847,3187043),(852,3350823),(854,19647221500728248306376718),(857,3383599),(861,1139543212044009646),(862,98967590600758),(867,3547447),(868,788217906391654539),(869,3383611),(870,1080969475833340048),(879,3547457),(880,3252579),(882,1974477),(885,123709823385745),(886,215509111463942),(891,711649014735487006),(897,284755528881373903497283764246),(898,3514711),(903,3514715),(906,1080944184179867760),(913,80273610948728),(925,124829265238709666251997271),(929,103371201069098900751310918),(930,3416435),(931,3449203),(937,85766269509660),(940,1135039062660849834),(942,11806208973589243494429),(945,103371201222221288081719318),(946,10134634639),(948,3416445),(949,1950094376806252576),(953,3383667),(957,27808651527870649867649038),(973,80273610948632),(979,105565598990393),(989,2332704912893443004169322554933273),(990,37783396492990289057087520),(1004,4464634531228745654297),(1005,8265010643666361106462),(1020,105562780213279),(1026,864771402066083904),(1027,37783396492986989851140125),(1028,916151799441246122774821748752),(1031,981864992377716826),(1033,1008886590141939808),(1035,1950089428668399638),(1037,86441553801710807428620317),(1041,1135006073687965820),(1044,37783211944479808718872593),(1050,106113543618705),(1054,8892312527760626819165),(1078,86865781137438),(1081,299616249518986732075724759071),(1096,8855148803294063091727),(1101,8855419042361449373723),(1132,13288988811),(1133,11437373169657520209951),(1134,131956428636249),(1135,10551947470165694996502),(1137,13758505102),(1139,3449209),(1140,3088705),(1141,102815008768139),(1143,8264979067335235330075),(1146,105563720450081),(1147,36574286124865180886564896),(1148,2892063),(1149,3088695),(1153,36574286084320138245832736),(1155,14765744338),(1156,37781108803955435071840278),(1161,8855419025868775497821),(1162,720663362090983566),(1163,12618090910408166268950),(1164,6973711486325084610614),(1165,86441553801713007995387935),(1166,132502896591017),(1167,12654984380961251581974),(1170,10551947470165694996494),(1171,1008911880251637793),(1172,284752808613717738307371589654),(1173,123708346867854),(1175,11437526296992653131814),(1176,11806479192865622130736),(1179,2629947),(1180,96718529974000387191210001),(1181,36574249186331140179812377),(1182,16926990841650492131688462),(1183,8154325639884241059904),(1187,19647258394216945615552526),(1188,851266649557827642),(1189,309521584070576447957808676896),(1190,132506252411040),(1191,96218006151322),(1192,80273610948694),(1195,3514721),(1196,2892097),(1198,3449143),(1201,37782916774043986778521632),(1202,309521584070549411513952895005),(1203,3383643),(1205,1085495068646187183),(1206,3416379),(1209,8265136760946588352608),(1210,1134987379708313724),(1211,5973401654),(1217,9298240007366338158752),(1220,720663361620754478),(1221,3383607),(1222,27808651550416138681237526),(1223,215421213946507966182341214239),(1224,1445686270402805782),(1225,2810167),(1228,3449175),(1231,3383639),(1236,8855446083206707806350),(1237,554663030919600013016721448992),(1239,53332287348790),(1241,15033114678),(1243,123158187999289),(1244,1139540460647653546),(1245,87971601817739),(1246,102815075917963),(1250,138554572242991),(1251,1621353595046060072),(1255,102816149790886),(1258,1000285777286429109445917474850),(1259,96217939001494),(1260,13651113095329869389874),(1264,5866762749257175728218),(1265,3416411),(1271,1134992872366907451),(1275,8265123215508995563547),(1276,113643491624268673533354039),(1279,15839125643),(1280,1135030266030686301),(1285,13959807111),(1286,11806208971939372072977),(1287,287236849089221411937397956634),(1288,3039553),(1289,37783211994006760236449824),(1290,37783211921949166198521888),(1291,309520072027714081350872203293),(1292,532537),(1295,869298093920854161),(1296,102816753819802),(1298,76169411027718040785748122),(1300,26296202859679909463449626),(1302,1134993975368638494),(1304,14698487950),(1305,123151745228855),(1307,14698143883),(1308,13959880839),(1309,13651153631026661179442),(1311,4362543159),(1316,916113412467674390415538610231),(1317,87971601760391),(1319,14698463374),(1320,986376289995956359),(1321,139104396001450),(1322,1139540462124204220),(1324,8458391268877788209022059355234330),(1325,139104597450972),(1327,864777997994369054),(1332,309519768837001462063827255318),(1333,309519770017737215563647942678),(1334,139104060407989),(1335,65893393987035604224016527),(1336,103915594293390),(1337,96218677321870),(1339,11585073225236054728730),(1340,14161445043),(1342,132506990543049),(1344,134706013634740),(1348,1013416029702013078),(1350,132506252443864),(1351,67706967170390784734363792),(1352,124255954870343),(1356,1572921),(1357,91819892490375),(1362,36574286205931623916429337),(1363,139104395534385),(1366,13872496542762007986201),(1367,113643639274792352479641625),(1369,111063963394207),(1370,132506252296390),(1371,106115020226720),(1381,139104059367485),(1383,1294359),(1384,14698545350),(1386,648548036309671951),(1391,3925402122354525820595195740100050861515071515),(1397,132505110650929),(1400,29319698112917294823981070),(1401,10551803340134145040406),(1402,86871888756769),(1407,12550758446),(1408,2804242887868810346502),(1409,15168397517),(1410,114362498146449),(1411,104576326557677776622018591),(1412,131953878057007),(1414,26297162157928485549760526),(1415,16926990841650492131721238),(1417,26599578134303431016497166),(1420,53332287078425),(1421,1139516820946149533),(1432,132506252435591),(1434,117269494144196338226946082),(1435,123709823778905),(1436,9298167939323516395550),(1437,10551929453568162258970),(1439,542278793642921171429886263318),(1441,15101288653),(1451,12618469225971206258775),(1453,1585381974309797920),(1460,8043645193034236928064),(1461,596758433233301074223644999712),(1463,981886983818403975),(1467,106114684551229),(1469,299616249518986732073845473305),(1470,2535585955985303265378411156332566),(1471,96768768688297),(1477,309521584070549411513952870417),(1481,12618009843415447429145),(1483,792729753094414482),(1484,102816485294234),(1486,103366643761299),(1487,849303339624973870246088081440),(1488,10552235715936553009183),(1489,106390084357094681826557981),(1490,12765709898993713274909),(1491,139104395952309),(1493,11745443975),(1498,544755278406032920444406988938),(1499,1085473625686147217),(1501,1666526483470770226),(1503,11806564761258609205280),(1505,986394433816969373),(1507,1819479540909793286),(1508,5756041752418271895585),(1510,284755528844466903997535723542),(1517,102815746965650),(1518,29319845686869884500394006),(1522,106115422855322),(1524,139104395993248),(1525,9298140877039728304144),(1526,11806479192865622130720),(1527,11806479192865622065184),(1528,139100771688618),(1529,103366643843242),(1530,1139543211641249949),(1531,139102986281117),(1532,131954280759343),(1533,29319808829438023770046493),(1537,1008893188419747873),(1538,981851245260775511),(1539,96218006151315),(1541,1932097572362125344),(1543,139104395690157),(1544,87421711761553),(1546,138554573078747),(1547,87971601793169),(1550,777520038599202472565867233302),(1552,16443465941),(1554,12619041168280206852168),(1555,96768768483463),(1558,1540347076943732806),(1559,13960298697),(1560,37783396492999085485949016),(1561,1008927827197239452),(1562,206716307021912),(1563,1022573837773095336522956595222),(1564,123158187483167),(1565,10551929453568162258958),(1566,113948932862178003679641687),(1570,13288718411),(1571,132506990420137),(1574,12987052816778589241376),(1575,9297870645118764507166),(1578,8265136746105329164432),(1580,19647258443765338347929626),(1581,9298023808193931870364),(1582,9298023808193931911324),(1583,19647110851798349893599254),(1584,98416425255046),(1586,788210208669253766),(1588,11806208973588706598929),(1589,132504641462431),(1590,119852807479319),(1594,544759813427198308464242081834),(1596,111829918476942290041921591),(1597,810742502202146832),(1598,11437499272096421175334),(1599,37783211921949165929889821),(1603,13959946375),(1604,68312352435422230622732334),(1605,916151799441142539984130727986),(1608,12617969311018801094687),(1610,806240551976616082),(1613,26296202859679909463449614),(1615,711622073411887134),(1617,981886976972283931),(1622,12987052816778924843040),(1624,810742502202261534),(1627,864790096045736000),(1628,6936818032266620067982),(1629,36574286124867380446691360),(1630,986399381686542483),(1634,1135026963334570077),(1635,8264857502583775559738),(1639,119853277724761),(1640,8265123232005697019962),(1641,139104396050608),(1644,1013430876934512797),(1645,1134986279055695888),(1651,124258371461295),(1655,9298172442926029996188),(1658,8892141388779454971934),(1660,869290946961080462),(1664,139104597450940),(1665,139104597450813),(1670,139104395731113),(1671,131951998918686),(1675,14698545294),(1677,123708615549073),(1678,102260554784826),(1680,15033114711),(1681,105559089668160),(1683,1835097),(1684,916141521358084541188770512926),(1686,111829881506892948957519927),(1698,106394770266938567907999776),(1702,98967590600824),(1703,103371422700243763445039126),(1710,102258943934521),(1714,86867391995934),(1715,309521584070549423607439925273),(1716,124806650757288),(1718,1135039055613829232),(1720,729142),(1721,13557424263),(1722,990912328102273181),(1724,103367622207080622914215958),(1726,986394431937814670),(1730,132506722246832),(1732,106114617524393),(1735,11437499272096421175318),(1737,846779546028318867),(1738,1008911880251736097),(1740,3039519),(1741,1008911880251441185),(1744,1085495066498539680),(1745,3691241495),(1746,1008905284121591904),(1748,85771571437601),(1751,102265185058839),(1752,123155906691105),(1753,105563719933982),(1755,1139535513248047272),(1756,11437373169657520111647),(1759,14698078355),(1760,123158188392481),(1763,94911671369464737698267180),(1764,96718677800160054364004384),(1769,1085463728873529489),(1773,1013416029702013070),(1774,8043428983966091583535),(1776,11806208971939439173661),(1777,309521584070549423609117614102),(1780,139104395583657),(1781,123617129618052973334986786),(1785,1013413282802032797),(1787,981886981401468955),(1788,102261091672122),(1789,1134992876058189917),(1790,284754017687192385712879280150),(1791,13959831687),(1792,788217906391629969),(1795,554644893711891847116704972826),(1798,14765744275),(1799,711654507393851420),(1802,106115422740637),(1803,76169411027715291604025498),(1809,132505849667754),(1811,139104395591849),(1812,9298140877039728304161),(1813,1080949679992872993),(1817,96217939009675),(1818,74051171000361621890990112),(1819,3579439765654531617179110517549393493321203744),(1823,12765583798204147130397),(1824,284753715345052498618726211606),(1825,708167595791243854139286085654),(1827,16107110447),(1830,131948912320601),(1831,1080949678985830433),(1833,131956428505135),(1834,986394433817034909),(1836,123709018407072),(1837,12482977850),(1839,132506252279968),(1841,981863889644036127),(1842,981871589849776161),(1845,1080950782457413665),(1855,1425521),(1857,11585118260681968443421),(1861,14697603155),(1862,123157785288762),(1864,981871590654828571),(1865,12987016787981636984849),(1866,1135039057291722886),(1867,1013428676904624273),(1868,1008911882129981473),(1871,2535600816706162261670369016897568),(1872,14698561690),(1874,9298023790046486437952),(1875,309521584070576447957741568032),(1877,132502896590993),(1880,14698004615),(1881,26297162157915291007500302),(1882,76473561115163589048770715),(1883,788217355763269766),(1885,11585253399457786454071),(1888,85771571175457),(1891,1080943082922844193),(1892,8855279415932480438384),(1893,1013416029701914758),(1895,87421510402183),(1896,445875056015392774),(1898,27808651527885493341773846),(1899,981871586695659553),(1900,105563720744993),(1903,215419400557778545337688121373),(1910,175926222913568),(1912,6899875013319594303622),(1919,132504104607790),(1923,284752505349182113926925770778),(1930,1400667868462891030),(1932,9335043399330343157917),(1933,9335043399328665428125),(1934,12765664862997775466522),(1935,132503030800430),(1936,11621840609843316252698),(1937,225331384312115152915699851293),(1938,93469629595694),(1939,105558955261975),(1940,8053776407),(1942,11437499272096353927190),(1944,1139534415279677597),(1945,27506087995559712257204238),(1946,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522839 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c05a802300d9 0x121416f8bb700fa 0x2dc0758e2b010e 0x21405585e90356) (w 0x8e2b181b9005e 0x1f464389151009 0x36c43b8087090a 0x17a40e881ab0046)) (q (w 0x6e401780850156 0x5471440238ac6 0x3c27480ad190e 0x3d4090813f00ae) (w 0x35f40d381a50f0e 0x158c6e089bb039e 0x2a92036c1ab1b52 0x36fc3c8878719b6))) (q (q (w 0x31ec0d182db1c4e 0x3c076813f00ae 0x107c00b806d0126 0x36a43c680b71376) (w 0x17a404280231b82 0x73c0dc802f0156 0x9da011c5630356 0x1ed43d4837303a6)) (q (w 0xf4c0be87b31c52 0x5c16d8e271b7e 0x107c02b800d0346 0x1e6c3d780ed027e) (w 0x26ec05b80230ac6 0xbe05585e90356 0x38a4036cd210159 0x5402b80170242)))) (q (q (q (w 0x28e40d287a901ea 0xbc0498a511496 0x5601185630356 0x54017cc0704cd) (w 0x158c6d881ab1376 0x9fc05540159b52 0xda03ec8770bd2 0x2160118563002a)) (q (w 0xde2b18023006d 0x3ae42b81bf0fbd 0x43e3fa81bf10f9 0x47628d864f1671) (w 0xbbc19e80f9161d 0x29dc49b826c82af 0x37e424387a082fb 0xc340bb41a790ce))) (q (q (w 0x4e442b4177875a 0x8c3cb41b990de 0x1f5400f87ce838b 0x13bc3238610803f) (w 0x1e4c0de87f48397 0x7043e141bd916a 0x217a0e0cec10f06 0x43c45a40eb81d6)) (q (w 0x73e6e980aa821f 0x2aa077c0ef0e29 0x22405541d19d56 0x8a616880aa844f) (w 0x159423283f31251 0x6c066422f88d2 0x24a464885710802 0x28a464d80430212))))) (q (q (q (q (w 0x236c36289570e0a 0x1cbc4e3404385de 0x5b40b78a76819b 0x1b0433f896d0236) (w 0x227208dcd8f0d8a 0x1f2443788a90d12 0x246c6cc8a4882db 0x9161b3872682df)) (q (w 0x21c2133c917114d 0x11a45b540018002 0x9de1bd856684e7 0x162c16387ff0025) (w 0x63410885010272 0x4e24e8703179a 0xa1c257843d0085 0x21746c786c512ae))) (q (q (w 0x4c406889f108e 0x10e48f89168027 0x378c38383dd0505 0x63213fc89d1a9e) (w 0x211c3ee883f1d22 0x2abc454428381e6 0xaae3838761122e 0x136a163c52107c5)) (q (w 0x239c4ae899900b6 0x1b742348c0a80b7 0x2174535886885a3 0x1f74720883e85b7) (w 0xbd667380aa85db 0x88c180c2170d4d 0xd3e477889c864f 0x45a1aec12115e1)))) (q (q (q (w 0x1fec1f182c70a36 0x99a08bc4e7108e 0x1d8c133c99900b6 0x19402843939332) (w 0x42424e8139117e 0x26cc0bd84e709ca 0x45c4294065846e 0x37241f488a8822f)) (q (w 0xe4c453886f0db6 0x8de11b81091c82 0x32c21d8c0531145 0x424796440b974e) (w 0xcec1bd88028823 0xcee2738619058e 0xac43f9810916f9 0x1fba20fc9b309ce))) (q (q (w 0x1f843f98db30bee 0x10c60848e408857 0x160a1e8c3d10dd9 0x3cc3df443586aa) (w 0x10de1bd880702fa 0x219a21dc619141d 0x30ea11ec83f047a 0x30d445f4185830a)) (q (w 0x110e1bc817c887f 0xcfc540820f05c1 0x176460781711a02 0xf0c5538d4c867f) (w 0xcfc1b983ad075e 0x2fd45368d68875f 0x23441bd8a76888b 0x1ea2224c87b10a6)))))) (q (q (q (q (q (w 0x5f2225c86f036e 0x368c587444f86f6 0x21040ab87a288a3 0x333c1a3856688bb) (w 0x1d2a1a3c8a70f52 0x389c30782af0ed6 0x193c222861706e6 0xf8c28d8cd114b6)) (q (w 0x1ffc42b885f1d1a 0x11424e85850bb2 0x1dec565829288c3 0x1562149c139124a) (w 0x193c3bb84d111c6 0xdcc1bc833f1a02 0xa5c14d807518b2 0x2ac2ec829300de))) (q (q (w 0x2d5c22f42938272 0x1a3c21384691332 0x4e44928f3315e2 0x3474133446b893a) (w 0x20fc1f481090db6 0x11b6022885710ce 0x1af428d8bf70f7d 0x26cc08b83e317f6)) (q (w 0x1340fa82ef1092 0x37a434d86e10432 0x45e24e85ed051e 0x21c443d84e7046d) (w 0x127408b82931082 0xc2417e8a8c822f 0x45c240831f14fa 0x45e2ec804508da)))) (q (q (q (w 0x139c17783371c0d 0x149c23241f59366 0xd141bb89d48527 0x1b7c1de82170576) (w 0x31343bf872100e2 0x1bc1498469090a 0x1fec080810708d6 0x10c472088491096)) (q (w 0x127409c818f03ea 0xd1627384308577 0x217c1bbce8d058d 0x378a1dec0450ffe) (w 0x1143d08d5d1b5e 0x215c4348867031e 0x246c022446b822e 0x214c22486d10d26))) (q (q (w 0xcdc514446d8272 0xaec21b885505de 0x21f215dc49d0272 0x11415d884102de) (w 0x5c08b846b08da 0x2fbc4748630822f 0x181c30182af0b5e 0x2bac318416f8c32)) (q (w 0x1db436f88e717de 0x5bc2e7863f0ee2 0x1120b7c61906f6 0x229c42e8237180a) (w 0x45e00b8117108e 0x8de2ec84450d75 0x63c0d58be904c9 0xdec21d4265822e))))) (q (q (q (q (w 0x3ac6cd810f069e 0x3ae0df80b1031e 0x23d43d0851b10e5 0x6dc13280eb0afe) (w 0x121422580b10356 0x45c05b818f0ff2 0x1bc1f98eb281d7 0x3c74213846308be)) (q (w 0x6e442b887b05e6 0x1214225849d01d6 0x2c405b81090ff2 0x213a075c017022e) (w 0x112087c0eb025e 0x78c375411789ce 0x217a0dfc553025f 0x3a3443387a70bee))) (q (q (w 0x134312806484cb 0x22cc022849d0862 0x17a4032c85305de 0x11215dc10f04ca) (w 0x17dc424443780a6 0x286402281f50862 0x43c13281390576 0x10dc42341f5831e)) (q (w 0x7d445388a3113a 0x2a6422841f581d6 0x219c429813905de 0x8427583d08577) (w 0x324409b813309be 0x127459d81091b72 0x1a2c4c5899f008a 0x1ffc15f83c50dae)))) (q (q (q (w 0x10cc28d812e8267 0x1274084830f131a 0x119421383f3008a 0x1e0424180891a36) (w 0x1e9c2f480ab0266 0x7d408782bb107e 0x14a40808b00825f 0x259c02088df1e3a)) (q (w 0x1c436b86d90d16 0xde43568c6900e6 0x3cc15f87bf008a 0xaec19b81670ff6) (w 0x2c02099c5e90272 0x259c0208f1d0a52 0x1c436b86d90202 0x1ab46f0858700e6))) (q (q (w 0x1dfc3df82bf06f2 0x3c1c09c87fb01e6 0x4e42f48133008a 0xa4c18789768083) (w 0x24ac02283f3093a 0x120c2f480ab0112 0x43c09781390082 0x31b46c7404183ea)) (q (w 0xafc1e286d71316 0x1ea2038c8471146 0x24ac02283f31276 0x2ac03887870112) (w 0x228c42383370bd2 0x7d4020885d114e 0x1c661c804181d6 0x119427083f70869))))))) (q (q (q (q (q (q (w 0xfec24180890526 0x1e8409c85e90156 0x63c24e87af1c1e 0x6c405881ab01d6) (w 0x1ea40388041036e 0x1172020c041036e 0xfea038c8570372 0x2ac213827d1a36)) (q (w 0x2dc17985e91e3a 0x21ec43b80710162 0x10443781b910ae 0x10600b80eb031e) (w 0x1eba038c26510c5 0x11a41ae407382ae 0x1122075ceb100de 0x32c09083a91e42))) (q (q (w 0x3643e9830b0692 0x22cc17780450212 0x10bc064886710a6 0x1a3c5d041018082) (w 0x114084805b167e 0x43e2178e8d107e 0x4be1d483050195 0xbbc19b81211451)) (q (w 0xdec15688550692 0x252c0bf88548267 0x4ce099813789ce 0x32c02a80eb0a29) (w 0x11409984e70a36 0x10bc064810f025e 0x29a2075c1010082 0x4bc02288b50212)))) (q (q (q (w 0x3ac42f8849136e 0x3ae020842f0192 0x146403784970845 0x1f4c18581491462) (w 0x146c022810901b2 0x39fc6b9872300aa 0x214c45988c905de 0x366004842f10ce)) (q (w 0x28c2080c10900b5 0x1efc0c8830500de 0x213c61888550a92 0x1c6c34a8101107e) (w 0x1142738cad0e42 0x17a413141018a36 0x4ce6b980ab021f 0x406217810100aa))) (q (q (w 0x3b7c53489730f95 0x35cc02a80450212 0x26dc17785e90156 0x40442f88af1092) (w 0x10421780eb01b2 0x63c00040d9802e 0xf6a06cc01701b2 0x308475a40eb8192)) (q (w 0xbe41e4851507e2 0x406004842f0a7a 0x59e1a88317185d 0x32c02a84810265) (w 0x10406c842f02ce 0x35cc73f88768267 0x59c09d88051662 0x364099842f0012))))) (q (q (q (q (w 0x37a46d240d98082 0x117a099cba717ea 0x36209dc3f708fe 0x1fe20d8c18f04fa) (w 0x1ea082c1ab020a 0x6dc21780551ae6 0x63c76c853f020a 0x1ee02080d90362)) (q (w 0x10bc02a8d731cfd 0x3b6429f810510ee 0x10406c81b1031e 0x1064066404180f6) (w 0x1d8462686310812 0xfea03dc4e70e42 0x112066c1ab0dd6 0x40206cc7ff06ee))) (q (q (w 0x14fc0604101856e 0x41659b816e8183 0x313428d84690195 0x48459f416f995a) (w 0xf9c1d141938326 0x8c40f883268363 0xbbc6c781310656 0x64e47c8192836f)) (q (w 0x1bc41ff84971849 0xf9c3df83491d42 0x6540c881070242 0x1c5c34a899f032e) (w 0x114217816f0e42 0x158c4d988530ff6 0xc542078854820f 0x4640af80dd0f7e)))) (q (q (q (w 0x293c1d98a3107fa 0x26cc083806f085e 0x158c004818f10a6 0x10f41b38bc681bb) (w 0x15b424c84010042 0x2c4c21f84dd0ae2 0x2c4c745856c820f 0x1854090848a8233)) (q (w 0x81414c858506c2 0x348408c415f8156 0x158c61d868b0e2e 0x64606e80450212) (w 0x48402a851b17b9 0x345c1d983fd08d2 0x644037842f149e 0x37602280dd0212))) (q (q (w 0x125c2178167120d 0x2bcc347899909b6 0x3cc56789770f7e 0x19b20c8c18f1092) (w 0x1a9453b87cb06fe 0x146411181210292 0x2c4c26e84970042 0x2664346896d0212)) (q (w 0x2574208823103e2 0xbbc64d8c3b0d1e 0xf5c28c40219156 0x184c30884970b0a) (w 0x18bc0104149885e 0xc1c00488b31026 0x5240b382ef1936 0x57c1478d7300aa)))))) (q (q (q (q (q (w 0x25b43a2895d0822 0xbbc61d868d0d1e 0x25b47414021885e 0xc2c34688b50f96) (w 0x15459d8167060a 0xecc51883fd0242 0x10bc010806f149e 0x11406e819105de)) (q (w 0x139c0c94021802e 0xfc206ec42f02de 0x2d0c0b382b719b2 0x63c21780dd10be) (w 0x11441f81090012 0xd82010c02110ce 0x884200843d0362 0x13742b88cad0532))) (q (q (w 0x25744cc87170822 0x1a3c345849912da 0x42461d8b130d1a 0x41a0afc4e705de) (w 0x266438b84110462 0x1a3c34588e712ba 0xbbc0848c3b127a 0x1b144ab8e92820f)) (q (w 0x4c409a81b700f2 0x6c78a832a80f3 0x239c55640198032 0x2c4c49e868f0c1a) (w 0x6e19e81091876 0x1da41c0826f0c7d 0x24f43468deb12da 0x1d145dd4131832e)))) (q (q (q (w 0x65c098868d0e52 0x2b3c720413185de 0x158c0c789b3108e 0x228c1a288c8826b) (w 0xec03c8b3a8323 0x10c40378019101a 0x661778109020e 0x640bd84e700c9)) (q (w 0x11409a81910bd2 0x1cc46440198ac6 0x22a430c88a68077 0x8400c40658c22) (w 0x267c1fa87808033 0x12744a48c91143e 0xeec022823d01b2 0x20fc42e8563031e))) (q (q (w 0x3a3443185e90156 0x5c2b180210032 0x211c56782ec8033 0x1142b1818f1366) (w 0x1ea419e801280e7 0x2a46fb813909ce 0x4e0848563059e 0x1c1423283f30e85)) (q (w 0xcac3c386c5090a 0x57c037829d00ea 0x10c4406889f114e 0x1e61778109031e) (w 0x1aec686883d1ad1 0x127420f8ed5043e 0x2ac03c817b09ce 0x4242b1818f0026))))) (q (q (q (q (w 0x114010801900e6 0x14d45d3866e8027 0x146c38b857108d2 0x245c381821f133e) (w 0x4c42e8e8d05b6 0x8402280730212 0xc8a009c0190ac6 0x1ea445480198c32)) (q (w 0x4c00b4073914e 0x1e614d83608027 0x218a054c619034d 0x84427889b0076) (w 0x1e7a01dc0ab0bd2 0x2a34022851b16f6 0x214c42488471946 0x3a437540d98176))) (q (q (w 0x1bc03a81e50f0e 0x242424081310f92 0x229c454889d0c32 0x41e177880d113e) (w 0x29dc63c863b1169 0x146c4b68745151a 0x246c76a84e10d1a 0x41c09c849d0862)) (q (w 0x366472141078212 0x5c430b82df0c22 0x1aec2c28db70c96 0x42408385d91a1a) (w 0xec06c82ef0156 0x41e02280210026 0x4c643481ad0f41 0x2e9a09ac85d093a)))) (q (q (q (w 0x17643378a7d05fa 0x14d40228135043e 0x41c433885f0902 0x4c010803b01b2) (w 0xa0c3cf403b802e 0x3664298849008a 0xcf46c786c70555 0x41e08487a909da)) (q (w 0xeac2a981870375 0x55c090843303ca 0x229c44e81070f52 0x10e425b8244820f) (w 0x3b5420185890432 0x10c4187804d042a 0x4240838139093a 0xec147804505de))) (q (q (w 0x840c7801301b2 0xeac2a9864c8077 0x6b4219861710d2 0x12743d0818d154a) (w 0x219c42e885f008a 0x8400980d90076 0x217a009c017031e 0xadc17f4021858a)) (q (w 0x1360d5803b9686 0x1c5400a80831d61 0x1342f480bf115e 0x5605580130012) (w 0x14843808a591195 0x146c46e88af122e 0x1e340da87ae8107 0x21cc28d8083063a)))))))) (q (q (q (q (q (q (q (w 0x218c464889b1146 0x2dc08480150bd2 0x5605580130162 0x6ac1ea82cd1b61) (w 0xc2c09d8db081b3 0x35cc02a825b085e 0x54009818f085e 0x2272083c013009a)) (q (w 0x264c48b41359dae 0x3641968d2711b6 0x2c4084818f026a 0x63c01080b705de) (w 0x4d608380150026 0x22418e848301d1 0xc0c13581f28113 0xd8458380470462))) (q (q (w 0x278c0cc8d8f14ee 0x162434a86c70cd2 0x245c2d887070e02 0x2c408484e104f6) (w 0x11e09c80b705de 0x31a074c1ab0301 0x15f4074851b10e6 0x2dc05881ab008e)) (q (w 0x6d43d04047851e 0x11c73140c78f02 0x5404480c7020e 0x5600981350356) (w 0x12141ac859b15a1 0x1d414c818a808f 0x1e2430c8c750242 0x27c0de830b0692)))) (q (q (q (w 0x4bc0238c03010a 0x63c21782050192 0x2dc17780b10212 0x11e00a80130156) (w 0x1a4c4b680790331 0xf3203cc6c50d82 0xcb414c829d0a22 0x1e603c8d8f0822)) (q (w 0x63c09c8ed7069d 0x4240d580788113 0x22405b82ef0162 0x4c00a80ab05be) (w 0x63c6d84047808e 0x1f4a023c0470026 0x36841d385af05b2 0x94c6c48321043e))) (q (q (w 0x25b453b835b0246 0x363c01986c10ec2 0xf4c55b832d06e6 0xbbc02382cf01b2) (w 0x2dc08481ab031e 0x8400a80130162 0x2b2010c013031e 0xb7c28d8e650272)) (q (w 0x253404e857f09c2 0x4240d5818f0902 0x4c02680b70162 0x272019c021002a) (w 0x6ac063804785be 0x4c00a80210066 0x25ac04c4013802e 0xd4415b8e97082e))))) (q (q (q (q (w 0x345c56880cb0a76 0x5624080091662 0x860858ed11a59 0x2624603824f1565) (w 0x36fc0d140338156 0x93c527404d82a6 0x1340ff8a4b0126 0x10bc019828f040a)) (q (w 0xd6a019c00909fe 0x94c151866916ee 0x5bc0cd89a90e42 0x1fcc02286f700aa) (w 0x17a4055803f023e 0x1fa43ef80090fde 0x80a03cc42f0026 0x2261d4812f0bb2))) (q (q (w 0x22400b82ef00f1 0x1e601980130fbe 0x154273851b1861 0x2ac08f87f3008a) (w 0x4c00b87ef0bd2 0x1dcc0a4409f885e 0x5bc39087170cd2 0xbbc02287f3145a)) (q (w 0x4c3f880130fbe 0xcc03c80130fd2 0x2ac01f81a880f3 0x1fa400b87ef0bd2) (w 0xc8201fc0130fce 0xb3c1ea8ab708ae 0x47412c40c78d76 0x31c6868db7008a)))) (q (q (q (w 0x17643f387e90fae 0x87c3f880130fe6 0xb1a01fc013007e 0x327c1f140d989ce) (w 0x4c3f387d7008a 0x1e401f8b390fe2 0xba01fc0130fd2 0x3c6a074c94f1c66)) (q (w 0x12741f182710a36 0x22bc46e88151146 0x11407480ab0bd2 0xfc03c8017020f) (w 0x176405c80c6823b 0x31e08e80b9843e 0x3adc310898313fd 0xf8a08ecc07023e))) (q (q (w 0x228c29080451c9a 0x17a445788cb102a 0x48e00b811d0156 0xb3c67c82cb00b1) (w 0x1b945da4059812e 0x4fc60b81a301a2 0x146c66289bb12ea 0x22a441082b107c6)) (q (w 0x203c0f780d8825f 0xa3403941358e46 0x34437282db176a 0x305c0d18d2701ea) (w 0x1144dd8135027e 0x5ec20787c880e7 0x362068c85d114e 0xbbc0b987d30f72)))))) (q (q (q (q (q (w 0x2804068849d077a 0x1e4097804500e6 0xaa2039c03f008a 0x22d4068c8b3093a) (w 0x114039812f913a 0x1e40638123002e 0x19a460e4073807e 0x3c7416b41398d8e)) (q (w 0xbbc09c87110e42 0x11a409084271356 0x11407a81a508ce 0x292c04980311472) (w 0x5c02c80ab00e6 0x31c01f80790246 0x4c01987dc807f 0x41c0914073807e))) (q (q (w 0x1e600987dd002e 0x31e29089af07c5 0x21243fd80b910aa 0x1140398079108e) (w 0x19201fc017007e 0x7aa032c2ef1a5a 0x1542a483050276 0xfc2f480ab1ae6)) (q (w 0x27c3fa4073885e 0x4c3f787e900e6 0x1edc0f081a880e7 0x1fcc24e84e717f6) (w 0x1f9c00987df008a 0xfc00987e900e6 0x1e60498eb080e7 0x25c6b989a900a9)))) (q (q (q (w 0x1e438a409f885e 0x27c05585e901c2 0xfc03981db0012 0x37e41f18044820f) (w 0x48e3ff885d19a2 0x229c3d4833d0365 0x2e4c71f87948273 0x267c4b38139093a)) (q (w 0x45439087170d8e 0x76c09180451a4e 0x11208ac03f03ae 0x75c08a88dd02d2) (w 0x1ee41f14115807e 0x41c08a41238f92 0x27c73f410780e6 0x9fa04fc8af03b6))) (q (q (w 0x349c4598a3301fa 0x27c3d583bb008a 0x5c01f8073020e 0x1c5c2c2866a80e7) (w 0x146c2b686bb0c2e 0x2e9c273824d1a02 0xbbc6588045074a 0x87c3f987f11a1a)) (q (w 0x27e00987df00e6 0x1fd43f98acf0031 0xf8a00cc7970fe2 0x643ef410789d2) (w 0x12a00cc013013e 0xb3c1d28cd3012e 0x2a2025c6bb049a 0x21a43e088670a62))))) (q (q (q (q (w 0x1ed414588a8813f 0x193c61983b48153 0x12c6db85990112 0x12e10f85d91a1a) (w 0xff42d28c650409 0x15840a9819d149e 0x45621780090dca 0xa1c36281830271)) (q (w 0x27c0228d270246 0x12c08a8cc5002e 0x1cc00c803f03ae 0x27e25a87d28033) (w 0x12e009804b0fd1 0x1140e188fb155d 0x22d400b88b31466 0x1fa40eb87ab0096))) (q (q (w 0x4c01f80730032 0x2c6c2a98f188033 0x241f8404b83be 0x2dbc7654073885e) (w 0xb8c08041159bb6 0xcf402141018a7a 0x1e5c2708045159e 0x4c3f887df05f2)) (q (w 0x4c3f981010fce 0x1e5c55280448203 0x404516803b0fce 0xee00987f10fe6) (w 0x1ce217816700e5 0x1eea080c03b03ca 0x1145678d650236 0x1fcc3cb833d0fbe)))) (q (q (q (w 0x4043f38e910026 0x1fc401d81e50f6e 0x40600987df0032 0x24c05585e901dd) (w 0x12c08a80e9011a 0x12e00b81df0066 0x35b44518aa50f5d 0x2ac046c5e91192)) (q (w 0xcc022804b023a 0x8aa025c01703be 0x97405540ef851e 0x2661478098822b) (w 0x9a208ec2a70155 0xa3c1704139851e 0x25e04b80aa8293 0x2aa0abc2c90155))) (q (q (w 0x29cc055415f94e2 0x5c64e780aa82d3 0x2aa0b9cb7f0155 0x2e5c055418399ea) (w 0x6364eb80aa830f 0x8120c7cd930155 0xa3c35d4191851e 0x65677880aa8327)) (q (w 0x2aa0cccc270155 0x2c055419b9c02 0x67614280aa8017 0x2aa0d4c3850155) (w 0x67c055405f80be 0x6b648e80aa833f 0x2aa0d8cbab0155 0x325405541b398d6))))))) (q (q (q (q (q (q (w 0x6de1e580aa836b 0x2aa027c28f009d 0x1b24055411f823e 0x6ee26980aa8373) (w 0x2aa0dece170155 0x17405540bd817a 0x4a609480aa80bb 0x2aa0e1c8d90155)) (q (w 0x3adc05540918122 0x5060a080aa83c3 0x2aa0f5cd890155 0x37a4055402f805e) (w 0x7ce14783ae83df 0x8da02cc0590155 0xa3c19f41f5851e 0x8166b980aa8407))) (q (q (w 0x2aa074c0e90155 0x28b463c40ab8266 0xa240bc83b68267 0x2edc55b80b50c0e) (w 0x21c60b848505be 0x4c0e287e8816b 0x6ac07441798032 0xcc0bc41c58032)) (q (w 0x5e2019c0190356 0x20c05641c5838a 0x305c41a812101ea 0x218c45788dd010a) (w 0x6405881ab1146 0x17a40bc80170066 0x2d40424083838a 0x2e4058812f0356)))) (q (q (q (w 0xcc04180190356 0x1eba00cc179002e 0x8e2f488af0046 0x6ac0d187650349) (w 0x161469680168067 0x17c04481108107 0x2b600c80130fba 0x2c6441484c7002d)) (q (w 0x20fc42a83831092 0x1dfc0eb80ad0f7e 0x2dc01f879f03b6 0x2b600c80130fba) (w 0x1fec00b810700ad 0x2b442385230f3e 0xfc0eb87bf1092 0x6400987dd016e))) (q (q (w 0x4040d5803a8033 0x12c00c403b8032 0x16dc72c403f8076 0x164643853501de) (w 0x6600c81df0902 0x17a01dc03b007e 0xec3ee884f0bd2 0x4c3ee80190026)) (q (w 0x267c61640138076 0x293c38b831507e6 0x139c217816f1462 0x9cc62640198126) (w 0x255c0b7403b89ce 0x1d740bf86dd1402 0xfe19b87d513de 0x12e04b81450765))))) (q (q (q (q (w 0x15a015c02b1e61 0x25c04740599e4e 0x23a056c1ab0902 0x3c9c6c740b58906) (w 0x1b2c75d818c8173 0x2fb453486d701ea 0x4c74c40ef86f6 0x1bc1f98c448203)) (q (w 0x259c0cb84df0a06 0x1c8438b8695133e 0x104c365826e820f 0xcd407e881682f3) (w 0x5fe05487b50e0e 0x29a20cbc0871b81 0x68a0e2c33501fa 0x1c442b41d781ea))) (q (q (w 0x139c21540718026 0xeca10ac7f30fd2 0x85404b81e102a6 0x24217820500ae) (w 0x3c9c117853282a7 0x139c1f18a990f46 0x200c43d887110de 0xec44534223812e)) (q (w 0x50632a81408457 0x1b1438282750115 0x4fc0c680f51b1e 0xbc0f081d501c2) (w 0x15c54c8d270282 0x8ac44e408b823e 0xde42fc814c827f 0x23743e9824b0186)))) (q (q (q (w 0x4fc24e8013022e 0x14c3e940c380ae 0x1274061827117f6 0x110a029c057027e) (w 0x14c45987cb0486 0x15c10a82230116 0x4c020807102a6 0x10bc10280c080a7)) (q (w 0x359456782c280e3 0x22e3f980570aa6 0x1fd40998a111b91 0x1c43f3849d0116) (w 0x1eda045c7f300ae 0x22c0398e910886 0x1fcc52f87df0fc2 0x1ce02980130082))) (q (q (w 0xbe0ec81b9005d 0x10bc08f816700a9 0xafc36d8eec8117 0x77407e878104ce) (w 0x15c0748e5b0f42 0x22c431801310ae 0x37f2061c05300e6 0x22c276886f0236)) (q (w 0x71c3d18f270f86 0x15c43d807d03b2 0x46e0ec837c80fb 0xc6a08fc91f1af1) (w 0x4fe3d487c901fa 0x6343ca81210885 0x35e20a0c0f501fa 0x5d436287950e0a)))))) (q (q (q (q (q (w 0x4fe09f81411b1e 0x4fc3e9809502e9 0x1f40458a3f005e 0x14c00980730186) (w 0x4c13e802f80ae 0x74c3a380f680a7 0x1fcc3fa813306f6 0x1cc2a980cc80e7)) (q (w 0x297c05880710fce 0x14c76c87e10fe6 0xbc00980410fbe 0xbe01781ab01d2) (w 0x15c029c9590075 0x1fd4038c5d907d2 0x1fcc52f811704ee 0x4c02087e10fbe))) (q (q (w 0x176402983e880e7 0x15c27382770fea 0x1fa43f087f314be 0x102a029c7e9006e) (w 0x1f610f855303de 0x12dc27a844102f1 0x9dc5098a150dae 0x1fd45168dc906f6)) (q (w 0x1fcc2f6879700fa 0x8046e3407d85de 0x85c35386af04a2 0x1b2c497801d0117) (w 0x1b5c09581271316 0xde43ae817502fa 0x1f5c3f9807d0f6e 0x9e472c407d85de)))) (q (q (q (w 0x6ac08980958926 0x1f7c3f0805300fa 0x4c02087f314be 0x32c42e4053805e) (w 0x23dc28d852108d2 0x217c6fc81a700fb 0x186400987a710ce 0x215c3d3807110d2)) (q (w 0xbc009885f10ce 0x146c71a8d008187 0x32dc02b8ba7075a 0x2e2065c21f03de) (w 0x139c31a87610d8e 0x32c43e80570c32 0x94205cc87b1532 0xdcc11980490602))) (q (q (w 0x42c0818c7d0c6e 0x1b1c33488e71a02 0x1c5c38d8617186e 0x146c2b685c90e42) (w 0x32dc02b8ba709ce 0x200c177821f03de 0x21f475287bc8197 0x21c405c8a990196)) (q (w 0x30c017801310f6 0x2ac0d9830c8173 0x5fa055c33700e2 0xbbc27382770096) (w 0x38dc13b404b866e 0x12c45a8dc90197 0xcdc17780ab00ae 0x42c081808a8097))))) (q (q (q (q (w 0x1b2c1bc81750092 0x15c40887cb1316 0xbbc1f480710dae 0x3140454071866e) (w 0x363c02481f1003a 0x1b5c4c586cb18fa 0xab4045c26d02fa 0x4c19b804b00e2)) (q (w 0x14c06182ef005e 0x6cc0bb404b8172 0x1c610f81ef1a9a 0x2ae51f80ef11a1) (w 0xaf4072407180e2 0x40c36587730092 0xf040ba86d70216 0xbec51f837905de))) (q (q (w 0x87c0f78d4d1132 0x2ac3e9881d0c72 0x30c05c804b00e2 0x182025c053005e) (w 0x8a40e7819b0332 0x12c06d81ab1b82 0x12e029802f0026 0x15c30c8aa510b9)) (q (w 0xac43487a10236 0x219c0258053005e 0x217472d873a80c3 0x2e9c096851b07c2) (w 0xfa433786d700ae 0x12c017821f03de 0x1c6009885710ce 0xab44348e5b0acd)))) (q (q (q (w 0x215c3d3806100e2 0x21ba030c01310ce 0x16443e87a31bc6 0x47a02cca9910f6) (w 0x1c63da88a901fa 0x113c534812103ad 0x1eca055c1d900e2 0x2ac05cc8d1038a)) (q (w 0x2a6408d805700b2 0x10c49f402b8056 0x3c9c65b84ed174e 0x10e10f86390f46) (w 0x1b5c4c581411b1d 0xd7c0e3804307d2 0xc7c0f7830900ae 0x2aba055c02b0ac6))) (q (q (w 0x2a643d18f2704ae 0x22a061c87d00ae 0x2ac15680c3066e 0x12c030802b05de) (w 0x22e009802f00a6 0x5d43d980fd1131 0x22c43d802b0fa6 0xbc029804b00c2)) (q (w 0x22c43d8a3f0026 0x14c02580ad0026 0xbe584802b805e 0x12e0098bf90055) (w 0x20c4fc821b1521 0x1dcc473892f09b2 0x1b5c36d898b133e 0x86414a81c880a7))))))))) (q (q (q (q (q (q (q (q (w 0xf141ba8b350d3e 0xbbc24e805304da 0x6438a4053866e 0x232c02988a3146e) (w 0x22bc02b88dd04ee 0x17a440a88b701c2 0x1040158d0f066e 0x391c025802f0026)) (q (w 0x35e445140198056 0x29c3d780d5173e 0x1862a98f3109c2 0x1843e780d502e9) (w 0x1012030c5e9066e 0x15c03088cb0196 0xac68783370bd2 0xbc17780130082))) (q (q (w 0xac723804b0032 0x18601b8e528033 0x22e00c80130056 0x6ac763803d0dd5) (w 0x29e21784c4807b 0x1dc49840ab828a 0xdec36f86c70cd2 0x2b62c2819080ef)) (q (w 0x1d2c4ec86111146 0xf44658d6d00ee 0x22c01782ef0bd2 0x64058802b066e) (w 0x660158e470096 0x87c16a8ba7196d 0x1d2428d895716b6 0x2244378d2d07c6)))) (q (q (q (w 0x200c42b81930b0a 0xf62017c1170026 0x1f0c01ec42f028a 0x21f419d840f10de) (w 0x21c408b8057005e 0x21ec42b80190056 0xbe00980410fc2 0x21ec16a8a990085)) (q (w 0x3aa021c4810ac6 0x12e5a1842f056e 0x12c4378aa50f45 0x10c045c87d0c32) (w 0x215c43d802f00ae 0x2172017c0190026 0x4c0c9808908c2 0x186403e8cba8087))) (q (q (w 0x217c746804310d2 0x10e00988670f4e 0xa6430b8d0306b5 0x1b2c3b9892f0c22) (w 0xbbc1f486d71316 0x1c3c0f9818880fb 0x34b43a587490dbe 0x22402b88a7093a)) (q (w 0xbc0c9858500fa 0x4c01580190086 0x10403987e88187 0x121458240738026) (w 0x14c01e88a8818b 0x208446182b1007e 0x28ea01ec057116a 0x29a403b84d70e96))))) (q (q (q (q (w 0xcdc02b803d04ee 0xf6015807305de 0x4e201fc1450691 0x166c711844d0a5e) (w 0x1544f0834d0ac2 0x644064803f00f2 0xfe27f8009085e 0x1d2c36580490041)) (q (w 0x29a403b86d70206 0x861bd82ef17da 0x198459a85d512c5 0x1c9c394869f06ce) (w 0x14e09e856e8093 0x1b7c4ab876717de 0x1943a587490ee6 0xccc19780490432))) (q (q (w 0xf8c27184e50042 0x15c01f88a70522 0x207445f88b311a2 0x10c0618073007a) (w 0x86015802f0032 0x12045f481dd009d 0x217424e8131007b 0x1043ef804b00ae)) (q (w 0x64010802b0026 0x64c2c2807c807f 0x12619b80708087 0xdec082851b1429) (w 0x12c02b80490c32 0xcdc01f80430902 0x8401780190056 0xf405c8056807f)))) (q (q (q (w 0x8401f88670fe6 0xac0098041005e 0xdc43840218032 0xdcc1018242805f) (w 0xa5414c83bf06c2 0x22444e82ef0392 0x1d2c36f8669136e 0xdc044889d0106)) (q (w 0xac0c98585005e 0x6401081010162 0x2b444e403f8026 0x1dc3a58a490c22) (w 0xcdc01b88b50c32 0xfc01782ef0162 0x4c010802b0202 0xbc01b88b2805f))) (q (q (w 0x18d2017c0210026 0x138428d8619187a 0x25342bf885d10d2 0x1f7c240804b007a) (w 0x4c02088670f4e 0x8405881ab0056 0x2c201bc019005e 0x18d201fc33700e2)) (q (w 0x186403b876100fe 0x22c19b804b007e 0xfe0d58be90162 0x1cec36b8a991261) (w 0x229c15784e10a36 0x12c04e894d0afe 0xfc43d88d10902 0x2c4017803717d2)))))) (q (q (q (q (q (w 0x4c00c80210356 0xf0a00cc0170056 0x1b5c38b876700a6 0xae17e857a8043) (w 0x17a017c177196d 0x4c02087dd0032 0x120404740378032 0xdc00c8110807f)) (q (w 0x10400c87dc8087 0x6fc76c40418026 0x146c74f404987f6 0x10bc044805510aa) (w 0x20fc009884100f2 0x6442981170082 0x183c5088bbe80a7 0x161430b82dd06e6))) (q (q (w 0x64c52d81f50406 0x148c42a851b0f7e 0x211c16383e3093a 0x210401b804500a6) (w 0x214c08b87fb0026 0x6442480170032 0x35c413b40438086 0x253401e81c710aa)) (q (w 0xdc05d85e9109e 0x20fc00988410082 0x214c00b80190086 0x4e00c80b70032) (w 0xc14518813b0131 0x66004842f00aa 0x21da01bc5e901c1 0x7043d140419d8e)))) (q (q (q (w 0x2541fd40439d82 0x21bc6bc87a2808b 0x21c45d1887c80a7 0xd4c009405590f6) (w 0x1965e1801280bf 0x4a038c2f70025 0xe6c00940738722 0x1e61cc801280ef)) (q (w 0x4a03ec25f0025 0x574009407f95fe 0x22e0ad80128107 0x4a047c1590025) (w 0x52c009409582aa 0x2b60a180128133 0x4a05cc1510025 0x51c00940c3872a))) (q (q (w 0x3361b580128197 0x4a072c36f0025 0xe8400940e986da 0x3be1b8801281d7) (w 0x4a07bc3970025 0xe7400940fd873e 0x40e1b280128203 0x4a082cbe50025)) (q (w 0x5c4009410b9232 0x44e5ce80128223 0x331a08bc3890025 0x1784009405f80be) (w 0x47e51080128237 0x4a093c4c90025 0x32f4009412b86d2 0x4c63ed8012825b))))) (q (q (q (q (w 0x4a099c18f0025 0x37cc0094139832a 0x4f651280128277 0x4a09fcec90025) (w 0x35d400941419c2a 0x5161a080128287 0x4a0a3cbf30025 0x7dc009414b9912)) (q (w 0x33e0678012829b 0x4a0a8c9b90025 0xd8c0094153833a 0x5660d4801282ab) (w 0x4a0adc19f0025 0x32e4009415d91d6 0x5d65ed801282e3 0x4a0bbc2f50025))) (q (q (w 0x53c009417997e2 0x5f65378012829f 0x4a0bfc3130025 0x6ec0094189836e) (w 0x63e72a8012831b 0x4a0c8c1bd0025 0x2f40094025804a 0x64e5cc8012817b)) (q (w 0x4a02ec05d0025 0x26f4009406980d2 0x6660fc8012832b 0x4a0cdc41b0025) (w 0x19c009419d87ba 0x4e109801280cf 0x1efa005c1690015 0x5a642988551746)))) (q (q (q (w 0xf0c4208b3b0fc1 0xfb20cfc6df0d2a 0x32dc35e806f066e 0x3bfc157800b0306) (w 0x116c16a41839e3e 0x56c0a88d690016 0x56e03f8a530bb2 0x3f600680fd0265)) (q (w 0x122099c6cd0771 0x55c1fd4049804a 0x1160d58044834f 0xb920d4c05310f5) (w 0x1e12080c1530202 0x206c43741539012 0x64c6b441b39082 0x940f5818d020a))) (q (q (w 0x2b3c4a341b780fe 0x15c10a81b98002 0x1f8436d826c8377 0x138405d8c9b0726) (w 0x2a640f48acf05f2 0x55c75080570376 0x3ac07e8173055e 0x1bc05e81b705ce)) (q (w 0x29e40a6837300ce 0x33c03f81750326 0x44415781b881fb 0x6341b982150b4e) (w 0x494437411180ae 0x55e0e681090316 0x211c3bf82bf12c9 0x31fa0c5c84110aa))))))) (q (q (q (q (q (q (w 0x1f9c3fa8a2d0a56 0x62c0ab87e11b66 0xa0400f811d0436 0x7e1b9800d0202) (w 0x34a20abca991935 0x1f843fa826d1422 0x8340c880f302ae 0x15c0888165003e)) (q (w 0x2f417382271d42 0x5341b9806700de 0x3f40ba819314f2 0x7e0db807f019e) (w 0x5341138101035d 0x19e00f81b700ce 0x7c03381a702e5 0x7e00b807f036e))) (q (q (w 0x3a9a033c1691091 0x2f643e88711d4a 0x214c42a82610f7d 0x4062cf846481fb) (w 0x4dc19b89f70b0d 0x2f60848a01017a 0x902088c17b02d9 0x64c18881290b4e)) (q (w 0x1fc00f81ad019e 0x15c05e80fc803f 0x28b450b87b6817b 0x1f846d987e70fea) (w 0x940248d94819f 0x20c0ff81768253 0x51a041c42f0116 0x2641058e9501d6)))) (q (q (q (w 0xabc0dd41378196 0x2c0a2806f02e6 0x4dc041837300ee 0x6c400f8179004a) (w 0x16a4233414d80fe 0x44c0be8127036a 0x2ea089c14b019a 0xbe436d84e10726)) (q (w 0x2b3c0f480531dda 0x15c0a6819f0e0e 0x5141138173055e 0x940bc80770016) (w 0x44c1b9805d0242 0x7c0d88083026e 0x1cc006400b80fe 0xa040b0813303d6))) (q (q (w 0x3c9408e81c3044e 0x6c404185a70b4a 0x44c00580538eb2 0x7c0d88083026e) (w 0x5e40ad400b80fe 0x4e41058182823b 0x48400980cb0132 0x6240ac40998362)) (q (w 0x7a46778e58824f 0x6c404181d10902 0x33a099c01f00fe 0xdcc0938133017a) (w 0x20c08e80990226 0x6b400f81b100ba 0x35a2005c07f0016 0x17652985d902a2))))) (q (q (q (q (w 0x2660888a011e69 0x4dc09480530225 0x1fc00f81b10106 0x11449340538016) (w 0x8a406581868107 0x56402280831b2a 0x7c00581ab00a6 0x392005c01700fe)) (q (w 0x82200fc09702be 0x2e404a81150122 0x66408a801f0016 0x79c05a400b8016) (w 0xbac1988324803f 0x120424282c0808b 0x3fc214405388d2 0x1cc08f83ce80ff))) (q (q (w 0x2463ac81468107 0xcd422982950651 0x17a4005409781f2 0x12046b28b6a817b) (w 0x1f843f2803b0fd2 0x1b744ab85d9004a 0x1f843f98db307d2 0xee0058d0f004a)) (q (w 0x1eba00cceb10031 0x2fe40054097812e 0xbc3e140cb804a 0x1e0c0d982dd0cc6) (w 0x2c4c1c980750d1e 0x224437849d1a46 0x2c065821f0bb2 0xec02b8109004a)))) (q (q (q (w 0xec087800a805f 0x2ad40b540cb805e 0x3c8c1f98051084e 0x12743e98b0d024a) (w 0x1b5c1f488a703e6 0x4240128c3b0d16 0xa7414b8c5e819f 0x189c68040e5947e)) (q (w 0x198c6a682e900ee 0x17643c888e305ba 0xcdc4c883e881f3 0x1bc03a829d01f2) (w 0x32c10f8089019e 0xec02b8109005e 0x2f4427402f8016 0x43403b86bc8077))) (q (q (w 0x26ca065ce2701ce 0x251c5898373004e 0x9e02b80251082 0xf8c28d810b0c9d) (w 0x15c3fd88491366 0xabc5678026819f 0x46c42380cb093a 0x1f7405e884f0112)) (q (w 0x9e01780bb00ae 0x1214331802b019d 0x211c05e884f0bb2 0x9c0378ad50032) (w 0x2c01780bb0fba 0x6e276801a8033 0x142013c9c50015 0xae29084e315be)))))) (q (q (q (q (q (w 0x30ec347895d012d 0x2c2f4887700ae 0x60728000805f 0x2fc52783fd03fd) (w 0x21da028c009182a 0x17a414e8297084a 0x1eba017c02f0016 0x17a446480570036)) (q (w 0x237416340898016 0x228c00f88af00ae 0x17a440a889100a2 0x22403780270016) (w 0x234200fc019005e 0x9e43e82b100b6 0x82017c0550f85 0x37ec1c584e509c6))) (q (q (w 0x1d4c40e88bf0232 0xbc2068337136e 0x12c0648155004e 0x1a3c084800b085e) (w 0x15c61d868b0e2e 0x6a451f840c8043 0x30ec34789990042 0x7c00580570212)) (q (w 0x12c00040218032 0x8d446840018016 0x21ea013c87d116a 0x200c437887101b2) (w 0x227411a88a6805f 0x109c1f9898c80a3 0x41c029846308ca 0x263a029c07500de)))) (q (q (q (w 0x12740298291066e 0x424013802f00a2 0x3c8c0f187c2804f 0x3944378783093a) (w 0x9c050803f084e 0xa5c02b81090002 0x840378075053a 0x600c801f0016)) (q (w 0x8615881191169 0x1c8c013c4851bfd 0x9c409403f8f22 0x2401f816f0f12) (w 0x6141968a8e804f 0x55400582af052a 0x9c04d842f0192 0x30ec34587170116))) (q (q (w 0x1c8c06b856e807f 0x14600480dd1bf6 0x14e17582f1080d 0x14c49e83310395) (w 0x18c0f88221043a 0x1fc11c840680a7 0x20440228011030a 0x11a405280a300a6)) (q (w 0x1f2c4098619005a 0xfc02888b31156 0x15840458021004e 0x10bc00480c902aa) (w 0x6408486e50016 0x1a3c4ae868d0e8a 0x1a2c38b86910ce2 0x400f80571876))))) (q (q (q (q (w 0x22a415889168023 0x5ec24e802a8043 0x1c5c34689e309ca 0x8ec31840278d16) (w 0x186431a807b0057 0x9c48b856d114e 0x1a3c4cc88e70d2a 0x353a013c68b0e2e)) (q (w 0x163c01080271a4e 0x64084800b0022 0x1a3c4cc868d0e8a 0x1ed2008c0571876) (w 0x8645488d11af2 0x6e453801b0f51 0x27c27081e50301 0x6c24e8ba5122e))) (q (q (w 0x266400880150042 0x1a3434789e311ce 0x15c08480191876 0x3a008c001003e) (w 0xecc1fe84850116 0x260048a4f1a2e 0x3e242810106b1 0x336c24e87d90ee9)) (q (w 0x2400787870f22 0x15c008806f00ea 0x7c00c800b0002 0x4687800a8003) (w 0x163439884a48013 0xc0c1c7823b1bd6 0x252c65d863d0c62 0x1c6c298876911ce)))) (q (q (q (w 0x139c0b787b70e32 0x1fa451687f302aa 0x10bc02580c90fca 0x643fa87eb0fae) (w 0x2600485ed0002 0x640048c4f0fcd 0x2601d80018002 0x239c2e4802b0695)) (q (w 0x14c41c5838f071a 0x1efc07e80fb0e36 0x26cc0aa80dd02de 0x10bc0648853098e) (w 0x15c42a884b0ff6 0x31c423400f9092 0x21543fd8849001e 0x359c3cf400f80ae))) (q (q (w 0x12c42987bf108e 0x15c42a800f01e6 0x6400087dd0012 0x26017887c8003) (w 0x63c03280c307bd 0x10b40bf8db0801f 0x5676c80008023 0x50a00cc27d0001)) (q (w 0x6400a853f085e 0x2c2f48e6a802b 0x40d5800f0002 0x8c005400f802a) (w 0x23405b40158002 0x2c400580150092 0x80a007c00f0002 0x324405d401581d6)))))))) (q (q (q (q (q (q (w 0x109c281870d1332 0x10542258ab5093a 0x3964270851b0a7e 0x644a6857f1db2) (w 0x2c40d587f9090a 0x116200dc00f0002 0x2740648a7d0b7a 0x15fc1aa8421082a)) (q (w 0x2bd40d5894d0902 0x3c00d8011008e 0x2aba008c0010356 0x30f43f9879710da) (w 0x95428d80b30fea 0x1f9c1fd8d650926 0x640078ed9029e 0x405881ab0fc2))) (q (q (w 0x4c45db40198022 0x1fa42f487ef010a 0x12c3f3401b8356 0x28b40078797154a) (w 0x9405b801b0fe6 0x405880110032 0x7ec0ba40018016 0x4605680da801f)) (q (w 0x1eba00cc5e9027d 0x228c23480f50a66 0x15c0538c871d9e 0x40ba815d03f6) (w 0x109c254401b915e 0xff4643846708d2 0x4fc45189130126 0x6c090808f015a)))) (q (q (q (w 0x2c2f480e1115e 0x6e00580610002 0x3e000815d001d 0x4b40438c550345) (w 0xecc6df842f1c1a 0x860758356803f 0x8e07a8d2704cd 0x29542428373177d)) (q (w 0xfe400585d91416 0xf8a013c0010126 0x21c44378b691a46 0xb445df402b9006) (w 0x341b982dd05aa 0xb62ec8ba70c9e 0xdcc03b83ef177d 0x13443908d010dbe))) (q (q (w 0xb428d85590ada 0xac372811b1a4e 0xb600d800b002a 0x1b5c4cf8d2702c5) (w 0xb442488b307d2 0x15c00580150056 0xd1c45440158036 0x12140b8873b06e6)) (q (w 0xb62b68717010e 0xe2c41083e31151 0x1c8436f802d177e 0x3314693856d0246) (w 0x2152016c0570012 0x1b5c30c899f0152 0x2fac15a8a0d1206 0x6843ba402f8522))))) (q (q (q (q (w 0x283414a877f0f22 0x1c8436f86c71dda 0x349c54c802f0ada 0x15c004802d1822) (w 0xb40978848805b 0x2c00d8001002a 0x4007801f00ae 0x7e0118846802b)) (q (w 0x3d46a287030e36 0x1274108402380ae 0x146c011889d1166 0x16e4003807901e2) (w 0x349c54c80090b5e 0x15c07a8a9b0b5a 0x6940f68a3908d2 0xfac001806b0126))) (q (q (w 0x170c7678031018a 0x5d405580130042 0x28e4062846703da 0x3b3c0d282d30062) (w 0x5400283f90126 0x2542001c01b0002 0x8245298823026a 0x7fc0fd82070416)) (q (w 0x2e4047809500be 0x7c01a40078002 0x389c4b382471e3a 0x17436b86db0b4e) (w 0xac081802714a6 0x23c090811b06ae 0x109c50583f9015a 0x15c04983fd08ce)))) (q (q (q (w 0x4001801b000e 0x26478e8ddc8027 0x15bc49c88b2802b 0x1b7c38b80670582) (w 0x2400a871112ce 0x109c02b80131402 0xff4234848508ce 0x2b404781211416)) (q (w 0x2c00180070126 0x692001c0010036 0xc00881ab032e 0x76c60b40038002) (w 0x2c0c2d2834c800f 0x94217856107ca 0x14d426a83188013 0x37c06983110c56))) (q (q (w 0x2bc3da401180e2 0xa1c234876f0c86 0x3462385350b9e 0x3a41b9807301fa) (w 0x13e42f480e10022 0x41402b800b1a4e 0x5040048a010ab6 0x3c0008003004a)) (q (w 0x311c04183428013 0x16b4150841d092a 0x28e454d8105000e 0x119c2e085c3088e) (w 0x5d40498ecf0062 0xc0008009000a 0x229c19e8aae8013 0x3cd442388a90f52)))))) (q (w 0x1c5c38d896711ce 0x9402b8d270ada 0x2124068889c801b 0x15c1dd800d033a) (w 0x23c05680251402 0xc00080090242 0x13 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1294451),(1,15033958515),(3,106113543651473),(4,15033327648),(5,46),(7,84672194330739),(11,114),(12,1080951332146298927),(18,2072769),(25,87421510369313),(27,131952066846767),(28,12618117929805699014681),(30,9335137992515173736495),(32,1080969473349779489),(33,105563586428961),(38,120407261962387),(39,9335137983169324777519),(43,86),(44,9298140903429215281216),(45,1042382087327481035551121268758),(47,1008893738108371040),(52,139098959634589),(54,67704089063937386316251158),(62,1417387),(64,123155772473377),(71,14698143899),(72,1135039062660776106),(74,10671579275),(83,14698102930),(86,10671595675),(88,704545),(90,123705796731022),(92,10671579283),(96,123709756252294),(97,12953559197),(102,12617924778),(106,131948912238615),(112,131952066846832),(113,12618554794363857715222),(118,7121258451406152687760),(119,11946770586),(121,15100780598),(123,16980123837),(139,103364831731866),(149,869292596027170963),(157,123707675893917),(158,9298023803246062305434),(160,12953313437),(163,12617941162),(164,7084346956007787855919),(169,111834936455230239596232720),(179,123709890977994),(184,846764151456030862),(186,11409768594),(201,12148097178),(202,10738720907),(205,123705729720470),(253,94018043199622),(254,98416089710726),(260,95117554827398),(261,99515601338502),(268,2900067),(274,1324087979945549830),(338,37783396492986990186651673),(345,15100797073),(348,1080969473349263407),(412,36573843357968115437871126),(451,869298094256513184),(457,1042411406619526875401050054678),(483,1085497817425297579),(554,1085491219214459040),(852,3350823),(857,3383599),(953,3383667),(1190,132506252411040),(1231,3383639),(1280,1135030266030686301),(1308,13959880839),(1317,87971601760391),(1348,1013416029702013078),(1356,1572921),(1357,91819892490375),(1477,309521584070549411513952870417),(1503,11806564761258609205280),(1508,5756041752418271895585),(1547,87971601793169),(1581,9298023808193931870364),(1582,9298023808193931911324),(1584,98416425255046),(1603,13959946375),(1605,916151799441142539984130727986),(1655,9298172442926029996188),(1730,132506722246832),(1748,85771571437601),(1773,1013416029702013070),(1798,14765744275),(1831,1080949678985830433),(1836,123709018407072),(1839,132506252279968),(1895,87421510402183),(1910,175926222913568),(1940,8053776407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522839 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x30c07683870255 0x31840d580330102 0x6940148195000e 0x6ac00180010346) (w 0x2f2402f40078012 0x3605c80ad012a 0x466d484851c9d 0x28e4008806d1139)) (q (w 0x6ac0068a4b01ea 0x2b450081210162 0x240038025011e 0xe00580010006) (w 0x316a003c1dd182d 0x51c2e380910bba 0x3832004c19301de 0x3c001842f02ce))) (q (q (w 0x1204027800a801b 0x16646c240118006 0x3bc0a3800918ba 0x167c1e340098326) (w 0x4e2408d850c0e 0x1ed43d48b8b0f29 0x1ca435482250072 0x747948c8b0432)) (q (w 0x1bc1f9829f01c6 0xb9c0b885ad02a6 0x16fc359899f0ee6 0x180c36b813d0772) (w 0x3bb4107822d047e 0x4c15781490492 0x164004825300fa 0x3842408011001a)))) (q (q (q (w 0x1c00580570bd2 0x2600780010006 0x1b6c4a684e10725 0x1642f48bbf01c2) (w 0x3cc1b980f500ae 0x4ec034819b0182 0x2c007800903b2 0x1e0008003000e)) (q (w 0x23243d7849d0671 0x16b42d785e91146 0x28e423384810b86 0x3b3c05380f50062) (w 0x2c0ba80931536 0x1c00280030002 0xda002ca9900ae 0x1346778e590902))) (q (q (w 0x3c0a0811701ee 0x376c01481df0016 0x1e00180011512 0x1c00281ab182d) (w 0x17a402040098002 0x342408454801b 0x2c0ca8c6101de 0x68c0d280290006)) (q (w 0x400380050356 0xee406640058012 0x7f410481fb0416 0x1405c80ad012a) (w 0x77405a40078002 0x13b406a805a8013 0x1ebc77680570db6 0x17a443b88c9109e))))) (q (q (w 0x2402182b9001b 0x2c01e80190126 0x40018005015a 0x10c0064009804a) (w 0x2c15982b9015a 0x3600080050006 0x240008c87000d 0x1e001800d0902)) (q (w 0x1ebc46582a5109d 0x15c2f488c91146 0x1404780090016 0x33bc72f400b8002) (w 0xc003800903be 0x400280ad011e 0x170016 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h95 h97 h103 h111 h115 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2522839 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z890 18),(R u34 Z1800 34),Z2904⟩,⟨⟨Z332,Z4083,Z332,Z332⟩,(R u82 Z1113 82),(R u103 Z2045 103),Z3439⟩,⟨Z525,(R u18 Z1297 18),Z2285,Z3718⟩,⟨Z717,Z1509,(R (R Z2486 u111 111) u128 128),Z3902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,Z934,(R u98 Z1839 98),Z2989⟩,⟨⟨Z374,Z4126,Z374,Z374⟩,Z1156,Z2086,Z3496⟩,⟨Z618,Z1337,Z2332,Z3764⟩,⟨(R Z772 u111 111),Z1536,(R u123 (R u115 Z2629 115) 123),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4035 u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z998 82),(R u34 Z1922 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4150 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1210,(R u34 Z2137 34),Z3574⟩,⟨Z646,Z1407,Z2361,Z3830⟩,⟨Z788,(R (R Z1629 u31 31) u64 64),(R u117 Z2736 117),Z3945⟩⟩,⟨⟨⟨Z249,Z4058,Z249,Z249⟩,Z1063,(R (R u103 Z2007 103) u119 119),Z3328⟩,⟨Z455,Z1229,Z2223,Z3620⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),Z2381,Z3864⟩,⟨Z817,(R u34 Z1720 34),(R u117 Z2788 117),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3995 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),(R u34 Z1811 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u103 Z336 103),(R Z4099 u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,(R u82 Z1120 82),Z2052,Z3458⟩,⟨Z531,(R u18 Z1305 18),(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z721,Z1515,(R u34 (R u18 Z2551 18) 34),Z3909⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4019,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u115 Z962 115),(R (R Z1875 u39 39) u53 53),(R (R Z3012 u121 121) u124 124)⟩,⟨⟨Z387,Z4132,Z387,Z387⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3506⟩,⟨Z625,(R (R Z1366 u31 31) u59 59),Z2338,Z3774⟩,⟨(R (R Z776 u95 95) u111 111),Z1541,(R u115 Z2636 115),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4041 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4163 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,(R u98 Z2152 98),Z3582⟩,⟨Z651,Z1414,Z2365,Z3840⟩,⟨Z792,Z1646,(R (R u117 Z2749 117) u119 119),Z3951⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4064,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1070,Z2011,Z3339⟩,⟨(R Z483 u2 2),Z1236,Z2230,Z3641⟩,⟨Z670,(R Z1494 u95 95),(R (R Z2456 u47 47) u64 64),Z3874⟩,⟨(R Z824 u76 76),(R u98 Z1737 98),(R u63 (R u55 Z2815 55) 63),Z3972⟩⟩⟩,⟨⟨⟨⟨Z88,Z3999,Z88,Z88⟩,(R u82 Z909 82),(R u34 Z1815 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z343,(R Z4116 u107 107),Z343,Z343⟩,Z1130,Z2056,Z3464⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3741⟩,⟨(R Z745 u31 31),Z1527,(R u98 (R u82 Z2577 82) 98),(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u103 Z1893 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z400,(R Z4138 u121 121),Z400,Z400⟩,Z1184,(R u34 Z2122 34),Z3525⟩,⟨Z630,Z1398,Z2345,Z3800⟩,⟨Z780,Z1547,Z2664,(R (R Z3937 u76 76) u121 121)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4047 u91 91) u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1021,(R u98 Z1944 98),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4167 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R u98 Z2160 98),Z3595⟩,⟨Z656,(R (R (R Z1445 u76 76) u91 91) u124 124),Z2370,Z3848⟩,⟨Z796,(R (R Z1655 u95 95) u128 128),Z2767,(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z302,Z4070,Z302,Z302⟩,(R u18 Z1088 18),Z2031,Z3395⟩,⟨Z504,Z1251,Z2240,Z3651⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2862 55),(R Z3978 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4011 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z2966⟩,⟨⟨Z347,(R (R Z4122 u107 107) u124 124),Z347,Z347⟩,(R u55 Z1142 55),Z2067,Z3489⟩,⟨Z584,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3759⟩,⟨(R (R Z750 u31 31) u47 47),Z1532,(R u123 (R u115 Z2622 115) 123),(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4031 u121 121),Z158,Z158⟩,(R u18 Z984 18),(R u34 Z1910 34),Z3177⟩,⟨⟨Z405,Z4146,Z405,Z405⟩,Z1192,(R u34 Z2131 34),Z3559⟩,⟨Z634,Z1402,Z2356,Z3821⟩,⟨Z784,Z1552,(R u115 Z2680 115),Z3941⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1046 u53 53),(R u103 Z1985 103),Z3321⟩,⟨(R u65 Z447 65),Z1225,(R (R Z2191 u47 47) u59 59),Z3615⟩,⟨Z660,Z1455,Z2377,Z3859⟩,⟨Z807,(R u34 (R u1 Z1666 1) 34),(R u117 Z2781 117),Z3962⟩⟩,⟨⟨⟨(R Z323 u39 39),(R Z4076 u121 121),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1103 82),(R u103 Z2041 103),Z3420⟩,⟨Z518,(R (R Z1285 u91 91) u121 121),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3670⟩,⟨Z705,Z1503,Z2479,Z3897⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1779 103),(R u55 Z2869 55),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3987,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z891 18),(R u34 Z1801 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u103 Z333 103),Z4085,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1114 82),(R u103 Z2046 103),Z3445⟩,⟨Z528,(R u18 Z1299 18),(R (R Z2297 u47 47) u61 61),Z3719⟩,⟨Z718,Z1510,(R Z2487 u128 128),Z3903⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z940 u51 51),(R u98 Z1840 98),Z2990⟩,⟨⟨Z377,Z4129,Z377,Z377⟩,Z1158,Z2088,Z3498⟩,⟨Z621,(R Z1362 u31 31),Z2333,Z3765⟩,⟨(R (R Z773 u95 95) u111 111),Z1538,(R u115 Z2630 115),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4036 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R u34 Z1923 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4151,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1211,(R u98 Z2145 98),Z3575⟩,⟨Z647,Z1411,Z2362,Z3833⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),(R u117 Z2745 117),Z3946⟩⟩,⟨⟨⟨Z261,Z4061,Z261,Z261⟩,(R u117 Z1064 117),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3331⟩,⟨Z459,Z1231,Z2224,Z3632⟩,⟨Z667,Z1478,Z2435,Z3866⟩,⟨Z818,(R u34 (R Z1729 u2 2) 34),Z2793,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3996 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),(R u34 Z1812 34),(R Z2911 u128 128)⟩,⟨⟨Z340,Z4101,Z340,Z340⟩,(R u82 Z1121 82),Z2053,Z3460⟩,⟨Z532,(R u18 Z1306 18),Z2307,Z3735⟩,⟨Z722,Z1516,(R u34 (R u18 Z2557 18) 34),Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z964 u91 91),(R u117 (R u103 Z1881 103) 117),(R (R Z3013 u121 121) u124 124)⟩,⟨⟨Z389,Z4133,Z389,Z389⟩,(R (R Z1180 u95 95) u119 119),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3508⟩,⟨Z626,(R (R Z1367 u31 31) u59 59),Z2339,Z3793⟩,⟨Z777,Z1542,(R u123 (R u115 Z2640 115) 123),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4042 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4164,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1215,(R u98 Z2154 98),Z3589⟩,⟨Z652,Z1415,Z2367,Z3841⟩,⟨Z793,Z1649,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3952⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4065,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1081 18),Z2026,Z3341⟩,⟨(R Z484 u2 2),Z1239,Z2231,Z3642⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R Z2457 u47 47),Z3875⟩,⟨(R Z825 u76 76),(R u98 Z1739 98),(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u103 Z344 103),(R Z4117 u107 107),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u55 Z1133 55),Z2057,Z3465⟩,⟨(R (R (R Z563 u76 76) u91 91) u107 107),(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3746⟩,⟨(R (R Z747 u31 31) u47 47),Z1528,(R u98 (R u82 Z2583 82) 98),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z974 18),(R u117 (R u103 Z1894 103) 117),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z401,(R Z4139 u124 124),Z401,Z401⟩,Z1187,(R u34 Z2125 34),Z3536⟩,⟨Z631,Z1399,Z2348,Z3813⟩,⟨Z781,Z1549,Z2665,(R (R Z3938 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4048 u91 91) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,(R u98 Z1948 98),Z3317⟩,⟨(R u65 Z440 65),Z1222,(R u98 Z2163 98),Z3596⟩,⟨Z657,Z1447,Z2371,Z3849⟩,⟨Z797,(R (R Z1656 u95 95) u128 128),Z2768,(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z305,Z4071,Z305,Z305⟩,(R u18 Z1089 18),(R Z2032 u39 39),Z3412⟩,⟨(R (R Z509 u66 66) u76 76),Z1256,Z2242,Z3661⟩,⟨Z695,Z1500,(R Z2461 u64 64),Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R u55 Z2863 55),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4012 u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,Z917,(R u98 Z1836 98),Z2968⟩,⟨⟨Z353,(R Z4123 u107 107),Z353,Z353⟩,(R u55 Z1145 55),Z2070,Z3491⟩,⟨Z588,(R u82 Z1329 82),Z2329,Z3760⟩,⟨Z751,Z1533,(R u115 Z2623 115),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4032 u124 124),Z159,Z159⟩,(R u18 Z985 18),(R u34 Z1912 34),Z3196⟩,⟨⟨Z406,(R Z4147 u121 121),Z406,Z406⟩,Z1196,(R u34 Z2132 34),Z3560⟩,⟨Z638,Z1403,Z2357,Z3823⟩,⟨Z785,Z1606,(R Z2699 u124 124),Z3942⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4054 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1051,(R u103 Z1988 103),Z3324⟩,⟨(R u65 Z449 65),Z1226,(R (R Z2193 u47 47) u59 59),Z3616⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),Z2378,Z3860⟩,⟨Z811,(R u34 (R u1 Z1668 1) 34),(R u117 Z2782 117),Z3963⟩⟩,⟨⟨⟨Z328,(R Z4077 u124 124),Z328,Z328⟩,(R u82 Z1107 82),(R u103 Z2042 103),Z3432⟩,⟨Z519,Z1288,(R (R (R Z2273 u76 76) u107 107) u124 124),Z3694⟩,⟨Z706,Z1504,(R (R Z2482 u111 111) u128 128),Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),(R u115 Z1782 115),Z2872,(R Z3983 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,(R u82 Z1115 82),(R u103 Z2047 103),Z3452⟩,⟨Z529,(R u18 Z1302 18),(R (R Z2299 u47 47) u61 61),Z3722⟩,⟨Z719,Z1513,Z2488,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4017 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z941 u51 51),(R u98 Z1841 98),Z2991⟩,⟨⟨Z378,(R Z4130 u121 121),Z378,Z378⟩,Z1161,Z2089,Z3500⟩,⟨Z622,(R (R Z1363 u31 31) u59 59),Z2336,Z3769⟩,⟨(R (R Z774 u95 95) u111 111),Z1539,(R u123 (R u115 Z2634 115) 123),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4039 u91 91) u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),(R u34 Z1924 34),Z3220⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1212,(R u98 Z2148 98),Z3578⟩,⟨Z648,Z1412,Z2363,Z3835⟩,⟨Z790,(R (R Z1631 u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3947⟩⟩,⟨⟨⟨Z262,(R Z4062 u121 121),Z262,Z262⟩,(R u117 Z1065 117),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3333⟩,⟨Z460,Z1234,Z2228,Z3637⟩,⟨Z668,Z1481,Z2446,Z3868⟩,⟨Z819,(R u98 Z1735 98),Z2794,(R Z3970 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),(R u34 Z1813 34),Z2922⟩,⟨⟨(R u103 Z341 103),(R Z4114 u107 107),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1126,Z2054,Z3462⟩,⟨(R (R Z559 u76 76) u91 91),(R u18 Z1308 18),Z2311,Z3737⟩,⟨Z723,Z1519,(R u34 (R u18 Z2560 18) 34),Z3914⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4023 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R u117 Z1886 117),(R (R Z3015 u121 121) u124 124)⟩,⟨⟨Z395,Z4134,Z395,Z395⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3521⟩,⟨Z627,Z1394,Z2341,Z3794⟩,⟨Z778,Z1545,(R (R u115 Z2643 115) u119 119),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4043 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),(R (R Z4165 u121 121) u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1216,(R u98 Z2157 98),Z3591⟩,⟨Z653,(R (R (R Z1443 u76 76) u91 91) u124 124),Z2368,Z3842⟩,⟨Z794,(R Z1653 u95 95),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3954⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4068 u107 107),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1082 18),Z2028,Z3363⟩,⟨Z491,Z1247,Z2233,Z3644⟩,⟨Z678,(R (R Z1496 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3876⟩,⟨(R Z829 u76 76),(R u98 Z1740 98),Z2859,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4009,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z912 82),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u103 Z345 103),(R Z4120 u107 107),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u55 Z1136 55),Z2063,Z3467⟩,⟨Z575,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨(R (R Z748 u31 31) u47 47),Z1529,(R u98 (R u82 Z2586 82) 98),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z139,Z4027,Z139,Z139⟩,(R u18 Z981 18),(R u117 Z1898 117),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,Z1190,(R u34 Z2126 34),Z3539⟩,⟨Z632,Z1400,Z2349,Z3816⟩,⟨Z782,Z1550,(R Z2670 u51 51),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4049 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1025,(R u98 Z1949 98),Z3318⟩,⟨(R u65 Z443 65),Z1223,Z2166,Z3613⟩,⟨Z658,Z1452,Z2374,Z3854⟩,⟨Z805,(R (R Z1657 u95 95) u128 128),Z2773,Z3960⟩⟩,⟨⟨⟨Z308,Z4072,Z308,Z308⟩,(R u18 Z1093 18),(R u103 Z2039 103),Z3415⟩,⟨Z512,Z1260,Z2243,Z3665⟩,⟨Z700,Z1501,Z2472,(R Z3895 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1769 u39 39) u51 51),(R u55 Z2865 55),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4013 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,(R u98 Z1837 98),Z2977⟩,⟨⟨Z369,Z4124,Z369,Z369⟩,(R u55 Z1148 55),Z2076,Z3493⟩,⟨Z590,(R u82 Z1331 82),Z2330,Z3762⟩,⟨Z752,Z1534,(R u115 Z2624 115),(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z186,Z4033,Z186,Z186⟩,Z995,(R u34 Z1916 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4148 u121 121),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R u34 Z2134 34),Z3561⟩,⟨Z643,Z1404,Z2358,Z3824⟩,⟨Z786,Z1617,(R u117 Z2732 117),Z3943⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u117 Z1053 117),(R u103 Z1997 103),Z3325⟩,⟨(R u65 Z450 65),Z1227,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),Z2379,Z3861⟩,⟨Z812,(R u34 (R u1 Z1669 1) 34),(R u117 Z2783 117),(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4078,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1108 82),(R u103 Z2043 103),Z3434⟩,⟨Z522,(R u18 Z1290 18),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3697⟩,⟨Z707,Z1507,(R (R Z2484 u111 111) u128 128),Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),(R u115 (R u103 Z1791 103) 115),Z2898,(R Z3984 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),(R u34 Z1810 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u103 Z335 103),(R Z4097 u121 121),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u82 Z1119 82),Z2051,Z3456⟩,⟨Z530,(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3724⟩,⟨Z720,Z1514,(R (R Z2511 u51 51) u53 53),Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u115 Z950 115),Z1852,Z3010⟩,⟨⟨Z383,(R Z4131 u124 124),Z383,Z383⟩,(R (R Z1177 u95 95) u119 119),Z2097,Z3505⟩,⟨Z624,(R (R Z1364 u31 31) u59 59),Z2337,Z3773⟩,⟨(R (R Z775 u95 95) u111 111),Z1540,(R u123 (R u115 Z2635 115) 123),(R (R Z3929 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4040 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1008 82),(R u98 Z1932 98),Z3221⟩,⟨⟨(R u1 Z420 1),(R Z4162 u121 121),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1213,(R u98 Z2151 98),Z3579⟩,⟨Z650,Z1413,Z2364,Z3837⟩,⟨Z791,Z1644,(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z275,(R Z4063 u124 124),Z275,Z275⟩,(R u117 Z1069 117),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3337⟩,⟨Z472,Z1235,Z2229,Z3639⟩,⟨Z669,Z1490,Z2448,Z3873⟩,⟨Z823,(R u98 Z1736 98),Z2805,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3998,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z907 82),(R u34 Z1814 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u103 Z342 103),(R Z4115 u107 107),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1129,Z2055,Z3463⟩,⟨(R (R (R Z561 u76 76) u91 91) u107 107),(R u82 Z1316 82),Z2320,Z3739⟩,⟨Z724,Z1520,(R u34 (R u18 Z2561 18) 34),(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),(R u117 (R u103 Z1892 103) 117),Z3087⟩,⟨⟨Z399,Z4137,Z399,Z399⟩,Z1182,(R u34 Z2119 34),Z3524⟩,⟨Z628,Z1395,Z2343,Z3799⟩,⟨Z779,Z1546,Z2647,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z218,(R Z4046 u91 91),Z218,Z218⟩,(R u82 Z1012 82),(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4166 u121 121),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1217,(R u98 Z2158 98),Z3593⟩,⟨Z654,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2369,Z3847⟩,⟨Z795,(R (R Z1654 u95 95) u128 128),Z2753,Z3957⟩⟩,⟨⟨⟨Z300,Z4069,Z300,Z300⟩,(R u18 Z1083 18),Z2029,Z3385⟩,⟨Z492,Z1248,Z2235,Z3647⟩,⟨Z690,(R (R Z1497 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3878⟩,⟨Z830,(R u98 Z1742 98),(R u55 Z2860 55),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4010,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z914 82),(R u98 Z1828 98),Z2965⟩,⟨⟨(R u103 Z346 103),(R (R Z4121 u107 107) u121 121),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u55 Z1139 55),Z2064,Z3488⟩,⟨Z581,(R u82 Z1325 82),(R Z2327 u125 125),Z3758⟩,⟨(R (R Z749 u31 31) u47 47),Z1530,(R u98 (R u82 Z2587 82) 98),(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z148,Z4030,Z148,Z148⟩,(R u18 Z983 18),(R u34 Z1906 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,Z1191,(R u34 Z2128 34),Z3553⟩,⟨Z633,Z1401,Z2355,Z3817⟩,⟨Z783,Z1551,(R u115 Z2679 115),Z3940⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1037,(R u98 Z1950 98),Z3319⟩,⟨(R u65 Z446 65),Z1224,Z2174,Z3614⟩,⟨Z659,Z1453,Z2375,Z3858⟩,⟨Z806,(R u34 (R u1 Z1663 1) 34),(R Z2776 u53 53),Z3961⟩⟩,⟨⟨⟨Z314,Z4075,Z314,Z314⟩,(R u18 Z1094 18),(R u103 Z2040 103),Z3417⟩,⟨Z513,Z1267,(R (R Z2270 u107 107) u124 124),Z3666⟩,⟨Z701,Z1502,Z2476,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u115 (R u103 Z1778 103) 115),(R u55 Z2866 55),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4014 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z925,(R u98 Z1838 98),Z2978⟩,⟨⟨Z372,Z4125,Z372,Z372⟩,(R Z1150 u31 31),Z2077,Z3495⟩,⟨Z591,(R u82 Z1332 82),Z2331,Z3763⟩,⟨Z755,Z1535,(R u123 (R u115 Z2628 115) 123),(R (R Z3923 u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4034 u91 91),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z997 82),(R u34 Z1917 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4149 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1202,(R u34 Z2135 34),Z3572⟩,⟨Z645,Z1406,Z2359,Z3825⟩,⟨Z787,(R (R Z1628 u31 31) u64 64),(R u117 Z2733 117),(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u117 Z1058 117),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3327⟩,⟨(R u65 Z452 65),Z1228,(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨Z665,(R (R Z1471 u31 31) u61 61),Z2380,Z3863⟩,⟨Z813,(R u34 Z1719 34),(R u117 Z2787 117),Z3965⟩⟩,⟨⟨⟨Z331,(R Z4081 u107 107),Z331,Z331⟩,(R u82 Z1109 82),(R u103 Z2044 103),Z3437⟩,⟨Z524,(R u18 Z1296 18),Z2276,Z3716⟩,⟨Z713,Z1508,(R (R Z2485 u111 111) u128 128),(R Z3901 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,Z2901,Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
