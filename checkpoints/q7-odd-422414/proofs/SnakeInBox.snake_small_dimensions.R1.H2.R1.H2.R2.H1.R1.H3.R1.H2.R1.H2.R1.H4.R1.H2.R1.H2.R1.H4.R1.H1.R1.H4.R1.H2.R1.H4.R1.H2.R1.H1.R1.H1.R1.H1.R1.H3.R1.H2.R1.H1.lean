import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2546415 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136351656640566) (lf 141838208024582) (lf 141838208024582)) (lf 106114751766673) (lf 133605361377491) (lf 66528305946681)) (node (lf 5570224147) (lf 66524816023607) (lf 120960977617098) (lf 3408159)) (node (lf 1288081172622163990) (lf 1745101) (lf 1013430876934635680) (lf 3342675)) (node (lf 58827831861259) (lf 15906513101) (lf 62129722695729) (lf 3219847))) (node (node (node (lf 13355901063) (lf 128655746220096) (lf 13355901063) (lf 13355901063)) (lf 63225878454323) (lf 14295916693) (lf 2072701)) (node (lf 1237015) (lf 33539064422427) (lf 53332555702301) (lf 3408175)) (node (lf 123708011454621) (lf 113263121064070) (lf 8121032745) (lf 3408225)) (node (lf 7315234859) (lf 1712209) (lf 1990771) (lf 105562780467216))) (node (node (node (lf 13624369291) (lf 131955757547606) (lf 13624369291) (lf 13624369291)) (lf 1089971177462849682) (lf 14564384967) (lf 139104597410012)) (node (lf 3959660571) (lf 68723839311931) (lf 123709890863261) (lf 3522871)) (node (lf 3154436103) (lf 1663051) (lf 130307900334251) (lf 3359083)) (node (lf 166029410254886) (lf 123709085573325) (lf 2007157) (lf 1753174))) (node (node (node (lf 927837190414786698) (lf 133056611369066) (lf 927837190414786698) (lf 927837190414786698)) (lf 1499191) (lf 136904298930389) (lf 3195139)) (node (lf 120409073868947) (lf 11806492703664571351088) (lf 53332555800657) (lf 3227973)) (node (lf 11879653543) (lf 129207314768011) (lf 13429788191944845393964) (lf 3539313)) (node (lf 62125695688721) (lf 8855446076609906966728) (lf 136905641074869) (lf 131951865233436)))) (node (node (node (node (lf 9799024774) (lf 117660227125306) (lf 9799024774) (lf 9799024774)) (lf 132504104607913) (lf 1089988771796639890) (lf 13872528070710125068344)) (node (lf 10403094675) (lf 11511308765289750364200) (lf 120410617757850) (lf 3522847)) (node (lf 1318945) (lf 5302198343) (lf 1982691) (lf 3490135)) (node (lf 102816082665643) (lf 12322848423588720623686) (lf 13577380161132188991536) (lf 3359103))) (node (node (node (lf 109962438246537) (lf 138551351017536) (lf 109962438246537) (lf 109962438246537)) (lf 63225878437907) (lf 16443482325) (lf 68727329235005)) (node (lf 3691175943) (lf 1414163272302936090) (lf 123709890978005) (lf 3522863)) (node (lf 123158188531868) (lf 5973286983) (lf 136905372803273) (lf 3539297)) (node (lf 11879686315) (lf 62127843434569) (lf 1666395641519816786) (lf 123154966773776))) (node (node (node (lf 918828891648401546) (lf 123159932829786) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094074931) (lf 53332287348821) (lf 8658067577)) (node (lf 6107127827) (lf 68723570860061) (lf 8265136760400524181660) (lf 3440955)) (node (lf 96218610196615) (lf 58829979639883) (lf 129758144315562) (lf 3506539)) (node (lf 96768768688294) (lf 132505178595529) (lf 68727329415221) (lf 1966192))) (node (node (node (lf 88520417992845) (lf 136355548954736) (lf 88520417992845) (lf 88520417992845)) (lf 1396146674501828646) (lf 51133398278219) (lf 3293443)) (node (lf 981886983751221386) (lf 106115288670369) (lf 106390194929471084095537184) (lf 3211591)) (node (lf 11879653513) (lf 1679437) (lf 132507057873069) (lf 3506547)) (node (lf 62126769446953) (lf 50033618231379) (lf 1135041812513849524) (lf 105564793733166)))) (node (node (node (node (lf 4765048839) (lf 131953878499386) (lf 4765048839) (lf 4765048839)) (lf 8855234388183685070992) (lf 6241820755) (lf 16712114361)) (node (lf 12013723795) (lf 106115288719529) (lf 68725987057755) (lf 3260709)) (node (lf 4362346513) (lf 5302181895) (lf 196819561496614) (lf 3440987)) (node (lf 129205167055019) (lf 114912858300615) (lf 132507057856689) (lf 3473791))) (node (node (node (lf 5033517067) (lf 128656685744206) (lf 5033517067) (lf 5033517067)) (lf 102816619602099) (lf 48934106488855) (lf 14020102025498824769596)) (node (lf 10256777044238822162438) (lf 12550815914) (lf 139103053766869) (lf 3309875)) (node (lf 1482921) (lf 14027399367) (lf 136355549880488) (lf 3408231)) (node (lf 15906250925) (lf 62127843434513) (lf 16443662563) (lf 136349106503696))) (node (node (node (lf 113809185431691) (lf 136354072559706) (lf 113809185431691) (lf 113809185431691)) (lf 7852236853) (lf 66526426882121) (lf 8658034801)) (node (lf 50031738707987) (lf 68723839311917) (lf 794719) (lf 3350935)) (node (lf 100066833784966) (lf 12175256455500821782538) (lf 68727060930667) (lf 3309933)) (node (lf 1450033) (lf 132505178595473) (lf 13724918087124272185396) (lf 100066027552796))) (node (node (node (lf 114910844690577) (lf 138555109113976) (lf 114910844690577) (lf 114910844690577)) (lf 12416639155) (lf 12765570287955625001034) (lf 3482023)) (node (lf 121506840682637) (lf 12953452704) (lf 123709890961569) (lf 3440975)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 139104396091565) (lf 3277173)) (node (lf 97318524526737) (lf 50033618214931) (lf 1990871) (lf 102266795671606)))) (node (node (node (node (lf 10134610055) (lf 113262583201856) (lf 10134610055) (lf 10134610055)) (lf 1466419) (lf 7852499029) (lf 136905641238745)) (node (lf 14161436819) (lf 1116994424628740264) (lf 68725718605853) (lf 3162411)) (node (lf 53328528777233) (lf 113812943986823) (lf 8121098345) (lf 3244381)) (node (lf 1053937981860438154) (lf 936862535504150670) (lf 132506990739632) (lf 85771570872336))) (node (node (node (lf 10403045515) (lf 138552290541646) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 12617996333166656798742) (lf 139104597410012)) (node (lf 117659959222406) (lf 102816283967642) (lf 139103053766813) (lf 3408183)) (node (lf 30239724216359) (lf 15638077641) (lf 1630362445917470794) (lf 3178857)) (node (lf 26941189349415) (lf 53331750363153) (lf 16309313715) (lf 1490998))) (node (node (node (lf 113811198697611) (lf 133055940280416) (lf 113811198697611) (lf 113811198697611)) (lf 16443154611) (lf 136903762043093) (lf 8657969217)) (node (lf 120407060603027) (lf 35738222010417) (lf 6376054863) (lf 3522881)) (node (lf 7046766631) (lf 129207314784459) (lf 68726792478765) (lf 3441009)) (node (lf 35737416622121) (lf 132506252353737) (lf 139104664576213) (lf 117658213859356))) (node (node (lf 7674638256168252850316) (lf 1515577) (lf 121510733439179) (lf 3490065)) (node (lf 990878240020267148) (lf 696397) (lf 1013430876934635680) (lf 3244369)) (node (lf 58827831877675) (lf 14832738507) (lf 1135037413930401964) (lf 3375481)) (node (lf 132503030849705) (lf 12470512451469814947858) (lf 2039929) (lf 119858981978166))))) (node (node (node (node (node (lf 1138823) (lf 138550679928886) (lf 1138823) (lf 1138823)) (lf 132504104607917) (lf 120410953375891) (lf 66527500640313)) (node (lf 3422773267) (lf 66524279136297) (lf 990912328639266970) (lf 3440927)) (node (lf 157236471267354) (lf 14228750536) (lf 7718396003) (lf 3408215)) (node (lf 10994520702001000833034) (lf 15906611405) (lf 62129722499121) (lf 3375485))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 32439284424723) (lf 14832836821) (lf 70926889361469)) (node (lf 3691175955) (lf 32439015923739) (lf 68725987057693) (lf 3440943)) (node (lf 123708011454609) (lf 117661167575174) (lf 66528037642313) (lf 3440993)) (node (lf 4094042157) (lf 53331750412365) (lf 64329148555347) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 133055269191766) (lf 13624500363) (lf 13624500363)) (lf 1089973376486105234) (lf 14430134471) (lf 139104597410012)) (node (lf 6107144219) (lf 33539064504349) (lf 139103322218653) (lf 3211577)) (node (lf 3691307015) (lf 50033081294923) (lf 130307900137643) (lf 3391851)) (node (lf 97318524510375) (lf 132505178595533) (lf 68727597867123) (lf 1785946))) (node (node (node (lf 927837190414786694) (lf 136355146301546) (lf 927837190414786694) (lf 927837190414786694)) (lf 31339772796967) (lf 136904298930377) (lf 3227907)) (node (lf 120409073868939) (lf 11806492703664571351072) (lf 70925010313297) (lf 3293509)) (node (lf 12416524455) (lf 981897982156300426) (lf 13429788193594314162220) (lf 3359091)) (node (lf 35737416605713) (lf 8265082710607389065360) (lf 139104664330421) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 119859250413626) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 1089990970819895442) (lf 13872528070709319761976)) (node (lf 12013707411) (lf 11511308769138242388008) (lf 1810525) (lf 3178789)) (node (lf 2214830097) (lf 5839069255) (lf 7047241799) (lf 3539287)) (node (lf 129204361732267) (lf 1504253957957607498) (lf 13577380161132188794928) (lf 3383707))) (node (node (node (lf 1138699) (lf 117661569302606) (lf 1138699) (lf 1138699)) (lf 11289668611578937106450) (lf 14832803989) (lf 68726792364093)) (node (lf 5838659591) (lf 1414162721943142426) (lf 123709890977997) (lf 3211569)) (node (lf 123158188531856) (lf 7047028807) (lf 136905372803241) (lf 3260771)) (node (lf 11611234445) (lf 44535523123217) (lf 1666395641519816754) (lf 128652524994576))) (node (node (node (lf 918828892453707914) (lf 128657491050586) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852171315) (lf 66526426882133) (lf 8658067569)) (node (lf 3959644171) (lf 35738221977629) (lf 9298154428528259072156) (lf 3506491)) (node (lf 100617059360903) (lf 50033081278475) (lf 1062978719843958954) (lf 3539307)) (node (lf 96768768688270) (lf 114912858284177) (lf 68727597867093) (lf 1982578))) (node (node (node (lf 97317584773263) (lf 138554572243056) (lf 97317584773263) (lf 97317584773263)) (lf 1396146674501828630) (lf 51133398278171) (lf 3326211)) (node (lf 1286173) (lf 106115221553312) (lf 106390194929471084095471648) (lf 3342663)) (node (lf 15637815465) (lf 5436448843) (lf 139104127639757) (lf 3178869)) (node (lf 62126769446929) (lf 63227757764691) (lf 2040051) (lf 123156980039726)))) (node (node (node (node (lf 9597689991) (lf 133053390143546) (lf 9597689991) (lf 9597689991)) (lf 8855301943827497320592) (lf 7852433491) (lf 16712016089)) (node (lf 14161207443) (lf 136902151184567) (lf 53332555816989) (lf 3309861)) (node (lf 6509830161) (lf 5839052807) (lf 196819561267238) (lf 3473755)) (node (lf 129204361715851) (lf 114912858300559) (lf 132507057660081) (lf 3506559))) (node (node (node (lf 9597722763) (lf 131955220676686) (lf 9597722763) (lf 9597722763)) (lf 102816485367955) (lf 47834326425623) (lf 14020102025498287898684)) (node (lf 118209782145159) (lf 12550815898) (lf 121510733455517) (lf 3326259)) (node (lf 1482925) (lf 14564270279) (lf 131957033337000) (lf 3424615)) (node (lf 15906218125) (lf 62128917192781) (lf 16443662515) (lf 138548129792016))) (node (node (node (lf 96216999387271) (lf 138553095848026) (lf 96216999387271) (lf 96216999387271)) (lf 93091568025198314593337364) (lf 66526963769429) (lf 8658034785)) (node (lf 50031738707979) (lf 68723839311901) (lf 6376087639) (lf 3375425)) (node (lf 1384489) (lf 12175328519691929477130) (lf 62129722712141) (lf 3342701)) (node (lf 35737416622125) (lf 132506252353741) (lf 13724936101522781667380) (lf 102265050841116))) (node (node (lf 6493974569610265067656) (lf 12416639143) (lf 12765570287955625000986) (lf 3514795)) (node (lf 720662262378037388) (lf 106115221553312) (lf 123709890896033) (lf 3457359)) (node (lf 1400875) (lf 7315529805) (lf 132507057627309) (lf 3309941)) (node (lf 132503030849709) (lf 63227757748243) (lf 1990839) (lf 105565330604086)))) (node (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (lf 32439284441139) (lf 14564368595) (lf 136905641238713)) (node (lf 46732801122323) (lf 1531963) (lf 68725987057749) (lf 3244331)) (node (lf 53330676293661) (lf 118210990497927) (lf 7584161865) (lf 3342685)) (node (lf 1053944578930204810) (lf 114363102478478) (lf 132506990543024) (lf 95667175669776))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (lf 133603213598867) (lf 12617996332616565440534) (lf 16980541676)) (node (lf 1269787) (lf 35738222026805) (lf 139103322218709) (lf 3424567)) (node (lf 3154452519) (lf 15638143177) (lf 1630362445917470762) (lf 3211625)) (node (lf 1360113478899417126) (lf 62128917192721) (lf 16309182643) (lf 1523770))) (node (node (node (lf 113811198697607) (lf 136354475212896) (lf 113811198697607) (lf 113811198697607)) (lf 12416622741) (lf 123709622509769) (lf 8657838145)) (node (lf 102814874558603) (lf 35738222010401) (lf 778327) (lf 3547567)) (node (lf 3825606697) (lf 129207314800843) (lf 68727060930637) (lf 3457393)) (node (lf 62125695688745) (lf 123709085524113) (lf 139104664576181) (lf 119857237147676))) (node (node (lf 7674638256168252850312) (lf 35737953558581) (lf 121510733439131) (lf 3277079)) (node (lf 990879889489035404) (lf 178126521466952) (lf 123709823844512) (lf 3260753)) (node (lf 32438747488267) (lf 15906480331) (lf 1135039063399170220) (lf 3424633)) (node (lf 106114751783057) (lf 12470512453668838203410) (lf 70926621122665) (lf 123157516910646))))) (node (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 133605361344659) (lf 13872528070710125199448)) (node (lf 5570256915) (lf 66524816023605) (lf 120960977617050) (lf 3473695)) (node (lf 157236471267350) (lf 1630279) (lf 194621209395299) (lf 3424599)) (node (lf 10994736874783114616842) (lf 15906480269) (lf 62129454063665) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 133053792796736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878470707) (lf 16443449557) (lf 68727329366109)) (node (lf 5838659603) (lf 1414163272303001642) (lf 105180088500219139439820828) (lf 3457327)) (node (lf 105563922071696) (lf 1646665) (lf 66528037642281) (lf 3490145)) (node (lf 7315267629) (lf 62127843434573) (lf 64329148555315) (lf 117657408552976))) (node (node (node (lf 7453250302387237781643) (lf 136353804124246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482805) (lf 972895731106496662) (lf 1056863)) (node (lf 50031738724379) (lf 68723570860085) (lf 139103053717661) (lf 3359035)) (node (lf 10846928735012546469894) (lf 58829174317131) (lf 129758144512202) (lf 3441003)) (node (lf 97318524510351) (lf 114912858316945) (lf 66528306159701) (lf 1835104))) (node (node (node (lf 1187857) (lf 138554169589866) (lf 1187857) (lf 1187857)) (lf 31339772796951) (lf 1117012018962530504) (lf 3260675)) (node (lf 837755303000948874) (lf 11806492703664571285536) (lf 53332555735073) (lf 3342661)) (node (lf 15637749927) (lf 1053955576194228362) (lf 139104396091627) (lf 3391859)) (node (lf 62126769446957) (lf 8855378520966094717072) (lf 1135043461982863540) (lf 136349911810076)))) (node (node (node (node (lf 2617434119) (lf 123157785346106) (lf 2617434119) (lf 2617434119)) (lf 132504104607889) (lf 1744981) (lf 16712114409)) (node (lf 14161191059) (lf 106115288719541) (lf 53332555817045) (lf 3195173)) (node (lf 4362346525) (lf 5839118407) (lf 7047241767) (lf 3359067)) (node (lf 129205167038635) (lf 1504253957957607494) (lf 13577380161131920359472) (lf 3408255))) (node (node (node (lf 2885902347) (lf 119860592590926) (lf 2885902347) (lf 2885902347)) (lf 11289920813158069854226) (lf 1761367) (lf 14020102025498824900700)) (node (lf 5838921751) (lf 102816351084699) (lf 139103322218715) (lf 3162419)) (node (lf 160532187676712) (lf 5973352521) (lf 132506789159081) (lf 3309923)) (node (lf 15906218155) (lf 62128917192783) (lf 1666395641519685682) (lf 131951059927056))) (node (node (node (lf 918828892453732493) (lf 131956025983066) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094107701) (lf 53332287348809) (lf 8658067553)) (node (lf 6107127819) (lf 68723839311925) (lf 6510338139) (lf 3522875)) (node (lf 100067236446375) (lf 58829174300683) (lf 129207784521898) (lf 3178861)) (node (lf 96768768655502) (lf 132506252353743) (lf 68727597867061) (lf 2031736))) (node (node (node (lf 114909770817679) (lf 136355683172466) (lf 114909770817679) (lf 114909770817679)) (lf 1396146674501730326) (lf 51133398212635) (lf 3350935)) (node (lf 51129237069837) (lf 12953518256) (lf 106390194929471083827036192) (lf 3342667)) (node (lf 15637881001) (lf 6241755211) (lf 139104127639725) (lf 3195253)) (node (lf 91882494582086001678942224) (lf 63228026200147) (lf 2040023) (lf 131953073193006)))) (node (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 8855301943827497287824) (lf 6241853525) (lf 16712016057)) (node (lf 12013756563) (lf 136902151184565) (lf 68725718605909) (lf 3326245)) (node (lf 6510092321) (lf 12027664488512367419398) (lf 196819158614054) (lf 3490139)) (node (lf 129205167022219) (lf 113813078204559) (lf 132506789224625) (lf 3539327))) (node (node (node (lf 10403029131) (lf 133054732320846) (lf 10403029131) (lf 10403029131)) (lf 133603213615283) (lf 12617996333166656897094) (lf 14020088509751603462204)) (node (lf 100065692762246) (lf 12550750362) (lf 139103053766861) (lf 3391797)) (node (lf 12081004712) (lf 15638012103) (lf 136355079848104) (lf 3457383)) (node (lf 1062946280693907596) (lf 53331750395921) (lf 134706483716275) (lf 1277980))) (node (node (node (lf 113809185431687) (lf 128657893703776) (lf 113809185431687) (lf 113809185431687)) (lf 12416622771) (lf 66526963769417) (lf 8658034753)) (node (lf 85232590957988797898440714) (lf 95509714816837451367415836) (lf 6376087631) (lf 3408193)) (node (lf 3288670247) (lf 120410416455883) (lf 62129722712109) (lf 3285391)) (node (lf 26941189365777) (lf 123709085556881) (lf 13724936103172250435636) (lf 105563585773596))) (node (node (lf 7674566190327676371080) (lf 12282388647) (lf 12765570287955624935450) (lf 3547567)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 123709622460577) (lf 3490127)) (node (lf 32438747504683) (lf 7315628109) (lf 139104127393965) (lf 3342709)) (node (lf 106114751783081) (lf 63228026183699) (lf 1761463) (lf 113261912113206)))) (node (node (node (node (lf 13355835527) (lf 119859653066816) (lf 13355835527) (lf 13355835527)) (lf 63225610018867) (lf 14832804051) (lf 136905641107641)) (node (lf 116558702747794) (lf 33539064487979) (lf 53332555767837) (lf 3309867)) (node (lf 106113677893777) (lf 118211393151111) (lf 7584161833) (lf 3318163)) (node (lf 3288703019) (lf 114363102445710) (lf 132506722107568) (lf 100065222246416))) (node (node (node (lf 13624270987) (lf 123159664394326) (lf 13624270987) (lf 13624270987)) (lf 837769598330101906) (lf 119311441748167) (lf 16980541660)) (node (lf 1946378259) (lf 35738222026797) (lf 123709890928797) (lf 3473719)) (node (lf 3691323431) (lf 14564270217) (lf 1630362445917274154) (lf 3309929)) (node (lf 166029477404714) (lf 101553310987325458780586000) (lf 133605898215603) (lf 1572928))) (node (node (node (lf 783705509597364358) (lf 138553498501216) (lf 783705509597364358) (lf 783705509597364358)) (lf 16443187381) (lf 136904298930391) (lf 3162371)) (node (lf 120407060603019) (lf 35738221944865) (lf 778319) (lf 3178821)) (node (lf 7046832169) (lf 120410416439435) (lf 68727060930605) (lf 3482023)) (node (lf 35737416622097) (lf 132505178546321) (lf 139104933028053) (lf 123155772080156))) (node (node (lf 1812127763) (lf 66524279136309) (lf 121510733373595) (lf 3244315)) (node (lf 2214813719) (lf 1679561) (lf 123709823778976) (lf 3162451)) (node (lf 58827831894059) (lf 13758980237) (lf 1974385) (lf 3449251)) (node (lf 132504104607919) (lf 120410953392339) (lf 66528306077785) (lf 128655075131446))))) (node (node (node (node (node (lf 1204363) (lf 113262180548666) (lf 1204363) (lf 1204363)) (lf 106114751733905) (lf 981902380739747986) (lf 13872528070710125199416)) (node (lf 5570453523) (lf 66524816023593) (lf 120960977551514) (lf 3490079)) (node (lf 157236471218198) (lf 47834058006599) (lf 1917155) (lf 3473751)) (node (lf 10994736881380184383498) (lf 1695823) (lf 13577380161132188991568) (lf 3416479))) (node (node (node (lf 92368641532038) (lf 136352327729216) (lf 92368641532038) (lf 92368641532038)) (lf 63225610002451) (lf 14564368533) (lf 68727329366077)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 105181121517887267174711324) (lf 3506479)) (node (lf 123156108116112) (lf 5436416071) (lf 13282196226605859799080) (lf 3514795)) (node (lf 7315365933) (lf 53331750412361) (lf 64329148424243) (lf 119856431841296))) (node (node (node (lf 918820095555379338) (lf 138552827412566) (lf 918820095555379338) (lf 918820095555379338)) (lf 3825639475) (lf 1777753) (lf 25636634718)) (node (lf 3959644179) (lf 68723570860077) (lf 139103053652125) (lf 3391803)) (node (lf 100617059377319) (lf 58829979623499) (lf 129758144512170) (lf 3457387)) (node (lf 96218744414351) (lf 123709085573321) (lf 66528306159669) (lf 1917034))) (node (node (node (lf 10035389090458612408332) (lf 133057014022256) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 31339772698647) (lf 1794139) (lf 3285391)) (node (lf 981870491076804746) (lf 11806492703664302850080) (lf 106390194929471084095537232) (lf 3162439)) (node (lf 12416589993) (lf 1053962173263995018) (lf 132507057873101) (lf 3424627)) (node (lf 35737416572945) (lf 1728595) (lf 1117027414004367540) (lf 138548935098396)))) (node (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 7084346957107568115856) (lf 5973385299) (lf 16712114393)) (node (lf 10403111059) (lf 136901614297269) (lf 53332555817037) (lf 3227941)) (node (lf 6509830173) (lf 47834057990151) (lf 196819561496646) (lf 3391835)) (node (lf 102816082649227) (lf 1504253957890457670) (lf 132507057856721) (lf 3441023))) (node (node (node (lf 5033385995) (lf 123159127523406) (lf 5033385995) (lf 5033385995)) (lf 11289920815357093109778) (lf 48934106587159) (lf 14020102025498824900668)) (node (lf 47832446984199) (lf 102816283967642) (lf 123709890977949) (lf 3277107)) (node (lf 1417385) (lf 7047094345) (lf 136355549880520) (lf 3342691)) (node (lf 11879686285) (lf 53331750412305) (lf 1666395090623021106) (lf 133050571571216))) (node (node (node (lf 96216999387275) (lf 133055537627226) (lf 96216999387275) (lf 96216999387275)) (lf 7852204085) (lf 66526963769431) (lf 8658067521)) (node (lf 6107389979) (lf 35738221912093) (lf 6510338127) (lf 3277117)) (node (lf 95668787273862) (lf 58829979607051) (lf 1941613) (lf 3244397)) (node (lf 96218677297294) (lf 123709085573265) (lf 66528305913909) (lf 2064508))) (node (node (node (lf 97317584773257) (lf 138554706460786) (lf 97317584773257) (lf 97317584773257)) (lf 1396146124410372118) (lf 50033349713947) (lf 3449251)) (node (lf 121506840682651) (lf 12953518240) (lf 123709890961617) (lf 3359055)) (node (lf 15637749897) (lf 7315497035) (lf 139104396091597) (lf 3228021)) (node (lf 106114751783085) (lf 63228026216531) (lf 2039991) (lf 136351119769646)))) (node (node (node (node (lf 13355786375) (lf 138550948364346) (lf 13355786375) (lf 13355786375)) (lf 8855301943827363070096) (lf 7852466261) (lf 16711884985)) (node (lf 14161240211) (lf 136902151184553) (lf 68725718605901) (lf 3211559)) (node (lf 35736342732817) (lf 118211393167559) (lf 1908841) (lf 3539291)) (node (lf 837765199746654346) (lf 114363102478534) (lf 132506990739664) (lf 1179664))) (node (node (node (lf 13624254603) (lf 136353267253326) (lf 13624254603) (lf 13624254603)) (lf 102816619585683) (lf 12617996333166656897046) (lf 139104664527069)) (node (lf 117659959222418) (lf 102816283967642) (lf 121510733389981) (lf 3359031)) (node (lf 1368103) (lf 14564335817) (lf 1925227) (lf 3506535)) (node (lf 1433647) (lf 62128917192777) (lf 134706483585203) (lf 1425454))) (node (node (node (lf 113811198713999) (lf 131956428636256) (lf 113811198713999) (lf 113811198713999)) (lf 12148170901) (lf 123709622509781) (lf 8657969249)) (node (lf 102814874558611) (lf 1581121) (lf 778331) (lf 3440961)) (node (lf 3825541159) (lf 129206509478091) (lf 68726792478797) (lf 3375473)) (node (lf 62125695688749) (lf 132505178579089) (lf 139104933028083) (lf 113260167282716))) (node (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3383707)) (node (lf 990879889489084564) (lf 630857) (lf 123709823844560) (lf 3178833)) (node (lf 58827026571307) (lf 14027432139) (lf 1080994218401956012) (lf 3252619)) (node (lf 97318524493969) (lf 12470404365078758055954) (lf 136355683942582) (lf 117659958689846)))) (node (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 32439150206995) (lf 16443416787) (lf 1121530463204868280)) (node (lf 116560313360530) (lf 33539064487963) (lf 68725987057741) (lf 3326251)) (node (lf 123705863938193) (lf 117661570236615) (lf 8121032777) (lf 3375457)) (node (lf 4094009387) (lf 113813011087502) (lf 1085497268139327664) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 128657222615126) (lf 11476885643) (lf 11476885643)) (lf 1089973376620331187) (lf 14564384979) (lf 16980476124)) (node (lf 1946378251) (lf 35738222026781) (lf 139103322218701) (lf 3506487)) (node (lf 3691372583) (lf 8560262142083443769480) (lf 1630361895557480490) (lf 3342697)) (node (lf 166029477404710) (lf 101553901283135817486237712) (lf 1099011914909499570) (lf 1687630))) (node (node (node (lf 927820697673220230) (lf 131957099724906) (lf 927820697673220230) (lf 927820697673220230)) (lf 1098979476296319124) (lf 136903762043081) (lf 3187075)) (node (lf 120409073885339) (lf 35737953509409) (lf 1843297) (lf 3195205)) (node (lf 7046897705) (lf 129206509461643) (lf 13429734148749316948012) (lf 3506545)) (node (lf 62126769446959) (lf 132506252353681) (lf 139104933028021) (lf 128653330300956))) (node (node (lf 3422740499) (lf 35737953558569) (lf 120410684874907) (lf 3359007)) (node (lf 157232310468630) (lf 1745097) (lf 123709555343520) (lf 3293523)) (node (lf 58827026554891) (lf 14832771277) (lf 62129722695761) (lf 3187075)) (node (lf 132503030849681) (lf 133605361361107) (lf 66528306077753) (lf 131953610063926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fae3d481e10fd5 0x1fa60f081eb0fd1 0x1fa43cd81df0f41 0x1fa619b83028f37) (w 0x21ce1cf83310735 0x1a8a33fc78b0cfd 0x146442d48758efa 0x21e63c586d290ef)) (q (w 0x45443dc0cf0201 0x21f64288815099a 0x1dea36cc6750db1 0x1df43ac487f8efa) (w 0x33c40647598ef6 0x1dec3be87229103 0x1dee26884ec8e47 0x1c7a441c5190c09))) (q (q (w 0x1e2432348858cfe 0x1e2c3c448878cee 0x222e323871f1113 0x1e2c362488d89da) (w 0x1cd633887348d8b 0x22243bc488f8a2a 0x224644186471113 0x1fa2449c35b0901)) (q (w 0x225e1ce889586ee 0x1e2444cc78b0ead 0xf141e583029137 0x227e33a8688913b) (w 0x191c3ca80cf0206 0x228e3bb874e9143 0x229609685610d1e 0xbec2b088a30dc1)))) (q (q (q (w 0x19e639386788ac3 0x6ea451c191039d 0x77c17348a7827e 0x22ae3c986469153) (w 0x1a2432386750f29 0x1a943ae86848d13 0x22be15f87e0915b 0x542458c3050739)) (q (w 0x22ce0e581cf02c2 0xe7a45ac0cf0205 0x5f40de4897912e 0x45408887a8916f) (w 0x22ee22787c09173 0xb9c27686030b19 0x22f6369871f0eae 0x1ab245fc23b0011))) (q (q (w 0x8b434586ad8efe 0xa04134422d825a 0x230e16082e09183 0xcc419083c30605) (w 0x72c01e8548918b 0x23264568102918f 0x18ea11ec2550479 0x1a4409648cb835a)) (q (w 0x15942cb48cd8cce 0x13f420d8894919f 0x2256243848509f6 0x1c64468c7770dc1) (w 0x1512252c4a505f6 0x63c00448d38aca 0xacc15a823711ab 0x1e143c3872091af))))) (q (q (q (q (w 0x23661e684fe8e43 0x1c9233bc6770f05 0x1d7437948db8e4e 0x237610482f28de7) (w 0x1f1246fc3d909fd 0x1bd2470c7bd0cb6 0x238e35386f58e4e 0x22337c66f0d75)) (q (w 0x1c32472c0d701b6 0x19cc365470d8f16 0x1b1e3c386c691cf 0x239c38a48e98d02) (w 0x201432d880c91cf 0x23b6327885c91d7 0x23be424865b1039 0x1a5417d866d0dc9))) (q (q (w 0x23ce1e3830291e3 0x13ec27f84bf0976 0x23de25588f291eb 0xc0a3c7c78f0c8d) (w 0x121a47cc4bf0976 0x1a9247dc4b506aa 0xf0418148fd8ce2 0x1ade3c586b691ff)) (q (w 0x1c12480c26d0da6 0x240e34187058efa 0x19bc34149058872 0x179c1c08638920f) (w 0x19d43b049098606 0x1d743c847618b1a 0x6fc352c6470d4a 0x243633a86a89217)))) (q (q (q (w 0xbc2487c7050de1 0x12d4181491183de 0x1fdc22788009227 0x1e1c3c249158ff6) (w 0x24663398686922f 0x1fec40f828110b5 0x1b0c3c0868c9237 0x1c9427546c3825a)) (q (w 0x7bc09a491d8ce6 0x6fc33986a6923f 0x199c35746738d0e 0xbea333c691045e) (w 0x19b434a46878dba 0xd74243466d825a 0x1a560fa891e8d23 0x247e17681a90561))) (q (q (w 0x722346c68d0259 0x6442a449218322 0x24960fe82ec9247 0x22493c2390f95) (w 0x1e2c3774929846e 0x1e2e1ec88f88ddf 0x1c0c495c7870e1d 0xa2e361828a925b)) (q (w 0x24be3288659104d 0xe34498c6f30d09 0x1934324885a9267 0x194432b885a926b) (w 0x207c3298826926f 0x196c32a885a9273 0x19cc07f49399272 0x1aee43a86ba8ce7)))))) (q (q (q (q (q (w 0x1f2243ac20305e1 0x24f63e7893b8c96 0xe741cb803d00b9 0xe5c1bc8302927f) (w 0x12024a0c3c109fa 0xafc3f3494386ba 0x21e43c449458582 0x7223c4c64705ca)) (q (w 0xf340f9859b035a 0x251e28c851290f3 0x2152144c6c30511 0x30c42446c38a06) (w 0x22b408249498fba 0x23142ce494b837e 0x166419c8534918b 0x1c9c3c9494d8b36))) (q (q (w 0x1a2634481048f27 0x24dc42b865310d1 0x253e11882b0926f 0x254619b833b0b39) (w 0x2122338c6710eb5 0x1d6e3ee885d0932 0x254e164817d0551 0x255609781330531)) (q (w 0x9024abc1dd05cd 0x256615882b5012a 0x1b244adc77d0ecd 0xe7c1bb83668d93) (w 0x22643a0495d873a 0x16641c085788e83 0x257e0b688998b3a 0xe044b0c5350b39)))) (q (q (q (w 0x258e4a6857905fa 0xde41b2496592be 0xaca4b3c4850912 0x58c0a64969846e) (w 0x25b609f87f892d7 0x16ac31886770ec5 0x19de32282250592 0x182a3b1c4d10f89)) (q (w 0x954159496f8ef2 0x25ce0d4813492e3 0x6244bac1670269 0x7024bbc1cd039e) (w 0x1dfc32e49798d76 0x4b4000868b12f7 0x25fe0bb817f12fb 0x259a3b2c7870ec9))) (q (q (w 0x17b43e049818806 0x218c14088209307 0x17ac2f68842930b 0x21b42f88844930f) (w 0x17d43dc4987930e 0x197c32e80009313 0x197e19883228cbb 0x262e0cc81a905d9)) (q (w 0x16b24c6c0210739 0x197c1cd498f8b86 0x6a40cd465f873e 0x264e3c386a09323) (w 0x26560e789910399 0xbb24cbc2810f99 0x5f43f749998412 0x5f43dd47ef902a))))) (q (q (q (q (w 0x26761e483029337 0xff41c183970af6 0x110e24484870886 0x18c233ac6750d99) (w 0x128c31646cd8b86 0xfc020854c933f 0x15140d684429343 0x17c4284835b0a9a)) (q (w 0x166c19c83e28887 0xf42a649a38b32 0x7842c649a58076 0x15942a349a78776) (w 0x26ae2e086389353 0x18f24d6c1910395 0xeec2c649af8b82 0x26ce2b286389363))) (q (q (w 0x14224dac5f50f81 0x17cc28449b78bd6 0x244e25889129373 0x100c24449bb8902) (w 0x10942f349bd81c2 0x16a42a789aa937f 0x270607084849357 0x72a4e1c75d0e8d)) (q (w 0x72a4e2c1ad0362 0x894153416182c2 0x27260be853c938f 0x1ae44e5c7870e85) (w 0x273e20f8408939b 0xe724e8c29105d9 0x96412049d38792 0x275e2c9857693ab)))) (q (q (q (w 0x261a4ecc5030a7d 0x1df43a249878a06 0x1d9e2d485390ece 0x1d0a4edc6750549) (w 0x153c29c47439326 0x2776214863e9327 0x1bf636e877f0df9 0x20e24efc5710269)) (q (w 0x12a447b49e18b86 0x278e27d84ff11ef 0x162a4f2c3cd09ed 0x7743d649e783a2) (w 0x6dc0ef87ed8fda 0x1fb63cd87ec93d3 0x12224f5c5510c65 0x15442c549ed8802))) (q (q (w 0x1cce3be873293df 0x1f523bec4ab0605 0x108c18149f18592 0x27d618b839693e7) (w 0x14d24fbc133042d 0x27e62cb859b02d6 0x27ee22b845b0605 0xc0a4fec4630605)) (q (w 0x27ec22249ff8666 0x1df2500c37908f2 0x4bc109477d8952 0x140c4104213842a) (w 0x26ae4d58538842b 0xe5a47fc3c711fd 0x1d843544a03879a 0x44bd86dc8d53))))))) (q (q (q (q (q (q (w 0x8f417746dd85f6 0xbbc0b38298847b 0xf64181476185e2 0x13fc1bf84fa92f7) (w 0xbf41808465140b 0x28261ed8302940f 0x4b2505c2390571 0xcdc27d48f191e2)) (q (w 0x109431c4a0d89fa 0x193432d8828941f 0x284e1dd84ec9423 0x4d23afc7270ebd) (w 0x6c0044a1582c6 0xd6c1cb4a178072 0x286e256863c9433 0x1a52333c6670259))) (q (q (w 0x1e1c3404a1d851a 0x48c1ea84fc943f 0x191c44486089443 0x13a2511c5c31113) (w 0x24ac3c6488b9116 0x289e3238471144b 0x28a6266864d0922 0x1b72515c5f10a11)) (q (w 0xd92516c3430696 0x28be24284810082 0x28c613589070209 0x28ce32782d305c5) (w 0x28d612c85b70bcd 0x13dc27d811f07c9 0x15e251bc30105fe 0xa8c2d74a398706)))) (q (q (q (w 0x17043024a3b8a7e 0x154429c4a3d8a2e 0x1c3e50f870e947f 0xef417d88d10df1) (w 0x234623089fc877b 0x11d24bdc3d312f5 0x28e24fec3490186 0x287e2ce85970362)) (q (w 0x11c43a3875d0e25 0xac23a3c3490a7e 0x2214276475d84b2 0x29060608100910b) (w 0x290e3cb810b0f69 0x24fa0b0c161039d 0xe6a522c39d0036 0x1da2523c0410072))) (q (q (w 0x1da638a85a90e4e 0xd5c524c56b0a89 0x1c963af87249497 0x1d7e28d83b70b0d) (w 0x4d2483c90704d5 0xa5c09a4a4d8ad2 0x22164428100949f 0x402528c3ad0b0d)) (q (w 0x13b2482c0ad120a 0x1e4c3844a53874e 0x295621c87938c8e 0x65a52bc78d0c8d) (w 0x128c4454a59835a 0x2976248888a94b7 0x191c3c287870f19 0xbea3c6c62d0f0b))))) (q (q (q (q (w 0x1e0c31746e58dca 0x15ec0d6854c94bf 0x1c26393870894c3 0x1e5252ac0ad14a9) (w 0x191c1558a638cea 0x1b0636d86c094cb 0x1b6e323826b0f2a 0x299e1cd801d072d)) (q (w 0x299a534c2c9054d 0x299c1914a6b879a 0x119427b4a6d872e 0x29c612785d294df) (w 0x13da539c0ad0201 0x191a53ac3830702 0x1c743b9489b9136 0x174e17d85d30dc6))) (q (q (w 0x4d253bc5190a1d 0x1b8417d4a7984aa 0x29ee00d839c8dc3 0xaaa53ec5d70c71) (w 0xd5c5364a7f819e 0x2a0e18188ff1503 0x2a161ac84ab0901 0xbea543c0cf08e9)) (q (w 0x6942b046e38dc6 0x1c8e39186048ac3 0x149a2e8c7730ba1 0x2a26287851502b2) (w 0x2a2e1f883e91459 0x1c5237ec6fd05f5 0x38c24447158e4e 0x298e53186468e4f)))) (q (q (q (w 0xd8a546c0ad04d5 0x2a3e2a385450086 0x18e2531ca63054d 0x80c09a4a918976) (w 0x82c10281349527 0x191c5128472952b 0x13f421184fe944b 0x2a662548892952f)) (q (w 0xe2254dc5170b31 0x2440044a9d861a 0x24ce4998102953f 0x220a3f6c2d70fd9) (w 0x135c43d48838ca2 0x284e32b8a1290f7 0x297251bc4bd146d 0x13444424a5d899a))) (q (q (w 0x24ce26e8932910b 0x22f24a0c2fd1281 0x19a400048bd8caa 0x19ae33580008cd3) (w 0x2330c6610001 0x199400046638cc6 0x1996345812c8003 0x4b2345c68f0259)) (q (w 0x1ad4129412d8d26 0xbee36f82fa84a7 0x191a347c7950c8d 0x1e1c12946478f22) (w 0x1a4e3bf86e684a7 0x1db234cc77f0d31 0x1e0433046b58f02 0x1a363c0868c8cc3)))))) (q (q (q (q (q (w 0x1dba17dc78105f5 0x1ddc33146df8eee 0x1a2e3bb868a8cc7 0x1caa370c7770dc1) (w 0x1d5437d46e78eaa 0x63aa80008df7 0x19a237fc71d0dfd 0x1c7437146698e3a)) (q (w 0x1a7e368869e8dc7 0x19aa359c6d10d65 0x107c51a466b8da2 0x1c761c089d68da3) (w 0x29ca395c64f1185 0x193452e475589b6 0x1dbe26d8a548edb 0x1dde228844b0dc5))) (q (q (w 0x1dfe32386f3071d 0x25823c0c3491539 0x1e1e2bc81b1025e 0x314534479193f2) (w 0x230e15f82e28f2b 0x23c24b0c3830b35 0x148447849d7865a 0xfc0cc4a358a3e)) (q (w 0x297604b82b294ab 0x162a534c8870da5 0x82409a4a739136 0x2a861aa8a6c953b) (w 0xd9a551c56f13f1 0x2a961ce8397007a 0x165c2ce81b10af1 0x2ac052866a954f)))) (q (q (q (w 0xb443364aa9820a 0x2ab624c89fc9557 0xf54557c11f09f9 0xec0cc4ab18982) (w 0x2ad653482e69567 0x1212539c55114e5 0x120255bc0bb07ce 0x24640804ab986ee)) (q (w 0x7441784abb9156 0x16a44ad86f0957b 0x2b06188838c957f 0xbba561c7830c61) (w 0xa545274ac584f2 0x2b1e53482e2949f 0xf400183230739 0x29b4565c3671593))) (q (q (w 0x2b3e2d38630959b 0x59c568c2010269 0x2b4e17782f1051a 0x18f24f3c54f13cd) (w 0x6b42bd4ad5883e 0x2986530854495af 0x2b6618783071459 0x2a3a39ec6e30e79)) (q (w 0x1b8c3a84adb8aca 0x2b760d387518abe 0x10d429c89c30e0d 0xfbc1a4830d0a06) (w 0x2b86533800895bf 0x23c2571c47f148e 0x23c22aec55d0ab6 0x177431e4ae58ab2))))) (q (q (q (q (w 0x2ba62ee863895cf 0x11ca530c35b14c1 0xaca24cc0c30932 0x1c42575c0bb0432) (w 0x1da42384aed92b6 0x2bbe28b85968ed3 0x158a578c3790a89 0xfe2579c5390342)) (q (w 0x176c09a43f98dfa 0x289e1a48a268dfb 0x2bd61a485030a71 0xc0a57bc66b0dd5) (w 0x1d4a263c4c5098e 0x108c5074af98cda 0x2bee2a8862c941f 0xbc22afc74f0abd))) (q (q (w 0xcc42cb4afd841a 0xce42cc4aff866a 0xc3c1c74b018b36 0x1814538860a9607) (w 0xdc41b6838894e3 0x2c1e1bd8364960b 0x129a584c2650455 0x151238cc6e10e32)) (q (w 0x1582585c56706b2 0x14642c3858d06ea 0xdd41b685388ac3 0xbd610682f4961b) (w 0x2bea390c72109d1 0x96409a4afb8b86 0x18f42db82b2961f 0x2bbe577850e9623)))) (q (q (q (w 0x233a589c0df0565 0xb9a58ac3370676 0x36c15a4b178da6 0x102258cc19501b7) (w 0x2a1458dc487012e 0x2c7618084ab06b2 0x120258fc97b09f9 0xa1c3954b218812)) (q (w 0xb043c4472b83d2 0x2c962a7859e9647 0x10d2593c0ab1459 0x18043184b29861a) (w 0x297604c8a5c9657 0x2cb615981a914a9 0x157414381e905c1 0x18cc31885cd0b96))) (q (q (w 0x156e2ad8586965f 0x2cc658f845709f5 0x25c599c365090d 0x2cd65178409000e) (w 0x2a3a59bc5c11435 0x222259cc5650a12 0x12cc1814b3b935e 0xe0c56b44b3896e)) (q (w 0x61225bc5450a9a 0x6160ce868b0d36 0x18e234dc91d1155 0xd044d5491d8ade) (w 0x26ae242848707ce 0x2b5e1f980a50875 0xc0a59ec5670a89 0x11641814b3f8a52)))))))) (q (q (q (q (q (q (q (w 0xdfc3f44b4188be 0x159c2cb47e98846 0x2c6e58d84809687 0x29225a2c2c105c5) (w 0x15b431f435986b2 0x2d1e2ef863c9493 0x1bb25a4c0e10011 0xc341c64b4b8cd6)) (q (w 0x199434c8182969b 0x1e3c4ad85a8969f 0x2d4e4b4800896a3 0x2c6000867b0161) (w 0x83a33dc5df0269 0x25ec4674b558352 0x2d66118813496af 0x16725adc2bd0cc9))) (q (q (w 0xfbc5944b5d8742 0x2d0e4bd8b429653 0xc0a3c9c7931651 0x2d2c1a94b5f86fe) (w 0x2d862b8863a9697 0x244c181856f14f9 0xc0458d4b6387fe 0x29b25b2ca61096e)) (q (w 0x224a5b3c3970666 0xd5458d4b698836 0x7b434686aa96d7 0x16bc12585d483db) (w 0x177418146ab8b52 0x2dbe2b6863a96db 0x2dc6214841f1125 0x2daa5b9cae70605)))) (q (q (q (w 0x2ba41814b758602 0xd6c5b24ae99226 0x1c96392858a96cb 0x18fa5bbc4b3090d) (w 0xe6a2b5c3030ad6 0xd7c2a68b798076 0x2da62118b6896f7 0x2cf25bec6d10c81)) (q (w 0x25c571435786ae 0x2b8e1ad8893090e 0xbec00886e90629 0xbec3744b3d8a22) (w 0x2dfe17f84c88dd3 0x2e060f281e90cd9 0x2e0e290813d0a21 0x4125c2c2630c0d))) (q (q (w 0x38c0044b87815a 0xbba5c5c0e11713 0x1b8c2e84b8d823a 0x18b412884170ba3) (w 0x3842444b8f8c66 0xdec2cb4b91880a 0x26761e1899c9727 0xc0c1e48529154d)) (q (w 0x2e5e1e489f4972b 0xc0a540c2fd1501 0x283e2b28b15141e 0x1e1a5ccc0ad10f5) (w 0x2e4c553478786f6 0x1e1e3c389f89737 0x8aa5cec70f020d 0x8642d74b9f8d5e))))) (q (q (q (q (w 0x1dce37187729743 0x13b25d1c1810a7d 0x15bc31f47238e46 0x2e9e1c08302974b) (w 0xb9a5d4c3010aed 0x1b4c276860b0b0a 0x1e3c44388db10fe 0xc641ce45859156)) (q (w 0x2eb61f784369757 0x16325d7c3ef0869 0x22fc1594bb18a32 0x11c4496843a9767) (w 0x239e47382a8976b 0x2a922b5c8f90ad5 0x2c545524bb78666 0x23e25dcc2fd0666))) (q (q (w 0x13fc27e8bbb88c6 0x2efe2ed863c977b 0x1d225e0c5db0c75 0x80c54e4bc38dea) (w 0x2f1e33a82a8978b 0x2f2618183830b2d 0x28ba5e5c571149d 0x10225e6c3030836)) (q (w 0xf044684bcf8132 0x2f4e25689e497a3 0x15bc31c86190b2d 0x2f5e0d8863a97ab) (w 0x1c961dd87251425 0x2f662e685cb0ab9 0x220a1bec37d0091 0x3142394bdb8b86)))) (q (q (q (w 0x152e2da854a97bb 0xae22dac91b0c0d 0xb243194bdf8322 0x148c292855c97c3) (w 0x149622988f08a47 0x2f8e06380cb0cd5 0x2f9614282cd05c5 0xb34171824f0c61)) (q (w 0x74c0ec866497cf 0x130425e830297d3 0x2fb61b9856297d7 0x2fbe0e981d90259) (w 0xad25f8c4bb0c7d 0x7f40e44bf381be 0x2fde02981cc97eb 0x225fcc1910569))) (q (q (w 0x1641cf4bfb80b6 0x2ffe01181ce97fb 0x300624380970901 0x2d0e2308b4311a1) (w 0x300e211841b0909 0x301628385bf0bed 0x10d2603ca0d08c9 0xac2604c477125a)) (q (w 0x10942324c0b846a 0x151c1bd8362981b 0x1dcc5384c0f8a9a 0x37c58884848ee7) (w 0xf3c27e4b118972 0x304e10082f09823 0x27fa11dc23b0565 0x27fe1cd839d06f2)))))) (q (q (q (q (q (w 0x73260ac65b1155 0x17b429a4c1780ae 0x18fa60cc33514da 0x5940a84c1b8362) (w 0xad404a82b0983b 0x30c26b8102983f 0x308e09b81ce9843 0xe72577c73515dd)) (q (w 0x1212612c31d00aa 0xf241cb4c279226 0x30ae2a7853a9853 0x30b609781f31299) (w 0x2172354c6a9037d 0x24041734c2f947e 0x121c20e8b5e9203 0x4bc0cd4b5f8912))) (q (q (w 0xfc4ca88b302a2 0x6b409a4c319166 0x30d62ac862e9867 0xad261bc19f12f9) (w 0xf443d44c39831e 0x30ee0ef81dd10ae 0x29662a68a590a89 0x6f461ec7430a79)) (q (w 0xe6c1988b5e987f 0x4ec4be4331873e 0x1b242d6413b8282 0x31060f0879e8d93) (w 0xc52621c2250b59 0x1d942d646e98dd2 0x311e48681ba988b 0xbb2624c22504d1)))) (q (q (q (w 0x23ec1814c4b8406 0x102420e8486989b 0x107420447278e4e 0x274e18c89d2989f) (w 0xf2455383350739 0x12c456a8c2698a3 0xb141524c5385fe 0x12f447f421b8436)) (q (w 0x15d431f4c5589fe 0x3166281853a98af 0x316e27f8a9713fd 0xc8a62ecbd109f9) (w 0xccc1914c5f866a 0x318e28185aa98c3 0x1532632c5290b2d 0x92633c54706f6))) (q (q (w 0xec42c64c69863e 0x1a9635281c098d7 0x2072485c13f1215 0x4fc3fd4c6d8eda) (w 0x21ac52d87e098df 0x31ce056843698e3 0x31d640f81130f41 0x1f0c63bc4910f9d)) (q (w 0x201c06087d698f3 0x204406087e098f7 0x31fe25184e898fb 0x28c2640c5690a8d) (w 0x192c2c34a31815a 0x32161d6838a9907 0x1a3a528c65714a1 0x1a724edc2c113b6))))) (q (q (q (q (w 0x18fa643c1830cd2 0x722644c54f0916 0x307c50bc1cb142e 0x10a42f34c8b856a) (w 0x62409a4c8d8c76 0x3246227881a991f 0xac2649c0990911 0x325e0c68c9584e2)) (q (w 0x72264cc9b9181d 0x292264dc16702c6 0x101a524c56d191a 0x27742f34407883a) (w 0x73c0c5899493bb 0x32762b88c2c991b 0x327e0c5856d0a8d 0x1792650c2550561))) (q (q (w 0xeec41945e593ba 0x124c3f349dd875e 0x15a44a64ca38922 0x329e1468134994b) (w 0x1662654c97b0b39 0xd241c44cab8aca 0x32b61a487c68713 0x214a653c291194d)) (q (w 0x328e65187db0946 0x21824f0c9e11069 0x170c3d74caf8b86 0x175c31d4cb18f66) (w 0x32d60b389729967 0x1f3265bc30d0fe9 0xe0c2bb4cb99176 0x18f431d81911977)))) (q (q (q (w 0x32fe12e8ca1197b 0x2852660c233055d 0x6446074a1592e2 0x330e0c8854c981f) (w 0x331617e82ff0995 0xbca3adcca30eb5 0x32ec31e4cc7852e 0x111c27d4cbb8c76)) (q (w 0x64444c4cc98916 0x32fc1774ccb8392 0x17c423d8406997f 0x5245fb44078b7e) (w 0xf561ea8a0888f7 0x7e45fbc1f30269 0x23e448984c8999b 0x333e21484c706fe))) (q (q (w 0x275a668c18b1901 0x68c0ad824d06e2 0x1624317862d0b0e 0xeb427549d78c96) (w 0x73401d819a99a7 0x58c0978c9b19ab 0x14642c44c9b82ce 0x2c2266cc1df19af)) (q (w 0x1992584c24700fe 0x159431f46938d26 0x167e294859e99b7 0x333e31d8ccf0c7d) (w 0x18ea66ec04101c9 0xa5c1764cdf8bbe 0x338e4bd84f699c3 0x49a672c5650c75))))))) (q (q (q (q (q (q (w 0x24343854ce787a2 0x33a61a484748e17 0x339a675c3dd0605 0x1212673c59b079a) (w 0x5f429d4ced81be 0x33c647181be99df 0x22679c35b0735 0x194c4384cf59802)) (q (w 0x207a49ac93510ba 0x190a476ca1111da 0x223c3234a11898e 0xfbc5da488f8a06) (w 0x33de4da87b8976b 0x1f1267cc3ef17b9 0x33f63e68cfb889e 0x33fe0fa829105e5))) (q (q (w 0x340617f830107c9 0x2192681ccfd0f81 0x7bc1764d058692 0x722684c1351a0f) (w 0xe8427b4d0b8076 0x17d464888269a1b 0x64c4634c918bde 0x342e68581cc918f)) (q (w 0x18fc01a83850091 0x732687c0f701f6 0x3142688c16b02ca 0xd9c4394c5185fa) (w 0x14ac44c4d1385fa 0x345e25788949a2b 0x346627e845711fd 0xc0a68dc9fb09fd)))) (q (q (q (w 0x6c438e4d1d8bc6 0xdf601b837c8e3b 0x54263ac8b918e9 0x33ec3e04d1f8046) (w 0x2a1e26b8a8699f7 0x31924f7c64b13dd 0x19243664d218792 0x27ae32589ea8d9b)) (q (w 0x2eb2639c4db18e5 0x13544fe4bad89a6 0x1e0626a878093fb 0x40a24cc4d70931) (w 0x13545564d2389ba 0x349626b88b4955b 0x2b5a594c4d51651 0xcdc5dc4ad789b6))) (q (q (w 0x2f963248be49773 0x30525c3c4db170d 0x195c6694c1589a2 0x29260998a4899a7) (w 0x250266cc65119b1 0x17b44fc49418602 0x1e4e26a87929a4f 0x32fa4ffc42313fd)) (q (w 0x4bc6524cbf8266 0x34560978d14994b 0x288a448c6511121 0x13543a34a238c92) (w 0x2c0e26c8b028e8f 0x3022550c2fd1541 0x195c3924c0989a6 0x2f9e3278be68e4b))))) (q (q (q (q (w 0x2aa2391c6530e45 0x13743bf4aa989b6 0x34ae26e8b4c9a53 0x186030800300c5) (w 0x18e05b80050171 0x2eba05bc6570ebd 0x133c64240b989a6 0x2ebe2678cd28ebf)) (q (w 0x27fa57dc65115f5 0x13545134c858fd2 0x2ce617e8b38944f 0x276a591c64f1645) (w 0x134c5da49db8c9e 0x2b7e26c8ade976b 0x1e222b0c6510ac1 0x6b42bb4cd3857e))) (q (q (w 0x34be2dc85089a5b 0xd9a698c95505d9 0x1f9a699c04108fa 0x39269ac85d021e) (w 0x32a269bc003000a 0x122c2424d3983fe 0x34f60d388f09a77 0xcc269fc5030a21)) (q (w 0x154c4784d4186b6 0x35160118c1c9a87 0x66a6a3c28d05d9 0x150c0218d49835a) (w 0x35362f785349a97 0x342e0e48d0b1a91 0x144a6a4cd470269 0x1cbc2824d4f861a)))) (q (q (q (w 0x354e18688389aa3 0xc8a6aac1471299 0x10c32f4d579a26 0x356e28c88709ab3) (w 0x281c27e89f309fd 0x1514021819693e7 0x1a5c0a241978a8e 0x1ea41d8882e9abb)) (q (w 0x358602c80089abf 0x1b324c6c05b1319 0xd6c4394d638592 0x359e5b288509acb) (w 0x319e2a38c670af5 0x197a6b4c51910c5 0x20f26b5c00306be 0x35b642c8849175a))) (q (q (w 0xc826b7c3490a7d 0x7f4178432185fe 0x35ce1c2804a9ae3 0x15126bac0d70011) (w 0x35e62cd8d778726 0xaca6bdc08f0565 0x35f6099894f14aa 0x14047814f04ed)) (q (w 0x1594256863e9aff 0x360e10489d09b03 0x2d862b885e516c1 0x4d26c2c12305dd) (w 0x170c4334d87929e 0x70c1764d8990d6 0x67c5a74d8b929e 0x1b3e46686ce9b1b)))))) (q (q (q (q (q (w 0xbb26c7c5c31001 0x39a6c8c29703ea 0x364e60f82b50082 0x181a6cac4f516cd) (w 0x324c1594d978a32 0x6446454c9381c2 0x2fc05e866a9b33 0x367606f84869b37)) (q (w 0xaba6cfc1ff0395 0x14c0e742af8462 0x8041038b589b43 0x8e611c82b09b47) (w 0x18ea6d2cb810dc9 0x8e452445e58bca 0x2ea42f34239831a 0x9745d4ccbb0bca))) (q (q (w 0x36a623e8d929b4f 0x17926d5c01904ed 0x151a6d6cba90362 0x12226d7cc670362) (w 0xf9c69d4db18682 0x19243c286cc9a77 0x36ce0708a168f0b 0x1812561c8871585)) (q (w 0x19242ae852308a2 0x36de112826a9b6b 0x1eea6dcc4db0f81 0x170c33b8dbb8566) (w 0x2a7c67b85ed0f9a 0x280423e835d0032 0x1ed42458397073a 0x10b425687cf095e)))) (q (q (q (w 0x1f1c2f887cb0a06 0xc0c6dc83171432 0x19de3b184ab0952 0x1f0a480c6451201) (w 0x19de33b8a0189ae 0x170c6dec5f10f95 0x19dc47b8a009b7f 0x13743df46778ec6)) (q (w 0xaaa33bc6771b83 0x120405d83e70d92 0x4fc3fa46c9890e 0x371606087da9b87) (w 0x22da6e3c1031a4a 0x1ee261ec17d187a 0x41429d8987015a 0x1a8435389cb1232))) (q (q (w 0x1eea6e4c763037a 0x5cc0be8dcb856a 0x3bc3db87c71b92 0x17bc468863d024e) (w 0x15942b785910c3e 0xbbc084863b0a9e 0x8340e889250bf2 0x80c4cc867b05da)) (q (w 0xd24424499985da 0x33c6e24dc9905e 0x18ec5e589989b8b 0x9a24ccc9990c22) (w 0x140c09f8cef139a 0x104c39e49cd844a 0xcac0ae852706de 0x145429f85af0b56))))) (q (q (q (q (w 0x5f44e681bb0a22 0x270c39a88fd0a06 0x9a435c87650d7a 0x1f0235cc13f044a) (w 0x194c34d46bd815a 0x3dc01a80488e7b 0x194c44640fb81f6 0x6c0cd81ca939b)) (q (w 0x30c3e9419b8006 0x66e0cd81509797 0x349235ec6bd0f71 0xe2a6e6c1bd115a) (w 0x14f2471c1bd11c6 0x1a3a6e7c54f0682 0x4fc4004c47988e 0x374e186838e9ba3))) (q (q (w 0xbaa6eac0ad04d9 0x77c1724dd784f2 0x88e111826e9bb3 0x4b21c2c3850af5) (w 0x24e26edc157049e 0x1262476c8ed0bbe 0x1c246b64ddd8e1e 0x310e1f78c429bbf)) (q (w 0x1e6e4f4879b1045 0x6fc45b813f0ff9 0x196432a88689bc3 0x2ad61408ab49bc7) (w 0x11d26f2c1fb05e1 0x5843db48e791ce 0x379e0a481cc82c3 0x18ba6e6c17d1b99)))) (q (q (q (w 0x126c3714de9834a 0x2aae1668aaa9bd7 0x4d22adc3b30ab5 0x126c3724ded83ee) (w 0xd842a64def893e 0x294e22a8a529be3 0x22226f5c49f1bd5 0xb441444df39a06)) (q (w 0x16242ff862e9beb 0x37e606b82b29bef 0x189e30386270b11 0x37ee22984550ab9) (w 0x7326fec05b1329 0x380602d8dff8296 0x299a701cd031115 0xd741cd4e0586b6))) (q (q (w 0x6943a84e0780a2 0x3826065865c8ea3 0x157a705c35b14d5 0xf7c2cd455f8d16) (w 0x2f1e5e3868e8d17 0x2b1a5cacaa11729 0xf52563c4d1022a 0x383627f84fb097a)) (q (w 0x225625781211129 0x2a82707c25b01f5 0x12ac5b54e118782 0x2a432e4b6b8602) (w 0x385648c81029c27 0xb2406082a70d96 0x95449244d189a2 0x38660d780f29c2f))))))))) (q (q (q (q (q (q (q (q (w 0x27f26d2c3b31b49 0x6c60e4e1b8e1e 0x175620985d4983b 0x13ea70ec5291951) (w 0x37ca70fcb1f08c2 0x175c31e4df38ec6 0x5b46558c9a9c43 0x388e3288d969937)) (q (w 0x144428a832b0a4d 0x25441c183029c4b 0x2a44be4e278b36 0x31c7044e298146) (w 0x384a715c6651c13 0x389c27e4e138146 0xbba716c20d152e 0x38c609a8e2f852a))) (q (q (w 0x237a719c4910c61 0x234427f4e3591a2 0x12f426088ff1c6f 0x13fc26088d09c73) (w 0x17542d74e3b89fa 0x5d40dd45d58b56 0x38fe2ec863c9c7b 0x13f2720c5650b35)) (q (w 0xf7c5574e4387be 0x39160918c10955f 0x101a723c4231c4d 0x167204bc5bf012e) (w 0x23e427d4407879a 0x187630e84fa9c93 0x15344d2803f0661 0x39366f58bee9c97)))) (q (q (q (w 0x166c2ce8573167d 0x2cfe1eb8cea8ae7 0x7e464d45738ae6 0x33ae12e863a9937) (w 0x140c2d74e4f826a 0x166c5808cce9ca3 0x395624586429ca7 0x158a57ccaf90ac5)) (q (w 0x14fa72bc36f0ea6 0x39662818a571396 0xdd472dc1a50abd 0x397e0ef8b229cbb) (w 0x13f454b8e2709fd 0x398629683029c4f 0x23e24e4c3491391 0x130c4d74e6387b6))) (q (q (w 0x1f8c2e187e69ccb 0x31b663688289ccf 0x263a734c2810fa1 0x12444284e6b87de) (w 0x63c06d4e6d90e2 0x198c33e80d481b7 0x41445681c081ab 0x19f602d81cc8cc7)) (q (w 0x37ba456c1cd0f6d 0x39be27484ed0772 0x9fc738c1e705cd 0x2b448387549ce7) (w 0xb5636782d4920f 0x6446d046cf8492 0x39d602d81ce9b43 0x27743d183ad0f59))))) (q (q (q (q (w 0x39de325885693bb 0x1672561c4911585 0x82e1e8852b0416 0x7c60c481f10395) (w 0x1ef273cc9970f71 0x51c0e64997932e 0x77c3c44e7b83ee 0x1c5421784729cfb)) (q (w 0x226e44d858c9cff 0x3a06347889f1841 0x3a0e434856510c5 0x2e2742ce810fbd) (w 0x39fc55d4e87860a 0x307a73fc88b1156 0x3a2612080070332 0x3a2e3d882810f39))) (q (q (w 0x2c1a5aec51716b9 0x21aa583c0430a86 0x1d32746c7e105a6 0x1b8c5f7474d8cba) (w 0x3a4670d8c209d1f 0x1276250849d0dc9 0x206a250c4530d0d 0x39fa749c83d0cb6)) (q (w 0x33c55d4e7f819e 0x4fc6788b4c9d2b 0x3a5e48c8d2499e3 0x3a6641d80ad0ff1) (w 0x308274dc0c90db9 0xdcc56e4e9d9232 0x11d256ec62d0c62 0x295c34d892b06d6)))) (q (q (q (w 0x140734e9f891e 0x3a043ec4ea18006 0x22a47464e819076 0x2aac6f74ea385c6) (w 0xc00280e89d4b 0x3a9e3b6880281d3 0xefa754c48b19b5 0x218a37cc6e10df2)) (q (w 0x8dc6fc47ef8fde 0x148e291858c9bf3 0x39f24bcc97904dd 0x8945314e7d8cb2) (w 0x353e09f8d4e9d57 0xaca756c30d0a29 0x15444194eaf846a 0x39a43f24eb19062))) (q (q (w 0x1fd414088369cd3 0x3ad625c863e9d67 0x46e32d811b19a5 0x3ade158821904dd) (w 0x50475cc3eb0db9 0x10d41a68345074e 0x374c5a68ad7111e 0x191c379830d089e)) (q (w 0x1f521a2c78f0e0a 0x5f453f4ebb821e 0x3af624989fc94ff 0xfbc5d680fd08e5) (w 0x3341a784769d7f 0x203c75e87d2869f 0x3b0609f8d3e9d7b 0x203a54eca9d1751)))))) (q (q (q (q (q (w 0x365c40a48b5916a 0x44c3cc4ec39022 0x3044a94ec5821e 0x3b1e40a88710fca) (w 0x3b2632b864d10d5 0x3b2e408817d10bd 0x842766cd25102d 0x2042767c1310266)) (q (w 0x3046914c419882 0x31ae43b8c6a9da3 0x212a769c10b0fb9 0x140c67748b5916a) (w 0x3b5e08a87bc9dab 0x1ed276cc3bb1119 0x8340934edb821e 0x205276ec2ef05da))) (q (q (w 0x1e5a76fc851019e 0x3b8627587bf075e 0x1f92771c4a30f69 0x128c41c4ee58946) (w 0x128c3f04ee78fae 0x31dc7704ee990d6 0x3b96772887098ef 0x3bae3da80c10f75)) (q (w 0x3bb6103811d198d 0x1f22777cc210fcd 0x380a778c7bf075a 0x44c3cb475b8eb6) (w 0x3bce43a81349c07 0x20e246ec29111b9 0x47457e4ef59d62 0x1dce20c87729def)))) (q (q (q (w 0x65a5b0c13316c1 0x2d8428481978aca 0x2eb4481887a9df3 0x29644d28d6a9df7) (w 0x3bc76e49a586b6 0xa346be8cdb05de 0x2d845ac82b3026a 0x16f425b4edd9332)) (q (w 0x2f3a2dec4870912 0x12e467682b318a6 0xeb44464bcf81be 0x31de63b87c298a7) (w 0x3862766cecd10a5 0x33c4294e1985d2 0x4746094efd902e 0x3b1e76388629dff))) (q (q (w 0x3c064358a2310cd 0x13a427683ad1dcd 0x399c2518d5a89db 0x1e3c43f88890c16) (w 0x205c0be88648c17 0x3b943058f009ab7 0x17bc422460b89d2 0x3bfc3d84e678bea)) (q (w 0x223444583af1dca 0x8c46be4ee7906e 0x1eb465888829afb 0x6542a64cb18f62) (w 0x25be443896e9e07 0x2664782cb610269 0x3b766c18edc9e0f 0x25ba5ebcbd71975))))) (q (q (q (q (w 0x9641214f098a32 0xecc1db87729e17 0x273444588910ef2 0xbba3b9c519110e) (w 0x6c41084f0d8212 0x1f4c061880a9e1f 0x148e291858a9e23 0x39ba4d3c519134d)) (q (w 0x17d467b8d031552 0x1c7c48c81030196 0x1e5c08988871156 0x137c13087bb0f9e) (w 0x3c4e011814e9cdf 0x39ba52cc35b14b1 0x146444d4e6f8bde 0x340c771888a9137))) (q (q (w 0x137c3e78f0d171a 0x39be2f78e6f0bea 0x1eac3d6855119ad 0x36246314ee38f66) (w 0x32ba786c86710be 0x17d46f94caf8aa2 0x170c13c84df1be7 0x1f343e785f30f96)) (q (w 0x1f2a737ce6f0526 0x7440de4f158be6 0xa447824f1785da 0x1a3c4868f17051a) (w 0x17cc77c87c702fa 0x39bc4cc81b70f76 0x221c3ab89a69cdf 0x3c662f787cd1e0b)))) (q (q (q (w 0x39bc3e48b8d0f2e 0x3bfc7828796971b 0xa4c14887cd026a 0x39bc3e48b8d051a) (w 0x39be2f98b60971b 0x3b6c782ce151155 0x1eec5c687b50182 0x290443d87da971b)) (q (w 0x26ae28189aa9e37 0x2ec06087e30fbe 0x3c7e2f787cc9e3b 0x221c38f84ed18e1) (w 0x824157813489db 0x1f2405d81731896 0x24344d38103037a 0x22ac34787571232))) (q (q (w 0x4740e88797110e 0xabe5c682ef05da 0x128c4458cfd19ed 0x137c13082af0f6a) (w 0xabe78f87cf0bf2 0x17cc3e585c31be5 0x1f3c78f85f909be 0x4d2157c2af04f2)) (q (w 0xbbc14682911dfe 0x4240898edb0f2e 0x23240de42af855e 0x18fc07782b49193) (w 0x3b741088f0f0352 0xbbc09382ed0be6 0x82478c87c8934f 0x137c0db8797134e))))))) (q (q (q (q (q (q (w 0x269e5c682af05da 0x39c2b2847d0a89 0x35fc01f8d7d19b6 0x2d6415882b3026a) (w 0x2ec4644c719896 0x368c15882b302e6 0xbbc0e88109134e 0x32524d3cb8d05da)) (q (w 0x17cc2f28da3835a 0xa341498291026a 0xabe5c682af134e 0xbb4104850918e1) (w 0x1e641dd87e0934f 0x31c64f5884c971b 0x37ce3d98ed910d5 0x34ca76cc5c31121))) (q (q (w 0x6cc6b94d3386f2 0x6ce0d983849ae7 0xe221c2c1b70f35 0x135c1a7438989aa) (w 0x135e4cc8b60869f 0x374a048c0911af5 0x196445444d989b2 0x156e325855a8f37)) (q (w 0x267a267c4cf14a5 0x194466b48a98c9a 0x294e25d863c933f 0x28c266bc0951afd) (w 0xbfc70e4a3189b6 0x136e26d89049af7 0x2b1a482c4d31699 0x43c2684ac78cb6)))) (q (q (q (w 0x2b0e3268ac289a3 0xad226ec4dd0d11 0x13543bf4b4d9b52 0x134e2698ebe8eff) (w 0x2cba291c6490a45 0x194c2674b2f8cb2 0x35fe3268e32899f 0x362a674c4d519d1)) (q (w 0x195455a4d8b851a 0x29ce3258a72956b 0x2b0a2b9c2050ae5 0x135445044cd899a) (w 0x22861d7838a89ab 0xbba561cc970269 0x21a264bc875194e 0xeec6584da99e1a))) (q (q (w 0x10741808b329963 0x213220ec9670812 0x2e9468e4b33933e 0x4dc13b4d1d8c7a) (w 0x38767678d469ba7 0xbba719c1a90331 0x237409a4ebf851a 0x3afc09a4edd90ea)) (q (w 0x3c662a888549e1b 0x35b278fc2af0f89 0x170c3e74d6d8142 0x405586889e43) (w 0x16ac123822b0d5e 0x61a123c78f12b6 0x7040df869d03aa 0x10e405586690f2e))))) (q (q (q (q (w 0x91c281850b0a1a 0x40c05e80bf0182 0x1c1444486050f6a 0x3c843bc88fd113e) (w 0x221c323868f0f1e 0x36ea05ec7cb04c2 0x40c10c80bb0182 0x10bc48c895b0b5a)) (q (w 0x170c34488ab0f1e 0x2f43da87cb0f9e 0x48409187cd0f82 0x2f62f981091e3e) (w 0x269c148828d1585 0x6b454e89d0817f 0x91e2f282b51866 0x91c285c0bb1e09))) (q (q (w 0x2f408481b71afa 0x24647758102848f 0x484123869d9156 0x3c5a123c1091e3e) (w 0xad40b98c330522 0x246448681030176 0x6dc70e88ab0d1e 0x13dc5b88d00934f)) (q (w 0x12b450d89bf0bce 0x38744d385e493a3 0x4240db80bf036e 0x48c09080bd048e) (w 0x3c7c090869d1e3e 0x343205ec5f30212 0x17bc05e40bf8916 0x3b2c0f087aa817b)))) (q (q (q (w 0x6a464a424782fa 0x3324511469d8422 0x2a76254897a934f 0x1a724d3c9a70f09) (w 0xbbc1788291036e 0xa441788ad1017a 0x1a7605e82ef051a 0xb1427f83a10a45)) (q (w 0x269c22387bb0896 0x1f043e587cf1446 0x9e40e887c90f9a 0x1a7405e82ef05e2) (w 0x221c3ab82af0f8a 0xb1405e8c96858b 0xc3421c42c58bde 0x1a7605e82ee8a47))) (q (q (w 0x216c42b8d031e11 0x13ec4df863c934f 0x4d45248bd69587 0x269c56184bb0bce) (w 0x1a7413c829105e2 0x2f41628ebf055e 0x17bc05e8ebf1dba 0x13fc5db89f2817b)) (q (w 0xb162a8899e855f 0x2f234ec3b11a55 0x281c15740bd8be6 0x269e25684fc855f) (w 0x220a5dbc1f50f6d 0x2eda3acc99f0eb2 0x51c4904c95817a 0xa4464a82ec9243)))))) (q (q (q (q (q (w 0x15442e18758992b 0x217442c885710aa 0x1de465887c88eb3 0x340c3ac8887111a) (w 0xbb40fd81d10212 0x1c923acc0bd0f6e 0x218c3d8855119fa 0x216c422887110d2)) (q (w 0xbb40e881fb0eb2 0x1c9605e87b70212 0x223478087791961 0x340c13c8109110e) (w 0x221c38f860a8eb3 0x9e40848759023a 0x288c42c460b9a06 0x9e4305875990ba))) (q (q (w 0x474658460b9a06 0x222c44687791dca 0x182c42d8869110e 0x182e08487251a06) (w 0x2132392c1911b0d 0x22343bc84911962 0x424443888b1be6 0x3b6442b4cb19a06)) (q (w 0x340c658885d10b2 0x2024227880c9993 0x277467d888c9a1b 0x31ac4174cfb8212) (w 0x1d5c67d88570f52 0x14246648b65110e 0x2232635c2ed03a2 0x21a43d883bb19fa)))) (q (q (q (w 0x7ec635885b108a 0x33ea635c10905da 0x32c62848cb116ca 0x4743ad8b6509d9) (w 0x142408487591962 0x182c6358d0304f2 0x359a276c0bd0f6e 0x21c409a8ee70eda)) (q (w 0xa3468184ed10b6 0x3254084850918d6 0x13b630580bd0f6e 0x1f2a000c001173d) (w 0x181c305c7cf0b86 0x1f3a3acc7c90a32 0x1f243e3899f0aa2 0x1d623adc8870eae))) (q (q (w 0xbb413c88870ef2 0x1f343ad875983a2 0x1c940f78d988eb7 0x182c4484b9f8f6e) (w 0x358c3e7460b8f92 0x13dc24587b50f96 0x1d5c3c1858d0742 0x1f242238519110e)) (q (w 0x1f343ac87bb0c16 0x325405e875b173e 0x29da276c4ed0242 0x1f2c52085030862) (w 0x368c09a44318f6a 0x7240d68c2c8c17 0x24946a3813504e6 0x2f43db81fd1b06))))) (q (q (q (q (w 0x3b4c3d444ed89da 0x2f43db47599d8a 0x1edc50e82ee8eb7 0x13b417884ed017a) (w 0x13b66b887b6817b 0x1f2250ec6950f6d 0x284c3cb4b9f8a32 0x31ae3e288870e3e)) (q (w 0x325642e844f108d 0x2f62fa85f30179 0xc52658c5c50dd1 0x140c4324cc98dd6) (w 0x358e0e2839a99f7 0xa9a4ebc55d13ad 0x329409a4d678182 0x38b427f4ca585d2))) (q (q (w 0x202c61087d29ae3 0x2cce59988509b47 0x2aea3adc5f50eb5 0x9dc05080bb0212) (w 0x36b415982e91b16 0x1d6c0fa81ef16b2 0x182c2f24d8b817a 0x362c1768d470522)) (q (w 0x7d4490460b817a 0x36b2392ca490e4a 0x1c9430582f11d7e 0x3522305c0bd0eb6) (w 0x1c966c181fd193a 0x1d6c39285f30c15 0x23e431f460b817a 0x335666a81c89243)))) (q (q (q (w 0x340c6354d49828e 0xbb2635c1090f92 0x31ae3ad8c6b03f6 0x1eec3e58cf90f85) (w 0x190c24587c10f6a 0x7444cf8a1b0a9e 0x170409087c90e2a 0xbb43c7887f1106)) (q (w 0x22ac32386710f92 0x1f1c21887c099f3 0x1f3467c84318f76 0x2f463581210f92) (w 0x1ccc45589190212 0x1f3267cc60b0f1e 0x340c6c5c7c91e12 0x2bde57b83149b77))) (q (q (w 0x1f243e684311b15 0x33e413c8dbb0242 0x22ac3c789190e66 0x31aa218c1090c16) (w 0x2f42188a49194e 0x210422788568863 0x30470a4c6b90d2 0x1eec08487b51156)) (q (w 0x10c630584310242 0x10c2305cd0d1029 0x33fc09a44318be6 0x10c475f875b1222) (w 0x1c943ad44318bea 0x2b0a05ec0bd0862 0x1c7431f44318986 0x1c9626184fd05e2)))))))) (q (q (q (q (q (q (q (w 0x3b8a3adc1131425 0x34aa4d8c5191362 0x2f6c3e54ac3875a 0x221c3bc87c90f9e) (w 0x17d42f984df1a06 0x2aac5f7878897b7 0x329e4458def1bd6 0x35fa67cc35b1801)) (q (w 0x3002390c4910e42 0x2dda67fc35b096e 0x2f43de4b7781ba 0x32e62fa8cb89a1b) (w 0x122c66c854f0c81 0x224444587570b82 0x34345ed87b7110e 0x313618b8c4c9a1b))) (q (q (w 0x984686844f19ed 0x34363e480bd1dae 0x34f614382851a79 0x267a6c5c44f1369) (w 0x2e043368789034e 0xa1c14284190dca 0x221c3ab8f091122 0x37c60c98df09b77)) (q (w 0x222c1d983b71b75 0x26d26ddcd8b139a 0xc1453b85a3086a 0x20643d08057073a) (w 0x27346298a130742 0x221c38f88910ee6 0x1e3c39988ab0e12 0x188405e8dbb1922)))) (q (q (q (w 0xae22d1cd0d17b6 0x3aea509c191046e 0x45440c4bdb822a 0x343625c84849923) (w 0x168c6ddc0bd1dad 0x4d22d1c7cd0f92 0x12e43f24df3848a 0x255e53489569c2b)) (q (w 0x2e943eb83051549 0xe843f183450172 0x273424584931946 0x3a14227888b0e12) (w 0xad2534ce811156 0x29a43db4e1d832a 0x29a62f98e1d1872 0x2ac052830b0db9))) (q (q (w 0x14f2716cbad0172 0x18fc23681730a9e 0x21bc4308103056a 0x272c38489191c5a) (w 0x1234245876d14ae 0x22ac46d84e9091e 0x18fc0b98c2a9c5b 0x20fc4238503056a)) (q (w 0x1db42458e2d1086 0x272c45588db09d2 0x17cc01588bb14ae 0x210e2d18a691632) (w 0xc8c33583250939 0x1a2455280ab014a 0x2e943db8345105a 0x214c24583a11872))))) (q (q (q (q (w 0x212c52d888b139a 0xac2d18e1d0fb6 0x20ec22785f3109e 0x35408143459086) (w 0xac34480ab014a 0xa6c41d88ab1232 0xd16421834501d6 0x2de2421c0c30f69)) (q (w 0x13c6cf48bb8086 0xd162fa8344809f 0x2d4a52dc3ef1ca1 0x284c0044345868a) (w 0xa1c28f8ca69427 0x170c5118be50c0a 0x221c369878f10fe 0x2c661438e7094d3))) (q (q (w 0xc0a5a9c9191d99 0x28f44674b799546 0x21fc24583a11366 0x26ce3c7888b139a) (w 0xd144558e970f75 0x28f65b08196868b 0xe5c17e837b13f1 0xd3c32e4c2b954a)) (q (w 0xc041e18b78994f 0x7e40a381c88787 0xd161a287c29c3b 0x2f943c284551c99) (w 0x1b4c1608a691646 0xc9c2894a69910e 0x211c6a984348a27 0x2402182b49c5b)))) (q (q (q (w 0x122c242848714ba 0x145c5924a5d9116 0xd12592c6050c5e 0x208252eccb914ba) (w 0x29a43e54cb99356 0x1edc3de87bb0f9e 0x1e22534c0bd14ba 0x37bc555866d1bd2)) (q (w 0xa141438605065e 0x223451187790f06 0x37a62e188871116 0x4b409b85131bd5) (w 0x14f40b981790392 0xa1c31285ff0682 0x2f941718b25090e 0x1ccc4e5848b0742))) (q (q (w 0x74436987790f06 0x1e3c52b888b111a 0x21841608b23110e 0x2be2289cde91026) (w 0xa740bc82e3050e 0x16bc29f85390b8e 0x121c1f3834116a2 0x272c2458371090a)) (q (w 0x223428186d312b6 0x221c3c78a571116 0x144c437881710ca 0x37a43e545138afa) (w 0x100c71645ff8f7a 0xf9c1b0835b0012 0x1c242458485090e 0x144c2ff88ab1116)))))) (q (q (q (q (q (w 0xd1452e8a690f7a 0x144e6c580bd0b46 0x17fe3e589ab0f8d 0x17fa534c2590c79) (w 0x256c1a2888b0916 0x28f452b89cb0f1e 0x29742d185130a12 0x32e441245ff9b16)) (q (w 0xdf407c8f1c964b 0x2402b808d0206 0x20c465cc35d073a 0x121418689ab101e) (w 0x20d24d5c305090e 0xc344d588131972 0x121c1f38435060a 0x272c24583a1090a))) (q (q (w 0x223448c870912b6 0x1e3c52b89b31116 0x1f042278c9d1156 0x168c2ff85130bea) (w 0xd162f98a5d068a 0xd12289c99d072d 0xe432f43458a16 0x3b54412450b8082)) (q (w 0x18fa2ffc821100a 0x15942a289ab88fa 0x29761c983629367 0x35ba1a2cdbb0689) (w 0x362e40c8cb98a06 0x1f326ddc0571b3d 0x9e46e94de9868a 0x38b61f98eb89ba7)))) (q (q (q (w 0x381a4ecc34113b1 0x59c10b4e0787a2 0x394620d84089c9b 0x13f2392c1210e49) (w 0x1d8a738c4af0242 0x52c6fe4e8193f6 0x3a1606f80f89bfb 0x1c9e00380e30e4d)) (q (w 0x1eda74bc5f51b71 0x1d042c34c239846 0x2c6a322c6450a72 0x2de23a0c30106f6) (w 0x2de622e845708b6 0xcec5cd4eb9879a 0x3aee5b3835b0f0e 0x3fa762c191041d))) (q (q (w 0x201c63d895311d2 0x291c24349538fae 0x270263dccf506ba 0xe0431f4cf58806) (w 0x23fa769c9fb1d97 0x6443db4ed587fa 0x27ec21f8a849db3 0x3b761aa89fa887f)) (q (w 0x2402771ce970f71 0xe5a480c281027e 0x1d8c76e8481087a 0x36e43b184f71b82) (w 0x1fb44808ee2887b 0x2d400f89950f6e 0x1d8c07281210f7a 0x23c05081091d2e))))) (q (q (q (q (w 0x15442818644816b 0xe843e485190f8e 0x1f2c3e78763079a 0x1d2c44f80fe81cb) (w 0x21c44318987147e 0x111405080e510d2 0x120405d83410722 0xf04740842d090a)) (q (w 0x1d8c21e83cd0212 0x1d8c21e8ed51b82 0x3b5444940e59b82 0x13ec2f680e481ff) (w 0x10f407f83c11d02 0x15da072c7631b82 0x49431f871d1a62 0x3a5c05a80ff99da))) (q (q (w 0x2dcc4a184fb079e 0xf041e683c71532 0x12041c884450726 0x23fc1fe84851da6) (w 0x37043b1843d01ca 0x37440f08672816b 0x3fc4ca46459d2e 0x2400f86450f6e)) (q (w 0x23c05a88690f62 0xe4c1c884450142 0x12142408b730176 0x4241fe8a991286) (w 0x39476984fb11fe 0xf1c1e783cd1d2e 0x1d8c6e0843d0782 0x27ea00fca011b72)))) (q (q (q (w 0x279422d89f90ace 0x36e42f8801e811f 0x2d66008ae0803f 0x17200fc677003d) (w 0x3965bd854d038a 0x23e207fc4790731 0x45c3cb4399862e 0x10f63be84f6822f)) (q (w 0x11e618083ff145d 0x9a08bc1170f69 0x9e2ce833f02d2 0x1d403d81af0095) (w 0x1ee16989ea80eb 0x165c0b581a91d89 0x28fa0d7c59b0a8e 0x1ec42346458a06))) (q (q (w 0x19ce3ec883f1082 0x22ca33bc9450f75 0xddc1b24763831e 0x11e63be84789127) (w 0x1512480c5f10f81 0x265c3f943818702 0x1944324886a9287 0x20e46748852928b)) (q (w 0x31c4425498790ca 0x192432588689403 0x1a2600f86889533 0x2b8600f80cf08e5) (w 0x1f125bdc87b0e1e 0x32444174c719c06 0x33b608a881c9923 0x2c8a6dcced70f89))))))) (q (q (q (q (q (q (w 0x2af44f74b23803e 0x37060f987b693df 0x33a2740c209198d 0x245c5954e978e1e) (w 0x7c52b888b158e 0x7c09f86a49657 0x33b667688488d4b 0x31c24b0c37f12c1)) (q (w 0xe0c4fc4ec595fa 0x24943db437f86fe 0x3b4e08887968707 0x251a771c3db09fd) (w 0x4f41364ee78286 0xe9c2e84eeb8506 0x7c44345d1882e 0x3c060908e3a910f))) (q (q (w 0x1ed24a2c94510e1 0x3c6442b4f05821a 0x3c660fa8cc69e2f 0x213278ecd910269) (w 0xbba78fc82d075a 0x28fa790c13504aa 0x378c4114a3f8692 0x4343ee492f925e)) (q (w 0x7325edcbdb103e 0x15945804de383fe 0x2dfe17e8b7e9e47 0x208a792c2850cc9) (w 0x20da793c6570cb6 0x2e72794c82f0ca6 0x2e7600f8ae1019e 0x1ec2771c1231dc5)))) (q (q (q (w 0x3cae3e486510762 0x3cb63e286530f99 0x3cbe0848de518e1 0x208a798c11d1bc9) (w 0x81c66348af915e 0x3cce78287bc998f 0x1f9c4328e1b1ddd 0x4344144e1b9072)) (q (w 0x19243e64eef8fce 0x251654c89449e6b 0x205c3e98ddd1b45 0x12643eb4a999016) (w 0xd2424c87de9bbb 0x126600f84711bba 0x2eca647c235191d 0x323c1594bb381b6))) (q (q (w 0x3a5c0814c8f856a 0x114c1fc4e97803e 0x3cde0fc8de687f3 0x3ce6417864d1071) (w 0x3cee3e2864d0f9d 0x36e06d8d751765 0x20e44188eb10a75 0x35d678b885c9767)) (q (w 0x348a758c1d11915 0x4fc3ff4f178222 0x3b2473b885c9e7b 0x1e3e00f878e9cef) (w 0xb9a764c0a30cd5 0x45442d4eb19d62 0x32ec5eb8d309e7f 0x289600f8a249e83))))) (q (q (q (q (w 0x3d0e2b28ccf13f1 0x4024f0c9e1106d 0x7c0824101803e 0x10d600f8434820b) (w 0x40a274c01f09d1 0x7c0834103803e 0x11d600f8474820f 0x11c2239c01f08e5)) (q (w 0x7c2754471803e 0x139e00f84e689d7 0x10ea21cc01f0871 0x7c21b443b803e) (w 0x11de00f8476886f 0xe2a45ec01f1179 0x7c1c6438b803e 0xe3e00f838e871b))) (q (q (w 0x222a4a5c01f1295 0x7c511488b803e 0x290600f8a409447 0x222236dc01f0db5) (w 0x7c3474889803e 0x295e00f8a568d1f 0x191a455c01f1155 0x7c3b44647803e)) (q (w 0x299600f8a648ed3 0x2b0255dc01f1575 0x7c5824ac1803e 0x223600f888c960b) (w 0x2f724edc01f13b5 0x7c4474bdd803e 0x2d4600f8b50911f 0x334a391c01f0e45)))) (q (q (q (w 0x7c34d4cd3803e 0x224600f88908d37 0x1e32471c01f11c5 0x7c6e3478d803e) (w 0x1e1600f87849b8f 0x239a531c01f14c5 0x7c55a48e7803e 0x273600f89cc956b)) (q (w 0x29ca39ec01f0e79 0x7c72f4a73803e 0x1e2600f87889cbf 0x311a72cc01f1cb1) (w 0x7c73f4c47803e 0x242e00f890a9cff 0x3a7a678c01f19e1 0x7c5e34e9f803e))) (q (q (w 0x3b8600f8ee0978f 0x39f208dc01f0235 0x7c7554e7d803e 0x1dce00f87729d57) (w 0x232245ac01f1169 0x7c78448c9803e 0x198e00f86629e13 0x2282291c01f0a45)) (q (w 0x7c78d48a1803e 0x31fe00f8c7e9e37 0x25ba63bc01f18ed 0x7c05e496f803e) (w 0xd1600f8344817b 0x1c824abc01f12ad 0x7c2d14721803e 0x314e00f8c528b47)))))) (q (q (q (q (q (w 0x226a2c2c01f0b09 0x7c74a489b803e 0x1d6e00f875a9d2b 0x37a259dc01f1675) (w 0x3a74455401f803e 0x219c4cc886e9bd3 0x2b2a74ec6570c9a 0xf342cd8a6d06f6)) (q (w 0xdec30786389e8b 0x2dcc1e08a6d09ee 0x219c325886f11f2 0xde44f2460f8bda) (w 0x2b245cd83670c26 0x183c4cc83cd14da 0x183e2f68e9d10b2 0x279431ccbd511a1))) (q (q (w 0x219c43783cd11f2 0x196c32c864f10b2 0x252a307c60f104a 0x184c5c94e9d827e) (w 0x1f3a5c9c3cd11a2 0x10e27a3c7bd0c9e 0x7f43db4f498e12 0x3d362f587ca9e97)) (q (w 0x10ea473c0c511cd 0xc3421d4f4f9206 0x74009833e9ea3 0x28c651887b89ea7) (w 0x254c4184f558f82 0x203c74887d292a7 0xe2a748c80b100e 0x198c3428dc30de6)))) (q (q (q (w 0x1df470f4f57820a 0x338c2f08bc49eb3 0x67c018813a8bc3 0x18d456b81bd09b2) (w 0x1c1447e86f31006 0x1a0c342813f122e 0xc34082894b0d02 0x18d66e1894a8063)) (q (w 0xc43fbce9d0fed 0x29ac07240318c6a 0x153c018835b19e6 0x17a42cb8a1f048a) (w 0x178424584a909e6 0x3d342d0861f0b82 0x48c08489b71332 0x24943db82ed03a2))) (q (q (w 0x17bc2f682ef0d7a 0x14a42ca843c8063 0x20e2018c2ed0062 0x118c7ac40e592a6) (w 0x165c3a088d0887b 0x184c21e84f509e2 0x17b47a685a10062 0x10f63798d2a8063)) (q (w 0x15a407281050d0a 0x4840848999149e 0xe8420385990d7a 0x1f0430a82e90b3a) (w 0x542072c5ed0bde 0x2fd42f0c1cb0036 0xad460f8b888bd3 0x1844b580e5004a))))) (q (q (q (q (w 0x30cc18f85e90f6e 0x35ec2cc84070052 0x17bc09182e900c6 0x185414a82970bda) (w 0x237c3be40618062 0xc430b80611c3e 0xbb430a85988063 0x293c4924061835a)) (q (w 0x6c0e5806101cb 0x17a64cc8d1502a2 0x18409a82951249 0x266468a85e90392) (w 0x1a04495847280c3 0x10ec1f787c28bd3 0x72460e81ca8c2b 0x15a40c585990c2f))) (q (q (w 0x3772030c06101ca 0x20ac41c882d07de 0xd24482883e81cb 0x15a4695883a8ad3) (w 0x353c3fc47418716 0x2ab441f49059076 0x386c24c83ef0fb2 0x1e544748c208933)) (q (w 0x211c41d87d91012 0x202c1f78a988f2b 0x23a601887c29013 0x21ee080887b1795) (w 0x396216830d01c9 0x280c245834108e1 0x111c18280e513ca 0x24ac3828bad0876)))) (q (q (q (w 0xfbc43d86810d06 0x4847a680311332 0x17bc35e40e58212 0x1f0421688e901ca) (w 0x32b46e140e58bda 0x2412474c6631eae 0x1a0c49587330932 0x25b224cc1050d02)) (q (w 0x252c3418705175a 0x370a3fbc7f7020a 0x4143318685087a 0x13dc2458498887b) (w 0x111c30f85170b2a 0x197c2a686350fee 0x9640738ea10072 0x256460f82b51b26))) (q (q (w 0x266409081090562 0x16842f786bd0062 0xbb40e885ed1e9a 0x2464082449981ca) (w 0x5cc31ac1bd0d4e 0xbb40e884990fef 0x17b42f786bd0212 0x20ea24cc7b7136e)) (q (w 0x10f635e843d11d2 0x339c21e83a10b35 0x5cc09a8c33031a 0xa5417489590212) (w 0x4843db8499052e 0x3942f685ef0062 0x182072cf4d0b42 0x1862f780e503fa)))))))))) (q (q (q (q (q (q (q (w 0x396176829512b1 0x256221eca4f05d9 0x62421e44998266 0x17ac072c0e5087b) (w 0x6446c9854c91d3 0x1f3c33d8cba920b 0x286a482c9b7120a 0x48448287cf0cf6)) (q (w 0x23a40fa81ef00c2 0xe7233dc0611276 0x123c27548e980a2 0x23407c49058746) (w 0x24ee0608102811b 0x254e33f871f0ef5 0x21620880850db9 0xb40068157186d))) (q (q (w 0x40c0df81bd00fa 0x93444f890d020a 0x25ae36c82e705ca 0x113c45588db09cd) (w 0x227c34744e78ca6 0x2cba556c1071533 0x1a3c44386d90f06 0x295a597c64f0582)) (q (w 0x5f45324b89922e 0x29761bb8a5c9797 0x2fd619b83331431 0x228a60ecb4d0a91) (w 0x52c73a4c378296 0x339e73a8d60995b 0x353e070809312cd 0x35862d78aed08ed)))) (q (q (q (w 0x2ca26c9c345104d 0x2892487cd2b121e 0x3c8c4904ddd87de 0xf5c57449218aca) (w 0x89448343dd87ba 0x2d5e7308b569c37 0x11da7abc7090171 0x19643e44f5987de)) (q (w 0x218a7aec7bd1eb7 0x7e43db4f5f8a06 0x3d8e32a87cc9ec3 0x158a387c70f08ed) (w 0x7145aa4f658e9a 0xd8e1bc836296ab 0xcfa385c70b0875 0x560a880151a3e))) (q (q (w 0x35ca0a8c89f0205 0xde1cd8077006e 0x207a68fc06b0249 0x3c9e79388570cb2) (w 0x208441286b90fe5 0x216435c87fa9ecf 0x196c7b346b990aa 0x18ec7a346b98d72)) (q (w 0x3c8c5aa85469ecf 0xe74615856516ae 0x12ec25f88f9062e 0xf3475c89e5095a) (w 0x28ac2f68939125e 0x19544024b559e8e 0x3d8c3de4b57902a 0xd9c6b181989ec7))))) (q (q (q (q (w 0x23cc6b1c1a91176 0x23ce7a384bb097e 0x177430f81671c9d 0x6a42ca8593133a) (w 0xbf41bc8a6c9c9f 0x23cc7938e4f1ac6 0x183448e48f39e8e 0x358c793856f0b2e)) (q (w 0x3d1a48ecf4709ee 0x2db430f4e4f9c9e 0xf040e28d1102ce 0x3c9c1098217078e) (w 0x6a4479891d1c9e 0x84e7b18b551e8e 0xf0418184bb16e5 0xf067a38f27078e))) (q (q (w 0x66455980031ab1 0x2db662c87c6923b 0x272c5b685eb0c1d 0x31d435e81050d02) (w 0x17747b3854f0bde 0xf041e683c9133a 0x5cc7b18b551e8e 0x14a41b38a6c8783)) (q (w 0x166c2ce88bb0ade 0x130c09284fe8c1f 0x183c7a38f2709ee 0x2d547b182130782) (w 0x2a0418142139e8e 0x18ea1e0cd21133a 0x2d547b183c10bba 0x183e7a38f5d0aca)))) (q (q (q (w 0x196c41042138426 0x386c3f94a8190aa 0x386c3fd4b6d904a 0x2db65b6865b10b2) (w 0x23826acc1c90f6d 0x32844ac4e1b879a 0x17ac35c88eb1c9f 0x1ae613c85f90bde)) (q (w 0x16722f0c5e10391 0x2b327b4c52b02ce 0x166c2ce856f0a52 0x186c31d4acd9c82) (w 0x2db230dcacd0b22 0xac44758c75019e 0x15c409a85ef04aa 0x23bc30d85970bd6))) (q (q (w 0x3d1c5aa82131d26 0x3d8c70d8f6904f2 0x17bc68f88b28c37 0x15941078aa50632) (w 0x12fc47c8d210ae2 0x186c4f288d90986 0x386c56682131ed2 0x186e7a38b551ec6)) (q (w 0x347e281865b10b1 0x2a040be853b0bfe 0x196c3f945ff91d6 0x24340dd813f0ff6) (w 0x1edc0be85ff0e96 0x23ac09a8a8103f2 0x177c31b895909ee 0x15942c8861f0bde)))))) (q (q (q (q (q (w 0x17ac0e8854f0ae2 0x18fc7a34f6b9e8e 0xd9c7b7c3791edb 0x29b42848ac91352) (w 0x186c2f58f6b1a42 0x2d547a38e1b159a 0x1ef47ad82131ec6 0x38441e38b728427)) (q (w 0x3d1c79384ad09ee 0x186e7b18b550426 0x2b262958f690c3d 0xe7418286bd0875) (w 0x3d6e35e81049c37 0x2b9c7b14f6998ea 0x347c29c4f719e8e 0x1c0c4e18765164a))) (q (q (w 0x9c1ca8e1b0e0e 0x12141f38409000a 0xd044ce8e930bde 0x153c294835b1502) (w 0x2c6c1aa83031a42 0x2f4c7b88b550bd6 0x186c7a38f630426 0x3dac13c8b6c964b)) (q (w 0x2704475899118ea 0x196c41249918176 0x3d4c4e94d1f90b2 0x11fc4c880091c37) (w 0x3484294859d164a 0xd541ae835b0606 0x17bc7b88b1b133a 0x2f4c7498f630bd6)))) (q (q (q (w 0x2d547a382130c36 0x22ec02c804488ff 0x1f42022c35d148e 0x1a0c060866f1b6e) (w 0x1af4475810516da 0x3a4c2f78c9318ea 0x187c13c85eb1a3e 0x167410780450012)) (q (w 0x2d5425c84b5009a 0x34842b886371592 0xf247b185291c36 0x84c5e9847f1226) (w 0x265245dc61b1e8e 0x22ec23e839512e2 0x541078027008a 0x134564861f026a))) (q (q (w 0x18dc2b2859d1c36 0x34841e485290ae2 0x11fc48984b50972 0x3d8c10985ef0c36) (w 0x118c79340159e8e 0x49427e4027925e 0x547a384ad066e 0x218c32a8820808b)) (q (w 0x30f47428b56809b 0x1740988005013e 0x27e0e887b7041e 0x23606c808d0909) (w 0x13404f805b0012 0x254423184ad008a 0x28642a782ff112e 0xdf41ae83410666))))) (q (q (q (q (w 0xcdc19d85970ae2 0x11600a80271e8e 0x14e43a5889f1ed1 0xd042a78d1f0a06) (w 0x2d541998a191502 0x165c02289390bde 0x5419d8027066e 0x2ee402289390bd6)) (q (w 0xbfc19980270a26 0x1eda013c0151e8e 0x17ac68f4045942e 0x27e212863c809b) (w 0x541aa83031226 0x1eda109cf47004e 0x17ac58d447f839e 0x24bc79384ad08c2))) (q (q (w 0x84c7a3801516aa 0x106c5b184088c37 0x2d5448989bb1802 0x84c7a38027002a) (w 0x29ac63d44098c36 0x102449c83cd095a 0x84e7a382130c36 0x10da204c3cd14d9)) (q (w 0x1024470461b9206 0x10267ae8b55004e 0xf3430783c31595 0x2d547a38939125e) (w 0x9e2048213004e 0x10240138b930029 0x23843de86590f92 0x9e31e8f46802b)))) (q (q (q (w 0x84e1f780c51811 0x3d1a204c06b112d 0x254204fc4f7013e 0x27c23283330812) (w 0x13dc7a3892f1d72 0x3d7204fc01509fa 0x3d1c27b809f0c72 0x102600b839c813f)) (q (w 0x15c409a88ed0c79 0x24e4793820b1eda 0x27e7a38015013e 0x541e883cf1e4d) (w 0x1edc48e86b88c1f 0x233c31b81ff0c3e 0x14a469085730b3a 0x547a389130962))) (q (q (w 0x3c9c2be89390c1e 0x23cc35c861e8c73 0x1edc2be85650b22 0x81409a88ed03fe) (w 0x3d1c3078639159a 0x24e479380150416 0x2b34102813519be 0x183c04f8f470c72)) (q (w 0x24e400a8f270416 0x23aa31cc9390bda 0x2acc0048c3d1982 0x23a41a0847d00aa) (w 0xccc5dc8513112e 0x15bc2b283031502 0x4d40e88f470a9e 0x24e410584230ae6))))))) (q (q (q (w 0x18e472381ff0f6e 0x3c9c00a860f013e 0x82c30985968417 0x183c49c8f270c72) (w 0x2bfc035839c8417 0x2ed43e145738b36 0x3d8c7a685ef0d7a 0xc5c182848b0f82)) (q (w 0x101c035839b0682 0x12fc2b28aa5066a 0x12b45dc88df0ae6 0x183c04f820b11f2) (w 0x567ae8f47002a 0x5440c865b105d 0x153c5778706813f 0x140c1868adf1652))) (w 0x417 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(10,13893107841),(15,1116993321895460961),(19,134155184111745),(24,1121528813467689153),(27,586846450401634976841080094856),(34,792727003308638254),(38,1121519465403523186),(39,1085463728873414795),(48,1121528813467476129),(49,14362787991),(58,515044717463179285298995609736),(61,114852565058373786924490781),(66,28110587807869520008265734),(70,990912325082046604),(71,614091105937163543278098448591),(72,12550594707),(75,9003105606939358675099),(79,123158188269646),(88,3173083187703512645638),(90,8117553795113699328138),(91,1657386792527863881),(92,12618090910408166268998),(94,136352395354240),(95,123709554401361),(106,27202970889757340920266758),(109,1094477525533565062),(114,75264561364439886183399599),(116,119859250946183),(125,66498447125093785481150608),(127,66801232157986431163744398),(128,157232310468630),(129,19193397274),(130,19193397270),(131,19193348118),(139,85771571175457),(141,436884901942657053),(150,222104838832168),(157,1918673077040152985610),(168,29058400282),(176,93469830922286),(194,32038452901873012317683722),(203,76473450479738993033724076),(205,579412160151577621492919500967),(215,596758434229898198144056254608),(217,138554573168781),(246,33851841631294956146851856),(248,842269349196734606),(261,596749967321406325365473468495),(265,284753715345052506867613786141),(266,1053947873639292992),(269,11585118260682304167978),(273,11437247068317056942099),(278,34456378341592113233592338),(284,9335169523209788121261),(285,133603213394067),(286,7121280982050149761170),(291,594281947880267333963476230187),(297,126034796609696959604080660),(324,4427475312559356477480),(325,4427506839406015512616),(343,614088989948012807706455433376),(354,13577366654731688960048),(362,37478951172067865624117276),(378,1085473625417711761),(381,216059672625224),(400,117111814414470),(408,986402131404865678),(418,9150409292967616389217),(423,1558304301049856011),(427,1085496717980852429),(428,1139539913509396685),(433,995415378242396298),(446,111611974123661),(447,1117025213571768520),(448,1058470171273437386),(449,132504104665134),(450,1080969473349263407),(452,12322906976431257542726),(453,183623811194954),(454,183623811194950),(455,183623744045126),(460,9335065932723656450247),(478,29017319088589939268976656),(480,75264524664632913168072911),(481,9335169526509665362120),(490,123709286916241),(494,76473745654671269923790993),(508,2454453841690544221455374980022290),(515,1085495068646301872),(516,936862531477119111),(526,599233709255209296722970951818),(536,76473708765680672200458397),(538,1540279456911474758),(539,1540279456911474710),(540,1540279456911376406),(541,1540278906820018198),(542,9187347846251589001387),(543,1058469622188810455),(545,9298217479472999424154),(568,1558296054712647754),(569,1558296054712647706),(570,1558296054712582170),(571,1558295504352788506),(572,73450877631245545411035336),(573,792729753027223687),(575,93469629595694),(588,1089973926376087722),(590,1837521980522823709),(592,14315218390085811142728),(594,29017651170518961222123548),(601,121510733349021),(603,9298240006267967611082),(611,139103053611165),(614,563013731606028348),(615,12987052816778052313120),(616,563003283695091741),(617,856757874586225719177231654945),(618,576510785384570912),(619,1139543762806513837),(620,183624280957002),(621,3247018808627060539418),(622,70374046040086),(627,544988887400505424),(628,12987084341976316444704),(629,12987084341976316379168),(630,132504104468526),(645,963884130113773702),(649,1085484072322023622),(657,1540279456911450134),(658,299610809242050439560963653672),(677,74055672631994578025996458),(685,13577366650333038387277),(686,37783101318056363772248104),(687,33853944816841031007174696),(688,7464233779847732975256647779352648),(692,100953939977868385563828299),(693,1139539913442230472),(697,72846488431846734121148561),(706,316949224232501751111798423584),(719,9187564045973885362352),(721,1117024661265186913),(730,62478746394127924395127306217507848288),(734,623995230898868868974619549850),(744,2434178864865358158090130040651828),(745,37481017459623294560436276),(746,921139219441970303187357696050),(752,819751900950118568),(754,1139547061408858292),(756,1292583676697788442),(767,7342831510231344271116176435544111),(773,9150593984536695742522),(778,12618554794363857715222),(779,1049438780548047018),(781,1292581477406097430),(782,9187582054325886066848),(787,62481180045575623294736281731837919280),(794,216198623455870998),(802,13356005722548639457354),(803,3473536),(814,213856219643910),(815,963884133267914886),(816,216055242899462),(817,211692274780995606),(818,213308745809960),(819,34456525915544702910005266),(820,222652312666118),(821,224851335921670),(822,224853617901608),(823,3449143),(824,3481969),(825,7707939643711617809718839538794561),(826,3547451),(827,1135009371148263485),(828,3514641),(829,616562148762758185440349790337),(830,932341891634348167),(831,3383583),(835,213310893555784),(836,8590196758),(837,1085497267669303441),(838,216057524879400),(839,3539072),(840,990912328437547147),(841,179773641162792),(842,106114953126063),(844,3186987),(845,576514084792041504),(846,1504264403787833361),(847,3350827),(850,70372435550250),(852,38689795660247136882516006),(853,921139219441970303187357958226),(854,3186995),(857,3350835),(858,3219829),(859,3383607),(861,2548015),(862,14362787863),(864,3547447),(865,1053965465825337440),(866,3383611),(867,3416379),(868,544759813427198308464242081834),(870,14020088512500852293692),(871,37478951172067315868303388),(872,136355885244595),(876,3547457),(877,576491542320398358),(878,3099395317538511470598),(879,3252597),(880,218258695880776),(881,222656742391880),(882,224306009833544),(883,3285347),(884,25995004526041467670028294),(887,3383631),(889,3481935),(890,3514703),(892,33853022367048455967801360),(893,3285329),(894,1139545412208001192),(895,3318099),(898,3449175),(900,3514711),(901,1364638521352568854),(902,3383643),(903,1292583126337929242),(906,3514715),(908,37480131907821365445066780),(910,130307833077937),(912,316950433269001831834041417760),(913,36574286156395326617550880),(914,1139539363686260893),(915,8929210537655118815371),(917,96718677800186443045756969),(921,3449191),(922,3481959),(926,544988887400448032),(928,12323479003411914555471),(929,2973999),(931,32342381650910976496230442),(934,200662080110598),(936,33853944816845430664527921),(938,1288077325875019802),(940,123155772473377),(941,1585329197751664657),(942,134702725243050),(943,1504264404458922058),(944,1116998822675251360),(945,6899902034916351762566),(946,3416435),(947,35063092006408789468790858),(948,35063091961364546388115530),(950,563003285842886688),(951,576509136654090295),(953,316950131222090942202740670496),(955,1824024375511933004),(957,12987084341976047943712),(958,123709890977992),(959,576510785384693830),(960,12322906976431727312975),(962,563016481593065532),(963,76171477306278364961136840),(964,576496490458251296),(965,1139543211977187537),(966,576529479565672540),(967,3440768),(968,76171477306278364961145032),(969,4722884446860478177359),(970,623987674153044874685237837856),(973,11806425149669892284448),(1012,14832836817),(1013,8264925050529462878257),(1014,1080959577744744497),(1015,9150639005139001606187),(1019,770141927713800214),(1028,623987673119892076028760637472),(1057,10469728283),(1081,113813011112078),(1082,132504104575136),(1083,1117015860474355808),(1084,8892344067255361183910),(1085,10552375365460568571926),(1086,708176663915671775896394014742),(1087,3449209),(1088,1008908577555570715),(1089,1693419988130340952),(1090,38689205292379183065022486),(1091,3383424),(1092,576527280542253112),(1093,576514084792107040),(1094,576514084523606048),(1095,576523981403242534),(1096,66528239034456),(1097,1053957225595887754),(1098,1013430325634900122),(1100,9298244509318241452204),(1101,576527280340860976),(1102,116562259992721),(1103,3547423),(1104,1504255607157899281),(1105,1058448728514674830),(1106,37480722275684918531293224),(1107,1360117327257264170),(1108,14020088509751603503133),(1109,3506304),(1110,96768164479022),(1111,8855301932278463569979),(1112,114363101986887),(1113,819751350858530950),(1114,10552591572333918765088),(1115,1360145915297792047),(1116,123154966519841),(1118,1020099166546597742856454406176),(1119,1094477525801844870),(1120,11437526296992653131814),(1121,96718788228419618752167965),(1122,8892375595203142484102),(1123,1062978716488294539),(1124,216198623455871002),(1125,139104596893867),(1126,220455571390504),(1127,1139543212648366288),(1128,136904298930380),(1129,1139543212648317130),(1130,842269349062525062),(1131,842273747377537158),(1132,1085491219751624864),(1133,3514721),(1134,1085473625350676640),(1135,1085491219751575712),(1136,15033958529),(1137,2951834876849242365994),(1138,102814874558598),(1139,27808651491857247890653213),(1141,1008911882130563130),(1143,1008926176184377434),(1144,3099395317540793450536),(1146,1139534415280070816),(1147,1013431426891784399),(1148,139103322218696),(1149,1139531116141191322),(1150,3481903),(1151,123709286916303),(1152,1990742),(1154,106390194929469433955590176),(1155,3209985700644520198170),(1156,626472622208433566263493066932),(1157,70372435558447),(1158,3547439),(1159,4243161012903638335567),(1160,106114617548960),(1161,139103053766856),(1162,9150593984536427307062),(1163,3416445),(1164,3514655),(1165,9150593972441799458873),(1166,8634040110627459268779),(1167,869297544769192109),(1168,1139543212648308912),(1169,1062978718233223343),(1170,132504104665263),(1171,102816619585650),(1172,842273747645841542),(1173,3416411),(1174,2842967),(1176,2744607),(1177,360331405596819482),(1178,138555109933185),(1179,136355549806721),(1180,136354475802753),(1181,157234122457117),(1182,16913399937),(1183,7674777888649368436870),(1184,1013423729370775712),(1185,1116998272918487097),(1186,138555110064257),(1187,1612355194635993126),(1188,1008926173768187931),(1189,216198623187435542),(1190,1117025214578163880),(1191,102816619602090),(1192,132505715417264),(1193,10589007612393806233632),(1194,136351858475181),(1195,4722659247634904252433),(1196,1089973926376145066),(1197,3449203),(1198,8634058125027579117706),(1199,76171219020309195453202601),(1200,132505983885488),(1201,76171477306278362813399208),(1202,76171477306278363417411756),(1203,8634062630277010899082),(1204,102816619380883),(1205,15975456864322124636192),(1206,981884780365078567),(1207,576527279736946744),(1208,102816753819802),(1209,98967926169768),(1210,101716906614956),(1211,6899915548466227757198),(1212,2029367053930761338902),(1213,132506252378321),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,70730241089747271422206090),(1217,2039894),(1218,9150639008432972570679),(1219,856730678146176996341057290266),(1220,1761334),(1221,8633945522390900760714),(1222,936862533691826311),(1223,13651153631026661179442),(1225,1630433364417462346),(1227,136352327213111),(1228,139104932995265),(1229,102261762416683),(1230,132505379938511),(1231,1657391190910009392),(1232,129207784136843),(1233,72846488503903778604712080),(1234,71032730817086760762687662),(1235,1139534415481405600),(1236,1139543212648317098),(1237,1139540462795317403),(1238,1058448728581857422),(1239,16980344949),(1240,61149599567608196705190767747211730992),(1241,9335137998015014068379),(1242,1499222),(1243,2040035),(1244,1859767),(1245,1139531116342493384),(1246,986406529451647123),(1247,1117027414004408500),(1248,990912328639144083),(1249,3481963),(1250,130303873360014),(1251,11585073225236054728730),(1252,109411771653779054783848495),(1253,3416427),(1254,544988887132012576),(1255,1103514963975757970),(1256,5132063721132225748185072383983760),(1257,1085481323139809415),(1258,1103514961828012178),(1259,4237642504136466491769222900821201007961079848),(1260,1630414673256734762),(1261,562985691509047338),(1262,1080977169931051089),(1263,1139543212782157992),(1264,9298276038911934242894),(1265,1013430327178813600),(1266,1085491220020134095),(1267,13577871088677286715472),(1268,1080943079768596527),(1269,14020088508102268911676),(1270,1094495120404332698),(1271,111228296568403003400085584),(1272,7084252354570109820987),(1273,9150598488137800417440),(1274,968388282987135177),(1275,8855301946026721869968),(1276,1117025214578426056),(1277,123709622509772),(1278,12765628834750780792861),(1279,995414828620832910),(1280,940906974040123966614305194044),(1281,1085491219147604166),(1282,123709555318944),(1283,1117016417008984224),(1284,1013426478418329745),(1285,1094477526070542490),(1286,123709823721632),(1287,1139543212648243404),(1288,1139544861982654621),(1289,71031291808897980798419078),(1290,842274846687944858),(1293,139104597319899),(1294,106114953125934),(1295,9298244509318241820880),(1296,1013430876196315281),(1297,563016481593032760),(1298,576511335945879578),(1299,4722848418613416312911),(1300,563003285842837578),(1301,1859799),(1302,27506161805062804009533446),(1303,8634067138824709456076),(1304,819702964695744544),(1305,11806479192865420607517),(1306,4464584989983174459436),(1307,8855450584058294812829),(1308,1135037413930541228),(1309,7505387856700126030729720984199195),(1310,626472622208528154501192302766),(1311,109412398870107956041179215),(1312,1288061931168702486),(1313,10470162465),(1314,7674777888649368625296),(1316,1139547061408850093),(1317,1139539913509298381),(1318,1085497818096238760),(1319,136902151184556),(1320,13577312604388730871887),(1321,139104597319893),(1322,1053937981860438171),(1323,3408000),(1324,71032730817082911062605962),(1325,13651108587332195508274),(1326,981899631356141706),(1327,15200693646216236204092),(1328,76171182131347190535807180),(1329,576493741612089370),(1330,576493191252230170),(1331,114363102478471),(1332,139102986346675),(1333,1085491219147604103),(1334,963884683359764680),(1335,74961702841849758124474568),(1336,7627107077052457967525339046019156),(1337,563012083009585200),(1338,130307229155533),(1339,1612355194636222534),(1340,101716839465128),(1341,936862535235461255),(1342,1139547611231781084),(1343,11585037213481465954351),(1344,1053965470992965738),(1345,8670983142221620568264),(1346,1058469622188753101),(1347,1558296054712582203),(1348,108816532174566936275386438),(1349,27506272503543844001349638),(1350,1396163716999209010),(1351,8707921672962785788108),(1352,1139544861982859477),(1353,1085473625149415592),(1354,132503232192657),(1355,123709354016928),(1356,2351232),(1357,132506990280809),(1358,1085491220087267537),(1359,98416425255046),(1360,986405980098650317),(1361,9335169526509732470984),(1362,8634058125577939419334),(1363,9298244509318241714380),(1364,1842129483596038154),(1365,1842040971433844776),(1366,8590147606),(1367,1085491220019650705),(1368,123708816728209),(1370,544971292731113504),(1371,120960976576539),(1372,990912328639324365),(1373,70370891874326),(1374,12953321521),(1375,1508769654561849426),(1376,183623811194887),(1377,1504264404458987599),(1378,12953321529),(1379,53330676514872),(1381,579421832738870292026138124488),(1383,940873120095320660024565923891),(1384,869293696008650897),(1385,106115154313361),(1386,139102986608851),(1387,1540294300318351379),(1388,27506272508047443628711954),(1389,76473450479738995181469900),(1390,63140926257732844179407098236942032968),(1391,34760602292575703849951311),(1392,1558296054712647739),(1393,1058466873409667279),(1394,309517956997911143298609086504),(1395,139104932823253),(1396,9335174027361318961352),(1397,12549775387),(1398,3039579),(1400,1062978719844114637),(1401,7383693401798483610300883088785451),(1402,13355960682703672270927),(1403,25994783138088232987738118),(1404,37480832969660159670714408),(1405,114852565094406983399596124),(1406,132504104468625),(1407,132506990485703),(1408,132506990485680),(1409,1504250109599760391),(1410,1504253408134668358),(1411,130305953980587),(1412,1378133375638200343),(1413,1085496717980950733),(1414,1630361895557636173),(1415,134702188298408),(1416,1139544311085883549),(1417,120409074057373),(1418,1139543212648243401),(1419,15200693613226860347424),(1420,96718788480624495413166097),(1421,8929215044004330766538),(1422,8929282601297611768013),(1423,1085491220020101280),(1424,73148129640483477639479442),(1425,562985691509030944),(1427,225331384385924658206475477010),(1429,316950433453469273119349243936),(1430,8633918497494803005611),(1431,37783396483980339681173563),(1432,1085491220020125856),(1433,111230326070590208595410992),(1434,599233709292125307270466224332),(1435,139103322202229),(1436,76473487400253688167121097),(1437,9335043363591919697976),(1438,7261360159257325169754642554880071),(1439,132505379938449),(1440,136903762043084),(1441,9187564045425740357849),(1442,96718788498638895130804256),(1443,139104932823221),(1444,986391133134340230),(1445,32039854976035745423245318),(1446,995407130629849244),(1447,17531343052985563827470346),(1448,576524531696156754),(1449,15828441442208143343648),(1452,842273747646120104),(1453,14314966168713455632424),(1454,132502963167313),(1455,986403230916870298),(1456,1139547061408899245),(1458,623994928667413969166757707983),(1459,977398780843909322),(1460,1058466323519676623),(1461,8929237562002467578061),(1463,139104597401773),(1464,1103511116020621519),(1465,1139547609688015048),(1466,8929215044004330725581),(1467,986399382491603083),(1468,9335137992516851917008),(1469,3394610782212584636438),(1470,9335169523761758757043),(1471,1008927827197239452),(1472,1842034374364004401),(1473,1612355193629237289),(1474,930969599633468175430514532391),(1475,157236001693728),(1476,3121280),(1477,120409073868934),(1478,8855139796093801996316),(1479,63140926257734053179022696360545189960),(1480,1094495119531794579),(1482,5111783787106199760625491301236943),(1483,1085485721589465289),(1484,10551947485560669921312),(1485,9298244509318241714379),(1486,414381199000559638),(1487,16107118697),(1488,1666430276136091730),(1489,13355924648406880313355),(1490,139104395952333),(1491,130306356682952),(1492,76473708765688922161709228),(1493,936862535436583047),(1494,12618090910408166268950),(1495,12987016787981905813536),(1496,13577380165530570850352),(1497,896344759624742151614636867626),(1498,34760011924705551143452694),(1499,106114751733806),(1500,9335137988668561154249),(1501,1139547610023698649),(1502,1139547610023592096),(1503,139104530170037),(1504,139104530301109),(1505,2974031),(1506,132504104632497),(1507,576493741612023834),(1508,8892375600151817486536),(1509,4722848400468722704410),(1510,70730278001255868154872008),(1511,9335142492817742848157),(1512,1121520016837714127),(1513,9335137992516986142927),(1514,76473745654662473696542925),(1515,1139544862251368625),(1516,37783396502006285545832488),(1517,123158188490785),(1518,12765561280206010277917),(1519,1058448728716075162),(1520,114852675792881974466011165),(1521,224854087524358),(1522,11806479223652350337056),(1523,114859759342597481028821024),(1524,1747432393037717551),(1525,123709890822301),(1526,13429788193594314203180),(1527,1819489987075645487),(1528,139104060448981),(1529,120409073991837),(1530,1058466323519627465),(1531,1085466478122492072),(1532,129205167055002),(1533,932341339932188810),(1534,932356186829086859),(1535,896312544523829383),(1537,120411087610010),(1538,74962403881174953736192178),(1539,74961702841851407526166688),(1541,133603213615274),(1542,1117027412326662344),(1543,71032730812578761746538634),(1544,1013430876330262673),(1545,106114483224721),(1546,28723388481),(1547,932341891634348177),(1548,8597119600884155211944),(1549,139102986313901),(1550,8707921670211926048924),(1551,12550750355),(1552,157236269940765),(1553,93468018196519),(1554,968388282986668167),(1555,1139531116342476954),(1556,1085481323207401670),(1557,74962293200712710368125126),(1558,1117025214578155693),(1559,896344759033901351275193958474),(1560,70729023456002576525410438),(1561,130304208887976),(1562,114852675792886373519163437),(1563,8670811988390866698375),(1564,102816082509963),(1565,67707557569739948162424879),(1567,3984978645766543630378),(1568,8855274904080005603375),(1569,111829918476942290041921591),(1570,1878064824006098994),(1571,576487143736950822),(1572,11437499272096421175334),(1573,132504104665261),(1574,76472638732920062094139546),(1575,1089992620221554834),(1576,9298244509316563935374),(1577,4722875442959758254112),(1578,8302030247448095752349),(1579,139102986543277),(1580,1630366294275350570),(1581,8302030243050049241230),(1582,9187491979584358441120),(1583,128107467563142),(1584,119311374540934),(1585,1666395641519890482),(1586,1121528814205796553),(1587,9298240006267967209642),(1588,529900603873298220554189340807),(1589,9150666047630171045977),(1590,76170370280882236046180384),(1591,1008906378531954727),(1592,15033565217),(1593,1540279456911474743),(1594,123158188392481),(1595,871585958027251672001020698656),(1596,138553095626845),(1598,1080966175620202523),(1599,106390195055573522660458525),(1600,1085496717980573866),(1601,13577366650333306880080),(1602,121510599188622),(1603,17531121683048928624328710),(1604,16979435613),(1605,102816149790890),(1606,6862977020473640075402),(1607,1094477525533655194),(1608,1008919579114192929),(1609,120410080764051),(1610,9298167937122211668057),(1611,132504104657056),(1612,8670951612624236003466),(1613,9335137971074227364009),(1614,1139547061341249709),(1615,1139539913509036205),(1616,102816753819818),(1617,1135026963334570077),(1618,614091105937019408846219968673),(1619,117580801586356887660675078),(1620,1085495068646342832),(1621,1139543212648366256),(1622,932345739925078151),(1623,73148645725928042867335277),(1624,2454461274770835405505767825530886),(1625,139104933011692),(1626,101716906614955),(1627,927841584635502646),(1628,13355960682152842616874),(1629,1139544862251368620),(1630,76473561182699992212930731),(1631,76473413397078220452782240),(1633,1058470170803527855),(1634,1135028616763613340),(1635,1121502421430042769),(1636,15052930516600733884422),(1637,623994626140594960057253593254),(1638,132503232192687),(1639,139104060317896),(1640,1085496717980590253),(1641,4722659249284238802973),(1642,8633913992795529773222),(1643,6789226073525710971027),(1644,13577348635934797078575),(1645,139104396075228),(1646,914332989407846546),(1647,139104932954293),(1648,136902151110825),(1649,1085491220020134100),(1650,139104597450987),(1651,7637740269920173834383),(1652,12765628834750780792858),(1653,139104060121269),(1654,1008926176184057889),(1655,13355929156955920621615),(1656,3210093800230052298799),(1657,1058466322915647630),(1658,990912328974688403),(1659,704566),(1660,1058466873409659027),(1661,1135035757280256099),(1662,136354474958935),(1663,76171182131347190535807123),(1664,1080981022584717456),(1665,136354475982937),(1666,9298212923638247186507),(1667,106115221545133),(1668,869295895233290408),(1669,8744810635517526139046),(1670,1139531116342124698),(1671,76472675432724834878128272),(1672,128104850071694),(1673,8634058125027780444298),(1674,9298280541963685331113),(1675,1013430323420307610),(1676,8302025744398761451680),(1677,1013428127618662560),(1678,1139543211641471157),(1679,1089994268011929714),(1681,157235464634394),(1682,157236270161952),(1683,1085497266998477000),(1684,70374046384198),(1685,183624280965199),(1686,1080994218401956011),(1687,1859763),(1688,1116998822675218605),(1689,128657693171867),(1690,1135030261869674529),(1691,102265051635847),(1692,8892375602350840471697),(1693,120406858768467),(1694,299614435835041842712264810553),(1695,1612351895698735142),(1696,1058466322848104590),(1697,279807396055062014500664606760),(1698,128106460790951),(1699,106115154485424),(1700,70729023460506727251017897),(1701,130305752514731),(1702,128106527908008),(1703,70730241049204429214081162),(1704,224308023345251),(1705,1135020364117237831),(1706,74962293209700666021634215),(1707,579421832738865784024302960774),(1708,96768433111086),(1709,9298212957725321977899),(1710,14462490573459618586630),(1711,8265069165717538734161),(1712,34760233285631686878838810),(1713,70730204164734479723012267),(1714,1058466322848489614),(1715,1414163272303001629),(1716,1117021358032502889),(1717,1058463574068936843),(1718,846824135148410040494594981976),(1719,13355924648408021327914),(1720,8892344067806324850833),(1721,130302598029450),(1722,9298240005718076661856),(1723,8707921672962181816463),(1724,72846488553454369823391887),(1725,1121528813467541680),(1726,1053945129424298158),(1727,14020088509750865256508),(1728,1139543212648308955),(1729,132504104657065),(1730,123708011643025),(1731,842273747176341672),(1732,9298249016208954138736),(1733,896330855206393169521058250794),(1734,18438258805648117498970122),(1735,9150404784419448447030),(1736,136902151102633),(1737,74960485190063720978194496),(1738,8302012231950074986657),(1739,13872528070710125273144),(1740,129205167063215),(1741,224852074258438),(1742,990912328102273181),(1743,1085463728873414798),(1744,8670811983992216232071),(1745,10552519497145681133600),(1746,279803768429039432424491483185),(1747,626472622319213125292392915116),(1748,916151800548492188690219401266),(1749,6789226075724599910535),(1750,76473708765688922161709233),(1751,9298240006267967250602),(1752,120410617364555),(1753,8080516174183870578843),(1754,62476251402708055010567876863376916520),(1755,11437499272096421175318),(1756,15033958433),(1757,1085481321395208337),(1758,1761394),(1759,118205889585269),(1760,132503030833198),(1761,927841584031326247),(1762,119857236893723),(1763,1288149350664855584),(1764,8265123242997524987979),(1765,11409768506),(1766,3948013091778749390880),(1767,1630433370859986986),(1768,1116992771199459367),(1769,824256598410469415),(1770,1396163716999208998),(1771,106114684551225),(1772,96718788444595699669393440),(1773,1819518574713471015),(1774,4722884447410435317786),(1775,1062225701984066208323351543830),(1776,11142887362892891815983),(1777,1085463728604979342),(1778,106114617442449),(1779,792729753027199111),(1780,70374851346461),(1781,1824026575072108616),(1782,810745251451207825),(1783,1837537373954220104),(1784,1058470171944280203),(1785,11544100917),(1786,309521279994284988099239247912),(1787,63145794043468081231188187460934246448),(1788,102816619405459),(1789,309521583996843517607345029160),(1790,70729798237272470224715911),(1791,824255500577259655),(1792,932345739992227975),(1793,9664471073),(1794,1058466322915647623),(1795,1085487920612253835),(1796,213858971246598),(1797,8892389113150192607367),(1798,1013428674152865937),(1799,544755279328478220417351524496),(1800,1013430327044595917),(1801,213858702778378),(1802,9335169515515353694236),(1803,1085473625216540847),(1804,58337496888945382551404692),(1806,1085468127255675049),(1807,1121528813467697312),(1808,139104933011676),(1809,1693419988130340920),(1810,108816532174566936275124262),(1811,1085491219214500000),(1812,2029376059480614297610),(1813,2176950012070290743302),(1814,34759827421229969580310534),(1815,136902151151776),(1816,1121502421631434912),(1817,1053939631262097546),(1818,9187564039926302974112),(1819,1121520016233693344),(1820,9187491980133442781341),(1821,1121520016233332893),(1822,11142099159290017587238),(1823,139104530170069),(1824,1139543212648169648),(1825,1085491220019675281),(1826,1013430876330533009),(1827,1085489020795486384),(1828,1139534415280013472),(1829,8670987648569691422859),(1830,8855301948225745158288),(1831,1089973926577488042),(1832,1089990421198299282),(1833,139104396083376),(1834,139104597409885),(1835,15053101672080754696236),(1836,576523981403275306),(1837,33853944816841031007215656),(1838,33853944816850376856051752),(1839,4612194960923368480800),(1840,1085495617529675945),(1841,1139534415615631505),(1842,139103321694325),(1843,12281905238),(1844,9150404801458388541468),(1845,111830250545370408986271794),(1846,9298276025712023183453),(1847,1139547061341315245),(1848,1013430326641827997),(1849,96718788228417418722279441),(1850,932341341542989959),(1851,138554573062273),(1852,136351656190009),(1853,824254950418817166),(1854,508942496047685664),(1855,38689205310399632579715104),(1856,1121528811319795872),(1857,9335169524304802873450),(1859,12618469225971206258775),(1860,599233708074473546525510582444),(1861,9150404794861318774800),(1862,9298239962829606625341),(1863,25390246441301327309316143),(1864,579421832443623279609919258656),(1865,1008923977161121878),(1866,576510784042172438),(1867,3948017612972643057690),(1868,981902378725490711),(1869,27506161791550352840015878),(1870,247724370938822678),(1871,4722803382066446860314),(1872,119857237680263),(1873,6490995067489639504846907622416416),(1874,37782510950181813489213480),(1875,76169041687463665823301664),(1876,139104396075101),(1877,4722884429816101527578),(1878,1612342548507516966),(1879,133603213615258),(1880,792338148881836467957459779616),(1881,9150512902143969075257),(1882,139104060399773),(1883,11437823592292419944470),(1884,9335137992516851917007),(1885,623996742092964816715763024079),(1886,856725236208822016331158773818),(1887,106115154485408),(1888,13208386729564038422575),(1889,931005871798696969020778168376),(1890,1085490668451921953),(1891,777502516148493539412450148399),(1892,1842002485707882502),(1893,139102986576077),(1894,10552672637127211581472),(1895,1080963428250927248),(1896,1288072928096944157),(1897,9664208929),(1898,8302021239699354034383),(1899,12885696545),(1900,129205167022126),(1901,10469777441),(1902,8302021240799134081227),(1903,1117012566838542363),(1904,106393072833234457305251872),(1905,1013428676904624273),(1906,9298275991627162722397),(1907,13208413754458055827463),(1908,9298239962829606887517),(1909,1396182408629657622),(1910,1121502421430018193),(1911,1135012669683630113),(1912,131955220553809),(1913,1085473625149341856),(1914,9298240005716868702286),(1915,132504104444049),(1916,76473708765689471984681134),(1917,34759975017706603835293718),(1918,1135026965348057115),(1919,106114483200145),(1920,1121520016233603229),(1921,1058470170803527819),(1922,10469515297),(1923,9335142504910961410216),(1924,576527280340926520),(1925,1103514962096447634),(1926,869295344940548256),(1927,8855504605810728960144),(1928,981886983817609243),(1929,109413085282471),(1930,1499250),(1931,1288072928499548177),(1932,1121502421832769696),(1933,10552519480646496944150),(1934,1121502422168363180),(1935,8855419053355559501905),(1936,869293145917292704),(1937,1139543212648112304),(1938,14315218372491477352488),(1939,131956429291649),(1940,1117015866715676750),(1941,9150666003644001427535),(1942,16644833409),(1943,123158255755297),(1944,106114617417873),(1945,12886179873),(1946,16644055165),(1947,1085463728806281351),(1948,1135030265225158734),(1949,16913268865),(1950,1080963973643624487),(1951,1117015860943790113),(1952,76473708774696121416556726),(1953,1139547061341741256),(1954,596757829398017483857800528048),(1955,16913006721),(1956,1932092624492609558),(1957,132504104607790),(1958,2039922),(1959,1292580927314640918),(1960,1540278906820091926),(1962,963870379573919776),(1963,15827824379233628250182),(1964,12765664862997775466522),(1965,157244525559840),(1966,16107700353),(1967,1117021358502338659),(1968,132503030800430),(1969,16644571265),(1970,307042983687456023622700843014),(1971,134156257853569),(1975,1062962225625956481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546415,get4 s2546415 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546415 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c37083ab0f51 0xa8c67484770822 0x1b7c09a82450baa 0x1edc3a781ff03e6) (w 0x35bc0bc817d0ac6 0x1c544e587650712 0x143c39b87310dea 0x24e42fc8f470c42)) (q (w 0x27c1a48f270afa 0x8a46b043ab8a06 0x5e47b2422987ea 0x395467444e38302) (w 0x35bc3a487150ac7 0xd24310822909c6 0x256c20c85a88c1f 0x35bc1f687450e8e))) (q (q (w 0x34432e84e30d0e 0xc24188860f01a6 0x15f47a386210756 0xeae281809f1e4e) (w 0x11ac35584190ecd 0x138e29c874512b6 0x8a2069c0d30ac5 0x138c23840d181a2)) (q (w 0x1dd437283ed08ee 0xc2406980d10cd6 0x1c54288850f0022 0x14e43a287490e66) (w 0x145c30c852b0756 0xda42b7859b0b2e 0x140c1058e931682 0x3c9c2238f470c42)))) (q (q (q (w 0x27c1a489390bf2 0x34649c88ef009a 0x34e4898bd51799 0x17fc3a5890d116d) (w 0xa6c79381f90f6e 0x1a32105c1d11502 0x14ec0ac873b02f2 0x270c28785151512)) (q (w 0x1af421c87070e6a 0x17bc1058135048a 0x140c793857d0bf2 0x27c1868a811a3e) (w 0xc9449c845f1d26 0x31942a78571088e 0x3442f580d312a2 0x24e400a8f471502))) (q (q (w 0x184c46740d19e4e 0x3c9c49c8f4701a2 0x82e30c8f6681a3 0x24e47a38565119e) (w 0x82c2cb42299e4e 0x132105cf271272 0x24e422388ef15be 0x1a32026ce93013e)) (q (w 0x14ec0ac873b02ee 0x270c28785151512 0x8642ea41598e6a 0x1cec0b986b50562) (w 0x270c3b28a890a76 0x10e438387030e6a 0x111c31082450d7a 0xc34793857d0bf2))))) (q (q (q (q (w 0x17bc192809f1d26 0x17ac68f85031e8e 0x1c9a184ca811272 0x25640fc81990086) (w 0x17bc2f58309026a 0x15bc5a085710a9e 0x254449c8f471e4e 0x15bc5a0804d01a6)) (q (w 0x8a4540820b0a9e 0x547a380d111d6 0x23ba068cf271272 0x29f41ee8d1f121e) (w 0x27c79389391e8e 0x134540409f8742 0x153c7a383d7141e 0x2cfc22c8e93013e))) (q (q (w 0x3c9c22387e91272 0x106c5078a2f01a2 0x547a38b3f07ae 0x13606887e91e4e) (w 0x3d1c0268ecb07c5 0x34419b87e9002a 0x1342778026809b 0x13bc27a8b1f084a)) (q (w 0x26e46024027809a 0x684154409f8b7e 0x39e44a140d1834e 0x82e2568b3481a7) (w 0x3d8a114c4bf1749 0x2f52184c04d11a2 0xc247a384bf004e 0x1efa013c04d1ec6)))) (q (q (q (w 0x9c7ae404d802a 0x1e042818abe804f 0x237c724430987de 0x338c31b8596866f) (w 0xda62ee860d12f6 0xacc30f816714f1 0x15c447c85291af6 0xf5e25687c28757)) (q (w 0xf762b78565145d 0x2b6a1f1cccd0f6d 0x547a385451ede 0x338c2ee8a90884b) (w 0x117e576847288b3 0x138e2568b3911f1 0x13d61c589311a45 0x120461383410176))) (q (q (w 0x17fe5a381348ac7 0x183627b8ae712f5 0x2382307c5290b39 0xe3a30ccf47095a) (w 0x183447046398682 0x3d740138f470c32 0x17bc7ad460d9ec6 0xd2454046199ec6)) (q (w 0xe8427b88cf11de 0x1a143798d2b071e 0x9c7a3830d0c32 0x3d8c7ae852b0c1a) (w 0x18667b185ed0f82 0x15a447784bb1951 0x41434286f30716 0x167465586bd0742)))))) (q (q (q (q (q (w 0x17b42f7852b02ce 0x3d747b1860d0c32 0xe8418445699e8e 0x3a4c2128a810b2e) (w 0xda431b88ef1a3e 0x14242b4861f0b82 0x18642f6852b0bd6 0x9c7ae8f630c1a)) (q (w 0xcdc47043099e8e 0x9c7a383090212 0xcdc7a343099eba 0x23840848f5d004e) (w 0x816102812486d3 0x237c671859d0986 0x9c17f852907b2 0x3d747a38f6311c2))) (q (q (w 0x3d8c0138458884b 0x3d1c7ae857111c2 0x23847a3842511f2 0x14a4102859c884b) (w 0x12ec26188f912f6 0x3d7447083371ec6 0x492102cf47004e 0xbfc2ee83df1422)) (q (w 0x8161028ce309ee 0x12ec4bd8c650605 0x20fa22cc5ff097e 0x24ac2f6847307de) (w 0x1f7c0618c210d02 0x122c26184590aca 0xeac3e944598bfe 0x3a5c05d80c3019e)))) (q (q (q (w 0x338c24584c30c6e 0x23842ee8a528757 0x11641d58f471ec6 0xda44708f4d084a) (w 0x9c7ae8f630612 0x1c3c69243ab9e8e 0x337c09a4459819e 0x3d8c1d58309084a)) (q (w 0xe841c543ab9e8e 0x5643db442589ee 0x153c1868d390d0a 0x33ac41d8125020a) (w 0x187c28185ed0d7a 0xc94294884b0bde 0x12ec26188f909c6 0x5412285df168e))) (q (q (w 0x16841b485f90afa 0xeac19b8f631e9a 0x9c7ae88e10c1a 0x15c410240159e8e) (w 0x238419b8015026a 0x3d1c7ae8f630612 0x2c5a00ac04d004e 0x242c3f84027910e)) (q (w 0x54344404d9bc2 0x3b5c47a87c482b3 0x17bc35e81590212 0xfbc21d41598bda) (w 0xc2644386d2840b 0x207c40688c30fb9 0x21ec4054369802a 0xc2417143ab9e36))))) (q (q (q (q (w 0x14a62b28cce8613 0xdde2a28377151d 0x191a2b4c1590f7d 0x5ac29845dd8ce2) (w 0x183675988188bff 0x9a30cc7090875 0x311452b46b583be 0x11dc1a78e9a8d73)) (q (w 0xc1c4958497092a 0x34a452b8a27061e 0x48c56943078692 0xc1e1f78306861f) (w 0x1b7e0c881fd1915 0x13a2370c35b0911 0x25ac34747038922 0x6240f78c8a8e0f))) (q (q (w 0x1c9e4e186468e1f 0x1544325888714bd 0x1cde2e08cba8e63 0x13aa39dc6bd1295) (w 0x6b42f247458776 0x32cc727474b9c9e 0x199a3a7c1a90362 0x9a4136824900fe)) (q (w 0x79436c86c105c6 0x1d9e013868f03d2 0x3ac2333c2490ccd 0x32242c547758322) (w 0x2ea243dc3bb0e8a 0x62465d82591e3a 0x211c2518672912f 0x177c65d46738fb2)))) (q (q (q (w 0x339c0e747d98266 0x23863ae863a9177 0x3892474cceb0bc9 0x1bd4455426384c6) (w 0x23b64aa8c4a91d7 0x40c08280a91b35 0xacc52a82b091df 0xfbc1a4847691e7)) (q (w 0x240e3fc87f50ffa 0x31cc6db86011885 0x1c1438b86c1015a 0x243e1f7871112b6) (w 0x30aa497cb890c65 0x3b443e844418882 0x29b41bc8aca9263 0x7041238c409273))) (q (q (w 0xdac1a84247837e 0x250e48c810286a3 0x113437249919156 0x23ac3c049958892) (w 0xea41d286e48f03 0xbc465a82ee874b 0xf240e2839c8753 0x2792508c3171e46)) (q (w 0x128c34d4a1793f6 0x13c419f4a198c9a 0x22aa19fc4f311f2 0x294e1868a479e92) (w 0x1e32497c2c1125d 0x15944914a558b86 0x78c0f38f249247 0xaca0f3c2e505c6))))))) (q (q (q (q (q (q (w 0x12b431e84850da2 0x120466e848494bf 0x15b42a58b6e94f3 0x29f61a484f48a97) (w 0xae2461c10d1185 0x5452b42b984ea 0x1c9e393853e9503 0x2a463ef810d1041)) (q (w 0x2ace40a82811009 0x2afe3ed8a870fa5 0x2b2642680cf1021 0x2f3a565ced7103d) (w 0x16cc1594acd9622 0x2b4e14c82ec8b67 0x1eda56fc5c30b55 0x8945324ae78bc2))) (q (q (w 0x6ee0ef81ba94cb 0x2bb61788cbf1d9d 0x23a472781671865 0x2bb617882ef15da) (w 0x141c31d85410561 0x15a22a0c5b10b72 0x7844854569941e 0x10ec20783fa8b63)) (q (w 0x159c1e043fb8872 0x16e671581028783 0x2a413d827f057a 0x1a240138789113e) (w 0x2bbe16b80150d1e 0x2c461af81930a99 0x2c5e3248f4d10d9 0x392a592c12900f1)))) (q (q (q (w 0x28dc1f04b2986b6 0x39040b588ce87c3 0x2cfe4db8546946f 0x2e1a01ec03d14b9) (w 0x391a52ec0ad1e9e 0x2fdc0e44b418fd2 0x20aa5aac2311c3a 0x20b441a883114b6)) (q (w 0x222c69d843696af 0x8125b1c78f0e0a 0x6ac0cc4205861a 0x2f445de407780ee) (w 0x12fc62b4b6d91ea 0x17762ee858c96df 0x213c5c4cc631095 0x2e4e00a88aa909f))) (q (q (w 0x213e2d683ef109d 0x30725e6c5231059 0x3a341724bcf832a 0x357c42b4bd59046) (w 0x1cc63a49dd93ba 0x74401340738212 0x30060c8854697ef 0x349253eca7d10a9)) (q (w 0x31c44a54a999532 0x266479c47eb8fd6 0xf5471d494b9e52 0x2822604c4bd023e) (w 0x302427d84fd08c2 0x10f40e544619562 0x28261828bb4887b 0x2ed647f8bab1505))))) (q (q (q (q (w 0x2f2604c02312b9 0x17bc3c34c1d8bde 0xc2854c3d94d6 0x29a40778b4c8a17) (w 0x333a620c2b1056a 0x3116439839b0e3a 0x34cc31f837b1a59 0x1a5412c82b3188a)) (q (w 0x1c3c0c88cbb039a 0x315e6a48134988b 0x24da631c5d717ad 0x19443e6430f861e) (w 0x3afc2184c658f92 0x319460e44318242 0x1ed2644c5ef18f7 0x3c4c53d4cab9276))) (q (q (w 0x84c3e5414f829e 0x1e543dd87b50f86 0x2afc16488528427 0x1b1c49582a708ea) (w 0x122c53dcdc70d02 0x111c3dd89e51b8a 0xba413b82190426 0x2a0c54b81090242)) (q (w 0x14d43c3859d06b6 0xe7418280210632 0x24d41e6839b0682 0x4841ad84ca8427) (w 0x279417e82ff18a2 0x84c630832311b2 0x24d41e6839d0736 0xc8c66289e48427)))) (q (q (q (w 0x29ea265c01d18c2 0x20244094a7b9b8a 0xa9c31187ce9013 0x371c53d86810d8e) (w 0x188e3ca88091b8a 0x86413b828d1949 0x24fc1a080190c46 0x53c26583971856)) (q (w 0x4840918109079a 0x2c5c43744cb926a 0x1e5665587ba8c47 0xe5c4328d5b13b1) (w 0x287c76383350c92 0x272c4d28935079a 0x1df43ca86810d8e 0x4842658ebb13ca))) (q (q (w 0x188c1e687b70212 0x80c78644cb926a 0x132c46c84fd1c8e 0x24d41e6814f0426) (w 0x17cc2f789b9183a 0x30720a7cc890bea 0x360c0a74213926a 0x3cb405e414f9912)) (q (w 0x2322311c9990997 0x17cc77c48098182 0x188c0a749a59332 0x2ee447c46239912) (w 0xf3447a89a709fa 0x2766606863c91eb 0x27944cc8a7b8bea 0x273c53c4a8391f2)))))) (q (q (q (q (q (w 0xccc49f863d000a 0xf342788bb908b6 0x373441f493f8246 0x2afe44f8dc694f3) (w 0x2afc067871708e5 0x1edc3dd8a7907de 0x204c6e6886094f3 0x7443db87c314f2)) (q (w 0x2a9419a83170b3a 0x24fc4f28bd30916 0x23d40848a8305fa 0x269431183cd0862) (w 0x32240a785f31332 0x192441b414f8f7e 0x2b842d38d7e8863 0x1b1c4958917054e))) (q (q (w 0x124469280cf0d02 0x4d413988788b4f 0x24d2139c28d0522 0x2f409a82731cde) (w 0x9ce14682930522 0x2492149c0570739 0x32240a787bf04e6 0x9ce32887c8829f)) (q (w 0x3bc214847d0991 0xd5c67285650a8a 0xa34492898b19b6 0xac41598135007e) (w 0x135c6c1850916b2 0x32240a7894b0426 0x39a109c5ef017a 0x2f3c5ac82b319ae)))) (q (q (q (w 0x360466d85651b06 0x3cd405e44299896 0x48421487cf0bde 0x84e644814f0426) (w 0x84c6c18b5911e5 0x2494644814f1896 0x3c1c644414f9912 0x53e0a78291051a)) (q (w 0x2f4109cf350f9d 0x325c2f7814f0853 0x20720a7c5f31912 0x208440d882514b6) (w 0x188e25a8b748993 0x2e94517841f1669 0x204e7308ca8883f 0x206e181895119c5))) (q (q (w 0x209625689fb19c5 0x15da43cc44f1105 0xe7a49acd2d0932 0x24fe02d831d06aa) (w 0x309a4a8c44f09d1 0x16724c5c2ff07fa 0x1544e9452b8a56 0x2a0e3cd87b6934b)) (q (w 0x45c3ea810b0f41 0x18603080148fab 0x520c6c18d1901 0xc3c00a494b9296) (w 0x2afe3268c7e861f 0x2d1225ac4b51749 0x19646ec4b178c9e 0xc601880148cb3))))) (q (q (q (q (w 0x1c0a3a2c6570e89 0x194c1a247038c9a 0x1c863268720868b 0x2c625a2c0071a9d) (w 0xf340474b198caa 0xdfe17e837e811f 0x525bac0151b25 0x17b4220467b8cf6)) (q (w 0x15a64cc85688883 0x15ca44dc6511135 0xbfc1f0457387a2 0x2ee600a8bd487c3) (w 0x189a2c2c65b0b09 0x196c59546278ca2 0x26c632989b08cb7 0x2cea44bc191112d))) (q (q (w 0x244c2b146558caa 0xb5c00a82e48ac7 0xd162fc834485cb 0x2952595c6511e11) (w 0x193c4974a558c92 0x24be32b8c528c9f 0x1d2a1f0c30107c1 0x16cc2df474b8266)) (q (w 0x16fe1868a5c8b67 0x25a52ec05b1bcd 0x1506159863d0a82 0x247a59dc0ad1ea1) (w 0x2e9c1cd491f92aa 0xb1c61a4ba790e6 0x2f4e09084fa979f 0xe1c256841f0c79)))) (q (q (q (w 0xff4412441f829e 0x12b4517841f104b 0x107e25a814f070e 0x2f425686490f9d) (w 0x273a5eac7cd0996 0x15bc1ee88250dfa 0x53c1c38e6f1b06 0x3845ea863f0c7a)) (q (w 0xf7621484cb14be 0x2dbc15886d1145d 0xe1c09a8c330472 0x18fc31e84cb029e) (w 0x2c8211cc42917aa 0x253c2ed8b070bea 0x18f40a783870bc6 0x27446d646fd8c7e))) (q (q (w 0x8e414882ed0be6 0x297c07083dd0dfa 0x8e65ea84cb0852 0x19443f280c11029) (w 0x19443d6429198fa 0x9cc73343dd8f62 0x3cac1488933061a 0x48408480bd029e)) (q (w 0x8e626581230472 0x107c2148bd519b5 0x17cc26584290472 0x106c5078a2e8473) (w 0xa464d38b1f07a6 0xc3c68085f31211 0x13ec75f8a0d0522 0x2f40a78387134e)))))))) (q (q (q (q (q (q (q (w 0x8e45ea84cb0852 0x214432488528473 0x9cc2718cda861f 0x10a4265814f070e) (w 0x212a139cf150b42 0x23f47488a79116e 0xf4e3db87950d0a 0x111c05085230f81)) (q (w 0x122c53484f704ee 0x1d0409b83a107a6 0x1c1447e86f3037e 0x35f43ca86830d0a) (w 0x351c49281d10f6e 0x360c2fa8135051a 0x8e40a7838709ae 0x10a426581210212))) (q (q (w 0x53e1398f150b42 0x1f2211cc99b0f8d 0x2f43e68651029e 0x3c320a7c875017b) (w 0x2f605e814f11ba 0xfbc245892b17b9 0x19443f0414f94ae 0x194440a42738fca)) (q (w 0x2f463d428d9022 0x51c3db40bd8bde 0x1f3c50c87b4828f 0x107e69587c087a7) (w 0x18e2214c8eb0e81 0x48c17a44cb861a 0x18e60ee879685eb 0x1ef237ec765109d)))) (q (q (q (w 0x31e42754795817a 0x22de76d87c4909f 0x2a3a46eca690269 0x36bc0e5457b8af6) (w 0x20b406788069213 0x253e0c585e09267 0x1f124d3cdc71b45 0x1c02f49d1911a)) (q (w 0x34144294a19800a 0x44c1d7869a94bf 0x216c43b85b48227 0x209a2dac93710ae) (w 0x2acc3f84a799e7e 0x208c14088689567 0x279c1764b218ffe 0x29f441749e78c7e))) (q (q (w 0xd247414a7d9092 0x252c32984f510a2 0x15f408189191156 0x252e497886889eb) (w 0x357a5eac281162d 0xe2a606c38b0ebe 0x40a5e1c5391786 0x1354402495392a6)) (q (w 0x135600a881d1032 0x307641684911071 0x10d2314c6290f9d 0x7743d34c33861a) (w 0x16241d68ef4986b 0x313c2444c538b1a 0xd745bb4c4f890e 0x27e422d84f696ef))))) (q (q (q (q (w 0xb04112886e98f3 0x11fa154c2a90556 0x2f2263dc137027e 0x33c2211c4230fd2) (w 0x7e429543b18762 0x10d46398cb68a57 0x1dec1d38dee8fd3 0xb40c24bc989d2)) (q (w 0xc0a0c2c2a7054a 0x24025d2c4c7174a 0x37c68b4c7f889e 0x12961ba84a49903) (w 0xf3c1ea83df07c1 0xf865588d1b13f6 0x1ee2644c4c31485 0x7846784c97817a))) (q (q (w 0x187630e8642994b 0x14ce19c85950a65 0x147428d8d4310c5 0x14762c6858b0a32) (w 0xfbc5a885c10c75 0x12645bd87ba996b 0x32d400a80bd0d7a 0xfbc21681a90362)) (q (w 0x122c27f85030212 0x32cc09785331836 0xad44074b7b8362 0x22d265ac0bb018a) (w 0x2f438b889f0932 0x32d46ee8473002a 0x2dec3ef84ff0212 0x14cc26181a907de)))) (q (q (q (w 0x122c25681b11966 0x12b43e18c1b025e 0x32cc3e545339836 0x260c29988b58362) (w 0x31422f8c428a67 0x201c3eb87f507de 0x2cfc29940c5905a 0x1e7222fc1b10352)) (q (w 0x256c62187ff0d3a 0x2f7438987110de6 0xec43d3453387de 0xec6299884d0ff2) (w 0x14ce0d886110c75 0xfbc5ee892d0875 0x31455283050f86 0x31614d81d10762))) (q (q (w 0x3143ed8dcd0fbd 0xbbc08484f30d7a 0x14cc30f85c1167e 0x266410081ef0f6e) (w 0x122c0d481d1017a 0x22d422f84bf0986 0x31660d84ad0362 0xec660d84c30f69)) (q (w 0x541d8814f0f85 0x306c25688b5018a 0x53e1eb8c1a818b 0x5451280bb1b95) (w 0x6a40a783ef017a 0x12620a7cc1b0916 0x1eec0d88cb30352 0x1f0445a80c5029e)))))) (q (q (q (q (q (w 0x179c31d40c58bda 0x12ec0d881330be2 0xe2a0a7c0c51836 0x140c53b43b18692) (w 0x320a22fc30d07af 0x21d41ee45338aa2 0x371478843dd9826 0x17a62f481008e23)) (q (w 0x1ef43e487751505 0xafc40c48b5802a 0x348c3fa49838fae 0x2aec45580ad1232) (w 0x2cfe0be8bc69507 0x310a34ec69d0f91 0x1d825bdc765135e 0x27243e14c13817a))) (q (q (w 0x8943e54c1b8f8e 0x207408887a69887 0x32ce68887b69907 0xe143d6811112d5) (w 0x37a265ac823002a 0x213441187e1021a 0x19645904cb7802a 0x14e232cc01505c6)) (q (w 0x20841a486471386 0x2642660c015103a 0x2ec05e8cc5802a 0x18fc0d68ccd856a) (w 0x17bc4df84fb0212 0x162a66bc1330c7a 0x142c0734cdd83be 0x307c15a85f519cf)))) (q (q (q (w 0x335c26184ad035a 0x34062f785e499e3 0x2922678c13319e2 0x4cc6804a498bde) (w 0xad460f80e69a03 0x3c1461087de9a0b 0x2464540892b19d2 0x77c59980151156)) (q (w 0x1d943388cb70992 0x271454086470f6e 0x122c00a85f50bde 0xe405d82b10432) (w 0x153c0d68d05056a 0x130c2568a491a02 0x20ea264c0bd19ae 0x117e428884b08be))) (q (q (w 0x20d46ee85f51055 0xad405d84c9105a 0x2f400a8d01035a 0x33c466b84ad0916) (w 0x377457586b88993 0x25ec2cf483587de 0x234406284bb11f2 0x335c2648b610ae2)) (q (w 0x143a264c5f316de 0x97431e459f967a 0x20dc4a5885a938b 0x2eb44968bdc9297) (w 0x8d41d44a4987de 0x1992575c2b3056a 0x9ec13f8be91c7a 0x29e0538222967b))))) (q (q (q (q (w 0x88e256843f09ed 0x10fe1b583730a71 0x57e0af81570a21 0x2f7608484fd18e9) (w 0x183a1e0c3010781 0x19a307c303133a 0x19e446d874501da 0x131471f40678776)) (q (w 0x1316281880e81db 0x223233cc5030ff9 0x241c3fd4c21889e 0x335e0be88a6996f) (w 0x2da65b48bf50605 0x1eda5faca2b0a99 0x1cfc2934cf1838a 0x390451b820e8a4f))) (q (q (w 0x340602d87b6841f 0x2d2a682c8bf17bd 0x2b6a1b5c02f06d6 0x1b72578c56515e2) (w 0xfb46b7802d0622 0xe3c21f832707ea 0xec4513850319d2 0x191c4e186f30692)) (q (w 0x264a36ec8ab0e2a 0x35dc10749938682 0x4443d64b4b8aca 0x3b4c3de4d1f9046) (w 0xfbc4878ae09a43 0x34ce05e8db8921f 0x34e61e7811f152d 0x350e1f780cf08ed)))) (q (q (q (w 0x9a61bc05b186d 0x25dc4b880df022e 0x74405e801504f2 0x39643e34977839a) (w 0x9dc010839f0682 0x5cc05e80150462 0x52c61b805b1cea 0xab401082769a8f)) (q (w 0x16c2f98c4f073e 0x36d26a4c14b1cea 0x267c0888caf17ca 0x396443187ab10ca) (w 0xc646d68303081a 0x5cc05e8015004a 0x35a26a7c5ef03a2 0x26341d0858d1cb2))) (q (q (w 0x1b643ab87791a9e 0x5a43e4868f110e 0x351c09a815303f2 0x6240b980bd002a) (w 0x16c0e681d11cea 0x52c2f785f3186e 0x35241a083550f96 0x17cc02d814b12ee)) (q (w 0x45c38349778f82 0xac41f98ba09a8f 0x39640af817312fe 0x1d9432387350a06) (w 0x37c6a34d4994ae 0x353e0b981bc9a8f 0x1a3c48687b7056a 0x546a380bd002a))))))) (q (q (q (q (q (q (w 0x2f43ca89770f6e 0x37c08b81029a8f 0x14426adcc4f0176 0x14e40dc854f1536) (w 0x140c6ad83411cb2 0x7444f481dd0f5e 0x1cd45c989191a8e 0x25dc3db86471386)) (q (w 0x17cc05e80150f2a 0x2a6e0ee896a93d3 0x1a3c4f487ab0222 0x25dc3db80bd002a) (w 0x2ec66249778f2a 0xd6c62780df022e 0x17cc3ca80bd12ee 0x244c5b8863c822f))) (q (q (w 0xf442a28b65174e 0xd6c6798d650a12 0x27424bbc0550be6 0x2f400a8d3319fa) (w 0x27461e783a10f82 0x244c1e583c516e6 0x36741e943c58796 0x1f3c32287ca93d3)) (q (w 0x191c4e187c70f92 0x27a41a080bd002a 0x19162f983a107a2 0x14ec3db81731959) (w 0x215c42a86c319ba 0x2f400a8d7510b2 0x27a4699864493d3 0x221c3ab86471386)))) (q (q (q (w 0xf441e780bd002a 0x1a6a322c5f30742 0x191424584b317b6 0x1d5c4e183c513d2) (w 0xf2c1e788870c8e 0x2f400a83a107a2 0x30ba1e2c5f312ee 0xf2e42b88550d86)) (q (w 0x12bc27c8e510909 0x42406f8d330967 0xf1405e8f330be6 0x102227cc795022e) (w 0x15fc287440980aa 0x5dc281851d0a72 0x1cd444387571cb2 0x1f1c3e586471386))) (q (q (w 0x2d3427b8465081a 0x77c1a080bd002a 0x1de719807682ef 0x17cc53388b102ed) (w 0x9345a684f711a2 0x1543e48a671cfa 0x5434786d91d46 0x1edc03b8bab017a)) (q (w 0x9da0bbc0550812 0x1196013827916b2 0x7c44c681f703a2 0x540bb814b039a) (w 0x30f20bbc055017a 0x47c259451d934a 0x2dac28e817701be 0x45c1e285f312ee))))) (q (q (q (q (w 0xad20bbc4f90f2a 0x7c46f6407780ee 0x1541188077039a 0x8c00b82b300ef) (w 0x25dc06f8055073a 0x12ce3ca8117078a 0x2f4550812900e9 0x336203ac40900aa)) (q (w 0x218c4328879195e 0x1d5c1e586731a92 0x270c44387830ef2 0x128c03d43cb8c8e) (w 0x21843f1885910de 0x1ec12683ca80f7 0x1d943db8da91cfa 0x221c52b8e750f06))) (q (q (w 0x12cc3c88077055a 0x2f400a84f902ee 0xd542f989770016 0xf1453380170632) (w 0xc00281170f2a 0x8c13b82190bde 0xda03bc02104f2 0x1ee2be85e51b5a)) (q (w 0x3964143828512fd 0x210442f886915ae 0x2a5401b43cb90ce 0x1ec1e5403793f2) (w 0x73203dc8ab0e12 0xdc03d87b71b5a 0x9dc1188077159a 0x8c00b80210bde)))) (q (q (q (w 0x2f400a83050632 0x9e44bb85f30016 0x45c02a8795078a 0x299c1a0839d000a) (w 0x45c02a8795078a 0x37fc3db4037800a 0x5dc259807480ef 0x140018795078a)) (q (w 0x1ee05d810280eb 0x2c9402581ab056a 0x1545ed802703a2 0xc3ca83c5006e) (w 0x22ac48c80750c46 0x5de2f980bd002a 0x5dc5f98d2d1d69 0x17cc03a862312ee))) (q (q (w 0x2f6c5fb8b2482ef 0x17bc4fc8acd1ae6 0x2f400a8177134a 0x1e541e2803700aa) (w 0x29ea01bc0750006 0x234431f8577134a 0xdc25684c909ee 0x188c3ca8977078a)) (q (w 0x1408b85f300ea 0x14d419d88d8806f 0x150c65040758a62 0xd9c0c681af026a) (w 0xbf418c83c91852 0xdc05e8d4d0006 0x45e0b685f30a12 0x5b408b85ef0a61)))))) (q (q (q (q (q (w 0x153c2c48cb4822f 0x1d5c0de81730a8e 0x2a943478887121a 0xc6419c87b70fda) (w 0x14bc2ff8a5d05fa 0x2f400a85ef0a62 0x5de28b85f30a12 0x10dc125807f0001)) (q (w 0x113c281834f0b52 0x1ea43d583ef14b6 0x1e943d787a70f62 0x2f400a82611536) (w 0x22ac38a87091172 0x5452b87650d1e 0x3d143db81ab817a 0x344c29a816b1a22))) (q (q (w 0x17bc2f9829b0016 0xdc001879502ee 0x30ac1e681aa869f 0xd3c02d801d0f6e) (w 0x17bc2f9829b0016 0x6ae01b879502ee 0x1e941a7c1dd0e0d 0x1ec473587b2878b)) (q (w 0xf2e3d783c98f4e 0x1a3c52b87651536 0x424251c3c50813 0x8645ac8813152e) (w 0x6400d859104ee 0xf34107839d035e 0xd5c2f780bd002a 0xdc08b8177031a)))) (q (q (q (w 0x1edc2f985090f2a 0x14a20d7c1ab186e 0x2f45a5820f13a6 0x340c4278d6c8967) (w 0x14d40b2816f004a 0x163c19c85951af2 0xdc05e80150742 0x29146d5416f8a12)) (q (w 0x102410c816f073a 0x22ac38488db0966 0x6342f780bd002a 0x142401b811702ee) (w 0x6ac61b87b70be6 0xf140d787951172 0x1e5405e80151172 0x6bc0d58c370f6e))) (q (q (w 0x1cc1e68a9682df 0x8647a184a30212 0x14d4181827702d6 0x7401180170042) (w 0x1edc024816f0632 0x6ac61b8357031a 0x2f400a81770bde 0x142401b80030f2a)) (q (w 0x31d200bc1170be6 0x1464313401d817a 0x8e08887b10f66 0x1ce71c8bd109f5) (w 0x5be08481179c76 0x13ec687842711fd 0x8c64484c917ba 0xb8468f87d502de))))) (q (q (q (q (w 0x1d5c3bc8109003a 0x1a3c44380270db2 0x1e5405e8015070a 0x624726416f84f2) (w 0x16c0a58e75039a 0x5be05e816f0f6e 0x1b64013802305c1 0x221c3bc87570d1e)) (q (w 0x5de37e8a568047 0x21b443782c510c1 0x9342e18df48357 0x214c30080b8835f) (w 0x1e240bb81af10e2 0x1c2413083cb0222 0x5452b87651156 0xf5c41f41af817a))) (q (q (w 0x8c0d581af108a 0x1cd413b82191b5a 0x8409881530eae 0x85c4438647060a) (w 0x17bc0c4895d03a2 0x39d461b87c9039a 0x2f400a805b0296 0xdc2f980030f2a)) (q (w 0x296c3d5402382de 0x544b58c830222 0x1e543f687b70f82 0x8c52b87650d1e) (w 0x1f2c01b80bd002a 0x5cc62341ab8be6 0x5413b81370562 0x844ae41af817a)))) (q (q (q (w 0x302210bc0030032 0x86410b82770036 0x5bc01b80030356 0xd0405d8f588037) (w 0x320c6a7854d056a 0x1fb43db87c10f96 0x1a3c48688ab0e2a 0x8c00d80bd002a)) (q (w 0x1e5401b85f30a12 0x1a3c3f687b712d6 0x1e5401180bd002a 0x22ac4468dde8037) (w 0x742f78d030047 0x841ce83a1079a 0x2f400a80a10032 0x5be00d85f3006e))) (q (q (w 0x1e544468a9b0f51 0xf3400e868f0742 0x6ae05e80150036 0x9e435c8219035d) (w 0x30ec4ab83ef0c02 0x1ea4424885910b6 0x1ec20d7c0bd002a 0x6ac0d7844f1536)) (q (w 0x74347816f0f2a 0x2f400a801b079a 0x1e920b7c0370be6 0x54347816f1536) (w 0xf3400e8795017a 0x33320b7c5ef0036 0xdec1b385431a42 0x1edc0b78a670b2e))))))))) (q (q (q (q (q (q (q (q (w 0x5c01b8003017a 0x23d45cd416f8036 0x42400e8a6b079a 0x2f400a8464803b) (w 0x39d40c487950357 0x52c0e681f903a2 0xdc001895d0042 0x5bc61b801d00b6)) (q (w 0x274400bc0170036 0x16141db8d3c8037 0x1f242468e7d19b2 0x222c1b887c30f9a) (w 0x1d5c3ca87c5111a 0xdc05e8015110e 0xef200ecd031a66 0x220c18583730b8a))) (q (q (w 0x2e40ef889b19b2 0x1f0c3e087cb0f92 0x2e4c38480650f9a 0x137c44387790eae) (w 0x5401b8017003a 0x5be3ca8387017a 0x226c66c83730779 0x1f24228844b03be)) (q (w 0x1e540b787cd0f82 0xe1c443875700ca 0x7426f80bd002a 0x762f987b7002e) (w 0x34cc46c89ff09f9 0x47c421416f8212 0x274c1a089f31eb2 0x1f0c00b805514d6)))) (q (q (q (w 0x1be20d7c7c1006e 0x222c1858371091a 0x340c3e280b9111a 0x1c2438a816f035e) (w 0x1f0c3e087cb1726 0x19405e8015070e 0x15f401b801700aa 0x6e2f9801b003a)) (q (w 0x7c43ca8d330355 0x8473d81cd03a2 0x368401b800312ba 0x5c02a801b0296) (w 0x24e41808a6e803b 0x344c00e83cf1ac6 0x36840e68e750006 0x5c02a801b0296))) (q (q (w 0x151200bc5ef006e 0x1f3a00dc37d0366 0x3cca00ec7bb162e 0x90a010c109022e) (w 0x37f201bc2770be6 0x1643b141178006 0x4c44fb416f8006 0x6be70981048357)) (q (w 0xc2444586010999 0xb842c0862e8367 0xa1c30189d683e3 0x111c6394217850a) (w 0xb1649684728487 0x1e5a19cc17d0d49 0x1c54238435783d6 0x24246058508870b))))) (q (q (q (q (w 0x6444d681fd0d2a 0x4bc0c485e0878b 0xf5e05e88990797 0xf5c0b68a4f12c5) (w 0x62430b44098c42 0x18841eb80bd0812 0x124434d43d7924a 0x47c1f044098c9a)) (q (w 0x160c6fd872287c3 0xedc6f744658b02 0x3662239c88b139a 0x2afa251c1911b5e) (w 0x288446844b3889e 0x38bc1d444f989f6 0x14be0f086348a3b 0x387c2558e350ef9))) (q (q (w 0x14c65948a588957 0x11da29ac4b91b39 0x1c540648abb0102 0x113c21c44779156) (w 0x2d841074439861a 0x25646208cbe841f 0x160605e81911986 0xf5a2cac3731149)) (q (w 0x3c8c29443d783fa 0x62426484988a53 0x17fe05281068be7 0x10e1cf804312b9) (w 0x15dc696812f0bc1 0x1cc412783088bc3 0xc22300cb811556 0x23c2322caab0502)))) (q (q (q (w 0x68c196845304a2 0x21fc171896f0c0e 0x19ce44386d30f1e 0x37ac37184531115) (w 0x78c1dc83b5025a 0x221c3698be51632 0x1a560a583448773 0x1be60e68d450739)) (q (w 0xe7a294c5291c81 0x1bf61ad831d00b6 0x2faa37cc6f90b39 0xa7c36d470791be) (w 0xb5c00a8abb0612 0x338c1ce84e28e47 0x233c58a81c5066a 0x138e17f8e411352))) (q (q (w 0x2a8a2c8c5910c2d 0xd0451d476385fa 0x343425c83e7090e 0x1f3c2e188908f4b) (w 0x17c43e687cb0ad6 0x117422b845b088e 0xdfc2b38c788ad7 0x11742b587c912f6)) (q (w 0x32ea1bfc45713f6 0x17042e187cf16de 0x1f244fd84471122 0x17c43e5845d0f9a) (w 0x25ec5bc437f86fe 0x222222bc45706fe 0x1f3c32485f501a6 0x242c3db45678f9a)))))) (q (q (q (q (q (w 0x2f43dc81d103fa 0x222413c82ed0ad7 0x19241bf84470ace 0x11743e684570f9e) (w 0x1f3422b87cf1b7e 0x36fc3e6437f88ba 0x6be0d7866488af 0x1a9408481d502fe)) (q (w 0x1ee42b582f31216 0x1edc17a8797017a 0x1f3c324868f113e 0x1f3413e82830f8e) (w 0x249413c80bd0f72 0x34c444c417f84f2 0x23ca0eac0bd03fa 0x4fc1348219123e))) (q (q (w 0x181c28b81d50f6e 0x221c360877902fe 0x192405e87b90d1e 0x5fe3e784570f9a) (w 0x4240e88ab519ed 0x1ed45f588df1602 0x18b4318854f05a6 0x19241bf842d0916)) (q (w 0xd3406a41d58f9e 0x1a241c583b100fa 0x1a3c44f80eb1a46 0xb4e08486470de6) (w 0x1ed451985f501a5 0x1efc1d08ac105a6 0x13ec4f284f70212 0x1b643c186f303aa)))) (q (q (q (w 0xdfc34788870c8e 0x115c0bf87bd0536 0x1f3c3e686490f8e 0x13dc2c98c8a82ff) (w 0x170c2a7878d0916 0x17c451587cb1802 0x1f3c324837f0322 0x5cc1a08bf483ab)) (q (w 0x1efc1d086a50716 0x1bcc1bf808f09ee 0xf341bb408f8c8e 0x229c0e8859b153a) (w 0x18b42a7854702e6 0x24343c1808f0916 0x1924515868f110e 0x17d43dc87cd0f9e))) (q (q (w 0x36fc3e681d50f6e 0x23e0bf87cd0f9e 0x18c4084848b1661 0x1ef406982c1162e) (w 0x1c1a0bfc7cd0c92 0x18c416487b50242 0x1ed20eac37f0916 0x2f4c08487bf1da2)) (q (w 0x5fc0ea84fb13ca 0x221c36c889f0f06 0x1f3c324837f0d1e 0x36fc04787bb0f9a) (w 0x17b42fa87cd0f9e 0x5fe4758388811f 0x14e43a4871513f9 0x1ed42458aff0a9e))))) (q (q (q (q (w 0xd243e585030986 0x17c447c8b390f8e 0x338c25687c30f7e 0x31ea0eac08f06fe) (w 0x1cd428881231432 0x1c4c2fd8173002a 0x11c43b48747144e 0x1f2c28183e70816)) (q (w 0x227c08242c98692 0x27f4084871705a7 0x75416484450142 0xcdc3df8b390f8e) (w 0x12b43e188f90916 0x338c26187b50be2 0x17b43e6808f06fe 0x23220eac42d19ee))) (q (q (w 0x5cc0e887b70186 0x15942a38f2309c6 0x17b40ea83171856 0x12b426187c30f6a) (w 0x4244bd8ce311f2 0x14241bf808f066e 0x153c31f41d58be2 0x1f1c28183491786)) (q (w 0x14243e587c315b6 0x13dc1d083010be2 0x75425d89e50f7e 0x158a164c37f011e) (w 0xcdc08482c907fa 0x27943df83a105fe 0x23c0ea84bb09ee 0x310c67b408f86fe)))) (q (q (q (w 0x365a0eac42d0be2 0x1de43da87cf1cca 0x3aac44382bf0582 0x32ea164c7bd002a) (w 0x1f1c76087b70be6 0x170432387350a32 0x21fc6cb85c30f9e 0x10b467b89970f1e)) (q (w 0x1f3404787c9002a 0xbd62f887cb0bda 0x3ccc27d83e11911 0x1f3c17a88b50212) (w 0x21fc36c8d970b86 0x541bf878f0d1e 0x265c3e685f10f96 0x1f242168cf70bda))) (q (q (w 0x2cdc3e742f5811e 0x3f458b8d970f86 0x1b6c3698779019e 0x1eec0ea88870592) (w 0x1f2c3e6899705ea 0x10b42f885ed19ee 0x1ef400a808f0f92 0xb2626184fa83ab)) (q (w 0x2c8a17ac1091e66 0x16321c4c1eb0222 0x28fa1d8c60705be 0x19445d843e18a06) (w 0x14cc05f8afa88af 0x17045c285aa817f 0x34fc05f87cf1e82 0x1de43c1873512b6))))))) (q (q (q (q (q (q (w 0x221c323878f0eae 0x19441bf87c70a06 0x1f2c0ea80bd0f72 0x1f243e685190be2) (w 0xe8411140bf811e 0x4fc6f486a90f86 0x4843db87b503c2 0x194457685810212)) (q (w 0x1940ea80bd0f72 0x1f3428c85f11456 0x19605f808f0f92 0x19425185b10f6d) (w 0x2f43dc8a2b017e 0x1f243e6865103aa 0x2af422b4065811e 0x13fc1d088870eae))) (q (q (w 0x1f24328837f0246 0x1e5a05fc1d5011e 0x17b43e680bf00ca 0x74417881d480cb) (w 0x146444387570b1a 0x17b43e686510742 0x32aa05fc08f0f92 0x227c05f81090242)) (q (w 0x194403287bb0d1e 0x17b43e6808f0f92 0x227c49d40bf83aa 0x17b43e686510d1e) (w 0x13fc09087b50212 0x2fc03287bb03aa 0x2fe04787c906fe 0x270c31d854f1391)))) (q (q (q (w 0x1a1a111cce90e26 0x1f221bfc48d091e 0x194c32b87cd1332 0x299455b86b888af) (w 0x115c3e744e3844a 0x3bfc71845118c9a 0x7446a745339dda 0x14cc60987b71942)) (q (w 0x31c479782ef05e2 0x14ce3e281091db6 0x158e3ab871f10f5 0x194465f867b0f99) (w 0x7f40fa87c9026a 0x159e22b87c5017a 0x17cc2b380e50bed 0x2f422b87c5017e))) (q (q (w 0x159e4e18c5888af 0x1f1c2a781730c8e 0x366407288e91c9e 0x115c3e580bd05da) (w 0x744443856281cb 0x115c03287c50f92 0x32fc08481fb0f2e 0x7f40f781f5026a)) (q (w 0xac469785808ac7 0x2a0a0c8c1fd0322 0x42405e8457188a 0x7142b187c1197e) (w 0xacc05d875d0386 0x7f40c88bd704b2 0x6460f781f5026a 0x39222bcda71975))))) (q (q (q (q (w 0x13d453e40e58322 0x1b44ce812701be 0x16642ce8ca90742 0x9742ec829902da) (w 0xbc408480bd0a82 0x2ec176870f149e 0x1b66cc8c8b055a 0x1f243e686511559)) (q (w 0x1c3c52780bb00da 0x17c405e86bd05da 0xacc10c8a3080db 0xbc4084827900da) (w 0x17c405e82ed0f82 0x4d42ed854080db 0x58e50a8163055a 0x322c0b1806d0399))) (q (q (w 0x32f2036c2ed0e1e 0x7bc09a8c0b0bb6 0x39403681fd03ea 0x1f2432b869a80db) (w 0x31bc3f540e59de2 0x25e20b1c7b70cae 0x1edc0b187ff1e7a 0x1ffc32b87fa82c7)) (q (w 0x7d628887c48323 0x6b42f286111195 0x12640d482ed0266 0x14bc3d341ad817a) (w 0x175c69844f5909a 0x144605e88cb0352 0x6fc79e86511ba1 0x40455d868511fa)))) (q (q (q (w 0x175c31b81b503a2 0x17ac7a041018d7a 0x2ec05e87b70202 0x1c94073803500da) (w 0x6b428882b5183e 0xbc43a78760806b 0x39e09980bd05de 0x18fc7108f0f1a61)) (q (w 0xd2080c12f017a 0x39c09181010212 0x152a01ac06d035a 0x12b40778035169a) (w 0xac407381230202 0x6b40368511056a 0xd44cc88ec806b 0x3bc0934035817a))) (q (q (w 0x312c10081010a5f 0x39c01a806d05da 0xd60d68511056a 0x6b401a85eb0531) (w 0xd605e8133025e 0x13d410c81631069 0x49c07784b90566 0x2f43db848b0f96)) (q (w 0x282427a41018212 0xd0408084ad067e 0x1f2c4cc87c10a8a 0x1edc35e89b70916) (w 0x5ac31b85c100da 0x3384103817302d2 0xea40848035026a 0x177c2f580bd12b2)))))) (q (q (q (q (q (w 0x66400382408203 0x177c4ac810111e6 0x17ac01a806d017a 0x58c4ee80228203) (w 0x111c2788c851926 0x81c30f810900ba 0xea42a18195000a 0x33840b3816b02e6)) (q (w 0x17ac09a89590482 0x18ec05e86bd00da 0x266401a81011976 0x9400440238432) (w 0x313c1cd8b7f063e 0x18c2a18195055a 0x174620854c80bb 0x1c4035806f029a))) (q (q (w 0xbbc7878123023a 0x4c412a823305da 0x2f44db85eb0046 0x40465d863b00da) (w 0x272011c999006a 0x97a02ec42b0112 0x13c40934063852a 0x59c0b582070c3e)) (q (w 0x174031813519c2 0xacc158851d01de 0x8e01a81010046 0x17642686571091) (w 0x25641d481090fed 0x1af405e87b7168e 0x7442f580bd00da 0x8c5a3813519c2)))) (q (q (q (w 0x9e46ea4023806a 0x1a0c176813f0cde 0x1ee474e810503a2 0x5cc3378eb6806b) (w 0x4fc08286630d06 0x9542a085f680c7 0x2f4177876104ba 0x42401a40238046)) (q (w 0x1b43db86bd0046 0x1af2011c0bd0f82 0x122c2f44035817a 0x1fc40be880880d7) (w 0x1c63db87d10ffa 0x22625e897b1c75 0x12b447a8291066d 0x3be2f68022813b))) (q (q (w 0x8d40b380e70269 0xac417782f11c9e 0x5cc00a80bd0472 0x5465082ee81cf) (w 0x4d4104895e8203 0x49e00a894510ea 0xa5c49e8ef30029 0x39c00a8101024e)) (q (w 0x2f1449e412782e6 0xbcc0b980e70202 0x20e2073c015024e 0xbbc00a41018862) (w 0x1ecc32587ac824f 0x200c32587fe829b 0x266a0b1c015017a 0x2562073c7c701ce))))) (q (q (q (q (w 0x24dc01187d90be2 0x5a600a80bd1cee 0x1af20b5c0ef0029 0x5ac49e419580ca) (w 0x1ffc328880082d7 0x8a0ccc015017a 0x5a40b5894500ca 0x5f43dd8173002a)) (q (w 0x42403141698f8e 0x52031c23901ce 0x14bc46e416b992e 0x312c1768209041a) (w 0x6b600a82b50562 0x3cec0d685f11c9d 0x18c05687c100ca 0x5cc073816902d6))) (q (q (w 0x5f43dd8015017a 0x7d400a40638f8e 0x17b421987c080cb 0x1d9428185af0a2a) (w 0x19bc13787330d42 0x39e09f88a70d46 0x18d446481950e21 0x48408481d1017a)) (q (w 0x18c7908a1b002a 0x8241018b0f00ca 0x9545e24169802a 0x192440041ad802a) (w 0x18410941f59006 0x5a40d682ef0403 0x1f020b4c01500ca 0x19bc54681ad817e)))) (q (q (q (w 0x24f2103c1bd0d46 0x3614767423582d2 0x2f4631823f052a 0x20241394239802a) (w 0x97e00a81090242 0xf74139810b1011 0x25404581351c32 0xbbc11e825502ce)) (q (w 0x2f411c828d04be 0x74403181b7002a 0x5204ac23502d2 0x65431a42399826) (w 0x5405e82390212 0x2f5c12c85ed03a2 0x18c00a80950046 0x256032823502d2))) (q (q (w 0x3a220b4c1e10f91 0x5405e823f0e96 0x2f411f80ef04aa 0x81a0cac255002a) (w 0x17c47aa416982d2 0xbb40848279032a 0x6dc00a80bd05e2 0x5320cac0950432)) (q (w 0x84c030816302d2 0x9e403280150246 0x18c00a82f105da 0x2560ca80950432) (w 0x53600a80bd03e9 0xbc20b1c4ad0909 0x5a603280150402 0x38c20cac3cd0735)))))))) (q (q (q (q (q (q (w 0x5a410082030412 0x218a0fac01500ca 0x23ca103c8650c92 0x287c27e4235836e) (w 0x1f2a11cc3cd00ea 0x140c186823d9202 0x8fe1a48d6f071e 0x13f459883a1083d)) (q (w 0x96619d859684ab 0x2a743be8a3909fe 0x40411f830f04aa 0x1a9c4e586f50472) (w 0x80410488a70d42 0x534031806503a2 0x81c00a81690406 0xf9c385410183ea))) (q (q (w 0x7443dc8c05114e 0x1af43e08637118a 0xc5c57f8319066a 0x18c05e8aa5060a) (w 0x12ec2568999012a 0x40425f801511f2 0x536080878b0f7e 0x27ec0b4c6bd0c69)) (q (w 0x4242cb81d10ade 0x23d41e689e5080e 0x40400a8063017a 0x27920fac14d0f7e) (w 0x279419d89d91d72 0x26640a681f50f7e 0x53603280150202 0x14ea0fac4d711e5)))) (q (q (q (w 0x4fc28181c10e86 0x5405e8ad28403 0x2f0400a8999040f 0x8e600a8bc11526) (w 0x130c2f88a4302d1 0x7441068135177e 0x8e42b88015017a 0x5a6080806300ca)) (q (w 0x198c7488b9d12d9 0xf9c35e82f10212 0x130c2f88023013e 0x176c5df8a1b0916) (w 0x266404a8063017a 0x1940a68387002a 0x15c40b481350202 0x40204fc1010472))) (q (q (w 0x974176416993be 0x83608080150c7a 0x40406782230f8d 0x1fc2111c7c3029a) (w 0x88c479880f0402 0x83424584ad0c6e 0x18c0db8015017a 0x4042b8854f012a)) (q (w 0x27c3e5816900ca 0x1a844e58c1a82d3 0x153c0a68063037a 0x82a100c16903a2) (w 0x286c27b89fb0bc6 0xd2461f420d895a 0x834100880f1016 0x74438e88f3026a))))) (q (q (q (q (w 0x153c2b8856f02d2 0x40404a8063036e 0x27c032814d070e 0x1a9c48c89a6829b) (w 0xbb408481d1037a 0x12b42f38ceb05de 0x18fc5f8863b0e4a 0x7d4032899900c6)) (q (w 0x540db80950202 0x1af204fc14d013e 0x42405e8663011e 0x824178408f802a) (w 0x4fc0474101802a 0x27c0b5810100c6 0x11e43e5408f80ca 0x1c405d82b2813f))) (q (q (w 0x1ffc3ce81e11192 0x18c0db8015017a 0xac2038c08f012a 0x195c4064101965a) (w 0x894073414d9022 0x74403187bb01cf 0x318c04a81010f96 0x31204ac1b7011e)) (q (w 0x3c3c108861d1776 0x31600a82e902ce 0x40606089070359 0x1f843cc81e101cd) (w 0x23c03182250202 0x48c17682790212 0x5404a82f10242 0x3bc2f587cb0f76)))) (q (q (q (w 0x18e3e38065002a 0x48c5de8e6309f1 0x3ac0858070812b 0x1c600a80bd0f3a) (w 0x48417880c505dd 0x2540db80710fa2 0x5405e808f0322 0x2b40d6406380c6)) (q (w 0xf3c62d8e4480e3 0x23c0318c64818b 0x2932031c08f127a 0x28140938a8f052a) (w 0x540188e8111b2 0xc67a685a10a12 0x18c01886131685 0x1e5c65287be8063))) (q (q (w 0x2ef404a8b6d0742 0x1f0401887c9127a 0x5405e87b9017e 0x1af40f08e9c8063) (w 0x1ee405f87970f92 0x540918109017a 0xa9a018c03100c2 0x84a047c2c30442)) (q (w 0x2f0428440958062 0x8c3e481970aca 0x6dc3e680bf0ca2 0x5403181330062) (w 0x53c39d40e7812a 0x74408484f1027e 0x15b431f82ed0ec2 0x39c14c8199026a)))))) (q (q (q (q (w 0x18c00a80bd0062 0x4d4101852881df 0x39c031801501de 0x14a2073c0310426) (w 0x39c04a8c650412 0x19403180150062 0xfbc0358b7a8063 0x2e6434080cf015a)) (q (w 0x2f40cd8d0a80c7 0x1ae00a80310f6e 0x54018806d0f6d 0x81c64d8c6480db) (w 0x5401887b705da 0x5417689c500da 0x5b4036806a812b 0x2554294859d0b36))) (q (q (w 0xbc427982ed017a 0x31940328095002a 0x1ac0fe8c6480d7 0x1ae00a80310f6e) (w 0x32ec5eb85750bc1 0x1edc05e86110c76 0x5403589990062 0x26646c887d91a12)) (q (w 0x5401887b700d6 0x54527806a80db 0xc478e87b6812b 0x17a2073c01500d6) (w 0x1f0c08483ef0e22 0x1ac2f587cb05de 0x1f0401186bd002a 0x1ac17785ed0242)))) (q (q (q (w 0x18f42458015017a 0x42403187c081df 0x6442f587cb05de 0x1ac4cc805d017a) (w 0x17b4011814d002a 0x266407385df01de 0x17604a801500d6 0x1ac2ef8a1b00c9)) (q (w 0x1ac6c8813500ba 0x17601887b7002a 0x3c40348379008d 0x6d446385490c7e) (w 0x7bc0c5856d0396 0x1edc036805d1222 0x84c023c0150062 0x19403082f080bb))) (q (w 0x5401887b703fa 0x56023893d00ba 0x298c5128783159d 0x37da018c015110e) (w 0xb8414282870aba 0x11e3728b81002a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(10,129),(11,963884132261617799),(13,76171182131347187381174413),(14,11807051216539154317344),(15,1116993321895460961),(16,1121520016166486049),(17,139102583791803),(19,576496490189815840),(24,37783175028475312430604314),(26,14362877975),(27,56221839838157080735432850),(30,119860794843279),(33,8634058125027579355278),(34,792727003308638254),(35,4237642536536581450522740695042061408007585844),(38,91282533294900593599840303),(39,1085463728873414795),(51,1062186709440144929813533253649),(56,15099944983),(57,9187491973536373014685),(58,9150634522982065963168),(59,824255498362609710),(61,19194404896),(66,28110587807869520008265734),(68,9187564039927443488925),(70,990912325082046604),(71,11585073224685896048666),(72,12550594707),(75,9003105606939358675099),(78,1139543211977171104),(79,70730462468694406227099762),(83,11437373171306787553299),(88,3173083187703512645638),(90,8117553795113699328138),(91,1657386792527863881),(92,12618090910408166268998),(94,1581239),(95,1843415),(98,8301967184405774606478),(104,1414190210337841178),(105,136352328237113),(106,27202970889757340920266758),(109,1094477525533565062),(114,1080977166776893472),(116,119859250946183),(118,139104530112669),(125,66498447125093785481150608),(127,66801232157986431163744398),(129,19193397274),(130,19193397270),(131,19193348118),(137,576514084792033297),(139,8634008573885799587975),(141,436884901942657053),(150,222104838832168),(157,1918673077040152985610),(163,100616656707630),(168,29058400282),(172,1139547609419604160),(175,196819158507561),(176,93469830922286),(177,1139534415481421978),(183,932347939418136715),(187,599233709217928449526957006898),(191,4722848418062922276934),(194,6368939076971017257972522568499240),(198,1085496717980688557),(202,1085491219147604110),(203,76473450479738993033724076),(213,1080969475833340048),(215,86440225478505466605862922),(217,2596457950850820285408002993258528),(221,11142342363015744405542),(234,15101255872),(243,960738189273935717818408632337),(246,33851841631294956146851856),(248,63144820487807105766540395606845128760),(258,12618090910408099094550),(261,5132048863433349210006662137102540),(263,5132063721132262641663872142262416),(266,1053947873639292992),(267,517290344743233387603466977292448157933625),(269,11585118260682304167978),(276,139104395993293),(278,34456378341592113233592338),(282,1053945129088679983),(285,133603213394067),(286,933974),(289,1540350375411466295),(291,91282754872004460325232678),(297,126034796609696959604080660),(300,1085497267132694729),(305,7302553858654636785393327671762984),(324,4427475312559356477480),(325,4427506839406015512616),(329,936862535235526801),(340,777502515926371432365142917146),(343,614088989948012807706455433376),(348,842273747042099354),(354,1544785255830536218),(356,1139534415279685789),(361,29058400278),(362,37478951172067865624117276),(370,1441187618913386528),(378,1139534415279947809),(381,216059672625224),(387,38690238431659348105814095),(388,576496490458316832),(400,117111814414470),(408,986402131404865678),(411,1139543211977146528),(412,576519580135383087),(418,100614307520609),(423,576496489585704977),(424,12175256457150223441930),(427,79172421034033),(428,1139539913509396685),(433,995415378242396298),(436,792349332072929274772731658272),(437,32039854998553744164143110),(443,8707921672962785812686),(446,111611974123661),(447,1747449987975569480),(448,1058470171273437386),(449,132504104665134),(450,1932094823784398922),(452,563012080190840849),(453,183623811194954),(454,183623811194950),(455,183623744045126),(460,9335065932723656450247),(466,1837530776011939919),(468,106114953076896),(469,10552519497145680920598),(472,62481180045574414184449226366842839073),(476,2596457950850820235854112367050769),(478,29017319088589939268976656),(480,9187564045424532250829),(481,9335169526509665362120),(482,9298217465177468952718),(484,7505115550092362133623752429551632),(485,842273197689004205),(489,1134992874514546720),(490,123709286916241),(491,8892384591956231446653),(496,109412398879118454434783311),(497,132503232192558),(508,2454453841690544221455374980022290),(509,846853145309220564801958363154),(515,1085495068646301872),(516,563003285842821152),(526,599233709255209296722970951818),(529,1085495068377948360),(530,12323438472114914058314),(532,8634058128871171686479),(538,1540279456911474758),(539,1540279456911474710),(540,12618117935304398200854),(541,1540278906820018198),(542,9187347846251589001358),(543,1630361895557537869),(544,72846414689911934054695119),(545,9298217479472999424154),(555,76473708765688922161750188),(556,409872651033993248),(559,7261716727096987752094959770746959),(560,1121520013012082833),(562,20771641892937597656682705808196436000),(568,1558296054712647754),(569,1010197762295328988562492948512),(570,1558296054712582170),(571,576510785048805395),(573,792729753027223687),(575,93469629595694),(588,1089973926376087722),(590,1837521980522823709),(592,14315218390085811142728),(593,9298240006267967332527),(594,32946770778245046251094044),(597,1121528813467689120),(601,106390084357094681826557981),(602,139104395944141),(603,9298240006267967611082),(610,1053944575104409658),(611,139103053611165),(612,1139534413333717165),(613,183632065650767),(614,563013731606028348),(615,12987052816778052313120),(616,563003283695091741),(617,856757874586225719177231654945),(618,8043708263226201866272),(620,183624280957002),(621,3247018808627060539418),(622,70374046040086),(625,544759810697080185555228483626),(627,544988887400505424),(628,12987084341976316444704),(629,12987084341976316379168),(630,132504104468526),(645,117661636976779),(649,1085484072322023622),(657,1540279456911450134),(658,299610809242050439560963653672),(659,15053083657681976754216),(660,139104396075184),(661,1121528812326477993),(664,8670987648569691291822),(665,1360210245721743393),(666,1139531115805499549),(685,13577366650333038387277),(687,33853944816841031007174696),(688,7464233779847732975256647779352648),(691,1914093070799691818),(692,9335174030111171772494),(697,8892393606853006991505),(701,623994324019996184319509495980),(706,36574175444400737622622240),(712,8892398124745010569386),(714,37480722275687667310362664),(719,886396503815591451386064765000),(721,1117024661265186913),(723,37783175050993310567456800),(729,8966135548799899549850),(730,931005871798868140995419996256),(732,86440373052458056282275846),(734,623995230898868868974619549850),(735,391858252860022816),(744,2434178864865358158090130040651828),(745,37481017459623294560436276),(746,921139219441970303187357696050),(750,576522881690370096),(754,1139547061408858292),(767,157236001456147),(768,8295822478326691569783517565222944),(773,9150593984536695742522),(774,9150512907648506642489),(775,9187564032779678744752),(778,12618554794363857715222),(779,1049438780548047018),(780,1932092074401251350),(781,1292581477406097430),(785,9335142492817743012045),(787,7627097172625338603273428251639856),(788,138546317598781),(796,79169199677487),(802,1012673642373899722721193164832),(803,3473536),(807,563009333223759931),(810,9335043359741414219832),(812,6490985163970653630572395663581216),(813,37783396411922745173442592),(814,213856219643910),(815,963884133267914886),(816,216055242899462),(818,213308745809960),(819,34456636623030742931537938),(820,222652312666118),(821,224851335921670),(822,224853617901608),(823,3449143),(824,3481969),(825,174244678546567523776772602010906661290016),(826,3547451),(827,1135009371148263485),(828,1053942376081154102),(830,932341891634348167),(831,3383583),(835,213310893555784),(836,8590196758),(837,1085497267669303441),(838,216057524879400),(839,3539072),(840,990912328437547147),(841,179773641162792),(842,824254950284402785),(844,3186987),(845,576514084792041504),(846,1504334222776197137),(847,3350827),(850,70372435550250),(853,921139219441970303187357958226),(854,3186995),(857,3350835),(858,4722875425365424463904),(859,3383607),(860,576524531696025650),(861,2548015),(862,14362787863),(864,3547447),(865,1053965465825337440),(866,3383611),(867,3416379),(868,544759813427198308464242081834),(870,14020088512500852293692),(871,37478951172067315868303388),(872,136355885244595),(876,3547457),(877,576491542320398358),(878,4722884455656839667791),(879,1085496715766096047),(880,1058466323049865370),(881,222656742391880),(882,224306009833544),(883,3285347),(884,25995004526041467670028294),(887,3383631),(889,3481935),(890,3514703),(892,72845455409661261185933454),(893,3285329),(894,8670956121173276352647),(895,3318099),(897,12987070831177367224352),(898,3449175),(900,3514711),(902,3383643),(903,106115422871725),(904,119859250954267),(906,3514715),(908,37480131907821365445066780),(912,37783211944481459865616416),(913,2398342472750273396758),(915,576519582752784426),(917,96718677800186443045756969),(920,563013732679901244),(921,3449191),(922,3481959),(923,1139542662824951925),(926,544988887400448032),(928,12323479003411914555471),(930,12987016787981905428497),(934,200662080110598),(936,33853944816845430664527921),(938,1288077325875019802),(940,123155772473377),(941,1585329197751664657),(943,1504264404458922058),(945,1139547061341520077),(947,2596430713750923623050349996458016),(950,563003285842886688),(951,576509136654090295),(953,316950131222090942202740670496),(954,792352656434416219274722344992),(955,1824024375511933004),(957,12987084341976047943712),(958,123709890977992),(959,576510785384693830),(960,4722848418063392047183),(962,563016481593065532),(963,76171477306278364961136840),(964,576496490458251296),(967,3440768),(968,76171477306278364961145032),(969,4722884446860478177359),(970,1499200),(973,11806425149669892284448),(978,503678055741790088286143465109240276279323),(1002,105563586428961),(1012,12618500788002036047954),(1015,9150639005139001606187),(1033,8892344070006086434985),(1037,8892344074404670046384),(1042,76473450434699150415782092),(1081,113813011112078),(1083,1117015860474355808),(1086,708176663915671775896394014742),(1087,3449209),(1088,1008908577555570715),(1089,1693419988130340952),(1090,38689205292379183065022486),(1091,3383424),(1092,576527280542253112),(1093,576514084792107040),(1094,576514084523606048),(1095,576523981403242534),(1096,66528239034456),(1097,1053957225595887754),(1098,1013430325634900122),(1099,626470808745795557089044979883),(1100,9298244509318241452204),(1102,116562259992721),(1103,3547423),(1104,1504255607157899281),(1105,1058448728514674830),(1107,1360117327257264170),(1108,14020088509751603503133),(1109,3506304),(1110,96768164479022),(1111,8855301932278463569979),(1113,819751350858530950),(1115,15033663521),(1117,932341341542989970),(1118,1020099166546597742856454406176),(1119,1094477525801844870),(1120,11437526296992653131814),(1121,11806492703664504242205),(1126,220455571390504),(1128,136904298930380),(1129,1139543212648317130),(1130,842269349062525062),(1131,842273747377537158),(1132,1085491219751624864),(1133,3514721),(1134,1139531664017686696),(1136,1139540460647653546),(1137,2951834876849242365994),(1138,102814874558598),(1139,27808651491857247890653213),(1143,1842129481448554525),(1144,3099395317540793450536),(1146,1139543211977072800),(1147,1013431426891784399),(1148,139103322218696),(1149,1139531116141191322),(1150,3481903),(1151,123709286916303),(1153,7018293144695921571928420030791706),(1154,106390194929469433955590176),(1155,3209985700644520198170),(1157,70372435558447),(1158,3547439),(1159,36574249208860685067837495),(1160,106114617548960),(1161,139103053766856),(1162,9150593984536427307062),(1163,3416445),(1164,3514655),(1165,9150593972441799458873),(1166,8634040110627459268779),(1168,1139543212648308912),(1169,9335137998013403193519),(1170,132504104665263),(1171,102816619585650),(1172,842273747645841542),(1173,3416411),(1175,508960090113040416),(1176,86444911419893792807239712),(1177,981897980947316763),(1178,73148867591322213893497014),(1181,157234122457117),(1183,8080642292017880490119),(1184,1013423729370775712),(1185,28789964826),(1187,1612355194635993126),(1188,1008926173768187931),(1189,74962256262181963698995232),(1190,1117025214578163880),(1191,8670789466544439402664),(1192,106390195037559124419862560),(1193,4722803380417380745242),(1196,1089973926376145066),(1197,3449203),(1198,8634058125027579117706),(1200,132505983885488),(1201,76171477306278362813399208),(1202,76171477306278363417411756),(1203,8634062630277010899082),(1204,102816619380883),(1205,15975456864322124636192),(1206,981884780365078567),(1207,576527279736946744),(1208,102816753819802),(1209,98967926169768),(1210,101716906614956),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,70730241089747271422206090),(1217,7600923335263932358715),(1218,9150639008432972570679),(1219,856730678146176996341057290266),(1220,1761334),(1221,1139531116678127770),(1223,13651153631026661179442),(1224,8590196762),(1225,1630433370859987042),(1226,1837521980254511180),(1228,139104932995265),(1230,132505379938511),(1231,1657391190910009392),(1232,129207784136843),(1233,72846488503903778604712080),(1234,1085481323139833991),(1235,1288149352678916128),(1236,1139543212648317098),(1237,1139540462795317403),(1239,16980344949),(1240,7464550728467797449360258563317808),(1241,9335137998015014068379),(1242,1499222),(1243,2040035),(1244,1859767),(1245,1139531116342493384),(1246,986406529451647123),(1247,1117027414004408500),(1248,990912328639144083),(1249,3481963),(1250,139102986379445),(1251,11585073225236054728730),(1253,3416427),(1254,544988887132012576),(1255,1103514963975757970),(1257,1085481323139809415),(1258,1103514961828012178),(1261,562985691509047338),(1262,1080987069696835665),(1264,9298276038911934242894),(1265,1013430327178813600),(1266,1085491220020134095),(1267,911200341589567195945001427024),(1269,14020088508102268911676),(1270,1094495120404332698),(1271,111228296568403003400085584),(1272,7084252354570109820987),(1273,9150598488137800417440),(1274,968388282987135177),(1276,1117025214578426056),(1277,123709622509772),(1280,940906974040123966614305194044),(1281,1085491219147604166),(1283,1117016417008984224),(1285,1094477526070542490),(1286,123709823721632),(1287,1139543212648243404),(1288,626470506329972302883050610859),(1289,71031291808897980798419078),(1291,8892344074404871397580),(1292,113259563843727),(1293,139104597319899),(1294,106114953125934),(1295,9298244509318241820880),(1296,1013430876196315281),(1297,563016481593032760),(1298,576511335945879578),(1299,4722848418613416312911),(1300,563003285842837578),(1301,1859799),(1302,27506161805062804009533446),(1303,8634067138824709456076),(1305,11806479192865420607517),(1306,4464584989983174459436),(1307,1139543212648169641),(1310,626472622208528154501192302766),(1312,1288061931168702486),(1313,10470162465),(1315,576509136654090262),(1316,284754017687192385712879280150),(1317,1139539913509298381),(1319,136902151184556),(1320,13577312604388730871887),(1321,576509136654163990),(1322,563016481593196636),(1323,3408000),(1325,13651108587332195508274),(1326,932341891634372743),(1327,9298212975317508284491),(1328,76171182131347190535807180),(1329,576493741612089370),(1330,4722884429266077171738),(1331,114363102478471),(1332,139102986346675),(1334,963884683359764680),(1336,7627107077052457967525339046019156),(1337,563012083009585200),(1338,130307229155533),(1339,1612355194636222534),(1340,1117015865776078881),(1341,9335169514965464318135),(1343,11585037213481465954351),(1344,3408064),(1345,7600878283875099607066),(1346,1058469622188753101),(1347,1558296054712582203),(1348,108816532174566936275386438),(1349,27506272503543844001349638),(1350,1396163716999209010),(1352,1053947876390813729),(1356,70374851567648),(1358,1085491220087267537),(1359,98416425255046),(1360,986405980098650317),(1362,8634058125577939419334),(1363,9298244509318241714380),(1364,1842129483596038154),(1365,1842040971433844776),(1366,8590147606),(1367,1085491220019650705),(1368,123708816728209),(1369,9150449853955188408377),(1370,544971292731113504),(1372,990912328639324365),(1373,70370891874326),(1375,12987070831177165439005),(1377,1504264404458987599),(1378,12953321529),(1379,53330676514872),(1380,1080983769819512859),(1381,123158187737121),(1382,1139531116610805917),(1384,869293696008650897),(1386,139102986608851),(1388,27506272508047443628711954),(1390,63140926257732844179407098236942032968),(1391,13651153631026661310514),(1392,1558296054712647739),(1393,1058466873409667279),(1394,309517956997911143298609086504),(1395,819751900614557742),(1396,9335174027361318961352),(1397,1094480824873779354),(1399,292766415063482400),(1400,76473450479738995382894798),(1401,7383693401798483610300883088785451),(1402,13355960682703672270927),(1403,25994783138088232987738118),(1404,37480832969660159670714408),(1406,132504104468625),(1407,132506990485703),(1409,1504250109599760391),(1410,1504253408134668358),(1411,130305953980587),(1412,1378133375638200343),(1413,1085496717980950733),(1414,1630361895557636173),(1416,1058470171138973835),(1417,120409074057373),(1418,1139543212648243401),(1419,11806479192865622130720),(1420,11806461178465904492561),(1421,8929215044004330766538),(1422,8929282601297611768013),(1423,1085491220020101280),(1424,9150666030035837517881),(1425,562985691509030944),(1427,225331384385924658206475477010),(1428,1058470171944542347),(1429,66528037503032),(1431,37783396483980339681173563),(1432,1085491220020125856),(1433,111230326070590208595410992),(1434,599233709292125307270466224332),(1437,1540278906820091959),(1438,960732746783178471124440047654),(1439,4722848401019082498074),(1440,132505983983792),(1442,8634062628076712550547),(1444,986391133134340230),(1447,17531343052985563827470346),(1448,576524531696156754),(1449,15828441442208143343648),(1450,72844680538322124993282214),(1451,916148777717326217366827810866),(1452,842273747646120104),(1453,14314966168713455632424),(1454,132502963167313),(1455,986403230916870298),(1456,1139547061408899245),(1457,542264285573855104046893105174),(1458,623994928667413969166757707983),(1459,977398780843909322),(1460,1058466323519627468),(1465,1139547609688015048),(1466,9150449852302700060736),(1467,986402131270672523),(1470,9335169523761758757043),(1472,1842034374364004401),(1473,1612355193629237289),(1475,157236001693728),(1476,111834272372428192889913394),(1477,120409073868934),(1478,8855139796093801996316),(1479,63140926257734053179022696360545189960),(1480,1094495119531794579),(1481,3506368),(1482,5111783787106199760625491301236943),(1483,1085485721589465289),(1487,16107118697),(1488,1666430276136091730),(1489,13355924648406880313355),(1490,1139543211104600221),(1492,76473708765688922161709228),(1493,936862535436583047),(1494,12618090910408166268950),(1495,12987016787981905813536),(1497,896344759624742151614636867626),(1498,71032693901079515694743687),(1499,106114751733806),(1500,792357796324581029851909455904),(1502,1139547610023592096),(1507,576493741612023834),(1508,1010265462251925877840346210336),(1509,4722848400468722704410),(1510,103371201285257938969747478),(1511,114852675792886373519155245),(1513,1013430876934512797),(1514,96718677800160054364004384),(1516,37783396502006285545832488),(1517,123158188490785),(1519,1058448728716075162),(1520,114852675792881974466011165),(1521,224854087524358),(1522,11806479223652350337056),(1523,114859759342597481028821024),(1524,1747432393037717551),(1525,123709890822301),(1526,13429788193594314203180),(1527,1819489987075645487),(1529,120409073991837),(1530,129207046324394),(1532,129205167055002),(1533,932341339932188810),(1534,932356186829086859),(1535,896312544523829383),(1536,1062978719843836079),(1537,120411087610010),(1539,74961702841851407526166688),(1540,70730204160208885702017159),(1541,133603213615274),(1542,100953571006987253626560586),(1543,71032730812578761746538634),(1544,1013430876330262673),(1545,136352395329696),(1546,28723388481),(1547,932341891634348177),(1548,8597119600884155211944),(1550,9298140911124588765262),(1551,12550750355),(1552,4722911471756710117408),(1553,93468018196519),(1554,968388282986668167),(1555,1139531116342476954),(1557,74962293200712710368125126),(1558,1117025214578155693),(1560,70729023456002576525410438),(1561,1540279456911474767),(1562,8043428983966091583535),(1564,102816082509963),(1570,5132043903511762050329466895646862),(1572,11437499272096421175334),(1574,76472638732920062094139546),(1575,8929210537655118545042),(1576,9298244509316563935374),(1577,61149599567608198992587028488545640496),(1578,8302030247448095752349),(1579,70729023460508926341406892),(1582,9187491979584358441120),(1583,128107467563142),(1584,119311374540934),(1587,9298240006267967209642),(1588,529900603873298220554189340807),(1589,9150666047630171045977),(1590,76170370280882236046180384),(1591,1008906378531954727),(1592,15033565217),(1593,1540279456911474743),(1594,123158188392481),(1595,871585958027251672001020698656),(1598,1080966175620202523),(1599,133598783742041),(1600,1013430325232271517),(1602,121510599188622),(1603,17531121683048928624328710),(1605,102816149790890),(1606,6862977020473640075402),(1607,1094477525533655194),(1608,1008919579114192929),(1609,120410080764051),(1610,9298167937122211668057),(1611,1581110),(1612,8670951612624236003466),(1614,1139547061341249709),(1615,1139539913509036205),(1617,1135026963334570077),(1619,117580801586356887660675078),(1624,2454461274770835405505767825530886),(1625,128104447197230),(1627,554652147266809534891753209882),(1628,13355960682152842616874),(1629,1139544862251368620),(1632,70730204092622452745166912),(1633,1058470170803527855),(1635,1121502421430042769),(1636,15052930516600733884422),(1637,623994626140594960057253593254),(1639,139104060317896),(1640,1085496717980590253),(1641,4722659249284238802973),(1642,8633913992795529773222),(1643,11142315338119982219311),(1645,139104396075228),(1647,139104932954293),(1649,1085491220020134100),(1650,139104597450987),(1651,8043744300267545518226),(1652,12765628834750780792858),(1654,1008926176184057889),(1655,13355929156955920621615),(1656,97318255845422),(1657,1058466322915647630),(1658,990912328974688403),(1660,1058466873409659027),(1661,1135035757280256099),(1662,136354474958935),(1663,76171182131347190535807123),(1664,113809051148334),(1665,136354475982937),(1666,73450914353572713774268550),(1667,106115221545133),(1670,1139531116342124698),(1673,8634058125027780444298),(1674,9298280541963685331113),(1675,1013430323420307610),(1676,8302025744398761451680),(1677,1013428127618662560),(1678,1139543211641471157),(1680,12886081569),(1681,157235464634394),(1682,157236270161952),(1683,1085497266998477000),(1684,70374046384198),(1685,183624280965199),(1686,1080994218401956011),(1689,15033884705),(1690,1135030261869674529),(1691,102265051635847),(1692,1013427028039540881),(1693,120406858768467),(1695,1612351895698735142),(1696,1058466322848104590),(1697,12765664862997775466555),(1701,130305752514731),(1704,224308023345251),(1705,1135020364117237831),(1706,74962293209700666021634215),(1707,579421832738865784024302960774),(1708,96768433111086),(1710,14462490573459618586630),(1715,1414163272303001629),(1716,1117021358032502889),(1717,1058463574068936843),(1719,13355924648408021327914),(1720,8892344067806324850833),(1722,9298240005718076661856),(1727,14020088509750865256508),(1731,842273747176341672),(1732,9298249016208954138736),(1733,896330855206393169521058250794),(1734,18438258805648117498970122),(1735,9150404784419448447030),(1738,8302012231950074986657),(1743,1085463728873414798),(1746,279803768429039432424491483185),(1748,916151800548492188690219401266),(1752,120410617364555),(1753,8080516174183870578843),(1755,11437499272096421175318),(1756,15033958433),(1757,1085481321395208337),(1758,1761394),(1760,132503030833198),(1761,927841584031326247),(1762,119857236893723),(1764,8265123242997524987979),(1767,1630433370859986986),(1769,824256598410469415),(1770,1396163716999208998),(1771,106114684551225),(1773,1819518574713471015),(1774,4722884447410435317786),(1777,1085463728604979342),(1778,106114617442449),(1780,70374851346461),(1781,1824026575072108616),(1783,1837537373954220104),(1784,1058470171944280203),(1785,11544100917),(1786,309521279994284988099239247912),(1788,102816619405459),(1792,932345739992227975),(1793,9664471073),(1794,1058466322915647623),(1795,1085487920612253835),(1796,213858971246598),(1797,8892389113150192607367),(1798,1013428674152865937),(1799,544755279328478220417351524496),(1800,1013430327044595917),(1801,213858702778378),(1802,9335169515515353694236),(1803,1085473625216540847),(1806,1085468127255675049),(1807,1121528813467697312),(1809,1693419988130340920),(1811,1085491219214500000),(1812,2029376059480614297610),(1813,2176950012070290743302),(1814,34759827421229969580310534),(1815,136902151151776),(1819,1121520016233693344),(1825,1085491220019675281),(1833,139104396083376),(1835,15053101672080754696236),(1836,576523981403275306),(1837,33853944816841031007215656),(1838,33853944816850376856051752),(1839,4612194960923368480800),(1844,9150404801458388541468),(1846,9298276025712023183453),(1848,1013430326641827997),(1849,96718788228417418722279441),(1852,136351656190009),(1855,38689205310399632579715104),(1859,12618469225971206258775),(1861,9150404794861318774800),(1863,25390246441301327309316143),(1866,576510784042172438),(1868,981902378725490711),(1869,27506161791550352840015878),(1871,4722803382066446860314),(1872,119857237680263),(1874,37782510950181813489213480),(1875,76169041687463665823301664),(1876,139104396075101),(1877,4722884429816101527578),(1878,1612342548507516966),(1879,133603213615258),(1880,792338148881836467957459779616),(1882,139104060399773),(1886,856725236208822016331158773818),(1888,13208386729564038422575),(1889,931005871798696969020778168376),(1890,1085490668451921953),(1892,1842002485707882502),(1894,10552672637127211581472),(1898,8302021239699354034383),(1900,129205167022126),(1901,10469777441),(1902,8302021240799134081227),(1903,1117012566838542363),(1904,106393072833234457305251872),(1905,1013428676904624273),(1906,9298275991627162722397),(1907,13208413754458055827463),(1908,9298239962829606887517),(1909,1396182408629657622),(1911,1135012669683630113),(1914,9298240005716868702286),(1915,132504104444049),(1917,34759975017706603835293718),(1918,1135026965348057115),(1920,1121520016233603229),(1921,1058470170803527819),(1925,1103514962096447634),(1930,1499250),(1931,1288072928499548177),(1932,1121502421832769696),(1935,8855419053355559501905),(1937,1139543212648112304),(1943,123158255755297),(1944,106114617417873),(1945,12886179873),(1947,1085463728806281351),(1950,1080963973643624487),(1953,1139547061341741256),(1957,132504104607790),(1958,2039922),(1963,15827824379233628250182),(1964,12765664862997775466522),(1967,1117021358502338659),(1968,132503030800430),(1970,307042983687456023622700843014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546415 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264202ecbdf0f6d 0x14ac3db4061802a 0x4244888aca80c7 0x1a600a88aa80cb) (w 0x202a035c0150bb9 0x35a442f406d8712 0xfbc2e18b50812b 0xb0415340e7802a)) (q (w 0x3242ff40ef819e 0x40653b881081e3 0x612085cad90715 0x49e0ad822504f6) (w 0x1f2a0a6c4010f95 0x54173414f917e 0x5a600a82e082cf 0x102a0b5c5a10481))) (q (q (w 0x543bd416d8b42 0x66600a84e88323 0x18120cdc0150c11 0x5430341ad802a) (w 0x72e1ff87ca836b 0x1f2a0fac4050f95 0x16dc3e542018b76 0x81e00a858a8407)) (q (w 0x18b2106c0150b0d 0x543194211802a 0x88e00a85888427 0x13aa11cc0150c5d) (w 0x54318423f802a 0x9562d085f68483 0x163212fc01505c5 0x543444273802a)))) (q (q (q (w 0xa464f687ca851b 0x1422161c5a1139d 0x16844df42e18b42 0xb9e00a888a85c7) (w 0x2212174c0150db5 0x543b7430f802a 0xcd600a8d288633 0x222219fc015110d)) (q (w 0x543474379802a 0xf7600a878e8713 0x191a1ffc01514ad 0x545134401802a) (w 0x102e00a8a70880b 0x2e3a20fc0151575 0x168459a442b802a 0x10ce2d08b1a8863))) (q (q (w 0x2c7223ccb910f95 0x543c944bd8b42 0x135e2d08b64897f 0x1f2a274c0151119) (w 0x544474097812e 0x8ee11d87ca89d7 0x334a278c01516a1 0x5434d44f3802a)) (q (w 0x13e62d08b6089eb 0x1792284c5a11b11 0x16845d445118b42 0x147600a8a628a2b) (w 0x1e22295c0150efd 0x5472c452f802a 0x152600a8e7e8a83 0x2b722a5c0151215))))) (q (q (q (q (w 0x5426e455d802a 0x158e00a8e9e89bb 0x39ca2b5c015178d 0x54770456d802a) (w 0x15d600a8ec28ae3 0x1dca2c0c0151d55 0x16f43e54587802a 0x162e00a8c768b13)) (q (w 0x25ba2c6c5a11b51 0x545f04599802a 0x168e00a85a28b63 0x3a522dbc5a11479) (w 0x5400f45bb802a 0x36e06d87ca803f 0x3ac22dec0150d49 0x323c3e545d7802a))) (q (q (w 0x176e00a8a248bb3 0x24122eec5a113c1 0x544b545e1802a 0x179600a8ddc8bc7) (w 0x10722f3ca0b0f95 0x1684105441d8b42 0x17a62d089588417 0x132013c015004d)) (q (w 0x16844ea404d802a 0x17c600a88c28bd7 0x1d9a2f9c01514c9 0x540f345f7802a) (w 0x17ee00a8a5283cf 0x37a2183c015060d 0x5439345ff802a 0x181e00a87748c0b)))) (q (q (q (w 0x1e02304c5a1112d 0x544a84611802a 0x187600a8b628c27 0x2ab230fc5a11269) (w 0x54523462d802a 0x18c62d08b568c5f 0x1ae2311c5a10c45 0x16cc3e54633802a)) (q (w 0x18d600a8bce8b67 0x313a24cc5a10931 0x544a946478b42 0x10a600a84288c93) (w 0x1f2a325c0151505 0x54184464d95d6 0x194600a8bca8613 0x2a62154c5a10551))) (q (q (w 0x545e44653802a 0x198e63f87ca8caf 0x279a33dc01518a5 0x3b43e54685802a) (w 0xd3e00a834e81db 0x1f2a344ceaf0f95 0x5459f468f9816 0x1a8600a86b48d37)) (q (w 0x44a351c0150db9 0x16841074113802a 0x6ce00a81b2841f 0x5de2d0801502ed) (w 0x1f2a0f8c01503e1 0x168478546a59a0a 0x11ce00a84728d4f 0x180223bc01508ed)))))) (q (q (q (q (q (w 0x543224601802a 0x19ce00a86728c8b 0x30821dcc0150771 0x540bf46a9802a) (w 0xec600a83b082ff 0x138a19cc0150671 0x168422b4015802a 0x138e74587a088af)) (q (w 0x20722d0c8af1021 0x235415a46b59b16 0xcfc3c1423b8476 0x1b6e2e181b48d73) (w 0x9a36ec3a1047d 0x159c20047079cf2 0x2142385c8310acf 0x8e2389c849089e))) (q (q (w 0x146469f47178582 0x203c76087f08e3b 0x1c9e1db8da48e4b 0x2044406892f100d) (w 0x1d0e11282e88e77 0x10ca328c2250ca1 0x8e23a3c4810836 0x12962e186cd094a)) (q (w 0x2eb43a4c70507b9 0x1d3e06681028e97 0xb9c193837f0cba 0x1d2c05280ab139a) (w 0x6423aec0691232 0x47c70647618e3e 0x48468c8bd28ecb 0x13041e38d1a8ecf)))) (q (q (q (w 0xf1e090876717d6 0x8e23b3cc5509f5 0x3c023b4c6d5122e 0x832039c12100e6) (w 0xcfc36943a5874a 0x1dce39a84008edf 0x1dc439f82630ba9 0x9ec13f88cd0cda)) (q (w 0xda648d836884c7 0x13d4338848b0d09 0x194c3fc45d58802 0x3b1239fc7f10ce3) (w 0x113c59547758212 0x1f4c48787e48ef7 0x29243e1477f8fb6 0x2ef4223877f0f76))) (q (q (w 0x290c08483db1dc6 0x22dc05e87b900e2 0x23e479980230f82 0x2fc45b84ad0916) (w 0xb842a6477f916e 0x17cc1a087c702e6 0x8940678a8714fe 0x19d438a85330f76)) (q (w 0x1f0c1c48069121a 0x1edc3dc84b90916 0x130c6dc80bd1e5e 0xb145d6477f8efe) (w 0x76c0df42c587de 0x4e670986650272 0x1b04112813f04dd 0x4fc62441db8712))))) (q (q (q (q (w 0x5d40bd8139049a 0x76c07e85810be6 0x5ee1c4890d0d82 0x13c20edc61b0209) (w 0x143a126c3eb0832 0x5aa197c32f0616 0xacc07b82570116 0x3de24585708117)) (q (w 0x97a1f5ce6d10b5 0x1dbc0b4461b8502 0x19dc4f8882882d3 0x1ae635c89ea8f03) (w 0x6d23c4c5510acd 0xe84106478b8a42 0xa0422785848f1b 0x1e4e39384f48f1f))) (q (q (w 0x1a207fc0ff09ed 0x45441146198c32 0x1eb664a88708f33 0x19de3c086771009) (w 0x321a3c0c87d104d 0x1eaa3d7c5390342 0x3fa3d8c79f0672 0xcc207fc3fd11fe)) (q (w 0x78466b47cb86ba 0x21543d4880d10ae 0xe2427a890d0ff6 0x1f661dd8f3c83c3) (w 0x20ba3f1c0cd12f9 0x42c1c647eb981a 0x59c0e885288217 0x2c5467141678502)))) (q (q (q (w 0x2dca3f6c2ff095a 0xafc6b344b18962 0x37c45a48a128fef 0x18dc27b48058296) (w 0x7ac08880268c6f 0xc141f384449013 0x140241ac50f0b5e 0xe047024843895e)) (q (w 0x8fa1c0ca6106b6 0x1bbc3b0484f8746 0xff44dd46ef8716 0x29a40b547618606) (w 0x21861ad829090b3 0x1f0a433c3d11849 0x4bc4a7486d819e 0x7de0fb87b690df))) (q (q (w 0x1e4a43acea70ff5 0xb54249879385ba 0x174a43cc1e503d2 0x1962246c48f091a) (w 0xe22247c33f0da6 0x34c35045d38bc6 0xb4709465985ae 0xac4408487b80c2)) (q (w 0x8640e08173053a 0x1ffc79e8b2104d2 0x23f41ee866f0cb2 0xa7616b848f0802) (w 0x6b2247c0ad0519 0x147e28f850f0652 0x14aa32ccaf119b5 0x21f6228844b145a))))))) (q (q (q (q (q (q (w 0xdfa442c6a9106d 0x24641d3874f1c26 0x221e03484e905ce 0x13841bf832902fd) (w 0x44c23688a082ff 0x232194c0690dea 0x2ec5fc408d8972 0x1bd45c944e18eaa)) (q (w 0x36c3db438d871a 0x376c0a1866881b7 0x22260568a8d04de 0x42a445c50310bd) (w 0x42e1d080690dea 0x2502446c34f0f6d 0x2bcc6b7488f860a 0x92c24648978692))) (q (q (w 0x1c7c0cd81990e06 0x1a0c33f832710fe 0x1d5426d830f120e 0x22470f4199815a) (w 0x19e08c80668113 0x26c208cc5ef14f5 0xa840de419b8afa 0x1b64486810305ca)) (q (w 0x6f65c983891232 0x1c216850b0c8d 0x92e4da8f1506ba 0x91a172c0c10ad5) (w 0x19dc297424780a2 0x2ca4618430f9e66 0xc0b78a2b0662 0x197c02c824b06ba)))) (q (q (q (w 0x1661ae800300b2 0x12363f9888d0f39 0x1ffc3fd87450f39 0x1f742d8880c89b7) (w 0x31c22d8cd7510ba 0x301a32fc7cb00a2 0x3d45e980730842 0xd742578d210906)) (q (w 0x4243e5803300a2 0x1f2c0288a430cbe 0x3d62578a428067 0x3d42418ed509f9) (w 0xd7408480330cbe 0x1232019c7cb00a2 0x1f041468035015a 0xcc02880590496))) (q (q (w 0x1df447b89f50f96 0x78201ac35d0d22 0x144c1cb83a1056a 0x2ca41fe803b00a2) (w 0xa44243848b05c2 0x1f2c019803506ba 0x108612580590f6e 0x91c2d887d90f61)) (q (w 0x14426d82b503c2 0xd401987cb0076 0xe24486806911b6 0xb84594833f0f06) (w 0xd7414880590f6e 0x7444b040518496 0xad41c4890d009a 0xc5c5bb830300a2))))) (q (q (q (q (w 0xb845948421189a 0x1edc12584870916 0xa443e5803b00b2 0xd7424483fd06ba) (w 0x1af467e81da8077 0x1f0401a80331e9a 0xec00386470496 0x1e1ae848907ce)) (q (w 0xfc1ae8bf51ad5 0x182019c0070072 0xd7470381950eb2 0x1c01c80dd0176) (w 0x36f435e841e806b 0x146c66484ea8073 0x2044392813f0cd6 0x2ec030403b8ca2))) (q (q (w 0x1c6de850a807f 0x1f04056862c80a3 0x92c05d87b903b7 0x23c09c41e1800e) (w 0x13440787df03ae 0x18b405180a90076 0x19d439981e1085a 0x1441c483dd121a)) (q (w 0xcc01a87b90f92 0x1edc125802b070e 0x38c06e80bb00b2 0x2b420f4007800e) (w 0x1c67c80088057 0xd60a684848067 0xee1a487af1add 0x34fa026c3291e2d)))) (q (q (q (w 0x189c3e740518ee6 0x1d5c0b487cd0a32 0x1da02cc33f0ef2 0x16602c81d103be) (w 0x9c16882870cc9 0xcfc3698be50a5e 0x23e0298de280ef 0x16c00189b9181d)) (q (w 0x130c3bf89a681c7 0x4e61c4889f11ba 0x18f469084c3134d 0x2f409c827704ba) (w 0x3e209cc389113e 0x96c69089a70982 0x1a7440340f9817a 0x2f426a8ecd13b6))) (q (q (w 0x1a437a8389113e 0x34841ee895b0792 0x6c07c82770432 0x2f409a81390af6) (w 0x17bc17080e900a6 0x62c0b985f50f82 0xe2444f80031932 0x38c00c814b00b6)) (q (w 0x13541ab80268037 0xdc13c8d210f92 0x14c05e801b0262 0x1400c814b00b6) (w 0x1b4c00e401b81c6 0x8644ed401d867e 0x7413c87bb04ee 0x227c05e84d51d9a)))))) (q (q (q (q (q (w 0x1964690801d8712 0xb8464c81730036 0x14c0a58003017a 0x3c5400c80e300b6) (w 0x1eec4ed87ce8033 0x1efc26586468037 0xe2444f81030176 0x1469080690dea)) (q (w 0x201c49d87d681c7 0x38c3e040e989b2 0x16c78a85f50032 0xda00cc0bd00a6) (w 0x388a01bc1cd12ea 0x16441388290b86 0xcfc3bc80598f92 0xa3c12e8a1b1e2a))) (q (q (w 0xc646803704f2 0x38e0a580bd000a 0xcfc3bc80bd00b1 0x286c00d87bc80b3) (w 0x9dc78a82190d4e 0x228c0e7817301c6 0x52c00c80bd000a 0x940378a068037)) (q (w 0x1be2bd82fd063e 0x2ed43ca8d39061d 0xdc0d581d100de 0x2f40028003191a) (w 0x17d44dc85ef039a 0x6c0a580191146 0xfbc57087ba80df 0x1a43ab87151666)))) (q (q (q (w 0x18ec245854f067e 0x1a9c3e0806f11ba 0x9dc2f785f51e2a 0x323401b813103a2) (w 0x6c0e680050006 0x6e0a580191146 0x27143bf80270f79 0xa3c78a805904f2)) (q (w 0x74405e801b04f2 0xc6468037039a 0x140a580191146 0xf342c983768037) (w 0xcf4199802480b3 0x72012c4ff13e6 0x9408481cf02e6 0x17d40e682e100b2))) (q (q (w 0x6c4518f150bde 0x31a200ec14b0032 0x150c4fc40298052 0x74037c19513a6) (w 0x17bc0e682e100b2 0x52c0e7801b1e2a 0x16403786590032 0x17bc17081cd039e)) (q (w 0x52c00c801b1e2a 0x150c12c89f8803b 0xa202cc4f70e8e 0x4c40e7805907b2) (w 0x382c2fa85ef011e 0xc6468037003a 0x52c00c88a3000a 0x92014c01b1e2a))))) (q (q (q (q (w 0xa454e84af024a 0x23c2f785f5003a 0x52c00c80bd0036 0x1eec59187ce8037) (w 0x228c0e681d10f2a 0x1f0a00ec14b0032 0x15ac05d80cf1a2e 0x4243dd87cf0582)) (q (w 0x743de80bd1e66 0x228c0e78173017a 0x46200ec14b0032 0x4243bf82f5141a) (w 0xa7c3644025817a 0x107c2e08d4b0f86 0x1eec31e863f0b76 0x5cc26187950a5e))) (q (q (w 0xe2444f83aa8053 0x18f41618485006f 0x940148d37000a 0x74405080b3003a) (w 0x228c00d81cf039a 0xda02cc14b0032 0x940148059095a 0x74400d80a1003a)) (q (w 0x6445181cf039a 0x2e8a00ccf150296 0x87c129401b869a 0xaec14285cf0136) (w 0x1a5c33082fb0d1a 0xb4153401d828a 0x99420f4025854a 0x34410940298a3a)))) (q (q (q (w 0x7ec7014037858e 0x42417840598f8a 0x454414406f9b72 0x2ce24585e48137) (w 0x159a068c46f1741 0xc3419a40e38a9e 0x9e409b826881f3 0xaac0b982ed0392)) (q (w 0x46611286bf0d96 0x19aa092c48b0ca9 0xdb427a41398192 0x1a437a83a30716) (w 0x5a6236838a8297 0x221a0c5c49114a9 0x24643a78e130942 0x5540f641ab80d2))) (q (q (w 0x2ad446082bb057a 0x36437041cd8c36 0x19bc1ee40d98806 0x89456282e8839f) (w 0x2f40bd87b883af 0x1edc0fd806e82f7 0x137c6de8c7102f6 0x1bc77b87c880df)) (q (w 0x1be26f8edb18e2 0x1eec1c4890d0a65 0x1f12037c4df00de 0x82403a417b817e) (w 0x389c22d845d0846 0x1d61e688d91662 0x78645386bb04d9 0x157a037c06f02f5)))))))) (q (q (q (q (q (q (q (w 0x43c3f0417b8342 0x2fc6dc420990ae 0x26c42e406f80de 0x87e6e285808137) (w 0x1d0a123c10d0fa5 0x1eda125c58105b6 0x15c3db42539b76 0x13e02787b684b3)) (q (w 0x6d2132c1ff0f6d 0x2f9c2e841f183e2 0x1db46bf80310366 0x158c16084910812) (w 0xcfc36983ff122e 0x9a60ef85d28367 0x4b427281a30425 0x2f64371820d0446))) (q (q (w 0x832109c5cb0ab6 0x84c1db84e70c4a 0x1de4141827d035a 0xcfc2cc89170eae) (w 0x1eda109c44f07fe 0x17840d5422387ae 0xcfc38f85bb04fb 0xa3e0d5841e8507)) (q (w 0xa462748b5d0b31 0xa7e016802f0c09 0x1eda153c22504dd 0x6243db42c38e1e) (w 0x49609282e68313 0x1eda16dc4b90fb9 0x175c3db42fb89c2 0xc7e5fc87b6861f)))) (q (q (q (w 0x2a2c3358d51065d 0x30543ae8f568653 0x6060c0865c865f 0x1eda19ac29f0205) (w 0x1d2c5e6433d8c0e 0x2f40f7886e86af 0x40c01780f883df 0x2c141d38c331c5a)) (q (w 0x2ac44f87050de6 0xf7420082e709d2 0xd7618685fb0712 0x21221b6ccc30f6d) (w 0xb6409343779102 0xa9a1d5cdb7024f 0x2b0c63542a7815a 0xf2603486f506ba))) (q (q (w 0x3bea1ebc44f065d 0x182c1ae4421815a 0x1fd2211c7c1100e 0xf2a22dc0ad06ba) (w 0x2ac65341f383e6 0xfbc2a4837f014a 0x182c389878110c6 0x2963e0844d089e)) (q (w 0xf2e411832f1099 0x13a222dc45b0519 0x1b43d3445d876e 0x49c58b406d90a6) (w 0x1b1c19f86d31646 0x11be72f846d87fe 0x111c07e80b30a01 0x1c2408480b90c32))))) (q (q (q (q (w 0x240a059c3ef00d2 0x113c2c340b98eaa 0x66614081988907 0x84a246c5871001) (w 0xeb430842138a32 0x214443488630943 0x184c41b44c1906e 0x111c2cc44cb975e)) (q (w 0x137e06787ba89ab 0x20543f884cf0355 0x138603488db0bc2 0x7320bfce1302fd) (w 0x138440644e5844a 0xd2423b865c89c3 0x24643a787fd0d0e 0x1c43dc44e780d2))) (q (q (w 0x21c416089c68a03 0xcba289c8271002 0x201a28dc7c10c16 0x2f5441c451d8ca6) (w 0x206440388370fea 0x2acc51188168a67 0x3a1c1cb4543902a 0x1a0c1a083a10e0a)) (q (w 0x33c69284590c92 0xa0465b454987de 0x158e48a844f044a 0x158c21085490ff5) (w 0x6644014421819e 0x66643887ad10ba 0xa0e1418455110d 0x15260f583bb1179)))) (q (q (q (w 0x205455985851019 0x15ee056824a8ac7 0x8fa141c2830b75 0xa2211fc3a3093e) (w 0x3aa408943a38442 0x9c306891b09c6 0x161e25c8cda89c7 0x164e5918ab51005)) (q (w 0x1ee405682810e45 0x16c616086cc8b33 0x16ee0848e431a41 0x203440883ad0e79) (w 0x21a22e5c807102a 0x1fda265c6130996 0x205440087e5044a 0x139627288028b9f))) (q (q (w 0x1d42218cad50861 0x114c32b45d18936 0x174e11f84cf0dca 0x17c22ebc93b0e31) (w 0x1b4c06082bf0052 0x2a40824029867e 0x107c05d861c8be3 0xa340548ec88c0f)) (q (w 0x189e151826e8c23 0x21a231dc0ad0c0d 0x374449464984d2 0x13f427d8d170e8e) (w 0x304469040dd895e 0x3af440646518212 0x3d6232ac80b100e 0x1d3232bc8491b92)))))) (q (q (q (q (q (w 0xd1444b84770016 0x13142f083490e9e 0x2054406880f0fe2 0xcfc38f880b100e) (w 0x20b232fc0691232 0x2464052865306ba 0x19643e080690e2a 0x195c42a40a585c2)) (q (w 0x17d43e080a506ee 0xb8432c80690e2a 0x2a044e5865f0e7e 0x15f431082e10cb2) (w 0x182c1d786ee814b 0x1a5404785f50f3e 0x205440687f1068a 0x1bd40744657900e))) (q (q (w 0x15141a080691232 0xb842fa87c10aca 0xafc17240e98b0e 0xb942c387d085cb) (w 0x5cc1a0865701d2 0x15942db89a90a8a 0x108a074c0a505c2 0x161e40687f10bea)) (q (w 0x3043f2844f06b9 0x1f0403489190206 0x1f721aec7bf0bea 0x1a448c835d1276) (w 0x17d4218435d8b0e 0x3a41ae84b9145e 0x24c21aec0a5096a 0x10c63fa80691232)))) (q (q (q (w 0x28bc1f389af0b51 0xd7433c84310972 0x3a41ee895b0b0e 0x138a052c0a5096a) (w 0x98429481d103fe 0x3a617085b7014a 0xa44c182830fb5 0x19541b485cf138e)) (q (w 0xcfc36982610e22 0xe2433a80690e2a 0xba40ce86ce83ff 0x2ad430d8cb91706) (w 0x203c55984c509c2 0x9844058807102a 0xf74399833f0da6 0x7fc0758a811396))) (q (q (w 0x44c0a585d683ff 0x2e240e684cf0b8a 0x1c7c369865310a2 0x19bc0348919067e) (w 0x73611283dd12b6 0x212a141c51d1059 0x73632981cd0672 0xa0c0e683771a45)) (q (w 0x736034891903fe 0x19b4371849d109d 0x16aa0ffc2cb025a 0xa0e16a85c70492) (w 0x2e0c0d1845303fe 0x2ad430d84cf024a 0x20544068ab3098a 0x1b4c1308621100e))))) (q (q (q (q (w 0x256c399833f0e3e 0x28c4be435d87ba 0xaf409e81430036 0x230428187230576) (w 0x173c3ef8e690c36 0x19bc19f86d304c2 0x8941c4867507ba 0x26bc2d644318052)) (q (w 0xf744ad8a2f07ce 0x12e421887d689c3 0xd74112802909c2 0x2a044e581cd096a) (w 0x15f431080a501d2 0x3a61f78458814b 0xd1402d89d31e85 0x1f0407488511092))) (q (q (w 0xd6c1a085b70bea 0x239a02dc2e111a6 0x131a074c493057e 0xb844d48cdb1422) (w 0x73421087c0839b 0x20043fc80e90fa2 0x26a40b985b70ff6 0xb84469835b0682)) (q (w 0x3aa4543405b80b6 0x33c15586cb0e2a 0x234c1a089a902e6 0x2d6a074c22505c2) (w 0x91409e81431c12 0x4d446082ab054a 0x1b4c0fc86b70d8a 0x3a442881670a52)))) (q (q (q (w 0xd6c3dd805b044a 0x26a466888d302e6 0x16e05282e10b6e 0x2694536876306cd) (w 0xd3c3cf83d110ce 0xd1400181170f6e 0x17fc3e940e9902a 0x3ac14141679016)) (q (w 0x2e0c30d81a302ce 0x188407487f1156a 0x1b64262880d014a 0x256c39988150712) (w 0x27e2074c05b07ba 0x219c4d28a6d1326 0x1edc1a7879f07a2 0x203c40a8345022e))) (q (q (w 0x7365cb876082cf 0x394c2a785390682 0x2ad409281d10c16 0x12d40b387f11566) (w 0x131454089cb01d2 0x29440a880d101e 0x194c42840e980b6 0xc7435487c082cf)) (q (w 0xd9c1cd839f0742 0x7e600189d30786 0x1546928c350379 0x1edc5c9891903f2) (w 0x2940b38345022e 0x212202ac0e900b6 0x15439f41f98ca6 0x20d202ac0e903f2))))))) (q (q (q (q (q (q (w 0x194c5c485030bfa 0xa443e084470f8e 0x256c0e880a1015a 0xf7455a87230e66) (w 0x16c0b38281044a 0x3a40fc80e900aa 0x12e427987e480ab 0x38744a6863f03a2)) (q (w 0x14e40b987ef0a9e 0x121a141c8630c0a 0xa4605d80c11c2a 0x1a448c83410206) (w 0x153c75a85ce8557 0x272c15585390506 0x140c1c48a810cea 0x2c058428390c6))) (q (q (w 0x4143dc842d068a 0x1a448c80cb018e 0xaae03489190206 0x382433281790a81) (w 0x19940c0853c869f 0x2ac1a780608303 0x4943038285050e 0x1f1c15587c1089e)) (q (w 0xe8424580b48557 0x7343e086a90c26 0x1c25a82ab0682 0x60205ac33f0e3e) (w 0x1f042a781cd0682 0x55472987c70146 0xaf43918a8d001a 0xa0446081d10576)))) (q (q (q (w 0x2d41128ab50c36 0x2a04369866f1396 0xa0c25a833f07ba 0x29402d80e900aa) (w 0x3043d287dc80ab 0x1543e2405b8176 0x203428d881480ab 0x114c2e38878814b)) (q (w 0x158c55a861b0aea 0x2942fa87f11566 0x202c19f86d30ef2 0x188440a880d1022) (w 0xcbc78f40a580aa 0x26243e086a9089e 0x16e205ac05502ce 0xaec15e800d02aa))) (q (q (w 0xa0430d88c10e46 0x8940b380e9956a 0x246419f86d3016a 0x7e41ee866f00d2) (w 0x350c08d8718816b 0xa142e283410e4e 0x16144418a67076e 0x184c1d083710796)) (q (w 0x17d43e086a9089e 0xcfc3bc871f068a 0x3a208dc0690e2a 0x59c08d8671044a) (w 0x1a448c833f0da6 0x2d40fc83dd0cde 0x29605280550c42 0x2a418482bb0b71))))) (q (q (q (q (w 0xa3409381e503d2 0x1f042fa880115de 0x205441b86491586 0x1a437a891910d2) (w 0x200205ac3890cea 0x5cc2f980e98b46 0x2d41ad854d0522 0x14dc170881510b6)) (q (w 0x46e1e487c0816b 0x1582093c5f50f7e 0x24bc5d784cf08a6 0x1c9c2b04167875a) (w 0xaec22984550f26 0x183455a861b0b0a 0x1f2409381670fea 0x29405a85370c42))) (q (q (w 0x1d5c38f86d300aa 0x1aa2093c7bb067e 0x17d470287c10742 0x12e45c64181868a) (w 0xe846798ae300ae 0xb943e48519041a 0x15142a6854f02e6 0x1d5c093853106b6)) (q (w 0x2d417087bb067e 0x3e2093c055014a 0x1f7425c84870682 0x1f0408180bb0182) (w 0x1a448c880d0bea 0x153c1d241cd905e 0x171c2e286411702 0x16d455a84b90b82)))) (q (q (q (w 0x20bc0e687fb06d2 0x215c05280b50a32 0x1de43ab86d300aa 0x2b8a0e6c127067e) (w 0xb941d087dd0972 0x15342a78173041a 0x1d5c0e6835b0a8a 0x203442b833f0a32)) (q (w 0x15417080b5024e 0x1542d140b5814a 0x7940ff8718824f 0x2ad430d8b8308a6) (w 0x1fc439d84cf161a 0x204426288070b96 0x1c7c3698815101e 0x7361ee8733067e))) (q (q (w 0x2c3425386110e35 0x2ebc20a80290036 0x20dc4a588010a06 0xcfc38f886310d2) (w 0x7a4008801c83f3 0x29dc00d8b0d03ca 0x133c1d68baf00d6 0x1ff43fa86790e3a)) (q (w 0x14644e5833f0e3e 0x20d200dc3dd0e66 0x28422387c70a06 0x9ac00ec5850f82) (w 0x6c11282810f1e 0x7340fc87c90a32 0x19bc3108127053a 0x272c1ee895b0e66)))))) (q (q (q (q (q (w 0x119c02a80b51502 0x1a4c18a401b814a 0x115400881e504a2 0x2ad430d878f0aea) (w 0x158c080871d1706 0x204426287f11566 0x1de43698815101e 0x1ae1ee8733067e)) (q (w 0x89425c89af0b55 0x218c40085cf0a06 0xe2433a83dd12b6 0x115458686e88203) (w 0x13a4354873d081a 0x49e1c383a1113a 0x49c14982690f6d 0x1c7453b83050022))) (q (q (w 0x272c3fe879d0cf2 0x1ccc19f85491502 0x74391412787ba 0x49c11282810f1e) (w 0x1ac08087c90a32 0x1ccc00d83870b46 0x15405a83dd12b6 0x16c081401b814a)) (q (w 0x6c3618855101a 0x24644ad89cb014a 0x2d403483dd1502 0x133c229855c8037) (w 0x170c24884090eda 0x205440b880b100e 0x7619f87830e3e 0x21c441b80cf0365)))) (q (q (q (w 0xa1c0bd405590a2 0x2f9411c8be30ad6 0x8fc2e982c1162e 0x15f432988530b86) (w 0xcfc3c1871f0da6 0x30742d8883880b7 0x1541a2800b00b6 0xcfc3c1857d003a)) (q (w 0xddc691882e80b7 0x1fe2035c0691232 0x154329885317aa 0x15f4035801d00b6) (w 0x7600d833f0da6 0x1fc4559878b0c89 0x108c2e185d30bea 0x1c7c40a8817100e))) (q (q (w 0x15600d833f0ef2 0x17d409b8ead0f81 0x284146405b84ee 0x16ac2e4818480d7) (w 0x256c399805b0432 0x16e1c4867507ba 0x6142d28e5b0471 0x276c0b98e1c814b)) (q (w 0x2941228221026a 0x6dc668806b00b6 0x1e0c2be853705c2 0x20dc11f83890cea) (w 0x56c13c82c10e3e 0x2c8c19f86d3162e 0x2f9c69d863280b7 0x2ec14485c90442))))) (q (q (q (q (w 0x16c3db806103a6 0x21c458b8b2302b6 0x98419f87830da6 0x9042e8823880b7) (w 0x170c11f82c11646 0x15f429b84cf0f9e 0x29619f87830e3e 0x8e4143849f1cb5)) (q (w 0x2c5c5918be50482 0x20e42ee80b58582 0x15f429b805b014a 0x16e19f87830da6) (w 0x276c26e887b17d1 0x2c8c112846d04f6 0x1b4c4388801162e 0x382469140a5867e))) (q (q (w 0xaf40a181550cca 0x89430d88c10576 0xa1c72d41019006 0x2c5c5f281278472) (w 0x4042e1823f0582 0x16c29980a50b26 0x1c7c369857d00aa 0x1a448c833f0f06)) (q (w 0x7400d83dd0cde 0xa1c72e401d8a6e 0x2c8c5f282410472 0x21742e182c1162e) (w 0x7402ac80d10b6 0x6c19f86d30f06 0xc200ec57d0a6e 0x21c44288e6d019e)))) (q (q (q (w 0x380424580328063 0x11b42a788010c9e 0x14c41ad81b70a8a 0xb0459181d10062) (w 0xc629b881510e2 0x1db422984550ab9 0xcfc3c184910812 0x29542908ea480b7)) (q (w 0x153c22a861b036a 0x15142a187f11566 0x16c405835b0302 0x14dc17088170b86) (w 0x16e19f87790da6 0x2d2052cb5300d1 0x1e0c36980a50b86 0x2a471540b5867e))) (q (q (w 0xaa458c81e30576 0x200c272861b0756 0x4042e187168203 0x15342c9854f02e6) (w 0xd6c0c081b70a8a 0xc402d80b50a62 0x1e0c369853705c2 0x19d41ee866f067e)) (q (w 0x1b4c3c180550712 0x15f429b801b067e 0x1bf4004401d803a 0x15600380d90063) (w 0x169a02dc01b0f9d 0x85c0da40b58582 0x1de43c1845308aa 0x170c19f88910eae))))))))) (q (q (q (q (q (q (q (q (w 0x205440888170a32 0x14c4003803081b3 0x20e40528cff09ae 0xcfc38f875702ce) (w 0x14dc170887110d6 0x21a423780e88063 0x1c84448884c814b 0x213423787f881d3)) (q (w 0x113c3e085f5016a 0x2942e182c101d2 0x1f0408d8884816b 0x1e0c11c85f50b06) (w 0xe043e4833f1646 0x170c16082e1068a 0x36401880b5014a 0x2d600d8537003a))) (q (q (w 0x2c844488455042d 0xc243ab87830936 0x170c160833f0cb6 0x406003800881d3) (w 0xc405280b501d1 0x7429b801b01b2 0xee41df401d8f8a 0x1dc52a84f50aae)) (q (w 0x1ab437d8deb0ba6 0xc635786b10d66 0x114c51a843f09e9 0x150c0da82d11d4a) (w 0x984140861b1706 0x16ac04380310456 0x256c4e58be50a3e 0x1b6446d87790e66)))) (q (q (q (w 0xcfc1ee8a810afa 0xe242e1806909e2 0x203c40b84c501b2 0xe8c2d54031902a) (w 0x5e42ac853a80ef 0x2d62e48288814b 0x256c05a826100ed 0xc24130815b07ba)) (q (w 0x6ba03bcb230582 0x2004289827b0196 0x272c0ad80a500ee 0x2c8c18489190cea) (w 0x1a428183891502 0xc402d82c110c6 0x49a03bc01b003a 0xc243c1849f050a))) (q (q (w 0xb0419f8b230cb6 0x1a546168cd4816b 0x1edc715869a81b3 0x153c0d280b501b2) (w 0x74414282870472 0xcfc59183090f06 0xb042be83450016 0x19e428f88f081b3)) (q (w 0xa0414282870c6a 0x1e0c399849f0936 0x196c18480b50ef2 0x170c160833f07ba) (w 0x16c03b85c301b2 0x6c00e80310afa 0x154405b8dee80b7 0x218c43489eb0c02))))) (q (q (q (q (w 0x1de19f87830eae 0x147a05ac46510bd 0x69405a88f10a06 0x196c11c849f0936) (w 0x56c03b85c317ca 0x1f3c1608b23162e 0x1b4c3bc87830e66 0xc402d833f07ba)) (q (w 0x23c2018c01d0036 0x18d40ad8b0d0822 0xc243c28be50a3e 0x1de43c187331396) (w 0xb0459184f10da6 0x170c19f83dd1502 0x2154406885b10ba 0x6c00e80310d86))) (q (q (w 0x5e40d2853a8037 0x2bfc1ce8362803b 0x18fc0e287ed07b2 0x64c2b289211e86) (w 0xb842db89a911a6 0x1c46db40318036 0xc601887ce80b7 0x514301800d0bf5)) (q (w 0x140c18684eb0a1e 0x30ac0468100801b 0x47c6ca8c6106fa 0xf3447a811713ca) (w 0x1f0434b800d0f7e 0x7543dc868d0986 0xf7439987c70f6a 0x1eda006cc9d036e)))) (q (q (q (w 0xa1c16c800d037a 0xaec15f801b0502 0xbfc68e400d857a 0x35542b784c31036) (w 0x1ee403bcc5719aa 0xf74337805b0f6a 0x23664e802703a2 0x19b46778e570c09)) (q (w 0x1f7c05ac50302fa 0x2abc05a87aa81b3 0x7740ec80d90986 0x34013808d0f6e) (w 0x6c15f82bb057a 0x272c018857d0f9a 0x182006c7bb1502 0x2d63da808d8182))) (q (q (w 0x1ee40e88c9d00ed 0x18e43db40778036 0x2d42618aaf00ee 0x1eec006852f0c36) (w 0x1f3400d833f0da6 0x1652006c7cf0062 0xb644cf8273034e 0x1f2428c8285050e)) (q (w 0x388c3e440318a6e 0x1ed4261863d0b82 0xc415f833f0ef2 0x1e32018c33f0eae) (w 0x18fc27e80778a9e 0x2343da84c3023e 0x1f2428c81eb0f2e 0xc4297833f0eae)))))) (q (q (q (q (q (w 0x1eec00d800d0f9a 0x1ddc2e088908063 0x130c2a785530c86 0x1ed44cf87c1025a) (w 0xb643e387c903aa 0xafc19f8757050e 0x3572046c2bd0576 0x1a3428780b58022)) (q (w 0x1e6c0f4871d0a06 0x3662d087df0a32 0x170427b80770c85 0x14645958e23088e) (w 0x16c06c84c30f92 0xcfc3bc87570da6 0xafc1ee87330cde 0x23401382bd0576))) (q (q (w 0x1a3405a8a7680b7 0x140c38e801d03be 0xa1414387c70f92 0x16c184852f0c36) (w 0x1f3400d87bb0062 0x1ccc19f86d3001a 0x1f3c54089cb07ba 0x10fc2a9820c801b)) (q (w 0x8e40ad8e5c803b 0xb045918b170f0a 0x1f342e18be50f76 0x3419f86d30f06) (w 0x97a018c5370afa 0x934372405b8ed2 0x140c33687c10a3e 0xcfc3bc87c703aa)))) (q (q (q (w 0xdd40d283dd0e66 0x1e0c0ad82850472 0xcfc59183090f0a 0x1f343dd82c10b86) (w 0xc6006801b0062 0x220c09687770f81 0xdd40d287c903aa 0x1e0c0ad82850472)) (q (w 0x2c8c18487850ef2 0x1eec16085c3067e 0x34018801b0f9a 0x126c51a400d8f7a) (w 0xeb40b48bae8037 0x1de43687ba8063 0x246478a8b871001 0x12e401a87c100d2))) (q (q (w 0x30405d88710fca 0xc2c0f383be811b 0x19946198435057a 0x121470483e70dee) (w 0xdc40558285050e 0x184c30e81250916 0x36f43e0844f0d52 0xcfc38f86d30176)) (q (w 0x2d62be80690e12 0x3660b18d0d0fb9 0x1c8a074c4ad05b5 0x40648d87fb015a) (w 0x40467182430f71 0x72c3e080e91e2a 0x2d406c83e7029a 0x1c2406080bb001a))))) (q (q (q (q (w 0x1eec04687cf00d2 0x2c8205ac00d00ee 0x10641bc8f15091a 0xf9c21a83270e32) (w 0x122c1b880ad090a 0x113c35486130c3a 0x3042338dbd0f82 0x1a4384833f0e3e)) (q (w 0x1dc05d87bb011a 0x3c5205ac0b5001a 0x1f042cc8101801a 0x30405a80d9029a) (w 0x1dc05d87bb011a 0x8f2046c7cf001a 0x3c5401c40b5815a 0x216a006c08d001a))) (q (q (w 0x14c3db4039803e 0x31443c3819480a7 0x199c135408d879a 0x34c58b41179dd6) (w 0x3419f86d30f76 0xdac1c7400d8202 0x46e05581019a56 0xb440418eeb0ccd)) (q (w 0xf7418482e90cde 0x35040fa8bfa8107 0x1ef208fc0070dc2 0x2ac43e400d801a) (w 0x12fc18680f1040a 0x49e03487091232 0x21420a1cdb90019 0xb042524145840a)))) (q (q (q (w 0x114422582051016 0x111c1648efd028a 0x3f438889330a46 0x45408687c10212) (w 0x1a4384833f0f06 0x1054085410d80de 0x179407884bf0166 0x1f044288837061a)) (q (w 0x42e03780691232 0x1f040a2c1270f85 0x50c086810b00de 0x1942086c7bf001a) (w 0x1bc3e085e50916 0x3408680770f86 0x3e43e040778286 0x1144593410d80de))) (q (q (w 0x4342348c330c32 0x246438480f1092a 0x1bc3e0830d00d2 0xd0c3bb840a81e3) (w 0x1de42ed847507d2 0x1cb40348715067e 0x30ca0a6c6e70ee2 0x2c14086877708d2)) (q (w 0x1c2437a872d029a 0x1bc3e0830d00d2 0x4361a4810c829b 0x55617b83710ac1) (w 0x267a0b4c42f020d 0x220c595862505be 0xa142e681f082f7 0x2ac1948d2a8303))))))) (q (q (q (q (q (q (w 0x1bd408685fb0696 0xfc41ee873300d2 0x1efa0c2c06f0f82 0x11d41a0818516ce) (w 0x13fc24584470bb6 0x42469083df155e 0x1bc03487151e66 0x2cac16f82728327)) (q (w 0xb2427e84470742 0x65628c81090986 0x29dc086814d0a09 0x14640ca88391aa6) (w 0x3ccc03787c10f92 0xf74399833f0eae 0x137c0c987c8821b 0x53600680770286))) (q (q (w 0x1bc3e081690309 0x1c5423a85db1232 0x1dc26f87bf00d2 0x6040234169801a) (w 0x5ec40384510582 0x5a424b849501e2 0x1de43ab86d30f82 0x64c086833f0f06)) (q (w 0x53403b814309be 0x11e006806f0f9a 0x3ccc3e481950f9d 0x137c0c9833f0eae) (w 0x3403b81430f9a 0x114418c822c81e3 0x2cbc01b81810616 0x1eec160872b01de)))) (q (q (q (w 0x1de436985db07e2 0xe2433a833f0f06 0x83431283b0806f 0x12540bd8451077a) (w 0x4443e08037092e 0xcfc3bc8757022a 0x1f2428c838700de 0x137c0c9804701e2)) (q (w 0x340a180770f9a 0x6543e440378f86 0x1f34084809d1e66 0x30ca023c33f0eae) (w 0x210c240844707ce 0x34ac07c83a10682 0x1bd403787c10212 0x1efc25780690e12))) (q (q (w 0xdc00681431e66 0xb040bd89ea80ef 0x1eec3e387c90f9e 0xf3c4218ae3088e) (w 0x1dc02387cd1a42 0x50c79984af0b76 0xcfc3ab87790f06 0x3601b800d0212)) (q (w 0x1c04378870507f5 0x3f40638be30202 0xde03787c1061a 0x17bc006c00d0f79) (w 0x1de25b8486808f 0x26a40cb81a90a51 0x1f0424787b881df 0x11c07cc5ed01e3))))) (q (q (q (q (w 0x2f8c0814047801a 0x13ec771877c8203 0x45605d8894821b 0x3c7a086c1230219) (w 0x174a0a1c1910e06 0x194c42888530202 0x1a448c833f0e3e 0x53622786068203)) (q (w 0x5a63e784d10f69 0x75a0bdca410f69 0x31720c0c0ad0212 0xbca0c2c9e30efa) (w 0x9e402cc10900b2 0x1ee4056822505d2 0x64603787c1017a 0x1f0405e81810f71))) (q (q (w 0x19409a418180de 0x312032c297052a 0x170431940c580ae 0x13f450683e48327) (w 0x9b20cbc0f5032b 0x4fc0e041a59bae 0x24343e3817d192e 0x4fc153417d8712)) (q (w 0x2f403787c10f72 0x3ad46e784868353 0x5f43db41af8972 0x4fc0e881a482fb) (w 0x24341ee866f19ae 0x2f43dc81090712 0xe7c5ff88b2834b 0x16ac20983f68367)))) (q (q (q (w 0x2f8c38085030b5e 0xf744ad80ad0152 0xa3411280c7019e 0x13d41d9842a837b) (w 0x14f41a084870916 0xffc4e5833f0f06 0x222439841c58aa2 0x71415182a102f2)) (q (w 0x31c06583dd0cde 0x2b430e844d029a 0x3d343d6414d8176 0x2b430e87c7029a) (w 0x31aa0a6c0bb0f8a 0x2b430e814d1e9a 0x1f1c0de8dbd0f82 0x53605d8c970f8a))) (q (q (w 0x2ebc15083510a79 0x1bb46f78a0109ea 0x272c19f87830e3e 0xa320e2c55107fe) (w 0x7145f181cd8152 0x2b2477e8551016e 0x1f1c06780cb029a 0x325c19f87570f8a)) (q (w 0x53603489190206 0xdcc2bf88890b3d 0x14e427a8baf02f2 0xc941a0848b0a7e) (w 0x104c6138489090a 0x140c2d785ab07ce 0x19bc19f871f044a 0x272c1ee895b0e66)))))) (q (q (q (q (q (w 0x2e1c3e0417987fe 0x5e40eacdbd038b 0x31c06580691232 0x3d3414c41798176) (w 0x4cc0978d070c66 0x121c1bd85770b82 0x3ad415183e70c7a 0x31f40d78d0d0972)) (q (w 0xffc4e580bd02f2 0x140c7a6412f8176 0x388c38c8851161a 0x17042a78279016e) (w 0x105431e863f0d0a 0xeec3a2875b0916 0x2b243888f310f4e 0x1c7c06080cf025e))) (q (q (w 0x272c19f87790eae 0x534030862107fe 0x5f43e287c7192e 0x16416b8064816f) (w 0x9e43bd87cd00cb 0x1f2403787c100b2 0x1660be80b70f8a 0x2de31e83e70325)) (q (w 0x39424586290029 0x19d41128173054a 0xd6c0f78c670712 0x16417080bb00ee) (w 0x2f43dc80cf0f86 0x39624580e4802b 0x1f0201ac861006a 0xd601a812f891e)))) (q (q (q (w 0x141422a84530b3d 0x4045f1872f08e6 0x14642ad83dd0e66 0x11ca080c33f0eae) (w 0x7345f18101132a 0x3bf476f85190ab6 0x2ec29b80351592 0x547a6833f0eae)) (q (w 0x5605e87b900b2 0x1a1c1d9815509e9 0x99c7118b2b082e 0x2f8c3758315128e) (w 0x2a43e681671c26 0x1d5c38f86210196 0xf74399833f0ef2 0xc943e48537051a))) (q (q (w 0x1f042f6898b0606 0xb8400a83590176 0x1a448c8b8700b2 0xeec1c587f48203) (w 0x121c3ce834106b6 0x1ffc3e884b91e62 0x30405d80bd0202 0x16400a80690dea)) (q (w 0x1232080c0cf0f86 0x3b7a099c7ff122a 0x4cc01a8ac90906 0x4046de8f4d0f82) (w 0x16405e80150c42 0x4f462440158176 0xbac704866504f2 0x7ec08e85f1058e))))) (q (q (q (q (w 0x5cc3f5821b054a 0x1dc633834106b6 0x1f7442b80bb10ba 0x2f43fd82250182) (w 0x3a405b80d8806b 0x7bc1708225006a 0x246406087fb0176 0xf7433780690dea)) (q (w 0x75405e83890cea 0x1fec1bb80691232 0x18402c80bd002a 0xd605a841e802b) (w 0x1bb41a9875f0f91 0x2a43df814b17c6 0x1de06580690dea 0x2de26e8dc304dd))) (q (q (w 0x2dc233853700ed 0x89402c82e10a62 0x543db83dd0cde 0x40a00ac061017a) (w 0x1a448c801510da 0x1de05a828c802b 0x117200ac7c5002a 0x5464b40b588aa)) (q (w 0x1edc0e781a8802b 0x2b0c3df40c18322 0x1a437a806f0f82 0x31ac2fd883281b3) (w 0x1ee43e080ad01b2 0x2ec08f80bd00de 0x1f04056862d1e9a 0x30405e87b900de)))) (q (q (q (w 0x16f2060c059002a 0x1f04056813f0c4e 0x19bc3db87b901b3 0x5403780c107ba) (w 0x1f04056862d017a 0x2f400a87b900de 0xdc1868ee68183 0x20ba01bc06f0f82)) (q (w 0x14dc05d8037023e 0x3d3442d862d08ce 0x1ccc3dc87c1015a 0xde05e806f07ba) (w 0x18b406cc06f01b1 0x19bc0c080370f6e 0x164060885707ba 0x1ee403787c1015a))) (q (q (w 0xde43680bd002a 0x16603782130f81 0x1f0405680370c59 0x5405e87b900de) (w 0xde0de87c6802b 0xdc060c9430231 0x1dc64b801503fa 0x15c37c4037992e)) (q (w 0xce43db405787a2 0xde3e38037192e 0x7246a580f7090d 0x249413c8c49026e) (w 0x2c2c29484431346 0x2b43e087c303fa 0x33c05d8037002a 0xf74337833f0e3e)))))))) (q (q (q (q (q (q (w 0x3cc40b440e985c2 0xa340748529044a 0x1dc00a81fd006e 0x540fe80c081d3) (w 0x325c074803501d2 0x103c20882e6806b 0x4b4127863307ee 0x152c624817502b6)) (q (w 0x19a4380813f0b7a 0x33c11280a917c6 0xf7433780c70196 0x9bc298896c8183) (w 0x30205bc7b7016e 0xf7433780b7015a 0x89417087b7019e 0xdc01a80bd00c2))) (q (q (w 0x1f1405e87b900ee 0x19bc06c87b8806b 0x1efa01bc0bd07ba 0x31c402b8d030bf6) (w 0x1f0405681fd00ca 0x1de05e87b900de 0x5403b80370f6d 0x1bc0ed4015806a)) (q (w 0x1de05e87b9006f 0x563dd8035002a 0x2b405480a315ed 0x40c017875e806b) (w 0x2de0388014805f 0x1ee2060c0bd0fe2 0x31e14680bd016e 0x2da206cc3df1ae1)))) (q (q (q (w 0x383a074c9e31c22 0x1d9c1778a07190a 0x18b207bc06f0212 0x1f0405687c3019e) (w 0x1bc07480bd0f72 0x5406387bb0212 0x1efc22385fa81d3 0x2b400a810d0203)) (q (w 0x2f403787b90f82 0x42407a84fa821b 0xf9c54281968233 0x43408c8447086e) (w 0x1f040568109002a 0x3a403487090f72 0x3a605e80c700de 0x36452181150c59))) (q (q (w 0x2b4084801501d2 0x31c3dc806f0f82 0x33c08340e9817a 0x1bc3e080ad0f86) (w 0x1ee43dd80691232 0x3a4083c0bd018e 0x406080876481d3 0x1a448c80b70209)) (q (w 0x107a086c0bd0fe2 0x543dc80b7022a 0x48c0624115817a 0x246405b817a8233) (w 0x43405e87b900d2 0x109c07d410d822a 0x13f452188ff1222 0x4644f18e1101ea))))) (q (q (q (q (w 0x65208ac06f0212 0x31cc1f38de51572 0x1c2427d84fd088e 0x3794521411980d2) (w 0x1ee408a8119095e 0x434084806f0f82 0x1f1a08ac0bd002a 0x2b407487bb034a)) (q (w 0x2f43dc806f0f82 0x31e08a87b7018e 0x13f44f9833b143d 0x1d44f184ab013a) (w 0x24ec3e84075879a 0x39c414680c1016e 0x31c0348919079a 0x48c5218015017a))) (q (q (w 0x3a41e68e7100ea 0x27a03ac015018e 0x2cc45068b1f01ba 0x540638121095e) (w 0x290a00ac0e900ea 0x54086810915fa 0x1eda00ac107018e 0x122c27a40759bca)) (q (w 0x50c497886a813b 0x132c60e83eb089e 0xf9c6d88604813f 0x2de1ee895b0b5e) (w 0x7ec3db40c18a06 0x278c2318184818f 0xf341e08e3681bb 0x41e0a487b681d3)))) (q (q (q (w 0x1eda086c18f0f6d 0x70c3db4115838e 0x47e60b87b68233 0x1eda099cc390f6d) (w 0x332c3db41439916 0x53660787b68293 0x1eda0aacd9f0f6d 0x385c3db415b9b66)) (q (w 0x5d60db853082d3 0x1eda0bccbfd0f6d 0x235c3db417b9c3a 0x3be0db80ee82fb) (w 0x1eda0c0cdf10f6d 0x185c3db41858bb2 0x6460db891c831f 0x1eda0c9c6df0f6d))) (q (q (w 0x327c3db41959802 0x69658887b6832f 0x1eda0d4c9230f6d 0x3cdc3db41af8c12) (w 0x70e21e87b6837b 0x1eda0e3cb550f6d 0x24fc3db41c9988a 0x75e52e87b683ab)) (q (w 0x1eda0edc8bb0f6d 0x6dc10741dd88f6 0x77e35287b6836f 0x1eda0b7c16f0f6d) (w 0xf143db41e58946 0x7ae33e87b683cf 0x1eda0f7c5910f6d 0x1a543db41f18df2)))))) (q (q (q (q (q (w 0x7ee46a87b683f3 0x1eda0f9c1f30f6d 0x20143db41fd8476 0x23e04787b6841f) (w 0x1eda00cc0190f6d 0xa4c3db405780ae 0x6ce0d987b6842f 0x1eda032c0650f6d)) (q (w 0x1543db40c5818a 0x86e78c87b680ab 0x32110c06f0f81 0x543de400d802a) (w 0x342f6812e845b 0x8ee6808008825f 0x90600a8db9025d 0x29e05380af0cb9))) (q (q (w 0x23446908ab11e65 0x5409780af85ea 0x1f3a121c241001a 0x12dc019424588da) (w 0x3482019c35b0702 0x9360848f3308c2 0xe2444f846d1d99 0x444230879e849f)) (q (w 0x15ea123c109048e 0x1f52133c2211dfa 0x13ec25784a907aa 0x5425e88d11c6e) (w 0x1b2135c06f0212 0x160410f8461019e 0x91c13582670582 0x3412082430f92)))) (q (q (q (w 0x1b60978109045a 0xa43f380550389 0x32014c389113e 0x1b603680559e9a) (w 0x33e1c38a4b0ad1 0xe1c58585690051 0x33c29b824f08da 0xa6006806d05c2)) (q (w 0x9ec0128e2904dd 0xb0409f81d303b2 0x5d47668b23162e 0x1b4c3dd82250052) (w 0x19d4360889f067e 0xb84067822d0712 0x154014c00d00da 0x15e132805680ab))) (q (q (w 0x15600a8db900a9 0x3a2067c38500d1 0x154014810900de 0x347a6800d00da) (w 0x11e00a80468053 0x3d844b985df19c9 0x15944d48ae91e46 0x36e402340559616)) (q (w 0x29c1374047802a 0x15432c40a7967a 0x3429b87bb048a 0x8b403682e10052) (w 0x940dc80a680ab 0xb0459189db162e 0x8b42f687c10f9e 0x1b0433a87bb044a))))) (q (q (q (q (w 0xcfc1c486d3121a 0x34170805501de 0x960068f4d00da 0x19643dd8677043d) (w 0x42401482e10956 0x340368047004a 0x940848089002a 0x3d34036800d008e)) (q (w 0x283c19b4025801a 0xbfc25840298452 0xa2c065824a808f 0xa9c54681571112) (w 0x8841c486c1015a 0x170c05285c9044a 0xfcc2d583ff1396 0xf744ad85030b5e))) (q (q (w 0x20c202ac221044a 0x215442f886302ce 0x1b619f87570e3e 0x206440e83e11041) (w 0x1eaa044c8291046 0x424548811108c2 0x29402a87ce814b 0x1eec120800d0f7a)) (q (w 0x54012812f0486 0x963118b72802b 0x3bbc08884610f65 0x547a640558212) (w 0x20945174015801a 0x492053c4ad096a 0x227c19a40cb889e 0x1b742cd40e98712)))) (w 0x5cc2b3854f0c56 0x9c0e88d1515ce 0xcfc38f86d304be 0x1df))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(3,14698537099),(6,2031802),(10,1523767),(11,963884132261617799),(12,1058469619772219438),(13,309521583701641567032568086572),(14,111234531356220838533414989),(15,136351723864161),(16,1121520016166486049),(17,139102583791803),(18,626472923628227228177316511859),(19,35737886392352),(20,1139543212648308896),(21,47832447057946),(23,100955857984391787460165643),(24,871610737132246594920365948955),(25,9298240006267967594703),(26,2878016373708214689802),(27,3691257882),(28,1117015865172213880),(29,60149737269758787654810196241998233606),(30,119860794843279),(31,1269792),(33,8634058125027579355278),(34,792727003308638254),(35,1139547609620979916),(38,10551974509358799659025),(39,1085460978416574510),(40,63229100097574),(41,79724190687278),(42,76171514127685822959853601),(43,1085481321864765486),(44,4612231016111216713761),(45,37783211994006760236449824),(46,1058448728715903022),(48,262170),(49,1121528812326428718),(50,1121519465469952033),(51,129661463554705191426285585),(52,428),(53,1237024),(54,614090803668810640171069161504),(55,1761313),(56,15099944983),(57,1121520016166494365),(58,106113610686510),(59,12952281114),(61,19194404896),(65,20771641887971328507953267703533494294),(66,28110587807869520008265734),(68,7342856270845887760129682026946624),(69,66497819980831275630149747),(70,76171477306278366102020238),(71,1085458779393286190),(72,12550594707),(74,1117024664687558761),(75,9003029042994028437618),(77,1135030264285593633),(78,121502545084448),(79,58491143595847221928563082456961048608),(82,75264266360652638584315937),(83,76473450475234845865468110),(87,1139547610023460897),(88,3173083187703512645638),(89,68009751716821545016410145),(90,544997683828957216),(91,66194370739048437453832234),(92,57494912166266088324436146942078353434),(94,1581239),(95,1843415),(96,8080367521856498319402),(98,8301967184405774606382),(99,106114751537198),(101,76469022639588129984938016),(103,50583642456138),(104,111832242766699426004688923),(105,136352328237113),(106,27202970889757340920266758),(108,1085491218207735953),(109,842259450974584878),(110,1121520016971915424),(113,130299846287402),(114,1080985420429008928),(115,4612231017210795745367),(116,58830449016843),(118,139102516387954),(119,23021427558810023346658612515172676465715061309472),(120,14362787872),(122,1013431426891251745),(123,41210631924058727299303306806240067617),(124,16711598112),(125,66498447125093785481150608),(127,557139214337006854426701906062),(128,8301962661013930827798),(129,19193397274),(130,19193397270),(131,92919940833326),(133,614086269606610162880061120538),(134,102815813951534),(137,53332488609809),(138,94019452526638),(139,51510039290496299143034191344147021842),(140,97318256042030),(141,6774587278112027452837497718104082),(143,932341891030196270),(146,76469022639588679740751904),(147,544998782938046543),(150,222104838832168),(153,102814673100846),(156,1842022277185617926),(157,1918673077040152985610),(161,102816149749806),(162,981851246938480719),(163,100616656707630),(164,623994626140594960057052217390),(165,53331616178208),(166,71032730812578761746235438),(167,842271545871089778),(168,29058400282),(170,1085460978416599086),(172,1139547609419604160),(173,8080516174183534911534),(175,196819158507561),(176,93469830922286),(177,1139534415481421978),(180,1085473625216540718),(181,819754100241612915),(182,981901281160478835),(183,932347939417841710),(187,8634058074994229567538),(188,932356186828791854),(189,1085468126920122414),(190,842273745968087086),(191,2170458016069233113461031004463114),(192,1058470171943985198),(194,842265499630714926),(196,102815948431406),(197,4612231017211466883163),(198,1085496717980688557),(199,1049438780548005934),(200,8634040110627325042735),(201,1085496715766095918),(202,1062978719843835950),(203,1139539913509019694),(204,2810231492345568855069737275295586036127891482),(205,911200039874400415334211002416),(210,1058470171138678830),(212,9335137998013403193390),(213,2454411749915450809180565459435543),(214,1693419988130267224),(215,626470202548864780849411678254),(217,7637861873707451007022),(218,1693419988130267192),(219,5132063720829809704225341080231983),(221,11142342363015744405542),(222,1085460428459401262),(225,9187347846251588730926),(227,72844680538322124657705006),(228,5132043903511762050327267536650286),(229,120410819158130),(230,3691249671),(231,311),(234,8080642292017880162350),(235,932341891231440942),(237,932338592495321134),(238,792726452881645614),(239,71031291678273249297186862),(240,16926990832651539952484374),(242,9298240006267967332398),(243,9298217465177468682286),(245,932341891030114350),(246,33851841631294956146851856),(247,8892398124745010528302),(248,72845455409661261185663022),(249,1085470326748717102),(250,120410684416114),(251,97318121644078),(252,824250549150687278),(253,842267148361449518),(254,842257801707143214),(255,479133691218048271657400916156215307010077),(256,14161436786),(257,134704335839346),(258,12618090910408099094550),(259,1657386792527724592),(260,1080987066341130273),(261,5132029053672416166341365542256755),(262,1657386792527921232),(263,71032730817071915744944174),(264,1711436585663037532),(265,37783396483983089466794017),(266,1053947873639292992),(267,936862535235280942),(269,1121502421430042670),(272,704545),(273,8892384591956231036974),(276,139104395993293),(282,1053945129088679983),(284,1711436585663037500),(285,932325396812218414),(286,933974),(287,12987070831176561827872),(294,136904298725409),(297,1085481321059459118),(298,136353804632179),(300,113809185431598),(303,1441187618913452064),(305,503677388511116232134092314182000595886124),(306,132503030603822),(308,62126769430560),(318,7139707791294703840156087337877527),(326,262166),(327,2454411749915450809180565459435546),(335,58830448975883),(343,614088989948012807706455433376),(348,842273747042099354),(353,106115422855214),(354,34760011924706101771321366),(361,29058400278),(362,37478951172067865624117276),(368,1859699),(369,1117027412326383731),(371,53332488683552),(381,86446866914381592246206496),(387,4612203991214515216463),(388,35738154893344),(391,96720965417101575888158752),(396,48384350666807),(399,129205166882862),(400,117111814414470),(408,986402131404865678),(414,96722736381093845670412320),(415,413),(418,100614307520609),(427,103371201285271682865094678),(438,1058470170803527726),(447,1747449987975569480),(449,132504104665134),(452,432),(454,105558485622854),(460,9335065932723656450247),(468,106114953076896),(476,309521583406421588864202440721),(483,1013428127551463581),(489,1134992874514546720),(491,36574249231378683204739104),(494,420),(497,132503232192558),(508,2454453841690544221455374980022290),(511,416),(512,424),(514,481935743771099215),(515,1085495068646301872),(516,563003285842821152),(526,579422134970316159343226077299),(527,2147696662),(530,12323438472114914058314),(532,1053962173934075983),(537,8117553798412569755763),(540,12618117935304398200854),(541,1540278906820018198),(544,72846414689911934054695119),(555,76473708756678421083684979),(557,62266394842963522142003232),(559,7261716727096987752094959770746959),(568,1558296054712647754),(570,1558296054712582170),(571,50032745381907),(572,986399381619105906),(575,93469629595694),(582,5030488229360820918221381906645024),(583,5838921760),(588,842273197487636595),(590,1837521980522823709),(592,4169446099150908874831),(601,106390084357094681826557981),(602,139104395944141),(608,614090803668783618573036429399),(611,139103053611165),(612,1139534413333717165),(614,563013731606028348),(615,12987052816778052313120),(617,856757874586225719177231654945),(618,119305132638264),(620,183624280957002),(621,871582331471045670604538036256),(622,5301862422),(627,38883610500587131393532508961075625990),(629,63229099819046),(630,132504104468526),(632,63779392733266),(634,53332488618016),(636,1139547061341233267),(640,15100985367),(644,9298239943588489093232),(645,117661636976779),(648,1139547061005746291),(650,76473708756678420748140659),(655,13873563898624420364361),(658,299610809242050439560963653672),(659,15053083657681976754216),(660,139104396075184),(661,50033081270342),(663,35738154827808),(666,1139531115805499549),(672,63229099851818),(676,124523824041332731275378705),(687,33853944816841031007174696),(691,63229167231018),(694,11806208971389213605905),(696,12987435648586110173216),(697,8892393606853006991505),(708,623994324019964650324212531314),(709,106394770266998495117058080),(710,916151800548483178184443822130),(721,136355549470817),(729,8338874180054748971122),(730,931005871798868140995419996256),(734,3691372586),(735,391858252860022816),(745,123323420671536547729367072),(746,76471679362562207540445216),(750,9298276019114752237646),(752,12986944727088460570656),(753,1950094376000938016),(754,517964540790104090),(755,842273747041992818),(756,842273197957398643),(757,1103481976277581939),(760,157233854021639),(763,282284483509808785101831847968),(767,6107168797),(770,58830449360938),(774,9150512907648506642489),(775,9187564032779678744752),(777,12987052816778924843040),(778,12618554794363857715222),(781,11806461178467179749408),(783,72544293987523164351414387),(791,48384350666774),(792,916146359275373158947109847090),(793,63779392602162),(795,9335156013512968044752),(797,8080110801832989089824),(803,8080637785666051260531),(805,927841584635183130),(806,869297543158382706),(808,1013430876330524705),(812,9335137998015014060238),(813,37783396411922745173442592),(814,213856219643910),(817,66528104685657),(820,222652312666118),(821,224851335921670),(822,224853617901608),(825,20106683047030483524803005841337024544),(828,1053942376081154102),(829,7464550728467797728579036809797680),(831,3383583),(836,102816485163122),(837,1085497267669303441),(839,102816485294194),(844,3186987),(847,3350827),(848,508942495779250208),(849,517972787194454095),(852,544988887064903712),(853,921139219441970303187357958226),(854,3186995),(857,3350835),(858,896334482500707629042877595690),(860,563012083009683516),(862,14362787863),(864,3547447),(865,1053965465825337440),(872,136355885244595),(876,3547457),(877,13872514559911175979064),(881,222656742391880),(882,224306009833544),(889,3481935),(890,3514703),(895,3318099),(897,12987070831177367224352),(898,3449175),(899,1116992767508480032),(900,3514711),(901,8634004031248475471914),(902,3383643),(906,3514715),(910,13208413755560453562406),(921,3449191),(922,3481959),(923,1139542662824951925),(926,544988887400448032),(928,12323479003411914555471),(930,12987016787981905428497),(932,343),(935,157236269940747),(938,1288077325875019802),(940,123155772473377),(947,1013428677307007133),(950,563003285842886688),(951,321),(954,132506185113633),(958,123709890977992),(959,139103052914721),(962,563016481593065532),(964,563013182924087338),(967,36574175444400187866800160),(968,76171477306278364961145032),(970,1499200),(972,1080969471202172961),(1002,105563586428961),(1009,27504981055796855166877702),(1012,12618500788002036047954),(1028,62126769504273),(1033,8892344070006086434985),(1068,9335043393282626437235),(1081,113813011112078),(1082,76170591596771825752129568),(1083,1117015860474355808),(1087,3449209),(1093,1080992561147805795),(1095,1013423729370464327),(1096,66528239034456),(1100,9298244509318241452204),(1103,3547423),(1108,14020088509751603503133),(1110,96768164479022),(1120,11437526296992653131814),(1128,136904298930380),(1129,1139543212648317130),(1132,1085491219751624864),(1133,3514721),(1134,1139531664017686696),(1136,1139540460647653546),(1137,2951834876849242365994),(1138,102814874558598),(1143,1842129481448554525),(1147,1013431426891784399),(1148,139103322218696),(1149,1139531116141191322),(1150,3481903),(1151,123709286916303),(1158,3547439),(1161,139103053766856),(1162,9150593984536427307062),(1163,3416445),(1164,3514655),(1165,9150593972441799458873),(1171,102816619585650),(1172,842273747645841542),(1173,3416411),(1175,508960090113040416),(1187,1612355194635993126),(1188,1008926173768187931),(1189,74962256262181963698995232),(1197,3449203),(1198,8634058125027579117706),(1201,76171477306278362813399208),(1202,76171477306278363417411756),(1203,8634062630277010899082),(1204,102816619380883),(1208,102816753819802),(1215,32340684347767820887670790),(1216,70730241089747271422206090),(1218,9150639008432972570679),(1219,856730678146176996341057290266),(1221,1139531116678127770),(1223,13651153631026661179442),(1226,1837521980254511180),(1228,139104932995265),(1230,132505379938511),(1231,1657391190910009392),(1232,129207784136843),(1236,1139543212648317098),(1237,1139540462795317403),(1241,9335137998015014068379),(1243,2040035),(1244,1859767),(1246,986406529451647123),(1248,990912328639144083),(1249,3481963),(1253,3416427),(1257,1085481323139809415),(1262,1080987069696835665),(1266,1085491220020134095),(1271,111228296568403003400085584),(1273,9150598488137800417440),(1276,1117025214578426056),(1277,123709622509772),(1281,1085491219147604166),(1283,1117016417008984224),(1291,8892344074404871397580),(1292,113259563843727),(1294,106114953125934),(1296,1013430876196315281),(1300,563003285842837578),(1305,11806479192865420607517),(1307,1139543212648169641),(1313,10470162465),(1319,136902151184556),(1320,13577312604388730871887),(1322,563016481593196636),(1325,13651108587332195508274),(1327,9298212975317508284491),(1332,139102986346675),(1337,563012083009585200),(1338,130307229155533),(1339,1612355194636222534),(1340,1117015865776078881),(1348,108816532174566936275386438),(1359,98416425255046),(1360,986405980098650317),(1362,8634058125577939419334),(1363,9298244509318241714380),(1364,1842129483596038154),(1365,1842040971433844776),(1370,544971292731113504),(1375,12987070831177165439005),(1377,1504264404458987599),(1379,53330676514872),(1382,1139531116610805917),(1384,869293696008650897),(1391,13651153631026661310514),(1394,309517956997911143298609086504),(1402,13355960682703672270927),(1404,37480832969660159670714408),(1409,1504250109599760391),(1411,130305953980587),(1412,1378133375638200343),(1417,120409074057373),(1420,11806461178465904492561),(1424,9150666030035837517881),(1437,1540278906820091959),(1440,132505983983792),(1442,8634062628076712550547),(1447,17531343052985563827470346),(1452,842273747646120104),(1455,986403230916870298),(1466,9150449852302700060736),(1470,9335169523761758757043),(1473,1612355193629237289),(1475,157236001693728),(1476,111834272372428192889913394),(1477,120409073868934),(1482,5111783787106199760625491301236943),(1483,1085485721589465289),(1487,16107118697),(1490,1139543211104600221),(1493,936862535436583047),(1494,12618090910408166268950),(1495,12987016787981905813536),(1497,896344759624742151614636867626),(1499,106114751733806),(1500,792357796324581029851909455904),(1517,123158188490785),(1522,11806479223652350337056),(1523,114859759342597481028821024),(1524,1747432393037717551),(1526,13429788193594314203180),(1527,1819489987075645487),(1529,120409073991837),(1537,120411087610010),(1540,70730204160208885702017159),(1544,1013430876330262673),(1545,136352395329696),(1548,8597119600884155211944),(1551,12550750355),(1553,93468018196519),(1557,74962293200712710368125126),(1574,76472638732920062094139546),(1583,128107467563142),(1584,119311374540934),(1590,76170370280882236046180384),(1591,1008906378531954727),(1592,15033565217),(1594,123158188392481),(1600,1013430325232271517),(1603,17531121683048928624328710),(1608,1008919579114192929),(1609,120410080764051),(1617,1135026963334570077),(1624,2454461274770835405505767825530886),(1625,128104447197230),(1628,13355960682152842616874),(1629,1139544862251368620),(1632,70730204092622452745166912),(1635,1121502421430042769),(1639,139104060317896),(1647,139104932954293),(1651,8043744300267545518226),(1652,12765628834750780792858),(1654,1008926176184057889),(1656,97318255845422),(1658,990912328974688403),(1661,1135035757280256099),(1662,136354474958935),(1664,113809051148334),(1670,1139531116342124698),(1673,8634058125027780444298),(1674,9298280541963685331113),(1680,12886081569),(1681,157235464634394),(1683,1085497266998477000),(1686,1080994218401956011),(1689,15033884705),(1690,1135030261869674529),(1705,1135020364117237831),(1707,579421832738865784024302960774),(1708,96768433111086),(1722,9298240005718076661856),(1731,842273747176341672),(1734,18438258805648117498970122),(1735,9150404784419448447030),(1756,15033958433),(1758,1761394),(1760,132503030833198),(1764,8265123242997524987979),(1769,824256598410469415),(1770,1396163716999208998),(1783,1837537373954220104),(1785,11544100917),(1786,309521279994284988099239247912),(1788,102816619405459),(1800,1013430327044595917),(1801,213858702778378),(1811,1085491219214500000),(1815,136902151151776),(1833,139104396083376),(1846,9298276025712023183453),(1861,9150404794861318774800),(1863,25390246441301327309316143),(1868,981902378725490711),(1869,27506161791550352840015878),(1872,119857237680263),(1888,13208386729564038422575),(1900,129205167022126),(1901,10469777441),(1902,8302021240799134081227),(1906,9298275991627162722397),(1908,9298239962829606887517),(1914,9298240005716868702286),(1921,1058470170803527819),(1930,1499250),(1945,12886179873),(1957,132504104607790),(1958,2039922),(1964,12765664862997775466522),(1967,1117021358502338659),(1968,132503030800430),(1970,307042983687456023622700843014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546415 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x389a088c99d1729 0x1ee2097c3df04ca 0x244c0124015802a 0x11e1808046804b) (w 0x3600a85ef0019 0x6ea00acd5712b9 0x18da0abc6a11ba6 0xc343df416785c6)) (q (w 0x7e404741758c2a 0x4bc690408f868a 0x6ee1d786a8825f 0x71643188310f56) (w 0xd5a10fc5f50839 0x13aa112c0690e12 0x32116c8651aa6 0x307c00442418536))) (q (q (w 0x3476c82e10302 0x11f442c82b08303 0x7940c08005056a 0x341708ed90a9a) (w 0x346de80228303 0x1622122c7bd0487 0x41c0ef805d06c2 0x4d45db8d5902b6)) (q (w 0x3476c82c30d1e 0x41e0c082450f7a 0x41c05e85a3103d 0x1b4c069833c820f) (w 0x2f6c00682d7067e 0x41c16b8ed917e6 0x3b641584107801a 0x11e411d4245801a)))) (q (q (q (w 0x3b640b7835b0366 0x7dc4ee41b3801a 0x9143ab8b59040e 0x340e887c9067e) (w 0x65c2a78d5906b6 0x65410781e50a9a 0x340838ed905c2 0x6ca083c1071e2a)) (q (w 0xd6c1b682e11e2a 0x6047a64195801a 0x41e08385ef020e 0x27742ea8d231065) (w 0x33c406381190392 0x115c15982ed0176 0x1bc3e28189035e 0x32ea063c00d0046))) (q (q (w 0xac460f81818bd6 0x31e00680c70932 0x2c4c25c8a690a29 0x15043d54197801a) (w 0xe841cb82170682 0x18fc24584f50e8a 0x23ec4c5861f189a 0x3412a833f0e3e)) (q (w 0xe7c30f89aa835f 0x2418e8d0103aa 0x6ce006810d01c2 0x18141b782cb15f1) (w 0x2e0c2b3861b059e 0x21a43f0885f1116 0x1cd419f86d30ffe 0x7465841c98802))))) (q (q (q (q (w 0x1b0c2da81cd0a1e 0x1fec42d885510ee 0xc0c19281c9035e 0x65c0d988fb1316) (w 0x1de43ab8255085a 0x10044e18735067e 0x1ef41c381890c42 0xe2444f80c702e6)) (q (w 0x190a0cbc00d020e 0x343447d86d10c3e 0x3406f8b130972 0x6ce0e88706835f) (w 0x7265d788ef0939 0x159c2a780e50c7d 0x1cdc2da40e582e6 0xcfc07281cd8ef2))) (q (q (w 0x2df2072c62100da 0x2c4c25c8d0d160e 0x75600680df0a6a 0x227c063819701c9) (w 0x340c481070712 0x2f6c0d781d481cb 0xe2444f80c701ca 0x96461140e5820e)) (q (w 0x15243fe879d0e3a 0x19c3d041978502 0x356412c81d10206 0x207c38e813708fe) (w 0x246a033c8211046 0x19c1878b21032e 0x1b4c03487cd0f6a 0x2f6c2008735067e)))) (q (q (q (w 0x341c4889f018e 0x153c47085e880cf 0x18343394197801a 0x8344cf8a5103d2) (w 0x1d5c28c801d032e 0x140c20089c3067e 0x114c0ff401d8f9a 0x2e0c2678125059e)) (q (w 0x1f84590888b0c36 0x743ff883310d2 0xcfc38f86d3039a 0x1ef424c84010e6a) (w 0x2fcc5ed862100da 0x3945f98067001a 0x41c1c4889f018e 0x864060401d801a))) (q (q (w 0x19e00680df1626 0xc141cf89bd0475 0x140c3028a770682 0x4340b984010e6a) (w 0x1e2443840c1801a 0x113c31d880281cb 0x39406087c10966 0x3060b9833f0e3e)) (q (w 0x155c2ac851f0a49 0x142455f8b83043a 0x21ac445858d0ace 0x1ed406087ff10d2) (w 0x1c7c3e387c500ce 0x100439a833f0ef2 0x3060b983dd12b6 0x219404a89850db5)))))) (q (q (q (q (q (w 0xcfc3bc87fd10c6 0x4960378254812b 0x72440140c18182 0x1c7c28187891766) (w 0x270c1c4889f067e 0x174a0cbc0b50802 0x1ffc419886b11de 0x227c19f871f032e)) (q (w 0x39443441978712 0x394087819681cb 0x1f1c3e280670f6a 0x159a033c0c102e6) (w 0x7440cd40c19aea 0x4dc23f8d5904b2 0x1d5c3e487cd0e3a 0x3962008735067e))) (q (q (w 0x321a0cdcbf30019 0x40c146807d053e 0x29dc33d8011033a 0x1d5c28185190e3a) (w 0x1cd41c4889f067e 0x460cb82410802 0x874454845315c9 0x8fc2678abf1706)) (q (w 0x21ac445858d0a12 0x1c7c00887ff1066 0x100439a833f0f06 0x2eba008c3dd12b6) (w 0x4441b88691dca 0x3940cd87b5021e 0xcfc38f87c70f8a 0x46083801d00ce)))) (q (q (q (w 0x1f043c48b871005 0x1f1c00ec389113e 0x442f68023020e 0x4403287c9001a) (w 0x1d5405d82b480cf 0x19c0b987b9001a 0xe2444f85ed0f82 0x1f3a033c01100ca)) (q (w 0x384c3b540e58f12 0x2ec1f3841f0d56 0x18141a084870902 0xbc281848b082a) (w 0x200c41c892f175e 0xe2444f833f0e3e 0xf744ad84010de6 0xad400641978f12))) (q (q (w 0x9645c384da833b 0x1ec24388730916 0xcfc38f85410682 0x2f6c3e08389113e) (w 0x2b3401281730f8e 0x4408385ed00ce 0x743e44025801a 0x41c3e381730bda)) (q (w 0x215200ec0250022 0x1e2404d40c18182 0x9400e87c90f8e 0x760b98067020e) (w 0x32012c2310019 0x3b6400641af8466 0x53e0a7800c8393 0x32070c0e10019))))) (q (q (q (q (w 0xab400640df81be 0x35e06b800c839b 0x320f4c2b10019 0xacc00641ff856e) (w 0x61e1208186840f 0x8aa106c241045d 0x9040c142178482 0x876493800c8307)) (q (w 0x320c4c1890019 0x8dc006410d821a 0x8be4e0800c8457 0x32118cc1f0019) (w 0x90464341338266 0x50e0a1800c8467 0x320a4c1490019 0x904584414d829a))) (q (q (w 0x8ee4b8800c846f 0x2d3a11fcb590019 0x9046c642458482 0x92e649800c848f) (w 0xb520adc15b0019 0x90406a424f8482 0x99e5c5800c81ab 0x32135c8e50019)) (q (w 0x36c006417d82fa 0x9b6187800c81b7 0x320c2c1850019 0x179c006426f9e06) (w 0xa0e18f800c84e7 0x3202ec05d0019 0x25a40064287968a 0xa2e470800c8513)))) (q (q (q (w 0x320c9c1930019 0x9042fb4235846a 0x6a60d4800c8523 0x32048c0910019) (w 0xb0c0064293867a 0xa5e15c800c852b 0x3214cccf50019 0x70c006429b9626)) (q (w 0x71e0e3800c8387 0x320c6c18d0019 0x1324006429d8b66 0xa8e326800c8543) (w 0x32152cc810019 0x1a3c00642a78d12 0x88e111800c8553 0x320efc1df0019))) (q (q (w 0x904000416f82de 0x7960f2800c8003 0x320f3c1e70019 0x8c0064017802e) (w 0x7ee0fd800c8047 0x32045c08b0019 0x7f400641f383e6 0x83e107800c83fb)) (q (w 0x32155c9290019 0x14d400642ad937a 0xace17d800c8563 0x3215acd870019) (w 0x90401d400d9bf2 0x20e12080828077 0x20fa08bc241022d 0x217c4188ac30bda))))))) (q (q (q (q (q (q (w 0x41c20086f310aa 0x9a120c01d0022 0x1fd42c1812d04f6 0x2ebc27a86e31032) (w 0x116c245844d0892 0x54c2f687c10866 0x15541a08cdf026a 0x159c302854f0aa6)) (q (w 0x5cc19f871f0a06 0x11c120818900ce 0x259a023c01d0022 0xc3405d843b07ce) (w 0x17b43e08755015a 0x1f2402387fb105e 0x1a43848389113e 0x740868011020e))) (q (q (w 0x89c06a8102808f 0x119c07580df016e 0xd341c4889f0be2 0x9fc0f640d58c0a) (w 0x2ee45198be70226 0x156406a87e11dd2 0x20cc435888b0ace 0x1b4c0cb87ff1046)) (q (w 0x11c060833f0f06 0x442fc81070482 0x4600e817300ce 0x1e241a082b10135) (w 0x1f243e38bdb0a82 0x19c08381730022 0x760b081348023 0x1fc04086790b5d)))) (q (q (q (w 0xfc0ce40478146 0x440cd8bdb0183 0x80c321401180ce 0x12e447d8d0d1a5a) (w 0x75a033c0df0536 0x36c1538185143a 0x7d414e40d581be 0x20a075c1fb029e)) (q (w 0x21ac5908755015a 0x227c3ff882310d2 0x7dc0ee40838712 0x4b66de80f08227) (w 0x19c0cd41618022 0x19e03780231e66 0x26a06ac0d51db5 0x26e53c87c90426))) (q (q (w 0x19c3dc822101aa 0x1f1408381610022 0xf9c67e87e88023 0x1ed2033c10d12ce) (w 0x1d24110806701be 0x4408387c5021e 0x1643f2401182c2 0x66c08782091a6a)) (q (w 0x36e403787c50046 0x460b087b90022 0x4402cc0651b71 0x17d400b401182c2) (w 0x442d187c480cf 0x22008c0110bde 0xe8404e40d581c2 0xc741fe839d090a))))) (q (q (q (q (w 0x3867b081d6813b 0xd54181809d04a9 0x27668089d30662 0x24542278b3b106d) (w 0x16a2083c7c10fd2 0x58633c88031b1e 0x81a0cbcf4b12c5 0x2a8418141d7807e)) (q (w 0x776680899d13a6 0x11141ca839103e1 0x259c1f182551682 0x2640d7824b045e) (w 0x43400881fb153e 0x7b60e481d7039a 0x440eb81cd013a 0x215436180b6813b))) (q (q (w 0xe840298078816f 0x6cc27a81290ae2 0x237425a804b0916 0x5ac0b4813103aa) (w 0xcfc38f810d000a 0x3d7c2e18cfa8097 0x256c2d782150096 0x259c1f383dd0c66)) (q (w 0x5ac0b480b7013a 0x440f981ed000a 0x86408681c902e6 0x20ba025c1d7039a) (w 0x1d2408387fb0b7e 0x259c6de83e70f82 0x12c0a7818501c2 0x72408681d7039a)))) (q (q (q (w 0x36e2025c0c10022 0x36e203cc0110326 0x12c04ec10909da 0x1e4078404b8022) (w 0xe7203cc04b0bda 0x7744ce8cf118c2 0x23ec0ac8c030c1e 0xf4a060c5ed1332)) (q (w 0x95c05b812b01e6 0xe4c0e182070432 0x166c09a83a116be 0x5cc02b81f31a2a) (w 0x1f1a05bcf4d033a 0x33c419883410a82 0xc042bc8049016e 0x5cc060811105fe))) (q (q (w 0x1e42f681f3033a 0x12c02b80071e9a 0xac3dc40498022 0x17b43e080490176) (w 0x19463a402b8096 0x4402580570056 0x259c04c82068057 0x3d342f68133083a)) (q (w 0x1e4015804b0093 0x2dc05d864a816f 0xac02585ed0f82 0x2f6c06f8048816f) (w 0x1e401580b700ca 0xb84107402b8096 0x72402e8273038e 0x56c6e082b48093)))))) (q (q (q (q (q (w 0x1260e4817b0092 0xac025c06702f9 0xd94125841c80bb 0x3562032c4b5021a) (w 0x1242fa8065052e 0x25940a3827680cb 0x8ac143807992c6 0x62408685f5083a)) (q (w 0x2de03285ef0092 0x8643618adf10b9 0x1f340ff8d5903f2 0xf744ad8065016e) (w 0x81a024c0490bde 0x37047b08065847e 0x4402e8f150092 0x2f6c03d40118056))) (q (q (w 0xe2444f80bd01be 0x1452008c02b0022 0x126103802b835e 0x7ec02ec2830312) (w 0x340460481ea80f7 0xa0c099807b016f 0x1c1c3de407b8022 0x7441c4889f018e)) (q (w 0x22a060c28300f6 0x3040848bdb098e 0x4cc03d8cf11a26 0xa0c1c4889f018e) (w 0x7ea03dc19d0022 0x53410381890056 0x4403d813305c2 0xac00281808057)))) (q (q (q (w 0xb840a682070312 0x674008807b0266 0x5cc07287c68057 0x256c10382190b1a) (w 0xac17081e507ba 0x1ee3c488028057 0x672045c11d0b15 0xc64246402b8056)) (q (w 0xc1418e87c1089e 0x18840fe8d0112ba 0x1f340e487c902de 0x36c08981848183) (w 0x31e1218bdb18ea 0x1ea409b81d1023d 0x207c4048291004e 0x3043fd88571236))) (q (q (w 0xac06382430022 0x178414740c1833a 0x1fcc40c881d0062 0x1a437a833f0e3e) (w 0x9f416940c7816a 0x44c3ce87a70f46 0x152419f871f0712 0x2d40fe8185018e)) (q (w 0x443e4833f0486 0x107a05ac0c10056 0xbc0188baf02fe 0x20044a5883710a2) (w 0x1c7c37a80b510d2 0xcfc034806d113e 0x30431080110712 0x12843cc402f8392))))) (q (q (q (q (w 0x8843e38c9119da 0xac0088243005e 0x6743e281c90182 0x2edc05b81fc805f) (w 0x44018c2a7026a 0x1b60e4818902de 0x31b43c788750ff1 0x1f0404187cd089e)) (q (w 0xbc015806d1b7a 0x724018406d8022 0x8843dc809b0312 0xbc015801100da) (w 0xc60ce87c502de 0x1c7c015809f0479 0xc4008802f067e 0x1af421c87be8057))) (q (q (w 0x884260822100de 0x72403487090056 0x1f140ce80310022 0xda017c03f0057) (w 0xbc018c7b90176 0x3404604402b8056 0x7a4118814f03b6 0x1fe465c87f4805f)) (q (w 0x1b64d0814c806f 0x20e416845f1099 0x26e17083ef00da 0x107c38a8f591d31) (w 0xa0c05d87c100d2 0xb840e4854d0682 0x2d610c8206813f 0x123c3fe87f914b6)))) (q (q (q (w 0x27c1ee895b0f82 0x27e7a685ed007e 0x30603681330299 0x140c10380d10c09) (w 0x5cc1ee895b1062 0x27c01540c7833a 0x1ce4544409f8022 0xea01ace13006a)) (q (w 0x3bd438540d188ee 0x39605d828281c3 0xae0158059013d 0x1d5452d80bb0169) (w 0x1fec7a685ed0f82 0xf451b40599092 0x6a41458135003a 0x167200ec1c90aca))) (q (q (w 0xf67a581e7007a 0x8440da849f0035 0xb44166891710fe 0xa4c02d86d50dae) (w 0x214c40e85c30502 0x39423a401b8ff2 0x8443c1870d0682 0x6c3e785c30922)) (q (w 0x15342a781ef007a 0x7cc00e82e10a8e 0x20a200dc1c90f9a 0x19fc38f87030332) (w 0x36f43e0844f0566 0x2ec0f9801d0326 0x1f3400d87c3033a 0xf6008802b0392)))))))) (q (q (q (q (q (q (q (w 0x1f0430981510e51 0xf440184911b7a 0x6c0ce80bb0f86 0x4401581f3003a) (w 0x197200dc1c90f9a 0x334226837f0626 0x2eb421d84710192 0x1c143e183ef1eb2)) (q (w 0xacc34086831256 0x26dc2a68341015a 0x17b43e087b90392 0x1f14008801b1e9a) (w 0x64c1298c748037 0x760e4802b0036 0x77a01ec2e10181 0x13c0aa805304d6))) (q (q (w 0x64c00d8bdb18ea 0x440e4801d007a 0x5cc2b3401b8056 0x1f1c72981430a9e) (w 0x6c7a58243003b 0x38c729404f8056 0x744136817300a7 0xe241408ab50db2)) (q (w 0x16e428884b103a 0x2ad40e880530f8d 0x14e3e681730f7a 0x1ef4140876f04d9) (w 0x349a029c0530f9a 0x153c1a08b97199e 0x10044e1853b0a7e 0x3260f1852e813f)))) (q (q (q (w 0x9b41428245048e 0x1b6458c809f02e6 0x1fcc3ce80e90712 0x14c3fe88010cf2) (w 0x6c027825500ae 0xa0406540538056 0x2e9204fc851103a 0x36c0768d0113a6)) (q (w 0x245424982e68197 0x123c071c7d10ff2 0x14c6de87c10196 0x3e43e2802b0022) (w 0x3d2c4b2838280a7 0x147c6f7873c8197 0x170c58c83b91556 0x1e9c55a861b0a06))) (q (q (w 0x21444258853103a 0xcfc3bc83890db2 0x93a072c4010e6a 0x6d42e182510bfe) (w 0x22644b1851702a6 0x2ad430d81d10346 0x1b643de80ed8502 0x39419f87790712)) (q (w 0x32c3e681f300ae 0x63c44c40e583e6 0x39401540f183e6 0x396008801b00a6) (w 0x1b645f28b190cd9 0x156422a84530dca 0x10241da83890fe6 0x1e74065818b0eda))))) (q (q (q (q (w 0x1ff440087f91006 0xac0f9805701ca 0x396008801b00a6 0x14c01581f30195) (w 0x184c3e040f38036 0x2dc06d8ca31b7a 0x1c7c3de8ab503a2 0x5bc07987cd067e)) (q (w 0x394008801b00a6 0x1b6458c8aaa816f 0x1154229865b0dca 0x10241da83890fe6) (w 0x1e74111876d0922 0x2dc40087f91006 0x6c029802b00ae 0x293c1c140b78022))) (q (q (w 0xcb401a828c81b7 0x20a463680e90812 0x15f440e8821042a 0xd62008735070e) (w 0x74457c8d151be5 0x15f45638027034e 0x98c0d380c881cb 0x159c302834701ca)) (q (w 0x100439a85f90afa 0x219428183dd12b6 0x3261c486d90ada 0x14bc013827b048d) (w 0x3240b980f103a2 0x1ecc281856d01d2 0xe2436c81f310ca 0xdec60c83968193)))) (q (q (q (w 0x7cc44c859b0af2 0x2a43f1406380c6 0x9fc1468103008e 0x744297802705a2) (w 0x10245f383a100c6 0x1b6402b80c90922 0xcfc3c18389113e 0xd43e183dd12b6)) (q (w 0x2dc06d85f90022 0xac0f9801b00a6 0x7446fa852e806b 0x57c5f383a100c6) (w 0x1fcc07784910812 0x1ff43fc86791006 0x1b643c18735006a 0x441c4833f0802))) (q (q (w 0x14c05b80db0bf2 0x3d3401581f30036 0x31d201ac7c5016e 0x15c01a810909da) (w 0x13c40e40358056 0x68411940478022 0x32e43a785f108ee 0x208410a83491982)) (q (w 0x227c02387f31032 0x4420089c30712 0x1fe2023c01b006a 0x74015404f80b6) (w 0x134745401d8036 0x11c02780270c1a 0x740e88f4b04ca 0x441c4889f0056)))))) (q (q (q (q (q (w 0x1fe200ec01b006a 0x2c0c2734027813e 0x1fd426783490bc2 0x1c7c3e087fd1002) (w 0x2e1c03486f5067e 0x1c24083802707d2 0x1f041c48069113e 0x4400e8dbd0486)) (q (w 0x2aaa00ec01b006a 0x186c28185d31706 0x20b4428884b10a6 0x1c7c1c486d90ff2) (w 0x9e2008735067e 0xe2436c81f301d9 0xea023c33f0ef2 0x10142f8874f07ea))) (q (q (w 0x39b441b88631ebe 0x270c1c4889f008e 0x60a023c0270802 0x174c266819f0d3e) (w 0x200c6c780370e9e 0x11c3fe88010fea 0x7cc06587bd004e 0xcfc38f8389113e)) (q (w 0x7401584011386 0x9e00d80350022 0x36f43e08b8701c5 0xe2444f84ed0116) (w 0x4e201bc33f0e3e 0x174c03085f10e9e 0x209c3f98819103a 0x1c7c1c4889f1052)))) (q (q (q (w 0x8344604047867e 0x2aac35980a3027a 0x186c2e98be5051a 0x1b64416885110a6) (w 0xcfc38f83890d82 0x11dc0d58116809b 0x20e41a485e1099e 0x1c7c1c486c110ca)) (q (w 0x198c3b6404f867e 0x2ad430d81a3009e 0x13e1c486d90502 0x101420783a71d35) (w 0x17c43a785e119d2 0x20dc431876d0812 0x13402788711cda 0xcfc38f8389113e))) (q (q (w 0xfe2026c0690e2a 0x1db423b8a29089e 0x200c1a485e1099e 0x1ff440087f90fea) (w 0x1c7c01b8047009a 0x4400e8027067e 0x1f1400d80350056 0x1f045c387f8803b)) (q (w 0x2652013c389113e 0x31c2f087e91552 0x1c7c01383ef019a 0x2e405d8709067e) (w 0x1c541c4889f0f82 0x16442a402780d2 0xe2444f85ed004e 0x9e7a683dd12b6))))) (q (q (q (q (w 0x219452f850301a1 0x227c3a784011386 0x9c00e40378712 0x27400d80350022) (w 0x19c00f401b8056 0x69415581e8803b 0x72400d8067003f 0x4417080c105c2)) (q (w 0x1f72013c01b1e2a 0x19c004800d0bfe 0x142c0ff402b9092 0x296c10c802b021a) (w 0xf744ad85f5107a 0x2d2015c8551092 0x8845ed8a5b04d6 0x7442488550056))) (q (q (w 0x2f403383dd12b6 0x7600d8011004e 0x20ea015c1c5107d 0xd641687a70376) (w 0x11e40c83d71055 0x1b941bf83ed0809 0x133c23b866b0cba 0x11c1a485e10e9e)) (q (w 0xe2444f802b006a 0x2c2fa833f0e3e 0x31d405e8345011e 0x442d187cd011e) (w 0x74013801b017a 0xec188852a8057 0x49c11084770e9e 0x216c3618dc9105e)))) (q (q (q (w 0x270c015884910aa 0x741c48401113e 0x6c78a8011004e 0x4d2008c01b0bde) (w 0x1ac222401b8436 0xa6476e877d062e 0x9540088403055a 0x121200ec19d03f6)) (q (w 0xc741ce80ff11ee 0x340412a83311dba 0x7ea00ec011003a 0x4cc0ce81c91302) (w 0x42013c01d04aa 0x72420e802b817e 0x1400e8133033a 0x2eac181401d804e))) (q (q (w 0x72c242402791fe 0x340401340358952 0x141c6de80eb1c22 0xd40038195033a) (w 0x43407540278022 0x741418507033a 0x259c1008206806b 0x9c14180350006)) (q (w 0xe64552401d803a 0xd61e68229142e 0x7ec680831d0085 0xa0c12a803500ba) (w 0x208201ac011003a 0xc84409403b8d6a 0x2a7c09a83e3088a 0x27ec10381af0132))))))) (q (q (q (q (q (q (w 0x7ec024822904aa 0x4340c480110506 0x11e0c082068087 0x5b422280a105a5) (w 0x216447c84bb0636 0x8a412a89fb040e 0xe240218005008e 0x4400e8283006a)) (q (w 0x17fc3e140358312 0x214c3c4884a8087 0x126280841e808f 0x1361e387b50186) (w 0x1f041f78b8702c1 0xf744ad80691232 0x1ec0388104809f 0x1a448c804d012a))) (q (q (w 0x5cc00887c9008e 0x5cc3e48047009e 0x13600e8283006a 0x317c2bc844114e9) (w 0x45467881490b36 0xf340468c2b1a02 0x4400e8283009a 0x1f42026c0350312)) (q (w 0x2b40ba404f80e2 0xac3e083ef02c2 0xf744ad80690e12 0xd43e48047009a) (w 0x14e00e828302e6 0x48c44c805f1965 0x15e2768f4b032e 0x22644b181651159)))) (q (q (q (w 0x34c26a8a7480b3 0x28641ef868b0f22 0x16428b852d0f9a 0x6cc008889912c6) (w 0x7ec02980570076 0xd4086818902e6 0xa0c02684011386 0x2132029c01d0022)) (q (w 0x49c4314047808e 0xdc05f87c1060e 0x5cc07080470016 0x10c02740578506) (w 0x4840348919020a 0x1c1c01d404389da 0x81a01dc4011386 0x7444b1813102d6))) (q (q (w 0x1402b80430076 0x62401a804d00a6 0x4400e828302e6 0x4200ec12d033a) (w 0x7600e80bb0092 0xa0a01acea10029 0x7201dc01d0062 0x3145214043824a)) (q (w 0x13608482a28093 0x19443b384ef055d 0x3ccc027c06f0212 0x7401d8027009a) (w 0x290a013c0430022 0x3dc01a405381be 0x1bc17883a919e2 0x4408480c500a6))))) (q (q (q (q (w 0x31414a8053005e 0x13a017c1090022 0x9c0178f3301be 0x74008816f0086) (w 0x42409740278076 0xd606f8f32805f 0x2b469081010441 0x13e79987b90442)) (q (w 0x9c00e8011009a 0x25c07d404d8086 0x97412d8a43140e 0x73403a83a905de) (w 0x14e03781090312 0x14c1548a1d05e1 0x141c00e81090022 0x13c02680430076))) (q (q (w 0x76008801d004e 0x6e0c48e2f0035 0x672013c0f90039 0x814070403b82e6) (w 0xf6c5214043808e 0xa9427f84fb0efa 0x2884521404d8212 0x118c468877d1e66)) (q (w 0x13608482a5009a 0x42401080730091 0x126008801d004e 0x1ae200dc01b0339) (w 0x29402a8a7305ba 0x270c05787c90112 0x27bc425404f8802 0x2ec2f28987109a)))) (q (q (q (w 0x1bc02780230036 0x122c27f83a10442 0x1a438a810909f6 0xba00dc33f0eae) (w 0xf400d81f301b6 0x74013804d0092 0x223c317401b8022 0x111c46886bd044a)) (q (w 0x4400e801b009a 0x9c03782210212 0x7a00dc01d1e9a 0x4400c8f1505c2) (w 0x99a00ec1c90036 0xa0c00d80110032 0x644dc806c8033 0x66141801d0036))) (q (q (w 0x6a00ec04b0035 0x5f400d401f8bde 0xf61528f32804f 0x9c002841d1e29) (w 0x74015801b021a 0x872002c19d0032 0x6c10380250a2a 0x42a013c1890032)) (q (w 0x88402180fd024e 0x11c07080690e12 0xdc3c487c68087 0x2c00c801b1e2a) (w 0x38402182070556 0x4340138f15008e 0x6400e801102e6 0x674002801b0f92)))))) (q (q (q (q (q (w 0x59a002c01b0bde 0x12ec0b8863d0b1e 0x394c40981bd0026 0x8fc155827104ea) (w 0x8a4103802507c6 0x6c00880051e2a 0x9da009c10d0312 0x4647b081350476)) (q (w 0x1074049822b00f2 0x6c78a802b12ce 0x20fa013c10d0312 0x153c2b3884b024e) (w 0x18c421483a10b36 0x941f185f50f9a 0x4c01382070432 0x3c541ee895b02e6))) (q (q (w 0x6400e801b000a 0x1600d85ef033a 0x29d443184471121 0x4e2a785770ace) (w 0x4c31f877f00c1 0x17043e481730176 0x140c480191976 0x4e00d8f150022)) (q (w 0x2ec05e80350205 0x6c0348919000a 0x35c3ea8102803b 0x19c00a81fb04b2) (w 0x2ec00c801b017a 0x40a00ac10d000a 0x7401580150086 0x2ec00880691232)))) (q (q (q (w 0x4c00c800502e6 0xfa009c01b1e2a 0x4400980bd005e 0x7a4009c01b000a) (w 0x760128514802b 0xa8400c801303d2 0x6c78a80110036 0x5e41828946804f)) (q (w 0x19c3e480090082 0x76c09b87cd0036 0x100439a8013000a 0xae00d80150456) (w 0x297a017c03f0009 0x26c7ac810b131e 0x88401a80830c62 0x864015802f00de))) (q (q (w 0x1c5439a895b002a 0x44034840107ba 0x1405d801b017a 0x6c78a80270032) (w 0x8ac1f180448023 0x4c0088015004a 0x1600f80050036 0x2172008c34d0cd1)) (q (w 0x1ee2009c85307ae 0x6740b980050b7a 0x5041b78f64802b 0x23f40e085670c0a) (w 0xdd404240198802 0x412487850472 0x3c2754001810e 0x40c14f80010282))))) (q (q (q (q (w 0x1e0c0348919051a 0x147c1ee895b0b56 0xcfc3bc84010e6a 0x57433585268003) (w 0x1440df800f0656 0xfc00a401b89d6 0x964d98658803f 0x7a013c1d50335)) (q (w 0x334058402b8f2a 0xb2c12f402f80fa 0x9a43ca4035850a 0x13c201bc005003e) (w 0xdc3e440018002 0xfe2f7801e806f 0xa7c00c81b90035 0xe24486807d0a06))) (q (q (w 0x10e0c381c08083 0x11603f80810c65 0x238c1d08a3700c9 0x14a41a0817303a2) (w 0x1446989a9004a 0x17147474047831a 0x11c3e740498b8e 0x4c4288404785c2)) (q (w 0x20e4012856500ca 0xdc00f818d008e 0x102012c2e1007e 0x137443185e303a6) (w 0x87a020c38900c2 0x2ec14483450006 0xc44275400380c2 0x76400c813b12fe)))) (q (q (q (w 0x178c14f803503a6 0xc42a86c30fba 0x1f41c486d9004e 0xe02084dd00c2) (w 0x1240bb802f1711 0x2c10382190bc6 0x9841a2814b099e 0xf744ad806911b6)) (q (w 0x18405d838909ba 0x212401d8cb88017 0x272c001800b10aa 0x10403080bb07fe) (w 0x106c1a084248007 0x58c256820b0c8e 0x13c2005c229014e 0x20ec28186a308d6))) (q (q (w 0x20ea013c145107e 0x212a017c83f15ea 0x49c26c80ab0022 0x19b43a98bed005e) (w 0x76401385c717de 0x1a437a85e303a6 0x1f41c483ff1396 0x1d0400284dd00c2)) (q (w 0xa24001800b0bea 0x18405d80690dea 0xe002857d0082 0x13ac11683110161) (w 0x74c14f80190372 0xc43285e30a06 0x98426e806100fa 0xe00283890afa))))))))) (q (q (q (q (q (q (w 0x3c2d585c712fd 0x6e40ff84eb0432 0x74c0ec801902e6 0x178c05d807d053e) (w 0x24641c4828d0206 0x140c1ee895b00d2 0x9400188371062 0x1401b857d003e)) (q (w 0x46a001c02b007e 0x2952005c07d061a 0xfdc17c84110abe 0x1bfc3568217131e) (w 0x74c0ec8bef17d2 0x3e36c8be50bc6 0x1a437a82610016 0x1f41c483dd12b6))) (q (q (w 0x10a005c4dd00c2 0x74c5f4813b0d32 0x1d3c008c90d0bc6 0x1f43e68be50016) (w 0x24642be84dd00c2 0x141c486d900d2 0x14340d6400b8a6e 0x85c4c785ab085e)) (q (w 0xb4356800f0382 0x178c0088be9019a 0x243403489190206 0xf744ad833f0ef2) (w 0x1141c486d917ca 0x20dc2ee800f851a 0x15f413085370016 0xc22005c621000a)))) (q (q (q (w 0xb3435885ab046e 0x50409d86690b92 0x178c14f81d30036 0xf744ad88631ebe) (w 0x18403e8389121a 0x140c000401189ba 0x44000c5c3001e 0x3c0008836801f)) (q (w 0xfc01580030016 0x15f400f8261000a 0xaac1034003806e 0x1e00380d5000e) (w 0x55a005c35f04dd 0x7a40b980090122 0x1e543e482ab000a 0xb840058389121a))) (q (q (w 0x9a442b400f80ce 0xa8400e82348023 0x6e13480048033 0x213444580e710d5) (w 0x6400d88691082 0x1c2fa802b0022 0xfc00780050b46 0xc033801f0006)) (q (w 0x4c438400f803e 0x92c0044011908e 0x4e005801706b6 0x21443f280c31eb1) (w 0x25247ac4019908a 0x27e200dc849107a 0xf3401481b70ae6 0x3400c83450036))))) (q (q (q (q (w 0x234c2b283410012 0x5c00580bd000a 0x1f32004c2e10bea 0x43e7400b807e) (w 0x4c3ca80090016 0x15f413080050bea 0x1a438a82e1001e 0x600f8003007e)) (q (w 0x2605e8b75103d 0x8d2005c5f5003d 0x214452d821909f2 0xf744ad8863108a) (w 0x341a287c4801b 0x39c41e400d802e 0xe41a286c31092 0x5c004800d0022))) (q (q (w 0x8c4673819c8013 0x6c455384c30322 0x101c2cb82fd13ca 0x30ac62f832318c2) (w 0x5c0038009079a 0x1400780010016 0x601f8003003e 0x38bc1788ad118e1)) (q (w 0xc400a40038212 0x3ccc00040078002 0x42401e8db88013 0x1c05e800b8002) (w 0xe840598d32801b 0xc3400687c3071a 0x88400380bd0f7e 0x36e400040078002)))) (q (q (q (w 0x4246638002801b 0x31bc38e885a8007 0x1d6400187b5021e 0xf7439980bd0f8e) (w 0x1f345cf8ec08007 0x1ccc00180dd0f8e 0xcc06f87c907ba 0x8c3dc82e1002a)) (q (w 0x424002800b017a 0xe003800100de 0x111c269848b1821 0x1c5438481090ece) (w 0x1f0c690822100d2 0x4003800d0012 0x2ec03b40038006 0x400180bd002a))) (q (q (w 0xfbc1a080ce8007 0x12bc19987c31406 0x13f479989f30916 0xf4400688d90042) (w 0x88403781091a42 0x2600380030002 0x1f0c16280bb0029 0x2b4223848b01ea)) (q (w 0xf3446c80d909fa 0x2405e87750f72 0x88408480070006 0xe7a680018002) (w 0x1e0008f15003d 0x1409f81cf1ba9 0x93406987b90442 0x478a80071b72)))))) (q (w 0x5cc13c81e08013 0xbc415482ef03a2 0x1bc35e81090002 0x2f400387b9027e) (w 0x42460980050012 0x18009000e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h12 h31 h51 h55 h59 h61 h76 h79 h94 h95 h123 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546415 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4048,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1222,Z2102,Z3087⟩,⟨(R u1 Z421 1),Z1401,(R (R Z2323 u111 111) u125 125),Z3462⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1739 98),(R Z2487 u128 128),Z3706⟩,⟨Z1043,(R u98 Z1943 98),Z2872,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1242,(R u98 Z2152 98),Z3177⟩,⟨Z512,Z1455,Z2344,Z3538⟩,⟨Z819,(R (R Z1795 u97 97) u115 115),(R u51 Z2656 51),Z3759⟩,⟨(R u18 Z1083 18),Z2011,Z2912,Z3903⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1285 u81 81),(R u123 Z2204 123),(R (R Z3228 u94 94) u125 125)⟩,⟨(R u15 Z621 15),Z1504,Z2370,Z3579⟩,⟨(R u51 Z936 51),Z1852,Z2733,Z3801⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2039,Z2965,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z350 u79 79),Z4159,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1341,Z2261,Z3319⟩,⟨Z663,(R Z1628 u31 31),Z2446,Z3635⟩,⟨(R u82 Z997 82),Z1898,(R Z2778 u50 50),Z3832⟩,⟨Z1192,Z2058,Z3007,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4054,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1226,(R Z2114 u97 97),(R Z3094 u59 59)⟩,⟨(R u65 Z437 65),(R Z1418 u12 12),(R (R Z2328 u111 111) u125 125),Z3467⟩,⟨Z777,(R u51 Z1752 51),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),Z3722⟩,⟨Z1051,(R Z1979 u55 55),(R Z2881 u55 55),Z3880⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4078,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1254,(R u98 Z2160 98),Z3196⟩,⟨(R u15 Z529 15),(R (R Z1471 u31 31) u61 61),Z2356,Z3543⟩,⟨(R (R Z826 u76 76) u79 79),(R u34 Z1801 34),Z2690,Z3764⟩,⟨(R u82 Z1103 82),Z2017,(R (R Z2933 u59 59) u61 61),Z3909⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1293 18),Z2224,(R u63 Z3265 63)⟩,⟨(R u15 Z631 15),Z1510,Z2377,Z3593⟩,⟨Z949,Z1866,(R (R Z2750 u119 119) u125 125),Z3808⟩,⟨(R (R Z1177 u95 95) u119 119),Z2043,Z2972,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨Z381,Z4163,Z381,Z381⟩,(R (R Z1363 u31 31) u59 59),Z2281,Z3325⟩,⟨(R Z670 u79 79),Z1649,Z2458,Z3644⟩,⟨(R u82 Z1008 82),Z1905,Z2783,Z3840⟩,⟨Z1200,Z2065,(R Z3016 u114 114),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1231,(R u34 Z2122 34),(R u123 Z3101 123)⟩,⟨(R u65 Z446 65),Z1425,Z2332,Z3493⟩,⟨(R u15 Z785 15),(R u51 Z1765 51),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3737⟩,⟨Z1064,Z1985,Z2898,Z3884⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4109,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1262,Z2179,(R Z3200 u61 61)⟩,⟨(R Z536 u12 12),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2361,Z3560⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R (R Z2695 u114 114) u115 115),Z3786⟩,⟨(R u82 Z1115 82),Z2021,(R u123 Z2940 123),Z3916⟩⟩,⟨⟨⟨Z330,Z4131,Z330,Z330⟩,(R u18 Z1306 18),Z2231,(R u63 Z3269 63)⟩,⟨Z637,Z1515,(R u63 (R u15 Z2392 15) 63),Z3613⟩,⟨(R (R Z967 u81 81) u115 115),(R Z1874 u33 33),Z2755,Z3816⟩,⟨Z1182,Z2047,(R Z2989 u50 50),Z3944⟩⟩,⟨⟨⟨Z399,Z4167,Z399,Z399⟩,(R u123 Z1371 123),(R Z2297 u61 61),Z3335⟩,⟨Z712,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2474,Z3683⟩,⟨Z1021,(R u34 Z1916 34),Z2794,Z3847⟩,⟨Z1211,Z2077,(R u127 (R u123 Z3056 123) 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4067,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1235,(R u34 Z2134 34),Z3111⟩,⟨(R u65 Z452 65),(R Z1444 u76 76),Z2339,Z3517⟩,⟨Z792,Z1779,(R u51 Z2652 51),Z3745⟩,⟨(R Z1072 u81 81),(R Z2006 u111 111),(R (R Z2907 u119 119) u128 128),Z3896⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4113,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,(R Z2195 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1499 u95 95) u125 125),Z2365,Z3574⟩,⟨Z922,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3793⟩,⟨Z1130,Z2029,(R u123 Z2953 123),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨Z342,Z4138,Z342,Z342⟩,(R u82 Z1323 82),Z2252,(R u63 Z3273 63)⟩,⟨Z651,Z1617,(R u63 Z2399 63),Z3619⟩,⟨(R u18 Z974 18),Z1886,Z2762,Z3828⟩,⟨Z1187,Z2054,Z2997,Z3950⟩⟩,⟨⟨Z403,Z1394,Z2307,Z3397⟩,⟨(R Z722 u94 94),(R u34 Z1723 34),(R Z2483 u111 111),Z3691⟩,⟨Z1032,(R u98 Z1936 98),(R Z2804 u114 114),Z3858⟩,⟨Z1215,(R Z2088 u33 33),Z3071,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4049,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1223,Z2103,Z3091⟩,⟨(R u1 Z423 1),Z1403,(R Z2324 u111 111),Z3463⟩,⟨(R (R u15 (R Z748 u7 7) 15) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u51 Z2499 51),Z3718⟩,⟨(R Z1044 u17 17),(R u98 Z1948 98),Z2875,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,(R u98 Z2154 98),Z3193⟩,⟨(R u15 Z524 15),Z1464,Z2345,Z3539⟩,⟨Z823,(R (R Z1796 u97 97) u115 115),Z2664,Z3760⟩,⟨(R u18 Z1087 18),Z2013,Z2920,Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4121,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1286 u81 81),(R u123 Z2210 123),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u15 Z622 15),Z1506,Z2371,Z3582⟩,⟨(R u51 Z937 51),Z1854,Z2736,Z3803⟩,⟨Z1156,Z2040,Z2966,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z351 u79 79),Z4160,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1343,Z2266,Z3321⟩,⟨Z664,(R Z1629 u31 31),Z2449,Z3639⟩,⟨(R u82 Z998 82),(R Z1900 u97 97),(R Z2779 u50 50),Z3833⟩,⟨Z1196,Z2059,Z3010,Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z4055,Z88,Z88⟩,Z1227,(R Z2115 u97 97),(R Z3096 u59 59)⟩,⟨(R u65 Z440 65),(R Z1420 u12 12),Z2329,Z3488⟩,⟨(R u15 Z779 15),(R u51 Z1754 51),(R u51 Z2597 51),Z3724⟩,⟨Z1053,(R (R Z1982 u7 7) u55 55),(R Z2883 u55 55),Z3881⟩⟩,⟨⟨⟨Z194,Z4103,Z194,Z194⟩,(R Z1256 u17 17),(R u98 Z2161 98),Z3197⟩,⟨(R u15 Z530 15),(R (R Z1473 u31 31) u61 61),Z2357,Z3546⟩,⟨(R (R Z828 u76 76) u79 79),(R u34 Z1802 34),Z2691,Z3771⟩,⟨(R u82 Z1108 82),Z2018,(R (R Z2934 u59 59) u61 61),Z3913⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4128,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1297 18),Z2226,(R u63 Z3266 63)⟩,⟨(R u15 Z632 15),Z1512,Z2380,Z3595⟩,⟨Z960,Z1867,(R Z2751 u125 125),Z3809⟩,⟨(R (R Z1179 u95 95) u119 119),Z2044,Z2977,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨Z387,Z4164,Z387,Z387⟩,(R (R Z1364 u31 31) u59 59),Z2283,Z3327⟩,⟨Z671,(R (R Z1653 u94 94) u95 95),Z2459,Z3651⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),Z2787,Z3842⟩,⟨Z1202,Z2067,(R u127 (R u123 Z3045 123) 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1232,(R u34 Z2125 34),(R u123 Z3105 123)⟩,⟨(R u65 Z447 65),Z1427,Z2333,Z3495⟩,⟨(R u15 Z786 15),(R u51 Z1766 51),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3738⟩,⟨Z1065,Z1988,Z2901,Z3885⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4110,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1267,Z2185,(R Z3201 u61 61)⟩,⟨Z558,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2362,Z3561⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R (R Z2696 u114 114) u115 115),Z3787⟩,⟨(R u82 Z1121 82),Z2025,(R u123 Z2942 123),Z3917⟩⟩,⟨⟨⟨Z332,Z4132,Z332,Z332⟩,Z1311,Z2235,(R u63 Z3270 63)⟩,⟨Z638,Z1516,(R u63 Z2394 63),Z3614⟩,⟨Z970,(R Z1877 u33 33),Z2756,Z3817⟩,⟨Z1184,Z2051,(R Z2990 u50 50),Z3945⟩⟩,⟨⟨Z400,(R u123 Z1376 123),(R Z2299 u61 61),Z3337⟩,⟨(R Z718 u94 94),(R (R Z1657 u95 95) u128 128),Z2476,Z3684⟩,⟨Z1023,(R u34 Z1917 34),Z2795,Z3848⟩,⟨Z1212,Z2080,(R u127 (R u123 Z3057 123) 127),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1236,(R u98 Z2145 98),Z3112⟩,⟨Z469,Z1447,Z2341,Z3521⟩,⟨Z793,Z1781,(R u51 Z2653 51),Z3749⟩,⟨(R Z1074 u81 81),(R (R Z2008 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z3900⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4114,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1280,(R Z2196 u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z618,Z1501,Z2367,Z3575⟩,⟨(R u51 Z924 51),(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3794⟩,⟨(R (R Z1151 u31 31) u55 55),Z2031,(R u123 Z2954 123),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨Z345,Z4139,Z345,Z345⟩,(R u82 Z1328 82),Z2254,(R u63 Z3274 63)⟩,⟨Z652,Z1618,(R u63 (R u15 Z2401 15) 63),Z3620⟩,⟨(R u18 Z981 18),Z1892,Z2767,Z3829⟩,⟨Z1189,Z2055,Z2998,Z3951⟩⟩,⟨⟨Z404,Z1395,Z2309,Z3427⟩,⟨(R Z723 u94 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2484 u111 111) u128 128),Z3692⟩,⟨Z1037,(R u98 Z1937 98),(R Z2805 u114 114),Z3860⟩,⟨Z1216,(R Z2089 u33 33),Z3082,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,Z2109,(R Z3092 u59 59)⟩,⟨(R u1 Z424 1),Z1407,(R (R Z2325 u111 111) u125 125),Z3464⟩,⟨(R (R u15 (R Z749 u7 7) 15) u31 31),Z1746,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3719⟩,⟨(R Z1046 u17 17),(R u98 Z1950 98),Z2878,Z3874⟩⟩,⟨⟨⟨Z139,Z4076,Z139,Z139⟩,Z1248,(R u98 Z2157 98),Z3194⟩,⟨(R u15 Z525 15),(R (R Z1469 u31 31) u61 61),Z2351,Z3540⟩,⟨(R (R Z824 u76 76) u79 79),Z1799,Z2665,Z3762⟩,⟨(R u18 Z1089 18),Z2014,Z2921,Z3907⟩⟩,⟨⟨⟨Z244,Z4122,Z244,Z244⟩,Z1288,(R Z2218 u111 111),(R u63 Z3235 63)⟩,⟨Z628,Z1507,Z2374,Z3589⟩,⟨(R Z938 u17 17),Z1855,(R (R Z2747 u119 119) u125 125),Z3805⟩,⟨Z1158,Z2041,Z2968,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨Z353,Z4161,Z353,Z353⟩,Z1344,(R Z2273 u76 76),Z3323⟩,⟨(R Z665 u79 79),(R Z1630 u31 31),Z2450,Z3641⟩,⟨(R u82 Z1000 82),(R Z1901 u97 97),Z2781,Z3835⟩,⟨Z1197,Z2060,(R Z3013 u114 114),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1228,Z2117,(R u123 Z3099 123)⟩,⟨(R u65 Z441 65),Z1421,Z2330,Z3489⟩,⟨(R u15 Z780 15),(R u51 Z1763 51),(R u51 Z2598 51),Z3733⟩,⟨Z1058,(R (R Z1983 u7 7) u55 55),(R Z2884 u55 55),Z3882⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4104,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1259 u17 17),Z2170,(R Z3198 u61 61)⟩,⟨(R u15 Z531 15),Z1490,Z2358,Z3553⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),Z2692,Z3773⟩,⟨(R u82 Z1109 82),Z2019,(R (R Z2935 u59 59) u61 61),Z3914⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4129,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1299 18),Z2228,(R u63 Z3267 63)⟩,⟨(R u15 Z633 15),Z1513,(R u63 Z2385 63),Z3596⟩,⟨(R (R Z965 u81 81) u115 115),Z1868,(R (R Z2752 u119 119) u125 125),Z3810⟩,⟨(R (R Z1180 u95 95) u119 119),Z2045,Z2978,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨Z388,Z4165,Z388,Z388⟩,(R (R Z1366 u31 31) u59 59),Z2285,Z3328⟩,⟨Z680,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2460,Z3670⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2788,Z3843⟩,⟨Z1205,Z2070,(R u127 (R u123 Z3050 123) 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1233,(R u34 Z2128 34),(R u123 Z3106 123)⟩,⟨(R u65 Z449 65),Z1433,Z2335,Z3496⟩,⟨(R u15 Z787 15),(R Z1768 u33 33),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3739⟩,⟨Z1069,Z1997,Z2904,Z3886⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4111,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1268,(R Z2191 u59 59),(R Z3202 u61 61)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2363,Z3564⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),(R (R Z2697 u114 114) u115 115),Z3789⟩,⟨(R Z1126 u94 94),Z2026,Z2947,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z333,Z4136,Z333,Z333⟩,(R u82 Z1316 82),Z2240,(R u63 Z3271 63)⟩,⟨Z643,Z1525,(R u63 Z2396 63),Z3615⟩,⟨(R u18 Z971 18),Z1880,Z2757,Z3823⟩,⟨Z1185,Z2052,(R Z2991 u50 50),Z3946⟩⟩,⟨⟨Z401,(R u123 Z1382 123),(R Z2300 u61 61),Z3339⟩,⟨Z719,(R (R Z1658 u94 94) u128 128),Z2479,Z3686⟩,⟨Z1025,(R u34 Z1922 34),Z2799,Z3849⟩,⟨Z1213,Z2083,(R u127 (R u123 Z3063 123) 127),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1239,(R u98 Z2148 98),Z3113⟩,⟨(R (R Z507 u66 66) u76 76),Z1452,Z2342,Z3524⟩,⟨Z817,Z1790,(R u51 Z2654 51),Z3756⟩,⟨(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),Z3901⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4115,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1282 u81 81),Z2198,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z619 15),Z1502,Z2368,Z3577⟩,⟨(R u51 Z926 51),(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3799⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2033,Z2958,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4140,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1329 82),Z2255,Z3317⟩,⟨Z653,Z1620,(R u63 (R u15 Z2402 15) 63),Z3632⟩,⟨(R u18 Z983 18),Z1893,Z2768,Z3830⟩,⟨Z1190,Z2056,Z3003,Z3952⟩⟩,⟨⟨(R u1 Z417 1),Z1398,Z2311,Z3445⟩,⟨(R u15 Z725 15),(R u98 Z1735 98),(R (R Z2485 u111 111) u128 128),Z3697⟩,⟨Z1038,(R u98 Z1938 98),Z2859,Z3861⟩,⟨Z1217,Z2091,Z3085,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4053,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1225,(R Z2112 u97 97),(R Z3093 u59 59)⟩,⟨(R u1 Z426 1),Z1412,(R (R Z2326 u111 111) u125 125),Z3465⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),Z1751,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),Z3721⟩,⟨(R Z1048 u17 17),Z1958,(R Z2880 u55 55),Z3875⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4077,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1251,(R u98 Z2158 98),Z3195⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),Z2354,Z3542⟩,⟨(R (R Z825 u76 76) u79 79),(R u34 Z1800 34),(R Z2673 u50 50),Z3763⟩,⟨(R u18 Z1094 18),Z2016,Z2922,Z3908⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4123,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1290 18),Z2223,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z630 15),Z1509,Z2375,Z3591⟩,⟨Z948,Z1860,(R (R Z2748 u119 119) u125 125),Z3806⟩,⟨Z1167,Z2042,Z2969,(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4162,(R Z377 u7 7),(R Z377 u7 7)⟩,Z1349,Z2276,Z3324⟩,⟨(R Z666 u79 79),(R Z1631 u31 31),Z2456,Z3642⟩,⟨(R u82 Z1007 82),(R Z1903 u97 97),Z2782,Z3837⟩,⟨Z1199,Z2064,(R Z3015 u114 114),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1229,(R u34 Z2119 34),(R u123 Z3100 123)⟩,⟨(R u65 Z443 65),Z1424,Z2331,Z3491⟩,⟨(R u15 Z781 15),Z1764,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3735⟩,⟨Z1063,(R (R Z1984 u7 7) u55 55),Z2897,Z3883⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4105,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1260 u17 17),Z2174,(R Z3199 u61 61)⟩,⟨Z532,(R (R Z1494 u94 94) u95 95),Z2359,Z3559⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R (R Z2694 u114 114) u115 115),Z3774⟩,⟨(R u82 Z1114 82),Z2020,(R (R Z2938 u59 59) u61 61),Z3915⟩⟩,⟨⟨⟨Z329,Z4130,Z329,Z329⟩,(R u18 Z1303 18),Z2229,(R u63 Z3268 63)⟩,⟨(R u15 Z634 15),Z1514,(R u63 Z2390 63),Z3602⟩,⟨(R (R Z966 u81 81) u115 115),Z1872,Z2753,Z3813⟩,⟨(R (R Z1181 u95 95) u119 119),Z2046,Z2981,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨Z396,Z4166,Z396,Z396⟩,(R (R Z1367 u31 31) u59 59),Z2294,Z3333⟩,⟨Z701,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2472,Z3680⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),Z2793,Z3845⟩,⟨Z1210,Z2076,(R u127 (R u123 Z3051 123) 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1234,(R u34 Z2131 34),(R u123 Z3107 123)⟩,⟨(R u65 Z450 65),Z1438,Z2337,Z3500⟩,⟨Z791,Z1777,Z2647,Z3741⟩,⟨(R Z1070 u81 81),(R (R Z2005 u111 111) u119 119),(R (R Z2906 u119 119) u128 128),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4112,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1273,(R Z2193 u59 59),Z3220⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1498 u94 94) u125 125),Z2364,Z3572⟩,⟨Z917,(R u98 Z1836 98),Z2700,Z3791⟩,⟨Z1129,Z2028,Z2948,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨Z336,Z4137,Z336,Z336⟩,(R u82 Z1322 82),Z2250,(R u63 Z3272 63)⟩,⟨Z650,Z1606,(R u63 (R u15 Z2398 15) 63),Z3616⟩,⟨(R u18 Z972 18),Z1881,Z2761,Z3826⟩,⟨Z1186,Z2053,Z2992,Z3949⟩⟩,⟨⟨Z402,(R Z1388 u95 95),(R Z2302 u61 61),Z3341⟩,⟨(R Z720 u94 94),(R u34 Z1719 34),(R (R Z2482 u111 111) u128 128),Z3689⟩,⟨Z1027,(R u98 Z1932 98),(R Z2802 u114 114),Z3854⟩,⟨Z1214,(R Z2086 u33 33),(R u123 (R Z3068 u115 115) 123),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1241,(R u98 Z2151 98),(R Z3123 u128 128)⟩,⟨(R (R Z509 u66 66) u76 76),Z1453,Z2343,Z3525⟩,⟨Z818,(R (R Z1793 u97 97) u115 115),(R u51 Z2655 51),Z3758⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R Z2911 u128 128),Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4119,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1283 u81 81),(R u123 Z2199 123),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z620 15),Z1503,Z2369,Z3578⟩,⟨(R u51 Z935 51),Z1850,(R (R Z2726 u55 55) u61 61),Z3800⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2034,(R Z2963 u125 125),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z348 u79 79),Z4158,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1337 u94 94),Z2257,Z3318⟩,⟨Z654,Z1623,Z2435,Z3633⟩,⟨(R u18 Z985 18),Z1894,(R Z2776 u50 50),Z3831⟩,⟨Z1191,Z2057,Z3004,Z3956⟩⟩,⟨⟨(R u1 Z420 1),Z1399,Z2320,Z3460⟩,⟨(R (R u15 (R Z745 u7 7) 15) u31 31),(R u98 Z1736 98),(R (R Z2486 u111 111) u128 128),Z3704⟩,⟨Z1039,(R u98 Z1942 98),Z2871,Z3866⟩,⟨Z1218,Z2096,Z3086,Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
