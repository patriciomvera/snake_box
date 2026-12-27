import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2400012 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 835619) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 15638077641) (lf 576522881958805552)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607917) (lf 1080978823360118928) (lf 4722911483303528431672)) (node (lf 118207768879239) (lf 35737953542169) (lf 136903761928345) (lf 3293449)) (node (lf 35736342749209) (lf 4362592303) (lf 65427854647335) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (lf 3020251149) (lf 8634004080183119200394) (lf 133605898215603)) (node (node (lf 927837190414786694) (lf 15369617486) (lf 927837190414786694) (lf 927837190414786694)) (lf 133602945179827) (lf 6241853525) (lf 8255266875)) (node (lf 119307280507029) (lf 136901614297241) (lf 6241820701) (lf 3260741)) (node (lf 106113677861009) (lf 869298094524989600) (lf 136905372803273) (lf 136349643374616))) (node (node (node (lf 110511187370119) (lf 128655075131446) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 14832738445) (lf 136905641320629)) (node (node (lf 7674638256168252850312) (lf 1876070) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058227) (lf 1761367) (lf 139104597409980)) (node (lf 17044376608779) (lf 4501284810151336230954) (lf 6376054863) (lf 3309929)) (node (lf 1417385) (lf 1745091) (lf 15772442827) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 16643981370) (lf 11476885643) (lf 11476885643)) (lf 35737416605713) (lf 7583965263) (lf 7986896999)) (node (node (lf 86321931657363) (lf 133056611369066) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957911) (lf 5973401673) (lf 8658067577)) (node (lf 121508719730843) (lf 35738221912093) (lf 106994141352965631956762658) (lf 95667175669776)) (node (lf 819750800901554310) (lf 118210990497927) (lf 139104396091565) (lf 16107044894)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 15638012041) (lf 16175145137)) (node (node (lf 43432789794827) (lf 1597542) (lf 43432789794827) (lf 43432789794827)) (lf 132503030800529) (lf 12470512450370236071954) (lf 136905641107641)) (node (lf 819738705199775878) (lf 66524816023577) (lf 14832787659) (lf 3260709)) (node (lf 4362346527) (lf 4228341791) (lf 531481387455791142) (lf 10201022488))) (node (node (node (lf 13355835527) (lf 128654538260526) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 6241787981) (lf 133605831098546)) (node (node (lf 2951695242168969052168) (lf 133054732320846) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1089970077883973778) (lf 6241820693) (lf 68727732019293)) (node (lf 119309428007063) (lf 106115288604825) (lf 12839492372788570325020) (lf 3211591)) (node (lf 319523) (lf 106115221553312) (lf 1080992018976014504) (lf 95667980976156))) (node (node (node (lf 900812294115631238) (lf 138550679928886) (lf 900812294115631238) (lf 900812294115631238)) (lf 279249018239107086) (lf 423382350740144198) (lf 139104933028021)) (node (node (lf 10134659219) (lf 16108003440) (lf 10134659219) (lf 10134659219)) (lf 12416622741) (lf 4353854988144777773078) (lf 1139544861982818492)) (node (lf 10537361555) (lf 1548349) (lf 6241853521) (lf 3277173)) (node (lf 1876141) (lf 1745101) (lf 62129722712109) (lf 11677319198))) (node (node (node (lf 86321394720907) (lf 113262583201856) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446929) (lf 5436448785) (lf 7986798647)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 101167352135846) (lf 8120901717) (lf 8658034801)) (node (lf 121506572181645) (lf 106115557138589) (lf 827491) (lf 13087408144)) (node (lf 3825606697) (lf 963883583311200390) (lf 9298226494919463764140) (lf 11678277678)))) (node (node (node (node (lf 1597579) (lf 16644333688) (lf 1597579) (lf 1597579)) (lf 129204227498123) (lf 12175328511995280900106) (lf 1990771)) (node (node (lf 96216999387275) (lf 16107724912) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 16309215443) (lf 136905573990584)) (node (lf 963870385950048390) (lf 106115288719541) (lf 14765670602) (lf 3244337)) (node (lf 2214830097) (lf 1581121) (lf 62129454243881) (lf 113259898847256))) (node (node (node (lf 7305658333200028598407) (lf 138550143057966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218155) (lf 14027432139) (lf 68727329415221)) (node (node (lf 97316510998665) (lf 15369683030) (lf 97316510998665) (lf 97316510998665)) (lf 4094074931) (lf 14295916693) (lf 4722929499901061333052)) (node (lf 6789122479188201341064) (lf 7084382990303170461848) (lf 14832738461) (lf 3277139)) (node (lf 1368227) (lf 811075) (lf 67627146371115) (lf 13087506460))) (node (node (node (lf 5033517067) (lf 13825065018) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 114912858300615) (lf 9298276040563618513076)) (node (node (lf 12013723795) (lf 16644874360) (lf 12013723795) (lf 12013723795)) (lf 16443154581) (lf 118211661586583) (lf 1056831)) (node (lf 3394471143134332141588) (lf 68723839311931) (lf 576512435524665424) (lf 3187075)) (node (lf 56628003282983) (lf 47834058006599) (lf 68727060930605) (lf 548894))) (node (node (node (lf 112710479093899) (lf 12885737536) (lf 112710479093899) (lf 112710479093899)) (lf 132503030849709) (lf 132505178595533) (lf 66528440393785)) (node (node (lf 30238650343447) (lf 138555109113976) (lf 30238650343447) (lf 30238650343447)) (lf 100617260679318) (lf 8120901657) (lf 8657969217)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 1876195) (lf 9664512016)) (node (lf 11342766217) (lf 5973352521) (lf 1925327) (lf 12885426211)))) (node (node (node (node (lf 1105927) (lf 105564793733166) (lf 1105927) (lf 1105927)) (lf 1053937981793255562) (lf 129206375243915) (lf 4501537041969656250418)) (node (node (lf 113811198713999) (lf 16644595832) (lf 113811198713999) (lf 113811198713999)) (lf 32439284424723) (lf 8929188018558074372242) (lf 8389615723)) (node (lf 3246879176145877778452) (lf 106115288719513) (lf 120960373571738) (lf 3350935)) (node (lf 4362346513) (lf 4722659250934311682080) (lf 66528037642281) (lf 10201382936))) (node (node (node (lf 84122371432583) (lf 113261912113206) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 14832771277) (lf 112434676543674628493180980)) (node (node (lf 6493974569610265067656) (lf 133055269191766) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 16443482325) (lf 139104664527037)) (node (lf 7969822190145161576584) (lf 67624059232307) (lf 1135028616360984732) (lf 3318163)) (node (lf 10773348927599370633250) (lf 1859779) (lf 15906726115) (lf 10469818396))) (node (node (node (lf 13624254603) (lf 835642) (lf 13624254603) (lf 13624254603)) (lf 62125695688745) (lf 936862535504150670) (lf 8121147507)) (node (node (lf 14161436819) (lf 16241279078) (lf 14161436819) (lf 14161436819)) (lf 4353710855362368126998) (lf 118761685827734) (lf 974943)) (node (lf 121506840682651) (lf 68723570860077) (lf 576512435256164384) (lf 83572547584016)) (node (lf 100617059377319) (lf 98530627489893313900199942) (lf 139104127639757) (lf 827422))) (node (node (node (lf 112711552966797) (lf 136352327729216) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783057) (lf 132505178579089) (lf 66528305946681)) (node (lf 47832447049751) (lf 35737953558553) (lf 136903762043081) (lf 3227907)) (node (lf 18144022421519) (lf 1135012671898681516) (lf 65427989127267) (lf 136349106503696)) (node (lf 15637815465) (lf 14564270279) (lf 1974385) (lf 13825761358))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335398) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 14027399305) (lf 576522881690370096)) (node (node (lf 43432789811215) (lf 14362894422) (lf 43432789811215) (lf 43432789811215)) (lf 132503030833297) (lf 1080978823360086160) (lf 4722911483302723125304)) (node (lf 118209782161559) (lf 66524816023605) (lf 1117012018962530504) (lf 3178789)) (node (lf 2214846489) (lf 4362592287) (lf 531481937547378758) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 11677769774) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 1679437) (lf 134156727894226)) (node (node (lf 927837190347636870) (lf 13825261646) (lf 927837190347636870) (lf 927837190347636870)) (lf 133602945163411) (lf 7852466261) (lf 13946297033705831350330)) (node (lf 88520954929289) (lf 106115288703129) (lf 8389369933) (lf 3293509)) (node (lf 88521156264080) (lf 106115490054320) (lf 136905372803241) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (lf 279249568330498086) (lf 15906480269) (lf 139104664576213)) (node (node (lf 7674638256168252833928) (lf 15704342629) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170901) (lf 65426915254343) (lf 139104597278908)) (node (lf 32437673631771) (lf 4501284810151336230938) (lf 6376054815) (lf 3342697)) (node (lf 1482921) (lf 1679561) (lf 1062978719843958954) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 16912449594) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 5436465169) (lf 7986896983)) (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 101717107859607) (lf 8120901719) (lf 8658067569)) (node (lf 121506840682645) (lf 68723839311917) (lf 106994141370980030466244642) (lf 100065222246416)) (node (lf 1384489) (lf 118211393151111) (lf 132507057627309) (lf 16241279006)))) (node (node (node (node (lf 1597575) (lf 16241279011) (lf 1597575) (lf 1597575)) (lf 58827831894059) (lf 8560262142083443769480) (lf 132507057856721)) (node (node (lf 25840603750407) (lf 15704342595) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607889) (lf 14430150867) (lf 136904835801273)) (node (lf 963853893275631750) (lf 66524279021593) (lf 14832787611) (lf 3309861)) (node (lf 35736342732825) (lf 4228309039) (lf 1908841) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 7315529805) (lf 2007157)) (node (node (lf 97316511015053) (lf 136353267253326) (lf 97316511015053) (lf 97316511015053)) (lf 1089971177395601554) (lf 14564368595) (lf 68727329366109)) (node (lf 119307817394325) (lf 136902151184553) (lf 16980353237) (lf 3162443)) (node (lf 352291) (lf 581699) (lf 1117020815994978472) (lf 100066027552796))) (node (node (node (lf 900812294652502150) (lf 12885426234) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879702695) (lf 423382350740144142) (lf 136905641074869)) (node (node (lf 12013707411) (lf 16241279077) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 4353854988144777674774) (lf 1056891)) (node (lf 10537361547) (lf 35738222026805) (lf 6241853473) (lf 3309941)) (node (lf 1876149) (lf 1876181) (lf 68726792478797) (lf 12214255646))) (node (node (node (lf 95117487743115) (lf 117660629778496) (lf 95117487743115) (lf 95117487743115)) (lf 91882494649641645356941328) (lf 7583965257) (lf 7986667575)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167352135830) (lf 5973385241) (lf 1056889)) (node (lf 121508719730837) (lf 139101174472885) (lf 860261) (lf 113259361976336)) (node (lf 7046897705) (lf 1646665) (lf 1974507) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 783720904639398026) (lf 13893214411) (lf 4501537042520553046098)) (node (node (lf 113809185431691) (lf 16241279043) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 14430134419) (lf 1121530463204868280)) (node (lf 1253401) (lf 101717107974297) (lf 120960373571738) (lf 3211577)) (node (lf 4362346525) (lf 35738222010417) (lf 66527500755017) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 12214288438) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 14832738507) (lf 68727597867093)) (node (node (lf 114909770817677) (lf 14362132566) (lf 114909770817677) (lf 114909770817677)) (lf 7852171315) (lf 14832836821) (lf 4722929499901061201980)) (node (lf 7969714099905612644488) (lf 9150449853405433594024) (lf 16980353181) (lf 3342675)) (node (lf 1400995) (lf 1630403) (lf 549498535348551754) (lf 113260167282716))) (node (node (node (lf 9597722763) (lf 14362001466) (lf 9597722763) (lf 9597722763)) (lf 35737416622125) (lf 14027448523) (lf 9150688575524852891828)) (node (node (lf 14161207443) (lf 16913309820) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 118761685926086) (lf 1007735)) (node (lf 3394471143134332141580) (lf 33539064504349) (lf 423388948413939744) (lf 3219847)) (node (lf 56628540203047) (lf 56630151028807) (lf 110016824868412175078228012) (lf 1597470))) (node (node (node (lf 95118293082253) (lf 128655746220096) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 114912858316945) (lf 66528440295481)) (node (lf 47830836387863) (lf 1515577) (lf 103972048106303450790821912) (lf 1056833)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1908965) (lf 128652524994576)) (node (lf 15637749927) (lf 7047159881) (lf 1925295) (lf 12886237248)))) (node (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 15772278987) (lf 134706483716307)) (node (node (lf 113811198697611) (lf 16913031292) (lf 113811198697611) (lf 113811198697611)) (lf 63225878470707) (lf 5973385299) (lf 8389615675)) (node (lf 3246879176145877778440) (lf 136902151184567) (lf 14094516378) (lf 3178821)) (node (lf 88521223381137) (lf 4722659250934043246624) (lf 108807456308923179341512744) (lf 128653061865496))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 15906513101) (lf 112434676557187076642734132)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074901) (lf 14832803989) (lf 139104664395965)) (node (lf 7969822190145161560200) (lf 67624059232299) (lf 778327) (lf 3260771)) (node (lf 1384611) (lf 11953940565911115726914) (lf 15906726091) (lf 128653330300956))) (node (node (node (lf 10403045515) (lf 15704342586) (lf 10403045515) (lf 10403045515)) (lf 35737416622097) (lf 1712209) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 16643981414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4353710855362368028694) (lf 118211594469526) (lf 974911)) (node (lf 86322065875085) (lf 68723570860061) (lf 576511335744536608) (lf 85771570872336)) (node (lf 100616656707719) (lf 98531217785703672605851654) (lf 139104127639725) (lf 1875998))) (node (node (node (lf 918828891648401546) (lf 138551351017536) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607919) (lf 132505178546321) (lf 66527500640313)) (node (lf 100615582834835) (lf 66524816023607) (lf 119311441666201) (lf 3293443)) (node (lf 1318945) (lf 1135011022027194524) (lf 65427989127207) (lf 138548129792016)) (node (lf 12416524425) (lf 15638012103) (lf 62129722695761) (lf 14362001443))))) (node (node (node (node (node (lf 1138823) (lf 15704809578) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 15638143177) (lf 16175177961)) (node (node (lf 43433863553039) (lf 1876163) (lf 43433863553039) (lf 43433863553039)) (lf 106114751733905) (lf 1728595) (lf 136905641238745)) (node (lf 118209782145171) (lf 35737953443865) (lf 977398781112287384) (lf 3195173)) (node (lf 35736342749201) (lf 4228341815) (lf 531481937547378726) (lf 95667712540696))) (node (node (node (lf 10134610055) (lf 15369355310) (lf 10134610055) (lf 10134610055)) (lf 3288702989) (lf 6241755211) (lf 134156727894194)) (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 819754100241744018) (lf 5973385237) (lf 2072701)) (node (lf 119307817394327) (lf 136902151184565) (lf 6241755165) (lf 3342661)) (node (lf 105563922071704) (lf 106115490054304) (lf 136904835670185) (lf 10469228572))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 279249568330498062) (lf 8707854109071898132620) (lf 139104664576181)) (node (node (lf 1204243) (lf 15705350250) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 4353854988144777773126) (lf 139104060407996)) (node (lf 32437673615379) (lf 4501284810151336165402) (lf 6375989279) (lf 3244397)) (node (lf 1876137) (lf 1745097) (lf 1941613) (lf 286750))) (node (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 62127843434513) (lf 7986896951)) (node (node (lf 117108525703317) (lf 138554169589866) (lf 117108525703317) (lf 117108525703317)) (lf 100617327796375) (lf 5973401625) (lf 1056893)) (node (lf 121508719763613) (lf 68723839311901) (lf 1053967672365564066) (lf 9664151568)) (node (lf 3825541159) (lf 927851487757353094) (lf 9298240007368016167084) (lf 16643981342)))) (node (node (node (node (lf 1204363) (lf 16241680498) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 1663051) (lf 132507057660081)) (node (node (lf 43432789794823) (lf 15705071722) (lf 43432789794823) (lf 43432789794823)) (lf 8855301943827497320616) (lf 133605092925651) (lf 136905574121688)) (node (lf 963870386017198226) (lf 94298575369917379513745432) (lf 14832722075) (lf 3326245)) (node (lf 2214830105) (lf 4228309023) (lf 66528037642343) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 133052584837166) (lf 13355901063) (lf 13355901063)) (lf 12684992683) (lf 5436448781) (lf 68727597867123)) (node (node (lf 97317584773263) (lf 138552290541646) (lf 97317584773263) (lf 97317584773263)) (lf 1482805) (lf 14832804051) (lf 68726792364093)) (node (lf 101715094446217) (lf 136902151184537) (lf 14832803997) (lf 3244363)) (node (lf 417827) (lf 614467) (lf 1925227) (lf 10469457948))) (node (node (node (lf 2885804043) (lf 548922) (lf 2885804043) (lf 2885804043)) (lf 11745419407) (lf 423382350740111374) (lf 139104664330421)) (node (node (lf 14161191059) (lf 16242221170) (lf 14161191059) (lf 14161191059)) (lf 12685058197) (lf 4353854987594686316566) (lf 1056887)) (node (lf 85772310036618) (lf 35738222026797) (lf 6241787937) (lf 3342709)) (node (lf 1026919682631073954) (lf 1026937276964864194) (lf 68726792478765) (lf 475166))) (node (node (node (lf 112709673787531) (lf 12885729344) (lf 112709673787531) (lf 112709673787531)) (lf 106114751783085) (lf 5436416017) (lf 2039929)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 8120901705) (lf 8658034753)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 893029) (lf 117657408552976)) (node (lf 11879653543) (lf 5436416071) (lf 1974479) (lf 475171)))) (node (node (node (node (lf 1597587) (lf 100067235512366) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 15772262603) (lf 4501537042520553046066)) (node (node (lf 96216999387271) (lf 16241942642) (lf 96216999387271) (lf 96216999387271)) (lf 63225610018867) (lf 133605092909203) (lf 136904768684216)) (node (lf 48932092846089) (lf 136901614297269) (lf 14765670554) (lf 3277113)) (node (lf 2214797329) (lf 4722659250934311747632) (lf 66527500754985) (lf 10201374744))) (node (node (node (lf 9740205152083120300038) (lf 105565330604086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686285) (lf 15906480331) (lf 68727597867061)) (node (node (lf 114910844559501) (lf 128657222615126) (lf 114910844559501) (lf 114910844559501)) (lf 4094107701) (lf 16443449557) (lf 4722929499900524331068)) (node (lf 7969822190145161576596) (lf 9150418326558640242840) (lf 139103053717661) (lf 3277145)) (node (lf 1466531) (lf 1663171) (lf 549498535348551722) (lf 117658213859356))) (node (node (node (lf 10403029131) (lf 827450) (lf 10403029131) (lf 10403029131)) (lf 62125695688749) (lf 14027448519) (lf 9298262528114529304756)) (node (node (lf 12013756563) (lf 15704342630) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 972895731106496662) (lf 1007711)) (node (lf 88521223397525) (lf 68723570860085) (lf 576512435524665376) (lf 3244411)) (node (lf 56628003266567) (lf 56630687948871) (lf 139104396091627) (lf 13825064990))) (node (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 114912858284177) (lf 66528440164409)) (node (lf 47832447000599) (lf 35737953558581) (lf 136903762043093) (lf 3162371)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 1941733) (lf 131951059927056)) (node (lf 12416589993) (lf 5973286921) (lf 1695919) (lf 1597603)))) (node (node (node (node (lf 2617368583) (lf 13087653934) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 13893197963) (lf 134706483716275)) (node (node (lf 927820697673220230) (lf 117661569302606) (lf 927820697673220230) (lf 927820697673220230)) (lf 63225878437907) (lf 6241820755) (lf 8255332459)) (node (lf 84122774184073) (lf 101717107875993) (lf 1810525) (lf 3195205)) (node (lf 106113677893785) (lf 106115557105825) (lf 108807751456828358694338600) (lf 131951596797976))) (node (node (node (lf 110510650499207) (lf 15369420854) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 14027432077) (lf 139104933028083)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852236853) (lf 16443416725) (lf 139104127525053)) (node (lf 1269787) (lf 67624059232283) (lf 778319) (lf 3342691)) (node (lf 1417379) (lf 1646787) (lf 15906726059) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 16107044922) (lf 11476787339) (lf 11476787339)) (lf 62126769446959) (lf 5436465229) (lf 8121147479)) (node (node (lf 1220629) (lf 16912449638) (lf 1220629) (lf 1220629)) (lf 4353710854812276670486) (lf 1777753) (lf 778303)) (node (lf 103914386186389) (lf 35738221977629) (lf 1859683) (lf 9663922192)) (node (lf 100617059360903) (lf 118211393167559) (lf 130307900154029) (lf 835614))) (node (node (node (lf 918828892453707914) (lf 13825065027) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849681) (lf 1080978823360118984) (lf 4722911483303528562776)) (node (lf 118207768879251) (lf 66524279136297) (lf 136903762043033) (lf 3326211)) (node (lf 35736342749213) (lf 4362592315) (lf 57731273252903) (lf 85772107743256)) (node (lf 15637881001) (lf 13490512009) (lf 576522881959002192) (lf 14362632278))))) (node (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 14564270217) (lf 16175177905)) (node (node (lf 25840603750411) (lf 835651) (lf 25840603750411) (lf 25840603750411)) (lf 132504104607913) (lf 63227757764691) (lf 136905641238713)) (node (lf 118209782145159) (lf 66524816023593) (lf 1117012018828214424) (lf 3227941)) (node (lf 2214846481) (lf 4228341807) (lf 531481937547149350) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 11677777966) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 7315497035) (lf 134156727763122)) (node (node (lf 2951695242168969052172) (lf 131955220676686) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1089971177462849698) (lf 7852499029) (lf 68727732084797)) (node (lf 101715094462601) (lf 136901614280857) (lf 8389369885) (lf 3162439)) (node (lf 105563922038928) (lf 106115489988768) (lf 1117024664621449384) (lf 10940022812))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 279249568330465294) (lf 1695823) (lf 139104933028053)) (node (node (lf 5570453523) (lf 16107044965) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 3468384250458863616022) (lf 1139544861982818492)) (node (lf 32437673615371) (lf 4501284809600976371738) (lf 6376071249) (lf 3285391)) (node (lf 1482925) (lf 1876169) (lf 68727060930667) (lf 1335326))) (node (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 7583965261) (lf 7986798679)) (node (node (lf 954848893111279762) (lf 133057014022256) (lf 954848893111279762) (lf 954848893111279762)) (lf 828762948696850582) (lf 66526426882073) (lf 8658067521)) (node (lf 103914386137229) (lf 95509714816837451367415836) (lf 1089996469384528034) (lf 105562780467216)) (node (lf 7046766631) (lf 963880284776317062) (lf 8855504637150434525356) (lf 16912449566)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 12175202411205714526218) (lf 1085497268139327664)) (node (node (lf 43433863667727) (lf 16107044931) (lf 43433863667727) (lf 43433863667727)) (lf 8855234388183685070992) (lf 16309199059) (lf 136905574121656)) (node (lf 963870386017198214) (lf 94300641405253634983526424) (lf 14161633435) (lf 3162407)) (node (lf 35736342732817) (lf 4228243487) (lf 62129454243913) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (lf 11611234445) (lf 7315628109) (lf 68727329415253)) (node (node (lf 114910844559503) (lf 14362124374) (lf 114910844559503) (lf 114910844559503)) (lf 3825639475) (lf 16443416787) (lf 4722929499901061333084)) (node (lf 119309428007061) (lf 136901614182553) (lf 16980353229) (lf 3162451)) (node (lf 811043) (lf 680003) (lf 67627146567755) (lf 105563585773596))) (node (node (node (lf 5033287691) (lf 1597498) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 423381800648753166) (lf 9298276040563618513108)) (node (node (lf 10403111059) (lf 16643981413) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 119311441748119) (lf 1056863)) (node (lf 1286173) (lf 35738222026781) (lf 5973352481) (lf 3252619)) (node (lf 1368103) (lf 1630279) (lf 68727060930637) (lf 12885426206))) (node (node (node (lf 95118293049483) (lf 15369502784) (lf 95118293049483) (lf 95118293049483)) (lf 97318524526737) (lf 7583965201) (lf 66528440393833)) (node (node (lf 17044108140563) (lf 138554706460786) (lf 17044108140563) (lf 17044108140563)) (lf 101167352037526) (lf 5973286937) (lf 1056881)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 958565) (lf 15369109520)) (node (lf 12416524455) (lf 7047028807) (lf 1974447) (lf 1335354)))) (node (node (node (node (lf 873787397950750854) (lf 11677417518) (lf 873787397950750854) (lf 873787397950750854)) (lf 1053936882281627786) (lf 13758980235) (lf 4501537042520552914994)) (node (node (lf 113809185431687) (lf 16643981379) (lf 113809185431687) (lf 113809185431687)) (lf 63225878454323) (lf 16309182611) (lf 8389615731)) (node (lf 3246771085906328846344) (lf 106115288719529) (lf 14765605018) (lf 3277117)) (node (lf 4362346521) (lf 4722659250934311747616) (lf 66528037642313) (lf 15369175064))) (node (node (node (lf 9740205152083657170950) (lf 13087719478) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906250925) (lf 13758980237) (lf 112434528969722038816768052)) (node (node (lf 114910844690577) (lf 131955757547606) (lf 114910844690577) (lf 114910844690577)) (lf 3825639445) (lf 14564368533) (lf 139104664527069)) (node (lf 7969822186296669536392) (lf 9150449853405299277976) (lf 139103053652125) (lf 3244381)) (node (lf 1859747) (lf 1728707) (lf 549497984988561450) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 1876026) (lf 11476770955) (lf 11476770955)) (lf 35737416622121) (lf 13893198023) (lf 9298276040562678857908)) (node (node (lf 14161240211) (lf 16107044966) (lf 14161240211) (lf 14161240211)) (lf 4353710855362368127014) (lf 118761685926038) (lf 1007679)) (node (lf 103914654638235) (lf 33539064438813) (lf 576512435524599840) (lf 3342715)) (node (lf 88859811120682653817520134) (lf 47834057990151) (lf 132507057873101) (lf 14362001438))) (node (node (node (lf 112711552868493) (lf 133053792796736) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 132505178595473) (lf 66528306077753)) (node (lf 47830836371463) (lf 66524279136309) (lf 119311441764505) (lf 3187075)) (node (lf 8117414157133615890572) (lf 864795044384964764) (lf 2007269) (lf 133050571571216)) (node (lf 11879653513) (lf 14027399367) (lf 131957100495022) (lf 13825064995)))) (node (node (node (node (lf 10134560903) (lf 113261375242286) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 15772246155) (lf 134706483585203)) (node (node (lf 927837190414786698) (lf 13825253454) (lf 927837190414786698) (lf 927837190414786698)) (lf 100617462112403) (lf 7852433491) (lf 8255332411)) (node (lf 101715094462613) (lf 136901614297257) (lf 8389369941) (lf 3227973)) (node (lf 106113677893777) (lf 106115288670369) (lf 108807751488355205353373736) (lf 133051108442136))) (node (node (node (lf 92919001325703) (lf 12214648886) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488486540) (lf 15906611405) (lf 136905641320661)) (node (node (lf 7674638256168252850316) (lf 835685) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 9003002018649834406036) (lf 139104597410012)) (node (lf 17044376608787) (lf 67623924949035) (lf 778271) (lf 3211625)) (node (lf 1482915) (lf 1679555) (lf 130307900334283) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 16241279034) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 5436465225) (lf 8121147447)) (node (node (lf 46730922074131) (lf 131957099724906) (lf 46730922074131) (lf 46730922074131)) (lf 101717107957927) (lf 5973401685) (lf 576527830432333886)) (node (lf 103914386186381) (lf 68723839311925) (lf 63229100089443) (lf 10939924496)) (node (lf 783718705347707014) (lf 113812943986823) (lf 139104396091597) (lf 15704342558))) (node (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 941365585509941392) (lf 4722911483303528562744)) (node (lf 100615582834823) (lf 66524279136281) (lf 136903762026649) (lf 3350935)) (node (lf 2214846493) (lf 4362592311) (lf 65427854876711) (lf 10200793112)) (node (lf 15637749897) (lf 14564335817) (lf 576522881959002160) (lf 1876131))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2062479c49109a5 0x1d9a47ac25f04d2 0x23d647a876104ba 0x118447bc53d0891) (w 0xeac1d8858291f3 0x6a40d7858491f7 0x23fe1ff83cc91fb 0x912480c65b0b05)) (q (w 0x96c1cd49038102 0x241e0e98588920b 0x1634484c4f10f31 0x23a4278879c9217) (w 0x242648488da921b 0x141a487c2690735 0x13ec1e6491187fe 0x163432d867c9227))) (q (q (w 0xe041bf8814922b 0x246617d8680922f 0x62448dc53f0ab1 0x235c2378770923b) (w 0x24860f782ea923f 0xb5a491c65b0dbd 0x1612492c37f05f6 0x24a61748927839e)) (q (w 0xbaa495c41b0a21 0x10c447f492d85e6 0x11cc23a83cc925f 0x24ce22283cc9263) (w 0x131249ac2a305d5 0x1d3c3a24937879e 0x24e62e987070e8b 0xeec2e987450e3d)))) (q (q (q (w 0x1d160e982428ba7 0x1ef249dc25d0735 0xbcc340493d869e 0x250607682ea927f) (w 0x250e23781950ab1 0x22ca4a2c10109b1 0x22ea4a3c65b0cba 0x25264a388db0cce)) (q (w 0x252e32e866b108d 0x252c45d865f1075 0x196c32f883e9297 0x211c33488da929b) (w 0x16c28b494d929a 0x25461058244929f 0x180a4a9c7c90f9a 0x25561cd85590cf6))) (q (q (w 0x1ac24abc2cb0cad 0xd56370863506aa 0x256612c85990bfd 0x256e1fb83ff09b1) (w 0x257632d858d0b0d 0xf324afc58d0d05 0x11c61fb83e508e2 0x1b024b0c2bf0549)) (q (w 0xe5a4b1c22d0462 0x2596372818906a2 0x1a524b3c37102e5 0x18f4313496989fa) (w 0x25b61c1839892d7 0x25be43183711095 0x5a4b8c5a10d19 0x4c24b9c8830ffa))))) (q (q (q (q (w 0xdf41cc4975863a 0x25e614383a892ef 0x155a4bdc6f30f9d 0xe143e6497d8a7e) (w 0x5240a58016870b 0x2606379884a92ff 0x25fe42787ef12fd 0x260e409889b002d)) (q (w 0x1fce43387f3002d 0x1fbe42787ef002d 0xe941d4823306f5 0xeec37f8724930b) (w 0x8dc1d349878e1a 0x262e1b786c51313 0x263629784130a2d 0x1b02489c4f71225))) (q (q (w 0x72c2ba857706ee 0x17d440c498f8392 0x540a6499190d2 0x1ffc00b49938022) (w 0xed41db85108fff 0x15d42bb86be932b 0xdf41c487ce932f 0x20dc3f580169333)) (q (w 0x266e13683a68fd7 0xbec45d499d86de 0xf324cfc86b1076 0x138c42349a18a5e) (w 0x13f434849a39076 0x269e0f981cc934b 0x6e438987530e09 0x20c413681cc9353)))) (q (q (q (w 0x1aca4d5c8d31026 0x9cc41849ad8d2e 0x1ff40e649ab9356 0x1c6c1dd47fd9162) (w 0x15d42bb86c0935f 0x234c40981cc9363 0x214c32e88609027 0x1f5c32e87e49367)) (q (w 0x6e437f870c936b 0xeec15b87250dff 0x1c3620e8516856f 0x1a424dbc0d30a29) (w 0x19044d349b98c7a 0x6c434886950aee 0x15c42bb8624934f 0x26f624984d69377))) (q (q (w 0x26fe1d983b709b5 0xe8a4e0c38b1031 0x24e40dc49c384f6 0x271631e86249273) (w 0x271e418827b11d5 0x1f924e4c63d0d19 0x1bac43c49cb8dd6 0x1bac42349cd8de6)) (q (w 0x274614083a6939f 0x5ac07549d386de 0xf9a4eac2cd0976 0x3244ea43e78766) (w 0x1f241c4881693ab 0xe3c1c387cc93af 0x14424edc9d713b3 0xd3c3e149dd883a)))))) (q (q (q (q (q (w 0xd3c3dc49df86a2 0xd3c42f49e190b2 0xe043e449e38f7e 0xe3c40c49e58f9e) (w 0xe6a4f2c9e50706 0x26a418749e78706 0x207400b49a9919e 0x1fe400b49e98fd2)) (q (w 0x14fc3eb47f990fe 0x14fc3ee49eb8a76 0x1f8c2af87de93db 0x3aa4f8c53f13df) (w 0x14fc3ed49f38586 0x27de29f87c693eb 0x236a4fcc53102dd 0x15dc31149fb8dd6))) (q (q (w 0xe3c12349fd8ae2 0x77e0d881de93ff 0x280633386611171 0x21643ee81430f71) (w 0x1bbc37588e89407 0x15cc2bb868e940b 0x2084271882e940f 0xd6c10583449413)) (q (w 0x283627386809417 0x16d2507c29b0685 0x122c26a4a118b8e 0x7040e383329427) (w 0x285624286128667 0x185250bc4f10d01 0x7f42054a198536 0x287612882449437)))) (q (q (q (w 0x92250fc5750bd1 0x1d4437a4a218416 0x288e0dc80030e06 0x91a512c62d0fc9) (w 0x28943f34a2784a2 0x28a612d8244944b 0x1bd637b86f50005 0x1ad237bc2ff142d)) (q (w 0x8ac10b4a178b8e 0x28b625685389457 0xe8a517c55f0b6d 0x82c4174a3186f6) (w 0xbfc3404a3390c2 0x6dc2b88566946b 0x28de2e286b08acf 0x28e6237825f0c05))) (q (q (w 0x74c16b4a3b8d9e 0x14f429f87d4947b 0x1afa520c41b147f 0xd3c1cb4a438c56) (w 0x291e14d82d6948b 0x1dfa524c46f0c05 0xbec3e74a4b8a7e 0x293e29f87ca949b)) (q (w 0x912528c5c50c01 0x14ac4d04a5384be 0x1f4a52bc51114ab 0x27de4fb80170a7e) (w 0xb6252cc1d3048d 0x9ec3f04a5b81e2 0x297616286c284f7 0x297e30985c51485))))) (q (q (q (q (w 0xb6a530c53f0f91 0xf7452a42db81da 0x299629f87de94c7 0x299e36282cf0d7d) (w 0x1862534c5c50b65 0x12bc24c4a6b890a 0x29be14280b894db 0xe62306c60d0bcd)) (q (w 0x12e43624a718692 0xed41db851a94e7 0x1cbe3a8872e94eb 0x1caa53bc62b0d01) (w 0x103c38d872b8ea2 0x96c3ba440f8776 0x90412e871b9056 0x1c6e47a871a94f3))) (q (q (w 0x29ee36c86cf12bd 0xf3253ec5f110d1 0x124428d4a7f8826 0x2a0e2e386009503) (w 0x1eba490c92103bd 0x163433f4a8586b6 0xac01784da950f 0x2a2e25983cc9513)) (q (w 0x2a3621c895b09ae 0x2a3e013802f08b1 0x136a548c3f909ad 0x70419b4a9387c6) (w 0x2a5e2198514952b 0x195254cc20b1095 0x2a6e34686950596 0xd1a54ec2c106ed)))) (q (q (q (w 0x18b433f4a9f8522 0x2a8e116824e9543 0x2a962c581d30b09 0x17fa52fca5f0b65) (w 0xafc1984aa78b1a 0x1a440fe85a89553 0x9443014aab8d1a 0x248649082f0955b)) (q (w 0x1e0e3c78783002d 0xe9a22ac45509a5 0xe92557c3a9058e 0x2ac64b082a50582) (w 0x288a559c5f30ac9 0x195a14cc2930532 0x5b255ac6bb059e 0x5a55bc06f06da))) (q (q (w 0x7d419a41bb8376 0x180a19ac3a7074a 0x16344514ab98b1a 0x261e4c381b89577) (w 0x2af61d482330749 0xa3a55fc4b50d7d 0xea43478abd03f2 0x207c2a088209583)) (q (w 0x2b1631e86be9587 0x17b43b5825b103d 0x15c42b24ac78e36 0x2b2629e881e8acb) (w 0x2b2e37286f310f5 0x135a566c46f0ab1 0x105428b4acf8922 0x244c4a24ad18a5e))))))) (q (q (q (q (q (q (w 0x2b4e25c8622928b 0x25da56ac48f0a2a 0x1b2c1cb4ad7869e 0x13942aa4ad98dae) (w 0x1a3256dc6d50d96 0x1a4256ec5a509f2 0x136a56fc68d03fa 0x12444734a919522)) (q (w 0x110405e4ae18d3e 0x1b4c26444418872 0x14742aa4ae38daa 0x1244573c51115cb) (w 0x2a5e54b851a95d3 0x1b7a37bc65f0ded 0x50c1a24aeb8cb2 0x1444031842095db))) (q (q (w 0x187c3294aef8a2a 0x1bb41cb4af1858a 0x17a621f85e895e7 0x112a57ac6f10dbd) (w 0x171c2d94af788c2 0xff40254af98d32 0x7ee0fd8afb8046 0x156257ec19d0749)) (q (w 0x13c43414aff88c6 0x13942654b018b1a 0x248c4134b0381e6 0x163c23585fc960b) (w 0x2c2623085fc960f 0x112a585c0f50995 0x3e42654b0d88c6 0x2c4622f8558961f)))) (q (q (q (w 0xea2589c4f10aa9 0x7b40ef4b15850a 0x2c661b883a4962f 0x132a58dc1830f09) (w 0x149c2aa4b1d87aa 0x2c860678920963f 0x2c8e0ed831d05dd 0x1b7a392c7250775)) (q (w 0xe40984b258d36 0x245648a882a964f 0xe5a52dc38d14b5 0x16e43114b29832e) (w 0x2cb62d1868e9657 0x209a597c58d0b05 0xb426b4915922a 0x12e45954b3189a6))) (q (q (w 0x28d2595c5bb0a22 0x7f41d44a3589ce 0x2cd614383a29667 0x2cde59883e509a5) (w 0x154259cc4610c01 0x199c36f4b3b89ba 0x2cfe2c585fc967b 0x77a5a0c4dd0aa9)) (q (w 0x2d0e17482eb0056 0x1a525a2c0f30995 0x144259fc32f167e 0xf345a3c43f086a) (w 0x2cae412881d1656 0x2c225a4c3210f09 0xf542624b098dde 0x2d3629d84c49697))))) (q (q (q (q (w 0x1e143208b3f0399 0x2d3426e84e51556 0x17c440f846107aa 0x12142e288250fd2) (w 0x20ac41386671656 0x2d3e0bf8556967f 0x17742488b3f1041 0x176441886e50bae)) (q (w 0x2074595848f079a 0x17c440f4b3f904a 0x20bc2c68b0916a3 0xf342eb882b167e) (w 0x171440e8825091e 0xba22ebc8271656 0x11842a84b2b862e 0x2d4e06982ea967f))) (q (q (w 0x2d5632082a10c49 0x19ac2728b491029 0x1c7e38f83ba9693 0x2cee2308b3b166d) (w 0x3f458dcb1b0f91 0x1fa640e87e9002e 0x14dc3d4818d0aa9 0x2cea5abcac50a3a)) (q (w 0x14742f8881f1592 0x20741e684150a22 0x1b7a59dc82b104a 0xc841774b598cd2) (w 0x118429d855096b7 0x1b7c34d881696bb 0x2d8652a8ac496bf 0x1a545b1c1f30b51)))) (q (q (q (w 0x199c4ed8b5e96cb 0x2cec410853b104e 0x207a5b3c82b0dde 0x147426e85f116ba) (w 0x20c431e8ac51556 0x2cec410882516ce 0x2cee2eb882b0dde 0x134c26d81030a0d)) (q (w 0x1c8e39183ba96bb 0x2d9e23086e90aa1 0x14745b4c4150a21 0x2b2459b84dd16ce) (w 0x20741e685f1103e 0x2cec417882b104a 0x18a416286569593 0x2a241774b6b8c46))) (q (q (w 0x24061ea890096db 0x207c5618a0916cd 0x1054288851d0be2 0x209440e83cd1592) (w 0x2b0e59d882f1056 0x163432d86e90cf9 0x174e11385d29593 0x160c2c481e70b3d)) (q (w 0x167e0c487c883cf 0x2b0a59dc0830899 0x12cc2884ac38bd6 0x2d9e2f585c11556) (w 0x2d9a5b7c3d511f1 0x2b0c31f8623104a 0x2dc61ea858296cf 0x23e45b9c5eb1055)))))) (q (q (q (q (q (w 0x2cdc41083d516eb 0x1444206841b103e 0x12e425a8827103a 0x173c2fe4b779586) (w 0x2dee2e0851096f3 0x2ddc56184b30c46 0x20842c689009587 0x17ac40f8b371056)) (q (w 0x20bc413881d0be2 0x2ddc311855d16ce 0x14742ab49019586 0x2d9e1a483a29587) (w 0x20ba5bbc6e30dbd 0xf3c2264915922a 0x2dfe17c839a96fb 0x1a425c0cb3d104d))) (q (q (w 0xee42b34b838636 0x27ce06589f28acf 0xaa22b2c1b70ac9 0x6c40f042a9836a) (w 0x193e2bb864e83c3 0x1952329c5770ca5 0xecc1f446558aee 0x84e0d9821287d3)) (q (w 0x85a10ac1b30429 0xedc24c42178366 0xaae0da82aa8933 0x19421f2c3b307c9) (w 0x6d415346518aee 0xa960da82a4854f 0x195a4abc57712ad 0x6cc10c46578aee)))) (q (q (q (w 0x179e2ba85e68433 0x24ba210c3b50841 0x15cc2d3492f876a 0x16a62b985a88b4f) (w 0x16aa2f2c5750bc9 0x6d44b045ab8ae6 0x1c6e1c8871a92c3 0x28aa536c3b714d9)) (q (w 0x6dc5594a2b8366 0x2bc62bb8af09567 0x166a55ac4b91569 0x15bc31c459b8ad6) (w 0x2e16379891c8c73 0x10421aac69b06a9 0x15ac2ce4411875a 0x18ee2b7863a8b3b))) (q (q (w 0x122231bc56f0c6d 0x6a40eb43af875e 0xf6e1d583da83af 0x15821ecc3ab07b1) (w 0x6bc2b14489835e 0x158637586f6835f 0x2b1a2b1c5750c19 0x3fc591460d8722)) (q (w 0x250e37789428def 0x11c24acc6e912b1 0x6d455844718766 0x2b1e3778acc9563) (w 0x2a324d4c80f1351 0x1a6c5054a8d937e 0x254e4ed89529417 0xb624b2c38312c9))))) (q (q (q (q (w 0x14ec2654acd871a 0x2bb61c48aec8997 0x1562591c6f30aa9 0x151457f4b878a7a) (w 0x2c0e29f8b029713 0x2c3a5c5c6ef0bf9 0x151459d4b0f8cd6 0x2c063758b009677)) (q (w 0x2552585c4e51615 0x1bec00146ed8dda 0x1bf637e80028df7 0x6e2001c6f90005) (w 0x1c140dc46f98e06 0x1c1638381b88e07 0x6e2383c7090371 0x1c741dd41b98e16))) (q (q (w 0xeee39083ba8e13 0x1a8a385c7550d45 0x1d4439346a38eae 0x1c3e3a8870e8e3b) (w 0x1c22381c7530e05 0x1d3c00147098ea6 0x1c163a787048007 0x1cea38fc74f0e3d)) (q (w 0x1d1c38347218e8e 0xeee3a383ba8e0f 0x1bea380c7390e01 0x1ce439146fb8e72) (w 0x1bf638c86fc8e47 0x5a0d8c1b1002d 0x6dc00b41bf837e 0x6ce0d98016836f)))) (q (q (q (w 0x5a0dac1b5002d 0x1f1c00b41bd837a 0x1c9e40180168e33 0x5a39cc80d002d) (w 0x1e9c00b473b9012 0x1d3e40880168e8f 0x5a3a8c805002d 0x240e640178ebe)) (q (w 0x3e00781cc8013 0x732009c0130399 0xec424441cd8fea 0x6be1d881ae8913) (w 0x6ba244c5690911 0x22143ff41af8ad2 0x1d561dc85648ea7 0x2bc23abc5711565))) (q (q (w 0x15dc55a475f895e 0x6de1dc81b68f4f 0x158a0e6c8850399 0x1f4c38c45638876) (w 0x1c9e44487268e33 0x1cea39cc8950e71 0x1ec43a3473b9122 0x1d3e44c874e8e8f)) (q (w 0x5a3a8c88d0ea1 0x197c49240178ed2 0xe1e1c38a0a8ed3 0x2e223d8c53d15ed) (w 0x150c58747c7830e 0x1ffe32d8b008feb 0x2582401c66b1615 0x840ef480585c2)))))))) (q (q (q (q (q (q (q (w 0x3c00481b49013 0x20461f88986901b 0x164e2c98595130d 0x24822cac6870745) (w 0x25da442c00701a6 0x105c28b488d86a2 0x255607a84c8924b 0x18a2505c4ad15a5)) (q (w 0x2b32559c625095e 0xc241cb4ab581f2 0x20a457c882a95a7 0x2bde228851095e3) (w 0x2c06361823b0bcd 0xe9a1b1c3630dfd 0x244f44b0b86da 0x112a587c00f0026))) (q (q (w 0xbcc5b34b89881a 0x2e3e35086de971b 0x2e46082810713d1 0xa3c30f81ed05d1) (w 0xc6c1d48abd1582 0x3cc57186de9583 0x2e562af86129727 0x2094192832b161d)) (q (w 0x2e662e285fc972f 0x184a5cdc4af0d85 0x18b45644b9d8c56 0x2e8624284c4973f) (w 0x27a25d1c5ed103d 0x18c26b8b31019e 0xe6a5d2c5110a2a 0x1a7c36f4ba785e6)))) (q (q (q (w 0x2eae2e386b09753 0x2eb62e885cf130d 0xbcc33b8aad0751 0xe94119828e8cef) (w 0x19dc3414aad8752 0x2c0435f46778cfa 0x1afa5d8c647175f 0x10342884bb38c8e)) (q (w 0x121426b4bb5890a 0x221606c8884976f 0x2bf25dcc2cf0ca5 0xf3c26d4bbb8632) (w 0x2efe01484da977b 0x2ee635f8bb90d89 0x2c3a5e0c6430c45 0x64c5914b0f904a))) (q (q (w 0x2f1623185529787 0x14de29a85370799 0x2afa5e3c1ff0271 0x2f265dc8abf8966) (w 0x134a5e5c1970f09 0xe9a5e6c3cf090a 0xae431c4bcf8516 0x12343114bd18d06)) (q (w 0x2f4433e4bd38c86 0x2f5608184d897a3 0x2f5e15086450c49 0x14a25ecc17b0ab1) (w 0x3a294c71f0e6e 0x40426d473786d2 0x1124027841097b7 0x10dc05d4449889a))))) (q (q (q (q (w 0x1fa40808b1a886f 0x2c6e32d88268fd3 0x174a5eecb05105d 0x16342fe8603085e) (w 0x2f7e1e784d88ba7 0x16ce21784250b65 0x1d0a5d2c4911749 0x52c29c47438dfe)) (q (w 0x107c1e183c51502 0x84a5f0c4911202 0x52c5404be3845a 0x2f9e0818ace97cb) (w 0x205a5f4c5eb1051 0x2f744168beb8d3e 0x2fbe4f9813697db 0x15625f8c62b1591))) (q (q (w 0x1a8440b4bf388c2 0x2fde179839697eb 0x20a4288840d16e9 0x209c1ea88170d42) (w 0x2fa25bacbdd1042 0x20ac40b8be98d42 0x28245ba851d167e 0x209c1ea8ba117ba)) (q (w 0x28244108bdd0da6 0x118448d87c8967f 0x136c2f587e91056 0x1a84414890107f2) (w 0x11845b947e989ba 0x18c3f4881696e7 0x12445d285150a22 0x1fa659f8bdd17da)))) (q (q (q (w 0x20ac2308b4f0f91 0x20c429987a917d2 0x1fa440b851d0d36 0x38406d47e997ba) (w 0x145c06b8498967f 0x2dd633c86b2969f 0x2eb418382670729 0x1ad435986350c66)) (q (w 0x4e44ea813a97bb 0x3b45db49d5874a 0x2fa62068516976f 0x35c5f6c4210a2d) (w 0x2fe65778499001a 0x3aa5fdc2f30d05 0x2ff609c813b0192 0xf325ffc5270aad))) (q (q (w 0xea2600c5310a5a 0x198436f4c038516 0x155a603c827180b 0x301c4164c0988c2) (w 0x112439589ae980f 0x302e1f084d88893 0x1afa606c31b0745 0x103452f4c0f8bbe)) (q (w 0x297e28a8517090a 0xbc417782bf0551 0x20b45f58c069823 0x13e427a83cc97d7) (w 0x304e0308212980f 0x305628f84df0aa1 0x305e28084ff0799 0x23fa60cc32d0751)))))) (q (q (q (q (q (w 0x2a6a47fc4b30872 0x144254dc3c50b42 0xb1c5874b4f969e 0x307619686949837) (w 0x1b1260fc1490a29 0xc543474c2186e2 0x200c40a4c238c92 0x2c3c197831f0f0a)) (q (w 0x309e18a8690984b 0xb3c32a4c298c96 0x176c1ba86c49857 0x30be18f8694985b) (w 0x2062618c0430271 0xdd45874bcb9796 0x199c4134c3386e6 0x12444804c359042))) (q (q (w 0x209c333882109f2 0x134a61bc7e917d6 0x309a480c90107f6 0x2fdc1754c278c82) (w 0x2406248890097ef 0x209c5c886691029 0x2e942488be109ae 0x30e624b862897c3)) (q (w 0x2fac61b8be11869 0x20742eb8b6097c3 0x13e461a45d7904a 0x1a344808c34986f) (w 0x2f8431e85d7186e 0x2e2a480c7e917d6 0x2f862308b8b8b8e 0x178c61bc2830c1d)))) (q (q (q (w 0x30ee11d86c28bc7 0x1ea41b781931031 0x30f61638c33161e 0x155c61e8b990d81) (w 0x15943114b9988c2 0x310640e8685187f 0x1d8414485e3161d 0xa2622d84630c1e)) (q (w 0x246a621c52f1589 0x19041444c4589ba 0x3114230882b187e 0x1e143e481831882) (w 0x124460384fd168e 0x2fac61a8825103a 0x301a144c9010fd2 0x2cda61fc491168e))) (q (q (w 0x111c40e8c4187f6 0x10e41e64c4589a6 0x18a41708814988f 0x1a5441385650cd2) (w 0x207424884d7188a 0xa243f48beb186a 0x20c45af82899202 0x17645ab87849203)) (q (w 0x209440e8c0709fa 0x2fac48087e909ba 0x176c1638c2496af 0x154428e8ac50d86) (w 0x2dcc347882707aa 0x2d5c41085d7080a 0x24043f4863d09ba 0x30fc62145d797d6))))) (q (q (q (q (w 0x2e843114b57980e 0x2084413856507aa 0x240431e85d716ae 0x2fac412881d09ba) (w 0x2f2a144c2890fd2 0x175e5878b97064e 0x2e625b9c0730171 0x1a342c5869115be)) (q (w 0x24045f582890c7a 0x17843604b998fd2 0xf342ef8ac49743 0x188c5e5c48f14aa) (w 0x20ac2d085eb0aca 0x1a34412881d1732 0x2fac14489010c7a 0x8ec60d4b998fd2))) (q (q (w 0x2e6428e8ac50d86 0x240431e8adf0d22 0xa263f48beb0512 0x2d423f4cb591029) (w 0x7e42d449018512 0x1f260c187c896a3 0x160a207c051081d 0x191c5554b998abe)) (q (w 0x12bc1e64c1b878a 0x25c04989e8984b 0x30fe2d181de986b 0x184c30c82b30c75) (w 0x310e32383cc8567 0x1bfa622c5db0d81 0x12bc495426584ca 0x13944aa4c498972)))) (q (q (q (w 0x2ec65d883cc92ab 0x2ece52a8bb30799 0x312e1d481f70091 0xea2626cc010a2d) (w 0x18b44d64c4f8346 0x1ca6384872898a3 0x314e1b7836b161d 0x99e13182670dfd)) (q (w 0xe9262ac19f0749 0x1d2c31b4c578636 0x10c0ef46378e46 0x1364177813907c6) (w 0x13f40bd83210206 0x1fa462cc7c90f0a 0x1a64144881f104e 0x2e0441047e99052))) (q (q (w 0x154423787610fd2 0x240441486990aaa 0x1fa6417882b1062 0x1b0461a823d0175) (w 0x175c61e8409092a 0x1a3456f8aab0c46 0x1d8427e85650d22 0x1f2422d846f0f0a)) (q (w 0x20742aa855102f6 0x20ac144881f104a 0x20bc3f489010c7a 0x10cc54545d797d6) (w 0x14245808ac48867 0x1162580c63d0826 0x36461a8b01126e 0x199c3118625090a))))))) (q (q (q (q (q (q (w 0x11bc3b088270aca 0x175c410855108b6 0x20bc3f4863d1202 0x2fac144881f103a) (w 0x1f2457445d79056 0x40c5c88785083a 0x14523f4c289103e 0x2fd4582493781aa)) (q (w 0x207c2eb85f11052 0x128c31b45d78512 0x1ad43578467057a 0x125408284d6857b) (w 0x2ba631f86228947 0x2b0426b4b01891a 0x31643c288190206 0x167e0bd87c90b3e))) (q (q (w 0x167c2ab83f10579 0x20842f888290b8e 0x1b4c3348667102a 0x20ac308881b1046) (w 0x2d7c413882f09ba 0x2fac144881f1062 0xb8426c42bd8bae 0x19a41fd8625102a)) (q (w 0x20844138aab0aca 0x1a44412881d1692 0x2fac15e863d0d1a 0x240441785d709ba) (w 0xaf45fa86de857b 0x20c215ec9011052 0x167e15e8b1b16be 0x20744798a631749)))) (q (q (q (w 0x19b4504859f104a 0x207c2eb84dd057a 0x2e8a15ecbeb0512 0xaf615e859f8512) (w 0x103a2ebc2c10549 0x157c57885b5160e 0x1a5c144881b1046 0x209c414882b0b8e)) (q (w 0xaf4291851f1202 0x103e2cf8831105a 0x41c40a865f0dbd 0x301c4f4882f1526) (w 0x20a420981490d32 0x17c428889dd0a2a 0x209440e8ba50922 0x207c29387a90a3a))) (q (q (w 0xaf4418840f0512 0x167e24b8c1e881f 0x2084413866716bd 0x2b8a207c831081e) (w 0x1d2c5e847c981f2 0x18f448a474b8e46 0x158440a481b8c56 0x18ac1ee84db0fd2)) (q (w 0x15945e986230a0e 0x20bc20989130f0a 0x13745ab85111256 0x209440e8ba50922) (w 0x103c5f582bd0a3a 0xdda3f4c289103e 0x30cc193832d0476 0x2b7c34887850d86))))) (q (q (q (q (w 0x2824272863d158a 0xd0a411c82109ba 0x263409e88170d42 0xd2411d82910bce) (w 0x207c35f86c30c4a 0x17b440d88290512 0x1fa441189010aca 0x207c40e840f17d6)) (q (w 0xa2615e851d0512 0x134a15ec9490dbd 0x5b2207c3dd092a 0xf7426947e986d2) (w 0x1adc346481b8922 0x240632486909047 0xf34629843f0d81 0x207420285a30d0a))) (q (q (w 0x310a48ac4b3104a 0x314c36286c30bbe 0x209440e85a10b46 0x1b0425c83cc93d3) (w 0x168c4f48c530872 0x209440e84010c16 0x282635c83a28c17 0x182462985950d81)) (q (w 0x1a3a2cac5a30c0a 0xa1c5cb8b0f0c92 0x28243474a638502 0x282653185e1172e) (w 0x2b0635f88ff0d19 0x183a578c6450d85 0x27a4504ca631412 0x27a448a8a0893d3)))) (q (q (q (w 0x1bac41786f31032 0x1b9441886ef1056 0xf342558aee922b 0x2e524f4c5df0baa) (w 0x14444138829090a 0x10c42f5882d0c56 0x27a45d98ac50d7e 0x20c448a83ff11fe)) (q (w 0x1bbc372882f1056 0x1b2c412881d0dd6 0x20aa48ac2890d9a 0x245414486ef0bda) (w 0x27a60a68514922b 0x20ac41885951411 0x1bbc3728819105e 0x165614486f30dd6))) (q (q (w 0x282614486e51061 0x1b14629832b0d29 0x17845cb869494c7 0x134a531c60b14c6) (w 0x20b41fb8a15942a 0x20842728552960b 0x20a4416855f160a 0x17ac315863d104e)) (q (w 0x1b2c60e868d0f0a 0x1474305845b0d9a 0x1d8429987a90322 0x20645318a5508f6) (w 0x209450489150de6 0x1bbc4158595103a 0x1bac41745538512 0x1b02144c2890aa6)))))) (q (q (q (q (q (w 0x276c1444553846e 0x182e25a86548b2b 0xb3c34747618d1e 0x1ea63688bd88f0b) (w 0x2ae240cc5270d65 0x18cc5d6481d88c2 0x162c30148258c6a 0x28261f184d8922b)) (q (w 0x145a531cae50a29 0x129415b4b0595ca 0x5440f48225085a 0x130c2ac415182a6) (w 0x125c28d4153889a 0x118437642258836 0x10b612e86ec856f 0x20ca252c3f914a9))) (q (q (w 0x1a6450b4b1b8d36 0x2d260478244942f 0x1bf25afc25d0731 0xe5a5c0c145028e) (w 0x1aca5c8c30306be 0x2e5e1af83970572 0x2e8e1a58301072d 0x2e9612982570371)) (q (w 0x2bec0fd81ff0d29 0x4c00787ea97a3 0x61c5634bd9907a 0x1c94130826497d7) (w 0x9960048bd884c3 0x2f6625a84ab0c45 0x14425fac2c10d85 0x1b0a60fc51701ae)))) (q (q (q (w 0x20f41324c3386e6 0xa1419483a884cb 0xda419183a4987b 0x2c2e13f8b0a9887) (w 0x1b7a629c3690749 0x7dc57d4c598de6 0x99262dc0bb017e 0x99262ec36d06d2)) (q (w 0x158262fc3230652 0x2f22630c7e5144a 0x18442af8c6114d2 0x2994286840d0daa) (w 0x244c5258c071482 0x27d44f58a3f0826 0x1582534c53f0fa6 0x29a43f186230c56))) (q (q (w 0x1f942878a410aca 0x104c4898a4b180e 0x1f4c4fa89eb147e 0x158629f87dd0a7e) (w 0x2a0c3098a430fcd 0x290e36a86d90d9e 0x2bda534c1910f49 0x1152546c4db151a)) (q (w 0xf3424585110966 0x27d44f58a3f0fa6 0x27dc0838a4e88ab 0x23fc28a80cf0ac2) (w 0x115420e845109a6 0xf342458a3f151a 0x11d44f587d313ea 0x27da228ca3f08e6))))) (q (q (q (q (w 0x151c2fe4455819e 0x16343678a251592 0x17c453245478fca 0x2a4c0128458951b) (w 0xe1c3e64af787c6 0x1e9428d8a8d027a 0x17d453085111802 0x1f4c4fa8a570fce)) (q (w 0x115428d4a8d947e 0xf7426d84590126 0x28fc4f58af7151a 0x82c2da445588a2) (w 0x11143e685c5151b 0x1f9a57bc6d50a16 0x19c4c682031422 0x29944f8806d15ee))) (q (q (w 0x17d42f883cd14c2 0x1b54049845907ba 0x28fc4f687d313ea 0x124424587e108a2) (w 0x1162036c9eb08aa 0x11525e4c3e3012e 0x1b222ac9eb0926 0x2f2422a89f70bda)) (q (w 0x1b62288a3f13d6 0x1452228c5ed147d 0x29ec4f6445594aa 0x137422887e105fe) (w 0x27ac2698c070fca 0x27d451f806d0826 0x41c4fb4a7b8fa6 0x293a630c9eb020a)))) (q (q (q (w 0x13ec5258c6114f6 0x1b420e84d309b6 0x29ee4f58a3f07ba 0x318e36a86d914bd) (w 0x318a527cc61149d 0x14243f189ed13e2 0x27ac53d850f0922 0x29ee0368a4114ca)) (q (w 0x134c26d8561149d 0x158651f841d13d6 0x15945e989f1165d 0x1f74527c9eb0db2) (w 0x33c26b84f50fca 0x15841e783e313ee 0xf3452a848b0a2a 0x1f4c4f589f514f6))) (q (q (w 0x1b420e84131482 0x29ee22887e1147e 0x18a460385470fc5 0x1f4c06780d509ae) (w 0x151e24987e70b8e 0x2b5457cc9f115f1 0x15944fb83cd0a8e 0x27d41f183dd13da)) (q (w 0x104c20687d313d6 0x29ec3f38a3f083a 0x290453284510fc2 0x18a43f1454780da) (w 0x301c06887e5173e 0x124c26984db09ba 0x2b545b54b2f8fa6 0x13c45cf87e30922))))))))) (q (q (q (q (q (q (q (q (w 0x2be2630c7e70fca 0x292c6308c0711e6 0x159459789f7128a 0x10343e989eb13ea) (w 0x299451f841d0826 0x11443f0806d1482 0x15962a38a7b0fce 0x27b42b2850f0ac1)) (q (w 0x146a036c06d0a8e 0x13742ad4547819e 0x298412f8a828ab7 0x11bc51f86cf0bea) (w 0x29943f3806d0eba 0x28fa2b2c4510fc2 0x17c42b249ed8be2 0x97c4a94565947e))) (q (q (w 0x1f945ce8ac092a7 0x1b5436c8a3b0b1a 0x1fc22c84010fa6 0x1b3c52a8a5112a6) (w 0x12443f184850fa6 0x290a36cc25f08de 0x121436786d914a2 0x97c23784910fc6)) (q (w 0x17b42fa87e114c2 0x1b43ae8a3f13ea 0x27ac24889f114ca 0x290a36cc56513da) (w 0x11c421d87e104be 0x1542428af708b6 0x2994036875d0a2e 0x27b424889f10fc6)))) (q (q (q (w 0x295424983e313ee 0x1b641ee83cd0aca 0x27d44f5848b147e 0x17d453044718fa6) (w 0x318a238ca3f08e2 0x27c4238850f0a12 0x29944f584910fc6 0x1f92238c56513da)) (q (w 0xf745d883cd149e 0x14542098561079e 0x28fc4f589f50a22 0x11c43e9856513da) (w 0x6442ad45618fc2 0x14cc1ee87a509a6 0x11bc2b0851d14aa 0x27d436784510fc2))) (q (q (w 0x1d743e98a3f13d6 0x1f74238856500da 0x114610585b680db 0x11fa036c53f00d9) (w 0x3440da44718862 0x145c2568c468a7f 0xb14152455b8a36 0xf922b0c6290c46)) (q (w 0x159626d84d707f2 0x124431446cf8926 0x188c16286288db3 0x87c51149538922) (w 0x254c152862893d7 0x134428d49ed8922 0x63e0c78ad693e3 0xf8c54984ab09b1))))) (q (q (q (q (w 0x7bc15482ea93eb 0x27de60881df0386 0x288e0ea81d11445 0x17fa51dc25d12ed) (w 0x234251fc6950b16 0x1ca41ec4a41940e 0x9745bf43d98756 0x290e2c585848e53)) (q (w 0x161a525c2510485 0x82c5174a4f83a6 0x10141fd84d8945f 0x2986042824694a3) (w 0xd02532c6bb1855 0x8f40334a7b8416 0x9c6084af78462 0x9741224af993ee))) (q (q (w 0x2e760e78242965f 0x1152615c4ad0931 0xd0222ac3cd091e 0x96c1cc4c478522) (w 0x318e1fd83e698c3 0x1b02632c3f907cd 0x1a3a633c5d90bae 0xedc1e6840512c2)) (q (w 0x189431180d918ce 0xa92633cbd90c7a 0x188c06c8c670396 0x1a42633c63d0c4a) (w 0x3646338c6992c2 0x319e31e86250c46 0x31ae042808f0eb9 0x31ac3ea80810ed5)))) (q (q (q (w 0x31b61ea844c98d7 0x20d2637c06d0511 0xa9248bc9171382 0x36420285a90386) (w 0x2fca4e0c6250c46 0x19ac2644c718dde 0x61c3b34c7381f2 0x3644b04c758f9e)) (q (w 0x2556335895498ef 0x188c4e08c770d1d 0x50c3d949c18c4a 0x1ef263bc8510faa) (w 0x31e642e87e10286 0x188a4e0c5eb1381 0xf542274c7b8922 0x31a263ec8a711ae))) (q (q (w 0x189431180d91382 0x21a404787ce9383 0x1ddc13c887698d3 0x3c004873898ff) (w 0x9b40044c81919a 0x9b44064c8384e6 0x8b410b4c8584e6 0x3c00487ee990f)) (q (w 0xe143e54c8990ae 0xe341c48832870b 0x323618c8c8b870a 0x1f6c004800f0e31) (w 0x1f32647c7db0026 0x1fca648cc8d1332 0x1b445434c938026 0x3c6494c958db6)))))) (q (q (q (q (q (w 0x255a649c86f0012 0x21ca559c6251566 0xe0c4254c978be6 0x323664689991922) (w 0x21aa550c58d1541 0x194a648c87107aa 0x1040994a7394e6 0x30ee61d86be9933)) (q (w 0x325264dc75f0a16 0x7bc1274c958c5a 0x29cc32841ef83ea 0x118c23788a68ca3) (w 0x322442b801294e7 0x32763ab86249913 0x327e3e084f10ef9 0x2bfa650ca510b55))) (q (q (w 0x217257fc6dd0da2 0x1e2443088590ffe 0x24ce24189329947 0x329626b86890c45) (w 0x250a653c5f50ac9 0x1cf42444ca989e2 0x12542b244898dfe 0x146c54b84209957)) (q (w 0x32b60ee82f08843 0x1b02657c5eb0ea9 0x2142264cb18c7a 0x32d61ea88389967) (w 0x2e4060843d00f9 0x10fe21f85e6996f 0x132a65cc2730399 0xcac1d44cbb81ea)))) (q (q (q (w 0x32fe2ae85b4997b 0x171c36b86d10d61 0x1b0421f86c29983 0x2540488718887f) (w 0x331652a86c49987 0x1a3c348840516c5 0x12d41e28b64998f 0x20425b2ccc70caa)) (q (w 0x88c0f482b50852 0x17fc35886af0bfa 0x52c28b42238dc6 0xda664c41f1023) (w 0x6e200dc3f50036 0x2a4110801b0e02 0xf0c241401b814e 0xf2423f40378902))) (q (q (w 0x88612e8aa6814f 0x4ca1fac61d0acd 0x1b2c2ac4481808a 0x311c31244838daa) (w 0x14cc0d146d58c7a 0x33362f587de9997 0x183a667c0630299 0x1bcc59445ab8b56)) (q (w 0x33462ea86c09653 0xf32669c19715b5 0x14743624cd588f6 0x1f3434d87e699af) (w 0x336e34a87e499b3 0x2eaa66ec4dd09c6 0x1bac4784cdf8dc6 0xdd43644ce18dca))))) (q (q (q (q (w 0xc6c17446c98a6e 0x33962f685a899c7 0x1e22673cc8d0269 0x1a52674c86109ce) (w 0x13943d04ceb8636 0x13c43c94ced89c6 0x1f94278877e99df 0x33ce18b83a899e3)) (q (w 0x3641544cf584e6 0x16a267bc2c50c3e 0x22ea67cc4010bde 0x2272677cced19de) (w 0xba267dc79109ca 0x27bc3094cfd858a 0x33c61c48cf093df 0x134a67fc24b0745))) (q (q (w 0x27bc3f14c419882 0x1f7462084850922 0x18ac3e985f50be6 0x2e0c67584e50fae) (w 0x1b5c26e877f19e2 0x266464583890db6 0xe74551837a93df 0x9b40e68c84873b)) (q (w 0x18f41ce83a304e6 0xe7617282c50552 0x2a8e136836f0745 0xb1431e82a90026) (w 0x2926524875c99e3 0xe8c3f0825104f2 0x34415449c39386 0x323a680c2ef05d2)))) (q (q (q (w 0x276a681cd0103b2 0x33ac3f249ef93de 0x1243eb840909c6 0x339c09d80ff0206) (w 0x9b413c8c8f059a 0x32341d283a904e6 0x13643eb42cd89ba 0xff467587e509c6)) (q (w 0xb3409184dd0812 0xe141be87cf13b6 0x122673c9ef0712 0x339c17781d903ba) (w 0xb340d08c8d0246 0x27bc1be87cf13b6 0x1f5a091c389070a 0x2e0c3f284e309ae))) (q (q (w 0x4dc4f984b1097a 0x1f9a673c4dd05d6 0xb3c6478aa31032 0x20664e1862b0692) (w 0x340c1d1863d06f5 0x20640e181c104e6 0x33743f2858b1706 0x339c08187d709c6)) (q (w 0xb340ce87a50246 0x323436b86d109ba 0xe243e7838513de 0x323a091c9db06fa) (w 0x323a166c36d06d2 0x323a1c2c2870502 0x1a5240cc32b064a 0x132a4e1c4d307f6))))))) (q (q (q (q (q (q (w 0x141434649ef87aa 0xf1c2bb83cb0ae6 0x337628e8514991b 0x1cac20880510489) (w 0x173c1d68c15135e 0x1bbc30186010ad6 0x14f4225844d07a2 0x6643ae45cf88c2)) (q (w 0x2a0c2e7472b8312 0x1bbc3014c1588c2 0x9fc142826499cf 0x34160a183869a07) (w 0x341e1ad81430685 0xf32684c0e30275 0x64c1cc464d8c9a 0xc9c6844d0b869e))) (q (q (w 0xf242824d0d982e 0xee43ab4d0f8786 0x158e11b85628eaf 0x17a2532c4b914c9) (w 0x15cc5b145e98aea 0x26604c8c3496c7 0x31d261ac31918bd 0x6746214c5f8e56)) (q (w 0x31d60d08c3c9887 0x2232219c3b50865 0x11e42f1488d8dce 0x2a0e3718a828bc7) (w 0x3142406c0131019 0x1b8c50b4c518dc2 0x31ce2a18c72942f 0x2a6a656c1071959)))) (q (q (q (w 0x1b42ca4a9b878e 0x2e463708b909a23 0x30225d1c37d1745 0x1a845464c098dde) (w 0x8863748220951b 0x25124e1c4f91385 0x265457749458016 0x2dae4fe8b6a95df)) (q (w 0x306a401c53b1005 0x15bc31b4c1b8796 0x18de1db8bca8adf 0x1ca22adca750ab5) (w 0xe04597472986fe 0x2f2e5038cc6965f 0x28d2364c1c90d91 0x72c6864a358cd6))) (q (q (w 0x34363708aea998f 0x2eb2689c6ef0dbd 0x1bac5694bad8ada 0x2e5e3738b969a2b) (w 0x9122b6c56d1049 0xdfc5bf48258702 0x6a60d48a2296ff 0x2d122c9c56b0b25)) (q (w 0x15042624a238a86 0x345e3758558968b 0x24ea5fcc99517f1 0x150c5c94d198702) (w 0x19de37486768a87 0x305252fc69d14bd 0x140504b938dc6 0x1c087409f813e))))) (q (q (q (q (w 0x73440640a1821a 0x43e3778b06821b 0x3022406c53b12a9 0x14f463849558a7a) (w 0x1ca63788728960f 0x344a604c6971a19 0x1b945ff4c158a7a 0x31c60cb8d1497ff)) (q (w 0x174a686c6f11a31 0x118c65945d38dd2 0x1f0a659c53b07aa 0x945df4d1382fe) (w 0x34560ee8c10977f 0x346600280070299 0x1ea609186dd0f51 0x261a643cc87049d))) (q (q (w 0xdac1d14d1b8452 0x118c3bd4d1d8622 0x118c3d94d1f915a 0xc441d14d218eb6) (w 0x34962f789da9a47 0x22f2693c35b18a1 0x2c3a694c7b517fe 0x77a695c3170622)) (q (w 0x2d12696c2a9000e 0xf5446e4b4587aa 0x941774d2f915a 0x34ce06b86289a63) (w 0x18f45d5cbab0fcd 0xe2436b86d10c56 0x34de267810a9a6b 0x34d45c18623024a)))) (q (q (q (w 0xb043f087df0552 0xbbc1748d3101a2 0xe242f98757049a 0x276c1a48c8b0636) (w 0x1469b8622849b 0xb0411682170552 0x494174824f01a2 0xea46068b831796)) (q (w 0x17944994d358636 0x18fc0cf81651386 0x8b402b80650c7a 0x93c680839d19ee) (w 0xc6c52083a905d2 0x41460682cf0cda 0x1b645b2439d8022 0x7641728c8f1546))) (q (q (w 0x4140838719073a 0xe242fa866d1482 0x17cc3ab8d35059e 0xc6c1d4824d13b6) (w 0x9366458c0d1a4a 0x3b41268b1d0fad 0x1f7409186dd0db6 0xe244ed85f50faa)) (q (w 0x18ac6788baa849b 0xbbc1758bcb03b2 0x1f842f987df049a 0x3034520834913b6) (w 0xe2436b86d10636 0x936645866d1a4a 0x2e1a1cecbcb05dd 0x9344cc45e588c2)))))) (q (q (q (q (q (w 0x1b7436d8b1c849b 0x1f5423087a88dbb 0x34942fa83890fc2 0x1ea45fd83a88f53) (w 0x1f843f287dd0b1a 0x48c1c486db0da2 0x48e4cc824d1a4a 0x93646e858d11e1)) (q (w 0x24923d4c5f50ed5 0x2496008845514aa 0x276a499c36b191d 0x1d0c2ce41238246) (w 0x1d0e1288a828b3b 0x21a253bca770d81 0xdf61be89db0bea 0x11841be82790f51))) (q (q (w 0xdf64ed812308de 0x1ea634782c505d5 0x1f9258ec2cd0749 0x2eae2c5858d0d1e) (w 0x2eac162824b05d1 0x9b464783110fba 0x322c09189db04e6 0x1b4430189990712)) (q (w 0xdf6091837d04a2 0x23b25d5cab90fb9 0x1b0a5fdc8d90b1a 0x4c3934cf186ee) (w 0x9cc1368c83001e 0x3c009874e9a4b 0x34de4688d358012 0x230269ccac70ee1)))) (q (q (q (w 0x18b445e4d3b9572 0x9ec4cc4d3d9172 0xe2409189db06fa 0x9ee29986c28247) (w 0x1b0a1bec4090095 0x40c175438994aa 0x34fe2f086c49333 0x35062f086511741)) (q (w 0x234a6a1c4651505 0x351646888cd0c5a 0x1d3c4c1862d1901 0x3514004800f0026) (w 0x3c00981b69a8b 0x6c26a3c5710012 0x35260e6800f0026 0x1c5a32ac4af0ca9))) (q (q (w 0x9cc1d147178e0e 0x12445984d4b8656 0x50409f86fc9a9b 0x354629389549a9f) (w 0x323a6a9c62b18f5 0x76c1734d55850a 0x355e4aa87e085cf 0xe9a6acc5670b85)) (q (w 0x13746754d5b833e 0x26fc1fc8a8a9abb 0x2efa6afc4d709b6 0x48c3e64bbf8922) (w 0x358e5a385e69ac3 0x34c26b2c5330f49 0xffc34a4d31804e 0x2c7c3d24d678802))))) (q (q (q (q (w 0x35ae2e285fe9ad3 0x33026b6c1030efd 0x97c3ae4cc18c5a 0x35c608282ea9adf) (w 0x33aa6b9c48519b9 0xf543ea47618ec2 0x35de27185549aeb 0x2f726bcc1230f11)) (q (w 0x4c3c146e18dc2 0x1e5c0048797001e 0x3c004875097bb 0x6ca6bdc8c50026) (w 0x1fe26bec0130012 0x2284009800f0012 0x228c0e988389aff 0x360e09183449b03))) (q (q (w 0x2a326c2c12312a1 0x2f1400b4d878abe 0x4c00780091afe 0x5ec32484dd00da) (w 0xe9434786950a3a 0x17b430386c51482 0xe8c14582810c12 0x35ea303c66d166a)) (q (w 0x17bc2f58b0f14f6 0xd2414d869f0246 0x4344e28c811912 0x19b452080131a8e) (w 0x2cd6303836b06de 0x6c459a82e904c9 0x3c08680130012 0xdbc0e6866d1482)))) (q (q (q (w 0x307a59ac60706d6 0x1ae4323860f125e 0x71434786950d76 0x2cd414386070b46) (w 0x362631e868e978b 0x13f41df8a6d14ad 0x359c238869508fe 0x71434786b90c1e)) (q (w 0x32f40d18d89178a 0xdc459a82870b46 0xd125e2c5ed0c0e 0x1a7c50743458d42) (w 0x359c23c83cc941f 0x181c35c86470c1e 0x2cd42d18287038a 0x2c0e1ea8b029b17))) (q (q (w 0x2bba596cb2d1669 0x362c1db83bf0bda 0x17ac5e28b2d0d76 0x17bc58746078c0e) (w 0xcac19285e1161f 0x361c6444b2d8c0e 0x271439c8b2d0e4e 0x43400980091af6)) (q (w 0x17542f08d47001e 0xcac19285750b8a 0x74c5234b2d8c0e 0x322459ac38b0cd2) (w 0x6d439389c51902 0x351c18d826505e6 0x181c192832b039a 0x271459a8c80978b)))))))) (q (q (q (q (q (q (q (w 0x9941798d8b92c2 0xc941958d470636 0x2446088570c0e 0x181c1958325178a) (w 0x23046c58c88978b 0x9941798bc5001e 0xc941958d470636 0x31ec4664bc58c0e)) (q (w 0xc6c13282f3166a 0xf2c28288c11a8e 0xcb41e385730d1a 0x2f1400985771912) (w 0x2c3c30383250656 0x996303832b064a 0x1b4587c5ef0b29 0x1a7c34e885a978b))) (q (q (w 0x363633488d89b17 0x3c43c94d8f8cca 0x4410c4d9181f2 0x2cc23d823f14aa) (w 0x17ac30783a71996 0x181c19686c10d0e 0x9941b782810392 0x2ce5e28241165a)) (q (w 0x364e14d866505b1 0x9941b780b30d89 0x1bac36f40b3965a 0x6440c6875884cb) (w 0x48c3328a46965b 0x1f340798852948f 0x3cc41d4d958f12 0x5a6c8cd910f0e)))) (q (q (q (w 0x243934d97801e 0x3666460800f0026 0x32026cdc36b0749 0x74c4ff4c818026) (w 0x211c0e988da9b3b 0x368603686de9b3f 0x124454b8d5f0a29 0xfec20288f29b47)) (q (w 0xfdc1ff88f29b4b 0x6d420e8c409b4f 0x12e46a6862701a2 0x2a046d283cd0866) (w 0x145454b8a751b46 0x151422744338922 0x90c02689ea9b53 0x3e416e404d848e))) (q (q (w 0xd0e091834293d7 0x36a26d5c25d0729 0x36aa6d6c08f07aa 0x6041cb4dab8692) (w 0x4040d94daf85f2 0x96c4f341b381fa 0x36ce1c18d609b63 0x36d645e827b0f69)) (q (w 0x36de332866b1171 0x1a326dcc1430685 0x21d26ddc5770ae6 0xa3247aca7911ea) (w 0x171c5464a7983ea 0x2ec0fb828c9b7b 0x9e41d3428d817e 0xedc1e08b6a9b7f))))) (q (q (q (q (w 0x17cc6094dc18772 0x48c4284c138b86 0x371613f83a69b87 0x1c8a54ac1c71529) (w 0x152c3594dc78a3e 0xd7e1af83629b93 0x285a1b1c46716f1 0x2a0c1a8888d0a9a)) (q (w 0x15e62bc85fe8a9b 0x148c28f82b90add 0x1a6450b86b1072e 0x147c392456f8b8e) (w 0x13b45884b798a46 0x371e2918dc69623 0x75a6e5c0ff05dd 0x761218245003a))) (q (q (w 0x1bfa0ebc3590dfd 0x5b217bc2fd05ee 0x1c3c00e4dcd80d2 0xd241ca401d8df2) (w 0xa8c5a986288e1f 0x374620687b09b9f 0x2de45bacb750aa9 0x2e441cb8b110dfe)) (q (w 0x37560cd80c09ba7 0x1aca338c671072d 0x2c92338c6710da6 0x48c1cb4dd78246) (w 0x1b9e1a886e71bb3 0x1b7a6edc5f31169 0x1a6c5084ddd8246 0x377e33488b29423)))) (q (q (q (w 0x368251bc62b146d 0x378e34d8de18246 0xd0a6f2c5ef116d 0xdb43fe4de7827a) (w 0xdb419487fc9bd3 0x67462183a70752 0x37b66e381b89bd7 0x171c5f0810f0b22)) (q (w 0x19a45bb88b697c3 0x1ff25bbc8b30bde 0x37ac621827304da 0x37a61b48de89bd7) (w 0x37be32083250d21 0x2dda6f8c6e31b41 0x1a6c41d812300da 0x48c6834b7790a6))) (q (q (w 0x1ff26f9c69b1a0f 0x5b26fac37306ea 0x1a841324df7846a 0x37963788de49bf3) (w 0x18ea685c6f31a15 0x8ec54e449f893e 0x2a7631e8c9c8c77 0x283a6fdc69f1bc1)) (q (w 0x1a8445a4a0f8246 0x2a7431d8ac49bfb 0x2a7631e86c28c77 0x22cc45a8669171d) (w 0x20ec091806d0be6 0x37964358de510a6 0x22d26ffc6a11bb9 0x252c09185f31bf2)))))) (q (q (q (q (q (w 0x37e6429806d1176 0x3782700c69f1171 0x1a846ed4e038dde 0x214c05988b71c06) (w 0x37945bb88bd1bf2 0x1ff25bbc83b1bbe 0x176c6584ddb86de 0x1a8434f88b51172)) (q (w 0x2d660918b589bcb 0x22da6fcc25d1119 0x381612e8e038bd6 0xd0216bc12305ad) (w 0x381e14d83418246 0x375a704c19f0ed9 0x214c03688bd0dca 0x1b7a6ebc83b1bbe))) (q (q (w 0x6bc2c24db79b6e 0x382e19283a49bbf 0x19a4706c6f31bb9 0x1bcc70283949c1f) (w 0x267c70786a1116a 0x20ec435806d0246 0x383e3798de0933f 0x922708c83b0cd2)) (q (w 0x17645b04e13811e 0x26e43c98501182e 0x38141ca82f305f2 0x1a8434f88b51172) (w 0x220c458899f1c22 0x208441d88530246 0x21ac3798dd716ee 0x1b46ee885285f3)))) (q (q (q (w 0x185424f8618872b 0xbe617c88b2893f 0x1b4435894b1c19 0x884459461990a6) (w 0x1b142e285d5116e 0x186435088b50a66 0x375c5bb88211176 0xbe41a787b50692)) (q (w 0x2a72110c86b10a6 0x48c6db86198a66 0x1ed41a486f300da 0x18f445c4793869e) (w 0x8843c9869f1b6a 0x21ac17c8349069e 0x375c352883b10a6 0xbe61b58dda8443))) (q (q (w 0x22ec375894b0729 0x1e4e12a8e02872b 0x380a4cfc0870fad 0x1d2431c4db58b1a) (w 0x1a0c0d784e90e42 0x1a9437585850cfe 0x6be14981d31176 0x1e4c14c808b0fad)) (q (w 0x22041248243133e 0xbf409187fb115e 0xcfc0d781d31176 0x1a8434f88b51b6a) (w 0x2ddc4108dd71296 0x6be41d88bb10a6 0x20ec0e9894b05ad 0x6bc4298b771042))))) (q (q (q (q (w 0x1cf46ef41af872a 0x90c3c9829385ee 0x22d409187fb115e 0x81414942d783a6) (w 0x74c6da81af05ae 0x208441d87fb115e 0x22d44a588bb16ee 0x214c1ca869f0d42)) (q (w 0x2d6441d41af9166 0x22cc05988b70dde 0x214c6eb806d0442 0x21c37d4293835e) (w 0x37943fe42d78116 0xbde192832b05f2 0x74c17b8a431b11 0x22e4633855d1166))) (q (q (w 0x1b4c350869f116a 0x20ec42981af0526 0x8846eb8b771042 0x88606c82a4835f) (w 0x283a149cd910fad 0x20452942f78692 0x18e64b28852872b 0x22f233fcdf9116d)) (q (w 0x2f8231cc7d70c72 0x22dc44e88b504c6 0x22cc2f785f50be6 0x22bc440888d16ea) (w 0x1a6c379806d0ff6 0x22ec429830306a2 0x1532390c7d70312 0x17c445b88b504ba)))) (q (q (q (w 0x94c6e9454d8bda 0x1a6c3798123111a 0x22042a6889d06a2 0x208418387fb115e) (w 0x1f5c0c4806d0e42 0x22f431c88531176 0x17f42c7856e8a9b 0x22dc45a84610b8e)) (q (w 0x22042f785f31166 0x22f41a886f30246 0x18442a6866d10a6 0x15be2fa889d0312) (w 0x17f618a831f0ff9 0x19fa2b7c56f0fad 0x62442988bd0bda 0x18e62b788210fae))) (q (q (w 0x183a33fc47919a9 0x3752390c68f146e 0x25cc2828d310072 0x145c67b84170d22) (w 0xf3460082a3152e 0x1c842d185a11686 0x214c34d88831162 0x2b543da867f035e)) (q (w 0x220c458813d0286 0x2594179834510a6 0x28a4128876d195e 0x17ac45a820b104a) (w 0x18e444e808f0246 0x15343eb856f1042 0x214c37988bd06a2 0x153451d88b68a9b))))))) (q (q (q (q (q (q (w 0x1f5c0c4856f1042 0x214c37988bd06a2 0x15be1508b428a9b 0x377231cc55f1421) (w 0x280462c47219402 0x22cc34d873d8246 0x153445e885300da 0xb145b2454d90d6)) (q (w 0x25dc42947939796 0xb1c36049658de6 0x196445c499f8596 0x25ce07d89729423) (w 0x2d42514c1230579 0x28de4dc8d89080a 0x362454e84050a6d 0x10143484a3b9372))) (q (q (w 0x308c32485a91487 0x1924160843e94a7 0x2b943624ad5838e 0x22e45008ba896a3) (w 0xa743a6849e96b3 0x79402781a90dfe 0xe6c2db89510486 0x220445c8a010abe)) (q (w 0x1a8409187fb115e 0xd2c3da86190416 0x22cc4bb834d069e 0x22dc12e866d0d4a) (w 0x192421f404f916a 0x48c37688ba8353 0x11842f9882104ba 0x17c444e85eb116e)))) (q (q (q (w 0xbcc51d8b58853b 0xd241a787b50736 0x22cc12e829d12ca 0x17cc2f58821116e) (w 0x214c09188831162 0x1bcc514429d8de6 0x368224fc8530d42 0x97415b46199292)) (q (w 0xa7424f88b4856f 0x17145b0449f80da 0x36242c584051612 0xc7c0ec8d011372) (w 0x220c4588df506e6 0x38323a6c8b7035e 0xa7442988b50d42 0x1fee2a6886b00da))) (q (q (w 0x18ec4b2c51d12a9 0x220c3a687fb1402 0x127c2fa889d1166 0x17bc45b886b0a9a) (w 0x214c350873c8c77 0x259454e473d9166 0x22dc44e863b0e7a 0xa7445a85ef0bea)) (q (w 0x21ac2a6849f00da 0xd2409186d48c77 0x1bcc45987550e42 0x2084105849f0d42) (w 0xa7445a88530c76 0x1b56435806d0a9a 0x2e8430285fd1b11 0x13c390863d1962))))) (q (q (q (q (w 0x214c35081af1166 0x18ec41086d5116a 0x1bcc036829d093e 0x1f5a027c54d10d6) (w 0x13e435804f0312 0xa7616082c705d1 0x30e224fc66f0bfd 0x764680454d8546)) (q (w 0x91c0e78d008bfb 0x1b562dd8b4e8c77 0x1ff2390c0851049 0xc4418b8de91b8a) (w 0x37a239ec1af009e 0x1cf41d283a9050a 0xbec1cb473d809e 0x1fee17d87aa8e9b))) (q (q (w 0x220e32e866311d9 0x1c925acc25b12d9 0x1c5c1b34b7588d2 0x1a6434b88e086cf) (w 0x241e1ea89068e2f 0x2ad25bbc4230799 0x169434a4be18cd6 0x13842654c39879a)) (q (w 0x121457143d187a2 0x126204804899ab 0x29cc3b584610ee9 0x11bc27188e894e7) (w 0x21226dac5570aaa 0x199c41f4db78d32 0x10142824dd38cd6 0x3756348868f0966)))) (q (q (q (w 0x375e41c8b071085 0x1dfa6edcb0710d1 0x377e2608d9101ea 0x35f26f2c10b05dd) (w 0x1a426bec1cd001e 0x1b126fac649064e 0x380e29b83cd0bbe 0x91255ac2fb1569)) (q (w 0xd840dc4e05843e 0x24ec1cc83070606 0x27f4466436184ba 0x229434e88a89c1b) (w 0x32064668c809c23 0x2ce270acbf30fc1 0x29cc2ac4e1784ba 0x1c8612d87209c33))) (q (q (w 0xba2241c4610905 0x240078e1b8362 0x12f625e89f29c3b 0xd9a70fc7231749) (w 0x388615a821f03ca 0x388e29285210e49 0x38963e5874d0fc9 0xe6a713c6f310d5)) (q (w 0x157455246758cea 0x38a61ea8a4e954b 0x1eca715c2910685 0xdd469f4ad795ae) (w 0x38b660b8df49a7f 0x1f1a717cb1f0f59 0x25443b94e3189c6 0x1eac32f87c09c67)))))) (q (q (q (q (q (w 0x38de14889989c6b 0x24ea71cc2f313cd 0x1cc0b94e3b8de6 0x38fe02180b89c7b) (w 0x365e00480131b2d 0xed41df85390a31 0x8fa1dfc3b70782 0x1a6c42e45198692)) (q (w 0x1a7c4544e4191d6 0x38f61ba8e3c9c87 0x23ac722cb2510b9 0x3926072816e9c8f) (w 0x38c0984e4b8a5a 0x38760868e1c9c9b 0x238a70dc1b51c35 0x168c4b44e4f9466))) (q (q (w 0x394e32c88a89ca3 0x1ac2618c31d1861 0x1a405d42b98572 0x395e1c086de9cab) (w 0x39660c981990eb5 0x220e4418a111175 0x284619386410d21 0x396e475869911bd)) (q (w 0x1bcc17d84e30d05 0x12cc25d81329cbb 0x241e33589069cbf 0x398645285c7114d) (w 0x22aa3fdc7fb0f81 0x20ea731c83905f6 0x20ee6e988b30cd2 0x3c00480130e8d)))) (q (q (q (w 0xdd41b98c889ccb 0x22cc33188d89ccf 0xe041cc4a019402 0x1f9432d87dc9cd3) (w 0x39b65d487e29cd7 0x1cea737c5330d89 0x39c600780090026 0x3952739c1930f65)) (q (w 0x7c44044e75808a 0xde411c816e9013 0x2e765ce82ee86f3 0x1a3a60dcc1b1871) (w 0x5fc3d74c398c82 0x39e634f884a9cef 0x20fa73dc22b1af9 0x211273ec6650cc2))) (q (q (w 0x1eb26c6ce7d1b1a 0x1a846bd4e7f82fe 0x1a844704e819912 0x1b7c741cd8b10be) (w 0x35061b78d409d0b 0x1fd234ec69d11c9 0x238a743c4e307aa 0x3a2647288df0166)) (q (w 0x3a2e46a8cb30ee5 0x1a8442c8cb30ec9 0x1a844524e8b9d16 0x2a1c4304e8d90a2) (w 0x132a543c85910ba 0x351a747c3d509c6 0x3a02748c36f06d6 0x238a749c36f06d6))))) (q (q (q (q (w 0x1f3274ac8610d42 0x1d6a74bc7df0d42 0x34da74cc17f030e 0x10fa74dc36f06d6) (w 0x1f8274ec1c706d6 0x6841d34d6f9ade 0x1f0468287e49d3f 0x216a750c86111e2)) (q (w 0x1a644314ea38d36 0x1b944754ea58d42 0x25444524ea78dde 0x344c3f3495190a2) (w 0x20cc35088409a27 0x217410588de9d53 0x1f7c34c87e69d57 0x1dcc71888b49d5b))) (q (q (w 0x38c645288e30fbe 0x38760e680131c39 0x2662757c8830dbd 0xa3a5f7c10317de) (w 0x300a758c1c3038e 0x82c6234eb38342 0x3a64534875c988f 0x214404787cc94d3)) (q (w 0x1ed46a8889c9d6b 0x3ade08188b7117a 0x1f8a75cc66111a9 0x1a6c4094ebb8d3e) (w 0x1a6c4774ebd9912 0x1a5c42f4ebf8d3e 0x3b0e75f88631d83 0x2e4218804508f9)))) (q (q (q (w 0x19744554ec5817e 0x22b46f987b29d8f 0xed420f81ba9d93 0x17841798a769d97) (w 0x71c322843e94ef 0x3b3e09282ee9d9b 0x21d2768c2810745 0x1e2a769c79d032e)) (q (w 0x1dfa76ac1890306 0x324a76bc189032e 0x250c3bb4ed986e6 0x3b6e272866311ce) (w 0x60c3ac827f17b9 0x5fc3be4edd830e 0x6343d24edf8306 0x39c2770cedf0efe))) (q (q (w 0x28cc5764e719192 0x26ce369865d1366 0x1ecc4d98b8f10a1 0x148455d874a9367) (w 0x11ac233869f15b6 0x22ac32e891b0dbe 0x214444f887d0f66 0x1e4255dc9d917e6)) (q (w 0x22da771c79d17e6 0x239a772c89d17e6 0x3b8c55d885d1752 0xf5446b4ee793b2) (w 0x2fcc775ca231dd3 0x3bbe55d88a69ddb 0x3bc63c884f11155 0x2182779c19f14e5)))))))))) (q (q (q (q (q (q (w 0x13c43ac4ef589e2 0x155c77884630ef2 0x2b1c3f04ef78aaa 0xc544804ef98eba) (w 0x1df40ca875a9df7 0x13c44784b2d965a 0x3bd43c44efd8f46 0x3bfe29387c09deb)) (q (w 0x3c063d985271159 0x1ef2000c001075d 0x3c045f988eb0a4e 0x39c2782c5551e07) (w 0x23c2783c27f0516 0x264c1df4eff9dfe 0xa140cf8cbc877f 0x3c260cf83a8997b))) (q (q (w 0x2432785c79305dd 0x15542ab8ef108c2 0x61c0ca877e9e1b 0x1d740c18758832b) (w 0xc5c4bc4f0f832a 0x3b1e763889c9e23 0x22f4789c66711b9 0x3c5e27287989e2b)) (q (w 0x340278ccc091901 0xc446444f1b853a 0x22b473086b49e3b 0x2d0c5aa810c9cc3) (w 0x67c6294f1f995e 0x3c7c7828a731ce2 0x3c7e2ac8241140e 0xa043dc836d1819)))) (q (q (q (w 0x3c847798f049e43 0x11844a48f1f157a 0x156426086671146 0x29ca779c4c11402) (w 0x1b7a78fc27f0502 0x3772790c9d91d7a 0xdb43dd87ad1d4a 0x1b7a791c3a30bd6)) (q (w 0x2c944284f2593b2 0x2c943b24f2793b2 0x2c943d64f2993b2 0x27647224f2b93b2) (w 0x3ca4795819f1806 0x3bcc793846308c2 0x2c92722c5590a4e 0x13044ec88511d8e))) (q (q (w 0x3bce26089489d8f 0x3ca478f836d1ab5 0x118c7798f2b1e42 0x3914188831b1d8e) (w 0x4326adc5270ab2 0x9fc48f4e459482 0x9fc1d04ec78746 0xdb47634f1f833e)) (q (w 0x3b1e5a182a11c8a 0xdb4790c3691901 0x3b1c76d819f074a 0x199c32e86630482) (w 0x3b1e33385ed0f72 0x1b7c751cea51d45 0x2764793c5f11db7 0x3b1e6ad85271d8e))))) (q (q (q (q (w 0x3b02601c19f1805 0x3b1c2ac4ebf9d7e 0x3c9c18d8ef29d83 0x356e4ec8d5b1d82) (w 0x2c7418d89b50dbd 0x60c3e6869b0982 0x27646ad817b1dc2 0x3b062aa8d5b8226)) (q (w 0x3b1e35785fb0cf9 0x171c50b895903ad 0x18d439285f10fbe 0x119c2358ec70c66) (w 0x1f8460a87d50aa2 0x315c4da87e5179e 0x1f143ec87cd0d36 0x60c166875d0fa2))) (q (q (w 0x3b040bd8ee1032a 0x44c26089d91ab6 0x26d66978a2283af 0x1b7c75285f111c9) (w 0x75c3f38f13136a 0x118c0a941d793b2 0x300c63588a30ee2 0x199c14383a306f6)) (q (w 0x54e18b81c10386 0x28c61428cbd1461 0x70c77981531c32 0x235a0a9c3170382) (w 0x199c27281831a72 0xc5c0e081c31462 0x54c4a486a50bda 0x1a940eb84c10306)))) (q (q (q (w 0xdc462a415389ca 0x2f3e08689c49463 0x2a7461d836b1d22 0x2fcc4734c558c7a) (w 0x34e627281831152 0xc6c31e8dd518a9 0x44c4a48a011182 0x13940eb86670982)) (q (w 0x26e42028ce49ab7 0x2fcc46b4ec19b12 0x13940c186071146 0xc5c26089490cce) (w 0x3b1e0a98d5b1e26 0x2f64779c5a50a09 0x1d54793cd891372 0x3b1c4a485f11402))) (q (q (w 0x54c6ad83171e26 0x75a0a9c4c10226 0x3a445ec4d5b89ca 0x37542028a9d0a0a) (w 0x3a4631e8d891372 0x3b1e4288bf310b9 0x34e47928f138d3e 0x44c6ad86071d22)) (q (w 0x54c27284c10306 0x3b040eb4e918636 0x3ca6748831b09ca 0x3ca4795c5f11d09) (w 0x3a460a989d91d22 0x3ca646f86a110b9 0x17ac7498ed11d01 0x3cbe1ea8a229e5b)))))) (q (q (w 0x28c47778abb1dd5 0x2d0c1508f2d1c32 0x54c27281830482 0x2aee6ad86a51d22) (w 0x2e84506c62b1419 0x17ac74a8e931d02 0x3bbc6168d7e9dd7 0x3cc635284e50306)) (w 0x3bb627281831dd9 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,9135377725378476221837874714749569226125850320910),(14,138851822311333313209921278889463568990242),(27,131955422773392),(36,1049431081818857606),(38,1115127104774152607910333941118177508008804358),(39,14362869846),(54,95),(76,932325396946477102),(79,113261375783055),(80,117659959230615),(83,959381633421082768),(89,139104932995265),(134,1026919683100868776),(135,62129655570505),(145,516155),(168,9135411188751258165245873797788206449078548275226),(169,3914958178249167817146305924554777),(199,4722659249284238778385),(202,10200817681),(212,76473745650166568704188588),(215,14362787926),(216,873790146729820294),(217,7932973744041330139274),(218,873796743799586950),(219,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(230,107214464712872),(235,41874596825415188754524608875714699289),(239,95668787273862),(240,100067236438150),(243,7301964598591474057116801623982150),(247,833262149740863630),(253,109413823348873),(265,95669055742090),(266,128654538801323),(267,128654404575370),(268,128654538793098),(272,116010692018355),(273,1393962651979319482909129561413858739888791586),(274,1094503915960090771),(294,1135043453861634153),(304,16617053857906804223007045228454756369),(306,549505682912297022),(307,123616834470152191827386402),(317,139104597016733),(324,95663820357678),(326,4868293345967603203088656224075916),(329,963870386016665623),(332,16616688732438838669006218255830958086),(334,103916131229862),(338,100067639189650),(339,133053122248883),(340,133052988022930),(341,133053122240658),(345,7545363418564829420328417107804242),(347,299615645129809845766020522016),(348,38690238463185093172600885),(350,9150548901257127116862),(358,869298643206905886),(363,122406174417886809864421391),(365,5571448169104933314598),(371,6789226075724801294471),(379,851243555451494426),(380,9335016377732847435862),(409,1116998273120780461),(410,74960522106096258303393944),(416,549472143847866410),(417,549472143847866394),(418,3947882487940049616922),(426,563016481123033141),(431,123617277192009961460531234),(432,549917575046620482327054290106775834460189),(433,576529479364313165),(435,2515266397298923014271456770277404),(444,5111711971772919535653629929406612),(446,1049431082355728518),(450,1085473625149415454),(451,4612167936026263920666),(452,9335151504963860447420),(458,4169243409676597714961),(462,9187577558970179969174),(471,1522279351851835410),(477,14794739153262386675778),(479,16913031324),(488,531472590087725078),(492,247614002861602096447494873094),(493,12027736546106405347334),(498,113263121064070),(499,117661167575174),(500,117661570228358),(506,16443531443),(519,8966090515553747280019),(520,1486246156249423882),(528,1053957775351300234),(534,299615645129814349365647892512),(537,1094502817858248858),(539,62871706699349633019265160),(543,9335151511563211866284),(544,8154384215269987958920),(548,17614299417868618262716115117912145986),(552,4501487493026295537711),(554,76473524235177996792119450),(568,941365585442832528),(576,65289410570967669760229521),(577,554004882479767584),(580,282281160255261575416230772770),(588,1089988771796639890),(591,38690090875726655973589040),(593,1094493471136735379),(594,9335079443522672713922),(606,134702188167317),(613,531473140380385302),(652,8707655931444491026493),(660,307039356319737415769300418588),(667,9335079443521531822237),(671,873796744135131270),(673,316948316615754797159429693465),(675,115462278144147),(678,133605830877331),(681,1139544858761240749),(685,1026935627563204762),(688,1094498968359321746),(689,130307833077937),(690,968389382431228038),(691,1982691),(694,2535600817311215543840439949131810),(695,8965946382771740328104),(700,38690017061723814897672240),(713,2454431560583041301546289728946210),(714,11677712430),(717,13282160193960348811304),(718,2434149150677748454006948261855266),(719,133605428011155),(723,136355549880488),(724,131957033337000),(725,74962293209714411527602344),(729,549497984988717133),(743,2535581006945081608010490848862222),(745,168800160858396484364908356664655144878146),(747,103916064104594),(753,1085495067303846033),(754,576522880616620064),(755,1080994218401956012),(756,1135037413930541228),(766,8929052894624254124201),(771,1139547611097211064),(773,1135041812513890484),(774,783705505234690097),(780,1117010363922989118),(795,76473745663681218561597640),(796,37783175123059703584088106),(797,599218596354145338991917260814),(806,76473598022154291630325941),(807,1135043461982863572),(808,9150688575525389566132),(809,1117027414004367540),(810,1135041812513841332),(811,1135043461982617780),(824,2596457950851631942132952361041952),(826,316949224453826638554708967456),(827,477893216661584924001178419280),(831,8892357580805304238225),(846,1135035757280321651),(849,15053101678128404447290),(868,76473561164692741804105885),(871,968387179649851526),(874,8929291613994491756756),(876,133605831139506),(878,3800425643785434161174),(880,1393962652810086960464033542832548501860614178),(883,562985691509096480),(886,299615645129814349365647900704),(890,14351864145614343323654),(891,100616656593031),(892,14315123789751604543522),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(896,3318025),(897,14499591230488700059682),(898,14647165183078376472610),(899,14794739135668052885538),(900,14499591248083033849922),(901,14610379820359375208506),(902,120960171851915),(903,6973445756352803045424),(907,133056611459195),(908,80273610948638),(909,1080959577744744497),(910,3187015),(911,14647165200672710262850),(912,355820107844632593),(913,14942313105852063088706),(914,15052993570294320398402),(915,80273610948710),(916,4169256924873861890073),(917,9664208929),(919,3187027),(923,68915893012521213693763723),(924,1089951383434608754),(925,1080944184179867760),(926,963858291724787798),(929,797205861105492048),(930,3800308532600855978026),(931,702641815480746012),(933,1427416492866919709398011996156749585058431042),(934,38690090632502035968614432),(935,1116972981198831736),(936,1053922586415644778),(937,125903880405126),(938,1917155),(939,1859759),(943,136355885244595),(944,623997044361371742119478616244),(948,544971292731129894),(961,684627416971264024),(962,1121523863249158325),(969,623997044361407790157951033511),(979,136355885326525),(980,9187523484988258820246),(984,62127709175822),(995,576509136116899857),(996,4538295406734017486879),(1012,58337349238422802915295372),(1013,819735405792378934),(1015,80273610948666),(1017,864771402066083904),(1018,396364600662482975),(1020,927821796849270862),(1021,9150404801458388541468),(1022,963869287847886934),(1023,544997684231471129),(1025,47833453879321),(1026,101716839293074),(1028,11678310537),(1030,47834259185689),(1032,120959836332171),(1033,1135006073687965820),(1036,1121502422503882782),(1037,1094493471136932041),(1038,4722911480553876873264),(1041,9335174027911947329752),(1042,292760367212609550),(1053,14362787959),(1089,136355683942519),(1090,116010759078035),(1094,562985691509030944),(1145,133605160050886),(1146,8855301942176215605295),(1147,43985767317574),(1148,62127709175878),(1149,64878166204483),(1150,64878166204451),(1151,1026942225639678146),(1152,1139547609419415733),(1153,2287612463763440263185),(1154,38688024583651682209234961),(1155,3800470679781707800623),(1156,136349643227225),(1157,684613671397957721),(1158,1117024659184681049),(1159,38689795484596856347164689),(1160,1117012018828288152),(1161,8412692696941886718105),(1162,1049409089505460272),(1163,105565331505215),(1164,38690090871222504912330807),(1165,576509136184016927),(1166,576509136184287263),(1167,131951059845201),(1168,824256600021844102),(1169,4722915988551550877758),(1170,9335147001364232749195),(1171,752166015937077346),(1172,55617340012309531570528354),(1173,129207381934287),(1174,100617260548153),(1175,1026940026280878283),(1176,8412670175645416308881),(1177,9334921799940508549150),(1178,1094475876802936979),(1179,120960373383315),(1180,2515288693821595256373964144181282),(1181,38689795484596856347287584),(1182,8855139778499468304443),(1183,6825871834553210798168),(1184,101167352135703),(1185,508958440845156369),(1186,8412683683694915035271),(1187,14362288247),(1188,16644751479),(1189,136353804632183),(1190,16644489335),(1191,120959836217483),(1192,70729760857329034072547342),(1193,133605831139509),(1194,62128581632032),(1195,1135043461982617785),(1196,544997684566941737),(1197,118211527385238),(1198,544997684231585830),(1199,38690090871220856651710520),(1200,101717040849042),(1201,139104596893867),(1202,121503618818080),(1203,76472675527300427052957836),(1204,1121523864993988761),(1205,1139547611231568050),(1206,4722659249833994616863),(1207,851266649557827642),(1208,1121530463808848073),(1209,64684283546847403920375894),(1210,55314591967526261657600136),(1211,4722659249834732945440),(1212,1085473625417785504),(1213,12885958686),(1214,576511335207272479),(1215,86322065752122),(1216,12885958714),(1217,1134987379708313724),(1218,9298028309044847181980),(1219,2028448957264014187371642338213922),(1220,1067459227176771744),(1221,1139531664957218976),(1222,139102114128026),(1223,139103590416540),(1224,105558351282222),(1225,13087506587),(1226,1802435),(1227,16980418780),(1228,968375087236792473),(1229,869298093920985248),(1230,1139516820342284448),(1231,139104060121269),(1232,9335079443522337177794),(1233,1117010367546597430),(1234,1121530462063755417),(1235,9187573042176412975271),(1236,614054529363309102598229131288),(1237,9298028306845622304814),(1238,4722929496602459209788),(1239,14315123807345938333762),(1240,16980418748),(1241,22655661838786822224967718204965592426072089526303),(1242,623984044054865815372004843545),(1243,120956615057555),(1244,1139547611231617208),(1245,16309330098),(1246,118761685434515),(1247,14430003350),(1248,9187577560622870315190),(1249,1121514518809747640),(1250,1139547611231699122),(1251,9298028305192797995054),(1252,1139547611231748312),(1253,16644055070),(1254,16644571265),(1255,136351656714294),(1256,1085473625686253728),(1257,1139543209829310624),(1258,66801121396443998319747208),(1259,11677458478),(1260,516143),(1261,1425471),(1262,120960373612683),(1263,1134992872366907451),(1264,85768752603197),(1265,1089956879381569597),(1266,12886327359),(1267,4722659247634971361311),(1268,990907377212604554),(1269,35666521691353802938302495),(1270,1094498968694866066),(1271,4353895520541424082966),(1272,968384983914987671),(1273,116560246309013),(1274,968391031765778567),(1275,8929048386074810925190),(1276,7563885732483294199948),(1277,16644055142),(1278,16309330130),(1279,216198623187427342),(1280,16242098295),(1281,10469818395),(1282,16644964481),(1283,16711983288),(1284,972895730904776839),(1285,133605831188693),(1286,74051429362879338532765721),(1287,517946946456313882),(1288,1121529912375025817),(1289,972895731307823254),(1290,534855084039548722297055371362),(1291,563012083009683516),(1292,36876591452328370553446455),(1293,65289669010057027776749704),(1294,797171222059499534),(1295,1135037413930401964),(1296,3947882487389488463886),(1297,4353827965996116467737),(1298,1135043453391888414),(1299,797171222059466766),(1300,9150548901257127116859),(1301,128654740119690),(1302,1135028616293875868),(1303,36876480731324932969422895),(1304,1139516820946133137),(1305,1116988373153439787),(1306,4722911482202070376473),(1307,9335174031211018780849),(1308,576522881690099729),(1309,626472924476817976968210743453),(1310,35667111987164711735410735),(1311,75263602093183216416292912),(1312,15369437304),(1313,1121530463271854264),(1314,38688024583653332080656413),(1315,517946396499173414),(1316,5313238816110040973342),(1317,797171222059499558),(1318,864757652734271518),(1319,4353900032386247614511),(1320,128107534688406),(1321,76473745650139080577949864),(1322,1139536064882999490),(1323,9335079437474352136386),(1324,3800308532600855977998),(1325,4353683833214512390169),(1326,1139531664621740211),(1327,76472675351636949022367842),(1328,2914864813214439620625),(1329,7748326135675679866912),(1330,134706416558269),(1331,139104060407989),(1332,10470162465),(1333,7785075503138874343474),(1334,1103514963975757970),(1335,58336906516558436010918024),(1336,6973445756352802979872),(1337,131955220938833),(1338,1597594),(1339,5132046373649147766939112098938968),(1340,8855301948225745174700),(1341,36876185380734129878220847),(1342,129205501804608),(1343,8412670174545636294850),(1344,133605092835482),(1345,563012083009585200),(1346,7084252354570109820987),(1347,74962255829788020691124280),(1348,118211594215559),(1349,8412710712439907877058),(1350,486447590205251631),(1351,936862535503896711),(1352,118211594494102),(1353,968389382498336903),(1354,1116998273120706712),(1355,14094540954),(1356,864749956622573611),(1357,9298280542513911234761),(1358,1139547611231649980),(1359,6604483851631378907162),(1360,316950433453563861359129321528),(1361,1139516820946280621),(1362,8597205120342162858031),(1363,4722911480554212614192),(1364,7084382990303103352984),(1365,9187577558973133029576),(1366,72542670448848202592682128),(1367,106115020226720),(1368,869294795654430866),(1369,9298276039463032791218),(1370,36574359866792833389576223),(1371,58337054090517623562469515),(1372,4722911480553876881456),(1373,22198853356447099943366532446282741093147213029401),(1374,106115221528736),(1375,139104060383445),(1376,626472924513747514806054297794),(1377,995365892701945888),(1378,1139547611231781084),(1379,508958440845213713),(1380,544999334170386520),(1381,16913006721),(1382,4353683833214512390166),(1383,133605160050838),(1384,139103993176218),(1385,38690090632502035968426009),(1386,9335174029561348661427),(1387,510078449015259443174920552480),(1388,553978492321464352),(1389,553993337540182041),(1390,1121530462063894697),(1391,136905573990569),(1392,8855405545307201470523),(1393,553991138517336086),(1394,995365892702011424),(1395,7748542308457793650720),(1396,1121529913046376658),(1397,4722915988552356184126),(1398,4501275802401184669725),(1399,1053963273178300620),(1400,1139544311153000629),(1401,4464404833902378024992),(1402,4501537040869876047934),(1403,8744666513181148037259),(1404,8929048386074810925199),(1405,109412682498185),(1406,869298094524833945),(1407,396360202146021393),(1408,1121529913046393045),(1409,4353895519991131004953),(1410,7453178230496327041056),(1411,62128313196576),(1412,62129655578703),(1413,869289846577012881),(1414,423381800648318990),(1415,16174006318),(1416,4722911470106905747488),(1417,4722911470107777826841),(1418,869295894494970001),(1419,97318457368710),(1420,1139516820946157725),(1421,100063947743286),(1422,7121271967153038532638),(1423,4722929484506018873373),(1424,6752310067379282534534),(1425,423388948413816864),(1426,4722929497700561305659),(1427,55616491349509745386070151),(1428,292768064666533913),(1429,869295345343209638),(1430,85772108693537),(1431,508942495175229454),(1432,118761685926023),(1433,1049444827861950624),(1434,4243215040154167599151),(1435,7969961829224957935810),(1436,576522881958797360),(1437,360331405596811281),(1438,4722915978655342190654),(1439,63475173277808086433841299),(1440,977351494192562208),(1441,828762948696916136),(1442,4353895520541424107599),(1443,15906521293),(1444,2914864813214439653407),(1445,35667112131297494145056847),(1446,531473140380483654),(1447,1089992070465749194),(1448,76473265800575191207313440),(1449,950360688727310483),(1450,1121529913046130869),(1451,76473745663674070997852354),(1452,38688024574639534145527825),(1453,1121496923670519958),(1454,74961333870937287085834423),(1455,38689795484596856615723040),(1456,76473745663678469782438082),(1457,131957033336999),(1458,623997044361407790157951041703),(1459,106115221553213),(1460,129207381934285),(1461,9298276039463033012434),(1462,7933045808784206905479),(1463,508963388580814922),(1464,4353900032388126924879),(1465,53199119357155448965939336),(1466,123314123327853821482778641),(1467,1026937276696379469),(1468,15053106169082238533698),(1469,129207851778258),(1470,896268008262590478),(1471,4722659247085215547417),(1472,123615100291544634567647238),(1473,1121530462130938039),(1474,48383880863775),(1475,576509136184401952),(1476,914282406772072462),(1477,563012083009781840),(1478,106114683740217),(1479,4722897966455855759419),(1480,4612230989720588820512),(1481,309519165185838469283072827406),(1482,36876591452328371157786706),(1483,37783433282878050847334432),(1484,4353949574183454040134),(1485,1139531666299707580),(1486,55617339886177951920021546),(1487,4612231017211802476632),(1488,1139544862318100653),(1489,4722659249284574347289),(1490,122105197422654854925770786),(1491,6825871803763126566944),(1492,4722897970853902270523),(1493,4722911480552333115422),(1494,2535581007851665260734022372622370),(1495,9335151511563212128460),(1496,5132066196407620016681475903127746),(1497,76473745632148872733720770),(1498,14764630091),(1499,118761684885527),(1500,9335169527061367455956),(1501,869298094457725081),(1502,118211594076231),(1503,133605092352135),(1504,1139544311555858642),(1505,423388948413816861),(1506,1974318),(1507,70427898814747242860322966),(1508,7933036814230610911367),(1509,1121530463741477031),(1510,118761684885575),(1511,626472924476817994559859818664),(1512,1121515067826962569),(1513,1139544311555875029),(1514,972895730301067417),(1515,1139544311555612853),(1516,133605831155925),(1517,968389381894381703),(1518,810742502202212376),(1519,118761685434439),(1520,391843957598208031),(1521,103915527168138),(1522,1094492920508293259),(1523,1094493471136735385),(1524,14765211723),(1525,508958440845205521),(1526,8634067131677480796298),(1527,534855084556336815274632355976),(1528,1103448436743397464),(1529,4722875441310490812448),(1530,1139544860908757171),(1531,453139857112021750214811942944),(1532,73148646153821141134328012),(1533,1117025756146180201),(1534,534854176828936409132123234440),(1535,563001635836788765),(1536,1026942224498704541),(1537,1085473625417687185),(1538,4722915985253015994430),(1539,9187505488733838868674),(1540,563016481593081918),(1541,972895730502123655),(1542,1121502422705299632),(1543,1139544862318362829),(1544,1089971726278901906),(1545,8707921672961711767707),(1546,549504033309188158),(1547,9187505488733100589209),(1548,1121502421899804825),(1549,5132066196407398601700599095820457),(1550,1121523865061171353),(1551,14765605011),(1552,1139540462862344349),(1553,1139547610493149365),(1554,9039931532844889342146),(1555,1121529912375042229),(1556,1121515068766740661),(1557,1089992620221554834),(1558,1139539913106366621),(1559,1121523865061089449),(1560,65288746528717261354746001),(1561,1139544860908757149),(1562,869296444452053046),(1563,8892393620597372199057),(1564,1121529913448792245),(1565,139104597278893),(1566,869287647553724561),(1567,9187564044322335940742),(1568,8597155634079757615298),(1569,106115020071065),(1570,1139544861915447469),(1571,54103931915227889714815023),(1572,134705946730703),(1573,60453412252694212653424774),(1574,8412625134700467560602),(1575,7121271971550816567440),(1576,563016481593065532),(1577,869295895300276381),(1578,76473745663674071198998696),(1579,1121502422705299616),(1580,549504032034005054),(1581,62871485144761566481203340),(1582,7121294492848293650486),(1583,12886081569),(1584,38688024583653881232490513),(1585,128107467563142),(1586,119311374540934),(1587,9335174031210683580598),(1588,927847080649941007),(1589,113259361722383),(1590,3800452665383265624078),(1591,11677450286),(1592,544971293200973849),(1593,396364601467789343),(1594,106114214731921),(1595,113260167282715),(1596,131951865233435),(1597,134156727894231),(1598,72543149739890959968714766),(1599,8929021365024385925136),(1600,1089970077414260850),(1601,8412584591307564245127),(1602,564559297937638673671957897362),(1603,70729134109445421756694666),(1604,98967590600762),(1605,1491007),(1606,136904567341208),(1607,98967590600734),(1608,963875878675734592),(1609,864790096045736000),(1610,37783396492999085888364600),(1611,105564861186112),(1612,65289410570967669760229511),(1613,9335169510015111635099),(1614,1099011912761753775),(1615,1116978479696125980),(1616,1117020815122301078),(1617,1117024659184238648),(1618,75264598406562216347639958),(1619,968389380350853254),(1620,544997683627237393),(1621,8966086007002491936902),(1622,968374537145409671),(1623,1974499),(1624,1139547611231781052),(1625,463918595676954641),(1626,7600878270131204579382),(1627,435806883542358030672054009992),(1628,7195099482442733838508),(1629,4353827965996116664345),(1630,1121502421430018193),(1631,1022384192871030826),(1632,37783396492999086156800060),(1633,788210208870621214),(1634,9335115476166841483452),(1635,616555801939071663091001532552),(1636,129207381500043),(1637,1139532212565377168),(1638,16174104606),(1639,111610900471954),(1640,1139544862318485692),(1641,553993337540452377),(1642,950327147246575638),(1643,139104060145757),(1644,16912441374),(1645,1044953873154768926),(1646,14094123101),(1647,4612235521361185693756),(1648,16913465473),(1649,1121502422369714342),(1650,128106997809320),(1651,62129386946608),(1652,1116976276444995642),(1653,1121523865061171383),(1654,136349643120727),(1655,136353804386393),(1656,76473561092630748780134556),(1657,869295345208991904),(1658,869295345141883040),(1659,16443400371),(1660,128107131822248),(1661,963883580156223566),(1662,1103483076057931942),(1663,869298094524981415),(1664,1089972277175812262),(1665,7121262966551994310710),(1666,4612167936026263937053),(1667,4612235490020875821085),(1668,65288783476248604570755208),(1669,292768064599359517),(1670,508942495779250208),(1671,119311374590104),(1672,1425454),(1673,138548935098401),(1674,8929048386624566739079),(1675,544987237864570912),(1676,10470252679),(1677,18112759891526742782501747786997104674),(1678,1139516820879220912),(1679,1135020365459718225),(1680,927827294809628700),(1681,869298094457921712),(1682,8412584591307564245094),(1683,4612231017210392829981),(1684,76170222544798410382901280),(1685,7121276478999942758446),(1686,8929034878026318676135),(1687,1135020364117237831),(1688,101167351849095),(1689,1094498966211616915),(1690,9150611980242568675448),(1691,1116991675178483832),(1692,4908937397566963815225498938892313),(1693,8449185313039315501104),(1694,9298249001915302977622),(1695,1139543211641249949),(1696,76473708765689469166059693),(1697,4612194984014454849553),(1698,76171477310752275358351477),(1699,124806650757288),(1700,8412526040113757872262),(1701,1121502422705234089),(1702,133605160050823),(1703,123615100178952994481725446),(1704,563012081130143773),(1705,133605831139445),(1706,7121253957703136583710),(1707,1080914493405659166),(1708,1090000867967975594),(1709,5111645120289940033511304726962201),(1710,1121523863517585497),(1711,8412710711340798935190),(1712,516126),(1713,1080994218402005164),(1714,139103052218396),(1715,136903225057464),(1716,47152829894455043832414238),(1717,1067423488015138864),(1718,968374535332282392),(1719,1080943078694838302),(1720,968375087236792467),(1721,10335526995),(1722,927798153926205470),(1723,4722911470107778277408),(1724,10201063448),(1725,1053941280395296874),(1726,1026919682631098536),(1727,927840490828922958),(1728,927841584031326247),(1729,549472143847800858),(1730,481917598943272974),(1731,4243237584543737667631),(1732,1139547611231748280),(1733,15704481907),(1734,16241836151),(1735,16241319991),(1736,963870386016215063),(1737,4243030392569445408790),(1738,117657945194519),(1739,8412526040113757683728),(1740,98967590600806),(1741,1139516820946329760),(1742,3800277003555106447374),(1743,1116992771199459367),(1744,70376932425790),(1745,1094500068206264470),(1746,133606300901577),(1747,133605092892873),(1748,355825057190371342),(1749,57126467852216594332057647),(1750,3800421135787424604191),(1751,38688024583653881769353241),(1752,38688024556625135636045841),(1753,532543),(1754,614090799757515365918439637009),(1755,1135007169910759478),(1756,4501275802401721540637),(1757,16711983320),(1758,4612194984015730008111),(1759,869298093920878737),(1760,138555110088899),(1761,13825065023),(1762,869298093786661009),(1763,14942425704639981224002),(1764,38690238463189493165293601),(1765,828762947891437703),(1766,56825417187140972093513867),(1767,1094498966614499475),(1768,111608014168078),(1769,12214788183),(1770,9187577548526832779416),(1771,8855364996965287247904),(1772,4722659249834733010976),(1773,7600923311625103474720),(1774,576527830432333883),(1775,819738700904062999),(1776,70376932425787),(1777,70377133752379),(1778,64684320575451787437424774),(1779,698125016478736434),(1780,7896075762190894997590),(1781,7896075754493575372886),(1782,2535548816574497813501294384840738),(1783,1121529912375124149),(1784,563017031550378046),(1785,562982392370028573),(1786,1139547609419391129),(1787,56826044448500371395133588),(1788,4612194960923368480800),(1789,70376663965755),(1790,1053959968803962939),(1791,576525630670880827),(1792,1089988765822926907),(1793,626470506071704371203474423965),(1794,2287671011108687552526),(1795,4501523500931586908202),(1796,7896075746796993429520),(1797,1121502422705283232),(1798,15369650290),(1799,67078128672827),(1800,1089999766509543502),(1801,2914864812664348262431),(1802,72540271966747368913895454),(1803,4722875449006468112431),(1804,72543149884024840212119584),(1805,7158165463545855164550),(1806,8412544060560386654376),(1807,16617053857906804223007045228454862882),(1808,2515266397298923036788905084207132),(1809,15052993575241854238749),(1810,614073270333000332911726297118),(1811,117660630130774),(1812,35667149065317487917588527),(1813,806211407535628314),(1814,76473745596106880903979161),(1815,47152829894455043832627232),(1816,74962034856217084521611370),(1817,579399462002726099212512133134),(1818,1116992773615968284),(1819,968375087236587571),(1820,6825871803762186911775),(1821,4169256928722756689952),(1822,76472675437228434505547921),(1823,53198971783200660266270860),(1824,138554572234864),(1825,1089984367776350267),(1826,6789212565475876470904),(1827,76171181649402649597689918),(1828,66498779112442267255906444),(1829,7859033637662647066764),(1830,55617266144289887205113992),(1831,1117021362126258219),(1832,9187564034427402395801),(1833,1089984367642468430),(1834,62870046285209169762017416),(1835,4722915986901679218735),(1836,85771571175457),(1837,1135039063197180016),(1838,4464643547774184857655),(1839,8154420235271450837128),(1840,5111761502068839011908662646652988),(1841,9150512902143969075257),(1842,8412526040113757782044),(1843,1139514620849135674),(1844,4722659249833994739744),(1845,16643973150),(1846,73144734984644371952394270),(1847,139104060145821),(1848,1080962878159519856),(1849,927827290380312609),(1850,515043810768819082324989821067),(1851,864776894657339423),(1852,105561371598912),(1853,1026919682966642856),(1854,12214788211),(1855,85765799551007),(1856,1053941280395296891),(1857,16242262139),(1858,8929278044364891471934),(1859,4464575984433388511263),(1860,8633945489401927565418),(1861,8633724812468215734319),(1862,128656685883470),(1863,4464643547224429158422),(1864,41376136326995845302185680675669270553),(1865,9335106449725394845819),(1866,136355146326136),(1867,15704481822),(1868,85771570913311),(1869,9335169500120178032760),(1870,9335151511563211907253),(1871,869298093987930257),(1872,9298275991627162804271),(1873,138554169598075),(1874,16912441451),(1875,16913399937),(1876,128655075270710),(1877,1080992560945946667),(1878,138554169581598),(1879,74962330004079381444280382),(1880,1080963428250927248),(1881,1085473625417654417),(1882,113253590360079),(1883,5111761493605509850496703740428320),(1884,128650847346794),(1885,133049161834526),(1886,1135006073687965819),(1887,138554706468987),(1888,9335174031208804188328),(1889,16913416315),(1890,4868288397532065798437037877084300),(1891,72543149811948554073620512),(1892,76169927396884433124868127),(1893,1058457524204880006),(1894,9335147007963584495797),(1895,8006715690937836904601),(1896,1085473625686343853),(1897,1080969473886650401),(1898,105563317084191),(1899,10201079841),(1900,76471642491624498616574016),(1901,76170960288477613776420926),(1902,58337312421501896340283423),(1903,85772107784223),(1904,10470228001),(1905,594273484145079396197036458008),(1906,594275903988966985416017887264),(1907,1520416684362655344767104674578458924874963560955048624159),(1908,1080925489059192903),(1909,2821381867769017722143313222800803444875001881),(1910,594249908837065187679654895641),(1911,185597556723477805401380173879687362148216571636736025),(1912,1117005967486820430),(1913,75264229431147795888545944),(1914,136349643120698),(1915,614080524773717556881561190432),(1916,8855085725409878474782),(1917,1139547609419407541),(1918,1135043455740772441),(1919,1135043456009175133),(1920,1135020366264770638),(1921,5111761493604513600183494372950048),(1922,623994322949769726584899174432),(1923,7121253957702868148336),(1924,869295894964707473),(1925,5111783787408652616973935135056022),(1926,614090802635468669987196731424),(1927,10201727009),(1928,1085473625350676640),(1929,594273483259613174206116331552),(1930,138552827412599),(1931,83569729544279),(1932,599217387022443346185119580222),(1933,1089975026022015142),(1934,7121276478999808507962),(1935,7121289990348513452177),(1936,73147133381172415805235314),(1937,41875570405839802294934259797450276892),(1938,576527830432333871),(1939,626472924476808980763803721880),(1940,131957099815024),(1941,8929156447174952468542),(1942,76473450290564718537277563),(1943,35667112104275346087731225),(1944,1551071084913326450394674306402859445308248365328580730905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400012,get4 s2400012 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400012 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bb477785331e61 0xbcc1888eeb0bee 0x276412086df1576 0x3a440a984e50306) (w 0x68a55dcd5b0d4a 0xe8c13f82371cde 0x28343614eeb874a 0x3a0477582f315ca)) (q (w 0x44c36f8e951d26 0x1d2a506c4e50306 0x2b242358429094e 0x1d545eb8a0c8e97) (w 0x27646ad8abb0be2 0x3502506ce9102a6 0x262c78e4abb838e 0x67c34f85331462))) (q (q (w 0x386469c8ee70dbe 0x44c4ec8e850bd6 0x3a440a984e50306 0x3cac6ad86a5141a) (w 0x262e0a989d9141a 0x1a7638b869d11dd 0x13944da85eb1db5 0x1b7c34d8ec68e2f)) (q (w 0x13940c189b50e2e 0x42c44285468e2f 0xc5c59582eb03b6 0x3a9475188e48a8f) (w 0x1c5c2f886df136b 0x42a38bc15313b2 0xbac31481db092e 0x2292506c3171656)))) (q (q (q (w 0x23524d9c4c11366 0xf546a0c8590d42 0xd241b889b31446 0x2cc14385eb0746) (w 0x14424d9c9d90482 0x375435f86230b7e 0x3bbc2a1863d090a 0x60c08989d91dda)) (q (w 0x17dc35284e50982 0x9044d98e191462 0x262c18b84e50306 0x27640a987170dbe) (w 0x14cc6b186c49367 0x10fc1428cf70346 0x288e0e083a50746 0x188c35d89dd13d1))) (q (q (w 0xa8c511837119aa 0x17c42f68755141a 0x44c4ec86df1366 0x54c07984e50982) (w 0x1c5e38b898b062e 0x17ac69c8f130dbd 0x3cac27281831d0a 0x54e0a989d90e2e)) (q (w 0x37cc1d1836d0f69 0x1ff445e88530502 0xf3434285e28e2f 0x15dc4e18b01166e) (w 0x1e9c1e48aee9317 0xefc0d1898b0cae 0xa0455e83a306da 0x31ec2488577021a))))) (q (q (q (q (w 0x2d0c14882a10e2e 0x135a4c5c5eb0eaa 0x31ec2488957096a 0xc6c55982e11292) (w 0x26ce2f587551316 0x18743108dd50a21 0x2e242e1461d8b82 0xe8c11582370c3a)) (q (w 0x23c23087b51bd2 0x22744a488b71be6 0x44c3fe88bd10a6 0x270c786461d8522) (w 0x155c22d80bd0096 0x346413f806b00b6 0x14740ac81a3029a 0x2db2310c51b0a22))) (q (q (w 0xed420f81bd020e 0x27f40868abd0c42 0xa8c30e86218922 0x54c4d98b430542) (w 0x187612081130306 0xbbc26d802f0ac9 0x144428e8f0c93d3 0x2e2612085f696db)) (q (w 0x2cda66acbd916d5 0x2e2269cc3c5096a 0x44c0a989b30c3a 0x12e4288461d8482) (w 0x2acc31385c112ae 0x30045bd8bd89567 0x159468c83e10a0e 0xb846d184db09ae)))) (q (q (q (w 0x12444fe8dc11566 0x26cc4a485f71567 0x255a4d9c31b0482 0x12e45774d399a72) (w 0x18726adc9570792 0x18760a981131366 0x188445e8b2510a5 0x2e245a182a10546)) (q (w 0x54c4c5861d13b2 0x188612081130306 0x31ea4d9cedb1179 0x1d544d984911a72) (w 0x34e618d8dc10bd6 0x227445b8cef17e5 0x2ace18d8ab29ac7 0x2acc6ad87550c45))) (q (q (w 0xc6c69c8d630922 0x44c4ec861d0c42 0x311a30ec1530306 0x214c45a8a0d1d46) (w 0x59428a8491117a 0x1d541a4837b02ae 0xa1c2f583a90746 0xc5c0e081c313b2)) (q (w 0x28342e085468c43 0x2e0c779868e8a8f 0x2ace18b848f19ee 0x2acc6e88ac30a21) (w 0x118404781830226 0x151c6b18153113a 0x188445b81830482 0x151e0a981130c3a)))))) (q (q (q (q (q (w 0x94412f8e090751 0x151c45a8a831a52 0x22f444e88b708c2 0x187431083170306) (w 0x23ca2a3c11302a6 0x14744e183e51682 0x414765851116da 0x2ace24889e9020e)) (q (w 0x18842a38b89062e 0x54c0c181130c3a 0x18762378a828a8f 0x67c1d1876d04a2) (w 0x37cc55e87b51bd2 0x2d0c14882a1021a 0x26ca561c8b10482 0x2a0a4d9c31b1292))) (q (q (w 0x1cf25a0c46f04be 0x2d043b6873d833e 0x28341488df30f6a 0x22d43aa89b31586) (w 0x22f442988b70be2 0x255a4d9c5ed13b2 0x9fc05e49579892 0x23fc02a805b0096)) (q (w 0xefc0a68d190346 0x1244540851102b2 0x28361da8a7e877f 0x2c046728ceb077e) (w 0x43455e82a31386 0x254c24889fd0db2 0x23cc22b8510877f 0x115e2488bd91416)))) (q (q (q (w 0x115c5b5831b077d 0xefe2f884910eaa 0xe941d182850345 0x254e0e081c306f6) (w 0x14440ac816118ad 0x254c50684911502 0x1d5422b8b6b1386 0xc5c24889fd0be2)) (q (w 0x586624865682b3 0xefa22bc9dd0a7d 0x44c2a389b302b2 0x13e42d4415982a6) (w 0xefe18d8b830d1e 0x170c11d82370745 0xe7c6fb45478422 0xdb478f439f86da))) (q (q (w 0x26ce67b868e8caf 0xbac17789e903e6 0xa147848952941b 0x238c5a0877894ff) (w 0x2b0e77e84f1121a 0x2b1c48f865b11d1 0x1bc0ba4b898ab2 0x67c585406f86da)) (q (w 0x216432d8860988f 0x7ec20384d899cb 0x41c0db41fb8096 0xda46914d29820a) (w 0x71c556828f0346 0x37461208b429ac7 0x82c7094df78636 0x237c6a887ba9c13))))) (q (q (q (q (w 0x1d1a709c8e5114a 0x1fbc4c187511a0a 0x67c2f58d629d23 0x22f44298df30f6a) (w 0x17ac1df4ea58482 0x3a9618d8ea51d8f 0x3a0c4ec8a010dbd 0x3b9e20b8ae69db7)) (q (w 0x3a9476d8609077d 0xb146068c570d1e 0xa4406882a90582 0x54c089831b1bee) (w 0x3afc36f4df782b2 0x23b2441c8bd1106 0x242434d8ea5980a 0x3b6e77a8efd09e2))) (q (q (w 0x60c08989d91c32 0x204c78c8d369ddb 0x107c4a780bc9ddf 0x116c4ca81bd00d6) (w 0x3c342ac80330a3a 0x3bbc13f81130236 0x3b6a019c18313b2 0x3bb4019811b8226)) (q (w 0x2362019c9d90be2 0xca4a7c6590cb6 0x374417983110bd6 0x27644418105020e) (w 0x37dc076815902a6 0x1cde1b687368067 0x239a441cea111c5 0x156432c8f0108c2)))) (q (q (q (w 0x3a0c79288831e1a 0x3b6c2788ea09db7 0x52c0374e139c26 0x149c6908995037a) (w 0x3bbc2ac80dd1a3e 0x3bdc28e811b0232 0x27647578105020e 0x37dc07681830226)) (q (w 0xbcc0ac80331d06 0x1be2f68dd10622 0x311c792894f1105 0x37674189d91dde) (w 0x1ba690ce831d5d 0x5640198df701ba 0x2b0a037cdd10622 0x196c3bc40dd8226))) (q (q (w 0x1b7c2ac8b89123e 0x3a0c0c189d901ba 0x3b6c6238eee81bb 0x311c77f4ac393b2) (w 0x24344688d3512aa 0x44c56184f11de2 0x19844764ac38306 0x116457d80bc9713)) (q (w 0x24c035891b08b6 0x9fc6238e91083a 0x18e257dc9d91dde 0x242447688e31466) (w 0x3bd477e84f1121a 0x4140838ac315f6 0xc4403780dd1a42 0x276412080331ba2))))))) (q (q (q (q (q (q (w 0x37dc0ac81830226 0x1be75289088067 0x2764786811b1e05 0x67c2f881830226) (w 0x44c12085eb1ac6 0xb9414e83a51bee 0xb840ac80d10552 0x38cc3b240dd8066)) (q (w 0x254408d855908c6 0x5640c189d918d6 0x348c128828b0bda 0x34415482e5053a) (w 0x44c709411b82b2 0x2c4c44149518306 0x116426885110a3a 0x41c7488951083a))) (q (q (w 0x348405b80ad033e 0xe9406e811b1ac6 0xb94154829d1a46 0x37dc01980d105c2) (w 0x60c08989d90482 0x1ea43b0403382b2 0x118c3bb40ad8636 0x182460640dd9152)) (q (w 0x30fc00382a90582 0x2b43c9811b8482 0xc6c50382eb05de 0xb045138d22815b) (w 0xbbc0e782eb13b2 0x354210479398d6 0xaa438b800d0926 0xbac14881530f26)))) (q (q (q (w 0x1e4e0ac85eb0066 0xa2c1d182c11a59 0xbac17785ed0f26 0x1e4e0ac80330482) (w 0x22f445d8c091171 0x3642f685649107 0x254660882f1000e 0x30243bc87c71155)) (q (w 0x2f42ac8d1f01ba 0x24442f6860f047a 0xa0426c84dd0956 0x8401780271512) (w 0x25440ef8ca11dde 0x9043c983111106 0x56401980ad13b2 0x1e4e089818302a6))) (q (q (w 0x21844788df30f81 0x25462f885649223 0xbc400380d91106 0xcc05689d91822) (w 0x2b22441c15302b2 0x33bc45b88b31a7a 0x30244734a279176 0x11847804a3391d6)) (q (w 0x3ad2561c5550ab2 0x2764123808f1d92 0xe941d1819f04a2 0x358c17582910582) (w 0x386257dc2410622 0x28cc77f4c3f8306 0x30fc62385551586 0x17c41e38afb0012))))) (q (q (q (q (w 0x136426e84ab0a0e 0x77c0178a271512 0x27641208883039e 0x54c0ac8033015a) (w 0x220e3c981130306 0x1de44718b4111d1 0x253c36f4a2791e2 0x2b44ec8a2715f7)) (q (w 0x220c0ac8e830066 0x82c47247938f26 0x2bec4884a2790c6 0xaa416083a5033e) (w 0xbbc14881df000e 0x30fe1208e8305d6 0x347e2aa8afb1dfd 0x327c0a1838711c5))) (q (q (w 0x347c77a8efd09e2 0x30fc1888eef188e 0x2b44418e830f26 0x60c08989d90066) (w 0x3afc575403382b2 0x2c92056c8eb11ce 0x22a442888ad0cb2 0x27642ac80ad08c2)) (q (w 0x393c31c88e8815b 0x23c447688db11c6 0x2c1a31ccafb10c2 0x2b447488ab0306) (w 0xbc4fb40ad8306 0x13643c9c8851822 0x2bae26e888389ae 0x17ac50f84350a2d)))) (q (q (q (w 0x60c2ac845b0c1e 0xea40b281570382 0x44c4a982870746 0x70c18b8d0103e6) (w 0x18e24a9c1590066 0x27645b280ad0be2 0x9044a981c51d86 0xc5c0ac81c31a02)) (q (w 0x33ac03740ad8066 0x13742788d0103e6 0xcc0e18317015a 0x56408989d91d86) (w 0x253c5c488da8067 0x39c45f98d7e80df 0x56651988e8815b 0xc6c5038f0b1685))) (q (q (w 0x254e03786de8c73 0x287e473865911d1 0x235a519ce531155 0x19844544afb8cc2) (w 0x3ae44704b259146 0x2d462f08b509713 0x30fe0598e9b1a6e 0x230268fc36f1da1)) (q (w 0x2d0c68f810d1246 0xb8436c4d218482 0x2cc15e8d211a6b 0x30fe6578bd7187e) (w 0x1b64690cdfd10a5 0x17ac61f8f2d05c2 0x331261fccaf17ae 0x1784140860f12b6)))))) (q (q (q (q (q (w 0x226469b8ca1198b 0x2cc74d88d11176 0x3a047498a769a7b 0x29de2f586d31e5a) (w 0x24826b1c0b30c31 0x33126e8c10d0012 0x32bc5eb8dd106de 0x32860598ca1137e)) (q (w 0x358c650857718f5 0x90461f8d3d14ee 0xd1253bccaf17ae 0x393c47187c10286) (w 0x82c6c14c3f90c2 0x216446a8a03198b 0x2bba6b1cf250cb6 0x124436c81b51dce))) (q (q (w 0x26546908107020a 0x155428e8c3f1ac6 0x22aa61fc9d90482 0x358e43088e31c12) (w 0x228a6fbca2910a5 0x248c42c88d51c12 0x276417781cf1ac6 0x37f624889e89ac7)) (q (w 0xdc461f8d631a42 0xc5c14383a30692 0x17ac05989d914ee 0x297253bccaf0bda) (w 0x3a0c4a94a5d86d6 0x17ac05989d9187f 0x60c0a9803314ee 0xdc45768c9e94ef)))) (q (q (q (w 0x34dc14383a30692 0x9047278ef51a3e 0x32bc5eb85eb1d2a 0x34d469e4aed8166) (w 0x32bc5eb8aed062e 0xaca576c0b319de 0x1cfc3a481e7179a 0x16d421387090776)) (q (w 0x2424037855f0b6e 0x393c74a8aed11da 0x13742fc86a50482 0x238c467889719de) (w 0x13bc27880b30bd6 0x54c0898a7709d6 0x18c29f41e78066 0x1ff2159cb6d0a2a))) (q (q (w 0x2d0a17cc2f91dd6 0x315424889950566 0x265c08385f71566 0x3b942aa82b38a3a) (w 0x3c9c6fb44278482 0x34843aa8bd705f2 0x16de1b78eea85f3 0x288c3d3899508ad)) (q (w 0x27f431e85b7021a 0x17c424886d918f6 0x154e2a9843e88af 0xbe422bc10708ad) (w 0x109c2f8875517ae 0x1b642e08b6c884f 0x9042fb8ee50922 0x1862384c1830226))))) (q (q (q (q (w 0x17c43aa86d91a42 0x109c18d82e10e12 0x54c0c1811313b2 0x3b92384c03303ce) (w 0xdbc622473f9bfa 0x1e9e570885c8e93 0x79c0a981830e7d 0xfe4283473f8e12)) (q (w 0x18f4283c4d709b6 0xbe463d849117a6 0x18f45e542f98eaa 0xbe62f882f89447) (w 0xcc0a981130e7e 0x1ffc45d473f8e12 0x30b253bc8b3116e 0x37441fc8d1914aa))) (q (q (w 0x159426b84db1b46 0x17dc4df849113fa 0xc5c18887090482 0xbcc18d8a770066) (w 0x29de0a981e70e7e 0x22dc45d894912bd 0x12442834ab39166 0x17c43aa8ab317a6)) (q (w 0x1cfc179831b14ee 0x79c0a981130e12 0xacc4aa47098066 0x24346778ef10567) (w 0x1cfe26e82411372 0x34dc4aa85db19ad 0xc5c4868ef11d36 0x17dc39f83110636)))) (q (q (q (w 0x115c677473f8482 0x1d545eb84dd1372 0x1b6467744578be2 0x1d5422b831b05c2) (w 0x2df222bc73f0be2 0x3bc426c808f08c2 0x26e439fc90d19de 0xc6c39f4a7789ba)) (q (w 0xbe617c84dd14ee 0xbe418d8acf19dd 0x1c2426e84f108ae 0xcc0a981830226) (w 0x118451942f983ce 0x1c2650f86de88af 0x1c2436f84570ab1 0xb14154445793b2))) (q (q (w 0x33aa384cb431d8e 0x340428881f3099e 0x147438481c31d96 0x90408381050aaa) (w 0x27a444287088e7f 0x17dc120873f141a 0x297415447098482 0x16c02a80bc8e7f)) (q (w 0x7b40d88ecb0a2e 0x1cfc1748b4303e2 0x156428e845b132a 0x41c0828e190aaa) (w 0x2b9439f4a0d8482 0x283417589e9110a 0x3a0c22b473f8482 0x1d2222bc7090e7e)))))))) (q (q (q (q (q (q (q (w 0x3a141b785db0ca2 0xc6c18b806f015a 0x276477284570622 0x2d0c00382a8815b) (w 0x192468081f303be 0x23b222bcceb0d22 0x194677a806f1752 0x13c4328831b08ad)) (q (w 0x276412080ad09ba 0xcc0a981830226 0xf62056c2f903ce 0x160c3da81d50a42) (w 0x1db42fd873d0b0a 0x11ac2378467151a 0x22d42ac85550abe 0x280445988b710a6))) (q (q (w 0xaa20eac8af1172 0xefe5a183bf0c92 0xf664ee89950361 0x2f2c0f68c0d14ca) (w 0x133c1df81c31a02 0xefe22b8107020a 0x21622fdca7b10bd 0x2e242fd866114f6)) (q (w 0x30341a486df1d06 0x33dc54981df03da 0xbac17782911796 0x17c474181d5077e) (w 0x75622382410306 0x7541dfc06f1e55 0x137422b83be83ab 0x5c20eac24103aa)))) (q (q (q (w 0xc6c1df45fb833e 0x276417c80ad03aa 0xce0f3803302a6 0x2b63ae8c030f49) (w 0x15642aa84630a4e 0xcc3ea87e70636 0x1d7418b8a7e82a7 0x44c2ac846303ae)) (q (w 0x34e405641d58066 0x15642aa84630a4e 0x1f9c4ec87dd0cb6 0x1f540a981d50fca) (w 0x30243f140ad8066 0x27640a987e5015a 0x1f5470a80330fce 0x32f416640ad8066))) (q (q (w 0x29fc166415398ae 0x196c60a41d5874a 0xcc08981d483af 0xc5c6238c8e83cf) (w 0xcc0f382f98622 0x5ec77081950eba 0x2b60198113015a 0x16845a18cf7166d)) (q (w 0x1a446ab81e78b46 0x13c43f2831b19d6 0x2b426e84e50fae 0xcc3ea82410fa6) (w 0x54e0cf8152877f 0x1e940a98d6f0c05 0x162c3f383bf0a4e 0x1a440f387e108c2))))) (q (q (q (q (w 0x13c43f2831b19d6 0x2b426e84e50fae 0xcc3ea82410fa6 0x6540a9875c83cf) (w 0x1f940f383bf9dc2 0xcc08980ad09e2 0x3be20f3c5ed015b 0x54c6b446518066)) (q (w 0xcc0f387e70ca2 0x162c6b78a488ca3 0x13742f687e119d6 0x44c05683bf0ca2) (w 0x33dc4e147098066 0x1c2453f8b430b52 0x33ac34887d70bda 0xefc32884dd09ca))) (q (q (w 0xcc08982410636 0x9540dc40ad815a 0x11ac1858aa71b8e 0x155434186350d56) (w 0x196c2c68ac91a2e 0x1f643e287d10fba 0x1f843f284f10fce 0x1d7417c81d48617)) (q (w 0xc2c0bd8ee1032a 0x44c01980ad03ce 0x2d0c1508c8e815b 0x1d545ab8f2683ab) (w 0x2fcc3ea85f103cf 0x26e426e84050b52 0xefc3e987db1b12 0xbe618d86070fc2)))) (q (q (q (w 0xbe43f1869f1809 0x1f3408989d90fba 0x3b8217cc0ad0066 0x1d72185c17b1632) (w 0x6567708195188e 0x27642f58e970dbd 0x345c3a58554877f 0x1f44328c58d0cb6)) (q (w 0x184427886a50fb2 0x2b432d83bf0fc2 0xcc17c87e50fba 0xc2e05681130616) (w 0x1f821dfc36f16a1 0x1f643e883bf0ca2 0x323c30884f10d4a 0xc4418b8c8f032a))) (q (q (w 0x1f9405681130616 0x39b401987dd05f2 0x1f7432d89d90f9a 0xce01982f90fca) (w 0x338a056cac70ee5 0x43400480130362 0x310c1b6800f039a 0x1dbc6218d96832b)) (q (w 0xa3a17cc1871d32 0x37cc3de430b846e 0xe821dfc8eb10ba 0x65457e46ab86f6) (w 0xb3c6064709940e 0x2d0445e474b9d62 0x1e6c5a087588edf 0x22da506c7a30f3a)))))) (q (q (q (q (q (w 0x1dbe45a876d0ede 0x33aa50fcc050f3d 0x97c5f584dd122a 0x1d642f5879d08de) (w 0x173c3b549158066 0x61c3ba877b0eda 0x9440fc89691c32 0x27640ce87091832)) (q (w 0x29a42ac45cf98d6 0x30622e7ca730b9e 0x28ce0ce870903f2 0x151c0318cdd0aad) (w 0x102409b80ff0a7e 0x33dc1fa84bd077a 0x281c5a1810d0b52 0x29a4613869114e6))) (q (q (w 0x173c26e8ceb1466 0x16b412085eb0be2 0xdec60643f5922a 0x28cc1fa81c103f2) (w 0x173c26e8ceb184e 0x24542f585ad0be2 0x310c519876087eb 0x281c5b28d00897b)) (q (w 0x2ab40928b828a8f 0x151c0e1874b0c72 0x90448a85eb07ea 0x2f741b48c5687eb) (w 0x37cc3be8657033e 0x1e8c53f8b430522 0xb045a145cf8f12 0xa1413f819506f6)))) (q (q (q (w 0x173c0d08c1918ae 0xcc1208a0707ea 0xfd62c68a38832b 0x1e6431cc69b1245) (w 0x27643c487a30f42 0x3644fb474b8066 0x136426b82ef005e 0x1daa3b0c1031332)) (q (w 0x1dd43bd876d1726 0xbbc0818e19030e 0xea4635825103da 0x276412085f1155a) (w 0x24562f581950e96 0xbbc51cc3e303bd 0x292608189e909b6 0x23c4456881d11b9))) (q (q (w 0x245240ec69b11d6 0x24560ca874b033a 0x106422285bd00cd 0x5741f4840b079a) (w 0x40c29f80e502ce 0xbbc17489d50276 0x1bdc0fc81ed03ee 0xea401b809f038a)) (q (w 0x6742f88afd155a 0x17ac3a5891509ba 0x11160ca8dc10482 0x17ac2f88a691c31) (w 0xfd445945bd888a 0xbbc0ef8d4d0eda 0xefc48884e31d6e 0x29a41208b430522))))) (q (q (q (q (w 0x138c48843bf89ba 0xbbc1748eb70522 0x7041bd83a303da 0x1d2c2f883bf0386) (w 0x111453485eb032a 0xbc0ef43bf8b7a 0xfd626c82ef005f 0xbbc24681f117dd)) (q (w 0x254a222c10309ae 0x27641df85bd9d86 0xa845ee43bf832a 0x174408749159686) (w 0xc3438a87070776 0x2b2434186330c6a 0x43e32d858d06c6 0x34ea186c1950e95))) (q (q (w 0x35fc69b810d08c2 0x9441428f071686 0x195c2f88c430752 0xdea2e8c2410342) (w 0xea455e82850ade 0xa14355456f874a 0x15ba31ac1c30382 0x6840ca82410ba2)) (q (w 0x3402186c3bf061a 0x16f21dfcb431a5a 0x6560ca89d9061a 0x262c14086671e45) (w 0x17b43cc8241122a 0xc360198195141a 0x28341868b3d0c41 0x1e640ca89b513b2)))) (q (q (q (w 0x196c6ee430d8066 0xc342e787a10adf 0x1e244da8241029e 0xc360198799032a) (w 0x287a2e7cd050ef9 0x1e6c3cc85cf061a 0xcc4ec87890f46 0x2302186c195136a)) (q (w 0x173e0868c890ade 0x174657e836d1a6e 0x237446a8b410ee1 0x171c553462191ae) (w 0x2d0c15085d08d57 0x1c1e4da82410e12 0xbbc0818b3d0edd 0x188614381ed0c42))) (q (q (w 0x1c1c0ce89b50752 0x1c242e88b428e0f 0x90462183a9050a 0x173c72245d1833a) (w 0x26d41208b430542 0x1c566ee88588b9f 0x1c1a3a5cddd10c1 0x6544da89d90ba2)) (q (w 0x37cc3dc45d1861a 0x1a42383c85911ba 0x2d0c27e8a4919ee 0x2cf438b876e922b) (w 0x6544da89d9122a 0xa4438382a1061a 0x1c5e2e882411686 0x1c1c38b89231221))))))) (q (q (q (q (q (q (w 0x17441208b430522 0x1c1e0ca89d9136a 0xdec4da86210745 0x1c1c310c1c30382) (w 0x1744186819513b2 0xea411985ce8e0f 0x68431a81a1074a 0xc340ca85d10e0e)) (q (w 0x276425e89528b9f 0x173c1868195136a 0xa3c08d82ee897b 0x1a3c69183a5024a) (w 0xb140e382c11706 0x9043108b43077e 0x173c186819513b2 0x26d44ec8953097a))) (q (q (w 0x254a08dc5cf032a 0x2d0c1df82c118ae 0x12f408d81a10c6a 0x2764120830d0b9e) (w 0x1d7208dc195136a 0xe1414287e10c3a 0x2bf41d482cd04a2 0x31b20cac19d1886)) (q (w 0x17c423787d518d6 0xa1c3ef87d70fc2 0x30640ca89690eba 0x6743848a3302a6) (w 0x6562b787e482a7 0x1a6c019877f02a6 0x46c3ee87cd0fce 0x13f4222891482a7)))) (q (q (q (w 0x1f5c3338ddc861b 0x1f743e68241061a 0x1f340ca80330efe 0x1f9c34d81530fba) (w 0x16a20cac11b0f9a 0x5ec5348eb30c6a 0x1a3c26e85010aaa 0x26b43f2862b1706)) (q (w 0x1e94293835b18a2 0x1f9c0ca87e302a6 0xcc08d877f0f9a 0x54e49187988237) (w 0x1a6c18d87a113b2 0x46c18c87890f46 0x1a84491411b8066 0x27642f5879b0f32))) (q (q (w 0xcc05987a10f12 0x196c3cc41958236 0x1e5c51d830d8f42 0xdc45dd80330f1e) (w 0x33dc28843858236 0x1b140f68b2b0b76 0x14cc3cd828f0d86 0xe1436f86a10b6e)) (q (w 0x6543c489d90482 0xdc45dd8a310746 0x18ea147c0330236 0x1d64758828f0102) (w 0x9041d18a3104a2 0x2eec0ca877f13b2 0xa3e019811b06e2 0x1a842998c2d0f35))))) (q (q (q (q (w 0x1e845ee81530f12 0xa3c188831b062e 0xcc4ec83711776 0x130479341538236) (w 0xbbc2f884270eaa 0x10145e58ee30b52 0x36244dc863d09ba 0xcc3bf8edf0236)) (q (w 0xc34147c19502a6 0xacc53b43858066 0x17c43c88ee319de 0x1dfc76f811b0482) (w 0xcc0ca879d02a6 0x2e3c3cd428f851e 0x27641c2828f0567 0x1e62147c0330f12))) (q (q (w 0xcc147879f0cc2 0x1e7c34f89d90dbe 0xa3e0198789051e 0xcc147831b0619) (w 0x1e444b286c4861b 0x1dfc76f85f10bb6 0xdbc0ca879d02a6 0xa3c188831717ba)) (q (w 0xc34159811b0066 0xce019878913b2 0x28dc5118ecf1831 0x37f20cac3191372) (w 0x6544a4828f8206 0xace18c85eb0be2 0x34dc186c4dd0889 0x22ac3bc8bd70f8e)))) (q (q (q (w 0x347c65785ed1292 0xe1618c80b31d66 0x393c4a48a9f1331 0x50c36982410566) (w 0xe140ca88610f82 0x3a5436f42b38632 0x276405985eb070b 0x22ec26e88f2884f)) (q (w 0x11346368559079e 0x236c455808f08c2 0x1f040bf88e90be2 0xacc2138195070a) (w 0x46c019815313b2 0x1f1c1868ca08567 0x230445187710206 0xc64759865b128e))) (q (q (w 0xa3c71843858bda 0x109e33686df0d42 0xacc12083851e49 0x12f608d803302a6) (w 0x3a2c429830d0f8d 0x1d944288c89097a 0x17b45eb8385084e 0x3acc68f85eb195e)) (q (w 0xc640a989d90482 0xc36159811b0066 0xc642f8828f128d 0x26641058a9e870b) (w 0x251c42c8a0311aa 0xc640a989d9070a 0xacc32d86d30066 0xdac1428d7e870b)))))) (q (q (q (q (q (w 0x6841d283a9157a 0x118478344279c32 0xea42ac836b050a 0x109c70c81a1074a) (w 0xc3408d80330632 0x11842e98954884f 0x2204457889d1166 0x13a427684e3116e)) (q (w 0xc3415986a5084e 0x109e08d85f10b5a 0x31b2147c319051d 0xa3c21344bd88c2) (w 0x3a4a213c0330be2 0x6841d283a9050a 0x3c9435088df015a 0x46c019831909c6))) (q (q (w 0x109c1c2830d0566 0x2b469086de815b 0x2b6213838513b2 0x216442984e30ca1) (w 0x2b442a884d10ba 0xacc08d86110d4a 0x12941ec40ad861a 0x124454984db09ae)) (q (w 0xf664df86a1118a 0xbbc2228a3909b1 0xf6479244a58206 0x2174328885887b3) (w 0x13741ec8855109a 0x266417782a3094a 0x109c2fb80ad0206 0xc640a986a50482)))) (q (q (q (w 0xacc08d86110066 0x3992056c385061a 0x2af43db836b050a 0x5fc74c83a50752) (w 0x46c05682b382f6 0x2b6019831902a6 0xc3605985eb187d 0x1bc50084fd08ad)) (q (w 0x2b479283858632 0xf66120811b0066 0x2364454808f0979 0x3ad425e442791ce) (w 0x1a7c42e885910a2 0x38044294427884e 0xc341ec842708af 0xf6608d89d9015a))) (q (q (w 0xf643b084dd0e7d 0xc3418c82410be2 0x46c4ec8033015a 0x276412083851d0a) (w 0x2b605680330236 0x2b2186c55f14bd 0xc640a9811b0566 0x181c0ca40ad8066)) (q (w 0x11143eb41958632 0x118c68b84dd09c6 0x17b43ae81d50faa 0x1f9418c8eb31a3e) (w 0x129414741d5832a 0x90426e84e30fae 0x1f8432887e50632 0x18440ca87e503aa))))) (q (q (q (q (w 0x54c08d86a50482 0x1f743ec87d10066 0x39b43e64195815a 0xcc0ca838503ab) (w 0x2b412089d90236 0xdbc1b58d54832b 0xa3e0d083a50752 0x2b41478a690329)) (q (w 0x46c0a980330632 0x2b60d08b148067 0x136208dc7b71cc9 0x199c45b4153805e) (w 0x199c3da419591ae 0x2b1c42e42b38f72 0x2b1c47543858eca 0xa8c49043d98ef6))) (q (q (w 0x11167178862884f 0x12a252c65b11c5 0x2fe05c80bf0806 0x22aa25ec36d13a1) (w 0xdf22b7c779010a 0x1a94751437d83fe 0x173e12088f48b6f 0x377a219c5730865)) (q (w 0xa14783457385aa 0x181e39e804e8ba3 0x34921a3c123068d 0x48c1a2461d9182) (w 0x15062a08c6c868b 0x1ea2310c0b31575 0xdfc6d74635862a 0xd8e37183628e0f)))) (q (q (q (w 0x2a9a29ec53d1621 0xe0448247098dd2 0x1cf632f8e5c8e2f 0x29ea39fcedd1da9) (w 0x15ac2ce47618d42 0x16761c58a588ad7 0x36c23b7c18516b1 0x29d4626478f830a)) (q (w 0x220637586808f53 0x1b7a0d6c1ad0531 0x14ec6da42998a8a 0x151632d86828a77) (w 0x19c2457ca0716c9 0x358471246718d9a 0xd863788360918b 0x364a00dc1ab0035))) (q (q (w 0x1bac29e41ab8246 0x1d8609187608a7b 0x38a247ac6f11c2d 0x48c68549058cce) (w 0xa661c78298922b 0x19c24c5c5d91825 0xe041b046718db6 0x2746231854086c3)) (q (w 0x23b2053c3c5014d 0x348a4eaca8d0abe 0xefa506c36b1d62 0x33ca50fcd0103da) (w 0xc446cd4a33850a 0x121c14b85929473 0x184c30a85cb0b9a 0x1a5c316855f151a))))))))) (q (q (q (q (q (q (q (q (w 0x164e2f888a8890f 0x21422e5cd750fb9 0x1d922e6c85907aa 0x1e22309c7770d3e) (w 0x1e2230ac79f0d3e 0x333a316c79b0d42 0x18a428a85110546 0x28ee1db86228d2f)) (q (w 0x2172524c5c70e11 0x33a44294a599bba 0x1a0c604824c94bb 0x29de1b48d3694bf) (w 0x122253dc3690741 0x36f44ac83550ad2 0x11942a044898b8e 0x218c50b885a88cb))) (q (q (w 0x22d4273879a8ad3 0x20a4660883089cf 0x20b44158289105e 0x29fe0918384942f) (w 0x29fc546c4e310a5 0x24443f24a9f8246 0x1a0c52f8bfa9223 0x2174524885894bf)) (q (w 0x22aa553c85b10c6 0xcc5874ab38be2 0x2b862718ac89577 0x26d20acca5f02b1) (w 0x17d44284a5f8be6 0x218c2e38b0915db 0x1634091885b10ba 0x48c430885d10b2)))) (q (q (q (w 0x1b7c01985950be6 0x2524019859514be 0x2c4652f86de961f 0xe94139826d14ed) (w 0xdb44cd4a778752 0x2c3e55d8b0e9337 0x20c441386ab1051 0x944019882b105e)) (q (w 0x209e5b38a168d57 0x20a646b825f0ee1 0x20ae1d983c116b9 0x18746bd8a491ce1) (w 0x20c6136827304a2 0x1aae3558033104d 0x209e12088311355 0x254a418c123154d))) (q (q (w 0x20c61288831136a 0x1de46a185f51155 0x20c447888e911c6 0x1aae355825104f2) (w 0x217c42e8cc110b5 0x2ef42c348318246 0xaa40e782e501b2 0x1b7a2c3c2c11a02)) (q (w 0x1bc4da83491062 0x157c2c389289063 0x23ac47288dd049a 0x261a126c06f11de) (w 0x73c2c285910b1e 0x18bc2d982091e36 0x1ac435a85b50c62 0x218447185c70abe))))) (q (q (q (q (w 0x225c46788e911b6 0x93441888ed101e 0x1bc4da83a30692 0x2162104c6ab161e) (w 0x218c42f885d192a 0xbcc4da86df0246 0x1bc3a5806f0412 0xcc2ca4209936a)) (q (w 0x161e6a986b0849b 0x1c222c7c3a30692 0x1d542c785c704a2 0x216c2e38209136a) (w 0x1b7c587812310c6 0x163e4da8715136a 0x1ac435783591bd9 0x200433785990b2e))) (q (q (w 0xd5432d88bf110e 0x16461ad858686ab 0x67c3cc8ca90ee1 0xd542ff4597833a) (w 0x9442e3865b10b2 0x161a1aac65b11aa 0x161e1d183490b8e 0x196c46e88d506aa)) (q (w 0x26d43aa8b0f0b1e 0x196c52c43558412 0x26d41aa858f91ae 0x209c4ed86de86ab) (w 0x16661aa8311136a 0x200430883590911 0xd6424f86b086b3 0x18742ca85c70cb6)))) (q (q (q (w 0x196c46e885911aa 0x8244da82510b32 0x328a1acc3550622 0x12261aa831905e6) (w 0x127e278846f0eb1 0x12264da8ddd0911 0x196c2c885970f71 0x16662c887b88b2f)) (q (w 0x171c32d859710b1 0x12442fa8d5a8b2f 0xdb42cc45b398f6 0x171c2cb83a71b32) (w 0x196c46e885911aa 0x1d5458783590912 0xc5c1888209136a 0xd564da858f06aa))) (q (q (w 0x20ba1acc5910f81 0x122658780330b66 0x2c3a2c7c9b50e95 0x171c43089b506b2) (w 0xd6647888e911c6 0x1de4237874311e1 0x2c3c0cf858711d2 0x36f22c3c8e911e2)) (q (w 0x29dc12885950af2 0x171c43085870752 0xd6424488f111d2 0xd5446d88e30b1e) (w 0x8263aa89b50412 0x8241aac5f30499 0x235c31c885c8413 0x12260e185fc86b3)))))) (q (q (q (q (q (w 0x161e1b6826d0745 0x314a2c7c4910a21 0x282c5b545918622 0x8222cbc4910d2e) (w 0xc5c24442099576 0x365436e8aec8b33 0x2184546885910a6 0x68454f45b38246)) (q (w 0x48c430817b0b66 0x138c69b45b3849a 0x16cc36f45fd8ffa 0x1f322d9c9491d06) (w 0x1a7c640462f9d76 0x1a7c42c46319912 0x17cc2d9463991b2 0x1a7c42e45b3849a))) (q (q (w 0x22da355c8e70cdf 0x218238ac8e909c6 0x20c647688278d3e 0x20c42718e011519) (w 0x68457f8764910f 0x216442886dd1b2a 0x1b7c0bd812310a6 0x27bc42846dd9292)) (q (w 0x1a844f788a490a7 0x764740485390a6 0x18b418c8aa305de 0x350442980ed01e6) (w 0x252436e8d211d2e 0x2182079c75517ae 0x138c69046dd951a 0x3cc36e8ddd1d2a)))) (q (q (q (w 0x1a8427340f39292 0x3ca273ca5d1d2a 0x8242d985f30bea 0x9cc1d440f3849a) (w 0x35fc23086768b67 0x16344a486778bea 0x33d469b8e711b32 0x3cc51c824d133a)) (q (w 0x267451c85fd0412 0x9340798cf50412 0x225e13c8a7e81e7 0x322455182f30ffd) (w 0x24a63c4886110b2 0x322449483191545 0x82409188971a3a 0x5ec36f824d0b32))) (q (q (w 0x1bc7418a5900de 0x228a44bc24d0be6 0x124434b492997e6 0x156428e8a73033e) (w 0x5ec44b85f50aaa 0x93407985f30eaa 0x196c2c686768d2f 0x33d46cc8d371ce2)) (q (w 0x93434b8a39133a 0xa4453546778412 0x40c18c899909ae 0x216442d87890abe) (w 0x13c46ee8e8310be 0x3a0c037867709ba 0x1d2c12680f30be6 0x9342f9806f1d06))))) (q (q (q (q (w 0x3214100810c8d2f 0xecc5518da507fa 0x135c17082e507ca 0x1b646a688f313fa) (w 0x17d42518bd70922 0x3cc2f987550d2e 0x19dc26e8209049a 0xdbc6e240f39576)) (q (w 0x9362ae89268413 0x20aa172c2850741 0x2db233bc3bd076e 0x35c234bc491083e) (w 0x16342a2482b8546 0x2434550879e8a8b 0x56427889091dfa 0x12d4283489780de))) (q (q (w 0x128c15181050c4e 0x4144de4927892a 0x282e1848d0c9357 0x285e3f9873b0f06) (w 0x29263f983090f05 0x296676a8ed70f9d 0x30405e80690349 0x7c60f881de94bb)) (q (w 0x29ae43d8b9f10ed 0x1e743d18df90f15 0x21c4535887494ef 0x1e645cf879e94d7) (w 0x29fe184879d0f46 0x27940ac8a8d94d6 0x2a7e184888082b3 0x3cc6b0838314d5)))) (q (q (q (w 0x29fc44b4aa199de 0x33bc5508a6b19de 0x65c3c44a6b81e6 0xc243ff4a7f9096) (w 0x217442c87890fff 0x2a8607981231096 0x223468b846f0ecd 0x16541ec85cf070a)) (q (w 0x116c62d845887b3 0x52c0d28d171e0a 0x15402d8cef07b2 0x107c58243d980c6) (w 0x33bc55082bd136a 0x25245508e4707b2 0x125c53143d981e6 0xbb40e181de94c7))) (q (q (w 0x524561895702c2 0x18a43aa8a63019e 0x285c15184970c4e 0x3cc2ca8e4707b2) (w 0x25246778a6b1542 0xf661a88c7082c3 0x264442888ad0f22 0x2c424abc2410bea)) (q (w 0x5864a481611542 0x23ac42e83d90f39 0x29640b043d990ea 0x2a3444b416181e6) (w 0x1e6c2e382229323 0x243447d88fd0f2a 0x13c427489091dfa 0x225c4c8867b0cf2))))))) (q (q (q (q (q (q (w 0x212a111c06f0d3a 0x3cc33dc1231b66 0x29dc1a88dc88d3b 0x3bd477e86790f16) (w 0x5642ca889709e2 0x88c2f98ec300de 0x285a0acc0f30d3a 0x249c28a851100c6)) (q (w 0x3cc2aa851d0922 0x29642ca816102b2 0x2fcc4ab415981e6 0x3cc0ac8a5907b2) (w 0x2e4413341599542 0x1b84392854b111a 0x1e2c34d835106c6 0x242c3ca87810f1a))) (q (q (w 0x13b477a8efd121a 0x2a840ac84f109d2 0x1bc57a415981e6 0x3cc4f2895282c3) (w 0x3cc33d85bc8447 0xbc406c8c1086c7 0x16f62f988de87b3 0x25642e385f110e5)) (q (w 0x1a6c0eb810f10d2 0x1fc4438887b1096 0x2372087c86510da 0x339432d86799bf2) (w 0x3cc089810f15ea 0x11ac2b646e185aa 0x23f456487090c06 0xc1c3f3858d11f6)))) (q (q (q (w 0x6243ee865b12be 0x44c087825d0dc2 0x15b62ca82d501e6 0x216438486a91645) (w 0x17c440e46a98d36 0x147459146e1936a 0x1aa437088628fe3 0xb54089810f04ba)) (q (w 0x3cc33d856d0b2a 0x62466c46a982b2 0x43c2b686a90dc3 0x19ec08982d50b2a) (w 0x329a087c0f302b2 0x1b7c4a381030922 0xd8c33d810f14be 0x1ea2087c0f302b2))) (q (q (w 0xd64475456d8296 0x43e079867b021e 0x13a1acc92310e1 0x43c26e84e317ce) (w 0x43e079815906c6 0x11620accbf310d1 0x145c2688a5508ea 0xd8e049841d0a36)) (q (w 0x343456383090eb1 0xd8e00883628b2b 0xc243cb82b70f22 0x1bb22cac5951a1a) (w 0xd8a24fc25d093e 0x127c15b8ef10f2e 0xf744c683cc893f 0x155425387228d53))))) (q (q (q (q (w 0x119c2358ac906c2 0x40c4b943619236 0x20761a48b28894f 0x1554434851d0e19) (w 0xd8c0ac470d97e6 0x1e2c2788ac70ece 0x13c424f415990de 0xade15b88a2893f)) (q (w 0x42c0ac849f0b29 0x1a74144810f01e6 0x138c3864159801a 0x138c4298af4893f) (w 0x2c1420f841d1252 0x252402784e3093e 0x3cc07681590206 0x196c57a41598d3a))) (q (q (w 0x11429b8e3c893f 0x21da146c0bb051a 0x138c0278da31752 0x21c4425865b0e1a) (w 0x1074582459590de 0x14cc5e187b28e1b 0x229420f85170a3a 0x118438688510d42)) (q (w 0x196c12e8af50c06 0x390c428470d8b1a 0x1364248879290a7 0x138c027879389ae) (w 0x1c36144870d09ba 0x107444bcb071145 0xada47dc7f10a2e 0x135c26c848b0d52)))) (q (q (q (w 0x23ec26e84e3009e 0x5642ca870d1182 0x1a74144810f01e6 0x39241e641598022) (w 0xa3423a84730a6e 0xa3603480110126 0xa343ea84611755 0x296462f87a50fb6)) (q (w 0xade12e81930312 0x3b1423082511571 0xa3428b886900be 0x5fc3d7853300d2) (w 0x21c452c8c5f0f9e 0x5ec15b817b10de 0xa2408780f302b2 0x28bc43941598d3a))) (q (q (w 0x147428b840d0836 0x21b443285550ca2 0xade08189bc851b 0x138c278804f0f16) (w 0x89443b459589ba 0xa34350869f10e6 0xa2435285951bb6 0xa3607987f31096)) (q (w 0x14dc71e8ed902e1 0x219c4378043008a 0x1cc1ba816c8b2b 0x4c4189831d0026) (w 0x5fc3d780e10b2a 0x296462f87cf01f6 0x21c43f9828d02f6 0x1a7408780f310de)))))) (q (q (q (q (q (w 0x66c098428d82b2 0x894316431d81c2 0x89652487910c2a 0x2c14350841b1af5) (w 0x1fe40dd81bd037e 0x165653a80fb0fde 0x19460da81b105d9 0x24d4354c5f11d05)) (q (w 0x102c09580c08e1b 0x1140ef81f3162e 0x115417683e901b6 0x2b446d182a3092e) (w 0x1a8434f88a51152 0x28c42888a10ed6 0x8942ca86510e1a 0xc2422d846114ea))) (q (q (w 0x3434563860305e6 0xa2424f858d04ba 0x129c6d186308147 0x1d4c0dd81bd037e) (w 0x13c33b89ab0f06 0x28c26e84e309e2 0x582051c0f3093e 0x4ae3f88515092e)) (q (w 0x138c48482b7009d 0x4ae079812b09ba 0x137427184a3009d 0x236424b85150fe2) (w 0x2164393812b0d3e 0x56408780f30146 0x4a051c69d051a 0x14dc71e817106e6)))) (q (q (q (w 0xc740708043008a 0x317c3ed87a501f6 0xbcc38c801514b2 0x163432d817b0d06) (w 0x6243ee8ab90a9e 0xa3412e80a30326 0xa2408780f302b2 0x118453e40a38d3a)) (q (w 0x2f9c3c5412b8ab2 0x137427184f1009e 0x1a7c43988770256 0x4ae42583590d42) (w 0x137427184d7009d 0x5865f8862682b3 0x1f3c0bf814b0f5d 0x39dc3e742258256))) (q (q (w 0x8943f98149051b 0x12444a7412b8256 0x144457a8947044b 0x28c09580630fe2) (w 0xd1a15bc69d01e6 0x2484176c20b0522 0x118445185f111aa 0x2424216804f0206)) (q (w 0x127c42c82b709c6 0x28c095813d0512 0x1df215bc0f30d3a 0x1e043c6877f06c2) (w 0xd8668683090f2a 0x2b8c216c48515cd 0x3b41b08103009e 0x17c43b9436181e6))))) (q (q (q (q (w 0xe161c2876b0d42 0xbbc58b81f10179 0x116c2308361070a 0x3434563860305e6) (w 0x154031825d0b1a 0x4ac02d82b70296 0x28c079869d0512 0x21644f0897683e3)) (q (w 0x4ac0a5825d03e2 0x28c079869d0512 0x124440d8a5683e3 0x1e5c30a862d0d2e) (w 0x1e4c1b0c0110206 0x137427184f1009e 0x28c03182b703e2 0x2c820f8c0f3021e))) (q (q (w 0x127c39382b781aa 0x1a7407980a30256 0x1214495438583e2 0x129c299875115c6) (w 0x1e0c3fc814d0d42 0x127e07680cf0fde 0x21420b0c1610d51 0x35406b816115ae)) (q (w 0x2654328414d829a 0x127c0a681490a66 0x180c179830908c2 0x53612e858d1a1a) (w 0x1fc406b892b112d 0xa240a687271a82 0x33c2538782829b 0x1fbc34f873882c3)))) (q (q (q (w 0x5840ac80d70922 0x53427184f1009e 0x28c09581f1070a 0x536079810f0d3a) (w 0x1e920b0c14b0f49 0x6240b087190292 0x28c095814d0326 0x2b92051c69d01e6)) (q (w 0x107c54085170e2a 0x1a8434f88df11ce 0x235c42e869d1246 0x248c46b412b8146) (w 0x1a842f888de829b 0x148470f416190ba 0xe645c2855508ba 0xd3c463888f100e))) (q (q (w 0xd843d3856483e3 0xc0c0f884dd0e2a 0x229c1cb8c710a7a 0x1f843de834f02c2) (w 0x4ac031814d0296 0x21d434e8289021e 0x4ae051885d01e6 0x125c31485c10a35)) (q (w 0x1a7c46f88e70546 0x1cec42e89230d42 0x7c64968af282c3 0x33c0a487bd069e) (w 0x4ac39d816101aa 0x217407988750d3a 0x1f82095c0a311ae 0x21d409581618312)))))))) (q (q (q (q (q (q (w 0x3a051c0f30146 0x2784638412b8086 0x145408185330f32 0xd8646084911b46) (w 0x1b7c4a3894f0cb6 0x325a1acc0f306b2 0x3a5a1c2c84b0d42 0x1074746449f8be6)) (q (w 0x118428e8517083e 0x18b22a7c5590aaa 0x17cc74145958be6 0x40c0ac84910ca3) (w 0x138c278804f0b2a 0x43c07983590a9e 0x228a087c0a30d3a 0x180a0acc4610bea))) (q (q (w 0x1b7a1acc39b0ce6 0x13c08184d7044a 0x345c26e84e31212 0x1a74079892302b2) (w 0x118474641598146 0x8962fa85f30ab2 0x1244653810316d9 0x18c2fa85f31d06)) (q (w 0x43e08780a302b2 0x43c02784e30449 0x43e051815901e6 0x20ac493812f01b5) (w 0x253c15184950946 0x89615e81050dbe 0x1c9a2a7c19b02d9 0x43c34e8923044a)))) (q (q (q (w 0x1a842f98750844b 0x153474145958fde 0x16542f986738eaa 0x89608780a3044a) (w 0x1944178824d0c51 0x7c2126c6d30b1a 0x934438814913c2 0x165406a80cf01ae)) (q (w 0x3cc087822502b2 0x1e92087c0a30d3a 0x56614681930312 0xb04161817b1b9a) (w 0x6243ea41f18552 0x14cc28a422590d2 0x21c40c487dc849b 0x1c622cac923051b))) (q (q (w 0x1652354c7f30312 0x1656087869d01e6 0xe161c28189093d 0x127e0a581490d51) (w 0x3cc08783850b29 0x1a740a6810f8146 0x217435085bc829b 0x28e08780a3029a)) (q (w 0x3cc43c8e57105d 0x393c5a487e4821f 0x2a0420e841f1156 0xe04087894900de) (w 0x21e4474882f04ba 0x109a0a6c0a301e6 0x43c4a4806f020a 0x43e051814d0e9e))))) (q (q (q (q (w 0x1d2a0a6c2b9072d 0x11844be42b98146 0x145420e851d1156 0x1bc3f284911502) (w 0x28c47482b91292 0xe1651488608573 0x4bc19b44278146 0xbc406d81d90592)) (q (w 0xa8c24a882b0946 0x1d3c2138953020a 0x43c43081230572 0x20ba087c0a301e6) (w 0x245412e812f8be6 0x23c428b85330f82 0x218474a869b083e 0x255445542b990f2))) (q (q (w 0x145428d851d0836 0x1d3c74a8831092e 0x3cc05188e90572 0x38ac36c410f821e) (w 0xd3c3aa8ddd00de 0x3cc43c88610f82 0x48c5af88e88573 0xae409787c1069e)) (q (w 0x21e443083850296 0x43c09e80f30146 0xae415b874e8573 0x18a215bc10f0146) (w 0xadc6ee806f0eae 0xae43a780d701aa 0xade0518861021e 0x1184097808f0a81)))) (q (q (q (w 0x236c45d85f11156 0x17c40818696825f 0x295c28883c31abe 0x18c3f2812f0922) (w 0x4be474889911a2 0xd3c0798bf710f1 0x35406781490f82 0x1a6c478812f0e9e)) (q (w 0x1b5c4308e951062 0x28c43c810f056e 0x6243f2410f81e6 0x28c43c810f025f) (w 0x10c05e40a381e6 0xade604887a821f 0x28a15cc3510ce1 0x17ac43943378bd6))) (q (q (w 0x109e1868872870b 0x88a251c0d916a5 0x27da111c0a30bde 0xb145fa4595910a) (w 0x21c421388768b7b 0xfe41fe8136884f 0x1a5e64888688ce3 0x1244079867b0579)) (q (w 0x237215ec2230a2a 0x339432d88710572 0x3cc15e851d0dbe 0xd8443842b98d3a) (w 0x279436f89470cb6 0x17bc07982230572 0x17ac74142238146 0xaf611180a30573)))))) (q (q (q (w 0x368c0818b130c59 0x27f428e8d77009e 0x2d2c74643618a2a 0x13c58286d3083a) (w 0x3cc6a084850922 0x6f40dd8e808d3b 0x124402784e30d3a 0x29d4079867306c2)) (q (w 0xaf411189b517ae 0x1a6c2e642238eaa 0x17ac11142bd9a5e 0x377422242238146) (w 0x17bc49043618296 0x17366ee87ee888b 0x3a0c037867b0dbd 0x19c41f3467381e6))) (q (q (w 0x212c6c388768ce3 0x19ca34ec87310e2 0x34ca339c0a30bd6 0xd842e646df81aa) (w 0x33c21b0c4e3136a 0x3b4222875f1936 0x52c28884850992 0x155428e85cd00c6)) (q (w 0x88c1b08bd709c6 0x1d5433980f30146 0x121428e851086c3 0x18c21684c4888b) (w 0x85b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1522279351851835399),(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1115158413742489773173568690765327174625009678),(14,138851822311333313209921278889463568990242),(23,109413085282471),(25,869295341987151919),(27,131955422773392),(36,1049431081818857606),(38,1115127104774152607910333941118177508008804358),(39,14362869846),(54,95),(55,16644980855),(76,932325396946477102),(79,113261375783055),(80,117659959230615),(81,9150666025084814098526),(83,117112015798416),(86,869295894494912657),(89,139104932995265),(95,435805674616520401644369838214),(110,1089984369185931345),(121,1116998822741934174),(134,1026919683100868776),(135,62870636635067122243977356),(141,810742502202245148),(145,516155),(149,68915413320603656676008073),(151,136347495440417),(166,2596457951153457447068148703862816),(168,9135411188751258165245873797788206449078548275226),(169,7969961809431198228630),(172,12886179873),(176,131948912058401),(199,4722659249284238778385),(202,131955757604976),(212,76473745650166568704188588),(213,517946396499173398),(214,2028404386284037923462673126735878),(215,14362787926),(216,873790146729820294),(217,7932973744041330139274),(218,873796743799586950),(219,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(230,107214464712872),(234,8928800657305221185566),(235,4501550551669362253886),(239,95668787273862),(240,100067236438150),(243,42041886288398863412353415950303043736),(247,833262149740863630),(248,599221014058093568256277307425),(253,64986588856281901023961222),(260,1139516820207960209),(265,95669055742090),(266,128654538801323),(267,128654404575370),(268,128654538793098),(272,116010692018355),(273,614073573523996713064183087136),(274,113262583201825),(294,139102315061402),(304,16617053857906804223007045228454756369),(306,549505682912297022),(307,123616834470152191827386402),(317,139104597016733),(324,95663820357678),(326,12885737505),(327,9334921797190454222878),(329,963870386016665623),(332,4722915986900672438303),(334,103916131229862),(338,100067639189650),(339,133053122248883),(340,133052988022930),(341,133053122240658),(345,117658214129692),(347,76169410730444725613494334),(348,16242319483),(350,1135020364050128967),(358,869298643206905886),(363,122406174417886809864421391),(365,5571448169104933314598),(370,7121289990348245041297),(371,6789226075724801294471),(374,6604483876370390573082),(379,851243555451494426),(380,58337017233056073467043871),(389,8855504605810728960144),(390,76472675351636949022367847),(398,55616380669045303061651592),(409,1116998273120780461),(410,74960522106096258303393944),(411,9150643507086677246046),(416,549472143847866410),(417,549472143847866394),(418,481918149437243418),(419,549471593488007194),(426,1058452027586117726),(428,2596448046726633334311358537531424),(431,123617277192009961460531234),(432,2765610939322287235140935177257571988481433632),(433,626466576583152734452417962123),(435,2515266397298923014271456770277404),(444,5111711971772919535653629929406612),(446,128103306305670),(450,132504036917312),(451,4612167936026263920666),(452,9335151504963860447420),(458,4169243409676597714961),(462,9187577558970179969174),(463,58337496888945382551404692),(471,1522279351851835410),(477,14794739153262386675778),(479,8929052894624254116008),(488,531472590087725078),(492,1089987120582672534),(493,12027736546106405347334),(498,113263121064070),(499,117661167575174),(500,117661570228358),(506,65289927187904618969759894),(519,8966090515553747280019),(520,1486246156249423882),(528,1053957775351300234),(531,626470808524556228141570244672),(534,3144117674586910334084524274139168),(537,133606300901530),(539,62871706699349633019265160),(543,9335151511563211866284),(544,8154384215269987958920),(546,13556752467),(548,17614299417868618262716115117912145986),(552,4501487493026295537711),(554,76473524235177996792119450),(555,133055269265494),(562,4169428079254035374094),(568,941365585442832528),(576,65289410570967669760229521),(577,554004882479767584),(579,1393961291182199360445134243037819126812106786),(580,1089972277175771305),(588,1089988771796639890),(591,864777450520887329),(593,116010826260627),(594,1117021358435156071),(595,6752197464743073595478),(606,1085473624679514269),(613,531473140380385302),(627,9150639020530688024665),(643,9150553451042148909206),(652,8707655931444491026493),(660,307039356319737415769300418588),(667,9335079443521531822237),(669,74962255829773725093593105),(670,66525755678752),(671,873796744135131270),(672,463918595744325646),(673,316948316615754797159429693465),(674,4722911480553876947000),(675,76171514204273408931717300),(678,133605830877331),(679,56825306493165181198278796),(681,9335151511563211866289),(685,1026935627563204762),(688,1094498968359321746),(689,130307833077937),(690,968389382431228038),(691,1982691),(692,9298212917591000186938),(693,297137347494716228791800496162),(694,1026931779137937547),(695,9150512881256066572303),(697,83568722632727),(700,38690017061723814897672240),(707,869295894897729693),(711,133605428486346),(712,869295345544462493),(713,133056678477902),(714,8929174491813790269574),(715,76171477315281166638964892),(716,1089977224978096297),(717,13282160193960348811304),(718,463901001410535438),(719,133605428011155),(723,136355549880488),(724,131957033337000),(725,74962293209714411527602344),(729,869295894897696928),(731,15704498299),(734,139102986346675),(741,113255536713758),(743,1080969473349263407),(744,869293696008462448),(745,168800160858396484364908356664655144878146),(747,103916064104594),(753,1085495067303846033),(754,576522880616620064),(755,1080994218401956012),(756,1135037413930541228),(765,66498041368780108440174737),(766,9150548929847785488473),(771,117658281451606),(773,1135041812513890484),(774,783705505234690097),(777,133050571644944),(778,133051108515864),(780,1117010363922989118),(782,869293696008708198),(784,1139543762806513837),(790,128653062004760),(791,16241352734),(792,1089970077414260859),(794,1121523862846480534),(795,76473745663681218561597640),(796,16241352806),(797,599218596354145338991917260814),(806,76473598022154291630325941),(807,1135043461982863572),(808,16241778811),(809,1117027414004367540),(810,1135041812513841332),(811,869295894763380881),(823,131949650665584),(824,64684873982270451391561862),(825,9150675032284068839518),(826,316949224453826638554708967456),(827,136353871847607),(828,76166496059285196444655648),(829,1572927),(831,8892357580805304238225),(843,963883582840430656),(846,8929278079548592226351),(849,15053101678128404447290),(852,864771402066083873),(853,133057014095984),(868,76473561164692741804105885),(871,968387179649851526),(874,8929291613994491756756),(876,133605831139506),(878,136353803870266),(879,133605830647955),(880,138546720022561),(883,562985691509096480),(886,299615645129814349365647900704),(890,14351864145614343323654),(891,100616656593031),(892,14315123789751604543522),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(896,3318025),(897,14499591230488700059682),(898,14647165183078376472610),(899,4722659249834464370713),(900,544997684567400496),(901,14610379820359375208506),(903,6973445756352803045424),(906,1117024663345430617),(907,4722659247634904252433),(908,80273610948638),(909,1080959577744744497),(910,3187015),(911,14647165200672710262850),(912,355820107844632593),(913,14942313105852063088706),(914,15052993570294320398402),(915,80273610948710),(916,4169256924873861890073),(917,9664208929),(919,3187027),(923,8412584596254762442891),(924,1089951383434608754),(925,1080944184179867760),(926,544992735355478071),(927,6641625096038660710431),(929,797205861105492048),(930,3800308532600855978026),(931,702641815480746012),(932,1139544861915488429),(934,38690090632502035968614432),(935,1116972981198831736),(936,1053922586415644778),(938,1917155),(939,1859759),(943,136355885244595),(944,481918149437308975),(948,544971292731129894),(951,4722659249833927499793),(961,684627416971264024),(962,1121523863249158325),(967,4722659247634904244241),(979,1080982122229882992),(980,1026931779137937562),(984,62127709175822),(995,576509136116899857),(996,4538295406734017486879),(1012,58337349238422802915295372),(1013,819735405792378934),(1015,80273610948666),(1017,864771402066083904),(1018,396364600662482975),(1020,927821796849270862),(1021,9150404801458388541468),(1022,963869287847886934),(1023,544997684231544857),(1025,47833453879321),(1026,101716839293074),(1028,11678310537),(1030,47834259185689),(1032,120959836332171),(1033,1135006073687965820),(1036,1121502422503882782),(1038,851216067862134809),(1041,9335174027911947329752),(1042,292760367212609550),(1043,136347697217651),(1044,1080943082251624495),(1048,136355683197048),(1053,14362787959),(1065,133054732394574),(1088,545000433883217976),(1089,8929197027404717342870),(1091,1117025762857148505),(1094,562985691509030944),(1111,76171514204273408931692711),(1122,74960116007446329566691358),(1145,133605160050886),(1146,508966136822898735),(1147,43985767317574),(1148,62127709175878),(1151,1026942225639678146),(1152,1139547609419415733),(1153,2287612463763440263185),(1154,3837386685927263756335),(1155,3800470679781707800623),(1156,136349643227225),(1159,38689795484596856347164689),(1160,1135043456009175090),(1161,8412692696941886718105),(1162,35738087718941),(1163,105565331505215),(1164,38690090871222504912330807),(1165,576509136184016927),(1166,576509136184287263),(1167,131951059845201),(1168,824256600021844102),(1170,9335147001364232749195),(1173,129207381934287),(1175,1026940026280878283),(1176,8412670175645416308881),(1177,9334921799940508549150),(1179,120960373383315),(1180,2515288693821595256373964144181282),(1181,38689795484596856347287584),(1182,8855139778499468304443),(1183,6825871834553210798168),(1184,101167352135703),(1185,508958440845156369),(1186,8412683683694915035271),(1187,14362288247),(1188,16644751479),(1189,136353804632183),(1190,16644489335),(1191,16241336439),(1192,1058464124026142854),(1194,62128581632032),(1197,118211527385238),(1198,544997684231585830),(1200,101717040849042),(1201,139104596893867),(1202,121503618818080),(1203,76472675527300427052957836),(1204,1121523864993988761),(1205,1139547611231568050),(1206,4722659249833994616863),(1207,851266649557827642),(1208,1121530463808848073),(1210,55314591967526261657600136),(1211,4722659249834732945440),(1212,1085473625417785504),(1213,12885958686),(1214,576511335207272479),(1215,86322065752122),(1216,12885958714),(1217,1134987379708313724),(1218,9298028309044847181980),(1219,2028448957264014187371642338213922),(1220,1067459227176771744),(1221,76473229078266168074403995),(1223,139103590416540),(1225,13087506587),(1226,1802435),(1227,16980418780),(1228,968375087236792473),(1229,869290946961080477),(1230,1139516820342284448),(1231,139104060121269),(1232,9335079443522337177794),(1233,1117010367546597430),(1234,1121530462063755417),(1235,9187573042176412975271),(1236,614054529363309102598229131288),(1237,118761685704851),(1238,4722929496602459209788),(1239,14315123807345938333762),(1240,16980418748),(1241,1121523864725553331),(1242,16913350779),(1243,120956615057555),(1244,1139547611231617208),(1245,16309330098),(1247,14430003350),(1248,9187577560622870315190),(1249,1121514518809747640),(1250,1139547611231699122),(1251,9298028305192797995054),(1252,1139547611231748312),(1253,16644055070),(1254,16644571265),(1255,136351656714294),(1256,463918595676708878),(1257,1139543209829310624),(1258,614091403925340326695868522543),(1259,11677458478),(1260,516143),(1261,1425471),(1262,120960373612683),(1263,1134992872366907451),(1264,85768752603197),(1265,1089956879381569597),(1266,12886327359),(1267,4722659247634971361311),(1268,7933045820878902190230),(1269,35666521691353802938302495),(1270,1094498968694866066),(1271,4353895520541424082966),(1272,968384983914987671),(1273,116560246309013),(1274,968391031765778567),(1275,8929048386074810925190),(1276,7563885732483294199948),(1277,16644055142),(1278,16309330130),(1279,216198623187427342),(1280,16242098295),(1281,10469818395),(1282,16644964481),(1283,16711983288),(1284,972895730904776839),(1285,4464621008332886638617),(1286,76473413397076021429518480),(1287,517946946456313882),(1288,1121529912375025817),(1289,972895731307823254),(1290,534855084039548722297055371362),(1292,36876591452328370553446455),(1293,65289669010057027776749704),(1294,797171222059499534),(1295,8929052894624254140590),(1296,3947882487389488463886),(1297,9335174031211018780839),(1298,1135043453391888414),(1299,1135035757279698987),(1301,128654740119690),(1302,1135028616293875868),(1304,1139516820946133137),(1305,869295344739156113),(1306,4722911482202070376473),(1307,9335174031211018780849),(1308,1139516820879220896),(1309,134156727894211),(1310,35667111987164711735410735),(1311,75263602093183216416292912),(1312,15369437304),(1313,1121530463271854264),(1314,38688024583653332080656413),(1315,517946396499173414),(1317,797171222059499558),(1318,864757652734271518),(1319,4353900032386247614511),(1320,128107534688406),(1321,76473745650139080577949864),(1322,1139536064882999490),(1323,9335079437474352136386),(1324,12886147105),(1325,4353683833214512390169),(1326,515041091275998237371667669128),(1327,16912867451),(1328,2914864813214439620625),(1330,134706416558269),(1331,139104060407989),(1332,10470162465),(1334,1103514963975757970),(1335,58336906516558436010918024),(1336,6973445756352802979872),(1337,131955220938833),(1338,1597594),(1340,8855301948225745174700),(1341,7121271974300937879709),(1343,105563317288993),(1344,133605092835482),(1345,563012083009585200),(1346,7084252354570109820987),(1347,74962255829788020691124280),(1348,118211594215559),(1349,8412710712439907877058),(1351,936862535503896711),(1352,118211594494102),(1353,968389382498336903),(1354,1116998273120706712),(1355,14094540954),(1356,864749956622573611),(1357,9298280542513911234761),(1358,1139547611231649980),(1359,4464643554371321733145),(1361,1139516820946280621),(1362,8597205120342162858031),(1364,7084382990303103352984),(1365,9187577558973133029576),(1366,72542670448848202592682128),(1367,106115020226720),(1368,869294795654430866),(1369,136355213410382),(1370,36574359866792833389576223),(1371,58337054090517623562469515),(1372,4722911480553876881456),(1374,106115221528736),(1375,139104060383445),(1376,626472924513747514806054297794),(1378,1139547611231781084),(1379,508958440845213713),(1381,16913006721),(1382,4353683833214512390166),(1383,133605160050838),(1384,139103993176218),(1385,38690090632502035968426009),(1386,9335174029561348661427),(1388,553978492321464352),(1389,553993337540182041),(1390,1121530462063894697),(1391,136905573990569),(1392,544999334170386519),(1393,553991138517336086),(1396,1121529913046376658),(1397,8929192506212299751513),(1399,1053963273178300620),(1400,1139544311153000629),(1401,4464404833902378024992),(1402,4501537040869876047934),(1403,8744666513181148037259),(1404,8929048386074810925199),(1405,131949382230128),(1406,869298094524833945),(1408,1121529913046393045),(1409,4353895519991131004953),(1410,7453178230496327041056),(1411,62128313196576),(1412,62129655578703),(1413,869289846577012881),(1414,423381800648318990),(1418,869295894494970001),(1419,97318457368710),(1421,100063947743286),(1422,7121271967153038532638),(1423,4722929484506018873373),(1425,423388948413816864),(1426,133054732361806),(1427,55616491349509745386070151),(1430,85772108693537),(1431,508942495175229454),(1432,118761685926023),(1433,1049444827861950624),(1434,4243215040154167599151),(1435,7969961829224957935810),(1436,576522881958797360),(1437,360331405596811281),(1439,63475173277808086433841299),(1441,828762948696916136),(1442,4353895520541424107599),(1443,15906521293),(1446,531473140380483654),(1447,1089992070465749194),(1450,1121529913046130869),(1451,76473745663674070997852354),(1453,1121496923670519958),(1455,38689795484596856615723040),(1456,76473745663678469782438082),(1457,131957033336999),(1460,129207381934285),(1461,9298276039463033012434),(1463,508963388580814922),(1464,4353900032388126924879),(1465,53199119357155448965939336),(1466,123314123327853821482778641),(1467,1026937276696379469),(1468,15053106169082238533698),(1469,129207851778258),(1471,4722659247085215547417),(1472,123615100291544634567647238),(1473,1121530462130938039),(1474,48383880863775),(1475,576509136184401952),(1477,563012083009781840),(1478,106114683740217),(1482,36876591452328371157786706),(1483,37783433282878050847334432),(1484,4353949574183454040134),(1485,1139531666299707580),(1486,55617339886177951920021546),(1488,1139544862318100653),(1489,4722659249284574347289),(1490,122105197422654854925770786),(1491,6825871803763126566944),(1494,2535581007851665260734022372622370),(1495,9335151511563212128460),(1496,5132066196407620016681475903127746),(1497,76473745632148872733720770),(1498,14764630091),(1499,118761684885527),(1500,9335169527061367455956),(1501,869298094457725081),(1503,133605092352135),(1504,1139544311555858642),(1505,423388948413816861),(1506,1974318),(1507,70427898814747242860322966),(1508,7933036814230610911367),(1509,1121530463741477031),(1511,626472924476817994559859818664),(1512,1121515067826962569),(1513,1139544311555875029),(1514,972895730301067417),(1515,1139544311555612853),(1516,133605831155925),(1517,968389381894381703),(1518,810742502202212376),(1519,118761685434439),(1520,391843957598208031),(1521,103915527168138),(1522,1094492920508293259),(1524,14765211723),(1526,8634067131677480796298),(1532,73148646153821141134328012),(1534,534854176828936409132123234440),(1535,563001635836788765),(1536,1026942224498704541),(1539,9187505488733838868674),(1540,563016481593081918),(1541,972895730502123655),(1542,1121502422705299632),(1543,1139544862318362829),(1544,1089971726278901906),(1546,549504033309188158),(1547,9187505488733100589209),(1548,1121502421899804825),(1549,5132066196407398601700599095820457),(1550,1121523865061171353),(1551,14765605011),(1552,1139540462862344349),(1553,1139547610493149365),(1554,9039931532844889342146),(1555,1121529912375042229),(1556,1121515068766740661),(1557,1089992620221554834),(1558,1139539913106366621),(1559,1121523865061089449),(1560,65288746528717261354746001),(1561,1139544860908757149),(1562,869296444452053046),(1563,8892393620597372199057),(1564,1121529913448792245),(1565,139104597278893),(1566,869287647553724561),(1568,8597155634079757615298),(1569,106115020071065),(1571,106114483200145),(1572,134705946730703),(1573,60453412252694212653424774),(1575,7121271971550816567440),(1576,563016481593065532),(1579,1121502422705299616),(1580,549504032034005054),(1582,7121294492848293650486),(1583,12886081569),(1584,38688024583653881232490513),(1585,128107467563142),(1586,119311374540934),(1587,9335174031210683580598),(1588,927847080649941007),(1589,113259361722383),(1591,11677450286),(1592,544971293200973849),(1593,396364601467789343),(1594,106114214731921),(1595,113260167282715),(1596,131951865233435),(1597,134156727894231),(1598,72543149739890959968714766),(1599,8929021365024385925136),(1600,1089970077414260850),(1601,8412584591307564245127),(1602,564559297937638673671957897362),(1603,70729134109445421756694666),(1604,98967590600762),(1605,1491007),(1606,136904567341208),(1607,98967590600734),(1609,864790096045736000),(1612,65289410570967669760229511),(1614,1099011912761753775),(1618,75264598406562216347639958),(1619,968389380350853254),(1621,8966086007002491936902),(1622,968374537145409671),(1623,1974499),(1624,1139547611231781052),(1625,463918595676954641),(1626,7600878270131204579382),(1627,435806883542358030672054009992),(1628,7195099482442733838508),(1629,4353827965996116664345),(1630,1121502421430018193),(1631,1022384192871030826),(1633,788210208870621214),(1634,4501487472134567878682),(1635,616555801939071663091001532552),(1636,129207381500043),(1637,1139532212565377168),(1638,16174104606),(1639,111610900471954),(1640,1139544862318485692),(1641,553993337540452377),(1642,9298276039463033053394),(1644,16912441374),(1645,1044953873154768926),(1647,4612235521361185693756),(1648,16913465473),(1649,1121502422369714342),(1650,16643973178),(1651,62129386946608),(1653,1121523865061171383),(1654,136349643120727),(1656,76473561092630748780134556),(1659,16443400371),(1660,128107131822248),(1661,963883580156223566),(1662,1103483076057931942),(1663,869298094524981415),(1664,1089972277175812262),(1665,7121262966551994310710),(1667,4612235490020875821085),(1668,65288783476248604570755208),(1670,508942495779250208),(1671,119311374590104),(1672,1425454),(1673,138548935098401),(1674,8929048386624566739079),(1675,544987237864570912),(1676,10470252679),(1677,18112759891526742782501747786997104674),(1678,1139516820879220912),(1679,1139543209829400749),(1680,128657222754390),(1683,4612231017210392829981),(1684,1022435325195247754),(1685,7121276478999942758446),(1688,101167351849095),(1691,1116991675178483832),(1695,1139543211641249949),(1696,15704481894),(1698,76171477310752275358351477),(1699,124806650757288),(1700,8412526040113757872262),(1701,1121502422705234089),(1702,133605160050823),(1703,123615100178952994481725446),(1704,563012081130143773),(1708,1090000867967975594),(1710,1121523863517585497),(1711,8412710711340798935190),(1712,516126),(1714,139103052218396),(1715,136903225057464),(1717,1067423488015138864),(1718,968374535332282392),(1720,968375087236792467),(1721,10335526995),(1724,10201063448),(1725,1053941280395296874),(1726,1026919682631098536),(1727,927840490828922958),(1728,927841584031326247),(1729,549472143847800858),(1730,481917598943272974),(1731,4243237584543737667631),(1732,1139547611231748280),(1733,15704481907),(1734,16241836151),(1735,16241319991),(1736,963870386016215063),(1740,98967590600806),(1741,1139516820946329760),(1742,3800277003555106447374),(1743,1116992771199459367),(1744,70376932425790),(1745,1094500068206264470),(1746,133606300901577),(1747,133605092892873),(1748,355825057190371342),(1749,57126467852216594332057647),(1750,3800421135787424604191),(1753,532543),(1755,1135007169910759478),(1756,4501275802401721540637),(1757,16711983320),(1759,869298093920878737),(1760,138555110088899),(1761,13825065023),(1762,869298093786661009),(1765,828762947891437703),(1767,1094498966614499475),(1768,68915524037108442636550294),(1769,12214788183),(1770,9187577548526832779416),(1771,8855364996965287247904),(1772,4722659249834733010976),(1776,70376932425787),(1777,70377133752379),(1778,64684320575451787437424774),(1779,698125016478736434),(1780,7896075762190894997590),(1781,7896075754493575372886),(1783,1121529912375124149),(1784,563017031550378046),(1786,1139547609419391129),(1788,4612194960923368480800),(1789,70376663965755),(1791,576525630670880827),(1793,626470506071704371203474423965),(1794,2287671011108687552526),(1795,4501523500931586908202),(1797,1121502422705283232),(1798,15369650290),(1799,67078128672827),(1800,1089999766509543502),(1805,7158165463545855164550),(1806,8412544060560386654376),(1808,2515266397298923036788905084207132),(1809,15052993575241854238749),(1811,117660630130774),(1814,76473745596106880903979161),(1818,1116992773615968284),(1819,968375087236587571),(1820,6825871803762186911775),(1821,4169256928722756689952),(1823,53198971783200660266270860),(1824,138554572234864),(1826,6789212565475876470904),(1829,7859033637662647066764),(1830,55617266144289887205113992),(1831,1117021362126258219),(1832,9187564034427402395801),(1834,62870046285209169762017416),(1836,85771571175457),(1837,1135039063197180016),(1839,8154420235271450837128),(1840,5111761502068839011908662646652988),(1841,9150512902143969075257),(1843,1139514620849135674),(1844,4722659249833994739744),(1845,16643973150),(1847,139104060145821),(1848,1080962878159519856),(1849,927827290380312609),(1850,515043810768819082324989821067),(1852,105561371598912),(1853,1026919682966642856),(1854,12214788211),(1855,85765799551007),(1856,1053941280395296891),(1857,16242262139),(1859,4464575984433388511263),(1860,8633945489401927565418),(1862,128656685883470),(1863,4464643547224429158422),(1865,9335106449725394845819),(1866,136355146326136),(1867,15704481822),(1870,9335151511563211907253),(1871,869298093987930257),(1875,16913399937),(1876,128655075270710),(1877,1080992560945946667),(1878,138554169581598),(1880,1080963428250927248),(1881,1085473625417654417),(1882,113253590360079),(1884,128650847346794),(1886,1135006073687965819),(1888,9335174031208804188328),(1889,16913416315),(1894,9335147007963584495797),(1897,1080969473886650401),(1899,10201079841),(1904,10470228001),(1908,1080925489059192903),(1914,136349643120698),(1917,1139547609419407541),(1927,10201727009),(1928,1085473625350676640),(1930,138552827412599),(1931,83569729544279),(1933,1089975026022015142),(1936,73147133381172415805235314),(1939,626472924476808980763803721880),(1940,131957099815024),(1943,35667112104275346087731225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400012 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b43a886a10fdd 0xd846a08e8d07aa 0x138c11180a30bda 0xd864a480f3009e) (w 0x18b43c5865b18b1 0x40c2aa84f11212 0x165c28e852f1abe 0x276c031814b0a22)) (q (w 0x124436c89fd036a 0x1b7c07983610cee 0x17bc11186730eaa 0x1a6c45642238146) (w 0x336475a808f06c3 0x88e19b8222885b 0x6660cc81970eb1 0x21ea19bc5ed0d2d))) (q (q (w 0x21dc24c8c09049a 0x13c4081892089e3 0x29640348e4b13ca 0x1aa40f8815902f6) (w 0x7c6079822318be 0x13c61ea85ed0fa9 0x196c0f8818903a9 0x3cc11189e5051a)) (q (w 0x14cc2f5842683ab 0xa3432d8877056e 0x28c111815913ca 0x121c66641f181e6) (w 0x196c51287e70cfa 0x1f3414487c50fa2 0xc343ef428989c6 0xade3f185330bd6)))) (q (q (q (w 0x14742b284130a25 0x314424989ab1226 0x1f9c1448351009e 0x1f6c3f187cd056e) (w 0x5407d81f10312 0x56452c80a303aa 0x88c4f2828d0cb6 0x1d545b541d581e6)) (q (w 0x145428d8533083e 0x13c19b84c483e3 0x62427884c48513 0x124402784e30512) (w 0x1a472581f1090a 0x56462f8a5902f6 0x2cfa0f8c28d0cb6 0x1aa424b82a301f6))) (q (q (w 0x296405181d503e2 0x127c079822302b2 0x17bc11180f302b2 0x6443b340fb8146) (w 0x21ba0c8ce590f5e 0x3a520eac7db0312 0x10346d441f18bd6 0xa260828da28447)) (q (w 0x18a215bcc3b19e1 0x10fa186c2a3092a 0x17c43aa433786ee 0x121e20b8510884f) (w 0xece1db83b309a5 0x2bba262c1050d9d 0x15cc1494487890e 0x13c62e489868527))))) (q (q (q (q (w 0x2bba2b9cd0d1191 0x1f22cbc3c9091e 0x143422c45cd846a 0x2b7c55486248a1b) (w 0x542b046738d22 0x3a233bc3b9076e 0xb2407540e9819a 0x3562367c1330272)) (q (w 0x1eb2386c98b045a 0x21023a5c7890316 0x9426c47538cbe 0x5f43ad476b8052) (w 0x196c451475b830a 0x624439477d9156 0x155e03685568f03 0x15523c0c7810fbd))) (q (q (w 0x1d4c471455580da 0x1e362d18c2e8ea7 0x1e4e43c865b10e1 0x20e22cec25f0b39) (w 0x21023cac8a30cd2 0x20123cbc8d50cd2 0xc844cc47f181a2 0x206e6dd8aaa900b)) (q (w 0x210a415c18312a9 0x204a432c8d70cd2 0x21b66238c751886 0xd52442c65b11ad) (w 0xca42d9435580da 0x129625288d48b67 0x251244bc2390d81 0x34431448c987c2)))) (q (q (q (w 0x23a247dc4d70ac2 0x3f40994885910a 0x11843f048fd81c2 0x41c60549098faa) (w 0x1bbc37988749217 0x248e37588aa921b 0x393a493c6eb1a6d 0x39cc43449298dd6)) (q (w 0x24d649e8874925b 0x2d7a49ec4611da5 0x2ccc30749538702 0xdf430745ab8b56) (w 0x1dc40e9876292af 0x257e37288ac92b3 0x155a4b9c2f31a19 0x74c421498794e6))) (q (q (w 0x47c0b6498d91ae 0x266613489e69323 0x2982132c06d04c9 0x1f2a4d5c7670b9e) (w 0x7d451b49bd8312 0x27966a38bce93b7 0x25524fecce5150d 0x1b42ac4a178326)) (q (w 0x250e03689428ab3 0x13322a8c06d0aa1 0x1b426444cd80da 0x131e03684c68993) (w 0x112a376c06d0dd9 0x1b4226444b80da 0x113e036844e889b 0x2b1a512c06d1645)))))) (q (q (q (q (q (w 0x1b46044a2980da 0x29260368bfe945f 0x31f2224c06d0891 0x1b468b4a6180da) (w 0x29ae0368dfe94c7 0x2bd253bc06d1785 0x1b40194a7d80da 0x2a1e0368b0c8067)) (q (w 0x3ca546c06d163d 0x1b407d40f380da 0x28e03680a281f7 0x23ba036c06d1609) (w 0x1bbc37288e70166 0xee61dc8a3a9543 0x2b1431e85df079a 0xa4c3e54a3b932e))) (q (q (w 0xa8472242939b22 0x2aa62428b4c954f 0x28ea555c4850991 0x2b7a4b8c63d12e2) (w 0xd6c3b04abb8c7e 0x21ec43987af1096 0x2b1e2f78c6e9587 0x1332564c40d11ed)) (q (w 0x264c53a4ad787aa 0x2b9604185409327 0x1c92573c51d0aad 0xcc2576c4eb09de) (w 0x33f434843318596 0xa7c6b84af5862a 0xcc12e8876853f 0x2bfe6c788450d9a)))) (q (q (q (w 0x3452582c4090d29 0x7ea586c007020e 0x1ac12780bd05c6 0xc541908c81041a) (w 0x7ee6c78845161a 0x1546068a650a2d 0x40c05e8a5d00b2 0x1a442d48a510812)) (q (w 0x363c42281fb0d2a 0x15418f848880ab 0x69202acd8f108a 0x2802586c0bd00e6) (w 0x10bc3004b0f8982 0xeec217c4670aae 0x44c588c4f30e6a 0x62458788931196))) (q (q (w 0x2114366803310ee 0x2c4e33687e31b1e 0x1a52504c1071411 0x2e258cc2ef16c6) (w 0x8a451f4b1f834a 0xbcc18083050372 0x10bc68689530e46 0x21dc40588931196)) (q (w 0x363c42286cd0066 0x62426e8b130f3e 0x2114366803310ee 0x28fe03787e31b1e) (w 0x62436d867511d9 0x2114366803310ee 0xeea33ac7e31b1e 0x168439a84af16ee))))) (q (q (q (q (w 0x25a4279869109ae 0x137408983210206 0x168461241138cda 0x2e9c279c6950d22) (w 0x1b6c44a88cd0846 0x1b3401988770312 0x1cd626b8d8f108a 0x3202589c08f0899)) (q (w 0x1bfc47786490436 0xc04182835f0d22 0x232c1cd839905e6 0x86e36d86cd1016) (w 0x21dc0c487350e4a 0x1e343f186cd0066 0x19d4089879f09ba 0x2c3c45c8a3f11ce))) (q (q (w 0x232c4498d8f108a 0x38e239ac8cd112a 0x1b3401988770312 0x2972590cd8f108a) (w 0x11dc0498c810506 0x13cc1e68c410c96 0x233410d87250846 0x62444988cb112a)) (q (w 0x1f8c366803310ee 0x1e7c6c788450f1a 0x11de34a85a10d22 0x454054821b16e9) (w 0x11dc3bb80810f1e 0x1ce4590869506fa 0x62439a8107020a 0x1f8c366803310ee)))) (q (q (q (w 0x44c3cf84dd0f1a 0x22e451f88e70cea 0x224c6c78845161e 0x44e46688951196) (w 0x22a210dc6db158e 0x239c23bc4610bea 0x10bc68d86008c97 0x279c4b68301060a)) (q (w 0x224c46586758312 0x86c47386cd1016 0x31bc10d864b0fc6 0x62458886db0226) (w 0x1f8c36688931196 0x1bc33688e7161e 0x2a8c640464b8436 0x31bc23b86028e6b))) (q (q (w 0x162c36d86cd0066 0x363c422887719d6 0x30344a18c7e88ef 0x21dc0198c6f059e) (w 0x1b6c6c788450d9a 0x137450084fd0f3e 0x28fc39a860a947f 0x280427c85a90d1e)) (q (w 0x1b6c366803318de 0x211443b831b0bf2 0x1224640460b9b1e 0x1b340198c6f1546) (w 0x1cd636d8d8f108a 0x1cd432a85f51881 0x1b340198c6f112a 0x33ac5c1831b0db6))))))) (q (q (q (q (q (q (w 0x11da32acd8f108a 0x19541678c0d04a2 0x363c42288771706 0x122430544779402) (w 0xcc637831b08ee 0x363c42286cd10ee 0x239a23bc06f0db6 0xcc63784770bde)) (q (w 0x211436d86cd10ee 0x98410d44779b1e 0x155c1e984eb084a 0x1e7c543844d0ab2) (w 0x202c44988cb0206 0x11dc6c788450d9a 0x1ce210dca0111b2 0x4542ac4261820a))) (q (q (w 0x37413489990152 0x1fc048809b0eee 0x192a054c4770d9a 0x2e1208ac47704d2) (w 0x22a42f788e708c2 0x182e23b87e30bea 0x16a43bb8d6700a9 0x13ac34a8489022a)) (q (w 0x2a430584dd09de 0x1f8c3cf8a590e72 0xe440818107020a 0x363c4228a0108ee) (w 0x2f2a02ac5ef11ce 0x17bc15480a9858a 0x211402a82eb05de 0x329a08ac00d1b1e)))) (q (q (q (w 0x77408a81b10946 0x15417788951402 0x98202acd8f108a 0x9865008115820e) (w 0x19d2251c4611239 0x118425184eb09de 0x1b3440588931196 0x11dc3f1805504a2)) (q (w 0x2804081879f1152 0x128e6c788450bea 0x320404182ad0435 0x9c413b877701ba) (w 0x22a425188e704fa 0x1f8c0c480550bea 0x14dc0bb421b88ee 0x22344f188ef00e2))) (q (q (w 0x1b3444a88cd0732 0x69c42f84770db6 0x168434884fd180e 0xb1416082c30e72) (w 0x9c4640829f0c6a 0xe4444a88cd04fa 0x11dc3f1818904a2 0xbbc0ee81d905d6)) (q (w 0x211410d8a0100aa 0x2a417742719b1e 0x363c422821b05d6 0x3415440a984e2) (w 0x211410d80a905d6 0x2c1429b42719b1e 0x69c47784fd026e 0x278c0b6888d02ea))))) (q (q (q (q (w 0x6c406a80cb10be 0x8cc11a839904e2 0x28040548c8104de 0xbbc17581d903ba) (w 0x9443f181890436 0x1b3444a88cd00aa 0x211423b83910db6 0x118422640559b1e)) (q (w 0xb7c1ec8ca68153 0xc54154800705c2 0x28046c7884500aa 0x211413082f08197) (w 0x29442d441a79b1e 0x28042fa84c48437 0x32c0d381dd0362 0x32e6c78845112a))) (q (q (w 0x10ec171895b08f9 0x1ac0fd824f047e 0x94413487770122 0x1b342f788e70736) (w 0x1e7c0cb82f30db6 0x32c10684770642 0x15418f83151902 0x17d45008d8f108a)) (q (w 0x1e7c17986db103a 0x363c42280550642 0x29644f3405588ee 0x211436681030fc6) (w 0x32e23b83911b1e 0x42a02ac05500dd 0x1f8a0d3c005001a 0x7ee23b81b18312)))) (q (q (q (w 0x363c42281031401 0x17144ab80bc84c3 0x15fc58985b508b6 0x17ac46c88e10b02) (w 0x96c57f877711ce 0x23c124824504a2 0x20b423b86d30db6 0x174083820300aa)) (q (w 0x984500811500ae 0x16d202bcd8f108a 0xd8c477405d8da6 0x90c2bf805d0b8e) (w 0x239c57f89030eee 0x17c42f688d911c2 0x45403080571152 0x211436d88cd1402))) (q (q (w 0x80c02a882d1b1e 0x79412140578fc6 0x13bc275811280bb 0x1562089c055105a) (w 0x15e42da42618d9a 0x1b4c36682070b92 0xd406f8116840f 0x1c0416b8723006b)) (q (w 0xe6c18083050372 0x9842358467040e 0x224c4658aff0226 0x11dc36d86cd1016) (w 0x1e7c05281fb01da 0x17c4470808b0206 0x22a46c788451402 0x1f8c02a882d011e)))))) (q (q (q (q (q (w 0x45e2f688e681bf 0x23c45488d901be 0x37e3f18055105a 0x81e08c82bb1749) (w 0x105c2f284f311cd 0xd8c28b84cf1152 0x23bc0a5824d05e6 0x12a428f87bf0232)) (q (w 0x45444a88cd0a42 0x211450081030f3e 0x155428e806f1b1e 0x4660fd80ed0d9a) (w 0x2e940dc8e0512d9 0xe5a134c301060a 0x232c13480cb040e 0x20b423b86cd1016))) (q (q (w 0x2804081879f00aa 0x3b406f8d8f108a 0x32e36d87e303f6 0x117c23581171151) (w 0x10a408c80cb0e46 0x224c46585590aaa 0x1aca065c1fb0d9a 0xf3432388ef16f2)) (q (w 0x1c8c2d0862b0846 0xe4c34a86910dfe 0x2334179830104d2 0x202c44988cb112a) (w 0x7ec06f86d30d9a 0x13ac27784dd0db6 0x239c23b825304ae 0x1e7c065811315fe)))) (q (q (q (w 0x363c4228a010206 0x1bc02a882d0fc6 0x4662f688a8822f 0x112c08c420788ba) (w 0x1b341038557084a 0x2bfc47381fb01be 0x40c3cf80cb0226 0x20b46c788451402)) (q (w 0x1ac11f40df80aa 0xab44778c810bc2 0x37c57686ff06be 0x1e3408b83970692) (w 0x2bfc12b825311ce 0x32c26e811304a2 0x454081879f00de 0x202c44988cb1402))) (q (q (w 0x363c42286db0d9a 0x7ec02a882d08ee 0x17b406e405780ae 0x40c3cf81130ab2) (w 0x11dc12d8d8f108a 0x20b402b87770d9a 0x32e50081fb00aa 0x28a423781130035)) (q (w 0x1dbc15a89031196 0x1e3c12d89ff03ca 0x1ddc04086cd08ee 0x7ec02a882d00ae) (w 0x239a00dc6db0fc6 0xc3a00dc01b0196 0x1bd438980ef129e 0x224c46586f90e06))))) (q (q (q (q (w 0x2e7202bcd8f1016 0x363c42286db043e 0x32e00d8055105a 0x6c6c782ef1089) (w 0x301c61483cc81bf 0x2f403980751902 0x23340ef8021004e 0x1546c78845112a)) (q (w 0x301c44140219402 0x22544668dd10bc6 0x211431a8a0100aa 0x2f7a013c01b1b1e) (w 0x103406f844f0d16 0x16842d187a90042 0x280400d88cd0c1e 0xc7c01340ef84a2))) (q (q (w 0x1ac431586050d1e 0xd7c3df80ef0b8a 0x224c4658b79151a 0x363c42286d31016) (w 0x11dc02a882d04ae 0x1e32077c6cd0aaa 0x177c0138115980e 0x211444a88cd0c1e)) (q (w 0x37a013ca011b1e 0x1afc343868502a6 0x280400d80550c0a 0xd7c0a640df8b46) (w 0x304208bcb790dfe 0x3bc3df81490042 0x168c06f88ef151a 0x6c6c788450b42)))) (q (q (q (w 0x94436685550a3a 0x177c08a8c808043 0x18d408b88ef0bc2 0x2804010860f0b8a) (w 0x95c129855500de 0x232c44a88cd04a2 0x1b6c366880b1126 0x11dc6c788450da6)) (q (w 0x23c06e845b0036 0x22a422f8055105a 0x36141b3402184c2 0xad435286ff1c46) (w 0x11dc366839b0732 0x202c36d8055105a 0x23b206ec8cb1126 0xc1c640879f1c5a))) (q (q (w 0x225446681e3060a 0x381406e40df88ee 0x1b341cd839901be 0x20b404784770db6) (w 0x17842ef88e100aa 0x223442f40dd8baa 0x11dc06e88ef01bf 0x8413088a908be)) (q (w 0x23bc06f847681bb 0x1b341cc83490d8a 0x37428e84770db6 0x8636685550042) (w 0x8206ec6c511dd 0x302010c7e30bda 0x168401340df961a 0x37c3b583e51536)))))))) (q (q (q (q (q (q (q (w 0xc541908c8117a2 0xe4426c802f05de 0x2114037878d0036 0x96c3bb82511b1e) (w 0x22e423b8055105a 0x8426e85ed161e 0x1e7c19083f4804f 0x1bc3c680270226)) (q (w 0x6c02a8d8f108a 0x8458788b909ba 0x13641e78b12804f 0x2c3c45c84dd0036) (w 0x116c3f18055105a 0x9c01085ed1152 0x9e0f5856a8043 0xd242e286ad01b9))) (q (q (w 0x17400e402f8a3a 0x363c5758844803b 0x17650080550036 0x13641ee89731631) (w 0x20b423b8d8f108a 0x84473801b00aa 0x1c9206eca0100de 0x1c04130846b006a)) (q (w 0x13437f81b900ae 0xc1417781cf0196 0xe6c1cc82f30602 0x1b3440588931196) (w 0x11dc6c788450db6 0x21c04584230036 0x2bfc02e879f1286 0x154416802111ce)))) (q (q (q (w 0x225446680dd180e 0xd63f18a0100de 0xe64017857b0bfd 0x11dc36d86cd048e) (w 0x20b401088e715fe 0x1742aa88d900aa 0x2c62017c0350d9a 0x13f419084d907ba)) (q (w 0x6c6c78845005e 0xbe0378a010042 0x1a541fd8b6305dd 0x20b423b897309b2) (w 0x84500806f11ce 0x363c42280550036 0x6c26e85588037 0x239c01788a908c2))) (q (q (w 0x11dc0d886cd0042 0x2412010cda10037 0x29bc640402f8b16 0xd61b6836902be) (w 0x2e432b82851901 0x13608e811f01c6 0x4ec02ac3231901 0x5dc47f827f050a)) (q (w 0x233402680bb0172 0x30544544057912a 0x12d4518864e80bb 0x331c09d82ab05a6) (w 0x22541428c810646 0x56c03a8073006a 0xca402a40cb8f7e 0x1cc06583a100ab))))) (q (q (q (q (w 0x3fc00f803500ae 0x33c0a58739004a 0x1efc3bb879f10ee 0x15e02a83a8806b) (w 0x34415540cb80e6 0x12cc299864f05a6 0x331c68480330bf6 0x320437780e306d2)) (q (w 0xa14058882d11ce 0x15406582790516 0x1efc44a807300ea 0x32041428e3e8197) (w 0x1340b6836d06d2 0x1fa2026c7bf0196 0x2ac1428c8101c6 0x264432b405780ae))) (q (q (w 0x13402b807306da 0x1e7c3bb87bf006a 0x1f8c0c1818702fe 0xd60d8887702f6) (w 0xf34473847300b9 0x48c1ff867f1d86 0x217c09c80c306e2 0x320414280430742)) (q (w 0x225446680e501c6 0x13658580550036 0x4c40b680431e41 0x1365858055009a) (w 0x59c02bc2e51901 0x320202ec05501c6 0x4c402180b114f6 0x2c2c02a804d00ba)))) (q (q (q (w 0x61c0bf87770f7e 0x6c443b817b0fc6 0x310c640404d806a 0x17602a81310086) (w 0x1740ae80e300ad 0x23fc061405580aa 0x311c02a40578266 0x61c0bf87770f7e)) (q (w 0xd40d8887702f6 0x1f8a01ac7e3009a 0xd601a879f0306 0x3562026c0b502ed) (w 0x24c72a40558876 0x32e2ec86c480bb 0x91c1cd8e210731 0x1b2c12e808f048a))) (q (q (w 0x17cc63740dd8dae 0x3be1c08a7c81bf 0x1bfa025c4070095 0x1c343624113843a) (w 0x145c24583cd0bb2 0x233444a8a550a22 0x45e1118510822b 0x103408cc08f1b51)) (q (w 0x171453886c6829b 0xd425784610c02 0x6c636586d704ba 0x23b20f2c9d90729) (w 0x26e20fdc6eb1542 0x48c425420796ae 0x8fe14d8be0843f 0x98611982390185)))))) (q (q (q (q (q (w 0x1442134c24718dd 0x1bcc64942719592 0x9f62f6890c84ef 0x21c443b8b351069) (w 0x72413b429f8de6 0x219a155c1cb038a 0x1bcc43842bb8de6 0xcbc1938d7c8587)) (q (w 0xb7e379887285af 0x20d2170c6f30d39 0xb1c13b42e38de6 0x1b0c56f86911876) (w 0xbc6379887685cb 0xa7c18f831504ed 0x9f43798868853f 0x18f435b8bf8861f))) (q (q (w 0x9dc18f8960864f 0x271431182bf01b2 0xbcc14f89cd1596 0x31bc65789cd0d1e) (w 0x2604368890d0bde 0x2b2c2f08327053f 0x24342f589cd04fa 0xd8e119829e864f)) (q (w 0x183c170863d1962 0xf1420284f9064e 0x17ac4e68acb0786 0x1b4448685ef18de) (w 0x30ec302829e85c3 0x24345658a550d7e 0xbc214fc2bb0556 0x260414f863d1b0e)))) (q (q (q (w 0xb7c16189cd1596 0x24342f78c6f0bd6 0x1afa14fc2e10da2 0x183c34284051342) (w 0x243415d82ab139a 0x2b2c14f85c5157e 0x2b2c1b186c085c3 0x2862193c90d0c12)) (q (w 0xb8a1b1c6cd0d96 0x157c4c08363143e 0x18f434482c305e2 0x17bc2f582df0c56) (w 0xb841938649121a 0x2b2c4e6829f0b8a 0x12ac2f58aee853f 0x243413e867f08f2))) (q (q (w 0xaac15d829f11fe 0x12143158b9485c3 0x17ac28886bf05be 0x10ec23886cd0d96) (w 0x29c51d82f108fe 0x2734565890d04fa 0x23fc17082c3014f 0xa7c1ff82ab0576)) (q (w 0xb86620868c853f 0x183a193cb9505bd 0x1b1411982c3014e 0x2b2c1e1852f0bc6) (w 0xd8e3798766814f 0x1b444bd808f158d 0x208c3074395921a 0x26041ca8d8487b3))))) (q (q (q (q (w 0x17ac16f86d118de 0xf342d083d904a2 0xaec155852f0a56 0x2b2c14f890d139a) (w 0x389a1ecc90d0bde 0xb0c2af8ae5142a 0x1b3436585eb05be 0x2b2c4e482f112f6)) (q (w 0xd8c346862b07ee 0x24342d0845b08f6 0xf641b1c29f139a 0x14ac15582bb079a) (w 0x2fe2155cacb0a5e 0xf0c1e289710bd6 0x27341558acb04fa 0xf3215dc90d053e))) (q (q (w 0x9dc32385e1014e 0x265c4ca8c230d1a 0x27343c68acb0556 0x113a053c90d053e) (w 0xf6607c84cd176a 0xbc42f58b9905bd 0x29c2c581170c6e 0xf541ec82e30576)) (q (w 0x243436684c10586 0xaac4cb8395139a 0xefa15dc97b1596 0x177c6078a670d0e) (w 0x31042458637079a 0x265c4ca827d014e 0x17bc14f878d0556 0x29e56589cd121a)))) (q (q (q (w 0x1b1411983630c1d 0x168461182770bc2 0x243414f878d014e 0x389c1558acb139a) (w 0xb9456540a78576 0x2edc30b4277853e 0xa6c4c042df959a 0x1b3436582f305be)) (q (w 0xa7c4bd80a705c6 0x9dc31e82f10c56 0x2b2c15582bb1c4e 0x121419340a7939a) (w 0x1a5462082c30bd6 0x243413e86cd0d96 0xbc4315829f132a 0xaec71382770c7a))) (q (q (w 0x29c4e68acb0556 0x199c6d040a7861e 0x9f648b8c6e84ef 0x2e841a48dd910a1) (w 0x1b243c887b30316 0x1a442d082f30642 0x35fc2f0887f0d1a 0x2d0a0c5c78d1df6)) (q (w 0x37ec428429f8d0e 0x62c31e8b251152 0x62e2f680a710d2 0x21a441c837f1b41) (w 0x29c2f6818b0f2a 0x18946fa82208557 0x62c31e86730c46 0xaac2f587551c22))))))) (q (q (q (q (q (q (w 0x14242e1418b8bda 0x35fc2ed89631876 0x188c633831503fa 0x214c4dc89c90c7a) (w 0x1c3c65841fd9d1a 0x21a4053825d1ad6 0x162c17985670dae 0xaac3ab881e8557)) (q (w 0x7f42b389b91392 0x21a20c5c18b114e 0x1b8c45641fd9cc6 0xaee5008da08557) (w 0x181c3eb817f0f69 0x1db40c387d68587 0x1b8c01942c38586 0xdc478888bd116e))) (q (q (w 0x6745dd88211bd2 0xb7e02781af1bd6 0xb8e01f80ff12e9 0x3040ad80250265) (w 0x1e120adc0390186 0x11bc2ab42e5858e 0xc3e1928c3885e3 0xc9e34683310d29)) (q (w 0x37c2198cbd91575 0x18ac44043638d32 0xfd660b89b8872b 0x22020d4c1c70351) (w 0xbec57943f785fe 0x11c6091883288cf 0x11ce26f84e10e49 0x26ba23bc6e51519)))) (q (q (q (w 0x29a234c46908da 0x333c28a446d957a 0x3ac41d144798a22 0x36cc0be8a4488ff) (w 0x12a60c2839a8947 0x1cea270ca0501e5 0x212a277c105020e 0x1f3a279c86105f6)) (q (w 0x147e33d80a70736 0x17a22afc4911b19 0x37822b5c23b0d7a 0x198400d45798cca) (w 0x160620285a88aff 0xeba2cec0810b39 0x168e26584cd0936 0x13322dac4e30aa9))) (q (q (w 0xcec4bb45c981f2 0x178e365808f048a 0x1f21c6c38d1ac1 0x9742f145e580a6) (w 0x91419d89528bc7 0xcee12e86cb0246 0x10da2f1c1230bc5 0x33c4db44378862)) (q (w 0x20b404787b08bd3 0x10942f885f31152 0x246c4be84eb0a52 0x1b2c35288cb1126) (w 0x11842c944eb806a 0xfac464879f09d6 0x2254466848b079a 0x175447385d9029e))))) (q (q (q (q (w 0x17ee2718b0689d7 0x29b2065c0cb0799 0x1f8c2888c1f09d6 0x17fe7418d590a66) (w 0x17c441681b11151 0x35642ea88e70be6 0xdc443b84eb0932 0x3a0c6ac85ff0d86)) (q (w 0x144460f87390fc6 0x17cc10941b18a66 0x6c47418c2d09d7 0x10409b41b18a66) (w 0x1b141b888768bff 0x17cc41685bb0bc6 0x22a442f80350a66 0x3a0c2f588e70836))) (q (q (w 0x12020d8c1b10fc6 0xf5413844818336 0x185477a8a9e84e3 0x180612e86008c0b) (w 0x1b2c4958b3910a1 0x21742e282510a66 0x2e6c303ce830baa 0x1b140d8869f0a66)) (q (w 0x265406546098a66 0x1852065c8570a66 0x2c1c0bd818302b6 0x18bc44387c70c26) (w 0x214423e897f1662 0x312432384b50a2a 0xf2429986cb095e 0x1b0c74185d510ba)))) (q (q (q (w 0x3a0c06586091cde 0x32e0d8869f0a66 0x3a0c29985bb0a2d 0x184c01d80c282b7) (w 0x1b2c30387c708fa 0x214474185d50792 0x106c28784bf09ba 0x18bc4bf85331d06)) (q (w 0xfc099403b82b6 0x150c571861501da 0x122c56f8457110e 0xec28884850956) (w 0x5740ab815f0c5e 0x1b2c35c815b12fe 0x399c29986d30dae 0x56e25786be8077))) (q (q (w 0x17ac0afcb0710b9 0x624741892b10a2 0x1374598888688fb 0x25fc317815b08fa) (w 0xec5d986a512de 0xf2442b8533132a 0x11f40ad824c88fb 0x1a7c06585330076)) (q (w 0x13ac6ac403b8362 0xec1e685d9082a 0x265474180cb06ea 0x6c434f88570a66) (w 0x84c2878d588077 0x20cc0838cad09b6 0x23241f086150e0e 0xf0c42b8e830d96)))))) (q (q (q (q (q (w 0x3742f5885c8197 0x21443f688550d4a 0x62474186d701be 0x32c5a7841b0c5e) (w 0xaa431783c51d06 0x30b40a7897f0292 0xd242998e830076 0x1a7c352896f06e6)) (q (w 0x33409b40cb8362 0xcbc4b4849901a6 0xf141e18047182e 0x232424c40478b4a) (w 0xf141e188570fde 0x215c0238bb8819b 0x29fc4a940dd878a 0x17cc63785eb10ba))) (q (q (w 0xd2474186d70d96 0x374352896f06e2 0xec73380cb049a 0x14cc4ca81b10d3e) (w 0x1ec0cd86048197 0x20c4369817502e2 0x20c4369860480f7 0x14cc06586c481bb)) (q (w 0x56e365891a8197 0x13744438101026d 0x11f62f88850826f 0x10409b815b08c2) (w 0x3a0c0c4807b12fe 0x212a03dc3c30c5e 0x14cc616807b1886 0x1a7c74185d510ba)))) (q (q (q (w 0x32c35c862b0362 0xf1432982d10596 0xfdc419407b8076 0x3bd406e884b01e6) (w 0x6c434f86d30d96 0x1ec30a88310c56 0xd9c14a82d880f7 0x1b4c36b86cb0e0e)) (q (w 0xe6c13180f10d3e 0x1a54179832b1096 0x1a940a786d70d96 0x1b5206ec7ed10aa) (w 0x78c06e413789f2 0x1a7c61788330306 0x21742998c2d0c62 0x185434f8e830baa))) (q (q (w 0x192431885a5026e 0x1ec29983c5185a 0x6c474180cb0076 0x9c422b40dd8c5e) (w 0x11c19789c310b2 0x17c4428846101ba 0x265403d86490c62 0x14cc01d8c2d10ae)) (q (w 0x3a0c06585d510ba 0x9ec03dc1b10d3e 0x4de1e188c881bb 0x98c17d82f5004d) (w 0x2dbc5848399072e 0x2d3c206841b10a2 0xb8c419813708ae 0x1b2c4bf815d02ae))))) (q (q (q (q (w 0x1fb442b8e830dae 0x399c1a483eb078a 0x1a944b785330312 0x221c24980cc82b7) (w 0x11c20d88510906 0x6240ad824d0a2e 0x1a9406e896f1cce 0xec42b8533132a)) (q (w 0x32c2ea885d0b8a 0x11e0d8869f1d06 0x1b2c56e8ad31061 0x1b5430a81810dae) (w 0x1a941a4896f1cce 0x32c01d83c50a66 0x1ec0d8869f1d06 0x1ec29986c3008e))) (q (q (w 0x3fc253403b8c5e 0x4d42038a8a808f 0x2dc026407b8262 0x2de26e8b06809b) (w 0x146a065c1a10185 0x2f2066c517145a 0x368206ec37d19f2 0x65c2ac415b8afe)) (q (w 0x78e37787e08363 0x9c63ee81830f31 0x9ee2aa8d730991 0x15214acb0f1b41) (w 0x305c08540558862 0xe0410f42d1980e 0xd9e0538da105eb 0xdf6475825d10f5)))) (q (q (q (w 0x1dc21c0c4191ab1 0x29c43887dd0ede 0x1403580be8833 0x34ac3758032817f) (w 0x120e18b83111a6e 0x1132253c9b51b41 0x1a6c46e44bf8986 0x290470e44c390b2)) (q (w 0x3402275c66d0636 0x27fa2a1c1ed13b6 0x2cc4af45bb98d6 0x1b943f346059246) (w 0xe361c68da08c0f 0x370a304c4e51975 0x48c1c588170bea 0xbd436880328c17))) (q (q (w 0x182c09189d71066 0xbd609188510bea 0x229c4568cdf1149 0x297c1a485f30bea) (w 0x39141368aa30746 0xe740ec862b058a 0xc6c33682ef05d6 0x341c3ea460b81e6)) (q (w 0x18ac66f46178522 0x229430b8ce31796 0x22b43d983490be6 0x2a8c2c383a314be) (w 0x2144079831b04da 0xbd46d04617914e 0x190452f857f0c6b 0x2f2c4518d7f0c92))))))))) (q (q (q (q (q (q (q (q (w 0x185c079831b03b2 0xb142c0868e8c6f 0x9cc642858195ea 0x34443f831b140e) (w 0x9ea139c0f319c6 0x124444e8cfb0cce 0x6740ab81650a2a 0x2aaa0b2c17b06f6)) (q (w 0x227426e86230cce 0x59410389b90c7a 0xa7478d85f30eaa 0x9cc1d483a31146) (w 0x281c43f86170c6e 0x182c07680f30636 0x8cc6a441658bea 0x154a139ca330752))) (q (q (w 0x8cc72245538c7a 0xea40f68aac8c17 0x28cc160860a8c2f 0xc6c3368c570752) (w 0x5940198c6e8c17 0x9cc62b416585ea 0x9ce18d8a071472 0xb4c25b80c901cd)) (q (w 0x326324836b1202 0x39e142827f1a91 0x17a408584cf08f1 0x2f2c5118c2f14ca) (w 0xe8c1b78d4903e6 0x9cc0d080c901ce 0xbac0158ea71462 0x59418d8a0719c6)))) (q (q (q (w 0x3a9c18d8a528057 0x3032064c165140a 0x432073c36f04fe 0x39c18d8a070192) (w 0x594502802b1d4e 0x217463c83428193 0x182c0cf82910d96 0xa141d183490056)) (q (w 0x594502831b0192 0x1412015c1650dde 0x17c43aa82070662 0x101431e83b9038a) (w 0x7e44dc83a9024a 0x1bbc0b240c99b12 0xbbc0648d0084e7 0x68a064c3170386))) (q (q (w 0xa443b041a3824a 0xd241b881a305d6 0x31bc30b83a3185e 0x3240ec81ed03e6) (w 0x229c42e85f111be 0xc5c01582f504e6 0x68e15588a68193 0x28140b280c91d4d)) (q (w 0x28140b240c982ca 0xdbc51b8c0c84e7 0x3a9c5068e71077e 0xac0b288a70bea) (w 0xae139831b0192 0xaa064cec1077d 0x3a72015c1650dde 0x10145b141658c92))))) (q (q (q (q (w 0xa846f7830f19c6 0xc4414e83a484e7 0xb4e2f6802a8557 0x249a18bcce101e5) (w 0x2cc78889d31472 0x12de2f588a48663 0x31bc16986050065 0xac2f7802b05ea)) (q (w 0x16440cf847e8057 0x31c2169c31106d2 0x138c2ac43118692 0x164650588aa88ff) (w 0x17fa2f4c0a70c69 0xa7a2ffc321182e 0x1b4c797429f8b4a 0x185e2fa8c6e8c17))) (q (q (w 0x18d61e286470711 0xf6636983d507b1 0x18de36b86cb0e99 0x192e1e68c071215) (w 0xf34464803d163d 0xf63b58b310916 0x193e24b84910215 0x2712329c4e31101)) (q (w 0x26d474186558eaa 0x212c35088728ce7 0x1a16271804e8ceb 0x3a52345c4dd0991) (w 0x1d5436c468f8caa 0x1ab61b58ecc8d3b 0x190e321848f0c4d 0x1b2c3ad871b1cd1)))) (q (q (q (w 0x56235bc6d718de 0x62433a46c9849a 0x1d9435087728dab 0x1b4c36586808dc7) (w 0x1a14315894105e6 0x1d5436c8e950c4a 0x1b2c33980f31d06 0x1b4c34284c88c4b)) (q (w 0x348431484851d2a 0x3cc74187550db2 0x189631286cb0ce6 0x190e4da86431d05) (w 0x30ec21d8caf0bcd 0x3a0c4e2863d158a 0x61c74b45e7936a 0x2ebc33f86f38dc6))) (q (q (w 0x1bd621d89b5132e 0x3a5c36a893f0741 0x138c37a862b0d72 0x158c1e68da7035e) (w 0x3a0c36986cb0876 0x26d44cb8e9502f6 0x1bd61948bfc8ac7 0x60c74983710c5a)) (q (w 0x1be64da817b0daa 0x1bd43658a350c59 0x26d40bd8e9306e2 0x100e1e6840307fe) (w 0x138c20189190ce9 0x1b2c1e68da7035e 0x265c7548e830da6 0x1afc31586c514ce)))))) (q (q (q (q (q (w 0x10c7494403936a 0x26d474b86d50df2 0x3aa43658a350c5a 0x6bc28186f31d2a) (w 0x100c1e184310b1e 0x299c36286bf0c56 0x3a544da8e830ac6 0x100e31285e70c86)) (q (w 0x10c63d686a10f75 0x100a2b1c17f1d2d 0x158c2188533132a 0xca41d04403936a) (w 0x4b40bb45e7850a 0x9fc11e86570196 0x1b0c32285e71d02 0x14cc74183710d8a))) (q (q (w 0x1b5474b423d936a 0x158c218817b047a 0x60c74b423d8de6 0x8f6201823d0c5a) (w 0x188a0fdc1fb014d 0x181405344038c7a 0x179e0d085e68c0b 0x254a262c0070989)) (q (w 0xe2c3a246438de2 0xbc637782f08717 0x29a241c31b0905 0xf2c31a43318662) (w 0x18d60918a208797 0x121a07dc6eb01f5 0x1bbc217448793ba 0x1b562f780a2885f)))) (q (q (q (w 0x2fa378c66b0b91 0xecc59b40bf8382 0x1bd61d98c408de7 0x91237cc4151315) (w 0xe3c1244245871e 0x1ace37286b28e03 0x9921c7c38f1205 0x68c730465d8cba)) (q (w 0x1a0e37486828347 0x17fa381c6e91571 0x87c4d545ff877a 0xd6636d83588e0f) (w 0xe661c880a70731 0xf041e543838706 0x3ee33680fa8783 0x151209bc3c7026d))) (q (q (w 0xc5452943cb8dd2 0x17fe07f85fe8a8b 0xf6a30bc25d0c2d 0xb742be859b160e) (w 0x1cc438e83af018e 0x1c8c1dd89af0e82 0xfbc2aa8525093a 0xca41918008818f)) (q (w 0xeee6db8840875f 0x21521c7c25b071d 0x2b8a1edc8c30d42 0x1a8442643ef89c6) (w 0x203475445259116 0xbfc1ca457d8c4a 0x3a0c3698e950c4e 0x121427286251d52))))) (q (q (q (q (w 0x15f4242896b072b 0x1b022bec9b51d06 0x3a4c740862b1312 0x166e19483231102) (w 0xa1c3718a291e51 0xe941d48e93050a 0x3aa41ca8c728db7 0xe563368e970c4a)) (q (w 0x1b4c1ca859b0c59 0xe9a1cac2f3136a 0x2cc1958e930aa6 0x138c1ca459b9d06) (w 0xe564da859b1d2a 0x19cc74a84e30db5 0xe564da823d072a 0x1a040f58001018d))) (q (q (w 0x156429084690e5e 0x19f463984cb0aaa 0x6840ce86e30862 0x184436986d70d96) (w 0x3e429283db1d06 0x1214313862b09c6 0x138c2be862d0f92 0x3aa41ca823d1d06)) (q (w 0x19cc74a8e970c4a 0x3e424283ee8003 0x31e3128ea91d2e 0x1a0426080010d09) (w 0xbec06386270c56 0x19d474186d30d96 0x1a3c3128ea90002 0x3aa000c9b51d06)))) (q (q (q (w 0x29343e540c782aa 0x434e81ae81d7 0x39ea0aace830c4a 0x2e40bb827501c6) (w 0x1bac079423d8336 0xf6e4ea8860872b 0xf6c2488cb31175 0x120c1d1856b15de)) (q (w 0x236c2e285df0bc2 0x17bc41785eb11c6 0xc5c3bc802b088e 0x163c35d8c7a87b7) (w 0x112c659840d1176 0x1d5446d84830746 0x17bc417856f0bd6 0xac3bc8463088e))) (q (q (w 0xc6466543ef862e 0xcc41b78d1f0d8a 0xc661ed831701e6 0xfbc68081cf0c69) (w 0x218468e83190906 0x15bc18b85eb11c6 0xac22385ef105e 0xac223856f143a)) (q (w 0x3cc494882f0da2 0x9aa18cc5ef0bd6 0xd5c0e887050e22 0x360c1a382490562) (w 0x1f040a1808f048a 0xc64052819f0fca 0xe4443085eb1252 0x17e4467880f0056))))))) (q (q (q (q (q (q (w 0xcc446d86d10d96 0x17bc417831701e6 0x271a052c39509c2 0x1c02079c2511b0a) (w 0xdac57841d18406 0x217437488608407 0xac62a088b684d7 0x70c052831b0a85)) (q (w 0xc6627580a4862f 0xcc61d48a39062e 0x2d8a1abccb10c75 0xd5c637439187f6) (w 0xc6c0e38aa3046e 0xd5e12886d1014a 0xc6c3aa8f270b31 0xc6c1984395814a))) (q (q (w 0x20c3f04331814a 0x81c1ca43db8056 0x9e468e83190b32 0x1f840478c6f0be6) (w 0xf6c3ba80e70342 0xc6c3368a410056 0xe5644886d1014a 0x49420282070a09)) (q (w 0x26e46c48bd905de 0xc642cc81d90eaa 0x19b45208aa30be6 0x3c9a1edc0a50636) (w 0x16e45b04207840e 0x362420285f7040e 0xac2238d011372 0x29418d866d1482)))) (q (q (q (w 0x1f840e88380840f 0x19b45208c0709de 0x74644880a50636 0x3b40e889ef116d) (w 0x74626e86cd0056 0xbac4fb8595126d 0x1aec61785f703a2 0x288c0ed81f30d72)) (q (w 0x111c10381cf1796 0x31bc1ca831b0056 0x235c368889107b6 0x29418c8317181a) (w 0x22dc71b834283a3 0x1dd45398b3b07aa 0x7440d087e118f2 0xc5c46b8c0d0692))) (q (q (w 0xc6c01584470632 0x21740a786cb014a 0xd5c1d141d18dde 0x29418d81d106de) (w 0xe220e8c6ef072a 0x308c480836b080a 0x19b452081d10c92 0x1bbc44880a50636)) (q (w 0x944136826883a3 0x74475341f38da2 0x11b41988ea683a3 0x29418d81d104d3) (w 0x29418d826883a3 0xc6c3248bca84d3 0x7cc18c4357814a 0xd5c1b883a303da))))) (q (q (q (q (w 0x1f843ba8ea70106 0x9a437787bd033e 0x29418d802b039e 0xc2c65841ed83a2) (w 0x2a8c0738d010746 0xc6c0e381c106de 0x49410340e7814a 0xc6431e89b90772)) (q (w 0xcc418d82ef1a02 0x1ef2092c0a501ce 0x240416984dd160e 0x74418d802b024a) (w 0x3a9c073833102f6 0x1512092c0a503da 0x74605281c78386 0x7ce1ed863d0771))) (q (q (w 0xcc409281d11a02 0x7b418d8ea701ce 0x74418c40e7814a 0xcc68841259546) (w 0x12220f6c0e703a3 0xdbc18c81ed03e6 0xc6c60683a91a3a 0xc6c09241f3814a)) (q (w 0x7440f98317014a 0x17cc0f6412581ce 0x151c2cc858083e7 0x338c0f681250636) (w 0x321c6064207814a 0x34c40f98c8304d3 0x9cc18d866d1482 0x7ce05281ed040e)))) (q (q (q (w 0x32e2134c2690149 0x67c3a342d384da 0x9a40bd8a49013a 0x1cec23082d30752) (w 0x7cc2f98e1b1306 0xbbc068820704e6 0xc6c015844719c6 0x2760f68125014a)) (q (w 0x7ce052831b1b9d 0x260c39d8d510e8d 0x161c4c2817b03e6 0xc6c01582730632) (w 0x7740ec8125014a 0x7ce0f68755013a 0x22bc5e582cf19fd 0x49404e81ed03e6))) (q (q (w 0x7b42f980a50636 0x7b667b8bca813b 0x49407383551369 0x56e073815a83e7) (w 0x40c1e68531189d 0x15944e18487190a 0x9cc24886d91602 0x19b4520802b088e)) (q (w 0x4400280a50636 0x81e3aa809d001a 0x1ee41b487430745 0x151c0ad88dd1492) (w 0x7cc052831b040e 0xcc688844714e6 0xac091812501ce 0xaee07382ba84d3)))))) (q (q (q (q (q (w 0xea40ec819d1bc9 0xaec139861d0632 0x237452487b90b0e 0x3400280a50636) (w 0xcc68881f3013a 0x9ce091812501ce 0xbbc16289a7115d 0x13740858b8305d6)) (q (w 0x1ed42ac82df0b0e 0x9cc23288bd1492 0x14052831b04d2 0x111c539809d001a) (w 0x49407380331a22 0x56a134c02b0106 0x235423288b5040e 0xcc68881f304d2))) (q (q (w 0xac041812301ce 0x39c0198d110be6 0x9ce15888d684d3 0x9cc0ad8355040d) (w 0x7cc041826911ae 0x3444015844714e6 0x56e09180e70066 0x2e2c2ac858b1ab9)) (q (w 0x111c5398773014a 0x1dec3ba80e70056 0xcc68885f3024a 0x1f5a0adc15b01ce) (w 0x15fc3338355040e 0x1f7407380331a22 0x39c091815b1b42 0x1ec4015415b83e6)))) (q (q (q (w 0x145c4bf87ac83e7 0x10342ab851d0a4e 0x1d943e6808303e6 0x29cc0ad885d10c6) (w 0x494073802b088e 0x14120adc09d000a 0xffc47f892f0b1e 0x374675804b017a)) (q (w 0x151c18c863f00d6 0x29045e581d9059e 0x4400281250cda 0x684606809d0122) (w 0x29418d82790752 0x8341bd404b82b6 0x67c025829d049e 0x9e40488c0d0752))) (q (q (w 0x27409280a50636 0x12e07381d102b6 0x1ae002824b162d 0x338c1558c8503a1) (w 0x12c0bd83a900d6 0x29418d866d1482 0x274006801101ce 0x1ae04787e68097)) (q (w 0x2392048c5eb0095 0x218c03580910c6a 0x294015804b0166 0xce3728032813b) (w 0x3ca04ec1cf013a 0x17e478d83a300d6 0x2394431831b0056 0x29402580b30066))))) (q (q (q (q (w 0xa041438aa68057 0x12c052831b0cda 0x30341a4876080d7 0x244472802b00d6) (w 0x12c059803310c6 0x29404e8ce30522 0x1f5a015c04b178a 0x26d2019c7dd0cce)) (q (w 0x4140de404b8bd6 0xde40b8406b820e 0x2760ce899a8123 0x261a052c65f1b41) (w 0x8ec08640dd98be 0x39e4e28a9d158a 0x1f92079c12f10f1 0x13cc41940eb81d6))) (q (q (w 0x19ec0158c8a824b 0x20cc334885882b7 0x2a7411d8ac483a3 0x81e07e831c83e7) (w 0x1e42106c91311f9 0x23d211dc8a70b22 0x23c453424b8b8a 0x3f406d42698fc2)) (q (w 0x1eb41b2886281b7 0x1914619427393be 0x145c615851a850f 0xaae6218a68853b) (w 0x229a158c41d0ad9 0x3e43ee42bb9dd2 0x3d430a42cf907e 0xdda169cc170996)))) (q (q (q (w 0xb7e16386310656 0xc5e419869f1089 0x72c0e281c90c61 0xc6436982d28633) (w 0x2d3a169c89509ba 0xc6e1e484150a5e 0x13047618e8305a6 0xb4c1ea88d885a7)) (q (w 0x159c20a811485a7 0x45644a8c0709f2 0x6c218dc31b1d05 0xc6c60b861508c2) (w 0xb4c422802b10ee 0x45415c845711ce 0x3b0c74186cb112a 0xdda08ac4dd0632))) (q (q (w 0x299c030822d0076 0x14bc5688d590d8a 0x3b0c74184150bb2 0x217453f8b068363) (w 0x3a0c0d885eb182e 0x1a7c42784dd0632 0x2cc0af41b1822a 0x332401d415f9d86)) (q (w 0xee7618e830a66 0x2d3c6ac85d9180d 0x144428b84ab00c2 0x2f8c6ac42d3883e) (w 0xc6e20a85d90d8a 0x305c30a818d02bd 0x6c442784dd0632 0x45434f803b0f5a)))))))) (q (q (q (q (q (q (w 0x14bc169831a82bf 0x3b0c74185f302be 0x45434f884f0632 0x4542f88852822b) (w 0x17cc18d41159d06 0x35642978ad100c2 0x3a0c20a8ec30bb2 0x213c34f889480c3)) (q (w 0x214c58486aa82bf 0x162c66885c50be2 0x240434682c7133e 0x3b0c32481151d06) (w 0x176c16f86908363 0xf345d986470782 0x45418c8ec31d06 0xb4e01d815f00c2))) (q (q (w 0x14242698b6f08ad 0x258c61d8d59081a 0x3b0c74185db022a 0x1c1c35b862e85bf) (w 0x8cc1b78239007a 0x124c36281bd0692 0x2dbc0d786f50a12 0x107c1df831703a6)) (q (w 0x57c18c8d59081a 0x214c31c86ab0076 0x18c42f98c6f0bb6 0xf636b8ec31d06) (w 0x8e630a882b0c5d 0x1aac0af821b0366 0x6ce741821110a6 0x1fc04280bd0c25)))) (q (q (q (w 0x14740d984570a82 0x39ec116822f0d8a 0x31bc16f8687007a 0x214c2f985db08c2) (w 0x169431c85f10c62 0xb4c20083fb0812 0xc647618e830dae 0x1aac0d88061022a)) (q (w 0x6ce3698608807b 0x8463d68a171095 0xd443b89e312a5 0x86c34f82108437) (w 0x84628e803b0d96 0x4541088c1d0471 0x214c28e803d0d56 0x1b1436b820f18de))) (q (q (w 0x6c431885db045a 0x3a0c2f88ec31d06 0xec10884788437 0x17cc63788530d56) (w 0xfa400384990dae 0xf1410d8d590836 0x6c431885db1766 0x57c0308ec31d06)) (q (w 0x6cc30a42398632 0x45422b8239183a 0x8e61e78317007a 0x6f424982db09ad) (w 0x454369823907c2 0xc640af80611766 0x176c10d8d59083e 0x3a0c2f98c6f03a6))))) (q (q (q (q (w 0x1b5c0d886311d86 0xc9a11cc639062e 0x1b140de836f0202 0x136426985090926) (w 0x214c2068b6e85a7 0xb4c22b8e830836 0x57c08a86390472 0x356420f803d0d56)) (q (w 0x6c431885db0436 0x57e1798e831d86 0x8e6425869f10ed 0x1b2c1088dab0d89) (w 0x31bc11c8ec30dae 0x1b5c0af802b0be6 0x356420d88530d56 0x6c431885db0436))) (q (q (w 0x1a541798e831d86 0x31ba0afc03d022a 0x6c636b86511c76 0xec01a869f0e95) (w 0xbcc0d886aa8423 0xcbc19582390422 0x45401e869502be 0x348201ece830bd6)) (q (w 0x13e433a862d19a6 0x2cc4e485eb0a02 0x4562d0851d007a 0x21ea0afcb1b1091) (w 0x45402541b18d36 0x13c01581ae822b 0x29542b88c7a809f 0x14cc4c78a548423)))) (q (q (q (w 0x12c31e80b30772 0xdda08ac03d022a 0x32344d88a41065a 0x295410881cb0392) (w 0x18f41dc866d0a66 0x70c2d482e48423 0x846108803c8437 0x100c4b582bf1a8d)) (q (w 0xb4e3698b708473 0x235c4388a170f71 0x62c633855d05a6 0x17c44f28def062a) (w 0x2b7c2c58da5009e 0xf431e89c91372 0x24b403642d3878e 0x24f42a842db8d96))) (q (q (w 0x3d43cc42df8aaa 0xb6c5a284c9107e 0x8e424285090a16 0x1b4c0e1830f1846) (w 0x16e463341c3807a 0x37540e189e5063e 0x13e420285f1009e 0x176c16984dd0a02)) (q (w 0xf431e81150a3a 0x357a0e1c211078e 0x1fc456d804f0922 0xf0c0aa83c70a3a) (w 0x70c21885630422 0x375211cc03d1962 0x8e431e8d891b4a 0x32c40e182110c5a)))))) (q (q (q (q (w 0x1d542014239807a 0xc84152849705a7 0x5540d4823907ea 0x18f41dc81150386) (w 0x32c410883c70786 0xdda0e1c533007a 0xf44f2832b0a66 0x13a11cc6bd133e)) (q (w 0x2cb216dc4f915b6 0x1e2a187c17b04c2 0xdbc18782db072e 0xffc203823906ea) (w 0x147436b86cb0a02 0xbcc1a48211078e 0x25540c542398386 0x147443a86750be2))) (q (q (w 0x62e36b86cb072e 0x62c0bd82610321 0x10041798349022a 0xdbc1ba89c90812) (w 0x18f411c8adf13ca 0x8441e386bd133e 0x26e20c5c1c3007a 0x62c6c481c3880a)) (q (w 0x1e220c5c03d0422 0x21a2108c7a30d36 0x65c539865705be 0x13943658adb0aa2) (w 0xf0c08a851d0a72 0x13c4da85f1078a 0x290c3208ebd1b4a 0x62c10885a5007a)))) (w 0x473 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128654806835287),(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,16241320050),(14,138851822311340741454767479436266256547874),(16,1089941486756053054),(19,297137347494716231541116469282),(21,1581239),(23,8596646656944328073263),(25,14362271774),(26,16241279009),(27,131955422773392),(29,16241631355),(30,16712089723),(35,824242854582894678),(36,1049431081818857606),(37,16913408123),(38,66498631664601462463430801),(39,1753174),(42,1090000316467355818),(43,310374242490502703344517289643383903584392),(46,62871780292669494613074056),(48,16242024571),(53,7932973750639742083210),(54,909811795714834464),(55,16644980855),(61,4624936620792319960538468557439124),(72,623988277804270923362629533844),(76,932325396946477102),(78,869290946961055897),(79,113261375783055),(80,117659959230615),(81,1117024661265236096),(82,576527830633398327),(83,1572993),(84,62127709143054),(86,869295894494912657),(89,139104932995265),(91,119304595562528),(95,53199119357152700186869899),(99,7822230223706865705106),(100,626472923148454239229667819688),(101,62871263855890825760309384),(102,1135019269840666778),(109,64987511238522682488291475),(110,8855365002466604089436),(111,15771090990),(115,626472924476817994562544238760),(116,954879131560116373),(117,1116998272918429726),(119,549504033309073455),(121,136352327729185),(125,12282019961),(134,1026919683100868776),(135,62870636635067122243977356),(137,123616354638624696568184866),(138,136905372704891),(139,8117513191789357686798),(140,355825057190502431),(141,810742502202245148),(145,516155),(146,1116998272918437945),(149,68915413320603656676008073),(151,136347495440417),(155,118210990121095),(166,914274159763513375),(168,9135411188751258165245873797788206449078548275226),(169,7969961809431198228630),(170,15704932475),(172,12886179873),(173,63),(175,138550679920694),(176,131948912058401),(178,9335174029561348759733),(197,139104932831355),(199,4722659249284238778385),(200,105563586428961),(202,131955757604976),(204,83572547919905),(209,623994323983012571395333406780),(211,117657945956491),(212,9335174029561348718773),(213,517946396499173398),(214,2028404386284037923462673126735878),(215,14362787926),(216,1135012667468546107),(217,553990587620450329),(218,873796743799586950),(219,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(225,9335174031210549158072),(227,1139547611030020277),(230,107214464712872),(232,12214788154),(234,15369502753),(235,4501550551669362253886),(239,95668787273862),(240,100067236438150),(241,16107184158),(242,508932599234945041),(243,42041886288398863412353415950303043736),(246,9187559528628751851687),(247,833262149740863630),(248,136355616088184),(249,1139547611231649965),(253,16241401970),(254,9150512907648506642489),(257,1139544311153041589),(259,64986551913254707258335368),(260,1139516820207960209),(262,4624921765511848427887129443590280),(264,138548666654744),(265,95669055742090),(266,128654538801323),(267,128654404575370),(268,128654538793098),(269,1121528262033907893),(271,12885426239),(272,116010692018355),(273,914274159763382286),(274,113262583201825),(284,75264229449155045693259899),(285,614090802635468642497459511328),(286,310374076215306300052738174765237382774920),(287,4243142982560129671199),(290,216198623455862798),(293,1067415239395909679),(294,139102315061402),(306,67078330433598),(307,123616834470152191827386402),(308,1080977167783157775),(309,136355549028410),(312,10201382945),(313,138548934615101),(315,576527829425643582),(317,46548366953119233251475478),(318,105565331505198),(323,1139544311152943261),(324,8966144558747664728211),(326,12885737505),(327,9334921797190454222878),(329,117659959230487),(330,1089941486755831870),(332,4722915986900672438303),(334,1089988771125084306),(335,75264672225056010184048814),(338,100067639189650),(339,133053122248883),(340,133052988022930),(341,869294244153655329),(344,1026934527917006987),(345,117658214129692),(347,9335151500565276950684),(348,16242319483),(349,1080977167783485511),(350,1135020364050128967),(353,14362001441),(358,869298643206905886),(359,100062403944471),(360,616563056342643179739413627014),(361,1139547611231764690),(363,9187505471138766872729),(368,75264635255014367493210306),(369,6752269527285920596103),(370,136904768463029),(371,6789226075724801294471),(374,6604483876370390573082),(376,62128581246993),(378,639039),(379,851243555451494426),(380,58337017233056073467043871),(389,8855504605810728960144),(390,1094498968694874259),(392,851246854389088281),(395,133053121781814),(396,16242221179),(409,1116998273120780461),(410,74960522106096258303393944),(411,626471413208890014737200677020),(413,37178638210076920007360526),(416,549472143847866410),(417,549472143847866394),(418,481918149437243418),(419,549471593488007194),(428,316949224453934733192304394272),(431,123617277192009961460531234),(432,1135020364050055227),(433,563014832191529022),(435,105561304514607),(446,9298239982621621100591),(449,292766964349403167),(450,132504036917312),(451,4612167936026263920666),(453,463901001410535466),(454,70376932425783),(455,292759817121161233),(456,131957033328807),(460,292768064666468384),(462,9187577558970179969174),(463,58337496888945382551404692),(471,8412584594056007590023),(473,14497276099),(476,16376553667),(477,1135035761172635702),(480,139104932765884),(485,544997684231733304),(488,531472590087725078),(492,544730795554941606588886278158),(498,113263121064070),(499,117661167575174),(507,4464643554371321651225),(513,1139547611231699154),(519,8966090515553747280019),(520,1486246156249423882),(524,864770300137930799),(528,1053957775351300234),(531,1859791),(534,1135020364049801231),(535,62127574745120),(537,133606300901530),(539,7564079388915934544008),(543,9335151511563211866284),(544,8154384215269987958920),(546,13556752467),(548,2150183031385328187778551494787138),(549,43985767317518),(550,43985767284750),(551,43435675926542),(552,4501487493026295537711),(554,76473524235177996792119450),(563,4464404833902378016800),(568,12214329398),(569,15052993573043837698114),(571,68725382578205),(572,120960373194898),(574,15771222074),(575,576527278596030496),(576,65289410557456870878118033),(579,128657626120331),(580,1089972277175771305),(591,864777450520887329),(593,4722659249284775665693),(594,136355146293354),(595,1135035757548716094),(596,38688024583651682276335633),(603,132504976441422),(606,1085473624679514269),(607,4390725957743834423310),(609,16912441446),(610,118211325911187),(611,396364601467912214),(612,531473140380483606),(613,531473140380385302),(614,531472590289027094),(627,9150639020530688024665),(631,8855405529915917942896),(632,153825742750172195953045889649568328777762),(643,9150553451042148909206),(646,8154397743114857177230),(652,8707655931444491026493),(655,864721918002200606),(658,15704481859),(660,307039356319737415769300418588),(667,9335079443521531822237),(669,74962255829773725093593105),(670,66525755678752),(671,873796744135131270),(672,463918595744325646),(678,133605830877331),(679,56825306493165181198278796),(680,70374918914128),(681,76473745663680669208248497),(682,70374918914080),(683,70374918848544),(684,70374650413088),(685,1026935627563204762),(687,118211661447287),(688,1094498968359321746),(691,1982691),(692,9298212917591000186938),(695,9150512881256066572303),(697,8855468515433139003424),(700,576527830230720567),(711,133605428486346),(713,133056678477902),(715,1094503367077175502),(718,4169428061659701960721),(719,133605428011155),(721,102158585702495751690698770),(723,136355549880488),(724,131957033337000),(725,614091105973980459235259318432),(729,869290946692645017),(730,576527278931632160),(731,15704498299),(733,7600707103106110111775),(734,139102986346675),(740,4353823459647710224415),(741,113255536713758),(742,918831641232777354),(743,1080969473349263407),(744,869293696008462448),(745,168800160858396484364908356664655144878146),(747,103916064104594),(753,304567404733485990960005644319),(754,918828892453724301),(755,869298093518168209),(756,105561304514638),(765,544997683157917728),(766,9150548929847785488473),(767,616563055863014316976903454855),(768,4722875449006535221295),(770,132504976629838),(771,16912490526),(773,37178269378793632556113945),(774,783705505234690097),(779,932307249635246129),(780,1117010363922989118),(784,1139543762806513837),(790,128653062004760),(791,16241352734),(795,4538444013425616412704),(801,508942496047685664),(805,616563056268892237742038507655),(806,76473598022154291630325941),(807,1094490718129545350),(809,545000433883209784),(810,1139547611231764658),(814,67078330179646),(823,131949650665584),(824,64684873982270451391561862),(826,128655746359360),(827,16309051574),(828,76166496059285196444655648),(829,1572927),(831,8892357580805304238225),(833,4464643552723128221752),(834,117660630065241),(837,977345996164579350),(843,963883582840430656),(849,15053101678128404447290),(852,864771402066083873),(854,9335147007963584536757),(857,563017031415988284),(868,1139526167331815457),(871,534854175943384603354314457224),(874,1116993324646973568),(876,133605831139506),(878,136353803870266),(879,133605830647955),(880,138546720022561),(881,128652525133840),(883,562985691509096480),(886,36574175367826899372212256),(888,391858252256043039),(889,972895731106562248),(890,1049457474863251662),(891,100616656593031),(892,9335110971468037849243),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(896,211692274780987406),(897,544997684231667760),(900,544997684567400496),(901,14610379820359375208506),(906,1117024663345430617),(907,4722659247634904252433),(908,80273610948638),(909,1080959577744744497),(911,14647165200672710262850),(912,355820107844632593),(913,14942313105852063088706),(914,15052993570294320398402),(915,80273610948710),(916,4169256924873861890073),(917,9664208929),(923,8412584596254762442891),(925,1080944184179867760),(926,544992735355478071),(927,6641625096038660710431),(931,702641815480746012),(932,1139544861915488429),(935,1116972981198831736),(936,1053922586415644778),(937,1117021362663121002),(938,1917155),(939,1859759),(943,136355885244595),(948,544971292731129894),(949,118761685377159),(958,136353267245134),(960,128655746220065),(961,684627416971264024),(966,1121528812863414441),(969,136352327721024),(971,128655075237994),(979,1080982122229882992),(980,1026931779137937562),(984,62127709175822),(1013,819735405792378934),(1015,80273610948666),(1016,12416606359),(1017,864771402066083904),(1018,396364600662482975),(1020,927821796849270862),(1021,9150404801458388541468),(1022,963869287847886934),(1023,544997684231544857),(1025,47833453879321),(1026,1121514516997619865),(1028,11678310537),(1032,120959836332171),(1033,1135006073687965820),(1036,1121502422503882782),(1037,1121530463741739208),(1042,292760367212609550),(1043,136347697217651),(1044,1080943082251624495),(1053,14362787959),(1074,131953610121328),(1078,9298028294199628144764),(1088,545000433883217976),(1090,136355548946544),(1094,562985691509030944),(1099,1139544861982433421),(1111,76171514204273408931692711),(1122,74960116007446329566691358),(1145,133605160050886),(1147,43985767317574),(1148,62127709175878),(1149,8966135552100313743542),(1151,1026942225639678146),(1152,1139547609419415733),(1154,3837386685927263756335),(1155,3800470679781707800623),(1156,131955220422686),(1159,38689795484596856347164689),(1160,1135043456009175090),(1161,8412692696941886718105),(1162,35738087718941),(1165,576509136184016927),(1167,131951059845201),(1168,824256600021844102),(1170,9335147001364232749195),(1172,1117021362126331947),(1173,129207381934287),(1176,8412670175645416308881),(1177,9334921799940508549150),(1178,8855301932278463569979),(1179,120960373383315),(1180,2515288693821595256373964144181282),(1181,38689795484596856347287584),(1186,8412683683694915035271),(1187,14362288247),(1188,16644751479),(1189,136353804632183),(1190,16644489335),(1192,1058464124026142854),(1194,62128581632032),(1196,819734300173066256),(1198,544997684231585830),(1199,138552290582606),(1200,101717040849042),(1201,139104596893867),(1202,121503618818080),(1203,76472675527300427052957836),(1205,1139547611231568050),(1211,4722659249834732945440),(1212,1085473625417785504),(1214,576511335207272479),(1217,1134987379708313724),(1218,9298028309044847181980),(1222,1080963973643624487),(1225,1597596),(1226,1802435),(1227,16980418780),(1230,1139516820342284448),(1233,1117010367546597430),(1234,1121530462063755417),(1235,9187573042176412975271),(1236,614054529363309102598229131288),(1238,4722929496602459209788),(1241,1121523864725553331),(1242,16913350779),(1244,1139547611231617208),(1245,16309330098),(1246,100059920646177),(1247,14430003350),(1248,9187577560622870315190),(1249,1121514518809747640),(1250,1139547611231699122),(1252,1139547611231748312),(1253,16644055070),(1255,136351656714294),(1256,463918595676708878),(1261,9335174031211018723497),(1264,85768752603197),(1266,76473745663674068514472104),(1268,7933045820878902190230),(1269,35666521691353802938302495),(1270,1094498968694866066),(1272,968384983914987671),(1273,116560246309013),(1274,968391031765778567),(1275,8929048386074810925190),(1276,7563885732483294199948),(1277,16644055142),(1278,9150665994847035801656),(1280,16242098295),(1281,10469818395),(1282,16644964481),(1283,16711983288),(1284,972895730905047175),(1287,517946946456313882),(1288,1121529912375025817),(1289,972895731307823254),(1293,65289669010057027776749704),(1298,50583440990240),(1299,1135035757279698987),(1300,62128312811537),(1301,128654740119690),(1303,68727597850686),(1304,1139516820946133137),(1309,76473745663681218024734920),(1310,35667111987164711735410735),(1313,1121530463271854264),(1315,517946396499173414),(1316,68724845707293),(1317,797171222059499558),(1319,4353900032386247614511),(1322,1139536064882999490),(1323,9335079437474352136386),(1324,12886147105),(1325,4353683833214512390169),(1328,8855364958482313330702),(1329,66526359715872),(1332,10470162465),(1333,70376663900219),(1337,131955220938833),(1338,1597594),(1339,50583440990237),(1340,8855301948225745174700),(1343,105563317288993),(1344,133605092835482),(1345,563012083009585200),(1346,7084252354570109820987),(1348,118211594215559),(1351,936862535503896711),(1352,118211594494102),(1353,968389382498336903),(1354,1116998273120706712),(1355,14094540954),(1356,864749956622573611),(1357,9298280542513911234761),(1358,1139547611231649980),(1361,1139516820946280621),(1362,8597205120342162858031),(1364,950324398467506246),(1365,950324398467506198),(1367,106115020226720),(1368,869294795654430866),(1369,136355213410382),(1370,36574359866792833389576223),(1371,58337054090517623562469515),(1374,106115221528736),(1376,626472924513747514806054297794),(1377,76170960576725028734124079),(1378,1139547611231781084),(1379,16173744174),(1383,133605160050838),(1384,139103993176218),(1386,9335174029561348661427),(1387,4353895519991332724758),(1388,553978492321464352),(1391,136905573990569),(1392,544999334170386519),(1395,121504625459232),(1396,1121529913046376658),(1398,15052993573043099418649),(1403,8744666513181148037259),(1404,8929048386074810925199),(1405,131949382230128),(1406,869298094524833945),(1408,1121529913046393045),(1409,4353895519991131004953),(1411,62128313196576),(1412,62129655578703),(1417,360331405596942367),(1418,869295894494970001),(1422,7121271967153038532638),(1426,133054732361806),(1427,55616491349509745386070151),(1431,508942495175229454),(1432,118761685926023),(1434,4243215040154167599151),(1442,4353895520541424107599),(1443,15906521293),(1446,531473140380483654),(1450,1121529913046130869),(1451,76473745663674070997852354),(1453,1121496923670519958),(1456,76473745663678469782438082),(1457,131957033336999),(1460,129207381934285),(1461,9298276039463033012434),(1465,53199119357155448965939336),(1468,15053106169082238533698),(1469,129207851778258),(1471,4722659247085215547417),(1472,123615100291544634567647238),(1475,576509136184401952),(1478,106114683740217),(1483,37783433282878050847334432),(1489,4722659249284574347289),(1491,6825871803763126566944),(1494,2535581007851665260734022372622370),(1495,9335151511563212128460),(1496,5132066196407620016681475903127746),(1497,76473745632148872733720770),(1503,133605092352135),(1504,1139544311555858642),(1506,1974318),(1507,70427898814747242860322966),(1508,7933036814230610911367),(1509,1121530463741477031),(1513,1139544311555875029),(1514,972895730301067417),(1515,1139544311555612853),(1516,133605831155925),(1517,968389381894381703),(1518,810742502202212376),(1520,391843957598208031),(1522,1094492920508293259),(1524,14765211723),(1526,8634067131677480796298),(1536,1026942224498704541),(1539,9187505488733838868674),(1543,1139544862318362829),(1544,1089971726278901906),(1547,9187505488733100589209),(1548,1121502421899804825),(1549,5132066196407398601700599095820457),(1550,1121523865061171353),(1551,14765605011),(1552,1139540462862344349),(1555,1121529912375042229),(1558,1139539913106366621),(1560,65288746528717261354746001),(1562,869296444452053046),(1563,8892393620597372199057),(1565,139104597278893),(1566,869287647553724561),(1569,106115020071065),(1571,106114483200145),(1573,60453412252694212653424774),(1576,563016481593065532),(1582,7121294492848293650486),(1583,12886081569),(1584,38688024583653881232490513),(1585,128107467563142),(1586,119311374540934),(1587,9335174031210683580598),(1588,927847080649941007),(1589,113259361722383),(1591,11677450286),(1593,396364601467789343),(1594,106114214731921),(1595,113260167282715),(1596,131951865233435),(1597,134156727894231),(1604,98967590600762),(1607,98967590600734),(1612,65289410570967669760229511),(1614,1099011912761753775),(1618,75264598406562216347639958),(1621,8966086007002491936902),(1622,968374537145409671),(1623,1974499),(1624,1139547611231781052),(1626,7600878270131204579382),(1627,435806883542358030672054009992),(1630,1121502421430018193),(1631,1022384192871030826),(1633,788210208870621214),(1634,4501487472134567878682),(1636,129207381500043),(1642,9298276039463033053394),(1644,16912441374),(1645,1044953873154768926),(1648,16913465473),(1650,16643973178),(1651,62129386946608),(1654,136349643120727),(1659,16443400371),(1665,7121262966551994310710),(1670,508942495779250208),(1671,119311374590104),(1672,1425454),(1673,138548935098401),(1674,8929048386624566739079),(1676,10470252679),(1679,1139543209829400749),(1683,4612231017210392829981),(1684,1022435325195247754),(1691,1116991675178483832),(1695,1139543211641249949),(1696,15704481894),(1698,76171477310752275358351477),(1699,124806650757288),(1701,1121502422705234089),(1702,133605160050823),(1703,123615100178952994481725446),(1711,8412710711340798935190),(1714,139103052218396),(1715,136903225057464),(1718,968374535332282392),(1724,10201063448),(1725,1053941280395296874),(1728,927841584031326247),(1729,549472143847800858),(1732,1139547611231748280),(1733,15704481907),(1740,98967590600806),(1741,1139516820946329760),(1742,3800277003555106447374),(1743,1116992771199459367),(1744,70376932425790),(1745,1094500068206264470),(1746,133606300901577),(1748,355825057190371342),(1750,3800421135787424604191),(1756,4501275802401721540637),(1757,16711983320),(1759,869298093920878737),(1760,138555110088899),(1762,869298093786661009),(1765,828762947891437703),(1769,12214788183),(1770,9187577548526832779416),(1771,8855364996965287247904),(1776,70376932425787),(1777,70377133752379),(1779,698125016478736434),(1783,1121529912375124149),(1788,4612194960923368480800),(1793,626470506071704371203474423965),(1795,4501523500931586908202),(1797,1121502422705283232),(1798,15369650290),(1799,67078128672827),(1805,7158165463545855164550),(1809,15052993575241854238749),(1818,1116992773615968284),(1821,4169256928722756689952),(1824,138554572234864),(1829,7859033637662647066764),(1830,55617266144289887205113992),(1831,1117021362126258219),(1832,9187564034427402395801),(1837,1135039063197180016),(1839,8154420235271450837128),(1845,16643973150),(1847,139104060145821),(1848,1080962878159519856),(1850,515043810768819082324989821067),(1852,105561371598912),(1853,1026919682966642856),(1854,12214788211),(1855,85765799551007),(1856,1053941280395296891),(1857,16242262139),(1859,4464575984433388511263),(1860,8633945489401927565418),(1862,128656685883470),(1863,4464643547224429158422),(1866,136355146326136),(1867,15704481822),(1871,869298093987930257),(1875,16913399937),(1876,128655075270710),(1877,1080992560945946667),(1878,138554169581598),(1881,1085473625417654417),(1882,113253590360079),(1884,128650847346794),(1886,1135006073687965819),(1889,16913416315),(1899,10201079841),(1904,10470228001),(1917,1139547609419407541),(1927,10201727009),(1930,138552827412599),(1931,83569729544279),(1939,626472924476808980763803721880),(1940,131957099815024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400012 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170a06ec6cb01b9 0x8dc73d81bd083e 0x1cc09c80c301fe 0x15742a680dd0336) (w 0xf1c1de86d30b06 0x14e475e89b50056 0xf141e181150a3a 0x169420484050b16)) (q (w 0x10042f882bd0986 0x62c6d2804f136a 0x8e4521803d0c82 0x17cc5278c6e81bb) (w 0x3740af86d30dae 0x130c2f8804f057a 0x26d401e858b1b4a 0x160c26140dd8316))) (q (q (w 0x6c211bc6d30aba 0x65e1088a7f032e 0x6c643a846110d1 0xaf402784f911e5) (w 0x2f9211cc03d079e 0xd844284261883e 0xb7e370895485b7 0xc3e28e885d1096)) (q (w 0x1a6c47582df10f5 0x1a5216fc51d061e 0x6cc02740dd81ba 0x37428084f90422) (w 0xb7a06ec18b0472 0xb6c015818b022a 0x17c40c580dd02be 0x26d206ec18b136a)))) (q (q (q (w 0xb7e0c581b38be2 0xc3e43d837d1229 0x5ec26e8def1309 0x31bc18789550aa2) (w 0xf436b86cb0be6 0x1f0c7208461136a 0x226c4698c010d36 0x45406e851d0d36)) (q (w 0xc3e0c582df05b6 0xc6e16d89551c81 0xc6c18ec17f19b1 0x213c42b8c010f5a) (w 0x45428e82df061e 0x213a16fc0dd0316 0x842187c89b0d36 0x63443d831b865a))) (q (q (w 0x17c416d89550326 0x147460087c305be 0xc3c08a8e41136a 0x6360c5869b11a6) (w 0xcb4108818319b1 0x64c370887a8327 0x147434d8e4112aa 0xb6c0c680dd022a)) (q (w 0x23cc02740dd8316 0x3720c6c3cf057a 0x3760c589b50be2 0x6240c1831b1095) (w 0x14744aa847c8327 0x64c08a8e41136a 0x62c06e82df19b2 0x456230885c81bb))))) (q (q (q (q (w 0x72c0e281c91d79 0x64e2f882bc8317 0x14442428b4d136a 0x13c26e80dd0da6) (w 0xc3c60b841509fa 0x8da16fc9b50316 0x2d544e042378b16 0xabc37f431b8c82)) (q (w 0x123c5bd8ae8864f 0x26d416f84c10a0a 0x3902198c03d01ba 0x17ac5c3835588c2) (w 0x1374365802b032e 0x26d416f85f105b6 0x65c401815e832f 0x26d42f883310472))) (q (q (w 0x1dea0cbc2df0422 0x301a16fc7650d36 0x65c027858f082a 0xc3c4da80dd007a) (w 0x6dc31441978316 0x135c28a853f019e 0x163c2488b31083e 0x10406381388663)) (q (w 0xd5e2e089b4818f 0x103447b804b06a9 0xd564da841b05b6 0x17fc07f8321018d) (w 0xf3411c8354818f 0x62c1ab8ae90473 0x106c20a803d061e 0x123c11c4355936a)))) (q (q (q (w 0xf4187818b06aa 0x8e64da841b082a 0x8e43698aa90a21 0x65c198804f09ca) (w 0xf406e89b5061e 0x1a6c3e143558422 0x64c02743578f5a 0x26d418781970662)) (q (w 0x6320c9c03d01ba 0x26d40cb83550be2 0x1bc466c418d807a 0xd860df8ebc86ab) (w 0x31c1b2c35502bd 0x13c0c583c306f3 0x26d418781970662 0x145c60f8193031a))) (q (q (w 0x8e4288848f090a 0xd921bdc03d01ba 0xdec2d486950642 0x17cc18d82130382) (w 0x65c198804f0bd6 0x64c0c689b5061e 0x37411c8511090a 0x8dc3494213807a)) (q (w 0x144430d8193032e 0x8de01e80dd0472 0x57c107890718dd 0x157411b832105ae) (w 0x13c0c586d70426 0x26d418781970662 0xb6c06e818d007a 0x1122107c4c30366)))))) (q (q (q (q (q (w 0x84e47b8425075a 0xc840af890701bd 0xcc402786d7046e 0x6344da830f032e) (w 0x157426181b305b6 0x57a11bc03d01ba 0xcbc37b8695005e 0xc3c0cb8331009e)) (q (w 0x63401e80dd136a 0x6ce26181b305b6 0x3af42ee83790799 0x170c637831b0366) (w 0x1b5c10782370be6 0x65c198804f0316 0x64c0c689b5061e 0x123c2428517183e))) (q (q (w 0xf406e82390a22 0x6ec0de83608317 0x8e460f830f0316 0x3b45ad418b81ba) (w 0x77c1aa84cd02be 0xcc402786d30be6 0xf44da830f032e 0x14442428193031a)) (q (w 0x8e406e818b000a 0x187c174815e8317 0xcbc56f89a706aa 0x1444242818b0382) (w 0xc3c0cb8331009e 0x8e401e80dd136a 0x386a0c5c193031a 0xac40ab815d05c6)))) (q (q (q (w 0x2c240158e8d06ee 0x145c60f858b054a 0x28ec21a8d891e52 0x140427f8c17065e) (w 0x2b7c56285c5153a 0x7cc0aa85bd021a 0x18f41dc80dd132e 0x2b7a0abc03d0316)) (q (w 0x5542de810d03ce 0xee406e899703e6 0x55c01e818b0c7a 0x25842cf837682af) (w 0x4340ab832b063e 0x2a740f981550b7a 0x62c06e8997007a 0x14441498aaa82af))) (q (q (w 0xc7c63385bf0da6 0x301c0278c1709ba 0x2b140ab85d915be 0x265c01e863d0772) (w 0x3c9a0aec18b01ba 0x305c603815d0b72 0x18f41dc899715be 0x62c56281570bb2)) (q (w 0x86a0aec0dd007a 0x279416382e50386 0x265c0ab85d502ba 0x62c0f98ac5153a) (w 0x235a01ec03d01ba 0xb3a06ec8a70a82 0x13245a68c73196a 0x1a0a0abcb4d0b96))))) (q (q (q (q (w 0x117c5bc415d8b1a 0x5420c5c5550ab2 0x3534027415187e2 0x323a0c6c4dd09c6) (w 0x2dca0c9c26f04ea 0x4ca04ac0950072 0x3020cbc1390592 0x18f456f41b38bca)) (q (w 0x6ac5c68a0e8387 0xac1b8833483bf 0x155c0a8855483cf 0xd3c0918977072e) (w 0x83e0038caa82a3 0x279210dc6111535 0x26e40e18dbb058e 0x13dc26b41c3953a))) (q (q (w 0xddc54e4237891a 0x2fb211ccbd703e6 0x199c5a24293981e 0x70e0f981c2858f) (w 0x372a024c1ff0091 0x10e428841ff8642 0xb3e33388708593 0x296216bc02b10d6)) (q (w 0x19d46d042e58056 0x29c22382f50be2 0x19d46f0430f8056 0xcbe3158ae08637) (w 0xc6a16bc2d7061d 0x17a2187c84b014e 0x298a18dc02b088e 0x2a3c177435589c6)))) (q (q (q (w 0xd9622c802d06c3 0xd821bbc02b18bd 0xa321b0c365004a 0x584097825d0e06) (w 0x17fc0b18138825f 0x3fc1e685390812 0x58e0058c170642 0x114c6b382c90799)) (q (w 0xd82164ca070016 0x22bc31f82c90826 0x2f2c67b82c50192 0x76c07f82eb0bda) (w 0xb2619085f503fe 0x1a5406381630a29 0x18fc1648c17079a 0x33dc16280c9115e))) (q (q (w 0x17b41758a071796 0x3fc19081ff03b6 0x31e2fa80070016 0x199c064c67910b1) (w 0xc6a0b1c04f032a 0x1c68a41ff807a 0x13c0638f16858b 0x29c2ac84dd1412)) (q (w 0xb262f6891f0056 0xc6e1758b631365 0x29c22382f5174d 0xd9601585ed0e36) (w 0x13e41b2831b05dd 0x13c50481071526 0xb2412085ed0cce 0x34340ca42c983fe))))))) (q (q (q (q (q (q (w 0xc6e17985ed03fe 0xe6c1cb82510a31 0x24c403b8bc9086a 0x8642b98009180e) (w 0x282408389f50be2 0xbcc18a831f0636 0x2c002844705ea 0x9042f6802b014e)) (q (w 0x7b417540778592 0x17b40838a9305de 0x86603b8a0683db 0x3c9c5eb8dd501cd) (w 0x7fc50081630c7a 0x1d5410c81ed018e 0x31bc2f680770be2 0x1de2fa844705ea))) (q (q (w 0x116c2378bc90ecd 0x21d405385590826 0x282460384dd0bda 0xb5c005802b10de) (w 0x31c172407780ee 0x10dc5e4407780ee 0xf8c00589451262 0xac0ea8039012e)) (q (w 0x31e07f89f502f6 0x1320b1c3131c99 0x24c407281330966 0x2dcc03982330176) (w 0x3941ef850283db 0x76c1718c310062 0x7540b181ed0012 0x25c01c80c702b2)))) (q (q (q (w 0xac005817b06ee 0x3ca2018c0ff00ee 0x143c5e040979a1a 0x139a063c455079a) (w 0x1a0c03b84dd1412 0x19d4369862d0612 0x1dc74a858d0056 0x1bdc0eac5ed1e52)) (q (w 0x5541508e811a82 0x7546a041db9d06 0xf7c020840a83ab 0x19d4018809683db) (w 0xbd42fa8c6f0056 0xbcc2f681d5088e 0x25e22d8ce68063 0x7fe794867504ba))) (q (q (w 0x7b41b08413018d 0x31bc005802b03fe 0x1d5422382f50bea 0x35042c681c10b4e) (w 0x17b479480771d2a 0x76c0e481d50062 0x30ea063ce83136a 0x13c19786230a12)) (q (w 0x2c1b084131226 0x3ca403b8e951a82 0x7240ea80310bda 0x3a0c06389b503b6) (w 0x35042c680970eaa 0x3ca42fa8c6f04ba 0x111c17a86751d2a 0xc62f680770056))))) (q (q (q (q (w 0xc204bc1071525 0x3ec74a40318be2 0xc62f8803d0062 0x29c37586e51d11) (w 0x70666a8b30818f 0x25320eac58d0e79 0x5fc3ee41db85aa 0x32bc47d41ff8cd2)) (q (w 0x230460084f90433 0x862164c4911112 0x13742aa42198922 0xb243dc81ff0432) (w 0x14744a686690d9a 0x6c16a866b035e 0x34410742198cca 0x1d52164c5610c52))) (q (q (w 0x199400d82c916d2 0x22244608c070bda 0x253410c866b035e 0x1d5216bc66905aa) (w 0x124416b82c90662 0x199400d866b035e 0x864334888905aa 0x123437942198bda)) (q (w 0x154216bc3c509ea 0x301c20a858f0a3a 0x222446086cd09ba 0x219433488a308c2) (w 0x124416487550432 0x6bc332801b129a 0x2552171c2d50cd6 0x98439380fd04e2)))) (q (q (q (w 0x14741e189c90a72 0x353419886f30dea 0xb243aa82e3159e 0x253410c88651146) (w 0x19ac0d784911112 0x19a4332801b05aa 0x124421388fa8593 0x1ee40ff847685c7)) (q (w 0x104c46e858f1802 0x137427c8c0716ae 0x23044a682c905c6 0xb5433581af1112) (w 0x7fe33486650036 0x7fc16b84271601 0xb5433581af129a 0x1fca0ffc6650036))) (q (q (w 0xb264c1873b1bf2 0x4e1b4836d0025 0x1d3c02f805b1501 0x2efc4768755061a) (w 0x12a43bc42e391da 0x7bc128810d04de 0x21e405388d1049e 0xbcc15f867b0fca)) (q (w 0x29c0c2890e821b 0x61633d87e510f2 0x1104362823d1221 0xf340c287790072) (w 0x8bc54a8137046e 0x28ac10b822d0462 0xbcc2f788e9021a 0x41c65682ef0522)))))) (q (q (q (q (q (w 0x234444c800503ba 0x29c36a410d8056 0xb8c08641858056 0x217a086c611030a) (w 0x8601081858246 0x312a0f7c1f70751 0x4d60988135080e 0x2362010c1fb0041)) (q (w 0x2c1c4aa84e90ba6 0x14f415c88e708c2 0x1a6c01e86a111da 0xd442f88cb1126) (w 0x61400d81fb1b42 0x3a0c010401b8b26 0x2fa43d8401b8036 0x103457385108043))) (q (q (w 0x7ac27840358896 0x1284301860107e6 0x11bc21782f11452 0x24e20c2c71704b6) (w 0x77407d41eb8856 0x7ee39985a283ef 0xac08381050fe5 0x4f41a88cc4845b)) (q (w 0x8c6540801a845f 0x1a5211ec2111b41 0x14cc4b3425b8fe2 0x1e8c372823c8573) (w 0xb8e36c801a847b 0x1bbc3d080b30f39 0xa1439f42e58dd6 0x28c41d386c30596)))) (q (q (q (w 0xb2e0bd853306e2 0x1e1c3d0865f0479 0x1dfc165802b1af2 0x5ec7058ed70f16) (w 0xe9a11eced70f16 0xcd40bd8cbd0e7e 0x5ec3bf802b047a 0x368211eced70f16)) (q (w 0x32f43d0865f1af2 0x1e1c1b4836d17ba 0x1b9411e82110056 0x1e2c3bf82cb0f46) (w 0x8467708f0f1dae 0x8f637282e50f45 0x1de2165c6ef1085 0x1de2172c7e5030e))) (q (q (w 0x28a2178ca050a76 0xf474a86e309c6 0x1bbc75543139e52 0xc5668889290166) (w 0x289a063c6ef018d 0x90405383150dca 0x1dd404280dc862b 0x97c6ce4085888e)) (q (w 0x20604088eb11ba 0x27ea06ec6e511b9 0x8f4053425f947a 0xac3728848847b) (w 0x3741c5831b814e 0x1b44121432f84a2 0x74c4fd424384a2 0xcbc05989cf0486))))) (q (q (q (q (w 0x90e053802b062a 0x6a4153432f9d4e 0x29c0158a050aa6 0x97a0d4c32f0486) (w 0xac4e786d10d9a 0xbcc14880b3014e 0x90e0d480a70746 0x258406c8cbf0805)) (q (w 0x31c3658cb10b8a 0xa9c0538a050056 0xafc18a802b0486 0x31e0d480a70746) (w 0x90e18d86cd14b5 0x181a12fc5ed12bd 0x3384196823d0486 0x29c0d483a305e6))) (q (q (w 0x1812063c291018e 0x23c12f41a98bda 0x1bac43042438c0e 0xafe372886284bf) (w 0x175c15380d905a5 0x29c0158a051d4e 0xd0412f40d98582 0xd2414886cb0166)) (q (w 0xd0415f425f814e 0x97c1a482910d96 0x31e18a80c701b2 0x3740e982430e01) (w 0x376303831b062a 0x272a121c6290035 0x74c3688249011e 0x6a401589cf13f6)))) (q (q (q (w 0x29c06e80b3062a 0x6a6377885c81bb 0x39c212fc6ef0f79 0x37450242a78dde) (w 0x9fc14282a6857f 0x2cd442e4285814e 0x1d5446b89c50036 0xb2c06383a305e6)) (q (w 0x29c75386ef0056 0x6a2169c0dd057e 0x1b2c16983491c0e 0x6c01582cb062a) (w 0x3a9c0638755138a 0x292c06e82bf014e 0xac36886ef131a 0x31e06e8315014e))) (q (q (w 0x224206ec6ef11ad 0xa5c1a142bf8dde 0x17ac063429786a6 0xc5619282a685a7) (w 0xc5218dc96b0035 0xa9a18ac0a70656 0x301c480869503f2 0x15d42ed85d9062a)) (q (w 0xb4c15f8ea7018e 0x6c52381a8864b 0xbcc18a87490c7a 0x3740e98ea70746) (w 0xac16982cb018e 0x1be4568432b814e 0x281c6038c1a865f 0xcbc5b08566866b)))))))) (q (q (q (q (q (q (q (w 0x281c19a83c30bb2 0xdbc1b58315054e 0xb4c15f8ea7014e 0x16ec0f1432f818e) (w 0xc943608649050a 0x74c197832b04a2 0xac16585f101ba 0x31c1698ea7014e)) (q (w 0x1bbc04288a6850b 0x6bc169827f14e6 0x216053802b050a 0x2141d182f3148d) (w 0xb2c06e81d30be2 0x18f400d81a90056 0x29c1b780c70e92 0x372042c2d31d4e))) (q (q (w 0x1b346338d89154a 0x3a9c01582cb018e 0xb4c0428315014e 0x1b344f581e2810b) (w 0x6c14d81af0da2 0xb2c14281a9010a 0x74c053802b05a6 0xac16982cb01ba)) (q (w 0x17ac5024085814e 0x2812042c0c7010a 0x1b440428c6f0bde 0x1b440428ac6818f) (w 0x18f41488c9c81bb 0x50c0ef801b05b2 0x9b415f86cd0352 0xcb411e80f105e6)))) (q (q (q (w 0x352c0b282a71546 0xb2c368808518de 0x29c01580c70166 0x7cc0d5801a83bf) (w 0x6a40ef825f0a66 0xbcc196823d01e2 0xb2c0b282a71546 0x2146378d4b0056)) (q (w 0x29c06380b30da2 0x29c06380b303c6 0x1b440428c6f0be6 0x1b4404280de82cb) (w 0x195417b801a8357 0x59406380b301b2 0x78a06cc0a70356 0x2cc12f80d90286))) (q (q (w 0x29c0b28371018e 0x273c05982ca818f 0x31e06380a70056 0x29c06380b30351) (w 0x29c2f7826a814f 0x1b440428c6f018e 0x3684042c0dd1d4e 0x31e107801a814f)) (q (w 0x3663cd86990f45 0x9da06ec2f9191d 0x2141c64165810a 0x6ae04282988353) (w 0x23520efc17f1491 0x237442c83870be2 0xf14460848b14ae 0x236a0f1c889083a))))) (q (q (q (q (w 0x237423f8a551762 0x116c3ee81df02fe 0x22cc2f883e708b2 0x22241e283c903c6) (w 0x107404980051182 0x2142fa8c6f0bda 0x78e042861883bf 0x8fc438802b107d)) (q (w 0x2724179801b1276 0x235c35081e30d2a 0x2143ee817f1166 0xe1c42c420f90b2) (w 0x17b410787b911ba 0x17c446a85f518de 0x11640028c6518c6 0x23043dc81df1262))) (q (q (w 0x228c049841d1112 0x83e042857883bf 0x6a052c0850149 0x1844154423d8922) (w 0x97e150801a847f 0x6a135c6410035 0x189c00d42778c46 0xa66042839a850b)) (q (w 0x155214dc0850ab1 0x18f400d42a1810a 0xaa6247801a854f 0x6a15fc4970035) (w 0x187c00d42cb892a 0xbde04286ae85a7 0x1ac218ac0850d69 0x2142ab4325810a)))) (q (q (q (w 0xa8e151801a8657 0x25da197c085072d 0x2144be4335810a 0xd4e04289ac8683) (w 0x246a1b0cb6b0035 0x2f4c00d4365810a 0xde60428de086ef 0x6a1bdc8f30035)) (q (w 0x309c00d437d96ae 0xe265ec801a8703 0x2e8a1c6c40f0035 0x167c00d4395810a) (w 0xe6e4f6801a872f 0x30421d1c61113ed 0x2145bf43bd8c22 0x63e042818e877f))) (q (q (w 0x6a1e3c61115f1 0x271400d43c9994a 0xf7e0428a6a87b7 0x6a1f1cd4d0035) (w 0x249400d43e998f6 0xfc63088d4487df 0x6a1faccb10035 0x362400d44019b82)) (q (w 0x101e2b0801a880b 0x6a204c4330035 0x26e400d440f9b46 0x10be5eb801a8857) (w 0x2312218c0851bc5 0x21429d4433810a 0x110604289fc886b 0x2c92037c61100dd)))))) (q (q (q (q (q (w 0x184476144498c22 0x1156308862088a7 0x28a22bc6110911 0xc3400d40a3810a) (w 0x11962a6801a861b 0x1b21acc08506b1 0x1844317406d810a 0xa26144801a88d3)) (q (w 0x6a236c6df0035 0x163c00d446f8b2e 0x11f633b801a88ef 0x6a23fc9db0035) (w 0xee400d44038806 0x120e4e4801a8773 0x128a244ca3b0035 0x2142da448d810a))) (q (q (w 0x9ee042827a891f 0xa5630880850529 0x129a02ac61100a9 0x193c00d4491810a) (w 0x125e0428c60892b 0xa7224cc9bb0035 0x1844030429d8c22 0x7ce0f9801a80c3)) (q (w 0x6a251c9e50035 0x80c00d43318662 0xa1e143801a8407 0xc5a073c0e70035) (w 0x2140c543178c22 0xee308803a8317 0x6a0c6c18d0035 0x184418c426184c2)))) (q (q (q (w 0x54604281508633 0xb12086c10d0035 0x70c00d42c58c22 0x129e567801a8387) (w 0x61211bc2370035 0x70400d4185810a 0x8e611c801a8383 0x6a16bc2d70035)) (q (w 0x21401a44a9977e 0x216356801a806b 0x217200dca110035 0x253405344c1926a) (w 0x87e1bf821e89af 0x1994053437f814e 0x139e31586b289c3 0x3a274ce7d014d))) (q (q (w 0x193213ac27504de 0x72c36286c30bbe 0x13c628e82a089d7 0x1f7a279cb071071) (w 0x362a27fc7bb02fe 0xc5c27445038be6 0x17ac6eb431788e2 0x14162938d2688e3)) (q (w 0x1f2a287cd8b014d 0x1474195451982fe 0x14ee6238c348a43 0x1e1c3b18371074a) (w 0x60c0c388350f56 0x5ec3e589bd02fe 0x146628c87aa8a7b 0x14fe3c381830f95))))) (q (q (q (q (w 0x340a2a0c1870f95 0x14644de88351886 0x15164de88348a87 0x3022a3c0e31a06) (w 0x15122a1c17b0a86 0x14640bd81670742 0x26f41d488348a9b 0x340a05ac0b502f6)) (q (w 0x1342a2855186d2 0x20dc41e813b11fe 0x2e42a3851902f6 0x14640bd8543016a) (w 0xe8463a8c5c809b 0x13405789bd106a 0x153a057c17b0a32 0x14640bd80c30aa2))) (q (q (w 0xe8463a8012816b 0x26f441a80b50156 0x146441e87eb019e 0x5ec0988025015e) (w 0xc5c1184013809a 0x3402f805b0222 0x5ec09880250026 0x15340614013809a)) (q (w 0x13600980af02f6 0x4c02685470a31 0x13606a82848027 0x26f441a853b0025) (w 0x31742a240138a32 0x10e00980430a32 0x11441e8c010a31 0xe82055c8370026)))) (q (q (q (w 0x5ec071812d1a06 0x30d41d040af8a32 0x2ac0bb80730162 0x10c4de8835015e) (w 0x4e28c817b0026 0x14fc00985410ec5 0x10e0bd8aae8027 0x2ae22382f5014d)) (q (w 0x19941f482a71299 0x32bc16a866b035e 0x238c1ef8860815f 0xa040c885eb091e) (w 0x14cc28e80af0506 0x1de42b789d08163 0xbc30740b59156 0x236c45580b508f6))) (q (q (w 0x17b416a81af105e 0x194a017c5e10bde 0x347c36082f30c56 0x6bc05785e106de) (w 0x1da433a40b585aa 0x74c2f580010522 0x19742f782d504fa 0x29dc43840c3843e)) (q (w 0x2d427180c30f72 0xb540d780b1005e 0x72452a85330a3a 0xb8c0688406805f) (w 0x32bc017823d1abe 0x11f429781c905aa 0x11b428a402f85aa 0x41bf40b1880e))))))) (q (q (q (q (q (q (w 0x8f416a80af035e 0x17ac65780b10ebe 0x1b1416a8c3b06de 0x29a017c5e1005e) (w 0x183a057c21f015e 0x8cc5d985a11582 0xa9c1fa852f0772 0x17840e4802f03e6)) (q (w 0xbc22a80ae805f 0x2c623d8c36815f 0xbc05785eb1b15 0x2be2d080b0805f) (w 0x72405785371a7d 0x4435440b58bc2 0x5410640c38016 0x1f6c0bf87b6825b))) (q (q (w 0xf3402280ca8323 0x14ac065c28b0cfe 0x7ce006801500fa 0xf0c2ef84390b55) (w 0x3b82059c28b0166 0x29a4059819103e6 0xac29e802f02f6 0x4ea0f9c53302b2)) (q (w 0x3a106c3af0072 0x4aa10fc3230652 0x87c1d0813b06d6 0x12cc25d820d0e32) (w 0x32c02281b28257 0x3b84095867f079a 0xa2c0c881f30fa6 0xbc0bd8a690166)))) (q (q (q (w 0x4ae0ac802b0a7a 0x1d1a0d9c21f0751 0x9465b427d82fe 0x2c01c80cb1cbe) (w 0x3b840d9807d04fa 0x2cc29e802f0256 0x29a40c8802b0516 0xbe0f9817b02b2)) (q (w 0xba00bc187002d 0x16cc647402f8a66 0x48c34f80a680fb 0x32e34f820e8167) (w 0x36fc4ce85b31265 0x11b4068840e8257 0x20f40c8c39b05c6 0x11dc20d84708367))) (q (q (w 0x1d5400983e309ba 0x104c1f241f38366 0xa141fc84b5079a 0x33c06a84db094e) (w 0x145403181f30fd6 0x8f441e883708ee 0x83e21381b283e7 0x20e465789551085)) (q (w 0x6cc0f9851d041e 0x23c05441b38026 0x20e4421881507aa 0x17c42f585f3107e) (w 0x4c2054c1b3035e 0x2a1443d403f807e 0x48c42b413184e6 0x2d146cc4123814e))))) (q (q (q (q (w 0x121415280311142 0x383415f87fd0bfa 0xf418c83e90932 0x72c0e285770ae2) (w 0x48e09186d30392 0x23020f9c1070589 0xfa4458420f8cc2 0x72c1078d990cce)) (q (w 0x7242bb81c50ae2 0x24c35441238246 0xc470741c598be 0x1f34019802b0f9e) (w 0x1f820e5c48b0393 0x1f3c22382f50c2e 0x282420e8718841f 0x9f60e480d3099e))) (q (q (w 0x1f7c28f83010309 0x1f443ec875d0be2 0x29646b687cf0f8a 0x17b410787e10206) (w 0x7242fa8c6f0056 0x11620c2c44705ea 0x614107c0931262 0x134438c81cb04fa)) (q (w 0xedc0e484cf1412 0x28a0c2c12301a6 0x24c423a84af1036 0x28241db85ed08b2) (w 0x37e44c141c98246 0x1fbc2f684a309de 0x29c330865b0e9e 0x6fc3c187270302)))) (q (q (q (w 0x2640dd87f300d6 0x111c17a81c90126 0xc401580d3076e 0x48c08184cf1412) (w 0x2824081849480d7 0x82c75c4099899e 0x72633088590be2 0x111c17a8245014e)) (q (w 0x31bc2e780990062 0x111c17a85ed0bea 0x1fc0c2806b0056 0x29c0e4823c8133) (w 0xc422382f5071e 0x2d8c67b82e88393 0x1de43488d670d2a 0xbcc0e487590612))) (q (q (w 0x111c17a81990532 0x173c08184cf030a 0x2a640f241998056 0x66443a876710e6) (w 0x11642fa85f118de 0xbd403580990bda 0x1ae0c2802b088e 0x17b46378e3b09dd)) (q (w 0x1fcc3c181810bea 0xac069844705ea 0x40c2678a09030a 0x266035841d05e6) (w 0x1a4434a82d3053d 0x386c20e806a8303 0xedc2678a090132 0x1dc0f1406b81a6)))))) (q (q (q (q (q (w 0x34c22382f50216 0x2aa04cc06b0062 0x1c9c33381858062 0x34c04c80ff008e) (w 0x164031816e808f 0x21c44f0841880c7 0x111c17a85f518de 0x5be091820e8133)) (q (w 0xbd405386670131 0x26620e816f088e 0x6020ccc0050145 0x66428083210bea) (w 0xaa42f680990562 0x69c018802b076e 0x48c023806b009e 0x11c33180aa808f))) (q (q (w 0x11e035804f0062 0x31940f183210301 0x111c17a85f507ce 0x198c266406b8062) (w 0x1214076804f00d6 0x34c016810b079e 0xe62023c04709a2 0x143c154406b8e36)) (q (w 0x362c41d80aa8133 0x60675680a68217 0xeec34c80810ef5 0x167446f4081814e) (w 0x204420877311aa 0x29a040cc6f0302 0x9cc425418182aa 0x2ac40c041318262)))) (q (q (q (w 0x17c422382f518be 0x5ec023883b01a6 0xbd404c89308303 0x48c1db8099888e) (w 0x4ec1068a788333 0x48c25584b1034f 0x1a2c09181a68393 0x5ec0d7848501da)) (q (w 0x34c08880a1003e 0x240fc81ec834f 0xf340d380e30242 0x104c2e682350392) (w 0x66422c80bb0182 0x2841db817b0302 0xb42f8801f000a 0x17b40698111004a))) (q (q (w 0x48c023883b0bea 0xb4c5d789b4803f 0x104c0538d8b02aa 0x17b42f884590a12) (w 0x26441d844705ea 0x9401685f1076e 0x11c41d80d30222 0x55405540998246)) (q (w 0x2ebc04040a185a6 0xbd4053815505a6 0x17b42fa8509088e 0xb4c2908bae8157) (w 0x116c04080a702aa 0x20ec2f880ab08b2 0x17b422382f50bea 0x20405086be8157))))) (q (q (q (q (w 0x104c22c843b0872 0x111c17a810b0156 0x20ec2f685f50be2 0x94016801f0132) (w 0x7e02380d30222 0x13a2012c0170e31 0x362c023844705ea 0x7e00f85f1047a)) (q (w 0xb60bd806302b1 0x18e0b6811f15f9 0x2063d78a4910f5 0x212443d83bf0f45) (w 0x36439488728133 0x28672d83bb0d32 0xa92055c55f1075 0x34e0aa89b50b7a))) (q (q (w 0x18a06cc4330f9d 0x52c28d4063833a 0x27e2085c01f083a 0x444898071033a) (w 0x444090814b0246 0x1c601580050212 0x424093819d03dd 0x1cda090c02b000a)) (q (w 0x66657e81818246 0x1408481270242 0x2adc10f41218056 0x4240ce81210276) (w 0x48c038802b000a 0x49e0ce8abc8243 0x145a02cc05900c5 0x27c4205406382d2)))) (q (q (q (w 0x18c0b98c01006e 0x179c08e801100b2 0xe84071800f03f2 0x49c091819d023e) (w 0x47c038810b0222 0xac00281090242 0x102c268851480b3 0x33240aa406383f2)) (q (w 0x8042d284d6824f 0x1401581e100c6 0xde01b815b0302 0x332420b821500cd) (w 0x27c0938037079a 0x16cc091836d0022 0x1c4085819d0222 0x424072811d023e))) (q (q (w 0x60401585d7000a 0x48402c816702d6 0x47c02c8181015a 0xac00281090242) (w 0xca44bc40378296 0x87a031c19d00b3 0xdc0318199097a 0xac0028109033a)) (q (w 0xec05340378246 0x4041d981bc80c7 0x27e09183cc80e3 0x2952056c1231225) (w 0x48c00741098246 0x260918008801f 0xdf2085c1231761 0x48c47f41118246))))))))) (q (q (q (q (q (q (q (q (w 0x47e0918c00823b 0x156a090c1230a6d 0x48c52b41278246 0x5a609183ee82cf) (w 0x1ea20b5c123081d 0x48c14441738246 0x666091867e8303 0x39ea02bc12300ad)) (q (w 0x48c03d41a78246 0x6f6091893080f7 0xeba0e4c12305a1 0x48c32541cb8246) (w 0x39e09180e683c3 0xac20f1c1231c05 0x48c13a41e58246 0x4b6091812c83db))) (q (q (w 0x6420f7c123043d 0x310c03e41238246 0x344203ec19d013a 0x14941d883ad08a2) (w 0x5c204ec84d0b5a 0x23e20c8c11f0292 0x2720cec3ad0756 0x21f42f8888b0bea)) (q (w 0x222a0cec88f033a 0x6742f585ef013a 0x6761a78db8813b 0x7ea0fcc1a11831) (w 0x14d436341fb8dfa 0x122c04f4201896a 0x136c1ee80c6841b 0x106c118420f8596)))) (q (q (q (w 0x30e00a80c2843f 0x29a0b2c15b02c9 0x9ce01e823582b6 0xa6a13ac4e306c9) (w 0x9f60ad80a7097e 0xe541cc83050225 0x6d2089c15b091a 0x13c0d982e3061a)) (q (w 0xa0633386610cd2 0x123a141c15b05b1 0xf405142898a3a 0xc44363428b820e) (w 0xe2425a879d0b7e 0x59c20a809f015a 0x23a42538a910212 0x224401e8e410f4e))) (q (q (w 0x3ca4145802b10ea 0x1232145c66f02b6 0xac43a82eb05e6 0x21743f080d5019e) (w 0x29a14fc1490f7a 0xb160ad82b18cde 0x56c14f88650561 0xb8c21380c68563)) (q (w 0x7ea168c0d5019e 0x229c15d8089011a 0xf447482891256 0x22dc07c80a702aa) (w 0x35440380c505a2 0x219442187e101ae 0x56c04e82b1053e 0x24ac1ec88a68113))))) (q (q (q (q (w 0x106c0b340c58512 0x22dc06381fb841e 0x55401e88e9018a 0x5404480a71c82) (w 0x1f8406b80d5019e 0xa7c432884311ae 0x1f82044c15b0562 0x224062c7bd02fe)) (q (w 0x2bec0c040898292 0x33e044819510ca 0x137427c83f711d1 0x1f8408c80de81af) (w 0x60c3f040df82b6 0x10841e780de841f 0x35c1c684d3114e 0xa1431584b9013e))) (q (q (w 0x5ac07e80d10f3a 0x2a5c067800d002a 0x22428a851b081a 0x33c05340d1857e) (w 0x39c2053c15b007a 0x4ec1918329188e 0x35e02280e1033e 0x1744738807300ad)) (q (w 0x67c19183290252 0x310c2e883a880af 0x38402280d700ae 0x9ea02bc19f002a) (w 0x35e3f080f9041e 0x15c3ba81870869 0x5408f80d70f3a 0x22428a851d019e)))) (q (q (q (w 0x1c5445b87e1057e 0x314247405781a2 0x22428a851d00ae 0x34445b88e9057e) (w 0xd4412688ea80af 0x21d40c484670982 0xafc04487e100ae 0x15e0ad88e910ba)) (q (w 0x139a068c2890a29 0xa8c43a828506a2 0x35e47582bf0056 0x15e42180a700ad) (w 0x29e42e8e4101ad 0x29c18d87150541 0x2240c085150a3a 0x58415f80570546))) (q (q (w 0x15e02b802b10ea 0xb12044c15b0529 0x119a02bc057019e 0x56c12340a782b6) (w 0x35e0ad8248819f 0xe6206fc15b0531 0x56c197412982b6 0x83e0ad86ec8277)) (q (w 0x28ba123c15b05b9 0x274001424982b6 0x9ee04e86fa8007 0x1c7a142c09d0a51) (w 0x2743914295813a 0xa7e04e87248533 0x2e5a151c09d1759 0x2745c042b182b6)))))) (q (q (q (q (q (w 0xb6604e8d4e858b 0x99216ec09d16f1 0x2740d6426582b6 0xba604e8e22835b) (w 0x720ebc15b03ad 0x56c32e401d82b6 0xbd604e8aec85d7 0x1242184c09d08e5)) (q (w 0x56c24b430d82b6 0x2960ad80a48623 0x5420c5c09d0315 0x56c1b1409d813a) (w 0x77e0ad81de82a3 0x1aa031c15b00c5 0x56c270406b82b6 0xc5e02b873a82b7))) (q (q (w 0x344218cc2910505 0x3401b431b8bea 0xcbe32d8e8e806f 0x55a11cc02b0471) (w 0x139430541579ba6 0xc40ca823486c7 0x20a40c7877086d7 0x216443887b903be)) (q (w 0x52c09e802b088e 0x13c33385f51a22 0x3bc561418f847a 0xa4467b825f056e) (w 0xdac0c785f11242 0x142c0238031000a 0x17d4688802b0296 0x21c20c7c5ed047a)))) (q (q (q (w 0x5943b841df82ca 0x8d215bc34f0622 0x59442c42b38566 0x77c02782b3056e) (w 0x77e688804f02b2 0x8c402782cf0309 0x39d20c2c02b083a 0x1cac52c81c5037a)) (q (w 0x140bd815903ca 0x852159c00d0022 0x19c2fa80bd0456 0x17c40b7806907fa) (w 0x10740088093037a 0xbcc1ce80a2842b 0x18344908cf701be 0x17b402380050bea))) (q (q (w 0x85401581850566 0x111c20e851b0552 0xac04d81de842b 0x225c033409b8062) (w 0x97c19b896315ee 0x17c42fa892119ee 0x146c023802b000a 0x26a023c5ed083a)) (q (w 0x85429c80470126 0x146c15482310786 0x1aa023c41d0a2e 0xf9c22c40678126) (w 0x7942fa813100ce 0x140238169024e 0x61415985ed0462 0xac20e851b0552))))) (q (q (q (q (w 0x14e420180a2808f 0xf142f885ed0eaa 0x52c23c80050786 0x19e023818f001a) (w 0xa441a1856910b9 0x17c43aa85ed0486 0x11e428e813d0062 0x19c0b38131001a)) (q (w 0xac008818f083a 0x2bea023c0470296 0xc411a86610192 0x17d468885ed008e) (w 0x1ae018837880cf 0x212c035866110e1 0x564015804700ce 0x22402740678056))) (q (q (w 0x22600f83a280d7 0x107400680050a36 0x17d40a5809b808e 0x1bc11a406780ce) (w 0x14341ff84d28193 0x49e285810907ba 0x1409380890a21 0x11c20e800d0022)) (q (w 0x1ac04d805b00ce 0x11e2fa80470062 0x39f402dcd8b0469 0x1b6676806c80cf) (w 0x318c1fe84830d9e 0x14cc28d84ad18ca 0x22614e81af0a2e 0x16a04dce7d0469)))) (q (q (q (w 0x146c02380ab0be2 0x47422c4127883a 0xfec346411d98ca 0x116c17884591036) (w 0x4169832b091e 0x8f40d7811d046a 0x17b42f88005024e 0x4405585170a3a)) (q (w 0x4c620e851b008e 0x4c453485330619 0x11c05585170be2 0x4a098c41d0a36) (w 0x174066415b82b6 0xf9c1fe83c3037a 0xaa40b78231000a 0x107409881270a36))) (q (q (w 0x28404c405d8022 0x66c05e8251046a 0x6bc6e98069033e 0x344402e853902f6) (w 0x11c2fa85f10bda 0xff41e181bd0a2e 0x5bc118800507ce 0x4c4093851b0552)) (q (w 0x289202ec011083a 0x133407c88351346 0xccc21f834901b2 0x121416989f30ce2) (w 0x2661e781af1ba6 0x69404c80010469 0x1b2000c1af1ba6 0xaa404480010342))))))) (q (q (q (q (q (q (w 0xf9c0d7851d0a36 0x628b85330462 0x40bd86cf1dc1 0xff402e85330906) (w 0x4740b783e718c6 0x146c28b801f0552 0x4c42f681270462 0x3400880050be2)) (q (w 0x3362000c047083a 0x8d400fc2df030e 0x11c00981af0cd6 0x3400281c50572) (w 0x4029809314d2 0x18c534405382f6 0x8c433280010126 0x11c009841d00a6))) (q (q (w 0x8c42f8806680a7 0x8d202ec047083a 0x107428d80470156 0x19c2f6831280cf) (w 0x6bc02980010126 0x62f8804700ba 0x101c28580d30469 0x4023800d00b6)) (q (w 0x20ea000c5f10eaa 0x4006ce7d0246 0x602385f10eaa 0x11e3e68e9706f1) (w 0x8d2029c23d0a29 0xe421b405d8cc2 0x1b63aa836080cf 0x344c0c4886d10f5)))) (q (q (q (w 0x61c3bd81830f46 0xf3c4ae40898fce 0x15ec067409386f6 0x196c11a409999ce) (w 0x3442050c8dd11e2 0x252411a40ab8be6 0x3660b08874819b 0x12f4621805901b9)) (q (w 0x1f3202ccf0f02f6 0x21ea06ec84b0312 0xd208ec7e70312 0x20ec11a412788c2) (w 0x265429989928263 0x13742c58cda82c3 0x2c1c673820f05e6 0xfcc013416981be))) (q (q (w 0x4a406f8b07056a 0x5be32c8264804f 0x4861b9812109d5 0xc520c2c4490469) (w 0xd7c0dc8383044e 0x9b462f418f8562 0xbe403e419b84de 0xe9c13c819b14d2)) (q (w 0x65a03ec17b0b66 0x1f320cbc1010072 0x60c3f2419b9cfe 0xec052419f8f42) (w 0x68601580131dc2 0x5ec299828703cd 0x6860cf81a11dc2 0x67c0d08cd90149))))) (q (q (q (q (w 0x67e01580130306 0x6867878c471031 0x3b840d08cbd1639 0x18ac19241a19e1e) (w 0x60c0d0819e835f 0x32c009419f82f6 0x67c10841a18056 0x32e0658122833f)) (q (w 0x7320e2c1db0469 0x7366218c4718ea 0x6ee08080370375 0x77e0bd8c3d033d) (w 0x7961b4836d1025 0x22020f3ce9f033d 0xbcc1968d3707e2 0x48c2a586650752))) (q (q (w 0xdc41b4836d1a8e 0xac009817b03ce 0x34da0f3c1df033e 0x351c09181f918a2) (w 0xdc41b4836d03ca 0x77c015819f0692 0x7960cf8e9f03ce 0x6420f3c101164d)) (q (w 0x6460718207008a 0x6fc034814b02d9 0xc8c07181e70322 0xac065801282db) (w 0x5b4065cd471912 0x77c0bd819f039a 0x32a0b6c1e504fe 0x79413f816d06d2)))) (q (q (q (w 0x5fc64740cb83be 0x1374049411b8236 0x9243ee81d30796 0x46c0bd8dc48127) (w 0x5b6065819f0bce 0x1f820c8ccd90469 0x1d5c6578d110126 0x66c28280130246)) (q (w 0x46c3f282091a26 0x5ec1798329065a 0x32c3d2819f0056 0x5ec13f83a8837f) (w 0x2c5464741cd837e 0x6fe0df81cd02f6 0x73606581df0235 0xdbc229802b02b5))) (q (q (w 0x46a0adc16d039a 0x13f4269411b98ea 0x16242c683cf0f82 0x48c11e855d0b0a) (w 0x7fc3dc8d1103a6 0x67c01580130be6 0x26920e6c17f0f7a 0xac71a832d035e)) (q (w 0x73427f85c7046a 0x67c1b78d1306ae 0x46c0bf87bd0692 0x6fc0b680cb033e) (w 0x8640d4415b82b6 0xac00985eb0b6e 0x5b41b78d1302b6 0x32c0cf811b0196)))))) (q (q (q (q (q (w 0x46c1918eb28237 0x10c08d415b833e 0x5b671a82348087 0xc8c0bf802b134a) (w 0x6a6065819f0236 0x9aa0b6c17f02d9 0xac0d4816d0342 0x5b608d80cb0336)) (q (w 0x1c0c17e846b0545 0x1acc3ee86330126 0xd6c3e287e5062a 0x18ac1a940938a4e) (w 0x24c27e89a50036 0xac009835b0a4e 0x6e0cf8323055a 0x1f3400d828f1a25))) (q (q (w 0x9e4688816d0f4a 0x46c191804304a2 0x32c0ad80c5033e 0x366c18e83568037) (w 0xc8c065817b0036 0xaac00dc19f0236 0x5c3e94043833e 0x5e0058011002a)) (q (w 0x4040e5803f0011 0x3f401b8024807f 0x24e00d8a69033e 0xdb419482f90599) (w 0x52401240c594d2 0x4d2065ca690296 0xdb401f8093018a 0x6c534819f02f6)))) (q (q (q (w 0x284c04f411b8086 0x2b409980410046 0x32c080803f00f2 0x5ec08d817102ee) (w 0x6c00b8a69033e 0x40464c403f8086 0xe7c0f7404189f6 0x135424983a7004a)) (q (w 0x1ec09980c507fa 0x13ec02080930196 0x67c0bd811f0a62 0xfc00d801714d2) (w 0x10602c8a68807f 0x96004800f0049 0x10202cc0a50025 0x61c3f340418036))) (q (q (w 0x6ec5e340798ef6 0x1ee27e8c1d065a 0x4e426c80230091 0x8c01b80708047) (w 0xcb460e807b004a 0x10c00b817b09fa 0x29a40cf803f01c2 0x105c0b940178036)) (q (w 0x7c01580588047 0x6c00b82e50d4a 0xca41858e6e802f 0x1040bd83a5074e) (w 0x1e4534837100fa 0x5e0cf801b002e 0x129c11e8b470159 0x7e0da82e28037))))) (q (q (q (q (w 0xb2c0264025836e 0xfe6728234806f 0x2e2020c1ff0469 0x2b2021c0c1087a) (w 0x11dc52c8c5f00ce 0xf8c005801702f6 0x13ec52c40498952 0x5641f18049023e)) (q (w 0x18a024c00b002e 0x12427e80f30cb2 0x12600b8a5902b2 0x27c00483e11435) (w 0x136005807500e6 0x394026876b0175 0x1240cb81330272 0x56462f81010072))) (q (q (w 0x12600b817b14b2 0x2962026c01718bd 0x13600b804d0072 0x2a0c3c0805507c5) (w 0x10ec22d86c50112 0x2411981a704a2 0x10c0cb813903ea 0x3643b58137013e)) (q (w 0x40409980e50332 0x2c0ac8a59009a 0x5ec00b8c5f0092 0x39409b809f0a62) (w 0x1340bd81010266 0x2c00b815914b2 0xa34128870280ab 0x116c0bd80290086)))) (q (q (q (w 0x2b427e80f3009a 0x15427b819901b2 0x1240058c5f14b2 0x2f6c52c4029802e) (w 0x18411e4043802e 0x13f407980ad03ae 0x66406c81bd044a 0x317c52c805509ee)) (q (w 0xa3400b80490016 0xa600b80290086 0x10e24981490a25 0xa402188110d51) (w 0xa32021c01702b2 0x52c11882350cc2 0x5c0ac80290d52 0x47c05684808093))) (q (q (w 0x12400a80fd01c2 0x56452c80430a62 0x222021c01718be 0x56424981490d92) (w 0x7b42fb4049802e 0x11405d80b90332 0x105c07180e5013e 0xb4000841f00be)) (q (w 0x474354853300d2 0x2964014817b0092 0xed400b8c5f02b2 0x2a0c06c402d8086) (w 0x2e422d819904a2 0x1e0404f80450176 0x107c02f84171c96 0x56452c817b00d2)))))))) (q (q (q (q (q (q (w 0x1361da801718be 0x14c408f80450259 0x5c41608090808b 0x38424980db008a) (w 0xa40bd804d0d52 0x5c62f815914b2 0xb424f86a5076a 0xa400b81590086)) (q (w 0x26fc548809e805b 0x1eb40be87cc8087 0xdd41b9800e808b 0x1561278d10809b) (w 0xef202cc94d0469 0x2f5419086950722 0x11473c405f8206 0x1aa2022c03b0d3e))) (q (q (w 0x1a84024878104c2 0x1140ac80dd0d36 0x5e0148017005a 0x311c6218c751af5) (w 0x61c0c187730f36 0x34a014c7df09fe 0xa43c0402d872e 0x11601587968053)) (q (w 0x16c01587550245 0x11411a4049808a 0xa82031cd8b00c3 0x26d403040298052) (w 0x34a038c6a500cf 0x1842428155126e 0x3e428e80450992 0xac4208049116a)))) (q (q (q (w 0x70c47140458fbe 0x239402284dd09c6 0x12445a851d00e2 0x19a014c02900c6) (w 0x138c471832d0856 0x13740318049116a 0xc640aa40298052 0x12601e8060808b)) (q (w 0x362c4da85330405 0x1d54236840680c7 0x1846c5816b047a 0x210407680f5116a) (w 0x186014879b0056 0x18411a82ff0089 0x1e6c02488e30ea6 0xa601588410052))) (q (q (w 0xcd2022cd8b00b9 0x11a411a4049869a 0x19e58388d680c3 0x22aa038c0f90151) (w 0xa32039c955091e 0x2f84027407982ca 0x1f61aa804e80f7 0x9e230802719cd)) (q (w 0xcaa00ec01d1a19 0x62a044c45d0a46 0x22418086ff05ea 0xba2048c9a90113) (w 0x99c1a0836509da 0x24e05380df06ba 0x2182013c049004d 0x123c430404982de))))) (q (q (q (q (w 0x123c03988e8814b 0x1454011820c80e7 0xc240c540238296 0x2e612e80268153) (w 0x15241848299031d 0x147405240bb89be 0x132424284790183 0x32e2788476818b)) (q (w 0x31e423c851d0139 0x201c46380570f7a 0x15e047803508c2 0x14cc1cb84870049) (w 0x5ac0274025847a 0x3660b0840081a7 0x3444727808f165d 0x21ec0a8887481b7))) (q (q (w 0x362c06440df90e6 0x209c11a40e18bd6 0x73c1de40e380de 0x3fc75a825d019e) (w 0x140c07d8d11000e 0x217442c87ff0f12 0x20cc0928092819f 0x12401d87ad019e)) (q (w 0x2154071885108c2 0x17c4070885d0fda 0x1bc02d806f0166 0x339c11481ea8093) (w 0xc0c18383930e12 0x39e4064406f8b1a 0x14c06640498092 0x4f447887c10a66)))) (q (q (q (w 0x93450140938286 0x251c32d823d11ba 0x32bc09140b3827a 0x24c05982348193) (w 0x2aa049c049007e 0x41c07d40b38bc6 0xc04687b0819f 0x17ac385885110ba)) (q (w 0x48c3aa85ad043e 0x1eb40a0813f019e 0x5ac118824d081a 0x218c3f6813d047a) (w 0x38624282c68007 0xb6435185ad0842 0x21643f6813d0f5a 0x13c271803110a2))) (q (q (w 0x3ec00c80050006 0x38c070824c81c7 0xc4428813d09c6 0x218c42c8003009e) (w 0x38e024809310c2 0x147436182d30a29 0x29c0aa848f0692 0x20cc02788610bd6)) (q (w 0x3940ea885c81cb 0xc02780e31066 0x124430886310b2 0x5aa001c093027a) (w 0xb4c14940e3819e 0x1eec0aa84210a66 0x4f407d80050bd6 0x7c401881430d42)))))) (q (q (q (q (q (w 0xa24070851481cb 0x3ec071818d009e 0xc416d88dd027a 0x23a2070c0e511e2) (w 0xc474a88ab0166 0x31dc2fd87bc81cb 0x2c1c16388d681e7 0x6e4131833481eb)) (q (w 0x9ec09d8303060e 0x3d4453889f0fee 0x13c079824d090a 0x3ec071818d0032) (w 0x5140a38143027a 0x66018833d01ca 0x23ac4da80b305b5 0x12401880e10032))) (q (q (w 0x34a00cc0030126 0x2b62069c0ed01f2 0x18dc0af40e18ff6 0x2b5c45540e591e2) (w 0x3a54423841b01f2 0x55a079c6d311b6 0x29c42040f589c6 0x13c07980f50836)) (q (w 0x93428b8053090a 0x6407080e50a66 0xc3508143067a 0xe024813d0126) (w 0x8d412e808f0131 0x43200cc8ab11d2 0x118400c8d110be6 0x6645588e911b6)))) (q (q (q (w 0x221412e846106b1 0x24e11a877d0156 0xa0a04cc08f0155 0x386369813b0672) (w 0x8f416880970fdd 0xbb417140e58002 0x25242f58755094a 0x3ce2f78d11046a)) (q (w 0x411e8097003d 0x24c00c401f88ca 0x43406d40199292 0x41c00d85068127) (w 0xd2429980250d8a 0x8f40ce83430f72 0x1d54171829106ee 0x1df400c80930cb6))) (q (q (w 0x2524079888501b2 0x6dc69481fa8033 0x404b801f0eaa 0x3644a4823d0032) (w 0x90c24381b48033 0x28400c82348037 0xe0018049007e 0x10542df82010085)) (q (w 0x4240b3834908f2 0x2a4416880a70eaa 0x6cc091816b094e 0x16200cc161047a) (w 0xf3c08b40038006 0x2a4426d8109004b 0x17bc688808f019e 0x16611e886101b2))))) (q (q (q (q (w 0x217406780b7094d 0xc4428886100b2 0xd8c37b878880b3 0xc4428885901f6) (w 0x162c30785e11912 0x16bc122858304a2 0x1d5442d842f0b62 0x36a4589845b0bd6)) (q (w 0x1b4c2f78d11011e 0x16402783d510c2 0x16642c803110a2 0x3ec049c18d160d) (w 0x2184428805910ba 0x147401240598062 0x63406782a109b6 0x17ac746823d01f6))) (q (q (w 0x3a32012c03103e2 0xc4012808f0bd6 0x1442012c5ef1a22 0xb1c20684850512) (w 0x350474686851b5a 0x344401885eb1d2a 0xc012804f0bde 0x10540b340258092)) (q (w 0x8dc09b80430143 0x22ac11d80a3019e 0xa2c2f98d110bc6 0x2aa021c031047a) (w 0x36e47480b78676 0x144424287151699 0xa2415d8a61081a 0x36c2f98d110bc6)))) (q (q (w 0x10c02780310da6 0x2dc453404381b2 0xcd2021c0310086 0x344412e8d0d00de) (w 0x228c44f87f70be6 0x10c04c88ab114e 0x10e02c86a10062 0x3ca474a80930145)) (q (w 0x9402180311d1a 0x11da012c0490006 0x136c08f83cf0446 0x38c0678d191522) (w 0x21c23d01f6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695883),(1,74960484924344741665177631),(4,98967590600839),(6,15168094327),(7,98967590600843),(9,12214255649),(11,1761313),(12,626462646356497154719584100384),(13,579424250811879450217538437234),(14,1260130955539352388038788958694793730410692640),(15,8338896709049076080754),(16,990876588000796686),(17,8117535776316270551179),(18,626472620363592477318148522015),(19,2434168957717602225318902014165024),(20,15705055338),(21,1581239),(22,8634067118480186892402),(23,139104395960353),(24,13893034107),(25,14362271774),(26,945799907514777614),(27,1098996516981465202),(29,10537099379),(30,2039931),(31,16643997754),(32,999479),(33,532372856547018156931669024782),(34,15704416359),(35,15704440862),(36,1116998268421931039),(37,16913408123),(38,1139514620849135755),(39,1753174),(41,120960708722802),(42,792727004046802990),(43,4868298286843922604763396389994527),(45,15704440947),(46,8188223591),(47,616566683083258069028239982707),(48,7919788062),(49,1053948427824767099),(51,1080919991568162848),(53,14362296435),(54,9298276034514291146866),(56,8670789432453672198167),(57,9150666037726378909728),(59,136903090692231),(60,105561304260641),(61,963801110274261023),(62,117655864999968),(64,9298023790045345349664),(66,9335133493863415980146),(68,20771215870713849035950205979167293465),(72,22654669338556056470572542923100011490131996590112),(74,435807790716356108556700885127),(75,968389382498607239),(76,129197918117903),(77,12214812787),(78,247615815549269652104945049626),(79,116561924391106),(80,9335110962671945056450),(81,136355549470854),(82,1116943290961707040),(83,544971293066715168),(84,123315045737118400003014688),(85,1925166),(86,977399330331181209),(87,9187564045973415370897),(88,8892393620596902437009),(89,581868997102401859816719122463),(90,76473745654648177092173969),(92,2434168957717602225318901947056160),(93,11419342023232525611076618785153245535848049672223),(95,53199119357152700186869899),(96,1117014209461698592),(97,13087801377),(98,5030423863128017547684647033634838),(99,968387179649851506),(100,132505581043826),(101,968384978210193440),(102,16644751482),(103,118209782145145),(104,945840592264028192),(105,693617018469081111),(107,25841342136334),(108,16644595826),(110,12885377057),(111,9298240005715929251904),(112,37176867295622597395611670),(113,968374535534354546),(114,7933032297433689636922),(115,76473745587108476802629746),(116,954879131560116373),(117,1116998272918429726),(119,549504033309073455),(125,12282019961),(133,626472924366164548418442690754),(135,62870636635067122243977356),(136,9335174016915689980018),(137,556718568951107832549807390982286472355865),(138,131946831798330),(140,355825057190502431),(143,121509458231453),(144,9335137978771412787357),(145,124259243835506),(146,1116998272918437945),(147,945818049456635918),(148,35738154827808),(149,76471679322055653175992350),(151,74962256117997502699266081),(152,14362787962),(157,35738154893344),(166,914274159763513375),(169,7969961809431198228630),(170,15704932475),(172,12886179873),(174,4464643552723061112888),(176,2072771),(177,55315034689386229911437448),(178,8188125271),(180,34155106238985175625367582),(181,118207835979890),(192,968374535534567538),(194,113257885884494),(198,74225155981401),(200,16912400414),(201,810745251450986526),(202,131955757604976),(204,1085484072456175761),(205,10469457953),(206,4501298320399858393117),(209,623994323983012571395333406780),(213,549504031027224607),(214,247605841542286926641138581510),(216,1080977173152145472),(217,118209714733110),(224,76171477238713925323776114),(225,1139547609688113266),(226,16643997751),(227,1139547611030020277),(228,75263639076779642816970886),(232,12214788154),(237,16643973175),(240,75263565325837645441851527),(241,76473450376141908490027165),(246,810745251450986635),(248,136355616088184),(249,968374536943755379),(251,100617059360889),(254,9150512907648506642489),(255,974903),(257,1139531664957284466),(265,262473514905463728072425013318),(267,128654404575370),(269,9298280541962477576307),(271,1058464123824849010),(272,116010692018355),(278,968374535333167168),(279,46850487745583290681614383),(280,118211057238130),(282,999542),(284,76473745587108477003858034),(286,14430134386),(287,98968060182643),(289,124258908258418),(291,531454995955236886),(293,1067415239395909679),(301,1121523865061056663),(304,1058464120469282930),(307,123616834470152191827386402),(308,1080977167783157775),(312,10201382945),(313,2039926),(314,544983389036609567),(315,134155586912370),(318,4501397411138478800910),(320,8338802095519723085927),(322,37480390175749196260900892),(330,1787984033285242952),(331,4501523500381428228122),(333,5906235424),(335,1837523629186318408),(336,6174736416),(338,100067639189650),(339,139104933027954),(350,1135020364050128967),(351,14161174642),(353,14362001441),(354,15089702383366206349318),(355,463919145969926223),(356,5111761489372904341708802294669344),(363,1121514519011115122),(365,138552290533454),(366,1837537374155546696),(368,75264635255014367493210306),(369,124259243802738),(371,6789226075724801294471),(373,8188272727),(378,1837523629521862681),(379,563017031416119388),(388,1837523629521952844),(391,128655746318400),(395,131950657454192),(397,1695790),(403,123616354661143794283773986),(407,544992185599778838),(408,8670960625323196563570),(410,292766965087731744),(416,50582903848991),(417,549472143847866394),(418,481918149437243418),(419,549471593488007194),(426,66526292607008),(434,48383880593439),(435,105561304514607),(445,118761685827698),(448,1121515066753458290),(449,292766964349403167),(450,132504036917312),(451,4612167936026263920666),(453,463901001410535466),(459,120956816351346),(478,824250001341431923),(480,139104932765884),(483,6752292039786029506675),(484,75263971167721363864731762),(488,531472590087725078),(493,1139547610090455154),(497,118761685311602),(498,113263121064070),(500,134155586953330),(506,1139547610761625714),(513,1139547610090717298),(514,1139547610493157490),(516,128107534303346),(520,1486246156249423882),(534,1135020364049801231),(536,8389574715),(544,1117024656768319544),(546,13556752467),(549,43985767317518),(550,43985767284750),(551,43435675926542),(555,828762948495548531),(562,124257096065138),(567,1053963273379627122),(571,120960709116018),(574,13087719538),(575,9335174029557523357810),(579,128657626120331),(580,76473745654662473360932978),(583,66526628208672),(595,118761685434482),(603,132504976441422),(609,16912441446),(610,118211325911187),(611,396364601467912214),(613,531473140380385302),(627,1103450636370542652),(631,8855405529915917942896),(633,7600878275628829687840),(731,15704498299),(740,4353823459647710224415),(755,869298093518168209),(801,508942496047685664),(826,128655746359360),(843,963883582840430656),(878,136353803870266),(883,562985691509096480),(889,972895731106562248),(896,211692274780987406),(897,544997684231667760),(912,355820107844632593),(915,80273610948710),(935,1116972981198831736),(936,1053922586415644778),(938,1917155),(939,1859759),(958,136353267245134),(966,1121528812863414441),(969,136352327721024),(984,62127709175822),(1015,80273610948666),(1016,12416606359),(1017,864771402066083904),(1018,396364600662482975),(1020,927821796849270862),(1026,1121514516997619865),(1028,11678310537),(1042,292760367212609550),(1053,14362787959),(1088,545000433883217976),(1094,562985691509030944),(1154,3837386685927263756335),(1156,131955220422686),(1173,129207381934287),(1179,120960373383315),(1189,136353804632183),(1190,16644489335),(1192,1058464124026142854),(1194,62128581632032),(1196,819734300173066256),(1202,121503618818080),(1217,1134987379708313724),(1222,1080963973643624487),(1226,1802435),(1233,1117010367546597430),(1242,16913350779),(1247,14430003350),(1249,1121514518809747640),(1264,85768752603197),(1268,7933045820878902190230),(1281,10469818395),(1299,1135035757279698987),(1316,68724845707293),(1324,12886147105),(1332,10470162465),(1338,1597594),(1348,118211594215559),(1352,118211594494102),(1355,14094540954),(1369,136355213410382),(1370,36574359866792833389576223),(1386,9335174029561348661427),(1405,131949382230128),(1409,4353895519991131004953),(1411,62128313196576),(1412,62129655578703),(1460,129207381934285),(1495,9335151511563212128460),(1506,1974318),(1552,1139540462862344349),(1558,1139539913106366621),(1583,12886081569),(1588,927847080649941007),(1589,113259361722383),(1593,396364601467789343),(1595,113260167282715),(1604,98967590600762),(1623,1974499),(1633,788210208870621214),(1636,129207381500043),(1644,16912441374),(1671,119311374590104),(1672,1425454),(1676,10470252679),(1696,15704481894),(1714,139103052218396),(1718,968374535332282392),(1728,927841584031326247),(1729,549472143847800858),(1733,15704481907),(1740,98967590600806),(1743,1116992771199459367),(1779,698125016478736434),(1788,4612194960923368480800),(1832,9187564034427402395801),(1845,16643973150),(1859,4464575984433388511263),(1866,136355146326136),(1867,15704481822),(1876,128655075270710),(1882,113253590360079),(1884,128650847346794),(1904,10470228001),(1917,1139547609419407541),(1930,138552827412599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400012 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6342478445058d 0x2cc475405981f6 0x218c4da82db0096 0x960018031004a) (w 0x3aa2025c1f10005 0x13c2f58d411d0e 0xc02580490192 0x2acc74a404b804a)) (q (w 0x3aa41488ab480df 0x32402785eb02aa 0x12c024806f0da6 0xcc2025c0250006) (w 0x2c1c4aa84dd0a3a 0x24e05080ac80df 0x2172050c06f11d1 0x6407680e100de))) (q (q (w 0x2840d982fb02c2 0x1184109401982c2 0x1fd424d807307a2 0x23a442383d50b92) (w 0xc36988cf11b6 0x1ce223804b004a 0x19e271832f00cd 0x64027807100e6)) (q (w 0x12c02480250006 0x24c3c840198b5a 0x3b407884a71522 0x17c417d885101c2) (w 0x12e0b0823d0366 0x21440fe807101c1 0x13c2f880491072 0xc00c8ab30096)))) (q (q (q (w 0x1ea00cc049004a 0x3aa4091829105f6 0x12e3aa8e9502aa 0x137405684150195) (w 0x3c402787a3094e 0xbec07080ed01f2 0x218c478889b1092 0xc012804b0032)) (q (w 0x1d5c68840038092 0xf9475a81c10033 0x5ac54884db01ca 0x103402c4025847a) (w 0x94021404b889e 0x1a9443080d9019e 0xc01f803110a2 0x10b405540258092))) (q (q (w 0x214442c88610096 0x94018804f057a 0xc352803f0b6e 0x107c03640258092) (w 0x38c3e0874f0a5a 0x5ac1188053020e 0x33409e823d0302 0x1a6c02486a50286)) (q (w 0x24201fc003004a 0x223415781e9043a 0x1a6c09d8d830686 0xb5440788cf06a2) (w 0xdc28e84e68097 0x1d543a7821f1256 0x22ac000801f012e 0xd4434d80d90096))))) (q (q (q (q (w 0x264021401f847a 0x25c0e0877d0eaa 0x1a9411e80d901f6 0x33434d8235003e) (w 0x124012869b007e 0x1a9c053401f8006 0x218436e82351102 0x1a9c2f58440804b)) (q (w 0x253400182350276 0x1240918755024a 0x20cc0928025003e 0x9600f894d0006) (w 0x7c012894d0861 0x1bc02740038006 0x17ac43a81b104ea 0x21e4433804910d2))) (q (q (w 0x13a00fc5f10006 0x7c187402582ca 0x332001c0030f26 0xde001801f802e) (w 0x21c201fc1890005 0x1132021c869065e 0x17ac0d8804302f2 0x21a434b801f0cea)) (q (w 0x5c161803f10f2 0x17c433a40038006 0xe01f8003006e 0x61200fc11510a1) (w 0x216201bc003007a 0x322201fc03d00ba 0x172021c78d0702 0x31a024c003007a)))) (q (q (q (w 0xf4c14a404b820a 0x1ec4208872d089a 0x1b601e809a80b3 0x27201fc03f0005) (w 0x22fc40087b91406 0x1c4330836680e3 0x344401e851d0a66 0x78a039c0030bde)) (q (w 0x1ee1a489e10782 0x1c9c18f810705cd 0x2d4011823f1b32 0x280c1a240918242) (w 0x1ec39087710122 0x17ac75c820b0cc2 0x1dc203dc5ef1a22 0x36642f080b10e42))) (q (q (w 0x13e42d0878d1df6 0x198475c820b00f6 0x8d42f785eb1a22 0xfc01e84c500e6) (w 0xc01e806b0006 0x122c27a86f280e7 0x1c429387b880f7 0x24e27c821a8123)) (q (w 0xf1c1de88090179 0x47c0118727020e 0x94404f80750332 0x24439088250ee2) (w 0x198475c88dd0416 0x24c03d85eb098a 0x17bc11a8d11011e 0x1cc01f8003007a)))))) (q (q (q (q (q (w 0x22fc05488dc80e7 0xf4039806a80eb 0x14cc03840738006 0x44c17a40718a3a) (w 0x1ee450183450536 0x42c011842313c2 0x1ee0388801117e 0x99a010c13d0041)) (q (w 0x9c14f8285052e 0x1284010844b084a 0x255403d83eb160e 0x8fc402879900e2) (w 0xf433686a5038e 0x2bec2308801117e 0x7cc39385f31d72 0xc0409d40218cc2))) (q (q (w 0xb7402f82670f32 0x8e01183eb09f2 0x244094896512aa 0x22fc01088dd06a2) (w 0x7cc3938afb1002 0x93a010c4c50cc2 0x5d4032804d03b2 0x9e0a580690a2e)) (q (w 0x692026c31f08ad 0x2fc24580e9004e 0x7b40078487100a 0x2bec0e38965047e) (w 0x19840f987270be6 0x1474011400f809a 0x29244aa81290f72 0x1dc400788dd06a2)))) (q (q (q (w 0x1c9c010807f0106 0x131401f800303e6 0x11843308801117e 0x3442007c07315f6) (w 0x2bec400800f0172 0xfc001866d0cc2 0xc01e823500e6 0xdc001803d00d6)) (q (w 0x3c0248888801f 0x863ab8402801f 0x147426e83e30035 0x8e11e834106ca) (w 0x12c013c5f30eaa 0x216400f8667009e 0x118401340378bde 0x9e02585ef11ae))) (q (q (w 0x1d5417187f11385 0x2a5c29c811f0be6 0x8416b851502d6 0x11843de4021847a) (w 0xa040a5819d0046 0x8e3aa82e30522 0xf8c083868913d1 0x17cc3aa83e90046)) (q (w 0x8f402580270042 0xdc00185ef007a 0x11fc0874023801e 0x39c221843b1a1e) (w 0x1afc3aa81c3175e 0xa9c0e385f312ca 0xa446f340278bde 0xa6a01fc2430a2a))))) (q (q (q (q (w 0x12604682c50612 0xc2413382af0685 0x148c02483650276 0x3c541a889550252) (w 0x1fc0418771004e 0x118445f880104fa 0x8c02781950cce 0x3c2f7803d006e)) (q (w 0xc01e82350006 0x26544b288908047 0x96a011c5ef0046 0x102454b81070392) (w 0x1bca013c23d02d6 0x13742e28043015e 0xde01e82a105ee 0x41c544868905dd))) (q (q (w 0xdc28e801b07c6 0xfa4201862b10c6 0x118c3b285eb0eaa 0x12c093803510ba) (w 0xf442c8025047a 0x444170401b811e 0xdea01ac23d054e 0x41c0e48119079e)) (q (w 0x146c0b58a97081a 0xd445134037847a 0x90c1488343068e 0xf401a85eb0eaa) (w 0x53423b4043847a 0x78426d8531079e 0x52c18b84ef0093 0xdc09e804300ae)))) (q (q (q (w 0x8f402582d7024e 0x1012021c01b011e 0xdcc2d080e7063e 0x1d5423782390912) (w 0xa9c2f580710d86 0x32bc2738276809b 0x1d202bc3510a3a 0x8140f48343064e)) (q (w 0x4f46c1813b0706 0x200445f80570a2a 0x199c047827d08ba 0x3dc263405786a2) (w 0x2ec03a82c507ae 0x2354105882504ae 0x117440088bf0bd6 0x199c047827d08be))) (q (q (w 0x81412b832680bf 0x360c094813b00ea 0x15c242805f0686 0x6540268f1506a2) (w 0x22fc400846108ba 0x23c01e866704fa 0x8d4021804f0036 0x8bc4c1401b807a)) (q (w 0x49c18b85eb0ea2 0x544278a7502c2 0x6c00583b70022 0xf40118d11011e) (w 0xb8a005c00f0006 0x21fc0258027195e 0x360c10584b68023 0x4409e8851007a))))))) (q (q (q (q (q (q (w 0xd468888ad06a2 0x46428887f0bde 0x14743fc82610345 0x31dc0b58053020e) (w 0x1d5c1714015827a 0xd0c32182911a22 0x22b41a888a7002a 0x12c008803510a2)) (q (w 0x9443f8003007a 0xf4007800b1146 0x3411a400b8006 0x2c0368002801b) (w 0x460d98130801f 0xcfc1234015807a 0x16dc142401b81ae 0x17c424e83ed0852))) (q (q (w 0x31cc26580a506aa 0x3e4015894b029e 0x8e4308855009e 0x121428e893702a9) (w 0x31cc05285f1018a 0xa2011c02301f2 0x14cc61040258d42 0xa6015809a804f)) (q (w 0x10e12c82550359 0x363aa802b0019 0x14e2f9804d804a 0x42021c0430715) (w 0x4601580410052 0x16fc05680270f45 0x8f408f847716d2 0xa468c89508053)))) (q (q (q (w 0x48c11e84a71522 0x26fc078802b01a6 0x1a7c07c804f01da 0xa602680110d36) (w 0x15e4c6806f1b01 0xcfc451889f0085 0x23c045808704d2 0x15c021c01b048e)) (q (w 0x11f42f8869f0da6 0x19c6c040578d3e 0x17c436980431b3e 0xf46888057009e) (w 0x14c026802b0052 0x17c427940298022 0xa442181b31346 0xac008869f007a))) (q (q (w 0xbac1614029809a 0x179c6cc4043802e 0x6c2f88c6a80a7 0xb0c07c883b12b2) (w 0x34440158013002e 0x61c02680110be6 0x30b402940578052 0x1ee429983710406)) (q (w 0x1fe2029c2710986 0x80c61685e70012 0x14cc1b883971992 0x17c421687910f66) (w 0x14c0e9801b011e 0x20ec0bf818300ae 0x4c00b82c301f2 0x1a7c2f98d110056))))) (q (q (q (q (w 0x2602680290022 0x3600485eb0019 0x2400685eb0049 0xafc06a80d08013) (w 0x21409182a5009e 0x1d544da8d8b02aa 0xf4430802b0be6 0x162006c0090022)) (q (w 0x1ec4250842500a2 0x3ad44aa8b070e02 0x16b42f88851003e 0x34440e9885d10aa) (w 0x21640158833001a 0x30428a400d8012 0xa9402782bf01aa 0x362c0aa80850246))) (q (q (w 0x240068755136a 0x36008803d0056 0x17c400dc32f10a1 0x3e401e886110b2) (w 0xac41980170586 0x7e0088009001a 0x18c29983970549 0xec00f89b502aa)) (q (w 0x24015800d0336 0x7e2f5800d8022 0xf436e81d10045 0x446c58123009e) (w 0x24419801f0eaa 0x218442c801b0056 0x48c02780f9007a 0x7c3aa80111b16)))) (q (q (q (w 0x6e01580091066 0x6c0cd802f0059 0x3400f89b51b16 0x2601580090022) (w 0x24030400d8f96 0x1bc03e40118cca 0x2448487e10faa 0x7e74b81c48037)) (q (w 0x1f92011c0250469 0x17c400487d30036 0x11c0ff82730022 0x100a008c00903b6) (w 0x10200dc3db0442 0x17ac0088025807a 0x2474b80408023 0x77468840118022))) (q (q (w 0xb66618d108053 0x3442017c0951a21 0x9040a9403b8326 0x11e0fb8d108083) (w 0x3442026c12b1a21 0x5c16140218042 0x29a4482804c802f 0x2c242e280271dc2)) (q (w 0x5c0bd85f10faa 0x1f743f287e10b1a 0x10a013c0110012 0x243f2802719b2) (w 0x19ac13985eb0022 0x1f340118011002e 0x4400b866b0012 0x24015800c8013)))))) (q (q (q (q (q (w 0xcc41a78d648013 0x138c00b87d7014e 0x1f84030815d09ba 0x1f943e987cd03fe) (w 0xc07587cf0fba 0x6442f582d50012 0x36004800303fe 0x32008c00906cd)) (q (w 0x1f9a006c1ff04e6 0x1f32011c7e11bf2 0x374004884b001e 0x2b5400d40278012) (w 0x92c1fa401b87b6 0x7a015c6430692 0x360048003001a 0x1f3c3f0802b0fa9))) (q (q (w 0x36012800c803f 0x1f843e78e6b01dd 0xd9a012c0090006 0x24006894d1d52) (w 0xc6a015c5f10636 0x17b40158031004a 0x1d5404d801a804b 0x344248025007a)) (q (w 0x20cc41a85f11bf2 0x3442180090026 0x21c200dc5ed0636 0x9401e800900ba) (w 0xc613980248057 0x3ba021c04510e1 0xf442e88590cc2 0x72022c31b004a)))) (q (q (q (w 0x22fc19a834b069a 0x198412e820b1002 0x340188afb1d72 0xac022831b0be2) (w 0xb240b08280803b 0x423287ef0e4e 0x6c03b831b0012 0x742f88755004a)) (q (w 0x1e400b40018062 0x9401e8009002f 0x1f2a000c5ed0002 0x340048835001e) (w 0x54001401b8002 0x7600680090f96 0x24438869f00b9 0x5a2012c001004e))) (q (q (w 0x1f843ea846104ba 0x405580250016 0x49a012c01b0012 0x9e13e804f047a) (w 0x6c46348003007a 0x2443a87cf10d2 0xae01280010156 0x1f5423087030fc9)) (q (w 0xc63ee87e10002 0x974018801f0045 0x2c3e6801f8fc2 0x2ac012801d0056) (w 0x10a011c0010012 0x1f72012c0230012 0x94005805b0cc2 0x8c00d80090002))))) (q (q (q (q (w 0x199c01a804e8037 0x219c01e8001046a 0x37a012c00910e2 0x2400080230016) (w 0xbba015c01b003a 0x1fcc11680290792 0xc11e80210296 0x24005804b10ce)) (q (w 0xac333804f0002 0x21c43aa80250102 0x24001800b0362 0x6c00e80010046) (w 0x9673582348043 0xa601080231d2e 0xa9c00c83e90065 0x8f43aa803e8033))) (q (q (w 0x255428e803306a2 0xa411a80190fce 0x1f3c3ea87e11d2e 0x8c00480210f9a) (w 0x9a00cc01b0002 0x21d443481b118d2 0x24001800b007a 0x6400d801d0002)) (q (w 0x1f3400f87ce803b 0x2400d8019003a 0xc01240198002 0x85c02a401b8012) (w 0xec023802f0156 0x58c0038005005a 0x3400980ff0072 0x2424051812f02f6)))) (q (q (q (w 0x4c52c815918be 0x43e78019001a 0x1600480030fca 0x24002803d002d) (w 0x17ac74b40058032 0x2400180050036 0x1e5e280048007 0x24005800f0029)) (q (w 0xbba007c001001a 0x4e27e8e510082 0xf40d540158642 0x13c08180128033) (w 0x21c419080190cce 0x240078869106a 0x1c0008005001a 0x9cc00140138006))) (q (q (w 0x1fcc11680488033 0xe1200dc23d0296 0x4f400d87af070e 0xb5c434884b006e) (w 0x21ec00688350096 0xf40088661006a 0x3c004800510e2 0x460018001000e)) (q (w 0x4402786671605 0x3c434878b10e2 0x400980030012 0x1dfc6b68014801f) (w 0x224129888c8023 0x1f643e286e7060a 0x6433080350fce 0x1f5400487cf0f9a)))))))) (q (q (w 0x1c00887dd0002 0xc007800d0f96 0xcc1394005800a 0x5c00780050006) (w 0xe0048003007a 0x4061800b0fa5 0x24433800d106e 0x6)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h48 h79 h93 h95 h109 h111 h112 h115 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2400012 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4005 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R u98 Z1837 98),(R (R Z2883 u55 55) u184 184)⟩,⟨⟨Z308,Z4081,Z308,Z308⟩,Z1223,(R Z2061 u112 112),(R Z3094 u188 188)⟩,⟨Z547,Z1406,Z2269,Z3357⟩,⟨Z783,(R u63 Z1562 63),Z2614,Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1082 18),Z1901,Z2958⟩,⟨⟨(R Z351 u79 79),Z4107,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1265,(R u34 Z2128 34),(R u63 Z3139 63)⟩,⟨Z595,Z1430,(R u48 Z2342 48),Z3637⟩,⟨Z820,(R Z1653 u95 95),Z2690,Z3938⟩⟩,⟨⟨⟨Z176,Z4045,Z176,Z176⟩,Z1129,(R u98 Z1949 98),Z2995⟩,⟨⟨Z404,(R Z4142 u115 115),Z404,Z404⟩,(R u82 Z1319 82),Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨Z620,(R Z1469 u157 157),(R u63 Z2399 63),Z3799⟩,⟨(R u82 Z906 82),(R u98 Z1732 98),(R u119 Z2738 119),Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4063 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1196,(R u48 Z2019 48),(R u63 Z3029 63)⟩,⟨⟨Z486,Z4159,Z486,Z486⟩,Z1370,(R u48 Z2228 48),(R u63 Z3265 63)⟩,⟨Z707,Z1514,Z2512,Z3900⟩,⟨(R Z969 u115 115),Z1781,Z2794,(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u98 Z1841 98),(R u119 Z2892 119)⟩,⟨⟨Z315,(R Z4092 u115 115),Z315,Z315⟩,Z1227,(R Z2089 u45 45),Z3113⟩,⟨(R Z559 u79 79),Z1413,(R u109 Z2307 109),Z3493⟩,⟨(R u48 Z787 48),(R u63 Z1569 63),(R (R Z2620 u55 55) u179 179),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z378 u136 136),Z4111,(R Z378 u136 136),(R Z378 u136 136)⟩,(R Z1286 u93 93),(R u34 Z2135 34),Z3185⟩,⟨Z601,Z1437,(R Z2354 u45 45),Z3644⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1657 u95 95) u128 128),(R Z2696 u115 115),Z3943⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4049,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u55 55) u151 151),(R (R Z1979 u55 55) u167 167),Z3004⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1328 82),(R Z2193 u171 171),(R Z3229 u128 128)⟩,⟨(R u109 Z651 109),Z1500,(R u48 Z2446 48),Z3847⟩,⟨(R u82 Z912 82),(R u98 Z1739 98),Z2757,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z275,Z4067,Z275,Z275⟩,Z1202,(R u48 Z2026 48),(R u63 Z3036 63)⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2235 48),(R u63 Z3269 63)⟩,⟨Z715,Z1538,(R u34 (R u18 Z2551 18) 34),Z3905⟩,⟨(R u18 Z981 18),(R Z1798 u115 115),Z2804,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4014,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1059,(R Z1877 u45 45),Z2912⟩,⟨⟨Z329,Z4096,Z329,Z329⟩,Z1235,(R u109 Z2102 109),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z564 u79 79),Z1421,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3547⟩,⟨(R u48 Z792 48),Z1606,Z2654,Z3928⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,(R u82 Z1109 82),(R u98 Z1932 98),Z2972⟩,⟨⟨Z391,Z4117,Z391,Z391⟩,(R u18 Z1293 18),(R u98 Z2152 98),(R Z3199 u190 190)⟩,⟨Z612,Z1441,(R u109 Z2364 109),Z3703⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),Z2720,Z3948⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4053 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,Z1985,Z3013⟩,⟨⟨(R u65 Z446 65),Z4150,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1334 82),Z2211,(R u63 Z3236 63)⟩,⟨(R Z694 u142 142),Z1504,(R (R u48 Z2456 48) u176 176),Z3866⟩,⟨Z924,Z1751,Z2768,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z282,(R Z4073 u115 115),Z282,Z282⟩,Z1212,Z2040,Z3075⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2242 48),(R u63 Z3273 63)⟩,⟨Z720,Z1542,(R u98 (R u82 Z2577 82) 98),(R Z3912 u115 115)⟩,⟨(R u82 Z999 82),(R u34 Z1810 34),(R u127 (R u119 Z2846 119) 127),Z3987⟩⟩⟩,⟨⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R Z1075 u93 93),Z1888,(R Z2938 u185 185)⟩,⟨⟨Z336,Z4100,Z336,Z336⟩,Z1247,Z2114,(R u63 Z3126 63)⟩,⟨(R Z588 u140 140),Z1426,(R (R u109 Z2327 109) u125 125),Z3613⟩,⟨(R u48 Z797 48),(R Z1630 u160 160),Z2665,(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,(R u82 Z1119 82),(R u98 Z1942 98),Z2990⟩,⟨⟨Z400,Z4121,Z400,Z400⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3221⟩,⟨Z616,Z1454,(R Z2381 u112 112),Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1695 65) 98),(R u119 Z2727 119),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4059 u93 93) u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1189,(R Z2006 u111 111),(R u63 Z3019 63)⟩,⟨⟨(R u65 Z452 65),(R Z4155 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1364 u155 155),(R (R Z2221 u111 111) u123 123),(R u63 Z3242 63)⟩,⟨Z701,Z1509,(R (R u48 Z2460 48) u176 176),Z3895⟩,⟨Z948,Z1768,Z2787,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z293,Z4077,Z293,Z293⟩,Z1216,Z2053,Z3087⟩,⟨Z531,Z1400,Z2257,Z3321⟩,⟨Z729,(R Z1548 u93 93),Z2596,Z3916⟩,⟨(R u82 Z1009 82),(R u98 Z1827 98),Z2859,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4006 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R u98 Z1838 98),(R (R Z2884 u55 55) u184 184)⟩,⟨⟨Z309,Z4082,Z309,Z309⟩,Z1224,(R Z2062 u112 112),(R Z3096 u188 188)⟩,⟨Z548,Z1407,(R Z2270 u112 112),Z3488⟩,⟨(R u48 Z784 48),(R u63 Z1563 63),(R (R Z2615 u55 55) u179 179),Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),Z1905,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z352 u79 79),(R Z4108 u115 115),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1277,(R u34 Z2131 34),(R Z3149 u45 45)⟩,⟨Z596,Z1432,(R u48 Z2343 48),Z3639⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1654 u95 95) u128 128),Z2691,Z3939⟩⟩,⟨⟨⟨Z184,Z4046,Z184,Z184⟩,(R (R Z1151 u55 55) u151 151),(R u98 Z1950 98),Z2997⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,(R u82 Z1322 82),Z2178,(R (R Z3226 u125 125) u128 128)⟩,⟨Z621,(R Z1470 u157 157),(R u63 Z2401 63),Z3800⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),(R Z2751 u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4064 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,(R u48 Z2020 48),(R u63 Z3030 63)⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,Z1375,(R u48 Z2229 48),(R u63 Z3266 63)⟩,⟨Z710,Z1515,Z2513,Z3901⟩,⟨Z970,Z1790,Z2795,(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1038,Z1850,Z2897⟩,⟨⟨Z317,Z4093,Z317,Z317⟩,Z1228,(R u109 Z2091 109),Z3117⟩,⟨(R Z560 u79 79),Z1414,(R u109 Z2309 109),Z3495⟩,⟨Z789,(R u63 Z1571 63),Z2647,Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),(R u34 Z1917 34),Z2965⟩,⟨⟨Z382,Z4112,Z382,Z382⟩,(R Z1287 u93 93),(R u98 Z2145 98),Z3194⟩,⟨Z604,Z1438,(R u109 Z2361 109),Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),(R Z2697 u115 115),Z3944⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4050 u93 93),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u119 Z1162 119),(R (R Z1982 u55 55) u167 167),Z3007⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),(R Z2195 u171 171),(R u63 Z3232 63)⟩,⟨(R u109 Z653 109),Z1501,(R u48 Z2448 48),Z3848⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),Z2761,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z276,Z4068,Z276,Z276⟩,Z1208,(R u48 Z2028 48),(R u63 Z3037 63)⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2236 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z716,Z1539,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨(R u18 Z985 18),Z1799,(R u127 (R u119 Z2834 119) 127),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u93 93),(R u109 Z1880 109),(R Z2933 u185 185)⟩,⟨⟨Z330,Z4097,Z330,Z330⟩,Z1236,(R u109 Z2103 109),(R Z3121 u123 123)⟩,⟨Z565,Z1423,(R (R u109 Z2324 109) u111 111),Z3582⟩,⟨(R u48 Z793 48),Z1617,Z2655,Z3929⟩⟩,⟨⟨⟨Z141,(R Z4034 u93 93),Z141,Z141⟩,(R u82 Z1113 82),(R u98 Z1936 98),Z2977⟩,⟨⟨Z394,(R Z4118 u115 115),Z394,Z394⟩,(R u18 Z1297 18),(R u98 Z2154 98),(R Z3200 u190 190)⟩,⟨Z613,Z1442,(R u109 Z2365 109),Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u181 181),Z3949⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4054 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1184,(R u119 Z1987 119),Z3015⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,(R (R Z2217 u111 111) u123 123),(R u63 Z3237 63)⟩,⟨(R Z695 u142 142),Z1506,(R (R u48 Z2457 48) u176 176),Z3868⟩,⟨Z935,Z1752,Z2778,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,Z1213,Z2041,Z3080⟩,⟨Z519,Z1394,Z2247,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z721,Z1545,(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨(R u82 Z1000 82),(R u34 Z1813 34),(R u127 (R u119 Z2847 119) 127),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u109 Z1892 109),Z2946⟩,⟨⟨Z342,Z4102,Z342,Z342⟩,Z1248,(R u34 Z2119 34),(R u63 Z3128 63)⟩,⟨(R Z590 u140 140),Z1427,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3632⟩,⟨Z814,(R Z1631 u160 160),Z2670,Z3935⟩⟩,⟨⟨⟨Z173,Z4039,Z173,Z173⟩,(R u82 Z1120 82),(R u98 Z1943 98),Z2991⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,(R u18 Z1305 18),(R u98 Z2161 98),Z3222⟩,⟨Z617,Z1456,(R u63 (R u48 Z2388 48) 63),Z3771⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),(R u119 Z2729 119),Z3956⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4060 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1190,Z2011,(R u63 Z3023 63)⟩,⟨⟨Z455,(R Z4156 u115 115),Z455,Z455⟩,(R Z1366 u155 155),(R (R Z2222 u111 111) u123 123),(R u63 Z3243 63)⟩,⟨Z702,Z1510,(R (R u48 Z2461 48) u176 176),Z3896⟩,⟨Z951,Z1769,Z2788,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4078,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1217,Z2056,Z3091⟩,⟨Z541,Z1401,Z2258,Z3325⟩,⟨Z777,(R Z1551 u93 93),Z2603,Z3917⟩,⟨(R u82 Z1010 82),(R u98 Z1828 98),Z2871,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,(R u98 Z1839 98),(R u119 Z2886 119)⟩,⟨⟨Z310,Z4090,Z310,Z310⟩,Z1225,Z2064,Z3111⟩,⟨Z554,Z1411,(R Z2271 u112 112),Z3489⟩,⟨Z785,(R u63 Z1566 63),(R (R Z2616 u55 55) u179 179),Z3922⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1088 18),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R Z1282 u93 93),(R u34 Z2132 34),Z3177⟩,⟨Z598,Z1433,(R u48 Z2344 48),Z3641⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1655 u95 95) u128 128),Z2693,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,(R (R Z1153 u55 55) u151 151),Z1955,Z2998⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,(R u82 Z1323 82),(R Z2191 u171 171),(R (R Z3227 u125 125) u128 128)⟩,⟨Z630,(R Z1471 u157 157),(R u63 Z2402 63),Z3813⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),Z2753,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1199,Z2021,(R u63 Z3031 63)⟩,⟨⟨Z498,Z4161,Z498,Z498⟩,Z1381,(R u48 Z2230 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z713,Z1516,(R Z2537 u115 115),(R Z3902 u93 93)⟩,⟨(R u18 Z972 18),(R Z1795 u115 115),Z2801,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,Z1852,Z2901⟩,⟨⟨Z318,Z4094,Z318,Z318⟩,Z1230,Z2093,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z561 u79 79),Z1415,(R u109 Z2311 109),Z3496⟩,⟨(R u48 Z790 48),(R u63 Z1572 63),Z2652,Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1107 82),(R u34 Z1918 34),Z2966⟩,⟨⟨Z387,Z4113,Z387,Z387⟩,Z1288,(R u98 Z2148 98),Z3197⟩,⟨Z605,Z1439,(R u109 Z2362 109),Z3665⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),Z2700,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4051 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u119 Z1174 119),(R (R Z1983 u55 55) u167 167),Z3010⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1331 82),(R Z2196 u171 171),(R u63 Z3233 63)⟩,⟨(R (R Z665 u79 79) u93 93),Z1502,(R u48 Z2450 48),Z3849⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R Z1745 u66 66) 98),Z2762,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨Z277,Z4071,Z277,Z277⟩,Z1210,(R u48 Z2029 48),Z3071⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R Z1391 u123 123),(R u48 Z2240 48),(R u63 Z3271 63)⟩,⟨Z718,Z1540,(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨(R u82 Z997 82),(R u34 Z1800 34),(R u127 (R u119 Z2840 119) 127),(R Z3985 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1071 u93 93),(R u109 Z1886 109),(R Z2934 u185 185)⟩,⟨⟨Z332,Z4098,Z332,Z332⟩,Z1239,Z2106,(R (R Z3122 u123 123) u128 128)⟩,⟨Z585,Z1424,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3585⟩,⟨(R u48 Z795 48),(R Z1628 u160 160),Z2656,Z3932⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4035,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1114 82),(R u98 Z1937 98),Z2978⟩,⟨⟨Z395,Z4119,Z395,Z395⟩,(R u18 Z1299 18),(R u98 Z2157 98),(R Z3201 u190 190)⟩,⟨Z614,Z1444,Z2374,Z3729⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u181 181),Z3950⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4057 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1186,(R u119 Z1990 119),Z3016⟩,⟨⟨(R u65 Z449 65),(R Z4153 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R Z2218 u111 111),(R u63 Z3239 63)⟩,⟨Z698,Z1507,(R (R u48 Z2458 48) u176 176),Z3869⟩,⟨Z936,Z1763,Z2781,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z288,Z4075,Z288,Z288⟩,Z1214,Z2044,Z3081⟩,⟨Z522,Z1395,Z2252,Z3317⟩,⟨Z722,Z1546,(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨(R u82 Z1007 82),(R u34 Z1814 34),(R u127 (R u119 Z2852 119) 127),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4021,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),(R u109 Z1893 109),Z2947⟩,⟨⟨(R Z348 u79 79),Z4103,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1254,(R u34 Z2122 34),(R u63 Z3135 63)⟩,⟨Z593,Z1428,Z2329,Z3633⟩,⟨Z815,Z1646,Z2671,Z3936⟩⟩,⟨⟨⟨Z174,Z4043,Z174,Z174⟩,(R u82 Z1121 82),(R u98 Z1944 98),Z2992⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,(R u18 Z1306 18),(R u98 Z2163 98),Z3223⟩,⟨Z618,Z1457,(R u63 (R u48 Z2390 48) 63),Z3774⟩,⟨(R u82 Z902 82),(R u98 Z1730 98),(R u119 Z2730 119),Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4061 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1191,(R u48 Z2013 48),(R u63 Z3024 63)⟩,⟨⟨Z459,(R Z4157 u115 115),Z459,Z459⟩,(R Z1367 u155 155),Z2223,(R u63 Z3246 63)⟩,⟨Z703,Z1512,Z2488,(R Z3897 u79 79)⟩,⟨Z960,Z1777,Z2789,(R (R Z3975 u79 79) u115 115)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4079,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1218,(R Z2058 u112 112),(R Z3092 u188 188)⟩,⟨Z542,Z1403,Z2259,Z3327⟩,⟨Z780,(R u63 Z1557 63),Z2604,Z3918⟩,⟨(R u82 Z1011 82),(R u98 Z1829 98),(R (R Z2880 u55 55) u184 184),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u98 Z1840 98),(R u119 Z2889 119)⟩,⟨⟨Z314,(R Z4091 u115 115),Z314,Z314⟩,Z1226,Z2067,Z3112⟩,⟨Z558,Z1412,(R Z2275 u112 112),Z3491⟩,⟨(R u48 Z786 48),(R u63 Z1568 63),(R (R Z2619 u55 55) u179 179),Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u115 115),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z377 u136 136),Z4110,(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1283 u93 93),(R u34 Z2134 34),Z3184⟩,⟨Z599,Z1436,(R u48 Z2345 48),Z3642⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z1656 u95 95) u128 128),(R Z2695 u115 115),Z3942⟩⟩,⟨⟨⟨Z187,Z4048,Z187,Z187⟩,(R (R Z1154 u55 55) u151 151),Z1958,Z3003⟩,⟨⟨(R u1 Z426 1),Z4145,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),(R Z2192 u171 171),(R Z3228 u125 125)⟩,⟨Z632,(R Z1473 u157 157),(R u48 Z2440 48),Z3823⟩,⟨(R u82 Z910 82),(R u98 Z1737 98),Z2755,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z244,Z4066,Z244,Z244⟩,Z1200,(R u48 Z2025 48),(R u63 Z3035 63)⟩,⟨⟨(R Z507 u66 66),Z4162,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1388 u95 95),Z2233,(R u63 Z3268 63)⟩,⟨Z714,Z1525,(R Z2538 u115 115),Z3903⟩,⟨(R u18 Z974 18),(R Z1796 u115 115),Z2802,(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R Z1874 u45 45),(R Z2911 u128 128)⟩,⟨⟨Z320,Z4095,Z320,Z320⟩,Z1231,(R u109 Z2096 109),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z563 u79 79),Z1418,(R u109 Z2320 109),Z3498⟩,⟨Z791,(R u63 Z1573 63),Z2653,Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1108 82),(R u34 Z1922 34),Z2971⟩,⟨⟨Z389,Z4116,Z389,Z389⟩,(R u18 Z1290 18),(R u98 Z2151 98),(R Z3198 u190 190)⟩,⟨Z607,Z1440,(R u109 Z2363 109),Z3697⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),Z2717,Z3946⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4052 u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),(R (R Z1984 u55 55) u167 167),Z3012⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),Z2200,(R u63 Z3235 63)⟩,⟨Z671,Z1503,(R u48 Z2453 48),Z3854⟩,⟨Z917,Z1746,Z2767,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z281,Z4072,Z281,Z281⟩,Z1211,(R u48 Z2031 48),Z3073⟩,⟨⟨Z513,Z4166,Z513,Z513⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2241 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z719,Z1541,(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨(R u82 Z998 82),(R u34 Z1802 34),(R u127 (R u119 Z2841 119) 127),(R Z3986 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4018 u93 93),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1074 u93 93),(R u109 Z1887 109),(R Z2935 u185 185)⟩,⟨⟨Z333,Z4099,Z333,Z333⟩,Z1242,(R u109 Z2109 109),(R u63 Z3125 63)⟩,⟨(R Z587 u140 140),Z1425,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3602⟩,⟨(R u48 Z796 48),(R Z1629 u160 160),Z2664,Z3933⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4037,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1115 82),(R u98 Z1938 98),Z2989⟩,⟨⟨Z399,Z4120,Z399,Z399⟩,(R u18 Z1302 18),(R u98 Z2158 98),Z3220⟩,⟨Z615,Z1446,Z2375,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u55 55) u181 181),Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4058 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1187,(R u119 Z1996 119),Z3017⟩,⟨⟨(R u65 Z450 65),(R Z4154 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1363 u155 155),(R (R Z2219 u111 111) u123 123),(R u63 Z3240 63)⟩,⟨Z700,Z1508,(R (R u48 Z2459 48) u176 176),Z3872⟩,⟨Z941,Z1764,Z2782,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z289,Z4076,Z289,Z289⟩,Z1215,Z2047,Z3086⟩,⟨Z530,Z1398,Z2253,Z3318⟩,⟨Z723,(R Z1547 u93 93),(R u98 (R u82 Z2587 82) 98),Z3915⟩,⟨(R u82 Z1008 82),(R u98 Z1826 98),(R u119 (R Z2855 u115 115) 119),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4022,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),(R u109 Z1898 109),Z2948⟩,⟨⟨(R Z350 u79 79),Z4106,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1264,(R u34 Z2125 34),(R u63 Z3137 63)⟩,⟨Z594,Z1429,(R u48 Z2341 48),Z3635⟩,⟨Z817,Z1649,Z2673,Z3937⟩⟩,⟨⟨⟨Z175,(R Z4044 u115 115),Z175,Z175⟩,Z1126,(R u98 Z1948 98),Z2994⟩,⟨⟨Z403,(R Z4141 u115 115),Z403,Z403⟩,(R u82 Z1316 82),Z2166,(R (R Z3224 u125 125) u128 128)⟩,⟨Z619,Z1465,(R u63 (R u48 Z2392 48) 63),Z3794⟩,⟨(R u82 Z903 82),(R u98 Z1731 98),Z2732,Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4062 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,(R u48 Z2016 48),(R u63 Z3025 63)⟩,⟨⟨Z463,Z4158,Z463,Z463⟩,Z1369,(R u48 Z2224 48),(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z705,Z1513,Z2499,Z3899⟩,⟨(R Z966 u115 115),Z1779,Z2793,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z300,Z4080,Z300,Z300⟩,Z1222,(R Z2059 u112 112),(R Z3093 u188 188)⟩,⟨Z546,Z1404,Z2265,Z3328⟩,⟨(R u48 Z781 48),(R u63 Z1560 63),Z2609,(R Z3919 u79 79)⟩,⟨(R u82 Z1012 82),(R u98 Z1836 98),(R (R Z2881 u55 55) u184 184),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
