import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (lf 155655) (lf 96218677297294) (lf 139103053717661) (lf 85771570872336)) (node (lf 43433863667727) (lf 66524816023607) (lf 132506990739632) (lf 16241279011)) (node (lf 101715631349897) (lf 581699) (lf 3449251) (lf 737358)) (node (lf 88521156264080) (lf 12396716463577138528272) (lf 3195205) (lf 88521156264080))) (node (node (lf 4764917767) (lf 12953460881) (lf 15638225095) (lf 138548129792016)) (node (lf 1543675923) (lf 136352328261784) (lf 68727597867093) (lf 102266795671606)) (node (lf 50029859659787) (lf 1646787) (lf 3359007) (lf 16912449637)) (node (lf 12282355879) (lf 14832804051) (lf 3178841) (lf 12282355879))) (node (node (lf 1006739467) (lf 133053390676114) (lf 1925227) (lf 100066027552796)) (node (lf 86321931657363) (lf 1548349) (lf 8121131097) (lf 12482986042)) (node (lf 121508719763613) (lf 15638012041) (lf 3309867) (lf 121508719763613)) (node (lf 12550758539) (lf 1630359) (lf 3178857) (lf 12550758539))) (node (node (lf 13758472331) (lf 3691405335) (lf 132507057873101) (lf 12885426206)) (node (lf 12282175639) (lf 12953559197) (lf 1711436585126035516) (lf 138551351017536)) (node (lf 35736342749209) (lf 15906480331) (lf 3359035) (lf 35736342749209)) (node (lf 1941693) (lf 1117012018828214424) (lf 3309941) (lf 1941693)))) (node (node (node (lf 1204359) (lf 62126769446959) (lf 138553297895580) (lf 100065222246416)) (node (lf 95667109314694) (lf 66524816023605) (lf 7718330451) (lf 102266258800686)) (node (lf 7969822186296669536392) (lf 1630403) (lf 3383707) (lf 16241279054)) (node (lf 319523) (lf 12470512450370236071954) (lf 3342663) (lf 319523))) (node (node (lf 13355786375) (lf 1080969475564880016) (lf 15571108038) (lf 102264782405656)) (node (lf 5570256915) (lf 1414163272303001642) (lf 136905641320661) (lf 12214452278)) (node (lf 102814874558611) (lf 1745097) (lf 3490079) (lf 138554169589866)) (node (lf 3288670247) (lf 16443449557) (lf 3473755) (lf 3288670247))) (node (node (lf 11476770955) (lf 7852171315) (lf 1630361895557480490) (lf 10469621788)) (node (lf 1237015) (lf 68723570860085) (lf 136905641238745) (lf 133053390143546)) (node (lf 8117414157133615939724) (lf 50033081278475) (lf 3457327) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 5973385241) (lf 3391851) (lf 129205167055019))) (node (node (lf 13758603405) (lf 101717107957911) (lf 139104396091597) (lf 737310)) (node (lf 1253401) (lf 1135012671898730652) (lf 139104597410012) (lf 1597530)) (node (lf 35736342732825) (lf 1062970472097464460) (lf 3522875) (lf 35736342732825)) (node (lf 26941189349391) (lf 1558295504352788506) (lf 3309943) (lf 26941189349391)))) (node (node (node (lf 1597587) (lf 11216124826914795094032) (lf 1859683) (lf 13087408144)) (node (lf 97317584773257) (lf 94300641405253634983526424) (lf 134706483585203) (lf 11677581358)) (node (lf 17044376608787) (lf 598083) (lf 3326229) (lf 15704342618)) (node (lf 434217) (lf 1744981) (lf 3408207) (lf 434217))) (node (node (lf 11208417415) (lf 92487031301390908245950482) (lf 1908841) (lf 128653061865496)) (node (lf 12013707411) (lf 103916399648939) (lf 136355885498580) (lf 131953610063926)) (node (lf 102265051635850) (lf 1468213065706651654) (lf 3227941) (lf 136355683172466)) (node (lf 1400875) (lf 16443416725) (lf 3375457) (lf 1400875))) (node (node (lf 13624270987) (lf 7852236853) (lf 129758144315562) (lf 131951865233436)) (node (lf 30238247673863) (lf 68723839311901) (lf 136905574121688) (lf 13087801408)) (node (lf 1288047087694594070) (lf 129206375243915) (lf 3326257) (lf 1288047087694594070)) (node (lf 1450155) (lf 12691900403601361141784) (lf 3244397) (lf 1450155))) (node (node (lf 43432789811215) (lf 101167352135830) (lf 1135039063399416012) (lf 16241279006)) (node (lf 84628054252200188107210772) (lf 1441187618913452064) (lf 3162371) (lf 16107044931)) (node (lf 35736342700049) (lf 647241) (lf 3375425) (lf 35736342700049)) (node (lf 1360113478899417102) (lf 8389369947) (lf 3219847) (lf 1360113478899417102)))) (node (node (node (lf 4764803079) (lf 16174686383) (lf 827491) (lf 128652524994576)) (node (lf 792721505079378060) (lf 136902151184537) (lf 134156727763122) (lf 131953073193006)) (node (lf 50029725442067) (lf 696397) (lf 3375389) (lf 16912449626)) (node (lf 1368103) (lf 7852466261) (lf 3211601) (lf 1368103))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 16175145161) (lf 138548666662936)) (node (lf 14161240211) (lf 103366643826858) (lf 991287) (lf 105565599039546)) (node (lf 85837127663781805736280076) (lf 14564270279) (lf 3162407) (lf 85837127663781805736280076)) (node (lf 10994736881380117200906) (lf 1777815) (lf 3514795) (lf 10994736881380117200906))) (node (node (lf 7453250302387237781643) (lf 31339772698647) (lf 68726792478797) (lf 286750)) (node (lf 100615582834835) (lf 139101174472891) (lf 2072701) (lf 128655746220096)) (node (lf 1318945) (lf 893005) (lf 3424567) (lf 1318945)) (node (lf 1548465) (lf 14564270233) (lf 3375473) (lf 1548465))) (node (node (lf 43433863536651) (lf 35737953558581) (lf 16175169768) (lf 12482723875)) (node (lf 101715631349911) (lf 106115490054320) (lf 3260675) (lf 16643981379)) (node (lf 88521223381137) (lf 925773) (lf 3506497) (lf 88521223381137)) (node (lf 96218744414351) (lf 6241820701) (lf 3506557) (lf 96218744414351))))) (node (node (node (node (lf 548871) (lf 1450033) (lf 139103053652125) (lf 9663922192)) (node (lf 96216999387275) (lf 31339772715033) (lf 1990771) (lf 16643981347)) (node (lf 119309428072601) (lf 614467) (lf 3482023) (lf 827470)) (node (lf 105563922071704) (lf 1728595) (lf 3260741) (lf 105563922071704))) (node (node (lf 9597689991) (lf 16174817457) (lf 15638225063) (lf 85772107743256)) (node (lf 1812127763) (lf 1531963) (lf 68727597867061) (lf 105565330604086)) (node (lf 50031738740763) (lf 1679555) (lf 3408159) (lf 131957099724906)) (node (lf 11745419399) (lf 16443416787) (lf 3277145) (lf 11745419399))) (node (node (lf 1812062219) (lf 3825639475) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 117108525703317) (lf 35738222026805) (lf 8121131065) (lf 12483076154)) (node (lf 6936696433977169445004) (lf 1663051) (lf 3326251) (lf 6936696433977169445004)) (node (lf 15772115115) (lf 118761350283414) (lf 3211625) (lf 15772115115))) (node (node (lf 10537279629) (lf 3691307031) (lf 16175177963) (lf 548894)) (node (lf 12282159251) (lf 16980123837) (lf 139104664527069) (lf 639043)) (node (lf 2214846489) (lf 13758980237) (lf 3391803) (lf 2214846489)) (node (lf 1941645) (lf 1558296054712647754) (lf 3342709) (lf 1941645)))) (node (node (node (lf 1597575) (lf 62125695688721) (lf 138553297830044) (lf 102264245534736)) (node (lf 1187857) (lf 35737953443865) (lf 7718199347) (lf 105564793733166)) (node (lf 7969822190145161576584) (lf 1663171) (lf 3244301) (lf 16643981390)) (node (lf 352291) (lf 16309199059) (lf 3162443) (lf 352291))) (node (node (lf 10134610055) (lf 1466419) (lf 15571108006) (lf 105563317338136)) (node (lf 5570453523) (lf 1414163272303001626) (lf 139104664576213) (lf 12214550582)) (node (lf 102814874558603) (lf 1745101) (lf 3522847) (lf 133057014022256)) (node (lf 3825541159) (lf 14564368533) (lf 3490139) (lf 3825541159))) (node (node (lf 13624254603) (lf 4094107701) (lf 130307900334283) (lf 10469720092)) (node (lf 17044108140563) (lf 68723570860061) (lf 136905641238713) (lf 136351925076026)) (node (lf 8117414155484147122316) (lf 58829979607051) (lf 3506479) (lf 8117414155484147122316)) (node (lf 129204361715851) (lf 8120901705) (lf 3457387) (lf 129204361715851))) (node (node (lf 1171471) (lf 101717107859607) (lf 16980517101) (lf 827422)) (node (lf 31337759301653) (lf 1581121) (lf 139104597409980) (lf 1597541)) (node (lf 2214830105) (lf 5302214671) (lf 3277117) (lf 2214830105)) (node (lf 26941189316623) (lf 1810525) (lf 3424633) (lf 26941189316623)))) (node (node (node (lf 106662426919046) (lf 11216124835161333628944) (lf 13060808269526108487714) (lf 9664315408)) (node (lf 6493974569610265067656) (lf 106115288719513) (lf 133605898215603) (lf 11677679662)) (node (lf 17044376608779) (lf 630851) (lf 3211543) (lf 16107044954)) (node (lf 827433) (lf 5973385299) (lf 3457359) (lf 827433))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 13282160193960214593576) (lf 131951596797976)) (node (lf 10403111059) (lf 103916399648923) (lf 138554908754132) (lf 133053121708086)) (node (lf 102264984453258) (lf 1646791) (lf 3260709) (lf 138554706460786)) (node (lf 32438747488267) (lf 9003002018649834406036) (lf 3408225) (lf 32438747488267))) (node (node (lf 11476885643) (lf 7852171285) (lf 129207784521898) (lf 133051376877596)) (node (lf 30238650327059) (lf 11658900734477227950108) (lf 136905574121656) (lf 12885540928)) (node (lf 1288047087694594062) (lf 112163810721930) (lf 3162419) (lf 1288047087694594062)) (node (lf 1548459) (lf 16711885013) (lf 3309933) (lf 1548459))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 1974385) (lf 16643981342)) (node (lf 88520954929301) (lf 1441187618913386528) (lf 3187075) (lf 16107724912)) (node (lf 2214797329) (lf 925775) (lf 3408193) (lf 2214797329)) (node (lf 1360113478899384334) (lf 6241869853) (lf 3375485) (lf 1360113478899384334)))) (node (node (node (lf 1543626759) (lf 106114751783057) (lf 860261) (lf 131951059927056)) (node (lf 792721505079378056) (lf 105565532897432) (lf 133605831098546) (lf 133052584837166)) (node (lf 50029725442059) (lf 827469) (lf 3391773) (lf 16107044965)) (node (lf 30239724216359) (lf 5973385237) (lf 3162451) (lf 30239724216359))) (node (node (lf 109960827576454) (lf 133603213598867) (lf 16712016073) (lf 10469228572)) (node (lf 14161436819) (lf 103366643826842) (lf 942135) (lf 12482797626)) (node (lf 88521223397525) (lf 15638012103) (lf 3211559) (lf 88521223397525)) (node (lf 12550791339) (lf 14564253847) (lf 3539297) (lf 12550791339))) (node (node (lf 1207006482650996746) (lf 3825655847) (lf 13429734148749317144652) (lf 11677319198)) (node (lf 10268893331) (lf 12685107357) (lf 1711436585663037532) (lf 131954281152576)) (node (lf 18144022470681) (lf 630797) (lf 3506487) (lf 18144022470681)) (node (lf 1450125) (lf 16711884953) (lf 3408241) (lf 1450125))) (node (node (lf 25840603750407) (lf 31339772813337) (lf 132506990739632) (lf 639011)) (node (lf 101715631349909) (lf 106115490054304) (lf 3293443) (lf 16644595832)) (node (lf 106113677893785) (lf 630801) (lf 3522881) (lf 106113677893785)) (node (lf 96768768688294) (lf 8389369933) (lf 3539325) (lf 96768768688294))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416622121) (lf 138553297895628) (lf 9663963152)) (node (lf 96216999387271) (lf 66524279136281) (lf 7852679251) (lf 16912449571)) (node (lf 7969714099905612644488) (lf 680003) (lf 3514795) (lf 15704342606)) (node (lf 105563922071696) (lf 63228026200147) (lf 3293509) (lf 105563922071696))) (node (node (lf 10134560903) (lf 16174686353) (lf 15637995687) (lf 10200793112)) (node (lf 3422740499) (lf 33539064422427) (lf 112434528969722038816768052) (lf 12214362166)) (node (lf 50031738707987) (lf 1745091) (lf 3440927) (lf 133056611369066)) (node (lf 12282290311) (lf 14295916693) (lf 3359067) (lf 12282290311))) (node (node (lf 2885902347) (lf 4094074931) (lf 1630362445917470762) (lf 105563585773596)) (node (lf 116558434312338) (lf 35738222026781) (lf 8120901689) (lf 128655343566906)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 3359023) (lf 8117288054694580748428)) (node (lf 15771984011) (lf 1777753) (lf 3309929) (lf 15771984011))) (node (node (lf 112710479126669) (lf 11437233557518980268054) (lf 16980484331) (lf 1597470)) (node (lf 12282159239) (lf 139101174472861) (lf 139104664527037) (lf 1597518)) (node (lf 2214846481) (lf 15906611405) (lf 3473723) (lf 2214846481)) (node (lf 1062952877965000844) (lf 1558296054712647706) (lf 3252619) (lf 1062952877965000844)))) (node (node (node (lf 1204363) (lf 62126769446953) (lf 761945) (lf 105562780467216)) (node (lf 88520417992845) (lf 66524816023593) (lf 134706483716307) (lf 11677491246)) (node (lf 7969822190145161560200) (lf 1728707) (lf 3293453) (lf 16912449614)) (node (lf 417827) (lf 16309182611) (lf 3293515) (lf 417827))) (node (node (lf 11208351879) (lf 32439284441139) (lf 15570878630) (lf 10201186328)) (node (lf 10134659219) (lf 1414163272302936090) (lf 139104933028053) (lf 12214640694)) (node (lf 85772310036618) (lf 116561924391106) (lf 3178789) (lf 136355548954736)) (node (lf 7046766631) (lf 16443482325) (lf 3539291) (lf 7046766631))) (node (node (lf 10403045515) (lf 7852204085) (lf 129758144512202) (lf 10469810204)) (node (lf 17044108140551) (lf 35738221977629) (lf 136905641107641) (lf 138550948364346)) (node (lf 8117414157133615890572) (lf 99739700883462732043010058) (lf 3522863) (lf 8117414157133615890572)) (node (lf 129205167022219) (lf 5973286937) (lf 3506539) (lf 129205167022219))) (node (node (lf 17043571204107) (lf 100617327796375) (lf 16175177933) (lf 15704342558)) (node (lf 48929945346069) (lf 35738222010417) (lf 139104597278908) (lf 15704342595)) (node (lf 2214830097) (lf 1504245711217672206) (lf 3326269) (lf 2214830097)) (node (lf 11142049619144025096206) (lf 6241869909) (lf 3449251) (lf 11142049619144025096206)))) (node (node (node (lf 1105927) (lf 12953460911) (lf 16309379299) (lf 9664413712)) (node (lf 720655664502898824) (lf 136902151184567) (lf 134156727894226) (lf 11677769774)) (node (lf 32437673631771) (lf 696387) (lf 3424537) (lf 16241279066)) (node (lf 827445) (lf 7852433491) (lf 3490127) (lf 827445))) (node (node (lf 22541666164743) (lf 102816619585683) (lf 13282196222757233557544) (lf 133051108442136)) (node (lf 12013723795) (lf 102816351084699) (lf 138555110105300) (lf 136351656640566)) (node (lf 85837127537679366701088780) (lf 1630343) (lf 3309861) (lf 138555109113976)) (node (lf 58827831894059) (lf 1777875) (lf 3440993) (lf 58827831894059))) (node (node (lf 13624369291) (lf 1499191) (lf 1941613) (lf 136349911810076)) (node (lf 30238650327047) (lf 12953559227) (lf 136905573990584) (lf 12885639232)) (node (lf 1288047087694561294) (lf 128656485138570) (lf 3309875) (lf 1288047087694561294)) (node (lf 1400973) (lf 14564368537) (lf 3342701) (lf 1400973))) (node (node (lf 25840603750411) (lf 100617260679318) (lf 62129722695729) (lf 16912449566)) (node (lf 101715094462613) (lf 1441187618644951072) (lf 3195139) (lf 16241279043)) (node (lf 4362346521) (lf 647185) (lf 3440961) (lf 4362346521)) (node (lf 1360112928808026126) (lf 68725718605853) (lf 3391869) (lf 1360112928808026126)))) (node (node (node (lf 2617368583) (lf 132504104607919) (lf 893029) (lf 133050571571216)) (node (lf 792721505079361672) (lf 136352328261814) (lf 2007157) (lf 136351119769646)) (node (lf 50031738724379) (lf 827477) (lf 3490077) (lf 16241279077)) (node (lf 10846928731713944436742) (lf 7852433429) (lf 3277139) (lf 10846928731713944436742))) (node (node (lf 109961364447366) (lf 102266796662930) (lf 136905372803273) (lf 10469269532)) (node (lf 10182981059645284720658) (lf 103366643761306) (lf 205616728391734) (lf 13087752250)) (node (lf 121506840682651) (lf 13490512009) (lf 3309863) (lf 121506840682651)) (node (lf 11745452171) (lf 1728711) (lf 3309923) (lf 11745452171))) (node (node (lf 9731940491) (lf 3825655831) (lf 13429788193594314358860) (lf 12214255646)) (node (lf 100615582834823) (lf 16980091067) (lf 1711436585663037500) (lf 133053792796736)) (node (lf 35736342749213) (lf 7315496973) (lf 3522871) (lf 35736342749213)) (node (lf 1941681) (lf 136903762026649) (lf 3457393) (lf 1941681))) (node (node (lf 43432789794823) (lf 35737953558569) (lf 16175169712) (lf 737315)) (node (lf 119307817394325) (lf 106115489988768) (lf 3326211) (lf 16912449603)) (node (lf 106113677893777) (lf 925769) (lf 3547567) (lf 106113677893777)) (node (lf 96768768688270) (lf 6241755165) (lf 3383707) (lf 96768768688270))))) (node (node (node (node (lf 1138823) (lf 35737416622097) (lf 121510263619740) (lf 95667175669776)) (node (lf 79174434898054) (lf 35737953542169) (lf 64329148424243) (lf 100067235512366)) (node (lf 7969822190145161576596) (lf 811075) (lf 3547567) (lf 16107044942)) (node (lf 105563922038928) (lf 63228026183699) (lf 3342661) (lf 105563922038928))) (node (node (lf 11208302727) (lf 132504104607889) (lf 15235342503) (lf 100065759117336)) (node (lf 3422773267) (lf 11584825526706189451290) (lf 139104933028083) (lf 13087719478)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 3473695) (lf 136355146301546)) (node (lf 100067236438150) (lf 14832836821) (lf 3391835) (lf 100067236438150))) (node (node (lf 10403029131) (lf 3557187605) (lf 1630362445917274154) (lf 10469531676)) (node (lf 116558702747794) (lf 68723839311931) (lf 13872496542763149099064) (lf 131953878499386)) (node (lf 8117414157133615939732) (lf 58829979639883) (lf 3408175) (lf 8117414157133615939732)) (node (lf 102816082649227) (lf 8120901717) (lf 3359083) (lf 102816082649227))) (node (node (lf 13758505101) (lf 101717107957927) (lf 15906726093) (lf 639006)) (node (lf 819738705199775878) (lf 16980091037) (lf 139104664395965) (lf 737347)) (node (lf 4362346527) (lf 14832738445) (lf 3506491) (lf 4362346527)) (node (lf 1433647) (lf 1558296054712582170) (lf 3277175) (lf 1433647)))) (node (node (node (lf 1597579) (lf 62126769446929) (lf 193520221224992) (lf 9664225296)) (node (lf 88520417992841) (lf 66524816023577) (lf 134706483716275) (lf 13087653934)) (node (lf 1269787) (lf 1859779) (lf 3178773) (lf 827482)) (node (lf 811043) (lf 1089987672217763986) (lf 3359055) (lf 811043))) (node (node (lf 13355835527) (lf 63225878437907) (lf 15168225446) (lf 10201284632)) (node (lf 10403094675) (lf 1414162721943142426) (lf 138555110105330) (lf 128655075131446)) (node (lf 102265051635858) (lf 1630279) (lf 3195173) (lf 138554572243056)) (node (lf 3825606697) (lf 14832803989) (lf 3318163) (lf 3825606697))) (node (node (lf 11476787339) (lf 4094074901) (lf 129758144512170) (lf 128653330300956)) (node (lf 30238650343447) (lf 68723839311925) (lf 136904835801273) (lf 12885450816)) (node (lf 10551681742394114621454) (lf 99740291179273090748661770) (lf 3244337) (lf 10551681742394114621454)) (node (lf 1053944579064422538) (lf 8120901657) (lf 3539307) (lf 1053944579064422538))) (node (node (lf 25840603766799) (lf 101167352135846) (lf 16980484301) (lf 16107044894)) (node (lf 84626873552489231146975240) (lf 1441187618913452080) (lf 139104060407996) (lf 15705071722)) (node (lf 4362346525) (lf 647245) (lf 3350935) (lf 4362346525)) (node (lf 1360113478899417126) (lf 6241869901) (lf 3187075) (lf 1360113478899417126)))) (node (node (node (lf 2617319431) (lf 11879702673) (lf 133056612294850) (lf 9664503824)) (node (lf 792713258540826760) (lf 136901614297241) (lf 134156727894194) (lf 128654538260526)) (node (lf 50029859676187) (lf 827465) (lf 3244315) (lf 16643981402)) (node (lf 1315106070263562274) (lf 5704933397) (lf 3539279) (lf 1315106070263562274))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 16712081641) (lf 136349643374616)) (node (lf 12013756563) (lf 846779546229620890) (lf 991347) (lf 138550679928886)) (node (lf 85837127663781805736280084) (lf 729161) (lf 3326245) (lf 85837127663781805736280084)) (node (lf 10994520702000933650442) (lf 1777863) (lf 3490145) (lf 10994520702000933650442))) (node (node (lf 13624500363) (lf 3825655859) (lf 68727060930667) (lf 138548935098396)) (node (lf 10256632912558071889926) (lf 106115557187741) (lf 136904768684216) (lf 12885729344)) (node (lf 1288046537603203086) (lf 630859) (lf 3326259) (lf 1288046537603203086)) (node (lf 1941675) (lf 16711885001) (lf 3285391) (lf 1941675))) (node (node (lf 43432789794827) (lf 1515577) (lf 1657386792527921200) (lf 12214255651)) (node (lf 88520954929289) (lf 106115288670369) (lf 3227907) (lf 16241942642)) (node (lf 4362346513) (lf 7583948817) (lf 3473729) (lf 4362346513)) (node (lf 97318524510351) (lf 8389369941) (lf 3416479) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 958565) (lf 136349106503696)) (node (lf 1204243) (lf 136351858475160) (lf 68727597867123) (lf 138550143057966)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 3522845) (lf 16643981413)) (node (lf 100617059360903) (lf 14564368595) (lf 3342675) (lf 100617059360903))) (node (node (lf 1138699) (lf 133053122240658) (lf 136355549880520) (lf 95667980976156)) (node (lf 10182981059645553156114) (lf 102816283967642) (lf 2039929) (lf 12482887738)) (node (lf 103914654638221) (lf 15638143177) (lf 3162411) (lf 103914654638221)) (node (lf 15772016811) (lf 1728663) (lf 3342691) (lf 15772016811))) (node (node (lf 10537246859) (lf 3691405351) (lf 139104396091627) (lf 12482723870)) (node (lf 10268893319) (lf 139100906021021) (lf 1711436585662906428) (lf 136352327729216)) (node (lf 2214846493) (lf 14832738507) (lf 3211577) (lf 2214846493)) (node (lf 1548429) (lf 136903761928345) (lf 3482023) (lf 1548429))) (node (node (lf 43433863536647) (lf 35737953558553) (lf 16175136944) (lf 16107044899)) (node (lf 119309428007061) (lf 106115221553312) (lf 3350935) (lf 16913031292)) (node (lf 106113677861009) (lf 925713) (lf 3178821) (lf 106113677861009)) (node (lf 96768768655502) (lf 8389369885) (lf 83572547584016) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e105820f0d15 0x83c30382090c19 0x1cde2fe8520841f 0x1cee0a887398ae2) (w 0x15c239ec1d506d1 0xf3c319473f8bfa 0x48c0a847418e5a 0x15ee283857a8e87)) (q (w 0x14a417a85050af1 0x1d1e08782ba8e8b 0x10a22f5c5ed0bd5 0xf641964749882a) (w 0x1d2e2fe854487b3 0x15823a6c7370b61 0x16bc29a45618bfa 0x1d3e18f81970b0a))) (q (q (w 0xbd439fc73f0a89 0x1d4e13b82708ea3 0x14aa3aac3690659 0x6c415e452b8a0e) (w 0x54c0f8810f0eaf 0x148628485210a8a 0xbd23acc74b0bb1 0xfcc328475b8412)) (q (w 0x177c293475d8e26 0x1d440f7475f8a92 0x1d8606482708ea3 0x54a3b1c19904e9) (w 0x1d9e0b387658246 0x197c3b4c1b503e1 0x8ec009476b8cb6 0x12dc20a87148edb)))) (q (q (q (w 0x14b42f785528edf 0xbba2a9c1970462 0xb2426e4771858e 0x9c01e42c98946) (w 0x1dd610c847a8ee7 0x1dde0fe805108a1 0x1de60df821908c6 0x1d1a3bdc75f02a5)) (q (w 0x149c17881530582 0x152428485030ae2 0x33c0aa45098a8a 0x75c275454582c6) (w 0x15842b8474783a6 0xb1c17882a90efb 0x117c23c477f82ce 0x1e0e0d0842a8f03))) (q (q (w 0x1b6c34586a3086e 0xf6c26b47858dbe 0x1e2625384988f0f 0x1e2e179873902a9) (w 0x1e362fa85f70b65 0x15e42dbc5b90b6d 0x164e2ef85928f1f 0x15622cac5b90b29)) (q (w 0x17dc2b945018a02 0x17f42d245598bea 0x159a3c9c5b10f23 0x17dc2b147958a0a) (w 0x16aa3ccc5230f2f 0x1ba400947958f2a 0x1e763c885f28f37 0x4a37fc6ff0025))))) (q (q (q (q (w 0x1af4009479f8da2 0x1e8e0ec82fe8f43 0x6d433647a585f6 0x13bc0ee82fc8f4f) (w 0xf541ec47a985c6 0x1eae0d081fa87b3 0x7cc2a4c5030a91 0x3409747ad8aee)) (q (w 0x8ac155412f8262 0x1ebe25c86a88263 0x1a9c00947b18e16 0x1536283854c8f67) (w 0xbf23dac1bd03f9 0x1ee617187b7842a 0x17d23ddc1a104e9 0x141429447bd8bee))) (q (q (w 0x1f061ed84d48f7f 0x65c2af85f10a5d 0x7cc282854a8f87 0x15fc18f45058a52) (w 0x1f1625c86728a53 0x13fc29b47c78cba 0x13410044ff832e 0x1f2625384d48a6f)) (q (w 0xb5417c81d10571 0xaec02982b88f97 0x1f3e3c782f28f9b 0x1f4636f84b70db9) (w 0x1f4e35184b90dbd 0x113a3eac4a7092d 0x1eb417947d7882a 0x1f660d081fe8f5b)))) (q (q (q (w 0x169a2c7c5fd0b1d 0x10dc39747db8bee 0x1f7e2c985268fbb 0xbf23f0c46908f9) (w 0x68421647e38446 0x1f9e0d082008fcb 0x1fa616382c50cad 0x1fae32982c50d91)) (q (w 0x1fb632782d10e51 0x1fbe184830f085d 0xa423f8c74502a9 0x1fce38f87c38f86) (w 0x14de0e385370579 0x4a3fac68f0025 0x1d7c0aa47f78dca 0xb9c0a547f983e6))) (q (q (w 0x8d413847fb8806 0xcfc23f40d981b2 0x140e28185dc8ffb 0x3c02a8451082d) (w 0x74c0f084508bbb 0x171e2fe85c68fff 0x200616581b50559 0x11da401c20705e9)) (q (w 0x115423e47598eb2 0x201e2ac82f0900b 0xbc2404c5c70be5 0x1df4155480b8ae2) (w 0x17bc278480d85e2 0x65c002852d101f 0x204e101847c9023 0x20560f8873f05e5)))))) (q (q (q (q (q (w 0x13c627984f10009 0x151a279c7bd0bb5 0x158e2b185db8bee 0x205e13f82810c6d) (w 0x1a723bec77d0559 0x1a2a40cc6cb036a 0x112240dc6870502 0x1d5a404c4df1012)) (q (w 0x141c2b447578582 0x15a616584de8a0f 0x136a40ec5610be5 0x154229481f87fe) (w 0x144229482180a6 0xdfc3094823809e 0x209e14082f4904b 0x101a414c37f0e0d))) (q (q (w 0x2094383482b875a 0x20be1d484b0905b 0x7f2418c5df0b95 0x111a419c1d303b2) (w 0x17dc2e44835836a 0x20e621c8478906f 0x13ba2e4c5db0b91 0x17bc2cd45db875a)) (q (w 0x17bc2c5459b8afe 0xd3618f834d0afe 0x186a2c5c2d909d9 0x82441dc699040e) (w 0x83c41d483d83ce 0x20fe22b84e09077 0x7ca142c2850dbd 0x8ac13a47598eb2)))) (q (q (q (w 0x210e1d0832c9083 0x15fa422c4b309a1 0x15fe18f8005101e 0xafa407c29f05f5) (w 0xb5415e4847846e 0x212e1d484e89093 0x103a426c5070555 0xcac20547cf8f9e)) (q (w 0x8dc13a44098812 0x8dc0e182be8817 0x21461d68494909f 0x1d3a429c367012d) (w 0xa24146839d06ba 0x4dc09c84df09c2 0x15c428c85f305e2 0x5443a6840e86bb))) (q (q (w 0x1d3611b849a8a33 0x15fa42ac5f70a45 0xd721a4c3450692 0xd760ae82d1022e) (w 0xbc242bc7990559 0x1244258485985a2 0x217622b844290b7 0xcf6014833d0079)) (q (w 0xbea42fc43708fd 0xb1c35b486182f6 0x169e42a85a690c7 0x215609183e70e86) (w 0x21961a3811707cd 0x11fc433c1dd08f1 0x172c2ef85a890d3 0xd1c22483e30b97))))) (q (q (q (q (w 0x68c0de80128bbf 0x11ec236832c90d7 0x4540a8486d8ffa 0x21c6185835290df) (w 0x27404c80230079 0x21d61f883e690e7 0xf9443bc793081d 0x21ee11b849690f3)) (q (w 0x12a443ec463087d 0x99c26a887c90ff 0x21fc24a8497073e 0xdcc34c487d865a) (w 0x69c43e84391103 0x10543478429085e 0x206c0ac82f090fb 0xb5c0a282c10d16))) (q (q (w 0x1a2431f884f057a 0x169443a8123022e 0x17cc2fb85fd0ae6 0x1a7c1f884db0bea) (w 0x12ac1d883ad0d3a 0x1254196849d0952 0x21f41de83330cb6 0x15422a86910d26)) (q (w 0x113c1a183510096 0x169620a868f08a6 0xaf22fac3750c0d 0x7142d245fd8582) (w 0x18fe1e7840e8b4b 0x105440dc1d708a5 0x8e425c8686909f 0x126c254869d0026)))) (q (q (q (w 0x213c347844b092a 0x161c18f444b8b4a 0x10aa2d2c36f0b0f 0x125443f84290066) (w 0x1382225c44b082a 0x5d4178887d8ab2 0x7343b6487f858e 0x16ec2bd88589107)) (q (w 0x221e1b98690910b 0xaaa2aec57d0ab9 0xf1420748898596 0x112c233832c9117) (w 0x221c34c444b8d1e 0x223621f8428910f 0xcb2447c43709a1 0x1a3c44384610716))) (q (q (w 0x129c274444b8896 0x224609182ae88c3 0xf9a449c0370129 0x48c1f34895821e) (w 0x16162c2831e912f 0x17d244cc4b50929 0x74423e45f5844a 0x166e2cd831e9137)) (q (w 0xeca2d5c5b90b55 0x2214207489d8186 0x113402b8352910b 0x1a3c1a9489f889e) (w 0x11343eb832b00ae 0x137a1a9c44b082a 0xb1c15488a1903a 0x70c17c86890d16))))))) (q (q (q (q (q (q (w 0x12740d884cb03a2 0x8e40d346898456 0x10a421580330026 0x1a7c44c83f10d12) (w 0x15c0e9849509de 0x1a4c1af87d70936 0x11343478353065a 0x11e21a9c44b082a)) (q (w 0x1c40a94689886e 0x229613f82f49147 0x13523b1c0c90ec5 0x2c406348a7852a) (w 0xe3e186838e9153 0x20ea1aac30b06a9 0x106c219483b85d6 0xcc618083308867))) (q (q (w 0x6e21a7c303069d 0x106c21a41b98316 0x129620f84a4886b 0x8c2119c18d0465) (w 0x107422e4231831a 0x116e20e845a88bb 0x6da1c4c3050711 0x6240ce41b78316)) (q (w 0x63e0c78412833b 0x154a209c0690ff5 0x1a0c3f94553831a 0xd2618183488fe7) (w 0x1227dc4fb0009 0x13d400244fd89fa 0x13de27b800489eb 0x65a002c4f90009)))) (q (q (q (w 0x14bc0cb44f98a5a 0x14be29881968a5b 0x65a298c533032d 0x160418f41978a6a) (w 0xc7e2c1831e8a67 0x12f229ac5e70979 0x17dc28d44bd8bd2 0x14562f685148a37)) (q (w 0x147a28ec5b90a39 0x17bc29c451f8afa 0x14fe2f7853e8a73 0x14b227ac5f109e9) (w 0x17c4299452d8be2 0x13de2f284f68a67 0x12297c5e50a5d 0x175c29840058bae))) (q (q (w 0xc7e2eb831e8a63 0x1632286c5af0a19 0x16bc27d457d8b5e 0x16062d7858489f7) (w 0x150a288c56f0a21 0x15bc2a845438ade 0x155e2b785568aa3 0x13f22b6c56f0ad9)) (q (w 0xc1c0c744fd8ade 0xe8c42d418f8832 0x160e18780128adf 0x4a2c2c6650025) (w 0x1bcc009458d8dee 0x16e637d80128b5f 0x4a2ebc6ef0025 0x14c2ee45e58c22))))) (q (q (q (q (w 0x179e0d2823c8bbb 0x22222f4c7970555 0x9a411e45ed823a 0x17c61b2847c8bdf) (w 0x17de15d80530259 0x184615f81d30575 0xa9422347fb8172 0x22262d3815290b7)) (q (w 0x2142455c4fb0aa9 0xe8c24d48518742 0x1f7c0a948ad892e 0x169c1f448af86da) (w 0x22ce0f084ec9163 0x474270879d07cd 0x223a45ac2cb07ea 0xb8417e48b78952))) (q (q (w 0x22ee1fa88649173 0x171c45ec4110885 0x21f417948bf9132 0x230625a849890fb) (w 0x1372461c1b1108d 0xe0c24c44dd89e6 0x13ba462c22b09e7 0xa8413848c788de)) (q (w 0x232e21b88689193 0x21f23a9c22b0ea5 0x11e423f84550406 0x1ef426f487d886e) (w 0xd261c38348919b 0x1a72467c8cd0a45 0x201427048d1896e 0x235639c82f091a7)))) (q (q (q (w 0x4a46bc46308f9 0x8ac3b048d9805a 0x116c2c085d291b7 0x237601d81088ba7) (w 0x88c46fc2d505f9 0x121445085ec91c3 0x13a2450c3f50916 0x238e25688b39166)) (q (w 0xf92472c46308f5 0x2182473c11707ea 0x12c427448618526 0x22f622a88bc91d3) (w 0x11f2475c2e709dd 0x17d423e48ed83b2 0x166e2cd83888beb 0xcb2477c34707c5))) (q (q (w 0x13bc478c4010806 0x23d60ec84ee91e7 0xe2c44e48f788fa 0xe9c425489d8956) (w 0x1a4423585f49097 0xbc2443c8870d3e 0x174422d48f982ea 0xccc21c842888b7)) (q (w 0x23ee11382fc8ba3 0x174247ec3330851 0x112e22588ff882a 0x1fd419a81a5085d) (w 0x227c1a98351071a 0x1a3c20a88ff089a 0x1fd610182f486a7 0x1a7a480c22708fd)))))) (q (q (q (q (q (w 0xe5419684db08d2 0x1a7e22a868f0722 0x22fa1a9c44b06a5 0x1a7c19685f308d2) (w 0x2a41c1859b0722 0x1a5434783e707c6 0x2a622a869b0d1a 0x221c2c084a109b5)) (q (w 0x17cc221818f0b7a 0x2a42d487911062 0x1a5c34e868d0d2a 0x2a622a869b06a6) (w 0x2a4225c43910d1 0x1a5c1a3837106de 0x1a7425c868706a6 0x234434d83730d32))) (q (q (w 0xd4e112847c8153 0xdcc34c80a90be9 0x16f620a844c8153 0xea42fac38b0929) (w 0x17d625585f48d1f 0x2a605483f1110d 0xbf234ac28d032d 0xd8c04a469782fa)) (q (w 0x137c3c6840e8d3f 0x1e3e3c7840e8f1b 0x2a4349488785e2 0x10bc19d842a8153) (w 0x1a4e16c82bc8677 0x10542de835f113d 0x1e0619f8780913f 0x73445fc12b0579)))) (q (q (q (w 0xd761fa835c91a3 0x114a3fdc0bb0ff5 0x70c15e49038386 0x241e11b826e920b) (w 0xbc2484c4ff0bc5 0x206c226490b84ee 0x243614a82f89037 0x69a487c22708f9)) (q (w 0x11a427449118066 0x10ac48884289227 0x245612082749223 0xcb248bc3c509a9) (w 0xf4c196443d887a 0x10ec47e491987ae 0xf7c1ee832c91fb 0x247614c82fe9237))) (q (q (w 0x13ba422c3ad1089 0x135a48fc4650ffe 0xb1c17849218532 0x249616382f29247) (w 0x249e23282dd09dd 0x24a615e80b7047d 0x14fc0db492b8572 0x8d413a492d89f2)) (q (w 0x24c621283c2925f 0x135c26a82730746 0x23aa499c29701c2 0x10dc440493588ca) (w 0xe141a440a98152 0xe1621182728693 0x1a64303822508fd 0x1f3a303c37306ea))))) (q (q (q (q (w 0x2a43034699858e 0xe1626783848153 0xae2303c80709bd 0x1d22403c2370386) (w 0x1342440c339067e 0xb1c43e49378876 0x24ee06781509273 0xaf249ec2370575)) (q (w 0x13aa49fc1c30ffe 0xb5417c494188d6 0x251623183529287 0x251e26b82971221) (w 0x552471c8e30659 0xca420349498192 0x253614a82fa9297 0x17862c085e10949))) (q (q (w 0x12924a7c52b0e85 0xe642f049099212 0x136c1bc825184a2 0x12524a8c37d09c2) (w 0x136a4a9c38b0952 0xcb2128c4e104a2 0x1e0622f87811096 0xbf2425c22308f9)) (q (w 0x2556111847d03c2 0xf9c4abc5a702ad 0xd7c42149598246 0x256e21b89469087) (w 0x1a424aec1b10891 0xe7c1c740a98152 0x10a419f888c873f 0x257e3b682ba8d23)))) (q (q (q (w 0x9ba4b0c7950559 0x222445d49638456 0x259e01880e692cb 0x11fa4b4c1dd09d5) (w 0xea4259496b8446 0x25be19f843e92db 0x22324b8c11d07c9 0x68c0ff4973882a)) (q (w 0x1a661f8869892eb 0x1ac24bbc1c70579 0xffc442497986e6 0xb441ff87ce910b) (w 0x25f61ba860892f7 0x114a4bfc28f0d69 0x86c0ff4981882a 0x13c428780bc9307))) (q (q (w 0x10ce21984c6817b 0x143e1e7828f110d 0x1d3a4c2c73f03e1 0xb3c1784987878e) (w 0x93426f49898512 0x13e2126c2cf05e2 0x1df449244f9840a 0x48427d477d858e)) (q (w 0xd6422e498b823e 0x2636102819688bb 0x21e24c7c28d09fd 0x2140ff499187e6) (w 0x26560e482bc9327 0x8024cbc21903f9 0x103a4ccc1ff03a2 0x1e4c1f1499b87d6)))))))) (q (q (q (q (q (q (q (w 0xd844384793881e 0x22e24cec453089e 0x8ec15d499f8442 0x524057814c9343) (w 0x2741a088729347 0x7640ee84ee934b 0x213e42785bc934f 0x26a615e80b70571)) (q (w 0x26ae0a281df028d 0x54a4d6c11d1001 0x87423e49af822e 0x5b60b6863a9363) (w 0xb2c400881d107d 0x207642284d09003 0x4a422c21908f9 0x8f424d49b3816a))) (q (q (w 0x26de0d08272936b 0x10ba4dcc1d708f5 0x158c15449bb834e 0x26fe199832c937b) (w 0x13ac4e0c365080d 0xffc40049c389da 0x271e105860a938b 0x10c424e84dd08ed)) (q (w 0x229226ec4d709aa 0x1cfc0f748a58412 0x272611189428e7f 0x272e016802f085d) (w 0x7bc154819912c5 0x10aa4b1c54d0a0e 0x66442049cd886e 0x21ee253887a9083)))) (q (q (q (w 0x8f423282dd09d5 0x129c24b84950176 0x113c1b08452939f 0x274e1b986d293a3) (w 0x275603980810c05 0x2754333806f0c25 0x27661b986da93af 0x18324edc9d30db5)) (q (w 0x199a4eec66102ca 0x45432449df86e6 0x278e35f89e18cce 0x1fc24f2c3ff081d) (w 0x118c22749e7819e 0x277e4ef866e93d3 0x56404e816713b9 0xaf402a887093d7))) (q (q (w 0x2744229844f03c2 0x125405d823d0386 0x82436949ed892e 0xaf24f7c47706e6) (w 0x19824f8c44f03c2 0x15024f9c6d30102 0x1b720dbc1b709f6 0x7ea2a0c61d0436)) (q (w 0xdcc2d749f583a6 0xdcc33749f78fee 0x7ec02688d893f3 0xdd430548d983fa) (w 0x23624fec6bf13f7 0x6ec4ffc2bd1352 0x12c2501c6651403 0x180a502c4eb075a))))) (q (q (q (q (w 0xddc3694a0786ee 0x125c45684b49413 0x28360eb847c9417 0x283e30683750da5) (w 0xa72508c3750c19 0x28144934a1384ce 0x24aa502c2dd08ca 0x176c2584a1585ba)) (q (w 0x285e1ba87088bb7 0x211250cc3770e59 0x11942274a1b88d6 0xaf250fc1bf143b) (w 0x12ba510c1bb1066 0xdd441444af8bb6 0xfc41f986568bb7 0x17941ba87f69053))) (q (q (w 0x28961b987129447 0xf3c3114a278e02 0xf3c3174a298caa 0xfcc3214a2b8e2e) (w 0x13fc2df818e945b 0x28c61b9861a945f 0x12020cfc19f04e9 0xdd430c44818996)) (q (w 0x1c041ba86149467 0x28de1ba861e946b 0x20a432583ff0e31 0x28ee1ba87009473) (w 0x13ca51ec4a709d5 0xddc38044f3893a 0x184a1bbc6150e26 0x19b2518c5db1462)))) (q (q (q (w 0x272c4ba4a3f88ae 0xac01881fe92eb 0x19d4475863a9483 0x26ca475c3f107e6) (w 0x77450149b39482 0x6fc4f44a0383c2 0x75c0ee81fa9487 0xe601c8104948b)) (q (w 0x11ea523c2d905f1 0xdd43014a49886e 0x19c2526c6671497 0xf9a527c65d0976) (w 0x133c4b74a51868e 0x6740c88230899f 0x29c27d853d0aaa 0x7c415482ad003a))) (q (q (w 0x15c43a5856103de 0xab229ec1b505de 0x1d2c2b081f10086 0xbbc29e85710087) (w 0x6d4021453d836a 0x15560da84448087 0x18ea529c3f10cd1 0x22d40f181e10296)) (q (w 0x1f1a52ac67508aa 0xcd42c24a578472 0x161252bc05714ae 0x126c52cc335071a) (w 0x295e20a805714ae 0x197c50182371221 0x113c4f4843f14aa 0x274419688ad10a2)))))) (q (q (q (q (q (w 0x12541d884150cca 0x21c402a838b0bea 0x2744199832d0cd2 0x1054332834314ae) (w 0x80c04b4a57909e 0x296e0fa81ef13ae 0x277a52ec1d70b79 0x274452e83610d12)) (q (w 0x295c2548665065a 0x12521b0c333082a 0xd8620a836114b2 0x296620a83bd0929) (w 0x10ec19d826709ad 0x2964254832d0672 0xd8433281c513a2 0x244252cc41514ae))) (q (q (w 0x2744196843b1406 0x12a411e8883089e 0x3400384150cca 0x27b452c8a5706c2) (w 0x26fa52bc41514b2 0x295c456866513a2 0xd861b081c5082a 0x2ec2f3c5e70b09)) (q (w 0x296c2a685ac937f 0x23ac4e5802707c6 0x210c334838d0b0a 0x125c45684b50876) (w 0x6643328383137e 0x16f41a181c50362 0x6fc32d81d503ae 0x105421784d90386)))) (q (q (q (w 0x26ea421c3610e92 0x10bc2f380090472 0x23ae1c6849a8bcf 0x70c0e281bf0bce) (w 0x1f1a4dfc361082a 0x129c4df8585034a 0x125c24d88430cea 0x7140df81c30bce)) (q (w 0x210e1b08415085e 0x8f24dfc415143a 0x1d62501c1a11406 0x25c30189d70416) (w 0x1d2421885e71046 0x11541b0842f0332 0x196c20a8843089e 0x196c11b87c68cb7))) (q (q (w 0xd0425a84971406 0x1d24217843f0652 0x78c0ee866f06c2 0x1054421844f137e) (w 0xcb425489ec8cb7 0x27441b087490876 0x1d6633284151086 0x197c2f3805514a9)) (q (w 0xe943348759046e 0x214445684951406 0x196c21d832d0952 0xd8421787490cca) (w 0x114c1a189d1089e 0x27a44df84151086 0x27a22f3c4151086 0x25ca32dc4151086))))) (q (q (q (q (w 0xcb23acc3290952 0x1d6444c89738876 0x199405d849508ca 0x274422783610e92) (w 0x196c2f384151086 0x10ec23284b48bcf 0x179c24b88ad065a 0x1d24421844f13a2)) (q (w 0xd86332841506c2 0x11f22f3c0550265 0xa5426b465b83c2 0x124405d82408e93) (w 0x210e1a387288eb3 0xbe24dfc3730c65 0x7ea4f6c21505c6 0x2d4120404f809e))) (q (q (w 0x1dda120c27304de 0x13c0ff47778396 0x280e21b87c6809f 0x12dc50ec3610ce1) (w 0x24ee0ad893a94ab 0x14e429980030339 0x6b421a85c10b86 0xb5c17d40038836)) (q (w 0x5dc30141ad8532 0xc3c20b417782ce 0x5de0bb89dc882f 0x67a0d6c17b0359) (w 0xf5444e419f81ca 0x10d6182859a8837 0x6da20fc41f0bc1 0x5bc4bd41b78316)))) (q (q (q (w 0x17061e989328b37 0x1134227805710e1 0x1006200841a80af 0x143a20dc2cb1141) (w 0xa7c4a1450f82ea 0x17860af86568b87 0x103a44ec2d10c0d 0xdd431048a18b6e)) (q (w 0xdd432449338e1a 0x75c0fd497b8c02 0x295e1a388b493bb 0x11f2506ca0d03f9) (w 0xac1394a5993ba 0x297622b844494b7 0x10fa52fc05311b1 0x1122530c42b0676))) (q (q (w 0x11ac23e4a63868e 0x299e059812c94cb 0xaea534c3410079 0x38413840b38166) (w 0x1fec0e0812c94d7 0x282a536c2bb0572 0x172c2244a6f846e 0x8dc53684988b97)) (q (w 0x29c623584ee94db 0x29ce23584af1281 0x250a53ac1d70571 0xe8c2594a77842a) (w 0x19541fa871694f3 0x14c6298856a94f7 0x26a415e80550259 0xc3c18589028ad7))))))) (q (q (q (q (q (q (w 0x44c08884fc9207 0x29fe06684fc94fb 0xaf2540c21f03f9 0x2141004a8385b6) (w 0x2a1e11b82b8950b 0x9c215bc129056d 0x2a2611b89070062 0x2812545c4af09d5)) (q (w 0x281616a81c3150e 0x296a546c2c10571 0x8dc2594a5b805a 0xafc0268832951f) (w 0x7640274a918572 0x2a560ee8a8a9527 0x137a54bc0e304e1 0x9ca279c3e509e6))) (q (q (w 0x280c23f4a9981ca 0x222e44584d69537 0x2a76269896d09ad 0x10b4135896b0535) (w 0x10dc1dc83c109ae 0x2a7e14d84d492d7 0x192a550c7e10659 0x54c3b28aa3822a)) (q (w 0x2a9e21b84d2954b 0x172622185c903e5 0x2aa6171822305f1 0x2152551c1231545) (w 0xb6415c4855868e 0x2ab616c84ea9557 0x1e82557c4371221 0x12042754ab1809e)))) (q (q (q (w 0x11ac17182231552 0x474091863a8903 0x2ace08b86429553 0x2ad60f8875f0ec9) (w 0x22842a54ab780de 0x2aee25b86529573 0x2af638a84b70e2d 0x2ade0da8165156d)) (q (w 0xbba55fc08106d9 0xea425a42ef8e7e 0x1cfe0ec81fa8753 0xbc2560c20905e5) (w 0x1fe2561c27f02c2 0x169c4734ac58102 0x81c03787f0958f 0x12942ab85e29593))) (q (q (w 0x245a118c2490462 0x92626f840f093a 0x83e41e820f0db5 0xbf2252c00d0479) (w 0x99c0fd45578436 0xc9444c45e38572 0x2a1a41ec30f061a 0x8dc24c4acb8382)) (q (w 0x2b3e11082fc959b 0xf9a568c45f121d 0x684522496192c2 0x78c0ee809895a7) (w 0x48c037815295ab 0x2b662bd88f895af 0x23e256dc3f70b01 0xb3c27f4add851e))))) (q (q (q (q (w 0xfec1fb858695bf 0x2b8e1cc841e95c3 0x7ba56dc3fb15b5 0x37413949bd937a) (w 0x120c12040dd834a 0x127c2518a2e8483 0x7c400e819c893f 0xf1c2c0401d83de)) (q (w 0xfdc1b9834c945f 0x2a421a6c3f107f6 0xdf41a64a91838e 0xbcc2b987bd107e) (w 0x2b961a18896869b 0x1112573c1b1055d 0x1624198447588ea 0xb2616484fe8663))) (q (q (w 0x22822c4c08102a5 0x181c2fc8ae9898a 0x13044434aeb89be 0x1dfa443caeb0986) (w 0x14bc22d4aeb8456 0x2116231884488b7 0x7f2576c4550d11 0x10d2577c1b10406)) (q (w 0x174c1284af1866e 0xe4c19b841e95e7 0x137c207822d06ae 0x16c4155887507ca) (w 0x1cdc3cb87db0f7a 0x13ca57ac3f10a46 0x7fa279c7bd0fb6 0xe7420f4af780d6)))) (q (q (q (w 0x4dc26f8359066e 0x2be61ff840f09c2 0x55e156879902ad 0x13c23ccc43908fd) (w 0xcdc2bf4afb81aa 0xe74050801b15fb 0x103c26f835b0082 0x4e409b815302a2)) (q (w 0x14743df85b70be6 0xffc15585670ac2 0x1a5a1cec2cb022a 0xf1c2c346978436) (w 0x2c062d3886495ff 0x1cdc0a94b039146 0x158413082aa960b 0x2c261f98970960f))) (q (q (w 0xaaa585c45f1491 0x21342dd4b0d822a 0x1e563ca8896909b 0xaaa587c4a709d9) (w 0xaa2588c2f104ae 0x1d2c2b081ef04be 0x95c12d89bc84bf 0xb1c12f85710ee2)) (q (w 0x1ff41b2832c84bf 0x112c196477188fa 0x26f60698afa8897 0x1594131854903e9) (w 0x137a0abc2ad02ae 0x117c23e4afb87e2 0x2c56234832c9627 0x17324e7c415139d)))))) (q (q (q (q (q (w 0x80c0f948a19142 0x1ec03a84fa962f 0x2c6e05d823c9633 0x13ca3b8c3a70ee1) (w 0x263258ec3f10246 0x4c458e4b1f95b6 0x15cc2b081318246 0xd1c44b4b1d8ae2)) (q (w 0x2c8e10f847c9643 0x1142592c31f0a69 0x111a593c1d103ba 0x6d422b8043069a) (w 0x82417985710b8e 0x1429a4043858e 0x11fc236843c869b 0x1d8c0fa443d88fa))) (q (q (w 0x8ac39b874b02aa 0xb1c178877f0ae2 0x1ef4469453582ce 0xdbc57147638ae6) (w 0x103c12684df06e2 0x2b8e064874291a7 0x26ca594c0630131 0x26ce4db826f009e)) (q (w 0x236c1554b2b8342 0x15c439b85610e86 0xbd246dc12305e6 0x131420746958d2a) (w 0x13144cd84ee965b 0x15c42aa82f508aa 0x152c3a588370b6e 0x14ec0c7801d0a8e)))) (q (q (q (w 0x6d427f852d0b7e 0x80c589401d8906 0x23ce41c88f2965f 0xa5c21d83df09ad) (w 0x2cc641b844887bf 0x20d2599c0810ec9 0x3241394835868e 0x1a2259ac1550332)) (q (w 0x158c1564b3786ca 0xbc22b1c1b50ed2 0x2ce637086b70502 0x1c5a119c8ab0465) (w 0x209a455c73507e2 0x1d5c0f84827840e 0x6640f6475785e6 0x32415e82730362))) (q (q (w 0x54c0aa82c1021e 0x15ec2a6852b05e6 0x22fe0e388be83db 0x52a59dc12b1505) (w 0x145c0934b3d83aa 0x1d7c0fa412789ee 0x75c15e451782aa 0x2f259fc1e10ebf)) (q (w 0x4dc25184a10082 0x146c16886070272 0x922020c8590ae6 0x1cdc2d885230f7a) (w 0x7ac0ff80a8817b 0x7ae101806b0332 0x29e0c680a70465 0xb4a119cb3d0579))))) (q (q (q (q (w 0x12a445442498a62 0x2742250c4d50212 0x9e44c64531882a 0x2d0643e8978967b) (w 0x19225a1c3730e55 0xdcc3914b4585a2 0x2d2610f885e968f 0xdcc1e287dd09ad)) (q (w 0xdcc3ee4b4b881e 0x20451080a8969b 0x7245424a2180d6 0x2d3e43e8706950b) (w 0x29225a8c4370e0d 0x1caa5a9c1e103b2 0x7d25aac37310fa 0x1ac25abc199008a))) (q (q (w 0x7444244b59886e 0xdd430e4b5b9286 0x45c28c4b5d8e12 0xdee1bd857e8a33) (w 0x2d7e0a0813d0575 0x28ea5b0c3ad151d 0x7f251dc40f07e2 0x1c325b1c1bb042e)) (q (w 0x2d9e3978b6586e6 0x189a4dfc9bf0c59 0x18aa4bfc81712fe 0x1fd2142c817050a) (w 0x2040aa47f584ee 0x2c3c4e08a3c902f 0x2da61128a649383 0x13ba5b5c2dd0f99)))) (q (q (q (w 0x2db6478832d08d2 0x200c5b7c25b03e5 0x35c27a851296e3 0x7b413b880281af) (w 0x1c9a27ac2070af6 0x1862289c72d08be 0x26325b9c61b08be 0xb7453a4b759316)) (q (w 0x14661f9851894eb 0x4841e383cb06f5 0x1cdc2db8153081e 0x15c42bc80d501a6) (w 0xdee03788271592 0x24a2564c2d1110d 0xc244dd492983ae 0xb744824b778016))) (q (q (w 0x1d7e16e875e920b 0x20525bcc47d1461 0x29c2039c20700e6 0xdcc3964b7b85ba) (w 0x8dc3af8a8a96fb 0x117c4fc475f8576 0x12cc246842e96ff 0x9c01483c30746)) (q (w 0x1e1c08483410076 0x288a014c3db09aa 0x4a409d802901be 0x1372014c1850256) (w 0x192438382d10412 0x22ba09dc70d0da6 0x19bc3918081068e 0x4ec1a0c3730e26))))))))) (q (q (q (q (q (q (q (q (w 0xf0c0f2832f08aa 0x1284248805d0122 0xae44d4823f025a 0x13540bc810f02b2) (w 0x12ec384409187b6 0x126c1a084a18d52 0x1fec1e1832f0842 0x24415a8053025a)) (q (w 0x5e40878159086e 0x246054878707b6 0x2be05783b1018d 0x1c1438384570275) (w 0x123420b413b8e1a 0xd0419783c3085e 0xdc0d3847d0276 0x2440ec81e10212))) (q (q (w 0x2bc08780a902b2 0x2460bc83db09aa 0x135411f848f1375 0x1f340ec8096815f) (w 0x4b402e804d015e 0x37c06d80f70782 0x2461ed81790122 0x181c05e825d02a1)) (q (w 0x1aa4369864905a2 0x114a057c70d0cce 0x26a42b5823f091e 0x10841e140f78572) (w 0x4b405c80db0277 0x1ffc0f08055089e 0x2440bc81c301ee 0xa41ed878709aa)))) (q (q (q (w 0x2461bf8b508053 0xd0631083f10c29 0xaf40e881d716f1 0x61401482db08a7) (w 0x192408b80ae89bb 0x2f2057c7010cce 0x26bc397856b85a2 0x1c4c33786510102)) (q (w 0xec445447fb86e6 0xd4c3fd89d89447 0x12740548159015e 0x28e40bc83db09aa) (w 0xa426e8b3f02f2 0x127457684da8053 0x1c1c2b9888f0f7a 0x184c1f8837f1006))) (q (q (w 0x2be380870d0da6 0x2c2c383910879 0x17941b8836f15be 0x183c30286170c42) (w 0x200c1788203040a 0x292a26ec57105ea 0x137439b85e582a6 0x4ac0948a311422)) (q (w 0x114c05489d7021e 0x294c33a44dd85b6 0x185e1ba83408c0b 0x137605484dd015d) (w 0x15c43a5826303e5 0x9dc0ac84dc8ff7 0x13760c280290206 0x120c09b825315f1))))) (q (q (q (q (w 0x128428d87bd0b6e 0x216430385730af2 0x1b8c324811705a2 0x1c0438686670da6) (w 0xdac43a4253897e 0x18ec42c85710f22 0x27cc04086750cd2 0x1944168872e86d7)) (q (w 0x294e026812c9423 0x78c4d48aed812e 0x80c508847d03ae 0xbc43ad82f50582) (w 0x70c4c04af98ae2 0xd1c242866d0ce2 0xf9416886070686 0x19d4334863b10ea))) (q (q (w 0x2be439b879102a6 0xdc45794af9821e 0xdcc2078393068a 0x12ec43288e710ea) (w 0x1cdc3ed87bd0b62 0x191435181530a46 0x1b3c37086610daa 0x43c1b58af90dae)) (q (w 0xdc41e84af3897e 0x13c430385a10732 0x18ec08c82d1110a 0x19d432c86630cd2) (w 0x288403f807906d6 0xbd44098a1080f3 0x1fe2b882f10eb6 0xdae32881170e25)))) (q (q (q (w 0x54a2d0cb3f06a5 0xdcc2d0866f06d6 0x12fc03c807f0e6e 0x2a41298af3167e) (w 0x16844ec407982b2 0x28e41298af300f2 0x13740bc80a902b2 0x3a401482770202)) (q (w 0x1e604886128053 0x1fe168887d13f1 0xdea048c6750c76 0x1c0c30983f10502) (w 0x1b4c38586e30cf6 0x1c0438686670d52 0xdd425c861e84a7 0x564129837b92fa))) (q (q (w 0x3541b7857e84a7 0x54c0aa81110226 0x15c41e383cb0e6e 0x10206ac859110a) (w 0x54c0a8807b01a6 0x45c42c85710e6e 0x1b8c33d86490502 0x199c35486d30e16)) (q (w 0x352020c7010e1a 0x19f4373864b0502 0x234a06ac7170e1e 0x1cdc3de85710b62) (w 0xb444d784bb0a46 0x12e404086f90caa 0x1ad206ac08101aa 0x35606a86411592)))))) (q (q (q (q (q (w 0x446166836f130d 0x2ce41b8840f040a 0x1cdc2b885b105ea 0x1adc32b8281135e) (w 0x1c8434287350e32 0x35604080d50dfa 0x19d43398ac90c75 0x1043e980d50797)) (q (w 0x94c0bc80419472 0x2a40ac80e90052 0x356253888e8053 0x1aa451884bb0e12) (w 0x12ec06a861c84a7 0x25f4518837501ab 0x94e01483db04a6 0x94c26ec37b0f61))) (q (q (w 0x1486290857084a7 0x129c2bfc92914e9 0x115423b843109a2 0x21441c5813a9027) (w 0x129c26889c1161e 0x12843e480f905ba 0x13aa09dc3db02f2 0x3de23281c301ee)) (q (w 0x2040a983f31601 0x19bc1b587130e46 0x2c044d744a18ca2 0x25f61b984a09253) (w 0xb7407b898796d2 0x3de0bc81590276 0x4ee1048b6f0eb5 0x2bfa290c52105e9)))) (q (q (q (w 0x103c53e89c186de 0x1cdc2db815306e2 0x161a510c5710af2 0x103a1fcc3fd07f2) (w 0x44420743fd9382 0x16c410282f106e2 0xa0439b85210ae2 0x1c6c396815307e6)) (q (w 0x1bc41b587130cfe 0x44604086510d62 0xfe24e0c4b90ca9 0x2da40884a7d86e2) (w 0x1f4c3e380a906e6 0x54c14088d48223 0x2356358836b0e5a 0x1ec4088c2dd0221))) (q (q (w 0xa4129817901ee 0x24c2014c1590152 0x9cc2e080f7871e 0xf6c0708787046e) (w 0x10dc26b425394d6 0xa5c06c825295e7 0xdc41fe42538052 0xa340f684ff0b76)) (q (w 0xb04166852104ee 0x7c0f943fd8102 0x1e2c2b88a210e96 0xff604083fd05e6) (w 0x148414684ff14f9 0x288604082c1059a 0x44c00f84fd07f1 0x54c0f983710146))))) (q (q (q (q (w 0x1e2c2b887370e96 0x44e0408a2105e6 0x288611b84151415 0x221c16084c50a41) (w 0xfc427a85bb1476 0x1c04333870d040e 0x13d64eb870b0c26 0x9dc0f685bb1659)) (q (w 0xb04443893283db 0x29f64eb81ed0a42 0x14240d8819903e9 0x142611b8a870816) (w 0x142457cc4b70c39 0x188444382c105da 0x275c0708a7d040e 0x28dc52586170152))) (q (q (w 0x4a27ac0a909ea 0x29f609586178252 0x9dc384823714d5 0x199c1038521096e) (w 0x2a44eb870b0c26 0x7b60f6852095ff 0x8dc284827714d5 0x81c57c450981c2)) (q (w 0x2a44eb850903da 0x30c01988dc83db 0x20bc25883c30652 0x38453582730ade) (w 0x1484235883a8067 0x13bc276803304ee 0x275c28481ed07d6 0x2bfc52580a905be)))) (q (q (q (w 0xb7c57f8a3705be 0x94c014815909ea 0x26ba019ca0f030a 0x2b2438641ed8a56) (w 0x28e438584b18c92 0x137c24288d289eb 0x1ef42b885b111ce 0x26bc29187370fb6)) (q (w 0x1cd438b865505a2 0x2c122b7ca390df2 0xbc43088571021e 0x142453582c104ee) (w 0xb4455d482f846e 0x12dc39948d3910e 0x2042b7882f11a6 0x28e427a83cb1472))) (q (q (w 0x744429882a8797 0x2a1c27784eb00d6 0x29d408082dd0a12 0x12dc384823714d6) (w 0x2a40ac870b0cce 0x144c1a9410182f2 0x1f6c43283730e5a 0x19541f989af0a46)) (q (w 0xd4e05480810e2e 0x1c4a415c2dd0a11 0x192c1fe820916d2 0x20be387867d0dce) (w 0x1cac3928b2f07f9 0xdcc34086f50e3a 0x148c3ed84b710ca 0x20bc0408abb135e))))))) (q (q (q (q (q (q (w 0x8245bd871287fb 0x19f4373864b0226 0x20ac1fe83eb0e1e 0xfcc55d41138102) (w 0x20441583fd0226 0x261a089c0a906a6 0x29ca1a9c2dd100e 0xd4c1b9866f05ba)) (q (w 0x5641e581010226 0x5e401482530152 0x80c46b41018066 0xdcc0f986d90db6) (w 0x1f6c2a4819910ca 0x1b7429185270816 0x1b5425b89af07e6 0x1b7c322866113e6))) (q (q (w 0xcc0bc81010da6 0xa4054825301c2 0x10dc445402982b2 0x66c13b84ff07f2) (w 0x1aec33c87f90fe2 0x2c4c35740338d86 0xb340d587c28203 0x15e417982f503e6)) (q (w 0x1d8443741138a96 0x1c4a0cdc0bd0456 0x80c104825390be 0x16c405e8b4a86a7) (w 0x217c38343fd8e6e 0x20be1738a708ec3 0xbc43f982430555 0x15242b88b708fe7)))) (q (q (q (w 0x1d9c10385270e6e 0x275c35487010c26 0x222e1638af490a7 0x273c10787690c31) (w 0x1874445862101aa 0x2ccc29385490976 0x182430a860f0246 0x12fc4eb885306ea)) (q (w 0x1d6449840d587b6 0x29ac3c384d504e6 0x237607088d3852e 0x35605483db01aa) (w 0x184c41387390ecd 0x275c354870b0e02 0x9dc139437b86f6 0x7cc40188278332))) (q (q (w 0x149c39b85490ae2 0x1c043098767040e 0x209c17a493193ae 0xb1c098482783e6) (w 0x20d45b949878f2e 0x261c310847d08aa 0x209c10182091076 0x15242b884b70c3a)) (q (w 0x148c2938737106e 0xdd430a861f1666 0x3541bd80e11262 0x2a44eb815913fa) (w 0x964019437b8052 0x7cc17a82f30496 0x966101885e8067 0x15c429385490066))))) (q (q (q (q (w 0xce4d787370b62 0x80c2b58b130d99 0xcc3508113052e 0x1b0c33c80e9097e) (w 0x263a019c9af0f7e 0x80c17a82f30496 0xd742c386cd1626 0x1b1c01986cb078e)) (q (w 0xdcc362836f06e2 0x15c42d88865081e 0x26bc29187370fb6 0x1b043218081145a) (w 0x19e435d86c30d7e 0xbcc0f482ac8067 0x2bf20f4c5790ace 0x103c1cd80a106b6))) (q (q (w 0x16dc09b81390e86 0xfcc0f4851d0f7e 0x1c044f08649058a 0x1d4371867b0e06) (w 0x2bc2050c07b0102 0xe4c055835b0916 0x2c2409c82ab081e 0x278432482c507e6)) (q (w 0x1e1a1adc7030e02 0xbc43898277086e 0x15c432582c506e6 0x1f6c39b85b106b6) (w 0x2a94291851b0f2e 0x1d6c250435d8142 0x129c4e78277111e 0x194c44586570f92)))) (q (q (q (w 0x15c432386410976 0x154a1cdc4bf0e6e 0x91c24582570d5a 0xaac09b80ab040a) (w 0xfcc58482f305e2 0x1e5c28d839b058a 0x1cdc2b885230fb6 0xd6c1ae812311ba)) (q (w 0x1f6c3cb851b07b6 0x2a9439b85b10a46 0x16a123c0a90142 0xa9c09c81b306de) (w 0x13fc115850d07f2 0x9dc1448a6b131a 0xbcc17886ab040a 0xdc416281150972))) (q (q (w 0x1c3c33e86e70c96 0x1e5c28d87170e02 0x2a9439b85710a46 0x146c1ad41398142) (w 0x16c429187db0f2e 0x6ce0508aa50e6e 0x402153c9c10c81 0x219446a820304ae)) (q (w 0xdcc17982f10556 0x10415382c507e6 0x15c429187db0f2e 0x10655281230e6e) (w 0x4062078345145d 0x160212bc371112e 0xdc412b83ef07da 0xa2416182f084af)))))) (q (q (q (q (q (w 0x18f432a8257131a 0x29aa1adc6470c9a 0xbc415582770456 0x209c1ad82c506bb) (w 0x48c0d9804101c2 0x15c42d882470272 0x1cdc3cb87db0a92 0x28455285230a4e)) (q (w 0x2a40ac80e90066 0xdec0bc808b0052 0x15242b888268143 0x2932123c5270e6e) (w 0x2da4337437b8142 0x18ec1f9809106e6 0x159a1cdc6670cd2 0x29ac11582ab15d2))) (q (q (w 0x29543d343c784ee 0xbc42b88561055a 0xe6c33987c7078e 0x18ec55482c507e6) (w 0x197c334837b02f2 0xa405481590142 0x2ac57389808143 0x12fc25b87d1086a)) (q (w 0xe4c18f85a307a2 0x1b3c36b840f06e2 0xd0c1a283f30246 0x2c2443288970db2) (w 0x283c0bc864507e6 0x1cdc3cb87db0b62 0x27cc36a87650a46 0x28435c86610da6)))) (q (q (q (w 0x3a40ac80290152 0x28635687c28053 0x190408987bf135d 0x44e0b386ad0cee) (w 0xc7e26d83590ba5 0xd1618783090851 0x24aa1acc2251625 0x15fa1bdc9cf0386)) (q (w 0x2ca21cdc4ef161e 0x217c35843c7844a 0x4c01b809287a3 0xaf44d081c103a2) (w 0x11f21fcc2db00c6 0x152409d44a1967e 0x4ee39b85710a4e 0x4c06183230809))) (q (q (w 0x2a0c0a481430382 0x1a52061c2db00c6 0x24096450d931a 0x1d6c508451b800e) (w 0x744049451d85e2 0x2a0a049ca8300c6 0x296c049456b8382 0x15ac0094037806e)) (q (w 0xde06c86fb006e 0x4ca049c37316b1 0x23922bfc0070012 0x246c01c45a3844a) (w 0x3044d1840311e2 0x2dda01cc06305ce 0xf7c19640c1861e 0xa5c48d84d5095a))))) (q (q (q (q (w 0xb9c20188c68c7b 0x1c9a31ec63d0c9b 0x2d5c27d46959032 0x224c3fb47a784e6) (w 0x27c03283f90256 0x12a40358b19065a 0x65c3fc80790876 0x96c12e878709aa)) (q (w 0x1b8c0b3827704fa 0x1c2437287030cf6 0x1961ed86a90976 0x115c38281c30fad) (w 0x1b8c1bc825108aa 0x1e619b87090e06 0x103c03c83c70e0d 0x15e403587bd0b6e))) (q (q (w 0xbd405785210ae6 0xb3c32484bb00ca 0x2a438683f105a2 0x1aa438083db02ce) (w 0x1ac29040658582 0x77413b8a310132 0x28f43e4888f03c6 0x19425d8709094e)) (q (w 0x59c05480290582 0x1c1a032c6a907b6 0xfc443e87cf00f2 0x1e617985730f7a) (w 0xb7438388131479 0x1e438684a7111e 0x12ec2bb87090a06 0xf6c0b3806505e6)))) (q (q (q (w 0x1d82032c6a90e02 0x19403cc2030412 0x4ac2b540658152 0x288c057c7f7013f) (w 0x41c06c84d5004e 0xa5c13982710216 0xf6c014806501c2 0x54c087875680cb)) (q (w 0x96c12e8ac48217 0x9f63fd87f084b7 0x59c12d83c785ea 0x226c15e43f98102) (w 0x136c0a98455021e 0x152c35887bd0f7e 0x7cc24e83730a8e 0x9dc05081ab09aa))) (q (q (w 0x3a416082cf0a42 0x2041fc867702ce 0x1d5e43e86b08aef 0x1aac1f885771681) (w 0x15de054816707f2 0x9dc049c0930f0d 0x1adc08982df0a42 0x59c07483f90d56)) (q (w 0x2a41ed85770102 0xe4c477845a8227 0xdbc1b8858704a2 0x1f6c3de85b1081e) (w 0x116e1f885230e6e 0x5540a981211379 0x2b7c27c857788b6 0x59c38d867f0de2)))))))) (q (q (q (q (q (q (q (w 0xb3c10282090102 0xf4410184bb10be 0x242a3b0c2090406 0xff639b83fd0ae2) (w 0x1d8c15e82db06d5 0x15c43a581f50362 0x974131810f05e2 0x59c1fe815502a6)) (q (w 0x136410482030102 0x59c1f887610eae 0xb6c32b43fd8412 0x225459f475785ba) (w 0x28f439183eb068e 0x1cbc395837b161e 0x11fc1cd87dc86f7 0x12ec42f837a8737))) (q (q (w 0x29223b0c5230fb6 0x1ac44a0839b09c6 0xdea1cdc7610d6e 0x7d42a387db0942) (w 0x6c405484bb04c6 0x4401c437b857a 0x19044a084a7047e 0xdec35b86b10c12)) (q (w 0x26bc064810f0576 0x2041cd815502a6 0x292439540398152 0x12ec3ee87c909ca) (w 0x8fc16e86b6847f 0x8fe1ed878709aa 0x15c439b89af0ead 0xb0411f827705e2)))) (q (q (q (w 0x59c12983fd0072 0x81c10482030102 0x2a401480650226 0x8dc1d880f68073) (w 0x3643c384d5020e 0x38414b827304e2 0xe601483db0072 0x2b7c27c84bb0aed)) (q (w 0x1c7c37c8167059e 0x82438580810d06 0x116c0aa4065840a 0x9e427f84bb04ba) (w 0xfc4032876305e2 0x1a0c38f86f902ce 0x814101870b0102 0xcb2032c2090e5a))) (q (q (w 0x1cc423480f78802 0x1bec25d879911e6 0x44416f81138d6a 0x19410387350c3e) (w 0xfe410182090e5a 0x2a4385871702ce 0xda11fc0390d6a 0x54c087852104ee)) (q (w 0x38412389af0caa 0xb6c38b870b0102 0x59c12389af0caa 0x38438580810e2e) (w 0x11541cc84da806f 0xdbc1b8847d0b0e 0x1cdc3de85b1081e 0x8d406142538a46))))) (q (q (q (q (w 0x43c4c582bb002a 0xf2c4c6825302a6 0x13641f882cf15be 0x1c5c341871f0df2) (w 0x59c3858081146e 0x82439682050406 0x299439a40158582 0x1cb410180150187)) (q (w 0x1c2c51b80370412 0xe40548029047e 0x70459d83ca802b 0x36406e85b914e6) (w 0x7c06b427984ee 0xaf40d881f501af 0x54c0878121023e 0x15c439b874b02aa))) (q (q (w 0x3a4284827905e2 0x20438b86830df2 0x15ba13cc2550e16 0x5413c82db05ba) (w 0x28dc01b82090e5a 0x8fc0b3870b0102 0x5601c80a90052 0x6c40cc82770ea1)) (q (w 0x8dc543840b14d6 0x59c16084b70e12 0xb6c27a403781c2 0x6c4543803985ba) (w 0x29ac0cc827705de 0x12dc38482370816 0x1c2211fc0e1097e 0xdc11f4279896e)))) (q (q (q (w 0x4a427a403782ce 0xaec3e68b690fee 0x8dc20581a50072 0x38425f84b70e12) (w 0x82410387070c26 0x59c25c86a9006e 0xe63cc8b6c806f 0x5411fc4b90d55)) (q (w 0x1534295810a85df 0x922085c1670af6 0x131420783f307e2 0x1ab414682890546) (w 0xb0429082810cee 0x2a4040810b0b76 0x12e400a410b82ce 0xdb41b881008493))) (q (q (w 0x152c080c5950b6e 0xaf401081b103ea 0x554087898b003e 0x2b7c129898d02a6) (w 0x2040b383f1059e 0xdee10282030582 0x1acc20080c10071 0x1adc08880c1896e)) (q (w 0xb0425f816706f6 0x1a9433b86ad0406 0x92430482090d62 0xdc177810b040e) (w 0x35a085c0a9002a 0x54c0f98121023e 0x1e2c2b887370e96 0xfc4443424985e6)))))) (q (q (q (q (q (w 0x44416f80c08737 0x1ac425f839b0d6e 0x81c304820306e6 0x20433b86a50492) (w 0x42c25c80e902ce 0x2a400a803705de 0x42e25b87148183 0x36406e856b0b19)) (q (w 0x54c13b8653021e 0x91c29084b7135e 0xdec395411182ce 0x82425b86f50e3a) (w 0x59c284810b0222 0x2a404080e10582 0x1cac539873285df 0x12fc177837b896e))) (q (q (w 0x142408581110412 0x20407082c102ce 0x12dc34041118152 0x20416085090222) (w 0x42a088c0a902ce 0xf2a085c1670a12 0x1c5441582ef85b6 0x12fc0b3810b096e)) (q (w 0x2a401b80c10102 0x6240fa410b802a 0x14241bd41898316 0x2a41b98081097e) (w 0x4460b381110736 0x59c08882dd05dd 0x2a401b80c1097e 0xfe200ac10b002a)))) (q (q (q (w 0x1aac38080a906a6 0xde38b83db11ba 0x12ec3848ad51479 0x129c4a040c180d6) (w 0x12ec09d87090e0e 0xb1c38680c10ece 0x1aa40b380a90582 0xbcc59e82f08183)) (q (w 0x2c1c06985711632 0x59c0f487bf0e86 0x15c458840d38246 0x42e29187370f2e) (w 0x48c06080d30ece 0x1c0c38588530d52 0x2a435f86e30cf6 0x217c36340c182ce))) (q (q (w 0xb1c42f872e81a7 0xfe4101820901a6 0x218c35041118152 0x273c39141118222) (w 0x28f422a885f106a 0x2922177c523106e 0xbbc395835388d6 0x80c10480d31666)) (q (w 0x59c05483f90976 0x105a177c1110582 0x129c5ac895b0b46 0x3541b986b11282) (w 0xf6c08882ef0d42 0x5401b80c102ce 0x1cb206ac2c10052 0x4ec39a82030226))))) (q (q (q (q (w 0x10459982c707f2 0xb0406a86cb0d6a 0x304040816701d2 0x2a40148015006e) (w 0x48c0858b3281ab 0x2a41fc820301a6 0x90c05040d382ce 0x1e5c2b882ab05e2)) (q (w 0x2ccc10285230e6e 0x1a9435082490246 0x34a050c0810cee 0x14c439340d386e6) (w 0x10040d88819065a 0x48c0ab87990e6a 0x1cb403287310082 0x80c06986cb0df6))) (q (q (w 0xdcc05083f90976 0x2040b380e901aa 0xa400a80370182 0xb9c51e40418152) (w 0xf6c469406588ca 0xb1c06140a181c2 0x824102872d0fe6 0x91c3cb85710406)) (q (w 0x2ccc04085230e6e 0x284365870b0246 0xdc020825501c2 0x540b380a901d2) (w 0x10625c86a0806f 0x19dc35282570a19 0x15c42d884b90d5a 0xb0c29187370fb6)))) (q (q (q (w 0x59c3d780411666 0x90c4c640c1847e 0x16c415582f104ae 0x1cdc3cb87db0ae2) (w 0x9240918b330a46 0x1ab433b86a50d42 0x3043d780810972 0xe2060c167047e)) (q (w 0x3a406040c38802 0xd6438940c18152 0xa3400e871106e6 0x7c43a5857105ea) (w 0x9541238153054a 0xb0c160867d0e1e 0xdd430a82c70e32 0x12dc38a81670102))) (q (q (w 0x82401c871281a7 0x1c5420080d30406 0xb1c3258719096e 0x1ba407082c1058a) (w 0x1dbc4f440d38e02 0x20540d881b50e22 0x59c1b987130102 0x221c1b88ae081ab)) (q (w 0x299438c411182ce 0x1c4c14484ff0222 0x354102820306e6 0x34c387867d0dce) (w 0x174c16441118e02 0x6d41fd83f715c2 0x15cc3de8535110e 0x2a82089c16705e2))))))) (q (q (q (q (q (q (w 0xdc408987190802 0x81409c87990222 0x1c5406a8203040e 0x34c1b98713096e) (w 0x19f437386e90102 0x59c36087010e1e 0x16dc4cd40d3897e 0x7cc02f854b0292)) (q (w 0x37411c81990f42 0x9dc2628a6b04e6 0x35625b86c901c2 0x15c43a580d703e5) (w 0x48408f80d505ea 0x91c0a98155021e 0x38412a816701d2 0x20435d867901a6))) (q (q (w 0x201422140d58d7e 0x17340fa81b9068e 0x8400f81010a96 0x14fc4c5818f0242) (w 0x26342df815302aa 0xb3c56f825309f2 0x80c040816707e2 0x1af401c4021840a)) (q (w 0x1b2401086cd0802 0x80c10486c7096e 0x1b0c35f803301aa 0x34c0b386790d76) (w 0x8616080a90182 0x24d401cc465113d 0xa3400e80d58e0a 0x1b94381867b04aa)))) (q (q (q (w 0xaba00ec4b70e12 0x1f5a06bc1ef1082 0x6c40da870508ca 0x15c43a5856101ae) (w 0x12dc384801d05ea 0x48c0d982c30582 0x59c07082c70e1a 0x12dc0618708803b)) (q (w 0x7410182090e0e 0x59c37281b30e1a 0xb1c05480d30582 0x35e12b898c803b) (w 0x1f6c34287210dfa 0x2ccc39b85b10a46 0x1f6c06b40dd82ce 0x2ccc39b85b10a46))) (q (q (w 0x30c38e40d782ce 0x22ba061c6eb0e36 0x35a080c3010606 0x37406181010312) (w 0x12dc101820906b6 0x1f6c2a485710b62 0x148c2938737048e 0xb1c00e80811666)) (q (w 0x8409182c50586 0x12fc0b380290582 0xdc06080d301c2 0xcb200ec0a9002a) (w 0x1e6420087e10d7a 0x1b3410184b70d92 0xdcc1cd82490d8e 0x1aec35f80330102))))) (q (q (q (q (w 0x9540b380e90cf2 0x8605480c101a6 0x12dc29e80d50e11 0x1b8c12a88db04ee) (w 0x3da019c6e50cf6 0x1c1c3f087090f32 0x1c3401982030412 0x59c1cd86e50366)) (q (w 0x15c41ae4033896e 0x2ccc29187370f2e 0x7401081230066 0x3040b380a901a6) (w 0x23c200ac015006e 0x2a3c535401d8876 0xf6c14b85c109aa 0xce326832c8043))) (q (q (w 0xde232887108a1 0x1a42060c64d0386 0xd1c32740c3876e 0xdcc36340d38c92) (w 0x35e50189f881ab 0x251a06ec6670f0e 0xf0c06b84d1091a 0x4a40958585066a)) (q (w 0x15ec17a816f0c76 0xd1c08788750b5a 0x12ec33886670cd2 0x27e207bc3db0cba) (w 0xaf459f81d11492 0x69c06b842c8223 0x44407b80df0782 0x1f1c33380dd04ee)))) (q (q (q (w 0x27e206ec65f0cea 0x1f1c33884a71282 0x199c33680dd0976 0x12ec50e40dd8cba) (w 0xf9c1a483e481ef 0x197407b80dc8223 0x1044598854681bb 0x282c089c19903de)) (q (w 0x2a1c11b840b0362 0x8433984b70ce2 0x19a41a380e10cbe 0x18f451141398cce) (w 0xa5c26a810714d6 0x4ee070866507b6 0xfac2a387db07cd 0x66408784ef03de))) (q (q (w 0x102c0d882bb14ea 0x12dc3388a87046e 0xd1c09c813b0ce6 0x199c334865f0cda) (w 0x2954339413981c2 0x2dfc54541578042 0x4e440381570276 0x2a432f866701ba)) (q (w 0x2a6a06ec029002a 0x4e6104866f0406 0x75c505842308f5 0x19c454382370816) (w 0x843398a65096e 0x19bc09c80e114ca 0x37410182090cbe 0x1c1a06ec0150152)))))) (q (q (q (q (w 0x1c2a09cc70508ae 0x194209dc6a90502 0x35435f415786e6 0xfcc16e80908313) (w 0x1f1c16d863b02de 0x5432f86670cd2 0xb6c31d409181ba 0x1814339888702de)) (q (w 0xb7416080210cea 0x197c04880dd002a 0x5bc3244091802a 0x1c6c378874e81bb) (w 0xfc4388418f8cfe 0x74c22741b38e52 0x125458d8496848f 0x94e42f866e8493))) (q (q (w 0x27e212bc3730e11 0x94a140c4a7111e 0x19d412f82030412 0x19b433881b50502) (w 0x1f1c07b84bb07b6 0x292a129c6670cba 0x27e43338a65044a 0x127c26f425f8cce)) (q (w 0x158441885f30892 0x104440442818aca 0x8ac2a98a0b0946 0x95410282810552) (w 0x137a140c2c7036a 0x9dc26189630bf6 0x258409282810a7a 0x97c33a8605058e)))) (q (q (w 0x19b433881b5068e 0x2843398a55096e 0x199c334825304aa 0xa8c32c86630cd6) (w 0x5600a80a90122 0x15c226835f09dd 0x123c2754091848e 0x6c422a82478572)) (w 0x104420b84490886 0x11f4112860c84a7 0xa06235825f86ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,14794586003383372562438),(10,105564794462273),(14,9335174025712185655453),(16,1135044007845879961),(20,105564794527897),(25,1139527267380641949),(27,1139539912032600202),(28,1139544312159903938),(32,102266796187706),(33,2535581007247792619714919440703520),(39,96768768655499),(43,129758144512204),(50,1139547611231772829),(57,23878683284360327426474001),(60,1121439192531214383),(63,616531921890539063730868830237),(72,139104060530914),(73,9187307311104619307062),(79,12550643851),(80,136901681406105),(83,282270278373146871828672757766),(84,1425454),(87,842259451780055118),(89,846779546229465235),(94,86749614864629407729287200),(96,1139539910891643018),(97,136355549823193),(105,1053928080819183644),(106,131953878229050),(107,128105319096350),(108,842274297670213779),(110,85767141990433),(123,15771033630),(128,2914887322415409610766),(133,86742825904327642453377050),(136,57491443542417847953778846112267059206),(137,68612701957576669935296554),(147,1825580289944514897476308764278790),(151,12483526811),(152,1032536902406527517464153514015),(156,1080992561818869838),(157,1116992768381034553),(171,131951864963100),(182,85764121804817),(187,12886081569),(196,16107651130),(199,72539681625894416395173928),(203,1819509228529057826),(205,338951813409148232960182655381233226473501),(206,1324087979945549830),(207,100617260753031),(214,1121502422637977753),(217,138554169442397),(219,19949416053143155257720838),(220,1342130966965346314),(244,1059696320886729280101571313679),(245,3288653839),(246,15975290212992829071374),(263,8855301942176215605295),(280,36272091640008663909163026),(281,8117414171977022914708),(287,12214804570),(288,837770698042949747),(291,76473524271219437389439146),(292,1099011914909302966),(294,114859759342597481028821024),(296,517249969341432039186687935647780430217282),(297,896345061634804591300392607818),(299,16241279089),(300,16712081457),(301,23878388113937700028153887),(303,1085497265453916224),(316,16241336398),(318,6510814431904284138174343830298638),(320,1139543209761431616),(322,1116998270905163831),(339,136351656935452),(347,6936818042713054355603),(399,63140865388219903370051416335550316610),(408,224305204486150),(413,15168250022),(414,13355909257),(416,138548129538064),(418,1900739),(422,297140066249563713709713473542),(423,12175328513094859710474),(425,139104932995248),(426,15705137290),(428,139104396075153),(432,16309379102),(437,1080949679992332315),(443,16107307098),(450,9187528012229667905686),(452,1522279351851835410),(455,133055135768722),(462,2535548808413768843689140559274013),(463,133055471313042),(468,138555110105305),(483,160949132097932087276167487502),(488,1121496374585458742),(492,119310703411353),(495,136902688039065),(516,16913244316),(517,1094477526070509718),(521,1139523416203935892),(523,16242262243),(525,4612203982417885093917),(527,297140974714950986839901093940),(537,7627077364375599745621268613234728),(538,34458075586179676921987090),(542,1121528812595069104),(549,132505379897538),(553,103366643630224),(558,200119438671981),(560,1139547611231781084),(570,109411956121227489735745578),(576,139104932995265),(594,102266796662923),(599,1117027414004564156),(600,76168082564858773068324896),(606,222109402808374),(615,131957033476281),(622,16644489360),(632,14351864145614343323654),(633,1032515441575152628765896966170),(635,14647012050793696149510),(636,117269494144196338226946082),(637,14942159955973048975366),(638,15089733908562725388294),(639,1842027226665910306),(640,3449143),(641,3481969),(642,1292559484488826894),(643,3547451),(647,544986136809275417),(648,3350805),(649,9335169524304802873450),(650,3449113),(651,14206428078128464511811598),(652,3357703755776613654550),(653,10470252679),(654,792357796324418850233786949664),(655,3547421),(660,14315123807345938333762),(661,3547423),(662,1769969632627982370),(663,1787984031137464354),(664,133606435037354),(665,14499591248083033849922),(667,846779546028261515),(668,3186983),(672,8929021365024385925136),(673,3350827),(674,1288059732078305294),(676,3481903),(678,3547439),(680,3350833),(681,34458075451054643992657938),(682,13355929156955920621615),(683,869298093920878737),(684,3121473),(686,3547447),(688,3383611),(689,32340979549718945017839630),(692,14020088509750529450013),(694,3350845),(701,3547457),(702,3318091),(703,12483518599),(704,14942313105852063088706),(705,124804368777350),(706,80273610948638),(707,15052993570294320398402),(708,10551893420373096783898),(709,1139544860908855483),(710,1089951383434608754),(711,3383631),(713,3481935),(717,562998336295403549),(720,132503701766289),(722,15052993570294521724994),(723,2842911),(725,3514715),(727,1080944184179867760),(731,3514721),(732,1116972981198831736),(734,133606502392010),(736,136903493345433),(737,9150454358104572559512),(739,3383659),(740,267427390867211961919565250574),(741,1562807901146923050),(744,16175087817),(747,1053922586415644778),(749,1966097),(750,1090000867430719627),(751,32342381650910976496230442),(752,1134992876326101023),(753,56826413437437686773571754),(754,10552186171941061869582),(755,111612913737874),(756,1878034033922162714),(757,3449209),(758,11585118278274758623261),(759,837771247530205330),(760,132505983885488),(762,139104530219221),(763,6936818042713121456274),(766,102815746965565),(770,16912195614),(771,37783211921949166198521888),(776,12550815898),(779,7158178960051690094726),(799,1585333595462172697),(806,16980222109),(813,16174784688),(836,16712081644),(839,133605831155925),(840,1117024664151597254),(841,1139516821147566234),(842,9150639005139001606187),(843,869298093920854161),(844,37782289566731082144284704),(847,7564079388915934544008),(895,1134987379708313724),(923,3383583),(924,2629919),(925,1445673074652561430),(926,1062970472097464491),(927,103915594268838),(928,1117024659184681049),(929,10551947470165694996502),(930,1292568830941724704),(931,16980541611),(932,1121523865061171383),(933,3383599),(934,1094498968359362743),(937,100615380738099),(938,71334740879529738610688140),(940,134704335896755),(941,11806425149669892284448),(942,131951865233501),(943,9335169497371264868506),(946,10551947470165694996494),(947,10551947473466041819150),(948,11142315338119512449038),(949,91280762353385084899541006),(950,8965991420966902775942),(951,129207850967130),(952,1085489020795371696),(953,109962371203209),(954,132506990739631),(955,1062978716488294539),(956,132506923163787),(957,1364608281359892494),(958,37781330205425513064038426),(959,37781330205429911647502367),(960,9335137998014409965762),(961,127558516924591),(962,68311392898444385069744174),(963,136904768422041),(964,1139547611231568050),(965,19647258394216945615552526),(966,4612208486567603830816),(967,176477790994464),(968,3383643),(969,3394610785512663367712),(970,11621863147635481206815),(971,3416379),(972,16174882992),(973,80273610948698),(974,3121499),(975,864771402066083904),(976,837749804301860922),(977,106115557163168),(978,12953518240),(979,4516311994377647635237340834997019526157156358),(980,139102986444960),(981,100617126535338),(982,19647258394225192422604814),(983,12214804558),(984,16644489294),(985,819735405792378934),(986,96768768458891),(987,106115489980576),(988,139101174358176),(989,100617260753046),(990,3416445),(991,3514655),(992,136905573728409),(994,16643448862),(995,16644489246),(996,1139547611231617208),(997,106115422945458),(998,103366643826827),(999,3394597262067920928800),(1000,136355683762240),(1001,136352328237120),(1002,1139547611231699122),(1003,133606502391978),(1004,100617126535310),(1005,3416411),(1006,1135044010932404336),(1007,2744607),(1009,132504104698016),(1010,127556637876399),(1011,100617059385486),(1012,1134992872366907451),(1013,8929061886975671803965),(1014,9298212941231439749181),(1015,1597606),(1016,19647110820264355939139598),(1018,1441253597462929440),(1019,80273610948686),(1020,14508844000472858901004302),(1022,132505715417264),(1023,15772238013),(1024,309519165923766777377276010522),(1025,11806208971939372072977),(1026,16174678125),(1027,1094503914685292727),(1029,1855518784631537696),(1030,19647258443769736931311642),(1031,9150454358654328242328),(1032,247607957051741242705001398278),(1034,19647258394225192691040270),(1035,10551893420373096783894),(1037,15772434634),(1038,9298280542513307295960),(1039,1711436585663037469),(1040,129207784136843),(1041,129207784038539),(1042,9664602190),(1043,6491118844266153468700924303376398),(1044,138548934844507),(1046,16107307086),(1047,139104395952285),(1048,3481963),(1049,12685009038),(1050,109411771653779054783848495),(1051,3416427),(1052,16175169737),(1053,1080959577744744497),(1054,138555110088899),(1055,14020088508102268911676),(1057,9298212923638247186507),(1058,16175161519),(1059,1094477526070542490),(1060,106115422830746),(1061,16175169729),(1062,1589803657770450970),(1063,16309379274),(1064,133605831188693),(1066,264946977058585753522872246294),(1067,1292566082363932698),(1068,11806479192865420607517),(1069,109411771653769707727052827),(1070,13356005721448725102666),(1071,16712081584),(1072,869298094457725081),(1074,104576031414278396255133725),(1075,16175136945),(1076,1974504),(1077,873794546454290578),(1078,8892375597952794116272),(1079,10551803340134145040406),(1080,13691871370),(1081,7379490350989369811084),(1082,1558314196654440474),(1083,190771442155552),(1084,3394610785512663023642),(1085,9335174031210079281335),(1086,75264524164654729448095776),(1087,37782916774043986778587161),(1088,133606435135689),(1089,73450914385104509913620614),(1090,4612082370932482768925),(1091,4612231004564197179424),(1092,1562766664964194318),(1094,1117024664151457990),(1095,136905574195416),(1096,11584965138294637936671),(1099,12765561280205473407007),(1100,9298276039463033012434),(1102,37783211921949165929889821),(1103,1094504467595501762),(1104,199567535177760),(1105,10551893412126692425745),(1106,96718234826095207838384153),(1107,1121530462130938039),(1108,116560246309013),(1109,138555109081181),(1110,133605831123122),(1111,23879015370781403396653070),(1112,1292583126337929242),(1113,16980541660),(1114,4612172457219889520669),(1115,1121529914053034197),(1116,106114684551325),(1117,104576695564619044209549341),(1118,1630433372470599754),(1119,846779546028187787),(1120,9298276039462093471922),(1121,1094477526070411307),(1122,134156726722611),(1124,9150449852305653301398),(1125,2040049),(1126,1878069771875614780),(1127,1292601820317450300),(1128,1058449279075721355),(1131,16175161520),(1132,7158129430352400441490),(1135,106115422879904),(1136,132504104689824),(1137,9335174018564219273410),(1139,12765709898993713274909),(1140,9335169527061367455956),(1141,133605830836371),(1142,16175169725),(1143,12765628834750780817487),(1144,1139532215182966941),(1146,139104060407985),(1147,139104396083420),(1148,1441187618913452057),(1149,1085473625686147217),(1150,16711958729),(1151,133606837936329),(1152,132506721984657),(1153,15772180667),(1154,139103993028762),(1155,1094477526137757862),(1156,297140974715023048830643142690),(1158,1121502422705299632),(1159,132506990420113),(1160,127558516916398),(1161,1139544862318362829),(1162,8929061901822569136274),(1163,136905573728345),(1164,136903761952962),(1166,1121502421899804825),(1167,139103993299146),(1168,1121523865061171353),(1169,11806479192865622130720),(1170,11806479192865622065184),(1171,139103993299131),(1172,264946977058585738679398146062),(1173,1089974476467519658),(1174,247605539200129039993695125514),(1175,842273746773524627),(1177,16912613500),(1178,139103993299101),(1179,136905573990601),(1180,75264524164654729448087584),(1181,10551785325185745502233),(1182,1094478076094898330),(1183,129206173786266),(1185,106115422945456),(1186,16175161489),(1188,1288112508703596558),(1189,121509726724252),(1190,1121502422705299616),(1191,15975290227836303171606),(1192,63140865398124028405534716076866871362),(1193,136905506963669),(1194,16174817440),(1195,1562766114872803342),(1196,27808651491856696255627278),(1197,9187564040476863873177),(1198,1630397080533745738),(1199,73449401725068866288173190),(1200,27808651491857247890653210),(1202,2535566147130843000300927109513230),(1203,819746951604134034),(1204,139104597016753),(1205,136905372139671),(1206,138554908754137),(1207,136355549880537),(1208,12765561280206010277917),(1209,1121524414548639938),(1210,124256626532487),(1211,846779546028163211),(1212,131953609793590),(1213,10470162460),(1214,8855491083460598423584),(1215,1116992773347090489),(1216,133606435012778),(1217,869290946491195534),(1218,1445681871819456526),(1219,126039482375444899868139551),(1220,11806479223652350337056),(1221,122407096840658888262115334),(1222,122105197422654854925770786),(1224,3357703783264471457818),(1225,792729752825897095),(1226,1058449279075868826),(1227,132502896590990),(1228,11745411214),(1230,129207784259722),(1231,106113610784913),(1232,1094478076094660755),(1233,8117414157133615882380),(1234,8596975459854200217740),(1235,16980345009),(1236,103366643761299),(1237,990879889489084564),(1238,94905289007702009469853725),(1239,10551947455322220896270),(1240,132506990420143),(1241,7158165463547868733606),(1242,8966135548799832473746),(1243,101167352111254),(1244,132506721845419),(1245,1017922379652120710),(1247,16107372568),(1249,1139544860371943580),(1250,37783101309035418944249882),(1251,6862837375892594237487),(1252,132504104689848),(1253,15167774855),(1254,136905372745894),(1256,129207784546474),(1257,12885827648),(1258,79170139185167),(1259,9664061455),(1260,131954280882240),(1261,16107700288),(1262,130303940485286),(1263,1966110),(1265,102265051004955),(1266,1585335794216992797),(1267,160949132097932079029763121166),(1268,132506923581610),(1269,7084342434813826048031),(1270,139101174431919),(1271,13577668391508340703279),(1272,1058470169796755610),(1273,105557411618831),(1274,103915661418662),(1275,131951194357894),(1276,16106774558),(1277,102264245706810),(1278,12483428410),(1279,7158183480145401471146),(1280,873801694353686703),(1281,132506789003294),(1282,9335169523210190807223),(1283,79172421148702),(1284,105560700092433),(1285,1135043461848514738),(1286,132502963740814),(1287,12886081600),(1288,9298239962829606625341),(1289,1116998273120755879),(1290,1139543759182545066),(1291,16241278993),(1292,1117024657036926993),(1293,16980517039),(1295,139103993348271),(1296,9298276039463636787383),(1297,134702188167317),(1298,16106864719),(1299,1966170),(1300,1116978479696125980),(1301,136349643128921),(1302,837755298839748666),(1304,1966224),(1305,128652524994639),(1306,1179738),(1308,16912711773),(1309,1585335794216992785),(1310,1139547611231781052),(1311,1053911039865626654),(1312,96768768532615),(1313,132506923581615),(1314,15906234534),(1315,1139516821147680944),(1316,136905372827824),(1317,9664323614),(1318,1179678),(1319,16241836062),(1320,12765628834750780792858),(1321,85772310036623),(1322,15771574302),(1323,37782916841612276182507549),(1324,132502963740838),(1326,13356005721448725102634),(1327,7158129430351393734795),(1328,136355549823142),(1329,13355924648408021327914),(1330,16980517040),(1331,85772310077578),(1332,128103306305670),(1333,101167352135833),(1334,9003105586046356086940),(1335,9298276039463032807607),(1336,139104395952316),(1337,1139547061408899260),(1338,139104127246514),(1339,106115422945455),(1340,138554908754131),(1341,1116978477884440669),(1342,873801142584434822),(1343,1012654900665982928595003260938),(1344,1085463728873414798),(1345,102815746990234),(1346,8670811983992216232071),(1347,1094478076094898346),(1348,1094477526137757831),(1350,102816283967549),(1351,9298262511619103187123),(1352,102816284008587),(1353,103915594236043),(1354,1139547061408465073),(1355,101167352135827),(1356,101167352037511),(1358,1135044011537268920),(1359,9187577545776577298584),(1361,85765866643483),(1362,10552240204141474078734),(1363,136905574195384),(1364,85768014356507),(1365,1139516821147631786),(1366,1139544861982597307),(1367,1121528813534494894),(1368,56221544654215406439940154),(1369,6862891406993494630427),(1370,225322920576877649162462814222),(1371,32342123247851515010080785),(1372,166582186344480),(1373,133051376934940),(1374,16644980826),(1375,12322780866295170981919),(1376,11806425149670160719904),(1377,11806208974138932191257),(1378,23878056036510077672480790),(1379,10588994098295986184221),(1380,4612231004564196950045),(1381,1094478076094898315),(1382,1099011913835569335),(1383,106115489857681),(1384,1139543212648046737),(1385,15906300079),(1387,86441553675605619815735313),(1388,1950094376806318105),(1389,14942425704639981224002),(1390,1441218405574606873),(1391,123617277192009961460531234),(1392,15053106169082238533698),(1393,10552217703737335218207),(1394,12766061180315008196639),(1397,54104042406539498086547487),(1398,53198492145332897390362760),(1399,96216797290539),(1401,136905372663992),(1403,96768768655375),(1405,1711436585662898236),(1409,2170445636063934371261629612638225),(1412,1558295504352665629),(1413,1139547611097555120),(1414,11584825526706189361181),(1415,1139547611231649980),(1417,139104396075184),(1418,9335137999113586016450),(1419,1360184397399375886),(1420,122406174417886809864421391),(1422,97025262704693799339647007),(1423,20771215905378286088261154794421739554),(1424,104576031414278396255363103),(1425,132506990272657),(1426,297140067504077441804152619062),(1427,15772238001),(1429,873799495061995695),(1433,86441553765684210439553055),(1434,86444985328445285539766286),(1435,136905372704973),(1439,15906332826),(1441,133057014022223),(1442,702630266581557309),(1443,131957099675727),(1444,136905372328081),(1446,1135044010932404303),(1447,616531922628467380623447130144),(1449,16712081597),(1450,5050919192071418194596485023629344),(1453,106115422945434),(1454,16241524850),(1455,995398333932773533),(1456,9298262516566905512115),(1457,102816082436238),(1458,16912449649),(1459,16913399932),(1460,16980517009),(1461,139100771729547),(1466,136128068075627420567365118791552516448262),(1468,15839133840),(1469,139104395952315),(1470,136355548954703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4c146c95b13b1 0x129c44789d88593 0x1b4c1ed82c9082e 0xb2600a87d3002a) (w 0x5436983db0519 0xbbe00a87d3051b 0x43c35c8b3f0d11 0xdcc43a88970db6)) (q (w 0xd261f883470b56 0x12742478a8d09bd 0x6c40da888f0d72 0x17e442e84490db6) (w 0x10441ed83490b9a 0x19843e983f1068e 0xbbc20b86d50da6 0x1a2c36c82c90dc2))) (q (q (w 0x12ec36e42c9802a 0x1a8c164828d082a 0x220c4e8428d802a 0x5414687d28593) (w 0xbbe0af8644851b 0x31a1a4c1b51121 0xcb408380d90c9a 0x17041ed80e10142)) (q (w 0x1912063c3df052e 0x31c01040d987e6 0x57c28c40218142 0x1b4401480208143) (w 0x1b6a010c28d002a 0x2192014c3730502 0xa436940c787e6 0x97a140c0150053)))) (q (q (q (w 0x1e541a4435b88aa 0x29bc50586b90456 0x6d42e5889686bb 0xae40f0847a86bf) (w 0x7d40f981b10406 0x20dc1ad844286f7 0x108c4ec837b0a8e 0x1ae411b840b0332)) (q (w 0x1f441ae841106be 0x27cc36a834707e2 0x8414680e10cc2 0xa0437086d30d16) (w 0x1f42140c0150db2 0x2421adc0150042 0x2762048c41508ca 0x21d21aec41513d2))) (q (q (w 0x16f42b383430b56 0xd740d881d7055e 0x282c35c822b0246 0x1b5404886e11442) (w 0xa341ad84150cc2 0x5436982810042 0x863ce84da802b 0x28c2048c12b0f3d)) (q (w 0x2944336428182fe 0xd6e1718a72851b 0xd760af811502a5 0x2932049c2990125) (w 0x1aa21bdc10f02a6 0x12dc25d86b50126 0x256c5a14093802a 0x105c25c873107b6))))) (q (q (q (q (w 0x24e04987090d66 0x31c0af81ed0b59 0x18621cdc08103db 0xf2e362866d15ae) (w 0xf7e3338ad70c25 0x19b4327808106b9 0x2a921aec6c50e0a 0x19a4325808102be)) (q (w 0x28c21fbc6c10e02 0x88c53243f98442 0xf0a1fec01507f7 0x52200c0db071a) (w 0xfe417e445b85c6 0x116e1fe801508b6 0x116a11fc23f0e2d 0xff600a83fd0502))) (q (q (w 0x116e0af81650c01 0x1cd432a89ad0e2d 0x41a24fc6cb0e4e 0x1eba250c3bf076a) (w 0xfdc1ae849f10ca 0x16c429585070f22 0x255400a44c38b76 0x13d632d82f889cb)) (q (w 0x142600a82990446 0x1a82286c9af07ed 0x103c25c84c10ad2 0x1e5c3de85b1093e) (w 0xffc28685230e6e 0x1424499897b0f8e 0x5640bd817f13ae 0xff4054801509ca)))) (q (q (q (w 0xbec0ec891c87ff 0x19d2272c0150532 0x6d439145098bc2 0xfe445c45218d8e) (w 0xa9c26187c68a6b 0x130426f86b68987 0x1e5c3de849f0972 0x264035850d0a46)) (q (w 0x103c17e82c103be 0x1f1c153815f0986 0x14d451c8a310442 0xffc054801509ca) (w 0x1d9433a449f87fa 0xa0424f44c38d9a 0x521ffc01507fe 0xa644a1449f91c2))) (q (q (w 0x1adc25c873489cb 0x12741d9844a8a6b 0x11b4473881f0706 0x11f43ed87bd08aa) (w 0x14d411f89af0a46 0x3ec20487c7054e 0x139441e89430206 0x275c111817b02b2)) (q (w 0x2a400a849f02fe 0x24e1ff83fd0126 0xffc00a83f911bd 0x5404982810126) (w 0x24c14984f48127 0x5b43014281802a 0x88c140416d88b6 0x20432f4281802a)))))) (q (q (q (q (q (w 0x5fc3d243b38d7e 0x24e00a80930526 0x28c21fec9c70d8d 0x21ba049c2810126) (w 0x88c589428182be 0x3de07b865c87ff 0x2a94225c50d0c85 0x88c46b809288b7)) (q (w 0x8c04e449f802a 0x1ffc04c80510112 0x24c0bf82fd03be 0x127c5184023802a) (w 0x127c00a83f90046 0x8e25c86ca802b 0xb5456740938d42 0xe74165819a813b))) (q (q (w 0x1bc432886c70337 0xfe6397867f0e36 0x1c3c33e86e70335 0x66e360864b0e32) (w 0x1b6a098c7970261 0x18aa24fc63302ea 0x1892272c16702c6 0x189227ac16702ea)) (q (w 0x18b431786291666 0x1ac425c872c8a1b 0x58c11085fe8a7b 0x16c09a453f82ca) (w 0x16741c48319072e 0x1d427b80050a16 0x4d6110818080b7 0xe5e17c831985f6)))) (q (q (q (w 0x13de0b1815f0c45 0x13dc312816b0c75 0xbe4113818089ef 0x88417c450b85f6) (w 0x131c23a81ee8acb 0x15342e385eb0822 0x126c0d8849d0332 0x16ec2d885b50706)) (q (w 0x8dc5438a6d0816 0x1c24064840f10f2 0x1c0425b851907e6 0x1c1c324870b0e0a) (w 0x2da40c0447592fa 0xf3c38544c791c2 0x1d041b985698c5a 0x43c26384750ad7))) (q (q (w 0x79c00a875f140a 0x2b5c02d447584ee 0x16ec295851f135e 0x32c066840f10f2) (w 0x1c0428c83f3096e 0x1b8c324870b13c6 0x1d7202dc6bf0cf6 0x1cdc2d8840f06e6)) (q (w 0x26fc02d808108b6 0x18b2263c1e7002a 0x16e0f3801500b6 0x16c420783eb14e1) (w 0x16c040845b0e6e 0x144c42544c7898e 0x18c456885fe8a27 0xdd43a08513079e))))) (q (q (q (q (w 0x1f6c51580c706e6 0x15a4040845b0a46 0x5423a84c71452 0xe5a22dc2e303ce) (w 0x116c0f38475802a 0xa541cb445b85c6 0x79c00a845b05c6 0x2814087828c88b7)) (q (w 0xa32263c2e30ebe 0x131c32f811d14aa 0xfcc20785b10f22 0xa5433983cf0cd2) (w 0x27e2146c6250cce 0x199c17180150a16 0x5422d863b051a 0x79c00a84f703ce))) (q (q (w 0x116e0be8a30851b 0x1852263c17d159d 0x28c2285c60b1666 0xfec1728513898e) (w 0x15be1e786ca87f7 0x28ac2b4850d1666 0x18c41e787268a1b 0xa361fd828c8aef)) (q (w 0x15342958b3503e5 0x187c1e785fe87f7 0x1656207856906ea 0x180a014c28d0051) (w 0x131c285428d898e 0x16ec2958375051a 0xdd426383408a17 0x16d628585a3881e)))) (q (q (q (w 0x103c2dec3f10e19 0x131c1ef87370b62 0x1cd22dac5b50d7e 0x16522dfc639079e) (w 0x16fc1f884c70a16 0x79c00a85b50ad2 0x29541ae450b852a 0x2ccc52885b58ce6)) (q (w 0x1e442dd852b1552 0xecc22545c18b62 0x16c333444b8cbe 0x16ec295844b0b82) (w 0x112a02dca39081e 0x17062dd85c10a56 0x17ec295850d0b69 0xb2c45a84e1068e))) (q (q (w 0x18a2286c5691452 0x243c3a0456f8ade 0x14342ca837308aa 0x542b785690b82) (w 0x79c00a85bf03ce 0x142c02dc05b1472 0x131c30a450b852a 0x1436285870106ea)) (q (w 0x103c2dd852b07ed 0x5451583f79472 0x14341fb45b583ce 0x79c00a850b1456) (w 0xa3431d43f7852a 0x14fc312816b02e6 0xfdc146c15905fa 0xf2a1fbc1e7002a))))))) (q (q (q (q (q (q (w 0xfec339876b14aa 0x14ac2a681e713aa 0xf7c35f43cb8b76 0xf2e2dd852b0796) (w 0x103c1efc3f11265 0x1652286c3cb0a17 0x14342df83cb07e2 0x29321e5c1e7002a)) (q (w 0x16ec10189d707f6 0x28c421b87488a1b 0x143429fc50b078a 0x28d21e5c2030796) (w 0x5f41e582fb02fa 0xfdc17c82fb02b2 0x66e51c819a8797 0xbec17c83cb0269))) (q (q (w 0xf2e0f3801507ee 0x16fa1fbc5651469 0x14fc286c59507e2 0x14fe0f380150a16) (w 0xfdc29f817d072d 0xe5e17d81e7002a 0x103c51a84c71471 0xa540f380151456)) (q (w 0x143428543f7872e 0xfc42d1870c8a17 0x2bb2286c40f1052 0x78c28d89a914d2) (w 0x240423e8b3f03ae 0x15a41b987410442 0xfdc285850d098e 0xa541e581e7002a)))) (q (q (q (w 0x5f423a4397872e 0x4a1fbc1e705f6 0x4ac33281991532 0x2d6c1fd81f3046a) (w 0xfdc4eb81810f96 0xbec2a681e7002a 0x2af217dc2f90406 0x1c2a1fbc2bb046e)) (q (w 0xdec229427984f2 0xf2c1cb85bb0a56 0x1c021bdc4c713ae 0x19a40a983fb8102) (w 0xa5429583f7021e 0xf2c1cb85bb05f6 0xaec11b8aba87ef 0x54c4d7810f0caa))) (q (q (w 0xe241c884b488a7 0x1c2c13c84b7159a 0x32c27e859f0706 0x1b8c2b4851911ce) (w 0x1924386862d0cf6 0x114c040807500f6 0x298a229c1e7002a 0x29bc33681b10822)) (q (w 0x12dc3388a55150e 0xfdc22986670ce6 0x171c3c8852b06f6 0x16ec17d82950b62) (w 0x5414683cb072e 0x11f44ef428d83ce 0x764170819b05f7 0x13f20cdc28d03c2))))) (q (q (q (q (w 0x161c03a807b014a 0xf243b2839d0502 0x1b8c35f8649017a 0x1c34381862d0cf6) (w 0x277c1fc837306f2 0x54207833708fa 0xd7205ec82903ce 0xf9c0da83430ffe)) (q (w 0x1e442258aa9055a 0x16ec2d8852b0a0e 0x7840cd8829017a 0xa3416082e103b2) (w 0xb8402d85b4817b 0xb5414680bd00b7 0xb5402d40bd851a 0x16e14680bd052a))) (q (q (w 0x5402d82e109ed 0x1d0202dc28d03ce 0x15ac20740bd86e6 0x5940b986248337) (w 0x180c0b185fe82e7 0xb84289417382e6 0x18cc0b586508503 0x1c3409c84e0851b)) (q (w 0xdee1f886d486bb 0xdd436d89450c19 0x1f6c52883730db2 0x48c1f88b330a46) (w 0x1b8435c86d50da6 0x79c00a866109ca 0x1b821cbc02900b6 0x169c528437b86f6)))) (q (q (q (w 0x43c1fbc1530797 0x97c4a28b3f0db2 0xdcc1ba86db0c1a 0xdec36a86d313e6) (w 0x79c00a866109ca 0xa61cb802900b6 0x50c0a483af0189 0x97e0be88fa80b7)) (q (w 0x18721bdc2eb0051 0x76c0a543979202 0x28ea1d7c2e105f2 0x142c1a087191456) (w 0x130c38c43418b2a 0x1b34091871887f3 0x114e0be899e8897 0x1c7c39a839d0ca9))) (q (q (w 0x11d636586f90d06 0x1ca2261c4b70e55 0x1cb2263c6cd036a 0x48c38044c38986) (w 0x5540a880810766 0x143651686c08a17 0x1b02289c7a31299 0x2a9428cc643022e)) (q (w 0x12dc31b453f82a6 0x167e11082fe8acb 0x168e32a815f08e9 0x16d643787430c95) (w 0x1c4a2e0c77b03e1 0x20d432445cb907e 0x1f8a2e9c64b0c9e 0x79c10745e185c2)))))) (q (q (q (q (q (w 0xd6e240835a841f 0x302059c0b50165 0x62c49640c1813e 0xe760af839c8bf3) (w 0x1252129c44104a5 0x89421e4601882a 0x18f60b78884887b 0xbf233bc11d1321)) (q (w 0xb64543868583a2 0x1bae18684948d5b 0x6d4290820b0c31 0x1c8608e88008417) (w 0x29823a4c2350025 0x240c4ff474f8342 0x1fbc59547518392 0xfc420747578342))) (q (q (w 0x1d8617087b68ebf 0x1d8e0d089f505f9 0x68452c476b842a 0x2a43d1c21d0f2b) (w 0xaac46289708f5f 0xbe23dbc5610f22 0x1f4617087c3842a 0x1c823f0c2cb1619)) (q (w 0x19b431d866907ea 0xdec05443f58cbe 0xfd61fa866e8e43 0x26ba3f1c52b15c5) (w 0x1b04321860b00de 0x14ec000819c80df 0x60c6852d0aa6 0x420c841d0aa9)))) (q (q (q (w 0xab40fa82450352 0x60da87690692 0x149c3cb88370a92 0x27ea0c6c1230a46) (w 0x9ac55841a982fe 0x2942122c0e501c6 0x1bc32f4419823a 0x2040c68b3280df)) (q (w 0xbf43568a94883b 0x8d454b453b85b2 0x1fce11c8a968d5b 0x139627284f50cc1) (w 0x4fe04d813f012d 0x2ee13a80bb1229 0x7043fdc2dd0579 0x191409480908fff))) (q (q (w 0x2052048c66102be 0xafc15d81b10582 0x204e3a482ba9013 0x20562dd857b0eb5) (w 0x1262177c2ef0cc1 0x85c51848198716 0x20a6071892e903f 0x18ea06cc0d90da9)) (q (w 0xbbe177816f02ce 0x20ae36981670ccd 0x4a441ac1670b09 0x1e7a048c2ef0122) (w 0xb142874835906a 0x212e3db85709083 0x412429c3b10295 0x20c5404863830a))))) (q (q (q (q (w 0xfc4163888690eb 0x204e4bb88129107 0x126a442c989163d 0x199a05cc0b70172) (w 0x242445c66d14a2 0x1012048c2ef0256 0x1d4c155489190a2 0x1d4e2bc856705e2)) (q (w 0x190a449c1bb0401 0x119c228489585a2 0x12ac40c44678386 0x1ed610a87b49137) (w 0x223245cc23911d5 0x1afa463c3210612 0x1f8633386490fc2 0x158a469c0cf0c61))) (q (q (w 0x5c43194563858a 0x444da41718c36 0x14d246ac30f061a 0x1a8a46dc2a70596) (w 0x20043584285850a 0x200635b86af0c82 0x1ca43868a510e31 0x172e2e5871091bb)) (q (w 0x1cdc3888b330e09 0xbcc3be8571036a 0x1b8422b8a568efb 0x191436a86d90da6) (w 0x275c05448df8db6 0x1fdc42a879a91c3 0x32407285850bae 0x2044c180a88baf)))) (q (q (q (w 0x281c33748e580d6 0x23ce25c872691d7 0x169c47dc12307c9 0x225c50149018e86) (w 0x48c4514903868e 0x1e44481866d0c32 0x16542dd85b10a56 0x2adc3094595847e)) (q (w 0x240e33387050e02 0x1aba485c0cf10a9 0x59c3e948f391e6 0x246e0b386d8921f) (w 0x154a48ec1670da9 0x6bc121825d014a 0x249417887430556 0x17ec2bd852b0a0e))) (q (q (w 0x1b4c09182c706ba 0x90e33387030e02 0xd764ec816713f1 0x8a2a9c91d0cd1) (w 0x2942011c6a11196 0x2aa44b0491d8f22 0x56c330492d868e 0x188a0adc6450c56)) (q (w 0x1a644ec493182c2 0x1c6c1ca89088d33 0x20fc57d81af0cfe 0x2506163824d1246) (w 0x1b6c41f845710b5 0xd1c1f186991282 0x1e442dd857b14a2 0x16cc3de85b10b8e)))))))) (q (q (q (q (q (q (q (w 0xb1c2e54699881e 0xdcc24f485b8daa 0x1c344158242893f 0x1c4c590866e8487) (w 0x251e03885449283 0x1ca3d9c4b90f65 0x1b5430a81b5058e 0x6d4496494d8e22)) (q (w 0x1cc091860292ab 0x6d41a382c712c2 0x1d942d3889692b7 0x169e1a3895b0cc2) (w 0x48c16382070ef9 0x169c33686d90c32 0x1cea2d3c94d13ae 0x1ca39dcac3019e))) (q (q (w 0x240a039c615036a 0x169c3698613040e 0x221c38545a782ee 0x148c451861e8efb) (w 0xb1c3be8987110e 0x1f1c507823f0246 0x261c501494d82ee 0x25324adc9250ae6)) (q (w 0x29624a6c3eb1196 0x169c05481a10432 0x248a2d3c94d07d6 0x4ee09d89870ae6) (w 0x221c2f9891d0e4d 0x11f4091845509c2 0x256c3e3813b0406 0xb1c1f588691196)))) (q (q (q (w 0x220e44186728277 0x1df459989870a45 0x1e52441c2c71106 0x220c0548795843e) (w 0x169c09d83eb1196 0x221c49c87168277 0x4ee1f582c70276 0x115426d84c104a1)) (q (w 0xdbc1b8821f08fa 0x17cc599840f0152 0x16b43c8852b0b62 0x198436c812314a2) (w 0x1b5c36a86d30d9e 0x169c24183eb0276 0x130650188688277 0x9d404282390025))) (q (q (w 0x6840ff804f10d3 0x87c260888381c2 0x4ec2d384e5002a 0x138410f88048983) (w 0x1e440da85f30152 0x48c1a38a5112c2 0x169c26083eb1236 0x1306163813b1056)) (q (w 0x87c42f88830fa5 0x613080009107 0x2a44f9834912b2 0x139436c84831106) (w 0x15341a386610246 0x16a441885ad0a0e 0x20ac330812314a2 0x169c26083eb0db2))))) (q (q (q (q (w 0x4ee09d85530276 0x227c20a83651121 0x1eba09dc13b0983 0x12e435485a786f6) (w 0x97c30447af8e16 0x114c30f425f85c2 0x12e42d3825e9107 0x10243d783751106)) (q (w 0x87448180a884bf 0x97a3d7c203044e 0x14d209dc13b1196 0x2a410f88cb0fb2) (w 0x14ac1fc8b3300d6 0x188415188dd0b5a 0x48c370816706ea 0xfac38686750e32))) (q (q (w 0x14d212fc13b0982 0x232c12f813b0b4e 0x97e24182428277 0x2df229ec3730a79) (w 0x97c4fc8167110e 0x4ec4ed83eb058e 0x2a422d876a84bf 0x66a310c7b106f6)) (q (w 0x16c43b5815902f6 0x25041bd87910152 0x1b86310853d06e6 0x2a43b5817d1465) (w 0x188429e86e106f6 0x97c09d83eb0812 0x188616389da84bf 0x10d212fc4c104bd)))) (q (q (q (w 0x1e441f186e186e2 0x6bc484476b8ae2 0x1dac4918925049a 0x11641a386990732) (w 0x1b820d7c4e109be 0xf8c1ccc39306de 0x1a640d785f30f22 0x29415541af868e)) (q (w 0x148c3a181af0a0e 0x48c4c381670b5a 0x19fc38d866f1282 0x2d1c1b986db0906) (w 0xfac26086210486 0x97c25f813b0906 0x6be05a85ee814b 0x8622b802114a1))) (q (q (w 0x2692121c1310a45 0x108424a425f86ce 0x29445a3445989a2 0x188651f866e8bdf) (w 0x29409d82810811 0xa064538248814b 0x29609d80a5144d 0x1c3409d83730e5d)) (q (w 0x57449840a5814a 0x1a66477866c8277 0x1252370c17b0ec1 0x2504391476b8992) (w 0x59c43b88969107 0x2246370801490ef 0x8fc153841911e5 0xb144b044198f22)))))) (q (q (q (q (q (w 0x25fc162880a91df 0x202e15387d30832 0x193c39388410c61 0x66c2d8879114a2) (w 0x1a6647d86989083 0x2a92481c90f0f8d 0x1d4c3df821915ee 0x18b400a80e10342)) (q (w 0x199c3d882c50a1e 0x2426369870b0c92 0x16ac31280e10ea5 0x1f1c1628a510a1e) (w 0x18ec33086730cda 0x2bbc179490f9552 0x15c400a892d00d6 0x106440582c503da))) (q (q (w 0x106615387d311e6 0x143c31887950029 0x193c3938619058a 0x6843fa8a589017) (w 0x16b405489b70af6 0x2154528841d0192 0x2aa41ba84831016 0x87c0ff47f584aa)) (q (w 0x2a403581a11017 0x1914306802903da 0xdd420c87f50db2 0x2aa41f58909121e) (w 0x123c42582f08833 0x26dc3a7827504ee 0x18b400a80e10342 0x19243d882c50a1e)))) (q (q (q (w 0x1fd655486d30e16 0x2b4c3a3873f09d5 0x1d3c13a848f1097 0x242600a80e10342) (w 0x14f4484884113b1 0x2941f584190fea 0x87c3cc44199552 0x210611286028feb)) (q (w 0xe0c2dd87e30785 0x1f8e0918879081e 0x5448484390fc9 0x23c419987e30ad2) (w 0x21e61f586670f62 0x189422483cf1141 0x10440548015036a 0xccc21c85d10fca))) (q (q (w 0x19b43e388f1068e 0x20e2487c3eb0ce6 0x20c447885d1117a 0x23cc1a38a510b52) (w 0x15da45ec12307d6 0x1f940548015083a 0x120c19984390fc6 0xfac48788bd04aa)) (q (w 0x14f448480bc8aef 0xccc2bb89f90fc6 0x106443c83eb11e2 0x242429e40bd814a) (w 0x139447880150fea 0x2f4415817705de 0x1e5448440bd814a 0x1854317823f002a))))) (q (q (q (q (w 0x192c16283750a1e 0x2ae40fa45778e2e 0x6640da80811456 0x1f9421680a9002a) (w 0x1e5421c8a248f2b 0x15dc478823f0666 0x1b5438886690aa6 0x2941f580bd0e02)) (q (w 0xd942fa8406817b 0x2942a9c89f082a 0xe601c80a48fc7 0xc9c4a540bd817a) (w 0xefc0d787888feb 0x1d1c0fd80148f13 0xe844e1829b03b2 0x92421184210786))) (q (q (w 0x116622c83c28493 0x270c0ec825f1461 0x60c22c83a1080e 0x134421b8249052e) (w 0xa8c3e48789094e 0x2f425384d1003a 0x6d42ef401d814a 0x92629e87b0817b)) (q (w 0x97e34c812312ad 0x108421389dd08f5 0x226c11e80b50786 0x8742f8840710a2) (w 0x1ec41cd87c68e8f 0x8fc1cdc8f3054e 0x1d1e15187470152 0x8740b680150b29)))) (q (q (q (w 0x17c423c82270f5e 0x1d1c1d0840706ca 0x154c052801d07d6 0x2992113c249014a) (w 0x29400e8479843a 0x10b401881a68b2b 0x23c421c83330786 0x204000825e8e8f)) (q (w 0x23cc3e383490246 0x16a42a685071062 0xe0c3d886990b5a 0xfac2ca80a90e8e) (w 0x8fc11380a50906 0x5642ab81728003 0x1ee22cac19b04bf 0x1e442d8859502f6))) (q (q (w 0x1ec43e38347112e 0x203a34cc2e511e6 0xb9434c801508b6 0x89c1f58001144e) (w 0x922000c0a5003a 0x7400080a507fe 0x89e55482aa8003 0x14ac0d088e51549)) (q (w 0x1a6610a87d887ff 0x1e444458aa500d6 0x66c2dd85b10a56 0xf9a3a3caa904be) (w 0x16c43c887b701a6 0xb0427384f70336 0x34e1f58aa90e8e 0x18523a3c29313d9))))))) (q (q (q (q (q (q (w 0x66c1ba85bb07fe 0x34c380866909ee 0x2a2069c3eb0e8e 0xbac06983ff8052) (w 0x7400085a70aa6 0x11e439040d3814a 0x11e6052801d0002 0x1e442d3c3731105)) (q (w 0x97c43c85950b62 0xb94000886107d6 0x29423c801d01a6 0x400e82eb07fe) (w 0x623c8a270072 0xcb41d087890785 0x28f41b2843b0842 0x1f24268828105c6))) (q (q (w 0xa8c00e8001094e 0x3743694001814a 0x80c089842c803b 0x1dc419f83390ba2) (w 0x1ec40da834711e2 0x2a201cc0a911e6 0xa3c3f2840f102a 0x1c2c383862d02ea)) (q (w 0x154c20c40d38da6 0x1b5206ec2ef014a 0xfac06e87010aee 0x1f9405440dd814a) (w 0x97e43387708227 0x97c12485a701a5 0x103c2d88791067e 0x100c1ec83c509ca)))) (q (q (q (w 0x41db80dd11e2 0x23c444083eb014a 0x34e00080a501ba 0x3763c084030aa5) (w 0x1dc212fc88111e1 0xf840698015043a 0xa0600083a70fea 0xa0400a87470491)) (q (w 0xe9c05287f507c2 0xe2140c0d30002 0x1ff410e80a90052 0x29406988f105d6) (w 0x44a01cc0010502 0xce401c82490052 0x414088f1067e 0xe605280d305d6))) (q (q (w 0x29401c825f0fc6 0x1e5411f40398002 0xce4317866902c6 0x100c47883d9067e) (w 0x1c041f587110502 0x34e01c80a50002 0x1c0406980dd1449 0xe600080a50072)) (q (w 0xe41d38b37080d 0x127c00e40d38002 0x23141f2401d881e 0x16ec2838aa9044e) (w 0x7206ec5b10f22 0xf6c1e280dd0d12 0x270c160840706ca 0x401c84a7074e))))) (q (q (q (q (w 0x270c17183eb014a 0xe405284a7074e 0x2cac054401d8002 0x34c389820901bb) (w 0x23e413b827f0d56 0x103c10185bb0af6 0xf141f586d50f9e 0x129c1d389c30582)) (q (w 0x18bc325816b014a 0x401c801d07b6 0x34c2408a2481a7 0x29401c801d0e02) (w 0xe41eb80a511e2 0xc9420340018002 0xc94202401d8646 0xf1443b40398646))) (q (q (w 0x1b4441a85d70786 0x3c184830d0016 0x1bbc1a386650022 0x1652052c6e50dd2) (w 0xdec43080a91362 0x29443c880a50b62 0x139c253844d0dde 0x48c00e803909c6)) (q (w 0x1b9446a84950cca 0xc3c186830b0dd2 0x61f582a30002 0x182c00ec1171605) (w 0x1afc36286430cbe 0x18940b4863a814b 0x1c32069c15b0276 0x6c42e04113968a)))) (q (q (q (w 0x5a6147862e82b7 0x195c39488650ce9 0x45c49d416b8e1a 0x197c563806e844f) (w 0x1be36086cd0c86 0x97e32488e70ccd 0xd1c32788e70cd9 0x199a140c3e304be)) (q (w 0x2b02151c649135e 0xdac4b243238ab2 0x136a19cc7230cde 0x6ec15e433f8272) (w 0xf6609e814107af 0xa8459543ff93fa 0x5e410f83d90126 0x22fc4af43d987fe))) (q (q (w 0x102400083d88833 0x540c343d99196 0x2634066898a889b 0x14ac17a850b02a6) (w 0xb3c20785bb0af6 0x1b2c443856f051e 0x1ae432f83b30c52 0x11e633c86c30d76)) (q (w 0x5e423c813d0b41 0x56400083eb089a 0xf6405484091196 0x1b0449e823e87b3) (w 0x50400088cb07b2 0x14d21ecc409027a 0xf64366893d1196 0x10240008141027a)))))) (q (q (q (q (q (w 0x13c12288688283 0x87c0d08b2b03fe 0xdd43058023048b 0xa82011c0010d7e) (w 0x68413a890701c2 0x232c01184dd046e 0x11360d1899287b3 0x127e53e82db0831)) (q (w 0x8c1ec821f089a 0x43c0ad40238812 0x81c1608809150e 0x275c33386130efa) (w 0xf2c30c415b846e 0x187a1e5c37502a6 0x20241608207110e 0x292c1e5810f127a))) (q (q (w 0x24cc11b89d702b6 0x232c05484dd141e 0x8c00083eb13fa 0xfac00a847882b7) (w 0x436680230152 0x1db430842079196 0x18c00a805a87b3 0x43c44382c11342)) (q (w 0x2a404088f307ee 0xe64207447987d6 0x1cdc3ed85b107c6 0x5431b43998a46) (w 0x1c7c35a83990a8a 0xd1c1fb811f08f2 0x1ec43e3808111e6 0x5040ad80a90906)))) (q (q (q (w 0xfac2048023040e 0x102a011c5350fa6 0x185a0a0c1a501ca 0x56e543893d00a6) (w 0x8c1ccc14105b6 0x8e46582070812 0x5040ad82c1110d 0x232c3608717047e)) (q (w 0xfac01187190daa 0x197a011c4090002 0x8a103c6b902ce 0x8c10383991206) (w 0x8e46580010812 0x422983ff0ec1 0x2a41bd8040840f 0x42048023040e))) (q (q (w 0xa7a020c0010d96 0x17844a1813d127a 0x10416b80150446 0x232c2048023040e) (w 0x26ec018833a8047 0x81e09485828083 0xb6c1ffc8bf0832 0xe64011824888f3)) (q (w 0x420480230312 0x13761a38b468733 0x1114106834b0bf1 0x1ef412682f510ba) (w 0x16c42d9857b0b8e 0x5d413f840f0b76 0x4e438386a90c5a 0x1c0c38686d30e0a))))) (q (q (q (q (w 0xf0c0158892841b 0x11e623c83350346 0x1c3438281390889 0x11142ef8b46888b) (w 0x6c41f285a91062 0x104415d82b9021e 0x11e41c1849305b6 0xf2c525447987d6)) (q (w 0x43c100817700d6 0xf5c0dd81e5042e 0x2a1c10683ff0346 0xd941b382db0376) (w 0x11e41e283db1232 0xfac0c481e70822 0xcd40d1842e841b 0x22fc30b84188797))) (q (q (w 0x8341e5849e87ff 0xe6401180010312 0x1e3c452420d8812 0x1c1c354862d02ea) (w 0x229431844198da6 0x298c36c86af0e46 0x16c42bd85c708f3 0x6c40ac840f0b76)) (q (w 0x160c09582bd00b6 0x81a24fc3c50822 0x13741b642078256 0x15cc3de825089bb) (w 0x106441588a5079a 0x4e438386a90c5a 0x1c0c371870d0da6 0x275c29585e489cf)))) (q (q (q (w 0xf9404a85ad02ee 0x15de1f5810f027a 0x116424f83c50831 0x39c249848f0092) (w 0x268415d82bd0b06 0x139a024c15b040e 0xaee25f870706f2 0x5dc4eb85c11495)) (q (w 0x25408781b1041e 0x2d7c30882b906ce 0x13541d6848f080a 0xf0c012802b0536) (w 0x6240a082bb066a 0x120c00a80a90002 0x123454f402587d6 0x6240a08015004a))) (q (q (w 0x6c423c40258002 0x171c2f7810f057a 0x16ec2d8857b0f22 0xf1420c84e5081e) (w 0x2a40248141004a 0x8342088189002a 0x401184090732 0x40c482db07d6)) (q (w 0x1fda012c4090046 0x20fa015c12b0252 0x29f41ec40498646 0x12442bb86108647) (w 0xc401383c30706 0x272c21782bb153e 0x62424183350282 0x27c19180a907d6))))))))) (q (q (q (q (q (q (q (q (w 0xaee0c48367002a 0x19bc31980cf102d 0x14ac191c3730d62 0x1dac21443678b76) (w 0x101415d83b5076e 0xe64106802510a2 0x289c01184090002 0x4f43b040258046)) (q (w 0x272106c2d707ae 0x179215dc82d02fa 0x14ac11089d702e6 0xaf2202c5ef0b5a) (w 0xbf4202810f03a2 0xb5c1f582bb08b6 0x62410680a9035a 0x40128399144e))) (q (q (w 0x27fa011c0230812 0x9617882030582 0x6b61d083ad1599 0x2a7a011c4c10045) (w 0xecc0f6420d875a 0x2b6215dc6bf0cbe 0x18a42dd82c104fe 0xe9c1ed840f1386)) (q (w 0x190c0b783eb078a 0xe6444780d48733 0xe6625386b90d42 0x23c41d6c919126d) (w 0x24c25383990806 0xe6600086bf0046 0x352202c0010125 0x435f80230902)))) (q (q (q (w 0x3521ccc399080a 0x447886bf11fe 0x2041fb44058046 0x191449486d88813) (w 0x1db444d84068833 0x87c22681c70be2 0x1ac30f845b9502 0x1f1c34e81ed06ea)) (q (w 0x23cc1cd82a70972 0x8fc3d883990046 0x116c343439b8492 0xdd403580810c12) (w 0x1aac320865d03da 0xe6c35486af12f2 0x8a1cdc3990046 0x11e61cd845b8aa6))) (q (q (w 0x19ca012c02505e9 0x59c32e448182ce 0x6ec5228246893f 0xb7c1ff81a30796) (w 0x151429585ce848f 0xd1c31b808104a6 0x8fc47984b90f8e 0xd9c0cd44c18ba2)) (q (w 0x171c12943678982 0x1ac420785d10b62 0x189c1b98347079e 0xd9c35586b50d5e) (w 0x91c05480150f62 0xe6423c88f105be 0x13d2129c3eb0046 0xe641298247002a))))) (q (q (q (q (w 0xe64060802308f2 0x94e3e9802308f2 0xd9e16c89690b85 0x130616c85f71555) (w 0x291a273c38d0922 0xe641298223053e 0x1041e144f58046 0x123c12383330186)) (q (w 0xd9c4078b5f0922 0xb641cd88f109ea 0x2244011839904a6 0x11e2020c2530736) (w 0xe6401180410182 0x30e1d3820c8083 0x129c06182dd1385 0x28f40ee89fe8187))) (q (q (w 0x30c00a82dd0376 0x30e01180410732 0xe8422c851b01cd 0x75c34989a91386) (w 0xd9448c87c90532 0xe6406182d9155a 0x30e0118041094e 0xeb20a1c12b0285)) (q (w 0x30c4788403094e 0x1b1a020c0230082 0xaec0548373048a 0x5bc35f86c5014a) (w 0x1041f586b90c86 0x1722052c0010d82 0x11540cc82030102 0x10b43cc84110152)))) (q (q (q (w 0x174421c82451072 0x197c1ba860b0666 0x1b141a380d50d8a 0x1b0435f80a511e2) (w 0x29602080230002 0x4a061c2dd1595 0x545b582a10fe6 0x8dc2f881410432)) (q (w 0x83611b88c882df 0xf6410680e30259 0x5bc0a089090186 0x2940d68023080e) (w 0x54150416f8082 0x56c0cf8a89041b 0x29411b816f05be 0x116c0adc0410046))) (q (q (w 0x201a0b7c15b080a 0x56c0b7845b05be 0x1a5a0adc0410046 0x1e44063864305ca) (w 0x15bc0b1840f0b62 0x2a430587470c52 0xfac32f802906ea 0x26c20b7c6bf05d6)) (q (w 0x2a435f80d508be 0x5bc36282eb0052 0x1040ad80230d82 0xf841e140d58002) (w 0x22e44978293084e 0x130427386ad01c6 0x6b411b89c30fea 0x2d7c29d416f85b2)))))) (q (q (q (q (q (w 0x8dc011815b02de 0x29206ac04101aa 0x29403280230aa6 0x160a032c02301aa) (w 0xe3443d81410186 0x28f2052c4a7159a 0x229c48c836505c6 0x35425380a500ca)) (q (w 0x1eca011c0230082 0x2c00780110e9a 0x129c37d830f061a 0xc3435e8039092a) (w 0x60008023061e 0x2e25c84bb0e61 0x2c35984b70d69 0x8e07180128023))) (q (q (w 0x19ca01cc275033e 0x8ac406404188ea 0x6844db827504ee 0x296549853680cb) (w 0x1baa061c8930151 0xb5411e40d5861e 0x255432f415b85f2 0x5be33386690cda)) (q (w 0x1afc36289290c85 0x1d0c559419f8d82 0x9f43ad41ad82a2 0x204104825b0412) (w 0x91e12b872a848b 0x2c1ed829915e6 0x96e16884de84a7 0x21bc130825d1019)))) (q (q (q (w 0x194c3f581150216 0x5e45ae410b8d92 0x24ac5a98b42822b 0x1b74384810b0376) (w 0x9f6005825504a6 0x4560ac81150ce2 0x118c5248203078d 0x2bcc5578277082e)) (q (w 0x293c04082450e56 0x1c2412a81150d36 0x94c36e800b07b6 0xec4259411582b2) (w 0xaee1ed81070f82 0x4140a680630075 0xca41d882c1066a 0x12cc303881d0786))) (q (q (w 0x136424e84cb14f2 0x41600583db04ee 0x9f4082888f1685 0x5438a83f10576) (w 0x1b7400583db0e12 0x293c26c811504a6 0x2d54005410584aa 0xfc438a427d8e12)) (q (w 0x1b2402f81428577 0xb0416882c70ca6 0x1b7407a82bb04fa 0x36c2c6811504a6) (w 0x2d0a06fc10501be 0x2c1ed80df15e6 0x1de45a140df8e12 0x540df845110e2))))) (q (q (q (q (w 0x10ec20b84d109c6 0x1ccc384832711fa 0x41600583db01be 0x293c08581bb1429) (w 0x95412986dd002a 0x41447880df0e66 0x41637b80df0e66 0xcb42378b5309dd)) (q (w 0x2c37b888f095a 0xb9c16e810a822b 0x4545a1410b89de 0xf6c06f8733020a) (w 0x42a08ac7090016 0x45447e841708ca 0x1ccc08282530dba 0x37e338800b01be))) (q (q (w 0x1b7406f8167149d 0x1fc206fc25504a6 0x914040872b04b2 0x9fc06787090016) (w 0x37e06f863502c2 0x37c0548b490015 0x161a06fc255149e 0x2d0a082c3c9079a)) (q (w 0x37e5ae870901be 0x2c21b8a17072d 0x37c36e87091686 0x7ac05382648017) (w 0x248c17a8151059e 0x15ec295855d1586 0x248a053c27f019e 0x80c06e40df8e72)))) (q (q (q (w 0xbcc56082f104ee 0x42e040870881bb 0x45604b80630305 0x65a0a1c3930869) (w 0x18d20f5c2870516 0x1cc41e78245802a 0xa1c14584fe84a7 0x9f6340871d05ea)) (q (w 0x43c15dc1b11505 0x7c432986c905b3 0x1d2c4d7876702a6 0xdec36e81670e6e) (w 0x169216fc00b0d66 0x20416f857104fa 0x5431a87090e2a 0x79c1bd86dd02ce))) (q (q (w 0x2c35986f50e3a 0xdfc2a0427d8ce2 0xdec05486f71656 0x2c35986dd052a) (w 0xb960df81fa85bf 0x6845308417042a 0xdec054847305be 0xb7e00586b30dba)) (q (w 0x1b241f8812307ed 0x6fc0dd87330e4a 0x1ac31a816306b6 0xa4c38487150ce2) (w 0x68459581fb03fe 0xb7c395821d0dee 0x2c359837b0152 0x38c2c6421d8dba))))))) (q (q (q (q (q (q (w 0xd6e0418b5c85bf 0x2c35986f71655 0xb7e07282de86cb 0x95c395821f16b9) (w 0x91a1b2c36504af 0xb7c13a43679436 0x7f21bfc00b0d66 0xd6e12b81bd06b6)) (q (w 0x2d721c9c0cb09f9 0x20141284397810a 0x10341b9836f0e56 0x12fc37a871d079a) (w 0x1acc1b282970c6a 0xe661b387330016 0x103c1b88adb0979 0x1c7410b87090732))) (q (q (w 0x8740ba84bf0dea 0x15e42db85730f7a 0xa5c31a83670e66 0x21c00586b306ca) (w 0xada1cbc35b072e 0xb40fd42b7846a 0xb040dd82b70b1a 0xbc410186530d92)) (q (w 0xe5c17a88591246 0xa5c31a817504ee 0x87400586b306ca 0xe5e1ad83670e66) (w 0xe5e1cb8997048d 0xaa411581a106fd 0xb1c49185710ac2 0xe5c0d881bb0d92)))) (q (q (q (w 0x9dc1b3873306b6 0xd9414b863502ea 0x5d610e800b0d66 0x38433884e50fe1) (w 0xbac00586b30192 0x95c0fd435b843a 0x95e00586b30342 0xd960a588f10e65)) (q (w 0x2dc19d87eb058e 0x245420b82a90162 0x6fc0ea81d30d92 0x6c410e86f70376) (w 0x68413a822b04ae 0x15c42b0800b0d66 0x2dc19d83648553 0x1fac20b89230162))) (q (q (w 0x6fc0ea86c9122a 0xaa417882c10376 0x9dc12b821d0dee 0x1acc0d0827304ea) (w 0x59c33842a98016 0xaa610e82a906cb 0x1c24038821f0c39 0x80c14787f10e9e)) (q (w 0x19c431a84e5082e 0xb7c07081cb009e 0x68412b82a90192 0x2c35981750e62) (w 0x8720bac21d05d6 0xf2413e425786ca 0x9f60ba869b079a 0x19c40ba810b0d35))))) (q (q (q (q (w 0xf3c1e48b248217 0x3c4127898c8553 0x12f41478add06b6 0x5d434d821d0d02) (w 0xaa42b885250a2a 0x55439b837106de 0x95c08586710192 0x1acc07086350e12)) (q (w 0x3c638e86f50016 0x3c42c083ed0e29 0xdc41b782a9081e 0x18d437a871d0e12) (w 0x16c400586b301c2 0x32408581550e6e 0x2042078c67104ae 0x28c022801f0356))) (q (q (w 0x5540a981f303e2 0x42e125852b0a9a 0x11741f688a1088d 0x49c2ea8587068e) (w 0x49e1b7837109fa 0x7c09381210e29 0xaf439281b103ea 0xb3436487331626)) (q (w 0x1bd438e82c3059e 0x80c04084730d02 0x28c2a6810f043a 0x5d434d852b102e) (w 0x6740fa41278582 0x153404084fb008a 0x14e429588170146 0xa9415e86c8833b)))) (q (q (q (w 0x67400f81f50362 0xb04093898d09f2 0x1a0437a871d05e2 0x87410280810016) (w 0x14ac40b854d021e 0x49e38481750d36 0x2c520cecae1110d 0x674399847d0f32)) (q (w 0x87437a871d0dee 0xa4406687a6833b 0x16042af8391033a 0x1c744c684ff0a5a) (w 0x2c35986810dea 0x1a6c102820301e2 0xbb413b80a302ea 0x217c398400b843a))) (q (q (w 0x205c093800b0512 0x20410e854d0a56 0xdbc1b881750d36 0x1cca005c2030e12) (w 0x964398888514ca 0x1c7400585bb081e 0x1a6c10e86810dea 0x80c384837102ea)) (q (w 0x3c61018a648017 0x171414484a30865 0x1ccc5708adb09fe 0x1bd438e873101e2) (w 0x1a6c10284730d02 0x103c42f821d02ea 0x15e42f585b701e3 0x1c241b8800b0aea)))))) (q (q (q (q (q (w 0x16c4078400b8406 0x54c29287370bd6 0x1a6c04082030016 0x2e384837102ea) (w 0x28c00f804509f9 0x205c0a981f303e2 0x7e04087370e96 0x11656f828b0489)) (q (w 0x7c2b882f505e6 0x1c74235873315c2 0x1a6c10e86810dea 0x2c384837102ea) (w 0x1a0438e80448147 0x87417a82f302ea 0xb04277873315c2 0x87437a871d05e6))) (q (q (w 0x1a24474404587d6 0x161c57083910e66 0x28c0228571003e 0x1a0437a871d07d6) (w 0xdbc1b881750d36 0xbd200fc00b0e12 0x1f3c2dd857b0216 0x204005801f081e)) (q (w 0x1a0437a871d0e12 0x19c40ba869b043a 0x7e08a809a8017 0x1160ba827d0489) (w 0x114101885f04a5 0x2e123800b02ea 0x15ec17a810b05e5 0x15ec2a68826808b)))) (q (q (q (w 0x8741b2800a8137 0x28e0068a5e8017 0x20ca078c3f107c5 0x20c5b1410b810e) (w 0x49e16d82b6822b 0x30a0cec1a1085d 0x265a061c06b0102 0xd120d5c2191372)) (q (w 0x25fc1424205886e 0x9160878152843b 0x91e09188b10ec9 0x6b62da81ad0d81) (w 0x1cea125c2191401 0x724012425382c2 0x95e10a81fe804b 0x96622a87d70271))) (q (q (w 0x1a5a06ec57b01b9 0x94054427d85ae 0x15c43ad40259006 0xa26286819e850b) (w 0x1c1408e82090ac5 0x1afc36987070e02 0x43c1eb42918c92 0xbcc12e82c102a2)) (q (w 0xa962bd852b05ea 0x6ec16a821513fd 0xade14d84d68553 0x2612166cb530495) (w 0xb7e104875b0102 0xbb60f081dd0ea1 0x2bca1adc3f307cd 0xff21b2caa712da))))) (q (q (q (q (w 0x82e0f981f50416 0x26721adc11d06b5 0x9f400a4367882a 0x186c32886330db6) (w 0x5940af816302ce 0x4a409585ae84fb 0x71c0d0873e86ff 0x80402688128723)) (q (w 0x71c1c880070de6 0xaa21c8c1a10403 0x102c26143978de6 0x272c3f343998342) (w 0x16bc0dd840b082e 0xe6e0d08391046a 0x43c01287391145 0x265430d81710cde))) (q (q (w 0x1c1c1cd8a850e7e 0x9dc1cc82970376 0x16bc1cb86db136e 0xe440d086f3046a) (w 0x16ba012c1a104ea 0x94071c0e301ca 0x19d2012c1a10402 0x225c321417187ea)) (q (w 0x1952100c63b0c96 0x1b1a0aec6df02ba 0x144a1c8c7130246 0xb542f14397852a) (w 0xe6653b82150376 0xc0c18384430dd9 0xe8613f89e68737 0x41a1d3c0b714a5)))) (q (q (q (w 0x28c2047c109011e 0x9a411b808306ca 0xf1e10c81fa875b 0x8d4009820513ed) (w 0x25409e818287af 0x7740ed82bd09de 0x4f616e801f03a2 0x4f609e8221148d)) (q (w 0x139219cc3390e25 0xf660ac81730b3e 0x249c48288f10259 0xbcc2ac8afa87c7) (w 0xf5e07283d687eb 0x27321fec1c7078d 0x100e1368237082e 0x11441a8878115e5))) (q (q (w 0x3c20181cd08be 0x2a3a201c26907ae 0xd92202cb6110a6 0xd9613482370806) (w 0x14da1d1c3a3071d 0x100e05483d704da 0xf5c0e383ad0fcd 0x100c15987fe875b)) (q (w 0xeb605483ad07ae 0x100e13480e107b1 0x10b2203c12b0ffd 0xeec19589c30992) (w 0x25ca1ddc00f1232 0x1354256800f08de 0xf5c20383bb09ae 0x102e277826904da)))))))) (q (q (q (q (q (q (w 0x19bc39183f70e25 0x27e221ac3730867 0x4f221ac4350102 0x9a411480e114d2) (w 0x13402381e506f6 0x138c26b8007057a 0x102c13683bb09aa 0xd941d681e7080e)) (q (w 0x1ffa09ec3d704d2 0x4f61eb813d056a 0x135215ac1c103c9 0x4f41348b610772) (w 0x101e1d580c48777 0x52c0a484d501fa 0x10ba202c235080a 0x44c3c5440b8782))) (q (q (w 0xdaa21cc6670da6 0x140c4f7445986e6 0x54409c837b0a4e 0x10d433387070e1a) (w 0x32415e810f1472 0xdee54e81c10862 0xdec095805f0809 0xd941eb82370776)) (q (w 0x4f420183ad04d2 0x136c23b872e86f7 0x148c29387bd0a06 0xeec0a789de8777) (w 0x135410789d7093a 0x29a41dc82f9003e 0x79c0648015164e 0x114422a8a390862)))) (q (q (q (w 0xaf4087804d00aa 0x2a741bd81cd11a2 0xf5c0038237027a 0x100c1b283ad04d2) (w 0xe7c1d184d4827b 0xa43c588ea829f 0x21cc10789d70872 0xb540ec81df0306)) (q (w 0xf643ff8a8f0652 0xb0406484d5002a 0xeb40f3813d0566 0xee413483d706ca) (w 0x4f415882b31506 0x205c3ef8abe827b 0x1c0410483f483bf 0x9a6383870d0da6))) (q (q (w 0x7360e6882113e1 0x29202ec05d0131 0xdcc08943658342 0x19221bdc2090f5a) (w 0xdec040870d0b36 0x204219437b8412 0xf141bd870706d6 0x277c0a78a390786)) (q (w 0x8d417780a90052 0x4d20a7c237027a 0x53c1cb8943002a 0x2a742118425039a) (w 0x27c11b819904ce 0xa209ac8cb06ca 0x97a0a7c0d30a3a 0x44c3808269090a))))) (q (q (q (q (w 0x11640a942358e1a 0xa411a89df0186 0x15c439b87910016 0xa5406980a9029e) (w 0x4d41398277052e 0x8dc4658365013e 0xe643904135827a 0x8d60e4844e829f)) (q (w 0x13ac2778001095d 0x1c2a12fcad305c6 0x1d840be861f06ea 0xe54243823082fb) (w 0xfc433b878d0156 0xdbc0a142318596 0x2ae38f80ab0836 0x4dc14980ed0c6d))) (q (q (w 0x16b4064851f04e2 0x3b608e8b091202 0x1c2a14ac29314d5 0xa5431b83cd0156) (w 0x19cc020822b01da 0x195439a82cb07e2 0x2132055c14f0d96 0x95405589e50462)) (q (w 0x195408e87350596 0x19ca055c14f0d96 0x5f432a80ab02be 0x1e92055c25f0e2e) (w 0x1d8427b81590526 0xbfa076c0a902b2 0x15bc35f82930352 0x62208ec14f042a)))) (q (q (q (w 0xd0c0df845108c6 0x45c06383e70d8a 0x190c22989fa82fb 0x1e4435f865f02fa) (w 0xfc408e840f0b62 0x2a412f80ed0d9a 0x6c452e411d829e 0x10443a085bf0c62)) (q (w 0x1d3c427829303f6 0xd0c1e78b2b0342 0x20dc2d88897081e 0x1d9429187370fb6) (w 0x12dc0ba883d042a 0x2ac34c806b0f46 0x5f63d189df04be 0x5ec39b85b10681))) (q (q (w 0xfc451c83f908a6 0x1ac12f814f02fa 0x74c3d5417d8d32 0x4740be87628353) (w 0x3b605480ed042a 0x3141d283ab0785 0x43c009814b066a 0x2a940a981af0472)) (q (w 0x2cac33480010072 0x7540e9804f107a 0x14ac36081a103f6 0x1ac0ac840f0b76) (w 0x7ec51581d305fa 0x2cac0d082930d32 0x85425b8175107a 0x4760a7825f0156)))))) (q (q (q (q (q (w 0x15fc1e184070295 0xbc13a84930012 0x114c0438a411396 0xa4c25b81751472) (w 0x7ec4d981d303aa 0x6843f78257009e 0x3b408e83eb042a 0x79c0a7825f0156)) (q (w 0x2ae26f8b66805f 0xbc10a81a91219 0x20419c402f8e42 0x1c1c39786510cde) (w 0x19844f9841881db 0x6340a9411d8da6 0x2a44533414f8246 0x232c35841758f76))) (q (q (w 0x2a9c1ee829a82fb 0x63621e84a9116e 0x1c40548b630c11 0x1bca0d4c06b0102) (w 0x6ec0fe41af840a 0x804165871883cf 0x1e5c3ed82ab07ce 0x8c65518aa50a46)) (q (w 0x211a12fc13d04e5 0xc343a6429383a6 0x24f214ac0130b06 0x97c13742938526) (w 0x9be253849484bf 0xe82051c00f0145 0xbb411a42ff82c2 0xb3610282cc846b)))) (q (q (q (w 0x29a0c6c2050319 0x61408640a782c2 0x58616e84ec821b 0x1c9a102c3c104e5) (w 0x1cd432a87171176 0x29ec00e872684e7 0x1cd432a861f0e2e 0x85441982fc803b)) (q (w 0xce6026805c85db 0x1c4438080730da9 0x19844f9824680e7 0x8a1b2c6d50d72) (w 0xdcc076402381ca 0xab4560852086d7 0xdac23784ef0582 0x148c39b87970ae2))) (q (q (w 0xa441448aa3154a 0x67c32f437b93be 0x25ac4438694833f 0x1f6c3a982ad11ba) (w 0x2a9429187bf0f2e 0x67c3f4816f1546 0x2a401482ef1472 0xa3c3184397805e)) (q (w 0x6d413b87c90e4e 0x1d4c15682f10772 0x11542e942ad8052 0xab416082c509de) (w 0x1e5c41b8571055b 0x2a9429187370f7e 0xbbc00082891546 0x23ba1ccc02f0052))))) (q (q (w 0x2aa40da834707e6 0x19a4336863b0cbe 0xe641cb439f8cce 0xe5e0548029073e) (w 0xe5c14882ad06d5 0x1efc3cb88370ae2 0x2a8c55285230e6e 0x2a4014839f0512)) (w 0xa4601782ef0002 0x1b5436980d90831 0x1b3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1990877),(1,36271648783038509220282407),(2,14794586003383372562438),(5,1982578),(8,16644980918),(10,1425561),(14,5111781309107622975642183730987039),(15,7084342441411500687496),(16,309520072839559989372977274906),(17,106664910053514),(18,1080966727188471920),(20,12281446447),(21,842259452384034894),(23,1581239),(25,1139527267380641949),(27,1139539912032600202),(28,7158160957199395111050),(32,76171477058537498595442720),(33,2535581007247792619714919440703520),(34,71946493676246668789299004826024402958),(36,309519165923766780676683456544),(39,96768768655499),(43,129758144512204),(45,56825417187140972361957516),(46,792721505079378059),(50,453138950417373309717425946650),(55,623978000606476453233373339680),(57,579413972137967121037298884640),(60,1121439192531214383),(63,616531921890539063730868830237),(71,65288783350142316842197135),(72,864793943195303969),(73,136351925583930),(77,1072111387911702669827462397966),(78,106115422748817),(79,12550643851),(80,409875946682949654),(81,96768768565387),(82,102816082608267),(83,589389831006857680577628890794578243829766),(84,1425454),(85,14020660535074537308220),(87,842259451780055118),(89,103366643605651),(92,133605830647955),(93,8929174493463661822102),(94,264948790484262719457119920175),(96,139103993028765),(97,842264395085242383),(99,12765628834200219279389),(105,105563586494497),(106,16376553667),(107,128105319096350),(108,70729244699776839577755662),(110,130873378134205066046308384),(111,10588994084000791724064),(113,1080964526017429616),(118,76171182126805100819505184),(120,1558314196654506058),(123,15772074014),(128,2914887322415409610766),(130,15052993573043099418649),(133,851276546505261190),(134,534848132199730245746365169800),(136,57491443542417847953778846112267059206),(137,1134992873239355453),(138,102816082436235),(142,579413972580698003048348639264),(147,842273747042017427),(151,12483526811),(152,126039482375444899532595231),(154,9298280512273448853643),(156,1080992561818869838),(157,702645109115854879),(158,1121499123834839191),(159,6973661979718022447240),(160,133603213631623),(161,34458075608697675058839570),(167,2312459641489936854962547059843086),(171,131951864963100),(173,7121271974850895151250),(174,9150449837458353037343),(176,139104597278907),(180,684613669854126137),(181,104581381609606656260014171),(182,10470162465),(183,70729023338863350105104414),(184,76171182126821596446711838),(185,10201727009),(186,6899906540167461306523),(187,12886081569),(190,136901412388918),(196,16107651130),(198,9187573055920845275281),(199,72539681625894416395173928),(203,1819509228529057826),(205,12987624852550708854816),(206,124258102993071),(207,70729023338863349970763790),(212,6899901982133887164431),(213,132506721837198),(214,10552375365456609140758),(215,16711704688),(217,138554169442397),(219,19949416053143155257720838),(220,1342130966965346314),(230,129207784398987),(239,23879015370789649801011222),(243,102816149790862),(244,1059696320886729280101571313679),(245,14905419607258008141849),(246,3948013102772724670478),(256,12765984654305782218780),(258,109413756493990),(259,1022419930287661190),(261,747788327911460538984306098190),(262,136352328261806),(263,1080969473349263407),(270,1116998272919207993),(275,10551947467966604615705),(280,41874454781676229488442421604081983502),(281,8117414171977022914708),(282,129207784399023),(287,16644489306),(288,837770698042949747),(289,86749393237969451354644511),(290,1288114707726852110),(291,27506087995559712257204238),(292,16644964534),(293,1085474175442182319),(294,114859759342597481028821024),(296,517249969341432039186687935647780430217282),(297,2398346975798534291481),(299,106114617491598),(300,8966198577200288866382),(301,14020088509750529499165),(303,1121499123901980838),(308,623994322433080721045864177696),(311,1139547611231699154),(313,856730678662757860510903427103),(316,16644980814),(318,1080966722422579231),(320,104580717175522187203534930),(322,15200626059232449781792),(324,70729023338844656528252942),(326,1080949682677350433),(328,601709588116155319227438530574),(329,133603213631642),(330,8965959893568273334406),(337,10552240221736747139086),(338,1072112597759859491990472491039),(339,136351656935452),(340,106665581437103),(346,8707709982337003520139),(347,9187523502581048852632),(349,102814874550315),(356,601709891823448838970495361158),(358,136905372426415),(364,102814873640987),(367,279798327561762288056119066655),(370,129204428857510),(374,106114617442446),(375,12886179873),(381,15839133726),(383,2398324453952106733582),(396,7121289990348781879448),(399,63140865388219903370051416335550316610),(401,86447051359340066943393824),(408,224305204486150),(412,792721505750491275),(413,15168250022),(414,13355909257),(415,114856808354456192248676430),(416,12987642871347265273888),(418,1900739),(420,94904624852840169098043423),(422,297140066249563713709713473542),(423,12175328513094859710474),(425,139104932995248),(426,15705137290),(428,139104396075153),(429,1558295503815794717),(430,131954280882209),(431,264948790484262715057731133471),(432,16309379102),(434,58035301899633476009058336),(435,133606434750602),(443,16107307098),(445,326709956625615359968898791567014098108430),(447,8855279414832968810608),(450,9187528012229667905686),(452,1522279351851835410),(455,133055135768722),(456,1080966172666748955),(457,1012654900665982928595003195398),(461,199027308986435),(462,309515235402071392051897032733),(467,98416760938639),(468,138555110105305),(471,8117436688325892325524),(473,102258474082319),(477,710653753731403631748071522352),(483,132502896591014),(485,15168036999),(488,1121496374585458742),(495,138548129538139),(497,76473228961166529441972362),(507,264946977058585738679398121486),(509,49481177620495),(510,1085470326278897803),(511,73449401725068867697614982),(512,1094493469995638931),(516,264946977058585746925802479642),(517,15167963287),(521,1139523416203935892),(523,16242262243),(524,38883813485617791311710777597212483598),(526,2312459641490674747247342876098591),(527,297140974714950986839901093940),(537,594281945149915034867814580238),(542,1121528812595069073),(546,109417084915129649931599914),(549,1135009369000501275),(550,96768768483463),(553,12953297041),(560,1139547611231781084),(563,129206375235771),(576,136347495440417),(591,100059920646177),(592,950360687183601812),(594,102266796662923),(599,1117027414004564156),(600,76168082564858773068324896),(611,9298212957725321977899),(615,131957033476281),(622,100954161428869262558674958),(626,12886147105),(632,14351864145614343323654),(633,1032515441575152628765896966170),(635,10470228001),(638,15089733908562725388294),(640,3449143),(642,1292559484488826894),(643,3547451),(644,138548935098401),(645,10552375305533225426966),(647,544986136809275417),(648,3350805),(650,3449113),(651,14206428078128464511811598),(652,837755296490446875),(653,10470252679),(655,3547421),(660,14315123807345938333762),(661,3547423),(663,1787984031137464354),(664,133606435037354),(665,14499591248083033849922),(666,138555109589116),(670,136355549462607),(671,10552375365456609140750),(673,3350827),(674,1288059732078305294),(676,3481903),(678,3547439),(680,3350833),(682,13355929156955920621615),(683,869298093920878737),(686,3547447),(688,3383611),(690,136349643333656),(692,136349643120718),(693,136355549216857),(694,3350845),(695,1116994972370542650),(701,3547457),(702,3318091),(703,12483518599),(704,14942313105852063088706),(705,124804368777350),(706,80273610948638),(708,10551893420373096783898),(709,1139544860908855483),(711,3383631),(713,3481935),(721,76171477058537498595442719),(723,12766227891566613749819),(725,3514715),(727,1080944184179867760),(731,3514721),(732,1116972981198831736),(734,138544706969678),(735,1135043455740772441),(736,14508844018487257410519054),(739,3383659),(741,114856808354456190638047292),(744,16175087817),(749,1966097),(750,1090000867430719627),(755,111612913737874),(756,1878034033922162714),(758,11585118278274758623261),(762,139104530219221),(766,102815746965565),(768,134156727967954),(770,16912195614),(771,37783211921949166198521888),(776,12550815898),(784,1080992561818869790),(798,562998336295469085),(799,1585333595462172697),(806,16980222109),(813,16174784688),(834,106115489947808),(839,133605831155925),(840,1117024664151597254),(841,1139516821147566234),(843,869298093920854161),(847,7564079388915934544008),(854,102816686727315),(880,106114617417881),(895,1134987379708313724),(923,3383583),(924,2629919),(926,1062970472097464491),(929,10551947470165694996502),(930,1292568830941724704),(932,7158178974346951868550),(933,3383599),(935,1117024664151318703),(937,1059731987518848873676346228762),(938,71334740879529738610688140),(939,101167352119471),(940,134704335896755),(941,11806425149669892284448),(942,131951865233501),(943,1585335794418778144),(944,106114617442461),(946,10551947470165694996494),(947,10551947473466041819150),(948,11142315338119512449038),(950,8965991420966902775942),(951,129207850967130),(953,109962371203209),(954,132506990739631),(955,1062978716488294539),(957,1364608281359892494),(959,37781330205429911647502367),(961,127558516924591),(962,68311392898444385069744174),(963,136904768422041),(966,4612208486567603830816),(968,3383643),(969,3394610785512663367712),(971,3416379),(973,80273610948698),(974,3121499),(975,864771402066083904),(976,837749804301860922),(978,12953518240),(980,139102986444960),(981,100617126535338),(982,19647258394225192422604814),(984,16644489294),(986,106114617294987),(989,100617260753046),(990,3416445),(991,3514655),(993,106115490054319),(994,16643448862),(995,16644489246),(997,106115422945458),(998,103366643826827),(1000,106115221545117),(1001,136352328237120),(1002,1139547611231699122),(1003,133606502391978),(1004,100617126535310),(1005,3416411),(1006,1135044010932404336),(1008,11585393033590585540658),(1010,127556637876399),(1011,100617059385486),(1012,1134992872366907451),(1014,9298212941231439749181),(1019,80273610948686),(1020,14508844000472858901004302),(1021,139100771664026),(1024,41875550224940676663520618621694238746),(1029,1085463728604979342),(1030,19647258443769736931311642),(1031,9150454358654328242328),(1032,247607957051741242705001398278),(1035,10551893420373096783894),(1036,134156727787698),(1037,15772434634),(1039,16107577519),(1040,129207784136843),(1041,129207784038539),(1042,9664602190),(1044,102816619479187),(1045,12885540897),(1047,139104395952285),(1049,12685009038),(1051,3416427),(1053,1080959577744744497),(1054,138555110088899),(1056,132503029661712),(1057,9298212923638247186507),(1058,16175161519),(1059,1094477526070542490),(1060,106115422830746),(1061,1139544858425680038),(1063,16309379274),(1066,264946977058585753522872246294),(1067,1292566082363932698),(1069,940906974040006873023993561147),(1070,13356005721448725102666),(1071,16712081584),(1073,534848131166699065170480726152),(1074,104576031414278396255133725),(1077,873794546454290578),(1078,8892375597952794116272),(1079,10551803340134145040406),(1080,13691871370),(1082,1085463728873414795),(1083,27808651554915339658027039),(1086,75264524164654729448095776),(1087,37782916774043986778587161),(1091,4612231004564197179424),(1092,1562766664964194318),(1093,12766200791903456444442),(1094,1117024664151457990),(1095,136905574195416),(1097,102816082608270),(1098,6862891425685662310458),(1099,12765561280205473407007),(1100,9298276039463033012434),(1102,37783211921949165929889821),(1108,116560246309013),(1109,138555109081181),(1110,133605831123122),(1111,23879015370781403396653070),(1113,16980541660),(1114,4612172457219889520669),(1115,1121529914053034197),(1116,133605830877331),(1117,104576695564619044209549341),(1120,9298276039462093471922),(1121,1094477526070411307),(1123,136355549823171),(1125,2040049),(1126,1878069771875614780),(1127,1292601820317450300),(1129,8633760831917237985303),(1130,133603750527158),(1131,16175161520),(1132,7158129430352400441490),(1133,9298276005923229507643),(1134,12766281934764289785882),(1135,76171182126824894981734459),(1136,11678121999),(1137,9335174018564219273410),(1142,16175169725),(1145,136355146809450),(1146,139104060407985),(1147,139104396083420),(1148,1441187618913452057),(1149,12765561280206010277919),(1150,16711958729),(1154,139103993028762),(1157,2170445636063934492872013892542489),(1160,127558516916398),(1161,1139544862318362829),(1162,8929061901822569136274),(1163,136905573728345),(1164,136903761952962),(1167,139103993299146),(1168,1121523865061171353),(1169,11806479192865622130720),(1170,11806479192865622065184),(1175,842273746773524627),(1178,139103993299101),(1180,75264524164654729448087584),(1183,129206173786266),(1185,106115422945456),(1186,16175161489),(1187,10551893424771076136977),(1188,1288112508703596558),(1191,15975290227836303171606),(1192,63140865398124028405534716076866871362),(1193,136905506963669),(1198,1630397080533745738),(1203,819746951604134034),(1205,136905372139671),(1207,136355549880537),(1210,124256626532487),(1215,1116992773347090489),(1216,133606435012778),(1219,126039482375444899868139551),(1222,122105197422654854925770786),(1226,1058449279075868826),(1227,132502896590990),(1228,11745411214),(1230,129207784259722),(1232,1094478076094660755),(1233,8117414157133615882380),(1235,16980345009),(1237,990879889489084564),(1239,10551947455322220896270),(1241,7158165463547868733606),(1242,8966135548799832473746),(1243,101167352111254),(1245,1017922379652120710),(1250,37783101309035418944249882),(1252,132504104689848),(1253,15167774855),(1254,136905372745894),(1256,129207784546474),(1257,12885827648),(1259,9664061455),(1263,1966110),(1269,7084342434813826048031),(1275,131951194357894),(1279,7158183480145401471146),(1280,873801694353686703),(1281,132506789003294),(1284,105560700092433),(1285,1135043461848514738),(1286,132502963740814),(1288,9298239962829606625341),(1289,1116998273120755879),(1292,1117024657036926993),(1295,139103993348271),(1297,134702188167317),(1298,16106864719),(1299,1966170),(1300,1116978479696125980),(1304,1966224),(1306,1179738),(1308,16912711773),(1313,132506923581615),(1314,15906234534),(1316,136905372827824),(1318,1179678),(1320,12765628834750780792858),(1328,136355549823142),(1329,13355924648408021327914),(1330,16980517040),(1331,85772310077578),(1332,128103306305670),(1338,139104127246514),(1339,106115422945455),(1343,1012654900665982928595003260938),(1345,102815746990234),(1352,102816284008587),(1361,85765866643483),(1362,10552240204141474078734),(1363,136905574195384),(1364,85768014356507),(1370,225322920576877649162462814222),(1375,12322780866295170981919),(1376,11806425149670160719904),(1377,11806208974138932191257),(1378,23878056036510077672480790),(1380,4612231004564196950045),(1382,1099011913835569335),(1385,15906300079),(1390,1441218405574606873),(1394,12766061180315008196639),(1397,54104042406539498086547487),(1403,96768768655375),(1405,1711436585662898236),(1413,1139547611097555120),(1415,1139547611231649980),(1419,1360184397399375886),(1420,122406174417886809864421391),(1422,97025262704693799339647007),(1425,132506990272657),(1433,86441553765684210439553055),(1443,131957099675727),(1446,1135044010932404303),(1447,616531922628467380623447130144),(1457,102816082436238),(1458,16912449649),(1459,16913399932),(1461,139100771729547),(1466,136128068075627420567365118791552516448262),(1468,15839133840),(1469,139104395952315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115452481690e2d 0x8ac270820309e6 0xaac46e82f305e2 0x1e5c3ed87bd0ae2) (w 0x2a8c55285230e6e 0x4ee09d819f0fd2 0xb2c116841f09bd 0xdbc1e783c9073a)) (q (w 0x1c04317864b0d56 0xcdc33e86e70e1e 0x193c1fb864882d3 0x103c0b481310596) (w 0x1f6c3de85b111ba 0x2a9401785230e6e 0x2a8c51c848301b2 0x8b627b819f02d3))) (q (q (w 0x180a09dca390276 0xdd422a80a91646 0xd1c16588b502de 0x19b433a863b0cbe) (w 0x28e409d86670cd2 0x5be31f86728277 0x5bc156c46b08c1 0xd6c4ef87910b62)) (q (w 0xfcc333866d068e 0x19ba165c6690c76 0x5be1b9816f055a 0xab623081e1161d) (w 0x111c08788c30f8d 0x1984017865c86b7 0x13bc1608add0972 0xd1c1ad865e86d7)))) (q (q (q (w 0x117c33682cb1116 0x19cc1b5845513be 0x15ec3c885c7055a 0x199c0b785bb0b62) (w 0x5be334863b07e6 0x1f1c0178ac90cc1 0x1982165c3f30ce6 0xfcc333802f00fe)) (q (w 0x40b786750596 0x1894334863b09ee 0x19bc50184d080ff 0x9fc3038373093a) (w 0x217a1adc65d05a2 0x19841b9866f0446 0x199c1f9807f06b6 0x40b786750596))) (q (q (w 0x1894334863b09ee 0x88c23d435b878a 0x96c22a86210cc2 0x344132425b89b6) (w 0x167421680050332 0xe241db82770456 0xe5426884d30932 0x46c1c1825b093a)) (q (w 0x294406b82810232 0x19b42ae87910f7a 0x3dc2dd85b10b66 0x1fc32e835b0ebe) (w 0xfcc0b786750596 0x1894334863b09ee 0x120c33186590cce 0x234c35740058002))))) (q (q (q (q (w 0x79a03fc8650142 0x185405486d50436 0x1dc03e80a7035a 0x33c4a3806b0102) (w 0x1b9c31786ab0a8a 0x1e442dd852b00fe 0x172a053c40f0b62 0x1ef436a82d110fa)) (q (w 0x3ac09b40d18b66 0x18c436c82d10c7a 0x34443281170142 0x147c24180a7005e) (w 0x103c2d887910b76 0x5aa053c00509ee 0x3462d88791055a 0x135448c89131449))) (q (q (w 0x2c3c16088f904ee 0x34438c862f0daa 0x15ec06a8001005e 0x162c36a40d18b76) (w 0x33c16081ad1586 0x1c6431786ab161e 0x405380d100fe 0x1e442dd852b0af6)) (q (w 0x1427b840f0b62 0x20403e81b680ff 0x10443208a630a8a 0x4841c18495159a) (w 0x80444b8793023e 0x188c325834714a2 0x14ac03f86470c9e 0x16c42e387910b76)))) (q (q (q (w 0x1fe00284f7081e 0x6c065834b0699 0x89c08b80a107ce 0x19ec31686490546) (w 0x1fc38286e30e02 0x16ec29584bf0906 0x13dc20785b10f22 0x7740fe401b800a)) (q (w 0x4c0e588230fae 0x180420a838d0796 0x1294505407f81aa 0x6fc11a8a1f06ce) (w 0x28620a8a430e9e 0x2492053c88907c9 0x2832068c2c7163a 0x864291876500d6))) (q (q (w 0x1b9432d8a0081af 0x90c3b340eb8432 0x118c02b40f7858e 0xdcc50841198656) (w 0x83c4eb87ad0226 0xbc014833d003e 0x66400a80a909ee 0x2984050814b047a)) (q (w 0x344118821039a 0x78c43881dd03c2 0x408c888d109e 0x17d44a988ad0652) (w 0x15c1c584950762 0xa3c43f40578656 0x19d430286730cbe 0x51c06940a18c4a)))))) (q (q (q (q (q (w 0x33c35540d382b2 0x86453041198c5e 0x22e40d08013009e 0x541e58953064a) (w 0x21c14e808e8237 0x1fa444a41379332 0x1043e98535110e 0xec0ac81791472)) (q (w 0x4dc5098109020e 0x46c4da800d016a 0x1a3c19480150796 0xec44a988ad0456) (w 0x41e2fa838b092a 0x42611f83f10a69 0xa9c08dc0630295 0x14d4303889d0582))) (q (q (w 0x42410e84e50fa6 0x14d444e82a6826f 0x4dc0c389ab0fa6 0x26d410e80b90212) (w 0xec424e89530002 0x13942fa838b092a 0x8644704137820e 0x11540a3847d0276)) (q (w 0x5be26f84db0582 0x6de33a844b11b9 0xec4000816f1461 0x16c43c881b7030e) (w 0xd042d987bd00ae 0x41c27289530bea 0x5be1c58495093a 0x4cc09780470299)))) (q (q (q (w 0x6dc26f82c102de 0x16c42d987910f7a 0x254c00081870682 0xe2c24a83b1093a) (w 0x41c27285f500ae 0xa42097c1371172 0x26dc0b7c0a90102 0x6b40db80c90fc2)) (q (w 0x16c429585070f22 0x9dc262840f0b76 0x5bc00241cb800a 0x79e15089b682df) (w 0x5bc014889d0c91 0x102c0f342018152 0x80438641e78342 0x139402081cb02de))) (q (q (w 0x1c6420e86cc8397 0x80638686750e52 0x46e30382c10235 0x86e314828f0d95) (w 0x1c9c0a780810e15 0xb1c44386730e2e 0xfdc087811a846b 0x1b0436283b30436)) (q (w 0x72c11a86bf0cbe 0x2a410080290002 0x79c24184e504aa 0x254c456822b025e) (w 0xe2c24a83b1093a 0x4dc08385f500ae 0xa3c0da877e8237 0x8041f8862f0d82))))) (q (q (q (q (w 0x181412a84e50052 0x79c054412f8366 0x4dc08d88ab025e 0x254c2fa8483020e) (w 0x41e02b88ad0456 0x92423f842504ad 0x46e10a802f010e 0x7f40e9829f05f1)) (q (w 0x8b40024137805e 0x1ac22981cb85d6 0x46e10a811b026e 0xb043c680810ad1) (w 0x1427b85350276 0x298411183af05f2 0x46c054829f034e 0x12744a980010212))) (q (q (w 0x17d402b84950762 0xf0c05c800d0012 0x41c01789b5016a 0x46e347838b115a) (w 0x277c55288cf0a69 0x137411f4137833e 0x17cc283858f0fc2 0x4dc28484df0bf6)) (q (w 0xb040f0806b08fa 0xbc0bf855705da 0x75c23d8a30826f 0x21c12b81fd084a) (w 0x5410a832f026e 0x46c00a86e11472 0x2400680b50786 0x1a3c083802f136a)))) (q (q (q (w 0x22b411589530bea 0x15c1c58495093a 0x22ec04f82a6820f 0x1ec457d85f30f22) (w 0x1f4a08dc8f30f8e 0xffc10a82a705a2 0x14d408d82c113fe 0x8fc3b681c7046e)) (q (w 0x12744a983250796 0x8dc02b838b092a 0x46e2fa88ad020e 0x139427b82d7101d) (w 0x221c315413782b2 0x1f4a0cfc6390c6e 0x181c36f41e78a1e 0x8740cf81e70e6a))) (q (q (w 0xac4159884903cf 0x8dc09b81090582 0x24444e4843e8437 0x1fb210ec015053e) (w 0x44c087808107ee 0x27c0e0811d057a 0x10bc01883c2823b 0x4740f3422d866a)) (q (w 0x4dc084823f0436 0x1db404f8005046e 0x54054821d045a 0x15c08382370236) (w 0x22b44a98495093a 0xc941c5868f0bea 0x143c20c40578652 0xb0400e806b033e))))))) (q (q (q (q (q (q (w 0x92c0758875132e 0xa040b540eb8552 0x3ac0cd85b10f22 0x27c51c8005047e) (w 0x10bc4dd886b00fe 0x12d43b68383077a 0x8ec02b883d1132 0x92203fc237026e)) (q (w 0x1fc11b800116f6 0xccc34883c280ff 0x4459832d0922 0x41e26483c281d7) (w 0xc34184834501aa 0x41e083849481ab 0x41c1da849109a9 0x26ec154829b0213))) (q (q (w 0x8dc07380d50852 0xeec0a9411b8476 0xad44eb820f08aa 0x8a208ec10f0672) (w 0xe9c08e8095812a 0x2a451c81c1057a 0x9a208ec18309ee 0x3b408e82c106e6)) (q (w 0x250a08ec4f70152 0x29408e82d50632 0x10c421b84250996 0xaa415b411d893a) (w 0x1254137811d1222 0x1408d83b7077a 0xcb404f82c900c2 0x23f401e80d50eda)))) (q (q (q (w 0x8dc02b80e700fe 0xec431407f8476 0x27c511811501ab 0x10a4490876d0782) (w 0xf6c47e8015068a 0x288c01d810c81cf 0x5453b809f022a 0x125407384cb13ee)) (q (w 0xb341ed88fd0476 0x35201dc07f002a 0xaa404f81151152 0xec18683bf0eda) (w 0x5402b88fd07b6 0x774500403b80fe 0x128444c82dd09de 0xaa445481851426))) (q (q (w 0x3c04f80a5022a 0x3e00a80570002 0xc2441e8b7b1119 0x4007876d0642) (w 0x84a007c03b00fe 0x14bc2a7837306ea 0x9ec141815b0dae 0x1404132827704fe)) (q (w 0x145c29282030316 0x8ac0408817158a 0x42201dc0cf02c6 0x8ac13287b104ee) (w 0x18c16d814a80ff 0x5444eb8649021e 0x156c3df8545044e 0x33c01d870100fe))))) (q (q (q (q (w 0x10a411d82370002 0xee0b1842f0332 0x190403fc063012d 0x1abc1ba80c70c12) (w 0x7d410181b106ce 0x149c3ed854903e6 0x35635586a90a46 0x190408782db0465)) (q (w 0x6a406a89af02a6 0x58c01d86a90d56 0x10bc0cc82370002 0x5cc12282bc8077) (w 0x35616d806303aa 0x534087815902a5 0x35616d80d50296 0x35427b89af0c45))) (q (q (w 0x188c03f85fe81ab 0xd9c31880c706ea 0x7cc0fa82030362 0x148c29387db0a92) (w 0x18bc316808101aa 0x272c00380010076 0x9c11d8057018a 0xcd421781990062)) (q (w 0x3c1e580150152 0xee50189de8063 0x3c19a84290062 0xd541b4400f846e) (w 0x284422a87cd00d2 0x2bec26d86db0582 0x17cc5a683f106e6 0x43c1a383e90f22)))) (q (q (q (w 0xc65a38a250c22 0xfc41f2879d067d 0xc403fc7010e1a 0xb7453a84ee8063) (w 0xcb424e803081ab 0x132c3e5830d11fa 0xe0c308810f092e 0x126c1de8429086e)) (q (w 0xd9a018c00101aa 0x12d401888210386 0x3c24b861101aa 0xda2007c0570002) (w 0x6f402388d903ba 0x15fc2f381331376 0x14440f81fc8063 0x1c0409186be808f))) (q (q (w 0x20c51840518cce 0x1844dd804700b2 0x1dec1054047800e 0x2d943ee405982e6) (w 0x13da030c0a707e2 0x2892073c159028a 0x16403380e700c2 0x10dc01d807f0102)) (q (w 0xdcc1c8403b8faa 0x16621b89df0076 0xf2c43580470025 0x125c26582710062) (w 0x15c47e832d077e 0xef42178429086e 0x3c24d830d071a 0x16402840478002)))))) (q (q (q (q (q (w 0x5405480c50076 0x66424e8383008e 0x125c26582710062 0x15c47e832d077e) (w 0xe341de842f0852 0x4007849b061a 0xddc55a806e8077 0x7c0a5883b13ae)) (q (w 0x9c06284e506ca 0x5405482f91396 0x6fc0e881d30026 0xd0c1b183510362) (w 0x277c01d884f0a62 0x9c401887d50706 0xcb41df84970996 0x10a421b805711fa))) (q (q (w 0xc341c683bd085e 0x9e000800f0936 0xbc3dd820d04e1 0x14f423588f68063) (w 0x282c1df80310f62 0x9e000849b004e 0x28e403789d70461 0x774069814b012e)) (q (w 0x12c3eb846503c2 0x208441181c50686 0x61a018c361109e 0x52c0a6804d012e) (w 0x44c51c88868077 0x80401d816f0082 0x7740f180a113d6 0x954000848308aa)))) (q (q (q (w 0xbc0548029002a 0x1425885a28077 0x5451c816f05de 0x10601780a90052) (w 0x11e38080d10d7d 0x11c040850502a5 0x804101822513be 0x14c0ac818703ca)) (q (w 0xec0a5814d021e 0x5412a80010906 0x17c01780a90052 0x1074363403b8082) (w 0x11f4025c7130e46 0x120c04087ad0412 0x18b41f8850e80a7 0x80402987010e16))) (q (q (w 0xce44d540538906 0x189202cc15902e6 0x14c30286730a1e 0xb040ec81e100b2) (w 0x66412a80410076 0xc401483b509aa 0x4c02b80c514d2 0x2a418681a504ce)) (q (w 0x10bc0d080150eb2 0x10a41c6823d005e 0x9c1158383077a 0x1d644598001001e) (w 0xc6013800f0002 0x298413688c701d5 0x143a01dc46b08de 0x1c2c324862d07e6))))) (q (q (q (q (w 0x2a40b780290e02 0x1f5c3d58041802a 0xb0417381d303b2 0x4253803b09de) (w 0x10bc26582048077 0x109426b40538856 0x41c2144059876e 0x9b4133805900bf)) (q (w 0x12d2029c49500a6 0x3c02b80530076 0xee0188495004e 0x14e55188571549) (w 0x129c23788f714c1 0x446a833b065a 0x1254007803b00ae 0xb8c50940618062))) (q (q (w 0xcb423488f680df 0x1ce4552407f8ba2 0xa24047897f05e2 0x1ac04389df01b2) (w 0x1bc171883305de 0x223427783b70582 0x3ac193841308de 0x18403f81a7143e)) (q (w 0x125402b8001094e 0x2e4006800911aa 0xec4da80b50162 0x186013800f0062) (w 0x1be0358a390395 0x79203fc83305c2 0x23604381f9011a 0x1b1c32181170041)))) (q (q (q (w 0x1afc36086cd0d8a 0x23439e81fc8043 0x1ba046c3550002 0x75c0f181fd0296) (w 0x85403f82fd011a 0x1be0d380010536 0x2a8c46f87e91019 0x28e417789df0042)) (q (w 0x52c0bc810a811b 0x248404680691356 0x9dc0d3800100de 0x23e0df836680df) (w 0x23c037846d0ee9 0xedc0d3842500b2 0x21c033836880b3 0xd540008a451332))) (q (q (w 0xdec040862c80cf 0x13dc04688df04fe 0x1be51c81710042 0x1c1438689c50c91) (w 0x200403781cb0102 0x13dc01080ed1546 0x1be0008a3902e2 0x52c0c381d9027d)) (q (w 0x1bc0348145075e 0x540548089007a 0x1462033c00100ce 0x83c4eb85c10462) (w 0xf4177801f1472 0x2a404482f90296 0x6c40e881d3002a 0xd9c047834306c6)))))))) (q (q (q (q (q (q (q (w 0x132c0338361109e 0x17c02c842b086e 0x18444c88fd065a 0x3405c80b1016a) (w 0xec46a89b50012 0x8ac0188495093a 0x15c000800f004e 0x1b1c07b86da801f)) (q (w 0x14a00fc72f0e26 0x10c38340278fd2 0x1c0c382870d1056 0xc604083b30dc6) (w 0x91a01dc04d0265 0x1c643668729068e 0x1b6201ec70d0cea 0x19b438886c501ee))) (q (q (w 0x1e7c07b87a080af 0x20c37f879b0b0a 0x1ef4055405980d6 0x74c17c405f8a46) (w 0x5414c821503f6 0x24006808680c3 0x1be421871880cf 0x5ca043c27d0cdd)) (q (w 0x524177408d802a 0x120436f408f82b2 0x23cc1f88408812f 0x1f1c11f85350f62) (w 0x5405481370143 0x2ae15e810f046e 0x2e6500824b103d 0x58418784150156)))) (q (q (q (w 0x2ae000800f091e 0x2e6007830f0171 0x1d7a069c415001d 0x1cdc3de85b104a2) (w 0x5441be83790a46 0x1c1c31683f1019e 0x1c0c354870d04b2 0x120c33386e30e02)) (q (w 0x1c4c1f8843281cf 0x277c04083730e5e 0x1392075c4bf01ce 0x28c40758159013a) (w 0xa6c111886c81d7 0x223c553843707a6 0x5405480d301d6 0xaf408780ab0172))) (q (q (w 0x123c0b08237061e 0xc8a055c001001e 0x298c39140b98f7e 0x2e42e683730e26) (w 0x17cc4a8875e8173 0xfc42e685c70b6e 0x1c343838139088a 0x2e437187010e06)) (q (w 0x5ca05cc4bf0906 0x2e40ac84e5013a 0x54054847d0492 0x70c0dd81d703a2) (w 0x8dc20880ab0362 0x4007848f02c2 0x2ae48b801a813b 0x2e651c829b0492))))) (q (q (q (q (w 0xb42c181151461 0x2e400a883303f6 0x76415882370476 0xb6c000848f02c2) (w 0x11f4007809d05aa 0x105404e81e103b2 0x1624134409d801e 0x83c2e040b980be)) (q (w 0x7540e8809913ae 0x1f3415c80890362 0x2ac24e80b90582 0x2a414d8183000a) (w 0x28e4069810f002a 0x184428d800101aa 0x54c0024099813a 0x12741e1805f07b6))) (q (q (w 0x7ec0358499084e 0xb040ec8833071a 0x2a4415c858314ce 0x28e408780990376) (w 0x184428d800101aa 0x1d5202fc00f013a 0xadc26a843b0952 0x246204cc30f0002)) (q (w 0x5414d809906d2 0xae40dd81d703aa 0x17c04f82db06aa 0x404e830f1196) (w 0x126202fc00f01a6 0x1d5204cc4cd076a 0x1264268838b0876 0x1f341aa830f0002)))) (q (q (q (w 0xb5415c81d503ae 0x259a055c7cb0132 0x2ce1e1842d0166 0x132c05983330ea9) (w 0x264055848d0952 0xae41aa81d703aa 0x1f2c16a80150f9a 0x274187805f0552)) (q (w 0x17e00780d30002 0x2ae16a86850571 0x5dc00a808516c5 0x564055809109ca) (w 0xea41e140918c22 0x7ec1c684270932 0xb6c0ec812d14ce 0x3c0dd8a910572))) (q (q (w 0x2ae308800101aa 0x17c05580a10151 0x354308810f0122 0x17e0698001013a) (w 0x232c1398ac91451 0x23741b9840f01da 0x148c39b87db0b62 0x24651c808102a6)) (q (w 0x143c0248b4f0e15 0x1c14386862d0226 0x2a400280290122 0x28e41778175002a) (w 0x17c0178141040e 0x27406a8611021e 0x12600780d30002 0x1f6c41b85a70889)))))) (q (q (q (q (q (w 0x8406481ad0a46 0x13441c6849d0786 0x109c00981b10356 0x7f43da844d0846) (w 0xa7c04c818104ae 0x72c3e182fd00d6 0x1044187807f000a 0x3c10a8049005e)) (q (w 0x108c26b40219472 0x17e1ed80610532 0xbc211847f0a79 0x186007805f042a) (w 0x6c414488db00a5 0x14e0ff81fb00d6 0x1fe1da83d51181 0xbc02980610f61))) (q (q (w 0x3c02f82150092 0xbc010805f0f8e 0x242c3054021801e 0xdd430485ff0c32) (w 0x176a02fc3df00a7 0x28d402f86131196 0x1f4414f8a4d00c3 0x8417086970dc2)) (q (w 0x3c20a802f0092 0x88c52487b08043 0x15545318455088a 0x142a048c1b5005e) (w 0x199c354862d019e 0x49419b81428133 0x222c3af80bd06de 0x2ccc33586750c0a)))) (q (q (q (w 0x14ac2d585b70132 0xbc04885cf0b9a 0xa24229805e8123 0xbc32f86bf0766) (w 0x14c22981688133 0x19b438281b30102 0xbac24180990122 0x18411f4053805e)) (q (w 0x1b04040816908a6 0x104402987010cd2 0x1054029c02f05d6 0x84030c0150152) (w 0x1922010c049001e 0x5940af861308a6 0x114c3b0808c8123 0x1004009408d82b2))) (q (q (w 0x7ec0168083084e 0xa6400a807f1066 0xbf40e987a5061e 0x564046816d0442) (w 0x23427b800f0042 0x57c0ab40218042 0x108c23d89df0122 0x78427b801503f6)) (q (w 0x5b411082fd03a6 0xb60078159011a 0x148c55182c10bd1 0x72c144817f0aae) (w 0x28e403580670a7e 0x40c00d829e80ff 0x1f0c21383c3078a 0x1fc176883304ae))))) (q (q (q (q (w 0x124c247822b082a 0x12411e80b5001e 0x28e40168021005e 0xb4024800f00c2) (w 0x159c2d5888a8037 0x18ec55485ed082a 0x6c33486750cbe 0x8ac024800f1472)) (q (w 0x1144029401b8042 0x1a40fe88710152 0x5ec17b81d503c6 0x51c0a583af00ce) (w 0xb400d82e108a6 0x8f400680b70162 0x12400780010042 0x3e41e1401b805e))) (q (q (w 0xcb414f81030666 0x77424684ab05f2 0x13bc2768b0f08de 0xbc00d82e30f52) (w 0x6e007830f0002 0x7ec211847b0491 0x922010c1d303c2 0x5401084ef08d6)) (q (w 0x269c000800f055a 0x11c36940218002 0x207a016c6670e1a 0x261c36940478432) (w 0x28c2c140538d7e 0x5e403189a30292 0x2154130839c80c3 0x1c6c33f87230ca2)))) (q (q (q (w 0xdcc36386b10de2 0x21bc12e892280c7 0x14c32485730a46 0x18c35486bf0da6) (w 0x11c23e8a2716ce 0x6343e340639472 0x1134030806313be 0x182031c04716f2)) (q (w 0x1a60bb82ef089a 0x148c38080530e19 0x21b44ef853f0a7a 0x36c1e183d507b6) (w 0xc3c02c8061071a 0x29140d184270846 0x4023806900c6 0x6da029c06b002a))) (q (q (w 0x148c3ed87bd09c2 0x36429f82890fd2 0xd1c22140619472 0x1fe11f87b111e6) (w 0x1f4c1ba80f70c15 0xe0c01e823f0f62 0x3cc07e84d70786 0x1840a5814901f6)) (q (w 0x14c526806711b2 0x7f4211842700d6 0x11540eb81e3148a 0xc3c000806900c6) (w 0x6c00a8021008e 0x26aa01ec00f0092 0x36c07c80f511b2 0x1e1c268848d0786))))))) (q (q (q (q (q (q (w 0x3c187800107b6 0x109c23d8249002a 0x78417481fb0846 0x84023803d03a6) (w 0x5400d8049001e 0xf600f866e8043 0x8600784150041 0x19c03088d900b5)) (q (w 0x75c0f181fd00d6 0x2de4526845503c2 0xc3c0238053882a 0x1b5202dc18702e6) (w 0x17c355862f05fe 0x10544eb8173149a 0x3c016805b0152 0x6c01081730092))) (q (q (w 0xec411e8818805b 0x78c0a689a3018a 0x409d8b7903c2 0x80c01081870092) (w 0x6c016820f13ae 0x80c00d820f11ae 0x14c054405b805a 0x61c016820300b6)) (q (w 0x124007830f02e6 0x39a016c0210036 0xf8425f837300a2 0x7c1c680ad0786) (w 0x12fc1b980e680a7 0x43c05b8499096a 0xc9c19580530296 0x18423f8471003e)))) (q (q (q (w 0x78422a80210002 0x2914213842303c6 0x75c0fe8059071a 0x105422680490036) (w 0x14e016800f042e 0x1984312827f10fd 0x197433a86050cbe 0x12422a805300b3)) (q (w 0x162029c0210036 0x37a02dc6750c42 0x18bc36a815504fe 0x17e35586c10232) (w 0xdcc35f80f70da5 0x16c030cb6500be 0x1240298b23007a 0xb420a80210036))) (q (q (w 0xb1c129403d801e 0x14435f86d30c5a 0x18e1b980538d52 0x298c067894f0b9d) (w 0x1adc36687290c72 0x2152034c70d0e32 0x1c4c39180cf07e2 0x18c36386b10c66)) (q (w 0x6ac02d806900a6 0x7fc0fe84230362 0x6c208803d00d6 0x85c20a80490042) (w 0x1a201ec00f005a 0xd7c049405b898e 0x7c1f88347031a 0x204030805f00ae))))) (q (q (q (q (w 0x104420a805b00a6 0x89417d401f89ca 0x1641b984550cde 0xf4054801f0cce) (w 0x1394024800f005a 0x18da00fc01b0042 0x115403f402d8972 0xb0429184ef106e)) (q (w 0x48c06782530e86 0xf611f86cb0d6a 0xfcc153882f0a79 0xf3c25c86a110ee) (w 0x23cc3e98347007a 0xb4313403d847e 0x1ec42088415007a 0x3c15687c709ca))) (q (q (w 0x12400d8021003e 0x2b4c47a401f8002 0x20bc5a340218eae 0x84054816f083a) (w 0xa8427282550906 0x1922016c001055a 0xa1201ec041058a 0x11542aa85c7051e)) (q (w 0x20bc173870709de 0x1c1436980a9007a 0x104420a802d0042 0x415682a109ca) (w 0x8420e80a8807b 0x15aa020c2550e4e 0xfcc0ec887714ca 0x11941a1865509de)))) (q (q (q (w 0x1b7c020891f126a 0x1394241803d0e16 0xf600082ad0542 0x840b7882f0311) (w 0xa8401e86bf082a 0x12a01ec001055a 0x5bc0da882f05be 0x1dbc01087110152)) (q (w 0x1b0436a8717051e 0x954241803d0e02 0x415682a109ca 0x1441789de8043) (w 0xb2002c0010042 0x18b43178629082a 0x112002c0050c4a 0x204066815316ea))) (q (q (w 0x19ca010c52b0a16 0xdcc287866f1272 0x197c3308625058e 0x139433386750c0a) (w 0x107406b80a8805b 0x1c5c38587270262 0xf616384831272 0x1ac01887d90151)) (q (w 0xc606880f70406 0x216c38980dd0bf5 0x954163803d0062 0x11c57b83f68063) (w 0x1b6405481230342 0xc401486d50da6 0xe413b8aea8063 0x13c0fd89b30362)))))) (q (q (q (q (q (w 0x22da01cc1a1008e 0x12c01ec43d07a6 0xe4054804300e6 0x1c3c38086d5058e) (w 0x6cc1f888ab0dce 0xc612a84830062 0xdd4363803d0c15 0xc435f86cb06e6)) (q (w 0x2d9a018c415061e 0x2a456980471492 0x120c01882010e6a 0x1d5a018c41504aa) (w 0x1cdc4a44039808e 0x2b74115857104e2 0x53c443862f025e 0x9541008029058e))) (q (q (w 0xb3c010403d89ca 0xfc43af88870b76 0x1aec36186290ade 0x12fc36086bf0cf2) (w 0xfc41fd803c8043 0x8416388870366 0xe405480290402 0x120c01884bf0542)) (q (w 0xb420a84e504aa 0x9c1444005800a 0x293407f814b01b2 0xcd4042808f0786) (w 0x4c0d881d503a6 0x13a4023804f03f6 0x124c11c806b0076 0x1eec4db8999091e)))) (q (q (q (w 0x420a8ad30342 0x140708015061e 0x3c024801b003e 0x19bc04087068003) (w 0x3e2de8700800b 0x6e32482c50da5 0x2a00fc1db0129 0x9e25d80218002)) (q (w 0xf0a016c3930209 0x1832018c421099e 0x86410b86db1412 0x1a2c0d082e5005e) (w 0x274c3c24039805e 0x105c0058255096e 0xe6000802f0072 0x14a201dc4b70015))) (q (q (w 0x1c5a01ec3ed07de 0x1063938655018e 0x1040ae82a50b59 0x80c4c087b50dbe) (w 0x1f9c05186b50022 0x154095804d0e16 0xf1c51840418ce6 0x68441485b9010a)) (q (w 0x42020c0410fce 0x10602080438002 0xf2c20b81d91329 0x6840fd88290b72) (w 0x10e0208043108e 0x187c0d083fd1431 0x10c38587e70106 0x5743bb801c808b))))) (q (q (q (q (w 0xb6c16e81e1022a 0x1f1415e82d503b2 0x10438580450d6a 0x1060e4801d8086) (w 0x10e04280830b71 0x71c00981f712e9 0x10420b86fb003a 0x604580670002)) (q (w 0x2682022c8290021 0x740fc804505b6 0x1c2c0f686550252 0x1c9c03587170ce6) (w 0x430f80430082 0x7601480388003 0xe3a01cc483082d 0x120c2ee40418906))) (q (q (w 0x11624189148087 0x12ba023c84f0015 0x120c13c40498906 0x13624180ba8097) (w 0x2a008c4830021 0xa54005404f91aa 0x2e149800a80a7 0x197201dc4830075)) (q (w 0x1d8202ac64102be 0x1a8a02ac05502b2 0x15e00a8055093e 0x15c31381630cb9) (w 0x1b3c2fe8ac080af 0x6c40da86bb0d26 0x54c37e810f0892 0x20dc3df857110ba)))) (q (q (q (w 0xc0c2a3854b0e96 0x4043714059860e 0x1da435d87fb021e 0x16e02c81f10362) (w 0xc35284b70015 0x54c23b8263021e 0x171c29585d902aa 0x1bf422b885d0b9e)) (q (w 0x1da40f986bb00b6 0xc4c183830300b2 0x3c2001c3150622 0x1b8a005c3050606) (w 0x2c2c37e405986e6 0x80c104800b0de2 0x164437c809b0fb6 0x2afc04084b70b2e))) (q (q (w 0x59c01083030602 0x1a9401786cf0cc6 0x2e37186e7004e 0x59c181830103bd) (w 0x1a9401786cf0cc6 0x2c06486e3004e 0x59c10480028017 0x1a9401786cf0cc6)) (q (w 0x2c5c5244003804e 0xe6c4e684550332 0x1be42a688370de2 0x12dc2cb85910006) (w 0xe43718abf0102 0xc0c180800b0dda 0x1bc2001c6630042 0x12dc37c89cd00b2))))))))) (q (q (q (q (q (q (q (w 0x8422080390342 0xc34680270d4a 0x1bc4405860e8017 0x1661b9807100d6) (w 0xc042cb86e306da 0x1a940d086630606 0x16e001868d004e 0x1a340d080590cc5)) (q (w 0x16601386a50006 0x9dc17a820305c9 0x1640aa80c9136e 0xbc367866302ce) (w 0x1a3401386a50342 0x15ec00586ed0006 0xe371805b0a56 0x1a8a005c37302f9))) (q (q (w 0x54a02cc027003a 0x29fa02dc0770242 0x54a02fc0030196 0x9436340618e8a) (w 0xa1c066881080c7 0x2a2033c0030516 0x1a6035808116c6 0x28c409381830d3d)) (q (w 0x119c1a885af0112 0xedc1c2842d0ee6 0x1ac40128015005e 0x16ba012c9d1064e) (w 0x109c497846706a2 0x1ac44e880250786 0x24bc213899c804b 0x12b409a4071801a)))) (q (q (q (w 0xccc13a84d1065a 0x73448c84270842 0x24641e180710b5e 0x1bcc35881c3004a) (w 0x24fa012c0210976 0xfc443880a7021e 0xe0c020872f0656 0x30c21d803107c6)) (q (w 0x39412f842f085a 0x12ec3588335034a 0x21c38387130cde 0x2400386f30042) (w 0x148c24288cc800f 0xdfc0a980a71422 0x1d22004c72f021e 0xfc400482bf026a))) (q (q (w 0x2daa004c6f30e5e 0xe0c01280e3027a 0x43c1bf875d014e 0x1ac40e18009120a) (w 0x1c01380050e26 0x16054866f0042 0x1e3ae828d081d 0x260a8805b00bd)) (q (w 0x1602012c00309f9 0xc29940278006 0x1c600184f08083 0xc7a039c0031631) (w 0xc082407f8006 0xf6001803c8103 0x15a001c0030059 0x112c457402d8976))))) (q (q (q (q (w 0x1dc1c0405780de 0x104038859900da 0x1061f683ef007a 0x4a036c4b7012d) (w 0x206c0e7404f809e 0x160c25d86a7033a 0x1be009830b0612 0x13c0ce8047039d)) (q (w 0xc2c184858300de 0xdcc0d740478026 0x14c3fb803b0df6 0x26ea01dc013008e) (w 0x4c02383090376 0x277a009c03b0b06 0xee33383751082 0x11e01c88fd11c5))) (q (q (w 0x8425b885f0ce5 0xaf201dc9df0076 0x217a027c1d103b2 0x1ac03040538432) (w 0x9040e882770fce 0x12a030c1a10406 0x212a029c02100a6 0x2943a4406f8342)) (q (w 0x3c09c887f0d7e 0x132c316806f0e1a 0x26dc3dd8277052e 0xe41e587830816) (w 0x740d0804b0dca 0x1be01084bb0d52 0x6fc3d582171049 0x8425d86a900de)))) (q (q (q (w 0xda029c0530e0e 0xabc20987050362 0x3405b80b10692 0x1c0413a80450456) (w 0xfac572400d8d7e 0x1c14232893508a2 0x6640f781b1036a 0x1d2c2b08791001a)) (q (w 0x65c14582f50ae2 0xb1c161870d131a 0xbc33d87030036 0x14425d86a90052) (w 0x1c0400a862d0d7e 0x14c05480210076 0x23ec1be803c806f 0xaac465848b0e0e))) (q (q (w 0x1c0c17985710ac2 0x1d4c2d580790096 0x32c0398071006e 0xa4025867b0192) (w 0x1afc02884bb0d52 0x8438080150c5a 0x2a401d807500f6 0x9dc3ad403d80a6)) (q (w 0x344b587070482 0x1cdc2b885230f2e 0xb1c386802f0036 0xf40a887bf03d2) (w 0x12c25d86a90052 0x2a400a86bf00a2 0x36010803b00a6 0x135c256843b0065)))))) (q (q (q (q (q (w 0xce1dc826b09aa 0xfa41a483ef069d 0x1cc1c3822f11f6 0x3401980370afa) (w 0x7a400d82c70e1a 0x148c3df87970fb6 0x1b9403a803d02a2 0xa4017804b0cf6)) (q (w 0x1afc02884bb0d52 0x2a4010803b0e02 0x9dc120400d80a6 0x1e40f982f50332) (w 0x149c39b85490ae2 0x1aa4014800d0eca 0x8435f84bb0096 0x14c05487010076))) (q (q (w 0xfc0658066801b 0x6640d287f70ff2 0xbd413b825f0d5a 0x18b433d87030076) (w 0x2a4014800d002a 0x1e4014401b80a6 0xa8c16c81f08067 0x15c439b874b02a6)) (q (w 0x1c0401d80330036 0x6e00680530152 0x3041c1800f07c9 0x10b401c84370062) (w 0xac1338335085e 0x8454182b9021e 0x27c01182db0e02 0xcd4009400f8dca)))) (q (q (q (w 0xe40cc842f1052 0x3c0d881c303de 0x1d2c0548021013e 0xd5c001400f8f22) (w 0x45c20783e702a2 0x15c43c8873707e6 0xaea001c5790b6e 0x6640d281ef0056)) (q (w 0x1d2c054800f04be 0x15c4001864900f2 0x18b433d87030e02 0x1ec014800d002a) (w 0x2a401d801b00ea 0x1e417a400380a6 0x14c054802904ee 0x694057400f8006))) (q (q (w 0x34007825f0d5a 0x23f43b9801e801f 0x774112804f0086 0x60c006802100ba) (w 0x6943fb8053002a 0xbc006825f0d5a 0x2a400d89d700d6 0x1c1a006c00f00a6)) (q (w 0x1d6c101811306a6 0x3413b82f505e2 0x2a40148003001e 0xe010804b00a6) (w 0x8400184bb0d51 0x232c41786548007 0x1cd2006c021096e 0x8425b800d1196))))) (q (q (q (q (w 0x24d43268046801b 0x1cb4003872f0042 0x3401084b70de6 0x103c3af83eb07e6) (w 0x104088400781d2 0x54c0a8807d0196 0xfc41f9800c801f 0x1f4088400d87d6)) (q (w 0x2a0a009c117135e 0x43c365848912ba 0xd1c52888770f26 0x19544a284b70e4e) (w 0x1a0c30f800d0026 0x12dc001803b1196 0x3601780590042 0x1374066805f0661))) (q (q (w 0x18c034800502aa 0xbc02c81230722 0x19fc01d800300b6 0x1601084b70e5a) (w 0x186c0028371001d 0x1e442e3800d0cfe 0x16ec2d8852b0b1e 0xec0108371000e)) (q (w 0xdd400183730006 0xdd400140058006 0x1c9c1ac85be800f 0x12dc07488cb0c3e) (w 0xabc363400d8042 0x119422881b10386 0x1fc00687230e5e 0xf9c242848b0686)))) (q (q (q (w 0x1f6c3de83e514a2 0x1c00485230f2e 0xdcc206836f0102 0xc00283c9079a) (w 0x842004c0210076 0xa1c0dc82f503ea 0x9340cb400d8322 0x148c3de87370ae2)) (q (w 0xd4077400f82aa 0x93405f800f0516 0x145429187bd0a22 0x55439b85710a4a) (w 0xdb41a3800c801f 0x93c0778019002e 0x3c0f582f105a6 0x14542a485930ae2))) (q (q (w 0x55429285270e6e 0x45c02f802500fa 0x240918121023e 0xbc02c8373000e) (w 0xf24013840d0076 0x15b42a88543079a 0x14001836f0102 0x19fc4658682800b)) (q (w 0x12dc0018373000a 0x2c00140058042 0x1401084bb0022 0x1e1b98002800b) (w 0x1c5c00388cb0e25 0x160108005096e 0x840d0825f0481 0xdcc465818e8013))))))) (q (q (q (q (w 0x6540c9831b0006 0x12dc38f831d062e 0x22002c021000a 0x18ca004c015052e) (w 0x1400480071196 0x1242758056800f 0x1eac16082c7037e 0x2664030806500d6)) (q (w 0x1b2c1e18123065e 0x74001803b009a 0x540708ad30342 0x2601084b70e2e) (w 0x12dc00480011125 0x5400380210342 0x25bc42280388003 0x41db87e5033a))) (q (q (w 0x15940038021002a 0x60028021000e 0x42003c4bb0c4d 0x1c00a821f07a2) (w 0xdd43048021000a 0x400183730d62 0xb2000c0210976 0x8540bb4003805e)) (q (w 0x160ac82fd042e 0x5dc415821f06b9 0x1e0008015000a 0x1c010885f00d9) (w 0xd740008015000a 0x5400080051056 0xbc25d8054800b 0x23b41ae4007802a)))) (q (w 0x14003882b03c2 0x82002c0010042 0x1400084e50006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h40 h48 h59 h86 h95 h107 h112 h115 h119 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1181 u95 95) u119 119),Z2374,Z3896⟩,⟨Z320,Z1401,(R (R Z2911 u104 104) u128 128),Z4011⟩,⟨Z608,(R u34 (R u1 Z1663 1) 34),Z3333,(R (R Z4104 u103 103) u109 109)⟩,⟨(R (R Z825 u79 79) u112 112),(R u40 Z2034 40),Z3633,(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z103 1),(R u86 Z1222 86),(R u115 Z2623 115),Z3917⟩,⟨(R u1 Z408 1),(R (R Z1446 u84 84) u90 90),Z2977,Z4034⟩,⟨Z633,(R u98 Z1730 98),Z3460,Z4151⟩,⟨(R u115 Z961 115),(R u98 Z2148 98),Z3725,(R u115 Z961 115)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1286 u81 81) u90 90),Z2700,Z3944⟩,⟨Z486,Z1500,(R u59 Z3074 59),(R Z4055 u109 109)⟩,⟨Z713,(R u98 Z1841 98),Z3524,Z713⟩,⟨(R u86 Z1057 86),(R u111 (R u107 Z2214 107) 111),Z3793,(R u86 Z1057 86)⟩⟩,⟨⟨(R u86 Z283 86),(R u59 Z1357 59),Z2782,(R Z3966 u79 79)⟩,⟨(R u107 Z548 107),(R u86 Z1540 86),(R (R Z3201 u61 61) u64 64),Z4078⟩,⟨Z783,(R u98 Z1937 98),Z3589,Z783⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2275 u112 112),Z3848,(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1191,(R (R Z2378 u109 109) u112 112),Z3901⟩,⟨(R (R Z352 u79 79) u103 103),Z1407,(R u59 Z2926 59),Z4018⟩,⟨Z615,(R u98 (R u65 Z1689 65) 98),Z3341,(R Z4111 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2088 u43 43),Z3651,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1233 u84 84),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3924⟩,⟨(R u1 Z424 1),(R (R Z1469 u31 31) u61 61),Z2994,(R Z4038 u103 103)⟩,⟨Z650,(R u98 Z1736 98),Z3465,Z4161⟩,⟨(R u18 Z971 18),(R u98 Z2157 98),Z3738,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),(R (R Z2726 u55 55) u61 61),(R Z3949 u103 103)⟩,⟨Z512,Z1507,Z3111,Z4062⟩,⟨Z721,Z1867,Z3540,Z721⟩,⟨Z1064,(R u48 Z2236 48),Z3803,Z1064⟩⟩,⟨⟨(R u86 Z293 86),Z1370,Z2793,(R (R Z3971 u79 79) u109 109)⟩,⟨Z565,(R Z1549 u90 90),(R (R Z3224 u125 125) u128 128),(R Z4084 u109 109)⟩,⟨Z789,(R Z1955 u104 104),Z3596,Z789⟩,⟨Z1132,(R (R Z2302 u47 47) u61 61),Z3856,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1205 u22 22),Z2488,Z3905⟩,⟨Z396,Z1418,Z2948,(R Z4022 u103 103)⟩,⟨Z619,(R u34 Z1714 34),Z3420,(R Z4128 u109 109)⟩,⟨(R u18 Z891 18),Z2117,Z3682,(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1259,Z2647,Z3935⟩,⟨(R u65 Z440 65),Z1478,(R (R Z3015 u90 90) u114 114),Z4046⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1770 u43 43) u51 51),Z3491,Z4165⟩,⟨Z1023,(R u98 Z2163 98),Z3758,Z1023⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),(R (R Z2750 u119 119) u125 125),Z3957⟩,⟨Z520,Z1516,(R (R Z3118 u123 123) u128 128),Z4066⟩,⟨(R (R Z747 u31 31) u47 47),Z1888,Z3551,(R (R Z747 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z2247 u43 43),Z3813,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z309,(R (R Z1390 u95 95) u123 123),(R Z2800 u114 114),(R Z3978 u79 79)⟩,⟨Z588,(R (R Z1629 u31 31) u64 64),Z3317,Z4095⟩,⟨Z794,(R u48 (R u40 Z2016 40) 48),Z3614,Z794⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2332 48),Z3868,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u86 Z1212 86),(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨(R Z403 u104 104),Z1439,(R (R Z2961 u123 123) u125 125),Z4030⟩,⟨Z625,(R u34 Z1723 34),Z3451,(R Z4132 u109 109)⟩,⟨Z917,(R u34 Z2131 34),Z3690,Z917⟩⟩,⟨⟨Z185,Z1277,(R u115 Z2679 115),Z3939⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),(R u63 (R u59 Z3025 59) 63),Z4050⟩,⟨Z695,(R u98 Z1827 98),Z3498,Z695⟩,⟨(R Z1048 u22 22),(R u111 (R u107 Z2203 107) 111),Z3763,(R Z1048 u22 22)⟩⟩,⟨⟨Z244,Z1349,Z2761,(R Z3961 u79 79)⟩,⟨Z541,Z1530,Z3177,Z4074⟩,⟨Z777,(R u40 (R u34 Z1917 34) 40),Z3575,Z777⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u107 Z2258 107),Z3826,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z316,Z1395,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3985⟩,⟨Z597,(R (R Z1654 u95 95) u128 128),Z3323,Z4099⟩,⟨Z814,(R u48 (R u40 Z2025 40) 48),Z3618,Z814⟩,⟨Z1167,(R u48 Z2342 48),Z3878,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1182,Z2375,(R Z3897 u79 79)⟩,⟨Z329,Z1402,Z2912,Z4013⟩,⟨Z610,(R u34 (R u1 Z1666 1) 34),Z3335,(R Z4106 u103 103)⟩,⟨(R (R Z826 u79 79) u112 112),Z2064,Z3637,(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z115 65),(R u86 Z1223 86),(R u115 Z2624 115),Z3918⟩,⟨(R u1 Z417 1),Z1447,Z2978,Z4035⟩,⟨Z634,(R u98 Z1731 98),Z3462,Z4158⟩,⟨(R u115 Z962 115),(R u98 Z2151 98),Z3729,(R u115 Z962 115)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨Z498,Z1501,(R u59 Z3075 59),Z4057⟩,⟨Z718,Z1852,Z3525,Z718⟩,⟨(R u86 Z1058 86),(R (R u107 Z2220 107) u123 123),Z3794,(R u86 Z1058 86)⟩⟩,⟨⟨(R u86 Z287 86),(R u59 Z1361 59),(R u86 Z2783 86),(R Z3967 u79 79)⟩,⟨(R u107 Z554 107),(R u86 Z1541 86),Z3220,(R Z4079 u103 103)⟩,⟨(R u48 Z784 48),(R u98 Z1938 98),Z3591,(R u48 Z784 48)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2297 u47 47) u61 61),Z3849,(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1192,(R (R Z2379 u109 109) u112 112),Z3902⟩,⟨Z353,Z1411,(R u59 Z2928 59),Z4019⟩,⟨Z616,(R u98 (R u65 Z1692 65) 98),Z3375,(R Z4112 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2093 107),Z3661,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3925⟩,⟨(R u1 Z426 1),(R (R Z1470 u31 31) u61 61),Z2997,(R Z4040 u109 109)⟩,⟨Z652,(R u98 Z1739 98),Z3467,Z4162⟩,⟨(R u18 Z972 18),(R u98 Z2158 98),Z3739,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),Z2732,(R Z3951 u109 109)⟩,⟨Z513,Z1510,Z3112,Z4063⟩,⟨Z722,Z1872,Z3542,Z722⟩,⟨Z1065,(R u48 Z2240 48),Z3806,Z1065⟩⟩,⟨⟨Z300,Z1375,(R u86 Z2794 86),(R Z3973 u79 79)⟩,⟨Z568,Z1606,(R (R Z3225 u125 125) u128 128),Z4089⟩,⟨(R u48 Z790 48),(R u40 Z1962 40),Z3602,(R u48 Z790 48)⟩,⟨Z1135,Z2329,Z3860,Z1135⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z1208 u22 22),(R Z2512 u51 51),(R Z3906 u103 103)⟩,⟨Z400,Z1426,Z2958,(R Z4024 u109 109)⟩,⟨Z620,(R u34 Z1715 34),Z3424,(R Z4129 u109 109)⟩,⟨(R u18 Z893 18),(R u34 Z2119 34),Z3684,(R u18 Z893 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1260,(R Z2670 u51 51),Z3936⟩,⟨(R u65 Z443 65),Z1479,(R (R Z3016 u90 90) u114 114),Z4047⟩,⟨(R (R Z670 u79 79) u109 109),(R u115 (R u107 Z1780 107) 115),Z3493,Z4166⟩,⟨Z1037,Z2166,Z3759,Z1037⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1308 18),(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨Z524,(R Z1525 u22 22),(R (R Z3119 u123 123) u128 128),(R Z4067 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1900 u103 103) u109 109),Z3553,(R (R Z748 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u107 Z2252 107),Z3816,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),Z2859,(R Z3979 u79 79)⟩,⟨Z592,(R (R Z1630 u31 31) u64 64),Z3318,Z4096⟩,⟨(R u48 Z795 48),(R u48 (R u40 Z2019 40) 48),Z3615,(R u48 Z795 48)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2333 48),Z3873,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1216,(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨(R Z404 u104 104),(R (R Z1441 u84 84) u90 90),(R (R Z2964 u123 123) u125 125),Z4031⟩,⟨Z627,(R u34 Z1724 34),Z3452,Z4145⟩,⟨Z922,(R u34 Z2132 34),Z3697,Z922⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1280,(R u115 Z2681 115),(R Z3940 u79 79)⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),(R u63 (R u59 Z3031 59) 63),Z4051⟩,⟨Z698,(R u98 Z1828 98),Z3500,Z698⟩,⟨(R u86 Z1051 86),(R u107 Z2205 107),Z3764,(R u86 Z1051 86)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u59 Z1350 59),(R Z2776 u22 22),(R Z3963 u79 79)⟩,⟨(R u107 Z542 107),(R u86 Z1534 86),(R (R Z3198 u61 61) u64 64),Z4075⟩,⟨Z778,(R u40 (R u34 Z1918 34) 40),Z3578,Z778⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u107 Z2259 107),Z3827,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z317,Z1397,(R (R Z2907 u119 119) u128 128),(R Z3993 u103 103)⟩,⟨Z603,(R (R Z1655 u95 95) u128 128),Z3325,Z4100⟩,⟨Z815,(R u48 (R u40 Z2026 40) 48),Z3619,Z815⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2343 48),Z3879,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1187,(R (R Z2376 u109 109) u112 112),Z3898⟩,⟨Z332,Z1404,(R u59 Z2915 59),Z4015⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),Z3337,(R Z4109 u103 103)⟩,⟨(R (R Z827 u79 79) u112 112),Z2070,Z3639,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z116 65),(R u86 Z1224 86),(R u115 Z2630 115),(R Z3919 u79 79)⟩,⟨(R u1 Z420 1),Z1455,Z2989,Z4036⟩,⟨Z637,(R u98 Z1732 98),Z3463,Z4159⟩,⟨(R u115 Z963 115),(R u98 Z2152 98),Z3733,(R u115 Z963 115)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1293 18),(R (R Z2722 u55 55) u61 61),Z3946⟩,⟨(R (R Z509 u66 66) u90 90),Z1503,(R u59 Z3081 59),Z4060⟩,⟨Z719,Z1854,Z3536,Z719⟩,⟨(R u86 Z1059 86),Z2223,Z3799,(R u86 Z1059 86)⟩⟩,⟨⟨Z288,(R Z1362 u31 31),(R u86 Z2788 86),(R Z3968 u79 79)⟩,⟨(R u107 Z558 107),Z1542,Z3221,(R Z4080 u103 103)⟩,⟨(R u48 Z786 48),(R u98 Z1948 98),Z3594,(R u48 Z786 48)⟩,⟨(R u86 Z1126 86),(R (R Z2299 u47 47) u61 61),Z3854,(R u86 Z1126 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1200,(R u48 (R u40 Z2446 40) 48),Z3903⟩,⟨Z381,Z1412,Z2946,Z4020⟩,⟨Z617,(R u98 (R u65 Z1694 65) 98),Z3378,(R Z4113 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2106 107),Z3668,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1236,(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3928 u103 103)⟩,⟨(R u65 Z434 65),(R (R Z1471 u31 31) u61 61),Z3003,Z4042⟩,⟨(R (R Z666 u79 79) u109 109),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3488,Z4163⟩,⟨(R u18 Z974 18),(R u98 Z2160 98),Z3741,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨Z517,Z1512,Z3113,Z4064⟩,⟨Z723,Z1874,Z3543,Z723⟩,⟨Z1069,(R u48 Z2241 48),Z3808,Z1069⟩⟩,⟨⟨Z302,Z1381,(R u86 Z2795 86),(R Z3976 u79 79)⟩,⟨Z569,Z1617,(R (R Z3226 u125 125) u128 128),Z4093⟩,⟨(R u48 Z792 48),(R (R Z1984 u47 47) u55 55),Z3604,(R u48 Z792 48)⟩,⟨(R Z1150 u31 31),(R u48 Z2330 48),Z3861,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1210 86),(R u115 Z2525 115),(R Z3908 u109 109)⟩,⟨(R Z401 u104 104),Z1427,(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨Z621,(R u34 Z1716 34),Z3434,(R Z4130 u109 109)⟩,⟨(R u18 Z898 18),(R u34 Z2125 34),Z3686,(R u18 Z898 18)⟩⟩,⟨⟨Z149,Z1273,(R Z2671 u51 51),Z3937⟩,⟨(R u65 Z446 65),Z1490,(R (R Z3017 u90 90) u114 114),Z4048⟩,⟨Z693,(R u115 (R u107 Z1792 107) 115),Z3495,Z4167⟩,⟨Z1038,(R u111 (R u107 Z2197 107) 111),Z3760,Z1038⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2753,Z3959⟩,⟨Z529,(R u86 Z1528 86),(R (R Z3120 u123 123) u128 128),(R Z4069 u109 109)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1904 u103 103) u109 109),Z3560,(R (R Z749 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u107 Z2253 107),Z3817,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z314,(R (R Z1393 u95 95) u123 123),Z2872,(R Z3980 u79 79)⟩,⟨Z594,(R (R Z1631 u31 31) u64 64),Z3319,Z4097⟩,⟨(R u48 Z796 48),(R u48 (R u40 Z2020 40) 48),Z3616,(R u48 Z796 48)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2339,Z3874,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1217,(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨(R Z405 u104 104),(R (R Z1442 u84 84) u90 90),Z2965,Z4032⟩,⟨Z628,(R u34 Z1726 34),Z3456,Z4147⟩,⟨(R Z941 u51 51),(R u34 Z2137 34),Z3703,(R Z941 u51 51)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1282 u81 81) u90 90),Z2690,Z3941⟩,⟨(R Z483 u2 2),(R (R Z1497 u95 95) u125 125),(R u59 (R (R Z3042 u43 43) u51 51) 59),Z4052⟩,⟨Z701,(R u98 Z1829 98),Z3505,Z701⟩,⟨(R u86 Z1052 86),(R u111 (R u107 Z2207 107) 111),Z3773,(R u86 Z1052 86)⟩⟩,⟨⟨(R u86 Z276 86),(R u59 Z1351 59),(R Z2779 u22 22),(R Z3964 u79 79)⟩,⟨Z546,(R u86 Z1535 86),(R (R Z3199 u61 61) u64 64),Z4076⟩,⟨Z780,(R u34 Z1924 34),Z3579,Z780⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2265,Z3829,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z318,Z1399,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3997 u109 109)⟩,⟨Z604,(R (R Z1656 u95 95) u128 128),Z3327,Z4101⟩,⟨Z817,(R u48 (R u40 Z2028 40) 48),Z3620,Z817⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 Z2344 48),Z3881,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1190,(R (R Z2377 u109 109) u112 112),Z3900⟩,⟨(R (R Z348 u79 79) u103 103),Z1406,Z2922,Z4017⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z3339,(R Z4110 u103 103)⟩,⟨(R (R Z828 u79 79) u112 112),Z2083,Z3641,(R (R Z828 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z117 65),Z1228,(R u115 Z2636 115),Z3923⟩,⟨(R u1 Z423 1),(R Z1468 u31 31),Z2992,Z4037⟩,⟨Z643,(R u98 Z1735 98),Z3464,Z4160⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z2154 98),Z3735,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1296 18),(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨(R (R Z510 u66 66) u90 90),Z1504,(R Z3097 u64 64),Z4061⟩,⟨Z720,Z1866,Z3538,Z720⟩,⟨Z1063,(R u48 Z2235 48),Z3801,Z1063⟩⟩,⟨⟨(R u86 Z289 86),Z1369,(R u86 Z2789 86),(R (R Z3969 u79 79) u103 103)⟩,⟨(R Z559 u79 79),(R u86 Z1546 86),Z3222,(R Z4083 u109 109)⟩,⟨(R u48 Z787 48),(R u98 Z1949 98),Z3595,(R u48 Z787 48)⟩,⟨Z1129,(R (R Z2300 u47 47) u61 61),Z3855,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1202,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3904⟩,⟨Z384,Z1413,Z2947,Z4021⟩,⟨Z618,(R u98 (R u65 Z1695 65) 98),Z3412,(R Z4125 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2115 u109 109),Z3680,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1254,(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z3930 u109 109)⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),(R (R Z3013 u90 90) u114 114),Z4045⟩,⟨(R (R Z667 u79 79) u109 109),Z1746,Z3489,Z4164⟩,⟨(R u18 Z981 18),(R u98 Z2161 98),Z3756,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1305 18),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨Z518,Z1513,Z3117,Z4065⟩,⟨(R Z745 u31 31),Z1875,Z3547,(R Z745 u31 31)⟩,⟨(R Z1075 u81 81),(R u48 Z2242 48),Z3809,(R Z1075 u81 81)⟩⟩,⟨⟨Z308,(R (R Z1389 u95 95) u123 123),(R u86 Z2799 86),(R Z3977 u79 79)⟩,⟨Z586,(R (R Z1628 u31 31) u64 64),(R (R Z3227 u125 125) u128 128),Z4094⟩,⟨(R u48 Z793 48),(R u48 (R u40 Z2013 40) 48),Z3613,(R u48 Z793 48)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2331 48),Z3866,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u86 Z1211 86),(R (R Z2539 u81 81) u114 114),Z3910⟩,⟨(R Z402 u104 104),Z1430,(R (R Z2960 u123 123) u125 125),Z4029⟩,⟨Z622,(R u34 Z1721 34),Z3445,(R Z4131 u109 109)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u34 Z2126 34),Z3688,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩⟩,⟨⟨Z172,Z1274,(R u115 Z2678 115),Z3938⟩,⟨(R u65 Z449 65),(R Z1494 u95 95),(R u63 (R u59 Z3019 59) 63),Z4049⟩,⟨Z694,(R u40 (R u34 Z1810 34) 40),Z3496,Z694⟩,⟨(R Z1044 u22 22),(R u111 (R u107 Z2201 107) 111),Z3762,(R Z1044 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),(R u59 Z1345 59),Z2755,Z3960⟩,⟨(R Z536 u43 43),Z1529,(R (R Z3122 u123 123) u128 128),Z4071⟩,⟨(R (R Z750 u31 31) u47 47),(R u40 (R u34 Z1906 34) 40),Z3561,(R (R Z750 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u107 Z2257 107),Z3823,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z315,Z1394,(R (R Z2881 u55 55) u64 64),Z3983⟩,⟨Z596,Z1649,Z3321,Z4098⟩,⟨(R u48 Z797 48),(R u40 Z2021 40),Z3617,(R u48 Z797 48)⟩,⟨Z1158,(R u48 Z2341 48),Z3875,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,(R u34 (R u18 Z2561 18) 34),Z3916⟩,⟨Z406,(R (R Z1444 u84 84) u90 90),Z2966,Z4033⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),Z3458,Z4149⟩,⟨Z960,(R u98 Z2145 98),Z3706,Z960⟩⟩,⟨⟨Z194,(R (R Z1285 u81 81) u90 90),(R (R Z2699 u84 84) u114 114),Z3943⟩,⟨(R Z484 u2 2),(R (R Z1499 u95 95) u125 125),Z3071,(R Z4053 u103 103)⟩,⟨Z711,(R u98 Z1839 98),Z3517,Z711⟩,⟨(R u86 Z1053 86),(R u111 (R u107 Z2209 107) 111),Z3774,(R u86 Z1053 86)⟩⟩,⟨⟨(R u86 Z281 86),(R u59 Z1356 59),Z2781,(R Z3965 u79 79)⟩,⟨(R u107 Z547 107),Z1536,(R (R Z3200 u61 61) u64 64),Z4077⟩,⟨(R u48 Z781 48),(R u98 Z1936 98),Z3582,(R u48 Z781 48)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2269,Z3830,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z319,Z1400,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4009⟩,⟨Z607,(R (R Z1657 u95 95) u128 128),Z3328,Z4102⟩,⟨Z820,(R u48 (R u40 Z2031 40) 48),Z3632,Z820⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 Z2345 48),Z3895,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
