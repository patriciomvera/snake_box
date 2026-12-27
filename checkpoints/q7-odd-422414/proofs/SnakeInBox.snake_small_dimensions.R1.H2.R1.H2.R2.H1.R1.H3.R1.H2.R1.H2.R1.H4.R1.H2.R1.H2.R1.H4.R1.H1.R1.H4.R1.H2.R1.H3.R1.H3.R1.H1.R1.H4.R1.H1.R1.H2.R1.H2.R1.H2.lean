import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2563793 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113261912113206) (lf 155659) (lf 155659)) (lf 1450033) (lf 7852433429) (lf 8389566573)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101167352135830) (lf 14967005387) (lf 3309875)) (node (lf 10805829775) (lf 1679561) (lf 1612345848116068390) (lf 3342697)) (node (lf 12282355879) (lf 8707854109071898132620) (lf 141303419117745) (lf 10201563160))) (node (node (node (lf 10268844169) (lf 15369453626) (lf 10268844169) (lf 10268844169)) (lf 132503030849705) (lf 1540279456911376406) (lf 141303889133792)) (node (node (lf 47830836387863) (lf 133057014022256) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023593) (lf 123709890928797) (lf 3547567)) (node (lf 53328528777241) (lf 14430052551) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 11879653513) (lf 53331750412361) (lf 134706483585203) (lf 136349911810076))) (node (node (node (lf 112161730035853) (lf 1015872) (lf 112161730035853) (lf 112161730035853)) (lf 1482805) (lf 66526426882073) (lf 3457297)) (node (lf 1253401) (lf 3959840811) (lf 1585320401323098144) (lf 3539279)) (node (lf 123705863905425) (lf 14564270279) (lf 15906660523) (lf 85771570872336)) (node (lf 3020251149) (lf 132506252353743) (lf 134706483601589) (lf 136350046027806))) (node (node (node (lf 113811198713999) (lf 133054732320846) (lf 113811198713999) (lf 113811198713999)) (lf 16443187381) (lf 136904298930389) (lf 3309861)) (node (lf 12483543196) (lf 95509714816837451367415836) (lf 16309346531) (lf 3514795)) (node (lf 1876141) (lf 7315497035) (lf 1080994217999302828) (lf 9664692240)) (node (lf 15906218125) (lf 47834460741651) (lf 136905641238745) (lf 102266258800686)))) (node (node (node (node (lf 1237129) (lf 15369420854) (lf 1237129) (lf 1237129)) (lf 35737416622097) (lf 14295916693) (lf 8389500989)) (node (node (lf 3422724115) (lf 16107044965) (lf 3422724115) (lf 3422724115)) (lf 35737953558581) (lf 122060556353738) (lf 3473719)) (node (lf 18144022470681) (lf 1876173) (lf 127558852821190) (lf 3375473)) (node (lf 1384489) (lf 12322785372643846045710) (lf 1153054011597390000) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 1080961229026328744) (lf 8191327264458147414166) (lf 3285391)) (node (node (lf 47832446984211) (lf 16241361010) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 15101321431) (lf 3260741)) (node (lf 35736342700049) (lf 15503843527) (lf 132506789404873) (lf 3162491)) (node (lf 8560118009301034123400) (lf 62127843434513) (lf 134156727763122) (lf 100066161770526))) (node (node (node (lf 43432789811215) (lf 827459) (lf 43432789811215) (lf 43432789811215)) (lf 4094107701) (lf 53332287234073) (lf 3391773)) (node (lf 119307817394327) (lf 103366643826858) (lf 141302345474257) (lf 3359063)) (node (lf 1008894837687255184) (lf 15638143177) (lf 15839346858) (lf 100065222246416)) (node (lf 7315267629) (lf 123709085556881) (lf 2039929) (lf 12482723875))) (node (node (node (lf 113811198828687) (lf 14362124374) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 123709622395033) (lf 3162411)) (node (lf 10478164998020239958028) (lf 103915929829532) (lf 893029) (lf 3260771)) (node (lf 30239724216359) (lf 5436448781) (lf 1657386792527921232) (lf 100065759117336)) (node (lf 11142049619144025096206) (lf 16309199059) (lf 141303956054201) (lf 117659421818926)))) (node (node (node (node (lf 1368207) (lf 136351656640566) (lf 1368207) (lf 1368207)) (lf 62126769446957) (lf 16443482325) (lf 68727329235005)) (node (node (lf 10182981059645284720658) (lf 16643981413) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737953558553) (lf 68725987057741) (lf 3277117)) (node (lf 18144022437905) (lf 56630151028807) (lf 1908841) (lf 3506545)) (node (lf 3288670217) (lf 999913480378728646) (lf 7852679251) (lf 113260167282716))) (node (node (node (lf 5033287691) (lf 14362001472) (lf 5033287691) (lf 5033287691)) (lf 92487031319405306755432466) (lf 999917328870719638) (lf 3449251)) (node (lf 118208171548823) (lf 136901614280857) (lf 1827023) (lf 3162443)) (node (lf 88521357631641) (lf 5436416071) (lf 136905372803273) (lf 3309947)) (node (lf 102816082665643) (lf 53331750363153) (lf 68727597867123) (lf 113260301500446))) (node (node (node (lf 43433863536651) (lf 16643981379) (lf 43433863536651) (lf 43433863536651)) (lf 7852236853) (lf 136903762043093) (lf 3440927)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 8302034753247350751392) (lf 3539287)) (node (lf 811043) (lf 1486229663507824650) (lf 68727060930637) (lf 113259361976336)) (node (lf 12684992683) (lf 132505178546321) (lf 66527500640313) (lf 14362001443))) (node (node (node (lf 44533509529617) (lf 133055269191766) (lf 44533509529617) (lf 44533509529617)) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3359023)) (node (lf 8117414157133615890572) (lf 1441187618913386528) (lf 1941733) (lf 3408231)) (node (lf 10846928735012546469922) (lf 14832738507) (lf 141303419347177) (lf 113259898847256)) (node (lf 1360112928808026126) (lf 5973385299) (lf 1153058410180837560) (lf 126455514972206)))) (node (node (node (node (lf 1630375) (lf 113262180548666) (lf 1630375) (lf 1630375)) (lf 91880723694654925561987088) (lf 48934106587159) (lf 2097374)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 15101305037) (lf 3440961)) (node (lf 53328528793617) (lf 118211393167559) (lf 66527500755017) (lf 3342709)) (node (lf 11879653543) (lf 999912930287337614) (lf 7718199347) (lf 15369207836))) (node (node (node (lf 112710479126669) (lf 15435874368) (lf 112710479126669) (lf 112710479126669)) (lf 133603213631667) (lf 53332287348809) (lf 3383707)) (node (lf 12282224791) (lf 1116994424494424216) (lf 14966972575) (lf 3359055)) (node (lf 123705863954577) (lf 7047094345) (lf 8855486620552901755048) (lf 3416479)) (node (lf 102266259734699) (lf 114912858316945) (lf 112434528969722038816768052) (lf 15369224222))) (node (node (node (lf 11745239183) (lf 13825253454) (lf 11745239183) (lf 11745239183)) (lf 12148170901) (lf 123709622509721) (lf 3178789)) (node (lf 12550660253) (lf 68723839311925) (lf 9445746396616225063072) (lf 3408225)) (node (lf 1417385) (lf 1695947) (lf 16175177933) (lf 126453501706256)) (node (lf 11879686285) (lf 8855446076609906933904) (lf 1693419987324829752) (lf 16241279011))) (node (node (node (lf 114910844690577) (lf 15369764960) (lf 114910844690577) (lf 114910844690577)) (lf 101717107859607) (lf 14967087307) (lf 3522863)) (node (lf 157232310509582) (lf 680003) (lf 57731273482279) (lf 3539303)) (node (lf 127005338443943) (lf 15906513101) (lf 141303419347121) (lf 126454038577176)) (node (lf 96768768688294) (lf 6241853525) (lf 1024115) (lf 11677958190))))) (node (node (node (node (node (lf 548875) (lf 117659958689846) (lf 548875) (lf 548875)) (lf 35737416622125) (lf 14564368595) (lf 8389566557)) (node (node (lf 7674638256168252850312) (lf 15033401440) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167352037526) (lf 1827027) (lf 3326259)) (node (lf 14966595743) (lf 1745097) (lf 1612345298024710182) (lf 3244397)) (node (lf 127005875364007) (lf 1695823) (lf 1153054011597586640) (lf 86871887822876))) (node (node (node (lf 11342651529) (lf 126456320278586) (lf 11342651529) (lf 11342651529)) (lf 132503030849681) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 47832447000599) (lf 136355548954736) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 123709890863261) (lf 3178821)) (node (lf 35736342732817) (lf 15503794375) (lf 108807751456828358694338600) (lf 3473785)) (node (lf 15637815465) (lf 62127843434569) (lf 133605898215603) (lf 10469998620))) (node (node (node (lf 1171471) (lf 13825065027) (lf 1171471) (lf 1171471)) (lf 4094074931) (lf 66526963769429) (lf 3277077)) (node (lf 48930482233367) (lf 12685107379) (lf 1585320401323032608) (lf 3162451)) (node (lf 725166411895472272) (lf 15638012103) (lf 15235375275) (lf 86871082516496)) (node (lf 7315234859) (lf 123709085573265) (lf 136905641074869) (lf 10604216350))) (node (node (node (lf 11745353871) (lf 136353267253326) (lf 11745353871) (lf 11745353871)) (lf 12685058197) (lf 123709622493337) (lf 3326245)) (node (lf 1286173) (lf 103916399665309) (lf 133056343867619) (lf 3539297)) (node (lf 1876149) (lf 5167996941) (lf 1974385) (lf 85772107743256)) (node (lf 8707709976289488486540) (lf 12470512450370236071954) (lf 136905641107641) (lf 11677466670)))) (node (node (node (node (lf 1368201) (lf 126456051843126) (lf 1368201) (lf 1368201)) (lf 62126769446959) (lf 14832836821) (lf 8389369917)) (node (node (lf 3422740499) (lf 16108003440) (lf 3422740499) (lf 3422740499)) (lf 31339772813337) (lf 1810525) (lf 3506487)) (node (lf 18144022470673) (lf 125358554317000) (lf 127558852821158) (lf 3441009)) (node (lf 3825541159) (lf 1504246261309063182) (lf 1153054011328954544) (lf 102265050841116))) (node (node (node (lf 1006739467) (lf 12483264570) (lf 1006739467) (lf 1006739467)) (lf 1080961228892078224) (lf 999917878962176150) (lf 3293443)) (node (node (lf 47832447049751) (lf 16644014200) (lf 47832447049751) (lf 47832447049751)) (lf 101717107875993) (lf 15101321423) (lf 3293509)) (node (lf 53328528744465) (lf 15503909063) (lf 132506789404841) (lf 3187075)) (node (lf 1400875) (lf 62128917192781) (lf 1099011914909499570) (lf 102265185058846))) (node (node (node (lf 43433863553039) (lf 15435874371) (lf 43433863553039) (lf 43433863553039)) (lf 3825639445) (lf 66526963769369) (lf 3522845)) (node (lf 119309428072601) (lf 1548349) (lf 141302345474209) (lf 3424599)) (node (lf 319523) (lf 15638012041) (lf 129757540335786) (lf 102264245534736)) (node (lf 4094009357) (lf 132505178579089) (lf 66528306077785) (lf 524323))) (node (node (node (lf 1187857) (lf 15369683030) (lf 1187857) (lf 1187857)) (lf 31339772698647) (lf 136904298930329) (lf 3244331)) (node (lf 10805813397) (lf 35738222010417) (lf 958565) (lf 3309923)) (node (lf 56628003282983) (lf 7315628109) (lf 1657386792527921200) (lf 102264782405656)) (node (lf 1360113478899417126) (lf 16309215443) (lf 136904835801273) (lf 123156980039726)))) (node (node (node (node (lf 1630351) (lf 12214829110) (lf 1630351) (lf 1630351)) (lf 35737416572945) (lf 14832803989) (lf 68726792364093)) (node (node (lf 99516339658901) (lf 16644874360) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023607) (lf 53332555702301) (lf 3350935)) (node (lf 35736342749209) (lf 56630687948871) (lf 66528037642343) (lf 3539313)) (node (lf 7046832169) (lf 936862535504150670) (lf 7852679219) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 15033172032) (lf 5033517067) (lf 5033517067)) (lf 102816619602099) (lf 1777753) (lf 3482023)) (node (lf 12282175639) (lf 136901614182553) (lf 1826975) (lf 3244363)) (node (lf 88521357631633) (lf 5973286983) (lf 136905372803241) (lf 3342715)) (node (lf 11745468587) (lf 62128917192721) (lf 66528306159669) (lf 117658348077086))) (node (node (node (lf 43433863667727) (lf 1015875) (lf 43433863667727) (lf 43433863667727)) (lf 7852171285) (lf 119311441764505) (lf 3473695)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 9445746397716005191840) (lf 3211609)) (node (lf 434217) (lf 13893214411) (lf 68727060930605) (lf 117657408552976)) (node (lf 11611234445) (lf 132506252353681) (lf 1693419988130267224) (lf 15033172003))) (node (node (node (lf 82209907429036952849072140) (lf 136353804124246) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3440943)) (node (lf 1302559) (lf 1441187618644951072) (lf 2007269) (lf 3424615)) (node (lf 10847144912192706764834) (lf 15906480331) (lf 132507057856721) (lf 117657945423896)) (node (lf 97318524510375) (lf 6241820755) (lf 1121530463204868280) (lf 131953073193006)))) (node (node (node (node (lf 891803995751956616) (lf 117660227125306) (lf 891803995751956616) (lf 891803995751956616)) (lf 97318524526737) (lf 48934106488855) (lf 17249018097)) (node (node (lf 17044108140563) (lf 133056342933606) (lf 17044108140563) (lf 17044108140563)) (lf 35737953542169) (lf 15101304989) (lf 3473729)) (node (lf 53330676293663) (lf 127007486189767) (lf 66527500754985) (lf 3252619)) (node (lf 12416524455) (lf 1712209) (lf 63228563054643) (lf 126454307012636))) (node (node (node (lf 112711552868493) (lf 16107044928) (lf 112711552868493) (lf 112711552868493)) (lf 102266796671155) (lf 66526963769431) (lf 3326217)) (node (lf 14429708439) (lf 1531963) (lf 1843297) (lf 3440975)) (node (lf 88521223381137) (lf 7047159881) (lf 9150634525732254580904) (lf 3506557)) (node (lf 1417261) (lf 123709085573321) (lf 112434676543674628493180980) (lf 126454441230366))) (node (node (node (lf 13892722831) (lf 15369617486) (lf 13892722831) (lf 13892722831)) (lf 16443154611) (lf 136903762043081) (lf 3195173)) (node (lf 1302685) (lf 35738221912093) (lf 1859683) (lf 3440993)) (node (lf 1482921) (lf 1679437) (lf 16175177901) (lf 131951059927056)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 141303956283625) (lf 16643981347))) (node (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 100617327796375) (lf 1827037) (lf 3309873)) (node (lf 1288047087694561294) (lf 811075) (lf 57731273252903) (lf 3178857)) (node (lf 12282306727) (lf 14027432077) (lf 141303419314385) (lf 131951596797976)) (node (lf 96768768688270) (lf 7852466261) (lf 1024059) (lf 102266795671606))))) (node (node (node (node (node (lf 1161964990027153418) (lf 123157516910646) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 26941189365777) (lf 14832804051) (lf 8389566525)) (node (node (lf 7674638256168252833928) (lf 15435874405) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100617260679318) (lf 1827019) (lf 3359031)) (node (lf 999887088878010510) (lf 1876169) (lf 128108608643271) (lf 3309933)) (node (lf 15503581351) (lf 44535523106831) (lf 1153054011597586608) (lf 10469269532))) (node (node (node (lf 13490135177) (lf 131953878499386) (lf 13490135177) (lf 13490135177)) (lf 132503030833297) (lf 118211661586583) (lf 3187075)) (node (node (lf 30238650327059) (lf 16107143280) (lf 30238650327059) (lf 30238650327059)) (lf 94300641405253634983526424) (lf 1008927826794610844) (lf 3195205)) (node (lf 53328528777233) (lf 127008023109831) (lf 108807751488355205353373736) (lf 3506553)) (node (lf 15637881001) (lf 62128917192783) (lf 134156727894226) (lf 10603487262))) (node (node (node (lf 17043571204107) (lf 14362001475) (lf 17043571204107) (lf 17043571204107)) (lf 3557187605) (lf 53332287332377) (lf 3424537)) (node (lf 84628054252200188107210772) (lf 12685107371) (lf 1585320401054597152) (lf 3277139)) (node (lf 1008894837821505688) (lf 14564335817) (lf 15839543498) (lf 9663963152)) (node (lf 4094042157) (lf 132505178595473) (lf 1103514964915290292) (lf 11677319203))) (node (node (node (lf 13892837519) (lf 13825441870) (lf 13892837519) (lf 13892837519)) (lf 16443220149) (lf 136903762026649) (lf 3162407)) (node (lf 51131384569877) (lf 103916399599773) (lf 827491) (lf 3162467)) (node (lf 125356406571176) (lf 6241787981) (lf 62129722499121) (lf 86871619387416)) (node (lf 1433647) (lf 14430150867) (lf 141303956185305) (lf 11677491246)))) (node (node (node (node (lf 1630345) (lf 131953610063926) (lf 1630345) (lf 1630345)) (lf 62125695688721) (lf 16443449557) (lf 68727329366109)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 68725987057749) (lf 3522871)) (node (lf 35736342749213) (lf 1630279) (lf 127558852591782) (lf 3457393)) (node (lf 7046766631) (lf 1504246261309030414) (lf 9445818463007429755056) (lf 10469507100))) (node (node (node (lf 5033271307) (lf 548928) (lf 5033271307) (lf 5033271307)) (lf 1466419) (lf 972895731106496662) (lf 3326211)) (node (lf 10671562903) (lf 136901614297257) (lf 15101321375) (lf 3342661)) (node (lf 53330676293657) (lf 1035945575865450695) (lf 136904835915977) (lf 3219847)) (node (lf 25841543503883) (lf 53331750395921) (lf 133605831098546) (lf 10603724830))) (node (node (node (lf 25840603750411) (lf 16107044931) (lf 25840603750411) (lf 25840603750411)) (lf 7852204085) (lf 103972048106303450790821912) (lf 3359007)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 141302345441489) (lf 3473751)) (node (lf 352291) (lf 8560262142083443769480) (lf 15168258218) (lf 9664200720)) (node (lf 7315365933) (lf 132506252353737) (lf 66528306077753) (lf 548899))) (node (node (node (lf 26940249612303) (lf 126458199326806) (lf 26940249612303) (lf 26940249612303)) (lf 1396146674501828646) (lf 136903761928345) (lf 3309867)) (node (lf 10537312397) (lf 1441187618913452080) (lf 1876195) (lf 3342691)) (node (lf 56628540153895) (lf 6241755149) (lf 1657386792527724592) (lf 10201071640)) (node (lf 1360113478899417102) (lf 133055269994707) (lf 1153058410180968664) (lf 11677769774)))) (node (node (node (node (lf 1368215) (lf 12482773050) (lf 1368215) (lf 1368215)) (lf 62126769446953) (lf 9003002018649834406036) (lf 14020088509751603462204)) (node (node (lf 117108525703317) (lf 1015909) (lf 117108525703317) (lf 117108525703317)) (lf 31339772715033) (lf 68725987057693) (lf 3375425)) (node (lf 53328528793625) (lf 12027664488512367419458) (lf 62129454243913) (lf 3277173)) (node (lf 3825541129) (lf 999913480378728590) (lf 64329148424243) (lf 123155772080156))) (node (node (node (lf 9887797121270329483274) (lf 827456) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 133602945179827) (lf 53332287348821) (lf 3514795)) (node (lf 14429659287) (lf 833265998702641304) (lf 14967038159) (lf 3293515)) (node (lf 88521357598865) (lf 7047028807) (lf 132506789159081) (lf 3375485)) (node (lf 12550774955) (lf 123709085573325) (lf 68727597867093) (lf 123155906297886))) (node (node (node (lf 9961448981879765196810) (lf 117661569302606) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 12416622771) (lf 123709622509769) (lf 3490079)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 9445746397716005126304) (lf 3318163)) (node (lf 434221) (lf 13893214411) (lf 13429734148748914294828) (lf 123154966773776)) (node (lf 15906218155) (lf 8265082710607389065360) (lf 1693419988130267192) (lf 15435874339))) (node (node (node (lf 82209907429036952849072136) (lf 14362312790) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101717107957927) (lf 9150593986187708924056) (lf 3457327)) (node (lf 1288047087694561294) (lf 581699) (lf 1892455) (lf 3457383)) (node (lf 100617059377319) (lf 13758980237) (lf 132507057856689) (lf 123155503644696)) (node (lf 97318524510351) (lf 7852433491) (lf 1153058409375531192) (lf 133052584837166)))) (node (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 132503030849709) (lf 1540279456911474758) (lf 17249018081)) (node (node (lf 30238247673875) (lf 136354877866086) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023605) (lf 14832803997) (lf 3506497)) (node (lf 18143888220177) (lf 13893181639) (lf 66528037642313) (lf 3375481)) (node (lf 15637749927) (lf 53331750412365) (lf 134706483716307) (lf 131951865233436))) (node (node (node (lf 112711552966797) (lf 16241279040) (lf 112711552966797) (lf 112711552966797)) (lf 133053122248883) (lf 53332287348761) (lf 3244301)) (node (lf 118209782210711) (lf 4094124083) (lf 53332555800657) (lf 3457359)) (node (lf 123705863938201) (lf 5973286921) (lf 9150666052578913616040) (lf 3383707)) (node (lf 3288703019) (lf 132505178595529) (lf 136905641320661) (lf 131951999451166))) (node (node (node (lf 96217938927759) (lf 126457662455886) (lf 96217938927759) (lf 96217938927759)) (lf 12685090997) (lf 119311441666201) (lf 3227941)) (node (lf 1532061) (lf 68723839311917) (lf 13060754226330580041762) (lf 3473761)) (node (lf 1876137) (lf 5436448843) (lf 15906480301) (lf 133050571571216)) (node (lf 12684992653) (lf 1728595) (lf 141303956283609) (lf 1015843))) (node (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 828762948696850582) (lf 14832787659) (lf 3162419)) (node (lf 157232243326990) (lf 696397) (lf 1612345848116297798) (lf 3211625)) (node (lf 127005875314855) (lf 15906611405) (lf 141303419314353) (lf 133051108442136)) (node (lf 96768768655502) (lf 5973385237) (lf 942139) (lf 12214337590))))) (node (node (node (node (node (lf 1171593) (lf 12214640694) (lf 1171593) (lf 1171593)) (lf 35737416622121) (lf 16443416787) (lf 8389501021)) (node (node (lf 1543675923) (lf 15436914790) (lf 1543675923) (lf 1543675923)) (lf 1515577) (lf 1728715) (lf 3424567)) (node (lf 1318945) (lf 1745101) (lf 128108608643239) (lf 3285391)) (node (lf 15503646887) (lf 1504246261309063238) (lf 1085497268139327664) (lf 95667980976156))) (node (node (node (lf 92919001391241) (lf 133053390143546) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 999917878962176198) (lf 3195139)) (node (node (lf 47830836371475) (lf 136355683172466) (lf 47830836371475) (lf 47830836371475)) (lf 101717107974297) (lf 1843423) (lf 3227973)) (node (lf 53330676293661) (lf 14430101703) (lf 136905372803303) (lf 3539321)) (node (lf 15637749897) (lf 53331750412305) (lf 134156727894194) (lf 95668115193886))) (node (node (node (lf 25840603766799) (lf 15033172035) (lf 25840603766799) (lf 25840603766799)) (lf 7852171315) (lf 66526963769417) (lf 3522841)) (node (lf 84628054252200188107210760) (lf 12550824107) (lf 141302345474265) (lf 3342675)) (node (lf 1008894837821505680) (lf 15638077641) (lf 15839543466) (lf 95667175669776)) (node (lf 3288702989) (lf 132506252353741) (lf 1117027413064843444) (lf 12214255651))) (node (node (node (lf 13892968591) (lf 123159664394326) (lf 13892968591) (lf 13892968591)) (lf 16443154581) (lf 136904298930377) (lf 3309863)) (node (lf 10478164998020239958036) (lf 103916332548268) (lf 860261) (lf 3228003)) (node (lf 1368103) (lf 7315529805) (lf 62129454063665) (lf 95667712540696)) (node (lf 26941189316623) (lf 133605092925651) (lf 141303956185273) (lf 113261375242286)))) (node (node (node (node (lf 1237135) (lf 133053121708086) (lf 1237135) (lf 1237135)) (lf 35737416605713) (lf 14564368533) (lf 68727329366077)) (node (node (lf 5570453523) (lf 16242221170) (lf 5570453523) (lf 5570453523)) (lf 35737953558569) (lf 53332555767837) (lf 3211577)) (node (lf 53328528793629) (lf 47834058006599) (lf 127008761233574) (lf 3482023)) (node (lf 3825606697) (lf 1504245711217672206) (lf 1990771) (lf 10469531676))) (node (node (node (lf 2885804043) (lf 13825065024) (lf 2885804043) (lf 2885804043)) (lf 63225610018867) (lf 999917878962077846) (lf 3350935)) (node (lf 100615985504407) (lf 136901614297241) (lf 1827031) (lf 3211591)) (node (lf 53330676293649) (lf 1646665) (lf 136904835915945) (lf 3277179)) (node (lf 10994520700901422022666) (lf 62128917192777) (lf 2007157) (lf 10603749406))) (node (node (node (lf 43432789794827) (lf 16241279043) (lf 43432789794827) (lf 43432789794827)) (lf 4094074901) (lf 123709622509781) (lf 3408159)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 9445746397716005191888) (lf 3490135)) (node (lf 417827) (lf 1663051) (lf 1941613) (lf 9664225296)) (node (lf 11879686315) (lf 123709085524113) (lf 66528305946681) (lf 13825064995))) (node (node (node (lf 44532435656719) (lf 131955757547606) (lf 44532435656719) (lf 44532435656719)) (lf 1396146674501828630) (lf 9150593986187843240136) (lf 3326251)) (node (lf 14832345237) (lf 1441187618913452064) (lf 1908965) (lf 3359079)) (node (lf 56628540203047) (lf 14027432139) (lf 1657386792259289136) (lf 10201096216)) (node (lf 1360113478899384334) (lf 1744981) (lf 1153058410180968632) (lf 15369355310)))) (node (node (node (node (lf 1630359) (lf 12482797626) (lf 1630359) (lf 1630359)) (lf 62126769446929) (lf 1761367) (lf 2105567)) (node (node (lf 116560313417877) (lf 1876092) (lf 116560313417877) (lf 116560313417877)) (lf 66524279136297) (lf 15101305045) (lf 3408193)) (node (lf 35736342749201) (lf 12027736550504451858498) (lf 62129454243881) (lf 3309941)) (node (lf 7046897705) (lf 999913480378695822) (lf 7718330451) (lf 10469810204))) (node (node (node (lf 95118293082253) (lf 1876032) (lf 95118293082253) (lf 95118293082253)) (lf 133603213615283) (lf 66526426882133) (lf 3547567)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 14967038111) (lf 3342667)) (node (lf 123705863954585) (lf 5973352521) (lf 136904835670185) (lf 3391869)) (node (lf 12550791339) (lf 132505178595533) (lf 68727597867061) (lf 10604027934))) (node (node (node (lf 10671497359) (lf 123159127523406) (lf 10671497359) (lf 10671497359)) (lf 12685058227) (lf 136904298930391) (lf 3522847)) (node (lf 7969822190145161560200) (lf 35738221977629) (lf 9445746397715736690848) (lf 3375457)) (node (lf 10773348927599370633250) (lf 1679563) (lf 13429788191944442740780) (lf 15369109520)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 1693419988130136120) (lf 16107044899))) (node (node (node (lf 114910844559501) (lf 15033213024) (lf 114910844559501) (lf 114910844559501)) (lf 101717107957911) (lf 14967087315) (lf 3506479)) (node (lf 157232310509590) (lf 614467) (lf 57731273482311) (lf 3506535)) (node (lf 11745435815) (lf 14832771277) (lf 141303419347153) (lf 15369175064)) (node (lf 792729753094504590) (lf 5704933397) (lf 9445854496202495295672) (lf 136351119769646)))) (node (node (node (node (lf 1188989886728896521) (lf 12483076154) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 97318524493969) (lf 1540279456911474710) (lf 17248952545)) (node (node (lf 30238650343447) (lf 15436054630) (lf 30238650343447) (lf 30238650343447)) (lf 35737953443865) (lf 14832738461) (lf 3522881)) (node (lf 35736342732825) (lf 127008023060679) (lf 66528037642281) (lf 3424633)) (node (lf 12416589993) (lf 62127843434573) (lf 134706483716275) (lf 133051376877596))) (node (node (node (lf 94568470151309) (lf 16643981376) (lf 94568470151309) (lf 94568470151309)) (lf 133053390684339) (lf 66526426882121) (lf 3293455)) (node (lf 14429905047) (lf 4094124075) (lf 1585320401323098192) (lf 3490127)) (node (lf 123705863938193) (lf 14027399367) (lf 15906660555) (lf 83572547584016)) (node (lf 4094009387) (lf 114912858284177) (lf 136905641320629) (lf 133051511095326))) (node (node (node (lf 113810124972175) (lf 131955220676686) (lf 113810124972175) (lf 113810124972175)) (lf 12416622741) (lf 136903762043033) (lf 3260709)) (node (lf 1532063) (lf 68723839311901) (lf 13060808269526108487714) (lf 3490145)) (node (lf 1482925) (lf 6241755211) (lf 132507057627309) (lf 136349106503696)) (node (lf 15906349229) (lf 63227757764691) (lf 141303956283577) (lf 100067235512366))) (node (node (node (lf 7674638247921714299016) (lf 133055940280416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135846) (lf 1810635) (lf 3277107)) (node (lf 10805829783) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3309929)) (node (lf 15503532199) (lf 15906480269) (lf 132506789224625) (lf 136349643374616)) (node (lf 96218677297294) (lf 7852499029) (lf 207816020082746) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a456c3eb084d 0x22c61b388af89d2 0x22ce10682170fc5 0x22cc3a3820b0e99) (w 0x22de1d28386916b 0xe5245cc3450615 0x15ba45dc399067e 0x11c0f648bd916a)) (q (w 0x230639e86ee917f 0x1cf432648c38d2a 0x3dc463c695118b 0x232e39086729193) (w 0x140c0f588cd8de6 0x1cf434a48cf82de 0x234e46382f091a3 0x18446ac3b90729))) (q (q (w 0x1754319872291af 0x18dc34f48d98dea 0x194246dc2f30d3f 0x1a7246ec6f30e42) (w 0x237e32a82f30c6a 0x1a64470c7210e3d 0xbcc472c5d511c7 0x1c7c390870a91cf)) (q (w 0x23ae270850891d3 0x19c2476c45d0615 0x231438e48ef8e7a 0x1c7c39086da91e3) (w 0x23d62eb84c511e7 0x174a47bc11b0989 0x231436b48f98a26 0x1c7247ec0fb11f7)))) (q (q (q (w 0x1c7c2eb48ff8e7a 0x1cf436b49018c62 0x2416460871c9207 0x241e28988f909fa) (w 0x55c35586d50cc1 0x1bd2485c2ff1213 0x2344338490d8c66 0x234647f86848ce3)) (q (w 0x14f2487c3590911 0xfac2444911833a 0xe5c1b788b89227 0x245e39e8708922b) (w 0x24661dc83bf0615 0x195a48dc6d70989 0x247e07c891d8c6e 0x155c353871b0e05))) (q (q (w 0x6dc0ff455785fe 0x248e0b781ea9243 0x18e631c864d01f1 0x2cc326c1810505) (w 0x249e4778708924b 0x194a494c20b05e5 0xe62495c6750e1e 0x6dc3d5492d861a)) (q (w 0x4ac262492f8f4e 0x2d421749318766 0x245648a83989267 0x1d5245ec5131179) (w 0x143249ac11b022e 0xf0c1cb4937830a 0x4e408249398c2e 0x19f249ec6171277))))) (q (q (q (q (w 0xa4c136467d8e56 0x250616982ec927f 0x25024a1c2610b8d 0x251610581eb0ce2) (w 0x251e2b489170ddd 0x3e2474c8e90ad5 0x194c07c49499256 0x27c07d494b8c66)) (q (w 0x95411d494d822a 0x25461ac8790929f 0x149c4a9c1830a15 0xbc446380fa92ab) (w 0x256637086de92af 0x2576261895b8d3a 0x135a4afc70f0d79 0x1b8435f4961879a))) (q (q (w 0x1a1a4b2c67712c7 0x23ec26146318c62 0x1cdc39c869692cf 0x25ae4ae82f092d3) (w 0x198c17f862f0d59 0x25be1dd830a92db 0x25ba4b8c3250721 0x114c476496f8932)) (q (w 0x19d6319867491db 0xc2a4b9c69b03de 0x1cf43424975876a 0x25e647185d692ef) (w 0x9c44bdc9770d29 0x25fe31a868a92fb 0x1b2a4c0c65504e2 0x261632889838e42)))) (q (q (q (w 0x1cf436449878842 0x19424c5c71d1313 0x25fc139498d8c62 0x18dc33c498f8caa) (w 0x19e64c186ba8c6f 0x20c4401829310e5 0x264e0c182849323 0x2014401843b1021)) (q (w 0x265e4c486d6932b 0x195239bc7390e6d 0x6740b246558c6a 0x20cc14988809333) (w 0x1cb432d499b900a 0x130a347c1570d1e 0x19fa31ac6350dbe 0x18a632f82310c52))) (q (q (w 0xbfa4cec86b02c9 0x225c0b2499f8d46 0x268e25686189343 0x18be0ab862f0cc5) (w 0x198e17f824b1211 0x17d427985bf1331 0x13cc2d349098be2 0x256c178499989da)) (q (w 0x269e0db81f8934b 0x151a4d4c1b70a91 0x25cc17849ab89c2 0x26be39e86b8935b) (w 0x26ce1c689b18dae 0x3d24dac4e10b59 0x149c45240f5931a 0x257c32949b7913e)))))) (q (q (q (q (q (w 0x21bc293886c9373 0x26f648686cc9377 0x3ea343c8cb0d0d 0x1c8435d48cb930e) (w 0x27060c1850c937f 0x1eaa4e1c18303fd 0x17e42fd87bf0472 0xb443d149c58f86)) (q (w 0x144c41d49c785a6 0x272630e861f107e 0x272e3c382df0ff1 0x3ea4e6c5130a01) (w 0x1a3c15248df91be 0x104c0778096854b 0x1a3e12c80968827 0x273e27684f30b49))) (q (q (w 0x27460f7892b01f5 0x274e1db855f0b0d 0x16242c283470a75 0x13bc27985ee93ab) (w 0xd141a4858a93af 0x276e319870c93b3 0x10ec3fb49dd8ade 0x14a41a649df8fd2)) (q (w 0x7440ef854893c3 0x13c41bc856093c7 0xc0c18383da93cb 0x27a6194839693cf) (w 0x10a24f5c20905e5 0xf9418549ed91da 0x27c611682c893df 0x7ea4f9c3270731)))) (q (q (q (w 0x1a5417749f58362 0x27e634381f093ef 0x19644fdc72b0c45 0x17524fec157000a) (w 0x112c2eb49ff8a22 0x280e2d887c09403 0x2102502c40f012d 0x280c3e14a078526)) (q (w 0x7b433882f09407 0x189431180049413 0x189600b83968c47 0x234613888d10bb1) (w 0x1dfa505c2cb05dd 0x1f8a506c2910526 0x10a2507c7df0526 0xef41854429861a))) (q (q (w 0x284e14c85d69423 0x140a500c2991401 0x13b42714a1582de 0x285e032810489c7) (w 0x20ca50cc6330d11 0xd641cc4a1b85be 0xbcc4bd893e943b 0x288614982f2943f)) (q (w 0x20ba511c2d1105d 0x245c35c4a25842e 0x1a6a513c56f122f 0x640fe46338c66) (w 0x18ce319870c9453 0xa4c3d6470d85e6 0x28b602181ec9457 0xbbc517c97b04dd))))) (q (q (q (q (w 0x3d607a826e9463 0x28d614c8a33813e 0x28de0e881d703f5 0x1bd251cc19903f5) (w 0xfa42444a199432 0x28f610f807e9477 0x9b2493c92703d9 0x1cac3614a3f82de)) (q (w 0x13f2520c6a30d87 0x1cac3584a438a22 0x25be24b896e8d63 0x1762522c3c1099d) (w 0x8243ad4a478a22 0x7941058a498fe6 0x292645a8a489497 0x20fa526c9890e11))) (q (q (w 0x1c843794a4f8532 0x294e24c830a94a3 0x10c216ac2d50f19 0x295e00a8a558032) (w 0xe5252cc40b0615 0xc641c84a5b80d2 0x23fe47f86b894bb 0x14ea52fc15f0455)) (q (w 0x29862c185890346 0x298e22784550615 0xc2a532c3270861 0x56415c4a6788ce) (w 0x29ae032839894d3 0x17b42fa82610b89 0x29be24b8a5294db 0x7f2538c4410bad)))) (q (q (q (w 0x28641384a738456 0x14442fa4a198a02 0x17c40d2853894eb 0xeec4ba4a778bda) (w 0x249e493856c92eb 0x9ba53cc67503d9 0x27ec3514a7b8c62 0x21824fdc2ff000a)) (q (w 0xf341854a7d8b52 0x2a0626d85a694ff 0x134a541c2390509 0xc1c23984d706ee) (w 0x14442f744738602 0x13541a284d2950b 0x2a260b78778950f 0x13124d2c9a50981))) (q (q (w 0x1b843884a8b8766 0x2a3e1f5842a951b 0xe42499c8ed1265 0x1f9c4ba8a9186b2) (w 0x1fbc27087f10626 0x3da549c4a7061a 0x10f42604a958ca2 0x17b40d285f0952f)) (q (w 0x10c41a0842a9533 0x18a631481569537 0x107a54ec2470b26 0x130254fc0f7130a) (w 0x122c07b8aa191f6 0x2a8e1f584af0912 0x16b2552c0a101ed 0xcfc2864aa78472))))))) (q (q (q (q (q (q (w 0x13842d24aa9868e 0x2ab616f82ee9557 0x162a4bcc97905dd 0x2ac630b8aaf8a4e) (w 0x1084559c9970989 0x13f428b8170956b 0x118c18541718a06 0x14442c54ab788d2)) (q (w 0xa8c17985d90402 0x299e2308a669573 0xb221e3c3c714fd 0x131253fc25b04ca) (w 0x2af607c8abb91f6 0x261a55fc049074e 0x2b0655280a1087a 0x2b0e25a83250861))) (q (q (w 0x41251cca3903fd 0x2a3436f4ac5826a 0x2b1e11c85a6951b 0x2b2628a83af0ad1) (w 0x8542b5819705e5 0x2b2e38486950fc6 0x13040ab83fb12d9 0x1fb43e287e51596)) (q (w 0xfee1d783ab0dae 0x272c4b6c0dd0fc1 0x1fe41fd86150bf6 0xbba1fdc7350fc6) (w 0x1a5416c8615049a 0x1fe426183fb0e6a 0x1fd2126c6d70fc6 0x14f21fdc5f907d6)))) (q (q (q (w 0x17042de81650ab6 0x2b2e08d87e28e6b 0x2b3626289b1070d 0x1f8a4bfc97f0d9d) (w 0x26341374acf825e 0x9542ad816495a3 0x2a662f88a9914ee 0x24745524ad38c2e)) (q (w 0x261407d4ad58dc6 0x2aec07b4ad7883e 0x114456985a895b3 0xe942b44adb8b7a) (w 0x2b7e56580f695bb 0x2ac570c98701ed 0x2b9625387ea95c7 0x2b6e2de8aab15b5))) (q (q (w 0x1312573c52b0a15 0x17ec3fc4ae98742 0x1e1a576c7e115d7 0x2b043d34aef821e) (w 0x2bce2fd87e095e3 0x2bc257ac12d0fc5 0xc4c3f58af50966 0x1d9c25887e90fce)) (q (w 0x16a45698a6708ca 0xc1c3f785bd15b6 0xaac1414ad38fe2 0x1ab417f4adb82f6) (w 0x2bc606e82e88d5b 0x16a416485c113c6 0x2bb455382390a82 0x2bbc07b4af58fbe))))) (q (q (q (q (w 0x194456f4aef81ba 0x2ac21086cb0e42 0x277c57a84b30f4e 0x2b943f387e90626) (w 0x1fc456984b1095e 0x2b7e5538aec95a7 0x1cf438e8a0f0bad 0x1f7c05584210d92)) (q (w 0x1e9c18989df15be 0x12cc3f487eb0fce 0x1fdc25784a70962 0x14fc2d285af0b7a) (w 0x2b9a569c7f115a6 0x2b7e0b2856102fe 0x1424573c0190a15 0x2b7c0ac873515eb))) (q (q (w 0xc1c27085a50b82 0x2b4e3f78ad30e6b 0x291257bc4db0a99 0x186c29c4a458c3e) (w 0x253c0ad85f10be6 0x240c3424af98476 0x283c08d826f0982 0x13f257dc7df0fc6)) (q (w 0x15cc2f64947928e 0x4b455a45738c36 0xe944a34afd8146 0x1b843674aff8a26) (w 0x2c0e47d80f69603 0x2c16371869f1559 0x10aa346c6a10d19 0xe42583c427002e)))) (q (q (q (w 0xe62584c3950026 0x2c2e5328327001e 0x251a586cafd0ecd 0xf6c02d8399061a) (w 0xf6e2898b090736 0xa1c582cb050981 0x14e43f185f3024e 0x1e1c3f7856102b2)) (q (w 0x186c54c4b0f8ff2 0x2bfa54cc7ef161e 0x1fcc1ed87e70626 0x173417743db8fd6) (w 0x1bdc39d84fd0c2a 0xc4c36f86e10d3a 0x272c09387e70982 0x18642bb87e31612))) (q (q (w 0x1fe43c3854f07b6 0x1fc454c87f70fd6 0x2ac3d343db8fd6 0x2be42e6c26f01be) (w 0xa1c15786850fbe 0x14e412685f30e7a 0x1f8c0ac81bb024e 0x186430d87f30ac2)) (q (w 0x8b43c3854f0fde 0xf6c4ef843d0ece 0x16942d487e909b6 0x102c20887eb160e) (w 0x1224245849d092e 0x25e2126cad3060e 0x3743d389cb0236 0x1f8c507823b01be)))))) (q (q (q (q (q (w 0xf6c11c8aec87b7 0x17042de87f713be 0x43454a46858b5e 0x1e9c3c387210156) (w 0x175406f80dd0e3e 0x1f8c3ef8a0f0476 0x1cee11c8af28e3f 0x187c3f985130e3e)) (q (w 0x1fa430c86850fd6 0x16f458387f70ff2 0x16b42d785c1081a 0x2b4c126853f0b4a) (w 0x2bc4164424d8fe2 0x108438786cc8d0b 0x15a454684be8e3f 0x2a661e08b08952b))) (q (q (w 0x15a2569c2c70371 0x2bc61d288b7122e 0x1b2c390865115dd 0x1e9a57cc0ab0842) (w 0x1f7c57c8b0f81be 0x1fbc39a824c9623 0x8040408746849b 0x1b6021806d020e)) (q (w 0x15b239ac8fb01f1 0x10cc26048fb874a 0x187422b84ce9627 0x2c5e00a8280962b) (w 0x1c7c37a4b1984fe 0x26428184330e3f 0x9fc14081671212 0x2c6e2df8165055a)))) (q (q (q (w 0x16b4569cad30a99 0x2c7e06e8786963b 0x2b642fd810f0fc2 0x1cec3ef4b218156) (w 0x167c53b84331642 0x1fa43d387eb0fde 0x2c8e28889468e77 0x10f43b382b30bea)) (q (w 0x5943ef8b210866 0x1cec2d485bf1636 0x2c7426d8aff0fee 0x1f9c3d38313074a) (w 0x12c425987e90fd6 0x122430b84af094e 0x15741be83730a9e 0x15643f887f90fe6))) (q (q (w 0x1cee3f7824d0616 0x171c58ec52f15e9 0x16942d6825b02ca 0xc2c2ae873b09c2) (w 0x1072126c7ef049a 0xe941898569149a 0x15b4036838c8e77 0x1b5c38486bb098a)) (q (w 0x1b24365873d0e42 0x2c8a036c3a5083a 0xacc37585f509be 0x16fc35581650daa) (w 0x10d453b876705fe 0x3da526c439087a 0x195c0b88b218156 0x1b8c37086a10dee))))) (q (q (q (q (w 0x125408784c30dbe 0x37c06e87a70f0e 0x199c26f85fb0fc2 0xbfc35586d50dd6) (w 0xc4c0368439086a 0x1f9458487e7074a 0x153c2c787ed0f8a 0xfac3f487f107ba)) (q (w 0x1fcc1bf837906b6 0xc2c3fc83730ab2 0x1fac3f7824d07d2 0xdf41bc84ce82e3) (w 0x18741f384570616 0x2a9458787e08caf 0x1b2c39086510bf6 0x299c2038a768ccf))) (q (q (w 0x1072365c61d0616 0x2c243f383130cce 0x41c219846b0ece 0xde43fc84d5099e) (w 0xf74365837306fa 0x5c432b87e90c3a 0x195e3f887ef049a 0x101c2028573099d)) (q (w 0x195c2ac830b14ce 0x5c412687ef0c3a 0x15ce1fd87f8880b 0x1a8a32bc1410ecd) (w 0x199e17f86e50e56 0x13f41d185b509be 0x1c7437b856911f2 0x1b3c39e86e10e12)))) (q (q (q (w 0xc4c289841d0d92 0x1bac26f89468d47 0x1aac3a386d50752 0x134417f87670282) (w 0x10cc21f84370882 0x2c243f383130d46 0xde43fc83fb0fd2 0x1f941ad837306fa)) (q (w 0x153c2c787ed0f8a 0x144c0b8824d07ba 0x1fc420287f70fe6 0x10161f4830a82e3) (w 0x5c612687ef02e2 0x5c4351c5590809 0x9320b8c24d0fde 0x12c40b845738ae6))) (q (q (w 0x10cc52689de8d97 0x1f9c1d2831300da 0xde42ae837f0d96 0x1fb43e287e506b6) (w 0xf742a7858f0fde 0x5c430b87f1049a 0x1b62b987e90fe6 0x16ec35586d50e2d)) (q (w 0x1b4202457385fe 0x13f2036c24d0fde 0x5043a346cb8a26 0x2c8e0cf8282949b) (w 0x1a8c0b8806d15c9 0x17d2036c24d0fde 0x5c6297850b0336 0x16fc185855d02c9)))))))) (q (q (q (q (q (q (q (w 0x5f42854ae5880e 0x16fc11a85a6964b 0x1fbc58e8ae4964f 0x2b9603684e1049a) (w 0xc2c1b9855d15a5 0x169c569c4e107d2 0x93403684e115ca 0x1a9c17f4ae58fde)) (q (w 0x1c6c21c84350d4f 0x2cae194850e9653 0x244628489110a1d 0x171c0ad853d15cd) (w 0x24441f48ad30b4e 0x138412687ef15ca 0x186c2f6406d80da 0x1a8c0364ad38a4e))) (q (q (w 0x130a036c24d0fde 0xd3c2a4424d8dae 0x27c54187de8d47 0x37c3d38aa30132) (w 0x10cc2fd8a570fc2 0x117c3b38121160e 0x127c3c387f9160e 0x1fbc18583570912)) (q (w 0x1fac22b8b069547 0x1f2551c4af1546 0x43c4b34ae58042 0x37c3d380ab15de) (w 0x1f9c1d285fb0fc2 0x127c1bb87871612 0xc2c1ab84890916 0x1f7c3f487f30fde)))) (q (q (q (w 0x2bbe1aa8b0895cf 0x1222596c30b12ea 0x1fac597c3570932 0x1fbc1858ae71663) (w 0x14e2573c7f91546 0x2cc1404b33833a 0x1d9c59bc2af166b 0x37c3d3810f1582)) (q (w 0x1fa42fd87e10472 0x1e1c58487e70626 0xd5c244849f06ee 0x2a8c3f487ef0616) (w 0x16a2573cae70fe2 0x2cc259cc5bf046a 0x1fe43f7830b15ce 0x10844cb84be95cf))) (q (q (w 0x46c08c82189663 0x1b5c38484c30ade 0x251c37785530e7a 0x19ec2fa851109fa) (w 0x59436a81890566 0xbfc3b385bf0d56 0x10e421e843514ee 0x1fb43f28b310866)) (q (w 0x8663f887f30fde 0x86433dc495163d 0x2ac2fd87e1036a 0x1fc418987f3074a) (w 0x6d458d85a88433 0x8643ef8af30472 0x1f9c3d384db0626 0x12cc3f585450a92))))) (q (q (q (q (w 0xd6c25383570962 0x2a8c3f487ef0616 0x2b9c30b87f100da 0xd5458542198ff2) (w 0xbfa551c7ef0616 0x1b5418886ab8d56 0x55c26d866109fa 0x16d42db818f0b4a)) (q (w 0x23e42ec856f0b5e 0x1b8439286f70e22 0x2a5425f85530dbe 0x1222188c3a50a26) (w 0xc442458ae786ae 0x2a8c3f38b070866 0x1fb43e287e50fd6 0x1fbc185835b0fe2))) (q (q (w 0x2a8e10c87f70fe6 0x171a58dc2a30ecd 0x2cee2d285ad04b6 0x1fbc1858b2f1545) (w 0x1f9c4ef83109547 0xddc24c8b090fd6 0x2a8c1ab84890916 0x1fc43f687c50fca)) (q (w 0x1fcc3f7830b06b6 0x1f8a551c2190fee 0xbba59ec6d711ee 0x1fe259fc2a3023e) (w 0x7242ab4aa39546 0x15a42b784470886 0x1fb43f28709167a 0x23cc2e945578a26)))) (q (q (q (w 0x2a0c50782ee967b 0x43c2604b418d3a 0x155c30684be9687 0x241c377873d0dae) (w 0xc4c1d284fd15fe 0x1f9c3d389df09b6 0x12c425987eb0a8a 0x12bc3f484a706ae)) (q (w 0x8643fb85131546 0xd6c3f8806d0fe6 0x162210cc7ef0616 0x63429245578796) (w 0x130a0c6c4fd0a06 0x8dc5794aa39362 0x73c0b285bf0b52 0x1fbc2c185890a66))) (q (q (w 0x252c35e4b458c36 0x2d1e024838d1297 0xe6c1e587470232 0x1f9c3d38313168a) (w 0x12c425987e90fd6 0x1fe430c84af094e 0x2d161ab85490c36 0x1b7c3f086e11681)) (q (w 0x11d426080b50bf6 0x1fdc5838a570866 0xb7c24587f1168a 0x127c3c381270ff2) (w 0x1f8c24484990fd6 0x1b43f7830b06ae 0x290417f4b418432 0x146404383f707c6)))))) (q (q (q (q (q (w 0x13f4073841d0842 0x1cf437b864b0d92 0x1b8c36b86e10d42 0x1f9c26083130dbe) (w 0x2d043f48b0913be 0x1fac3f182df024e 0xddc24c87f90f0e 0x1f94244848b093e)) (q (w 0x136c1ad858f0fda 0x2d143fb83570a8a 0x1b43f7830b0432 0x26cc26243f78fe2) (w 0x1d1c08c80490d93 0xe6c1e5843b0626 0x1fa43f587e70f4e 0x129c25884b314c2))) (q (q (w 0x1fdc1fb8617095e 0x1fbc1858219168a 0x2c1a10cc7f100da 0xb1c57943f788a2) (w 0x2c32520c5490dbf 0x1732586c43308ca 0x1f7c58685f3050e 0x17ec28887e10472)) (q (w 0x1b8434486f709fa 0x22dc35e86bf0e1e 0xd643f38313074a 0x169426d8a41069e) (w 0x16f42d487f9045a 0x1fcc3f183f70fd2 0x186430e861b0fd6 0xfde10c87f100da)))) (q (q (q (w 0x173605081151569 0xe9421984650ece 0xc4c3f787f314ee 0x1bdc52146bd8fe2) (w 0x1b3c1cd86e10b06 0x28408a8421156a 0x1b3e21984650ece 0x1f7c521c0ab04dd)) (q (w 0x8b42fd87e10472 0x1bd4387868914ef 0x17c4288828709fa 0xc4c35e86cf0bda) (w 0x1fa43f587e70f4e 0x129c25884b30ff2 0x136c1fb8617095e 0x1b42de85a50b52))) (q (q (w 0x23e21fbc2190fe2 0x25e235ec8b711fe 0x1b3e22082a31396 0x105247fc5511529) (w 0x59c13f4415812a 0x1fc436587f2961b 0xc441d288fe9683 0x238c17743118a26)) (q (w 0x29dc3d348ff8bb2 0x8e406f8689141e 0x17ec37a87e10e1e 0x243c3f383131682) (w 0x1fc430f84970ff2 0x1bd62d284db0b52 0xc4457f860d120d 0xd6452043118626))))) (q (q (q (q (w 0x8e4588460d8fce 0x241e18985fb0fc2 0x1fac4ef87f90c1a 0x86403685a90dea) (w 0x18643f883f70fee 0x2934268460d8fd2 0x2bca520c39b0752 0x2d0450784db154e)) (q (w 0x1b8438e86f70baa 0xe1c35c86bf0e7a 0x1ae63f887f30a26 0x1d9c083813f0d9d) (w 0xea452084d10e8e 0x1fcc3f186b90736 0x1fc418987f90c3e 0x161c1cd8acc8d73))) (q (q (w 0x5640eb811b0a76 0x37c06e82e90f4e 0x17ec2a187e10592 0x1b43f789070b5a) (w 0xc4c1a787f907ee 0x1af43f987e30fe2 0xc4c35c87eb13be 0x1224487834f0fce)) (q (w 0x18342d785c10822 0x1fc41fb87f70432 0x1bca306c7e90c32 0x241c3fc46b9937e) (w 0x1bd448787eb0fce 0x10cc206840b0b52 0x8643f887e90c1a 0x183630c83f70fee)))) (q (q (q (w 0x2bea35fc44f160d 0xf6c3d3809f0c06 0x8dc11c80df0fbe 0x23b43b385fb0fc2) (w 0xc1c3f78b070866 0x1fdc2d487f9045a 0x183435f87eb07ee 0x103458343db8432)) (q (w 0xf6e10c860d07b6 0x1f943f983110ff1 0x169426d87ed0f8a 0x240c377460d8fe2) (w 0x2b2c27e84c50d7f 0x1b3e3f885850a22 0x2ad411a80ab0fbd 0x89c1128acb02ca))) (q (q (w 0xf5425987a70d9e 0x277c3068a610736 0x1f9c18984a70fd6 0x1fdc3f883070fde) (w 0x136c2d487e90c2e 0xfdc1ed84b10b4a 0x1512306c06d0432 0xc4435e84db069e)) (q (w 0x2b2c56643118626 0x12cc3d38545069e 0x89c11281648d7b 0x1af426d86cf0dc3) (w 0xe6c1ea84b30f4e 0xc4c18887f314c2 0x1fb43e287e50fce 0x277c30b87f10fde))))))) (q (q (q (q (q (q (w 0x17043fc84a70fd6 0xf6c3f4860d0b5e 0x1b410c83070fee 0x12bc1ed84b107ee) (w 0x125c487421987b6 0xf6e1bb84888623 0x29121fbc313116d 0x1b7c3fc460d8956)) (q (w 0xd5c18546bd8b5a 0x26ac27086bc8d9f 0x186210cc06d0432 0x149c2c146bd8c36) (w 0xe6c1e488bc8dbf 0x28408480f68ddf 0x1bd602480f88de7 0xbca39ec30d0719))) (q (q (w 0x13cc2e249038522 0x241e27989428b8b 0x14e22e3c4f30b8d 0x13bc29e453989de) (w 0x158627885608a7b 0x296a29dc4ef0a75 0x12d44b849438972 0x26fe2548b1492e3)) (q (w 0x16ea290c4e70a41 0xbd418b45bb89d6 0xd4617b8350862f 0x148a0d7c14d035d) (w 0x139c292452389ce 0x16e627585b88a4b 0x1552118c14f0461 0xbe41f1455589d2)))) (q (q (q (w 0x5ce0a5817287c7 0x137218ac2f50629 0x54426f44dd82a2 0x290625a8a6489bf) (w 0x2b6a522c4ab1531 0x12c44874a4d8166 0x296e2758a9c921f 0x12530c43d15f9)) (q (w 0x18b4002462b8c56 0x1631380048c5b 0x55a313c65902ad 0x19740ab46598cb6) (w 0x197632f81568cb7 0xbfa0abc66102ad 0x1aa417f465f8d4a 0x198639785fe85ff))) (q (q (w 0x17fa352c7310bfd 0x1ca42ff46a98e66 0x192639c86488bff 0x1902322c7210c89) (w 0x1a8432346418e1e 0x192e350864a8c8f 0x1992350c72b0dc9 0x1cac33446658e56)) (q (w 0x17fe39585fe8cd3 0x1962002c72d0009 0x1cb432f46598e5a 0x1b9638d86e68cbf) (w 0x1a9a32dc71b0cb5 0x1c1c37446a78e36 0x1976383865c8dcf 0x18fa17fc70705fd))))) (q (q (q (q (w 0x1b5435a463f8daa 0x18ae36a862a8d6b 0x18ea355c6d50d55 0x1a4c337463b8d26) (w 0x1a0e34986828cdf 0x1372316c6930c59 0xbec26f44dd85f6 0x137627284dc89bf)) (q (w 0x296a26fc4e509bd 0x46455f44e5829e 0x1b5608a8ac08d27 0x13f2374c4f115bd) (w 0x1fbc2024707937a 0x10dc355470f8432 0x1bac26f471b887e 0x1d9c0a0803e8e43))) (q (q (w 0x10cc220838109a2 0x3740da841d0dde 0x29443f08b010e16 0x1fdc5a085fb0dee) (w 0x186430f861d0fe6 0x152424c84a70fe2 0x1fe41ab854509b6 0xd5c3f485451526)) (q (w 0x8641ee806d07d6 0x151201fc70f060e 0x61c11d46ef86ae 0x1fbc1ab84048e53) (w 0x13842a2872b8432 0xfe01f806d0e5b 0x1622397c2d105dd 0xa8c179473186fa)))) (q (q (q (w 0x146428d890a8e67 0xbc4319856c8a37 0x26f631586808e73 0x296e32888e10bb1) (w 0x29962d384070b59 0x1e9a53bc94b071d 0xb743174a9381f2 0x22d44e582f09533)) (q (w 0x2afe2de8ad2953b 0x14f2560c9db0ad9 0x4fc26a4acb834a 0x2b7e25183c915b7) (w 0x176257dc5af158d 0x144457ec2f311c6 0x2bfe2c485830402 0xea44a5c94b0715))) (q (q (w 0x8b45404b118092 0x1e1c169896c9503 0x2a7a4b6caad05de 0xcac2184b158142) (w 0x2d262a78544968b 0x15345a5c1d50ac1 0x18525a7c545169b 0x1aac37f496992d2)) (q (w 0x1554355870496a3 0x196437e85208e0b 0x2d5602b810496a7 0x1fd45abc5f90ff1) (w 0x17525adc03f16b3 0x18c4470826f0b26 0x2d7e2438b0896bb 0x231447086951571)))))) (q (q (q (q (q (w 0x2640824b618ca2 0x154c2a8890a96c7 0x2d9e25384d296cb 0x12225b4c2871559) (w 0x2d3a5b5c3dd069e 0x149c57a4b6d86b2 0xbcc319856e96df 0x22d4399876696e3)) (q (w 0x4fc083813d0fc6 0x2dce00984308e67 0x26925bac7ef02c9 0x265c20e4b77824e) (w 0x2dee0cb852096f3 0x2df625b80b10855 0x15525bfc12d05dd 0x138459d45558e06))) (q (q (w 0x2e0e27085449703 0xd961b2835f070d 0xe341c380310c59 0x108404683e2970b) (w 0x2e143634b87883a 0x1074210808d07c6 0x1b429488ea811b 0x86419782fe9713)) (q (w 0x10745c383dd0d8a 0x2e2e3fa87e50fda 0x175a5c6c32311d5 0x1bba5bdc5d316f6) (w 0xc41a846ef8ab2 0x1f25c7c38d070e 0x2fc5a2437586ea 0x2e461f58b06968b)))) (q (q (q (w 0x18bc3804b93895e 0x2e24294872c972b 0x256c260472d91d6 0xc0c10c4b8985de) (w 0x6a25cbc7ef1702 0x2e1435b4b99804e 0x1b25cecb8f1737 0x1c3a5cfcb830646)) (q (w 0x1cb45cf83570646 0x2e7e30282ee8e5b 0x1b40ea83010ac1 0x2e862708b830a9a) (w 0x2d643968b97090e 0x2e5e191850e8e5b 0xc0c2e34ba3830e 0x16a42a18a7f0432))) (q (q (w 0x1f7a5d2c239154e 0x1e9c0878ba515c6 0x122406e80df0f0e 0x1cb457687f10626) (w 0x2e963f489df16b2 0x86418189071631 0x2d6457682390b52 0x2e9c57c87de974f)) (q (w 0x2bb45d284b30f4e 0x1cb43f8831313be 0x3742524aed8fd2 0x8641808af98606) (w 0x1f8425d8aed16b2 0x2dda576c7f90bf6 0x9942e34b7785a2 0x1e9c24a8b42974b))))) (q (q (q (q (w 0x2d0e06e80df0f0e 0x1fe45d3c5fb0fc2 0xf7420e89830db6 0x1fc418989df15da) (w 0x2e3a396c7e90e5a 0x10c235ac6eb0d6a 0xcac21749df8132 0x2ea6190842e95db)) (q (w 0x1fe446286d71685 0xd04218809901ee 0x43c5c984330432 0x37c3d380dd0f0e) (w 0x2bac3f084af07d6 0x3da396c72d16b2 0x12bc30c4aeb92ce 0xc1c1f68b2e9687))) (q (q (w 0xf1c26a4bab894e 0xc4c20e43c78c3e 0x2a7654e87e2975b 0x2cfe3c389cb167d) (w 0x1e1c3f181231539 0x2cfc32b4a9d8e8e 0x1fc232bc7e3153a 0x6d42b04baf91d6)) (q (w 0x195e39986569763 0x187c399c4a70c31 0x2ed639687eb1767 0x1fbc5d0847d1701) (w 0x1c9c34f8b3e976f 0x10cc23485d90ece 0x2a7431988bc9773 0x2ee245ec39b079e)))) (q (q (q (w 0x22f426b84691636 0x126c5db87f10a26 0xc0c25387f7150e 0x2a1e3f187f3007e) (w 0x2c6e1a4834709a1 0x1d9c15180dd1771 0x37445e4bb988d2 0x1fc42898bb909a2)) (q (w 0x1f843fb8b1b171a 0x1fcc01f84a70bf6 0x17e43fa8bb50fc6 0x22f639687eb0ff2) (w 0xa1c50780b301a9 0x2ab40868b0e941f 0x2a743b38029141e 0x131c01f87f9167e))) (q (q (w 0x131e3f1849b0f0e 0x283e2a68bb10a89 0x2d0426d8b3b08fa 0xc4c26386951182) (w 0x2a1c45e8bb70fe2 0x1f843f487f70fde 0xfc18183010bf6 0x1fac3fc85f90fea)) (q (w 0x22f65da87f30e5a 0x1fbc5d084871701 0x15442b44a878606 0x107438d8a9d873e) (w 0x137c59d86eb07ba 0xc4c2898b4109b6 0x1fb43f78a870fe2 0xfc18187e90fca))))))))) (q (q (q (q (q (q (q (q (w 0x26243fc85f90fea 0x1a6c4ed86951182 0x2ed43f988bd0cae 0x195e3fb872d0fd6) (w 0x12a41e3844f09a5 0x11545c9444f8c3e 0x1fac32b8b59007e 0x187c4b046578e5a)) (q (w 0x22f611c827e8e5b 0xc2a4b0c09701ad 0x2d2a543c49f093a 0x2c6e2a2854d06fa) (w 0x267a59fc0bb15d9 0x2ec65c78b4b8d62 0x10e41898bb586be 0xfe61fc83a507ee))) (q (q (w 0xa141418255047d 0x2ede05c8187047f 0x15125dcc4330be1 0x14c41854bbb8ab2) (w 0x116c228830a977b 0x15342ae81b8977f 0x2fc5764bc18a8a 0x123421a84be9787)) (q (w 0x11b4232830a978b 0x2b4c2088a6c978f 0x22e25e4c5270c36 0x29b245cc40b06ee) (w 0x29b630d83030a62 0x12225e5c19f16e9 0x1bfc0c64bcd87da 0x8f41644bcf8d56)))) (q (q (q (w 0x2f4e31686b697a3 0x17c25eac04911bd 0xab42fa4bd78552 0x2d6e1818b5a97b3) (w 0xacc3b380a30fbd 0xe6c2c54bdb855a 0x2f7e2708af497bb 0x2f8610c8343084d)) (q (w 0x2f825ebc5bf17ad 0x2e825f0c3eb095e 0x1632395c52d0e56 0x13122c6c55f044a) (w 0x27c07b4be392b6 0xdf41b9848897cb 0x2fa61d28ad897cf 0x8625f5c9590989))) (q (q (w 0x2d6432b83eb08b6 0x13f426d854497db 0xc4c20e86cd121a 0xf741ab8b830fe2) (w 0x2fbe10c806d0e1e 0x2d6421985110692 0x2c3a5f8cbed0fd2 0x86423687670b9a)) (q (w 0x2b245a54b0f8866 0x2f141af8607171e 0x276c36d83f7097e 0x1074366898312be) (w 0x17ec3f08b0f07ba 0x1fac3f287ed074a 0x2f7c3f883130866 0x1fa45ac865717e2))))) (q (q (q (q (w 0x12cc35e4b0f97da 0x11b43b380a10f4e 0x107421083dd0432 0x8dc2d44b4b8866) (w 0x1b6c5d34bf38b7e 0x2c3c3f98b4b1306 0x195c5ef87f10626 0x1fa45ac84330fd6)) (q (w 0x232587cbf117da 0x2c3c3fc4b4b978a 0x1adc17e8b8e961f 0x2f161588b74974f) (w 0x46c3c380db0f4d 0x2eba5f6c7e3024e 0x2e6a5d7c30d0626 0x2e2c5c7841d07c2))) (q (q (w 0x1b5c2a889af1312 0x1f143f284bf152a 0x46c02a4a95874a 0x1bac261863f025e) (w 0x251c38884df12b2 0xc45d88551153a 0x1f943f683f7071a 0x2a5421a8439074a)) (q (w 0x199c26f40558626 0x1c2427e8a9d0c7f 0x199e35d89af14a2 0x10d433380550fc5) (w 0x1fc41898a950872 0x1f943f685630e56 0x1fa428887f90b1e 0x2f142f8405597c2)))) (q (q (q (w 0x15242ce8767036a 0x1b43778357087a 0x14c43878bef0432 0x1fa4288861b0a66) (w 0xfe45a5406d97c2 0x1c444d7898912b2 0x181c18985690e12 0x1cac1d280550fe2)) (q (w 0x2f843f4806d0fe6 0x1f143f287ed0a22 0x1fe42fd87e10b1e 0x1b62578b0680ab) (w 0xbf41f08bd306a1 0xe34046841d0062 0x1b5c4d78989116e 0x1f8a018c3a5097e))) (q (q (w 0x17cc5f6828712da 0xdc03d42198ff2 0x1f8c175896c87f3 0x8642d7861517da) (w 0x1a7c4ed87370ada 0x1fe437186dd0db2 0x1c460938b1e8ccf 0x154438886670985)) (q (w 0x10e41d287ed1762 0x2ebc01887e3086a 0x1fa43f287c50b1e 0x1fe42fd87e11726) (w 0x2d6458787eb00aa 0x1c4426146678cae 0x1f8c333895f0dba 0x1fe42fd87e1074a)))))) (q (q (q (q (q (w 0x6d435146678fd6 0x26bc5ba83870ab6 0x12fc59886d717b6 0x162c2ad8bca8d47) (w 0x75c164472b8b06 0x6d42a385850b3e 0x1d9c1598b750ab6 0x1cac1cd86a3087a)) (q (w 0x186c2f685f50b7e 0x1fa45d786670fe6 0x1fe42fd87e11726 0x2d643f58b0f00aa) (w 0x17ec3f0867b0cae 0x2c6202ac7eb0ff2 0x187439946678472 0x15632b80550cf7))) (q (q (w 0x137c32bc6a10c4d 0x1cae2ac830a8d47 0x2a4a399c403121d 0x6e23f8c04300ca) (w 0x101c185496d83aa 0x156c11285889527 0x1044203890e952b 0x5c00680d2961f)) (q (w 0x1cce2058732963f 0x2eea5a5c09901f5 0x2d7c4874b7586aa 0x10743f8892c96bf) (w 0x1fc61ac890f07ba 0x24b60e3802b13f9 0x18ba479c8f30981 0x9ba5c5c211042a)))) (q (q (q (w 0x2ac07d45958b2a 0x2ebe38887e29737 0x1c3a1fdc3fb1615 0x1fc4584837715f2) (w 0x2ebc02a87e706b2 0x1f841ac83fb0fd2 0x1b5c48e89890bf6 0x1f9c3fc87eb0dc6)) (q (w 0x1f821fdcb5900aa 0xfec26085fb175e 0x16e21fdc7f90fd6 0x169238bc6ab0e2e) (w 0xdc452c47f187d6 0x2e861ac8ba095f3 0x2ebe1f583591615 0x55a5ddc2af0ccd))) (q (q (w 0xbbc3558289051e 0x2f1630485530aa2 0x16bc30a80dd1395 0xe6c58449cb8ff2) (w 0x86428885691797 0x2eec3ef8bc51396 0x10f43b387e30e22 0xd643f48439086a)) (q (w 0x1cdc2fd87e1175e 0x1b7436c869f13b6 0x1f143f287ed0dc6 0x10cc3f980550fce) (w 0x2d641fd87f90fee 0x16f42d242198fd6 0x1f9c5d787e88db3 0xe5a388cb5900aa))))) (q (q (q (q (w 0x16c1df8767863a 0xe541dc870e877f 0xee61ac805b077e 0x1d1c1d98acf0985) (w 0x2d6410c87f30772 0x86602a87e70fd6 0xfec10c843b0e21 0xd5446a42198fd6)) (q (w 0xefe1aa83908773 0x29721fdc3b71421 0xfa42d24711877a 0x1f1646d86e28e8f) (w 0x11be180830708dd 0x1c3a3f6c3591611 0x1543f387ed076e 0x15454887e68e1f))) (q (q (w 0x1543f383bd063a 0x86610c8b590e1e 0x862387c3eb0861 0x86602a87e70962) (w 0x23562b48a8d0989 0x143246dc43b0989 0x2bca4e5c1870652 0x1fe424a878701ba)) (q (w 0x244210cc2190fd6 0x1312508c5090692 0xacc2fa4a5d967a 0x12c430c4acf8a5e) (w 0x2cf602a87e715e7 0x15ba5acc3790615 0xecc5458baf951a 0x2f1618d84e29777)))) (q (q (q (w 0x131c18688c31681 0x2db4265839109b6 0x2e843f08b5f06b2 0x18743f987f70bf6) (w 0xfc1808b3d0c3e 0x25d42558b570fea 0x1543f3821916b6 0x2f3201fc7f90fde)) (q (w 0x15653384570932 0x8661f58319084d 0x41218cc37d0b05 0x137c27e4427815e) (w 0x1f8627085a6898f 0x1f9e2db85b516c9 0x204a3f7c4e11221 0x1f1426247f38bf2))) (q (q (w 0xda41fe86628f8b 0x3a4073818f038e 0x17ec06f87fa8cc7 0x185c22c842e8fef) (w 0x1fde3fb8812967b 0x2692582c4951609 0x20425a0c2df092a 0x1b8c2614b578546)) (q (w 0x10cc18686c896b7 0x2d7e30b842b0862 0x2d925d0c4e10a99 0x16a25e9c51d0a3e) (w 0xb7c1784bdb858e 0x2fb61ac839497c3 0x2e225f7c5fb0ff5 0xbba5f8c44b0546))))))) (q (q (q (q (q (q (w 0x189a5fac29d05b2 0xc2a5fbc203040e 0x55a5fcc4a30942 0x16925fdc203040e) (w 0x7f25fec40d0806 0x138c2a64bff80b2 0x300e2708bfc9803 0x7fa602c21d03f5)) (q (w 0x102c5294c078032 0x1b7e30d86de94a7 0x142a465c0a11195 0x230c27f4c0982f2) (w 0x26c64d8838a9187 0x2bf2605c80902c9 0x140257ec20b0a26 0x2d32482c5d9120a))) (q (q (w 0xc2a5a6cb8309c2 0x13846018af50692 0x8dc2df85a6981b 0x30460bc81f8981f) (w 0x15a2609c6d70981 0x258c1cf838706c2 0xe7e46087090dee 0x17e440e823910fd)) (q (w 0x117c3ba4c158bf6 0x1e0a60bc2911336 0x16c1cb4c19824a 0x59c0f74c1b864e) (w 0x307e1de8390983b 0x15b2610c6371839 0x542174c238a9e 0x14440b388d0984b)))) (q (q (q (w 0x2752613c5090a1e 0xf52614c159043a 0x25f41794c2b86de 0x169412d823a92fb) (w 0x23842ea4c2d8b5a 0x30c61f585ac985f 0xfac2d2825b0b59 0x30cc11d85ac9867)) (q (w 0x60c1414c3387d6 0x25f6148897c986b 0x201261bc0bb0209 0x100c2174c17982e) (w 0x151261cc3271482 0xc2a4b6c54d12da 0xd642a6431f863e 0x15242bb86189877))) (q (q (w 0x30fe3348626987b 0x7aa481c20b1205 0x25dc13646718ce2 0x14e42f94c418d2a) (w 0x44009850e9887 0x311e00b850e988b 0xa0a516c1ab1459 0x5bc43d4c498172)) (q (w 0x313603289e89897 0x160a395c9d90e55 0xdcc2a64c4f8a62 0x17ec45243738a8e) (w 0x17ec4324c51904a 0x1eac1d48b4698a7 0x210262ac8190e96 0x17ec3b04c578bf6))))) (q (q (q (q (w 0x12c029874298b3 0x1ec4023875098b7 0xc4c1c64c5b98b6 0x317e1d4856e98bb) (w 0x201246ac3a511a9 0x26c42624c4b9896 0x232a630c3a51363 0x2ac20f4c638626)) (q (w 0x82c0b7897c98cb 0x1eb408c874c98cf 0x28fc01f4c699066 0x31ae06f87b2947f) (w 0x2074636c5fb1105 0x31c624a84c098df 0x31ce2d284830c31 0x151a63ac09f11bd))) (q (q (w 0x2ac07a4c778ab6 0x31ee1d2838a98f3 0xe9463ec20b105d 0x153263fc5690ad6) (w 0x1eb2640c2c7090e 0x1692641c82f00a6 0x592640c5a71902 0x20840b24c85911e)) (q (w 0x2b40318104990f 0x7ec00881f89913 0x285e25c8a169917 0x594646c1b11915) (w 0x1ee40b24c8f8f72 0x324e41b81649923 0x32560c080b30509 0x241e2d38a65120d)))) (q (q (q (w 0x12dc5be80cb0209 0x23ce47985d68197 0x66c12a8275056d 0xade270850e84eb) (w 0x2df641c83131061 0xb2264bc4e10a15 0x66c0fc4c9984ba 0x4d45aa4c9b833e)) (q (w 0x327e46084fe993b 0x3262650c1b303fd 0xecc42f4c9984aa 0x4dc0824ca3874e) (w 0x2bc0654ca5895a 0x1e8422587628197 0x32a60c08284994f 0x2002655c9af071d))) (q (q (w 0xdec0204cad8626 0x332657c07b0106 0x2b401180d5140a 0x32c60db854c940b) (w 0x2cc2659c4ef15e9 0x16a441e4cb5887a 0x32e60db8c9a996f 0x311465dc18503f9)) (q (w 0x32fe0bb8bfe997b 0x87c0bb805903ed 0x310662082ec83ef 0xf261e483cf0615) (w 0x3306007801503f9 0xa0a661c1d51921 0x8746484cc59982 0x6d43d54cc78442)))))) (q (q (q (q (q (w 0x57c6474cc98bf6 0x31da647c1db02b2 0xc041ec4ccb8366 0xe9426143d787ae) (w 0x33363dc8a6e87b3 0x82c667c5130ad5 0x107433c838699a3 0x8dc532830a8cf3)) (q (w 0x17ec3df87ab0dde 0x334e3e187b90bf2 0x1efa66ac5270b09 0xf441854cd78bfa) (w 0x336e2fd87aa99b3 0x33761a4834111d5 0x8ea66fc52f0a15 0xfa42d285c1138a))) (q (q (w 0x1ee419183570616 0x1b3a670c2c709c2 0x1ee46708a650646 0x25940f74ce189c2) (w 0x56463b853c92cb 0x16942e086e915ea 0xc8c185854707d2 0x13843dc8ce106e6)) (q (w 0x16942e086e899c3 0x1a9a374c30707d2 0x10743598437087e 0x1c244d78989171e) (w 0x1fc3a183a90ad2 0x14f459d81a307ba 0x1bbc1bf83790f7a 0x34374830b06b6)))) (q (q (q (w 0x1ecc57a8511188a 0xc343db87af0f72 0x153c3e083290f62 0x33842a68b8303aa) (w 0x1f0a21bc32b09c2 0x33863d586e98bf6 0x330a21bc323086d 0x2bd41b98b830a5e)) (q (w 0x1ee4191830b0d9e 0x10dc2df85bd09c2 0x13846078cda8d9f 0x336e2f382829987) (w 0x328430c848112d9 0x16942d3823b19b6 0x324464084e115ea 0x5c57a852f1986))) (q (q (w 0x1f0c3678c450032 0x6e221bc43709c2 0x320660786cf830a 0x1b3e2d382370d9d) (w 0x8c433e8bf703d5 0x1a34138826d0116 0xa4c2ea87270c6e 0xaec3db87a50f5a)) (q (w 0x14442c787a70372 0x9040d5816711d6 0xa043d487c10b5e 0x1b3c12d8261002a) (w 0x10dc287815f1902 0x17ec49746cf89c2 0x1b3e3e186cf03ca 0x6743678cc91921))))) (q (q (q (q (w 0x10dc47584e10a1e 0x1ca6394850e8d9f 0x8ea367c6cf0f85 0x32060af8183191e) (w 0x1ca627084370e51 0x6bc1468297187d 0x7ac0f7826d005e 0x15ac38986370d1a)) (q (w 0x311403f8743041a 0x1ca415d82390f52 0x169c1168c810f4e 0xc0c1a3834b0b8e) (w 0x1edc3d287c10a7a 0x143c0ce81670a22 0x1ef42a7843711d6 0x7840ed81bb02be))) (q (q (w 0x1b3c2a383730ac2 0x16f43a3472989c2 0x10dc475852d0616 0x1ee427086cf06e6) (w 0x334c64847298e52 0x674394852918ee 0x1b3c21b88eb0a1e 0x14b4185443789c2)) (q (w 0xf0c03083948d9f 0x11043b547298956 0x11043b447479052 0x11043ba47a79022) (w 0x10f44404c818876 0x1dca640cc810efe 0x320443988670896 0x1dc421e88549903)))) (q (q (q (w 0x1df421e887e991f 0xc0455b872c9987 0x334e21b87be8e5b 0x17d42f7840d0e55) (w 0x68c0ce81fc881b 0x2f960848be48e57 0x24d43a1812f0f69 0x338e0db8a7e926b)) (q (w 0x135a672c5c30615 0x24c06b4ce794c6 0x33ae029880099d3 0x25aa676c3a50989) (w 0x33a24b5c2d1024e 0x294a674cbc70562 0x13bc599445588aa 0x22b625788ac94a7))) (q (q (w 0x313249ac93518d1 0xf2c2c64b338972 0x1c4625a87108b1b 0x313a60dc4b51835) (w 0x12d461c43bd877a 0x31360568c9c9873 0x2c2a627c0bf1951 0xc145364b0b896a)) (q (w 0x86625a821894db 0x1c5a59dc9cf1675 0x10f42e644eb89d6 0x1c5e0938b408b9b) (w 0x33a2502c15b1409 0x12ac5964b4182c6 0x2d962748b64965b 0x1f9a5e9c4e717a5)))))))) (q (q (q (q (q (q (q (w 0x139c28d47e789d2 0x15623080548a37 0x2a42597c4a7165d 0x186c1de4a918962) (w 0xc462558310877b 0x2bba614c1611851 0x4b45f84c698962 0x156253805497e3)) (q (w 0xc4c1d3804b0719 0x220c08787a2993b 0x29942e385a69953 0x33be0078b7299d3) (w 0x1d82394c3590e51 0x1e42678c865074e 0x1402679c741074e 0x59c0fe4cf58626))) (q (q (w 0x13c42c24cf78086 0xc4c44f4cf989de 0x4843c64cfb90ca 0x142c5cb853c99fb) (w 0x340618689c099ff 0x340e44f85131155 0x151a682c4b30c31 0x2e542914d078372)) (q (w 0x2e560c08c488a47 0x34263aa83a910ad 0x158249dc05d1275 0x592685c54706e6) (w 0x16c443a4d0d9126 0x6dc6454d0f90e2 0x344e0d981f89a23 0x161268ac37f0081)))) (q (q (q (w 0x12a430c4d178a82 0x346e11c89069a33 0x59268ec4a314c5 0x8cc0b24d1f89da) (w 0x101e20385c49a43 0x17163ae83a910c1 0x200a348c65d0d21 0x144c2ea47a78f4e)) (q (w 0x349611181fa9a47 0xb22693c05903fd 0x5c1414d298472 0x5ec69082809a57) (w 0xd0452c4d2d802a 0xb2252cc42b0862 0x108a697c22d0596 0x3c1414d318626))) (q (q (w 0xd142fa4d338022 0x6040ff4d35868e 0x34e60ed85469a6f 0x60c13f4d3b9a16) (w 0xa0c0be8d209a7b 0x129c3da4d3f8502 0x144c27f4d41892a 0x35161cd838c9a87)) (q (w 0x2326a3c3130f61 0x12c43f6408d8626 0xc4c45687b29a93 0x17d42888501061a) (w 0x35362fc8cd29a97 0x2d945e9843f0ba5 0x110405188d097a7 0x326c68f48d18532))))) (q (q (q (q (w 0xab468f4d4f9932 0x5c69f4d518552 0x5f4285850f034a 0x35563bb81649aa7) (w 0xdb40e581951215 0x1d417882f30986 0x190434a86d700e6 0x194c4628439086a)) (q (w 0x1241d386f50d26 0xcf421a890a9aaf 0x130c1b681cb032a 0x1d417882f311ee) (w 0x190434a86d700e6 0xa0a0cac653118a 0x5920e5c2ab02ea 0x5bc400433d90b6))) (q (q (w 0x23340f7436d90ba 0x233646684fe9ab3 0x21825a8cb510a49 0x27c3b94d5b8096) (w 0x5bc50c4d5d8156 0x1eac050881a9433 0x2844014d5f8ed6 0x1de26aecd5d0ed2)) (q (w 0x1d526b0c16f013e 0x5926b1c111022a 0x18c435d4d6590f2 0x221e44381649acf) (w 0x22726b4c16f13a1 0x22b26b5c81102de 0x22b26b6c3430692 0x23f219fc33f068a)))) (q (q (q (w 0xbc26b7c3d900a6 0x1d5449a8d718412 0x14c1c74d739066 0x9c26bbc3131aeb) (w 0x230c1764d798156 0x13fc2d78a809187 0x18c452885d5127e 0x1c3462f4a8191c2)) (q (w 0x346c2ef8ac68e1b 0x82c08988de9af7 0x35f630d887d1066 0x320446581131065) (w 0x215c02983131afa 0x1dd44908a1d0fd6 0x5400b88670f6a 0x2fc05c80b3001e))) (q (q (w 0x199c14386170132 0x207444185f910fe 0x6d46944d7d98da 0x219c6408b149aff) (w 0x1ed41ee83eb021a 0x37c3ba85a90f2a 0x3606153826101ba 0x434029831314ed)) (q (w 0x24cc3ca87b510ce 0xd3c1ab82e501be 0x156c0da85490592 0x18846c082b91aca) (w 0x6043f5817b10f2 0x640088a1d10ae 0x20cc30b8d7d050a 0x17e443f8c150cce)))))) (q (q (q (q (q (w 0x35f6636881d1106 0x6d4164848713c5 0x35f42ef8d510b52 0x207460a86671af6) (w 0x220c2fc887f18da 0x36064638b209afb 0x1ed40868d83955a 0x361606e80df0f2a)) (q (w 0x35dc281834f15ed 0x36041784af78626 0x1ed410082df021a 0x37406f8c8b0f2a) (w 0x33bc52b89209b0f 0x361c4338d8987d6 0x215a6c3c617036e 0x3dc02980991482))) (q (q (w 0xbbc34a88c501f2 0x1e543da82df021a 0x2e4460b80dd01be 0x361c3f5861707d6) (w 0x2e4644188051066 0x1a546c5c20b05e1 0x3dc30d88c510fa 0x266c16f810d0156)) (q (w 0x37c6c287950f6a 0x219c419880501ba 0x20cc6c387eb1722 0x17e443f8c6d103a) (w 0x1fae6be88051106 0x161a5c8c6171b11 0x44c1774c6d878a 0x15e469d4d7d8522)))) (q (q (q (w 0x86c6b24d3b8a8e 0x34b41414d8583ee 0x36261bf85609b0f 0x2c6266ac61b19a9) (w 0x215a6c6c25b04c2 0x14c4e84d8f80a6 0x220c2fc887e9b23 0x36562fe887e9b27)) (q (w 0x365e104804711bd 0x12bc3da80ab10cd 0x1a0c38c4d998966 0x13cc27785ec9b37) (w 0x292c45a883a9b3b 0x1f40d082289497 0x44c3dd42298102 0x8e42d44d9f8ef2))) (q (q (w 0xa4451789029b43 0x29a60af8a68945f 0x7f26d1c4b117d9 0x11c07c4da582ee) (w 0x21bc66888309b4f 0x11c3d94da98c3e 0x36b64838b189b57 0x8e46d7c5fb1035)) (q (w 0xd3c26d8b489b63 0x169c2ef8b189b67 0x36c643a84db1b62 0x136c6dac1ab0a99) (w 0x2bbc5b64db7869e 0x15b41cd83a510aa 0x5bc0f588ef0e12 0x36cc6db8db11006))))) (q (q (q (q (w 0x187443384db0c2e 0x20c430d886f0416 0x21546348b6c9b63 0x36e6437839b074a) (w 0x15146ddc35910a9 0x15b427b854f116e 0x258c3848db90ade 0x82c0f5867711de)) (q (w 0x186c433886f1062 0x200c0b784db0c3a 0x1c9c346893e9b7b 0x33a42ea8dbf845a) (w 0x1bb431782410b6e 0x370626d858f09be 0x37046e1c5f910e1 0x21d443987d110d2))) (q (q (w 0x37c40d4dc19062 0x2fd26e2c8750bf6 0x1bb431782d912d2 0xe1a4b4c5f909be) (w 0x161c42a839b1546 0x25a42a78db318da 0x21a46e287b30236 0x21d430f88670fa2)) (q (w 0x17e426f49699062 0x1464248899f0d42 0x21142e589690886 0x187c433887310d2) (w 0x13de27b851110ea 0x16dc6748dbf0bad 0x137c376862f0482 0x370427b85f910e2)))) (q (q (q (w 0x21a4401899102de 0x21d443984db0fa2 0x8e46d644f79062 0x17ec438881b0b97) (w 0x13dc4b4c8750bf2 0x81c10182090ea6 0x13de100883109b6 0x16c4351c5b70d45)) (q (w 0x31b6688881a9547 0x36b6418887505a6 0x31b643a85fb18d9 0x80427b8db38fd2) (w 0x123435544f790de 0x2dfe1518b7e9b7f 0x31b469d81b71b5d 0x21d46e0c4db18db))) (q (q (w 0x25dc04582709b8f 0xbb462086950462 0x372e06e87929b93 0x1a0c6e48dcd85be) (w 0x137c40d88030dda 0xa842fc85fb12d2 0x21cc26d815302d6 0x1fa427b883110ea)) (q (w 0x90467441539b8e 0x5ae6208dc9045a 0x5ac54cc2d91531 0x2644376816f0d06) (w 0x25a443884df1006 0x1f4443485f90bf6 0x13dc418887509b6 0x54e0a98dc70fd2))))))) (q (q (q (q (q (q (w 0x16d419b85510c7d 0x17542b7856b0b62 0x1a6434d88e113b6 0x238c17644f785da) (w 0x32243d945518bb2 0x1dcc30b81070236 0x13dc2a845b5825a 0x21144b4899109ef)) (q (w 0x21d443984db10d2 0x154643981530a26 0x182431fc8e90ba9 0x144c43a88e38c0a) (w 0x15462a8887302a6 0x136c2a889691321 0x8041058db28aa3 0x54e0a9855111d3))) (q (q (w 0x20c22a8cc6d10e9 0x34ec645415382a6 0x2b1c6874969836e 0x3643c94c418b5e) (w 0x371e08d81270f66 0x373e4a0881b05e6 0x6ba6e8c5fb10e9 0x154c0f58dd3805e)) (q (w 0x15bc2b684f903de 0x137c376866f1b72 0x25a43f48dc30b1e 0x23bc4ed8dd11036) (w 0x219c26d86950d36 0x186c43788750c3a 0x370c43a44f982a6 0x18bc0dd8d0a9bab)))) (q (q (q (w 0x36f4144828f0356 0x137c37686671006 0x21a46ea858f1b62 0x21d46e782870fa2) (w 0x374440d89690fd2 0x1874433883109f2 0x13e626d81530c36 0x13e41058c6d0fd1)) (q (w 0x136c30d883110de 0x26720a9c15310ea 0x1ab227cc21b043e 0x1752636c491091a) (w 0x33fc2888d531322 0x6d40f581670a16 0x136c43585470356 0x1874439815310da))) (q (q (w 0x238434a88ef0c3e 0x144427b4d538d32 0x59c551850b05ba 0x2644116826d02d2) (w 0x343c62085a71006 0x1f4443488450b5e 0x1874439815310da 0x136c6d789690fd2)) (q (w 0x23aa27bc61f10de 0x1444687c50b0032 0x153c2fc856b10e2 0x25dc4ed84f71aa6) (w 0x54c43686950d36 0x136c6d789690fd2 0x34fa6a9c61f10de 0x1dcc31781bb0166))))) (q (q (q (q (w 0xa844c882a3053a 0x1f444358869050e 0x54c26e86ed10da 0x7ba69fc61d10e6) (w 0x17526d8c1eb1ba6 0x19cc470863109ee 0x147c67f81671b62 0xb6416e862f0312)) (q (w 0x1fa46a98d3f05da 0x21a46d782bb12d2 0x19bc43684db0fa2 0x21bc0a984dd0dda) (w 0x13de30e88730c3e 0x36fa28fc44715d1 0x144457a4ae98922 0x18046a9c56b1a7f))) (q (q (w 0x59c66f899c9b7b 0x154c2a38db1036a 0x19bc43684db0a9e 0xaec0a984dd0dda) (w 0x2ba22a9c61b10de 0x154c30a856d075e 0x186c607886f1b7a 0x21b426d8869108a)) (q (w 0x23bc0a984dd0dd6 0x276c34b87370d2a 0x17e443887e90d36 0xc2c0b38b96875f) (w 0x200c4c883e91b92 0x16bc2db8c410b4a 0x54c43684db10d6 0x154e43988710576)))) (q (q (q (w 0x5ac22381690a41 0x200c4c885d70baa 0x158c37785530b96 0x21c41d788730c42) (w 0x136c6e087e90bf2 0x1a8437d86ed0d06 0x13dc433815309ba 0x1a644708daf0576)) (q (w 0xa0a0b5cdaf1b9a 0x1dcc1d7c1870166 0x18bc147829f1006 0xa1c17882d905ba) (w 0x371c3e888691b9e 0x13dc4338daf02d6 0x54c26e86ed10da 0x25a410587e882d7))) (q (q (w 0x111c29044f790de 0x2a8c14e89790baa 0x36cc103820317ee 0x1a8437d87d110d2) (w 0x2384100815309ba 0x1af443985630d32 0x13dc30f88671b8e 0x17ec40d84db02d6)) (q (w 0x2fdc3f444478c2e 0x21a42238dad05b2 0x54c26e86a10fa2 0x2642223c16b0402) (w 0x36b40fc82ef0306 0x2fd45fb87e9036e 0x1af443388731b8e 0x17ec40d84f70c3e)))))) (q (q (q (q (w 0x185c3e88869088e 0x1374350886d09b6 0x54e0b5820102a6 0x2caa0b5cc4d0f65) (w 0x5ac3a94447830a 0x13762958c0882d7 0x21d20b5c16b0ee5 0x4b40b5415382a6)) (q (w 0x5ae30b812f0236 0x13de285872b19fd 0x1caa0a9c1531061 0x60c2878cff0026) (w 0x1846d1455392a6 0xe941d988550ea6 0x35ec33346838736 0x17ec40d85f910e2))) (q (q (w 0x15141ec8dba8df7 0x15b24a9c54f0c0e 0x276c4ac89531b72 0x371c178869b0d3a) (w 0x219c2b185fb1036 0x37440d49538c3a 0x25a616f879305a6 0xcdc3f3495392a6)) (q (w 0x14442ea85d90ade 0x5bc0b4886d15ea 0x153c2a381ab03d6 0x200c3f487d1108a) (w 0x1a6c4ed869911c2 0x15ac69f886c9547 0x1a6c4ed8aa31b52 0x2bd44364aa38fd2)))) (q (q (q (w 0x238c620c5110a26 0x2a8e4778aa305da 0x183e2ea860f0ad5 0x1c2438e82ed1882) (w 0x26443108aa30d2a 0x158c37d895310e6 0x154643a85511062 0x322c0eb8d4f0ccd)) (q (w 0x6dc2fc88711a52 0x1fa443a8dd11036 0x254e24a8dca8df7 0x276c2b686070985) (w 0x2a8e34e89590d36 0x1a0c5518dcd05e1 0x15aa2dac8670b6a 0x23844ed85d50c02))) (q (q (w 0x238c17686990d36 0x21c4270886d0a26 0x187443989910bf2 0x21d46e8881b0b6a) (w 0x1fa437d85511062 0x16c6d145b58aa2 0xe941d988550ea6 0x5ac55186838736)) (q (w 0x175414388bc82d7 0x36a427f860102ce 0x219c30e88730a26 0x1a6c47089db02d6) (w 0x17ec40d81530d32 0x17e443884e110da 0x2d7 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950939722170378),(24,18943791092408439989870880025708347426),(31,1425454),(42,9187568545176607203530),(54,14497276114),(70,465561775529117575319551556915063255744546),(101,64987511270063823201181838),(122,16926990841650492131688462),(169,141301606277206),(171,14905419600110310195234),(181,3992270355802162028786081672606136347713208367),(184,9445854489055267061929),(185,1324114369164148775),(198,7302553858654636807934968194465862),(202,214768032062890090241803503869556212477074084810858510),(215,1342104577746755594),(229,824254950418882710),(251,96218677321873),(268,1094493471136932041),(276,594274089419844137426158207116),(280,11289920815357093109778),(287,1089973376687325334),(294,1855536378965262368),(314,136351858450599),(338,2434136757675242939008448914014232),(347,133606166544550),(362,702630265642000443),(383,14794739153262386675778),(392,123709354033359),(394,1468220762757857351),(395,1468229559387750471),(396,9445818460807668302029),(399,8523422700980582056135),(414,927840490828922958),(415,133605092892873),(424,181424519471114),(434,1504253408134668358),(438,8486430115490425069607),(441,15168282794),(442,62871706699349633019265160),(463,13245271208861257801798),(471,127005942538393),(476,999912930488230030),(478,1121528814205788361),(479,999913480378753222),(483,72846193360510996046315680),(484,1026944424327389329),(491,1080987069898670224),(492,12987016787981905813536),(493,999914580024598730),(497,1522279351851835410),(507,100949475365906288218857546),(508,53199119357155448965939336),(509,1085492868750647503),(514,1094500067938238664),(515,134706416476340),(518,633900564638783835612818899120),(521,14832533653),(522,73752592536779443454320793),(531,8191178615430451503246),(532,8191327264458147020871),(539,133606166216734),(547,127008761307311),(551,8892357587952868188320),(554,1026944424931434711),(567,1117015867454570701),(569,633900261816965557705260662936),(611,13209463093723271061574),(622,1085494518957334697),(623,23757471843),(625,16242229475),(626,4316799350066922192914),(629,297140974714950986839901093940),(635,74962256293718159898493070),(636,7896017208799139078230),(653,2454431560583041301546289728946210),(655,12987052816778052313120),(656,13282160193960348811304),(657,2434149150677748454006948261855266),(658,13282196226605859799080),(668,1080992019110232232),(669,1117020816129196200),(670,1117024664621220008),(680,9482644385057823440944),(681,9150666051479267631279),(682,1783487032405360684),(683,9445818463005617553553),(688,131957301805228),(697,2515308503280075497729613917339700),(710,9445818460806594273425),(714,93696068076206599713513494),(730,9482590286335145541678),(732,13724918087124272185396),(733,13724936101522781667380),(738,8929151952371149840465),(739,136355885252788),(741,1117026313418793143),(742,3579060207452397232153),(767,213863334035514),(774,1085491220020134095),(775,7627097172625338603273428251639856),(785,1751936541212688394),(786,999913480378310798),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,1823994135250616330),(790,1842008533760098314),(791,15089887040847405711394),(792,3449143),(793,3023169),(794,1932097572630560800),(795,3547439),(796,227051298873358),(797,3350793),(799,36574286196933771651383344),(800,3481873),(802,3449113),(803,3547417),(804,3416349),(805,3547421),(806,101167352111254),(810,3514655),(811,13097638680886774136866),(812,14499591230488700059682),(813,14647165183078376472610),(814,14794739135668052885538),(815,14499591248083033849922),(816,219910647988282),(817,25942769225122153660684405521167855167062856171549),(818,3186983),(819,133603213639863),(820,3186987),(823,3350827),(824,1445681871819456550),(826,3481903),(828,26599578134329822517215302),(829,2040033),(830,3186995),(833,963832449174519889),(834,842272098311569578),(835,2548015),(838,3547447),(839,116560246309013),(840,11695686131284848214050),(841,436897547668414481),(847,3547457),(848,3187043),(849,2535600817311252396811032652480546),(850,222109671243834),(851,14647165200672710262850),(852,224308694499386),(853,14942313105852063088706),(854,15052993570294320398402),(856,3187019),(858,13098692538595090726982),(860,2941263),(862,16712081630),(863,2941281),(865,3187027),(868,29319698112943135964528654),(869,13208413754460270772294),(871,9187528014429429596364),(874,436896997308620825),(876,1121529913046376658),(879,1121528814205984976),(880,1085492866602901649),(882,3252579),(883,3285347),(884,10603683870),(887,16175087821),(889,1288077324264382489),(890,1288072926284996625),(898,277331515718236839119298248748),(899,1544791853705740358),(902,279805883864684250897179738129),(903,1094496769671741590),(904,1085485721589465289),(907,4612122915974116933661),(909,122408203798455938494070850),(911,1616840650576674838),(912,27112915043),(916,123708951093393),(917,128104850071694),(918,72846193360510994770821273),(919,11806208973589243494429),(920,9445818454759481909424),(921,14564368591),(922,194065950040078),(923,3416445),(924,34156139261156903793066016),(925,2292179711696996176202508521848911),(926,1504311682318065678),(931,9150422813659485626426),(947,999913480378720398),(979,9150548930945954291766),(994,29319698112935438443741216),(1008,134156727935154),(1011,2535600817311215543840439949131810),(1013,141302277398624),(1014,14899871951),(1015,74962367014717751138255046),(1016,134156727894231),(1017,12214755382),(1019,12215115830),(1091,1035926881885814886),(1110,133605160050886),(1111,1639378441399271468),(1112,1639378441399312428),(1113,95665095319569),(1114,95667176218673),(1115,12322934001327489499206),(1116,125359158403281),(1117,999912930287362190),(1119,11142049619144025038865),(1120,3383655),(1121,257522661627068779292225044518),(1122,3383583),(1123,2629919),(1124,176473763995670),(1125,26599578080260235488075790),(1126,1364647868610920486),(1127,31133455732197362028109866),(1128,4464580488031405129753),(1129,1292568831210160160),(1130,34156139369260888915304480),(1131,8191286726563405881489),(1132,1616858794464968760),(1133,12987052816778589241376),(1134,2941215),(1135,19647110820264355939139598),(1136,3449209),(1138,1445722008624889912),(1139,36574286156377732283760672),(1140,963832448436150321),(1141,133606233923782),(1142,1026940026482163865),(1143,3383599),(1144,3088671),(1145,36574286124867380446691360),(1146,36574286124865180886564896),(1147,12986944725439260139551),(1148,13872496542763753201752),(1149,13577312604388260962352),(1150,1589788262728384526),(1151,36573843362462369485094944),(1152,1896081971361808440),(1153,96718234826095207838384153),(1154,36573843430029008950460454),(1155,1117026313418776754),(1156,77380440028378443594170535),(1157,2028448957264014187371642338213922),(1158,3481959),(1159,14765670607),(1160,74962256293719262832951494),(1161,1094496770007425226),(1162,68916963049800271264268430),(1163,3023183),(1164,1026937277300465809),(1165,1855536378696826912),(1166,3547423),(1167,238046415151118),(1168,102816082608270),(1169,11142297321521979711530),(1170,101167352111257),(1171,34156139261147557071765518),(1172,11806425149669892284448),(1173,2482463),(1174,2028404384168196328663092620812301),(1175,770202401591640094),(1176,12987016787981636935697),(1177,8412715214940023603353),(1178,123155906691105),(1179,127558852591791),(1180,9482639877615610110094),(1181,8302034728504513446033),(1182,9482639851224109817998),(1183,11437526296992653131814),(1184,11806479192865622130736),(1185,936862535503962271),(1186,309519164374091654748703113254),(1187,34156139369264188121284678),(1188,166578159345678),(1189,2951834876848168493070),(1190,10551974489564368805902),(1191,102266998014131),(1192,111610899841052),(1193,7896048705403993432150),(1194,9187564043226314105007),(1195,19647258394216945615552526),(1196,3514721),(1197,2892097),(1198,1445708812874547232),(1199,3481935),(1200,534854176828936409132123234440),(1201,3514703),(1202,1508732266602610702),(1203,1292586425543950368),(1204,963839045505916989),(1205,29319845686888028321480733),(1206,124258371453102),(1207,1026944424931369167),(1208,1040449725382910154),(1209,1445681871819423758),(1210,1026944424327389391),(1211,3383607),(1212,36574286084320138514333728),(1213,2629943),(1214,19647073926779507122053142),(1215,2810167),(1216,1292563883072208918),(1217,3449175),(1218,2810143),(1219,1292581477405999126),(1220,3383639),(1221,3088727),(1222,2547999),(1223,1292563332980850710),(1224,1117010367546572857),(1225,1040432131183337622),(1226,9150593984536427307062),(1227,2892119),(1228,16309330098),(1229,1117015865104793657),(1230,963869287847886934),(1231,14315123807345938333762),(1232,98967590600828),(1233,17181712543),(1234,29319845722916825407553568),(1235,102816149790886),(1236,129755929600175),(1237,133606502359210),(1238,19647258394225192422604814),(1239,3383631),(1240,29319698112943136232964110),(1241,1589814654229069838),(1242,133606166642866),(1243,1121524408642306150),(1244,2744607),(1245,9187528005075795230806),(1246,1382641371768307722),(1247,1121520017039089872),(1248,1044962120432017583),(1249,1040432130981970062),(1250,100617327722526),(1251,85766269542459),(1252,1157548806339616832),(1253,127558852665527),(1254,13208413754460270542886),(1255,16309330130),(1256,14508844000472858901004302),(1257,8892375592454766067885),(1258,633900262407324427256386158760),(1259,140754200338616),(1260,1153054010322264240),(1261,3481969),(1262,1914091971019407408),(1263,999917328870719511),(1264,72846304000435343800713352),(1265,13557538989),(1266,131957301846188),(1267,1080987070167130256),(1268,1040453573673607310),(1269,11806208971939372072977),(1270,564567761230167837053526679702),(1271,1026938926702100680),(1272,103366643761203),(1273,999917328669425806),(1274,842269899086995598),(1275,1855518784631537696),(1276,1400645325454360590),(1277,247613398103517356855681761290),(1278,247607957051759260403119570954),(1279,1693481561117065272),(1280,13872496542762679066649),(1281,1116979576859156510),(1282,6789163015433742418073),(1283,68177841561655),(1284,19647258394225192691040270),(1285,1441255788969918496),(1286,1116976274834137143),(1287,1080988169074720955),(1288,74962256293719262833090758),(1289,13872496542762075086873),(1290,13208332681418425950255),(1291,113810192195734),(1292,31435871654542306642878486),(1293,1008875042450677789),(1294,122059683840142),(1295,299601136617913825975664427040),(1296,11806461178466844147744),(1297,927784408285929501),(1298,927803650880184337),(1299,1508768004556062768),(1300,109413219557518),(1301,711635265403674654),(1302,1360181105307025455),(1303,279794095952431733781381193750),(1304,19647258430258388293386262),(1305,16926990841650492131713038),(1306,36572035410388216220688398),(1307,103915594293390),(1308,96218677321870),(1309,1094496770007408842),(1310,62870599741574576577020040),(1311,11437765008663691845682),(1312,118211594543254),(1313,11437373169657520209951),(1314,132506252337354),(1315,1693481561116835896),(1316,1080959577744744497),(1317,1080959577744613423),(1318,12282306713),(1319,1116927895785627673),(1320,3449191),(1321,1080992019110232231),(1322,999917328870465686),(1323,122060220809383),(1324,68916963067816319242567830),(1325,1292599620488855608),(1326,36574286156395326617550880),(1327,1080963428250878096),(1328,29319661219450040407744537),(1329,1026944424662982860),(1330,133605831123122),(1331,1121521666642092236),(1332,136351858401432),(1333,999912930287337631),(1334,1121529364297220297),(1335,125359426871496),(1336,13872496542762007986201),(1337,72542006312015054851145870),(1338,1153058408301527145),(1339,2914918868503589281806),(1340,1914056233065988110),(1341,1896046233139953686),(1342,9002956977153652965454),(1343,134702725243050),(1344,8539496118570289373311757392994342),(1345,1094477526070509718),(1346,1153058410180575337),(1347,125359158263965),(1348,8486186851289478258712),(1349,12987016787981636993041),(1350,3023201),(1351,1094496769738989718),(1352,13960339654),(1353,1103507267192979656),(1354,1153054009718055057),(1355,12986944727638752886809),(1356,123617277192009961460531234),(1357,999917328870744214),(1358,13577366650333038239821),(1359,3247018815222586794006),(1360,1292586425544015904),(1361,97020909219052508233990176),(1362,1288077324331507737),(1363,1094498968359362743),(1364,127007620407462),(1365,134156727935186),(1366,11806479192865420607517),(1367,9445854494553160679600),(1368,9187564043226112983216),(1369,1544788004408262688),(1370,29319698144468883111936022),(1371,1026944424662892697),(1372,62480206806862360130151595710674632729),(1373,1292586425275514912),(1374,3579064711049474465806),(1375,9187573055923462799573),(1376,1914091971287842864),(1377,1040449725517127830),(1378,8191070525190499868814),(1379,1099011914909311159),(1380,13577312604388663763017),(1381,1117024664621220025),(1382,29319698112943136233275424),(1383,9445854489054595588249),(1384,1292563883072307222),(1385,1121530463808970968),(1386,1589818499365330969),(1387,26599578134303431016497166),(1388,3579064711049474465814),(1389,77379554490089513994657937),(1390,13577312604388730871887),(1391,9445746397714998075537),(1392,3247018808625517027350),(1393,3247018808627060539423),(1394,7674566194725924225164),(1395,122060556353741),(1396,122408351372412926619615298),(1397,3579082725447983947798),(1398,1040453574210543766),(1399,122059751022797),(1400,34156139369260888311283782),(1401,2097359),(1402,15571149026),(1403,7261929633436688400554274112978975),(1404,1026942225639629000),(1405,1094498966815826037),(1406,299615645461891771489036132384),(1407,5192893616968060929604719974219808),(1408,3514711),(1409,194065950040086),(1410,37782510927659966457446429),(1411,122060287959250),(1412,122059751022794),(1413,118211594543306),(1414,101167352135719),(1415,16443416783),(1416,4169319985712998899729),(1417,1585386372356341792),(1418,3247018815222586794009),(1419,101167352135847),(1420,12349530290),(1421,131956563747018),(1422,136904701657257),(1423,972886933268275348),(1424,1288077325875019807),(1425,824256049930616982),(1426,1044962122311065769),(1427,1121529913046130869),(1428,119989577382464785461379138),(1429,127008761307302),(1430,1026944424327373000),(1431,15101214925),(1432,29319845722928921377816598),(1433,127007553347743),(1434,101167352135833),(1435,136901480038553),(1436,1121529911972389045),(1437,1117026313418997970),(1438,9482639882013656686742),(1439,1040453574210543775),(1440,75263159357832243644145800),(1441,2097367),(1442,1040453574143393975),(1443,2951834874649145237521),(1444,15168258157),(1445,1288112508703596558),(1446,1094506666350182602),(1447,131956563607754),(1448,2434166482744992868098160277864488),(1449,2271889873848535090615370251567138),(1450,999887088878010513),(1451,9150404751430072582169),(1452,1067478470241165512),(1453,1945608371512672288),(1454,127243907144476693860114454),(1455,5213111645829512002355944363393038),(1456,5821685454393598548673618205999129),(1457,999887088877944855),(1458,2535581007851665260734022372622370),(1459,1153045214430691488),(1460,11806749441829015650333),(1461,122060555313227),(1462,131956563632332),(1463,136905372786914),(1464,34155991687204313848217632),(1465,999917328870326415),(1466,132506319446221),(1467,29319845722916825340444701),(1468,1589819052812550214),(1469,931039717331005828323848421448),(1470,1035945567341568064),(1471,11806461196059701379097),(1472,9150679562278284198098),(1473,133606502359242),(1474,1012735900393213761054998544402),(1475,103375628089503363965288518),(1476,29319845722916825407619104),(1477,123616834470152191827386402),(1478,133606233923785),(1479,12323911273100780077126),(1480,1157558709326930095),(1481,16309223639),(1482,101167352111263),(1483,127008761258150),(1484,70124486732194071539032209),(1485,10551929453568162258958),(1486,826968127673954191921234853906),(1487,11806479221453327106080),(1488,133606166577322),(1489,127008761258167),(1490,136355885252797),(1491,15054047413157149401158),(1492,999917878962102422),(1493,133056008208589),(1494,12618036865563303231567),(1495,1589832797848731696),(1496,6774572421017909044438524787998786),(1497,1974497),(1498,55497297295262840561903855236347904066),(1499,1089998115900416159),(1500,1153058410180575321),(1501,34155991763778151360233489),(1502,9187564044325960188108),(1503,1121521666105204940),(1504,1017926229285093550),(1505,1040453574210543799),(1506,1089995918286594247),(1507,1121521666105114777),(1508,75264561580636860640370904),(1509,122059683872849),(1510,8929224051753341321418),(1511,487304290122605574901487301315249060757570),(1512,8929070911221921120426),(1513,4192710258614144095408718211193115768867061794),(1514,195614173317910347790000766993),(1515,9445854495651665469621),(1516,9445854489604351516841),(1517,1099011913835569323),(1518,1153054011328692305),(1519,16309354727),(1520,11806479192864883736605),(1521,1445708812606111776),(1522,1288059732078338073),(1523,130307027779789),(1524,34155733468823773904101398),(1525,1932097572362125344),(1526,122059751022734),(1527,102266796220470),(1528,4464548965583463874585),(1529,1121529911972421813),(1530,11806479223652350337056),(1531,117269494144196338226946082),(1532,1026944424931295389),(1533,122105197422654854925770786),(1534,133605831155925),(1535,96768768655505),(1536,133056343654570),(1537,133606166700245),(1538,1085463729074946190),(1539,109413152407694),(1540,1044962122311000233),(1541,819754099772031030),(1542,1094501718346637516),(1543,1121529913046163637),(1544,1040428282691272873),(1545,1855536378965327904),(1546,1008906933858443360),(1547,67707852753721205614714937),(1548,5829873742162616893457),(1549,118211460325521),(1550,1360178899908419598),(1551,8892330556458291241158),(1552,1950150451093954574),(1553,1657454962584191024),(1554,999917878962077863),(1555,571996609764109550677930729494),(1556,77380403125894095123636397),(1557,8265082710607321956496),(1558,1094498968359354550),(1559,1896081971361939512),(1560,133605831139506),(1561,1094498968694898870),(1562,1040432681274695830),(1563,999917325514956942),(1564,118211795869846),(1565,15168299178),(1566,1085489570014380202),(1567,11031603344631304355874),(1569,616567892894588971334980010152),(1570,15503999119),(1571,127008760971415),(1572,101167352037535),(1573,8486511180284925698087),(1574,122056462246033),(1575,118209782366383),(1576,16107651184),(1577,13825065019),(1578,510087517066008461280727744544),(1579,524347),(1580,9664159760),(1581,927828394320977935),(1582,12322888959833724805134),(1583,13577312602188029493265),(1584,34155733468823776722681870),(1585,255042247670909129261354000398),(1586,12617969311018801094687),(1587,279805581116675472230868787222),(1588,13960339661),(1589,117660294234142),(1590,123315045737123898500644930),(1591,15033909344),(1592,12987070831177165439005),(1593,140753864909026),(1594,160949132097932079029763121166),(1595,132506319167658),(1596,26296202859679909463449614),(1597,12322934001327489499150),(1598,927803650880184367),(1599,111228775972070390909116463),(1600,1117015867252736089),(1601,927828388952268815),(1602,1089970077414260850),(1603,837768498281513018),(1604,999895335282401433),(1605,11812593834),(1606,102816149790893),(1607,7896134288640320413774),(1608,810742502202261534),(1609,98967590600768),(1610,100617260753049),(1611,133606233923750),(1612,102816753819818),(1613,101716571013289),(1614,100949106403997718168330257),(1615,1860043827621675046),(1616,96218878623886),(1617,1080977166776803345),(1618,1013397337601654926),(1619,9150287705671201398812),(1620,1008892086759727135),(1621,1860030081779941390),(1622,7600878270131204579382),(1623,53199082463666751791022216),(1624,124258371461295),(1625,15504023778),(1626,29319845718421472788291606),(1627,1098993769745629248),(1628,102816753770665),(1629,127005405601934),(1630,127008761053359),(1631,96768768680081),(1632,11812593815),(1633,8929233021562488823895),(1634,828762948562706598),(1635,8892141388779454971934),(1636,779216754383495198),(1637,132506319184045),(1638,1013431425616298014),(1639,13577348635934797389872),(1640,111225640025577860217970735),(1641,127004197142558),(1642,1121528814205984944),(1643,133051510644766),(1644,8892357580805304320145),(1645,9482747978299311702166),(1646,133606166700233),(1647,1121523315976249510),(1648,12483543070),(1649,134702725243055),(1650,9187582055974079889589),(1651,633894217187867485109344632992),(1652,1117026313418735794),(1653,7600878243190485016591),(1654,12987016787981637378080),(1655,122060220809359),(1656,927820696397815889),(1657,7600761199081552486428),(1658,13208337187767973437478),(1659,96768767614991),(1660,140753663467696),(1661,1035941172315086919),(1662,702614872478982169),(1663,9150666051479267508390),(1664,1044962119425318983),(1665,1117019159747502185),(1666,2097311),(1667,1062973769357050028),(1668,8265069165717538734161),(1669,131956563345578),(1670,1116991675178483832),(1671,133606233923810),(1672,12550799535),(1673,96768768712870),(1674,130303671894157),(1675,9445818460808070693035),(1676,17181712599),(1677,9150679559526753444023),(1678,8412728729038313152669),(1679,124806650757288),(1680,8412557571359201657000),(1681,13872496542763753201720),(1682,1085463728873414798),(1683,96218677297297),(1684,1094478076094898346),(1685,109413756493990),(1686,8412557571909225906343),(1687,102815746203699),(1688,12618036865013211848726),(1689,12349530255),(1690,1153058407831904440),(1691,100617059385486),(1692,124256693625002),(1693,141302412222634),(1694,1040432681274720431),(1695,15503999081),(1696,8227959494341302665245),(1697,13208413754460270772262),(1698,1504317179809021966),(1699,7600770183740147687454),(1700,1704143),(1701,487326889777570692444627362679159418830878),(1702,127004197232670),(1703,8375664084311025746090),(1704,1121521114201645228),(1705,13577844094016550699056),(1706,810742502202212376),(1707,1115169303941853409147990451689004367291342865),(1708,1616818657659502606),(1709,8929151935873978343439),(1710,963870386016215063),(1711,7896044219949998620695),(1712,69518842685763405895426071),(1713,1008885483583037465),(1714,1008905284121591904),(1715,2744631),(1716,255032272593907155633241767950),(1717,9150620988537844391975),(1718,133606300901577),(1719,279803768724178316658479456278),(1720,11806208974138395328529),(1721,96722330422163268260298799),(1722,12322780866295170981919),(1723,100949106358957323512569887),(1724,11437373169657520111647),(1725,9482720952853525373111),(1726,11806208974138932191257),(1727,1094478076094898349),(1728,1445703312832987167),(1729,309511306356250648309422874653),(1730,67706487523519121943830624),(1731,8412557571909225906326),(1732,131957301543053),(1733,11806425149670160719904),(1734,16443170997),(1735,8265069139324829949967),(1736,23878056036510077672480790),(1737,16242180192),(1738,133055940132923),(1739,19647110815760756311769105),(1740,1008928918520389655),(1741,3055923),(1742,140754200338648),(1743,8486213926217247629345),(1744,1099011913835569335),(1745,13960339598),(1746,96768768680078),(1747,1288055334098952209),(1749,7895918079570966880271),(1751,117660227444822),(1752,91284893901607603404111910),(1754,15168258091),(1755,6644391979),(1761,133055269281878),(1762,14362599510),(1763,7896048690010092216353),(1765,117660294234140),(1766,7896048705403255005245),(1767,792346307286115673470891655216),(1768,14362001467),(1770,16242098262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563793,get4 s2563793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb437dc2870ccd 0x21c440d8dcd02d6 0x21d446085f90bf6 0x22f60298c6a82d7) (w 0xc340218a1d10aa 0x21b40b7850303de 0x17ec438881b09c2 0x21d40b588030bf2)) (q (w 0x154441881530c2e 0x5ae2da88c111de 0xbca2dac9530985 0x28b42a448e38df6) (w 0x27a2516c617072a 0x13846e14c4180b6 0x130a635c8750aa2 0xbc4341856d0c26))) (q (q (w 0x1a0e30e88671b8e 0x20c417988e31321 0xa1c333899091c7 0x15ac30482ed1b53) (w 0x138c34188730a26 0x374440d8c6b10da 0x1a542a8883110ea 0x23a40b587090dae)) (q (w 0x36bc43a416b9062 0x1a0e2fe88708aa3 0x31ea474c62d18d9 0x30f45844c6b869e) (w 0x16a261ec61706b2 0x152411b8ce3090e 0x8842bc821d133a 0x5ac4378c8b036e)))) (q (q (q (w 0x36b66e8881b036e 0x28b26d7c8751b86 0xd6426185410736 0x23bc43a8953187a) (w 0x238c34e89590d2a 0x219c4188dc70c36 0x28b60b5886f0c3e 0x22f60d588bd03d9)) (q (w 0x7bc28183850b69 0x21d40a9880302de 0x20c46e38daf0fd2 0x5ac437861f10ce) (w 0x16d602980f882a7 0x28b442a80df0f66 0x371c4718695118a 0x219c30d8dd11036))) (q (q (w 0x5ac43788310c3e 0x30f2471cdaf0fd2 0x54c0f588550356 0x36bc3f4886d02de) (w 0x1a5446088ef1006 0x26446e7869d12b2 0x238c6e8881b0b96 0x187c43388310c36)) (q (w 0x54e0b5886f10ea 0x59c0f4804313d1 0x7a630b81ab1656 0x7a42a3857115e9) (w 0x1fa44a984c30736 0x1a544778dc71b5e 0x26446e7869d12b2 0x238c6e8881b0b96))))) (q (q (q (q (w 0x187c43388310c36 0x54c0b5886f10ea 0x151c2b88d0e83d3 0x54c0f48855117a) (w 0x26446e7869511de 0x238c6e8881b0b96 0x21d430f88670c36 0x1fa40b5886f1062)) (q (w 0x54e43a8dc31b5e 0x34cc0f4c18103f9 0x185c1e287ec8ae3 0x36b43f482090ea6) (w 0x5ac437883102a6 0x18bc2db86148fdb 0xe7422186ad0e0a 0x1a5c39b84c30982))) (q (q (w 0x22f634e89590a3e 0x80c3f6885512a6 0x54c6d687e9040e 0x20c430d88731b8e) (w 0x21a43e8861f10ce 0x5ac4378875108a 0x36a417741538aa2 0x15446e3861b02a6)) (q (w 0x21bc418861f10ce 0x21d4418896902d6 0x29120a9c8751b86 0x149c2f7416b86b2) (w 0x238e23585f08fdb 0x13844a9c17919bd 0x155632d855493d3 0x28b6110821d1339)))) (q (q (q (w 0x29162ac83550a91 0x2cae2ac83570a91 0x135c26984a10791 0x317a250cadf156e) (w 0x10c0fe4c3d842e 0x31a61da8c6899bf 0xc2a687c167127d 0xf2c1e88bc7157e)) (q (w 0x16bc4ff4ab19562 0x1f863f0886c93ff 0x29ea55fc8c501ed 0x29ee07b8651057a) (w 0x36a646286951af9 0x17da6d6c36913f5 0x17d22fbc2b30a66 0x129c4334daf978e))) (q (q (w 0x135423183c89b67 0xe6c36f4db989a6 0x36f62708b6e9b77 0x13fc28183350a49) (w 0x27641be830a8a4b 0x9ac07d4dbf8b12 0x370e05286229b83 0x14926e3c67503e1)) (q (w 0x137c281452589be 0x373653384d69b93 0x135426b84a314cd 0x373e1ff85ba8947) (w 0x18aa6e8c20103dd 0x35743d94dd3809a 0x36fe2058dbe9baf 0x7b26ecc3c10b15)))))) (q (q (q (q (q (w 0x1b4c2264ddb9256 0x76c2a4444d8cbe 0x157c5de46d3839e 0x33622afc5890b16) (w 0x33662af8bbd8796 0x2644778c1d0505 0x307617889570d2a 0x2c626eec2350501)) (q (w 0x8944ce4ddf846a 0x330461a4de1844e 0x29d62198a749bc7 0x1402592c1a51649) (w 0xf442c54de582ce 0x97413f4de78a52 0x126c56d4de984ae 0x37ae53384d295b7))) (q (q (w 0x37b60b380990505 0x16126dcc1411b71 0x12c0f6440d881a 0x21044328def8412) (w 0x37ce14982ee9be3 0x1e226fac8411026 0x12cc0a34df78526 0x26f64de82309bf3)) (q (w 0x175a6fdc60312f1 0x37f638e82ef0c22 0x7ea6ffc3a71235 0x3746fc4e01836e) (w 0x381625888629c07 0xa24147820f02ad 0x652703c2ef05e2 0xb7416c862f0426)))) (q (q (q (w 0x130c6368ae91c0e 0x2e6c46286d70d2a 0x28861048a209c0f 0x175c17786110981) (w 0x238434a86d71c13 0x3822705c651118a 0x25dc4ac86950e3a 0x33dc6bc4e098d16)) (q (w 0x17e43ae4cf79736 0x26364c68d789c1b 0x1a52707c8c51641 0x384e1798e118c72) (w 0x130c21d83a710c5 0x6dc0fb4e158982 0x1a2c32a8b209c2f 0x386e7058b209c33))) (q (q (w 0x32446058e1d8526 0x1640fd4e1f8876 0x24b2710c21b0362 0x3e407b80e9014e) (w 0x1304371891d0c96 0x1ea424a82df0e2e 0x201c3e387ff0f12 0x90421d82930542)) (q (w 0x1e0c5908788925b 0x387c4968e0b160a 0x2292496c43b1c42 0x14442b382010b16) (w 0x238434a85d905e6 0x2b6432888c50736 0x387e055856781ee 0x388640987c30526))))) (q (q (q (q (w 0x185c21d8e17125a 0x2e6c0218e00925b 0x804371891d1c2f 0x125440887170982) (w 0xeac2754e239156 0x256430a84c30bf2 0x1a5c34e8b650e6e 0x80411182f11146)) (q (w 0x242a5b2c7db10a2 0x130c07481c706d2 0x192434a86d705e2 0x2d9470b864f118a) (w 0x2244428828f0512 0xb7c24a88110fb6 0x388c21a84391156 0x4ec49687a10f82))) (q (q (w 0x71e0838e03026a 0x228c25883d910c5 0x25dc4ac8cf70446 0x2ab434a869d118a) (w 0x20443e08495038e 0x41c49688ab0f42 0x71e70181350276 0x1b8c485c91d1641)) (q (w 0x2d9624a84c1125b 0x20fc3c687fd0876 0x200267bc7ad1082 0x1b8c48e84b10b6a) (w 0x10ec3c484950982 0x2c1270bc43b1c3a 0x385c3d487830526 0x185c21d8e210876)))) (q (q (q (w 0x2e6c0298e049c2f 0x18542fc85b89c0b 0x18bc355871906ce 0x80c147828917f6) (w 0xbc42618aad0b73 0x231439b86950dae 0x10e421a8e050c9e 0x1f0424a82df16ca)) (q (w 0x1f6c45587a11022 0xfc70b88511122 0x4ec0838cf7038e 0x1e7a0e3ce03026a) (w 0x381611c87198bf2 0x24ae07d892b03e1 0x26ca70ec3dd1b41 0x26ce187851f0742))) (q (q (w 0xa0c16381871801 0x121433380b30502 0x388e2fc88a69c43 0x175a0e3ce21038d) (w 0x1a7c47082ef0c0a 0x389614386e30db6 0x1e4402783a111d1 0x389426084c50962)) (q (w 0x1e0c07b80f9014e 0x382c3c787970f0a 0x23a621d8287160a 0x16c441e84831b41) (w 0x1b6c47085d70b5e 0x1e3467b84950982 0x23a621d828711d2 0x10ec14386171c3d))))))) (q (q (q (q (q (q (w 0x27d43fc4cf79082 0x64c02181571ba6 0x3e42ec82d70402 0x247447082ef05e6) (w 0x214c37186db0d3e 0x1fe60dd87dd112a 0x13c2888a5b01f1 0x229431682250b16)) (q (w 0x21941d083a50d5a 0x123c249839b0962 0x29c3fc84c1098a 0xaac15381650ace) (w 0x1e8c3e18cf71026 0x225442088970fba 0x185c21d88e910a6 0xac4fd4567850e))) (q (q (w 0x3e407480a706d2 0x19244ac84c301ee 0x1a7421c8435118a 0xb7c58286950d2e) (w 0x1e843e08aad092a 0x22443ed883f1156 0x71c143856710a2 0x41c701813b026a)) (q (w 0x20144cd8d82838f 0x220c41987950f6a 0x220c60a8b348ff3 0x12144f182c891d3) (w 0xa9c6b28c15036a 0x4d43fc88e90556 0x71c4418e030276 0x14cc40641c7820e)))) (q (q (q (w 0xbe421148e99816 0x6dc01f49f585ea 0x296e55182f093f7 0x79c59ac1fd007d) (w 0x79e100804302ce 0x7242b283670e09 0xfa0e4c6150986 0x2b4459045659916)) (q (w 0xb8260ac0ab0e0b 0x14cc68542e18d22 0x185c2f885f50b3e 0x33de02389568d23) (w 0x17c406985bd0d1d 0x13841b94e0b8c2e 0x387e2ae854886e7 0x167c2a64e25978e))) (q (q (w 0x185c4eb8e250be2 0xb1c30b89d702ca 0x1a42712c23d090a 0xa245fd469182b2) (w 0x1aac51882f11c4f 0x182c3cb87850f12 0x13041988495091a 0x260c34a86d70842)) (q (w 0x2a7c32888c505f2 0x2032714c0f715b2 0x1c5c2a4820b0ab2 0xd6c71480ab0f12) (w 0xfc3488433178e 0x185c4eb8e2503ee 0x8f424282c7045a 0x156446a88a083ef))))) (q (q (q (q (w 0x17e443085490a9e 0x17bc2198511178e 0x8dc12d86918be2 0x275c258848503ee) (w 0x41c0fbc2c70c2e 0x71c08180dd028e 0x389624a8aea91ab 0xba4714c48513c5)) (q (w 0xb7c3c84e2b8592 0x182463f879c9c5b 0x13a40e44c7f85be 0x31fc1788e2f8c2a) (w 0x68c2998cc1007e 0x10d42fa80d30a22 0x27d426084330872 0x260c4ed86950dae))) (q (q (w 0x194432988c50e6e 0x185c0558b210c9e 0x2034474840c98ff 0x14c50482010416) (w 0x200416f81b7007e 0x6d40b28c7f0f12 0x840d5861713ae 0x31fe1898a1491d3)) (q (w 0x194401f879b14a2 0x1e4459081b709c2 0x136c47484950f12 0x16a42d785bd012e) (w 0x14cc20648e98b5a 0xe944508e31844e 0x2ac0da8aeb190a 0x1e7c4078861092a)))) (q (q (q (w 0x12c424188e90bf2 0x23a630b89d71c56 0x185c4eb8a7f0d21 0xbc421a85b88d23) (w 0x1cdc34a8b65155a 0x193c462803f0742 0x2ac59081b715d6 0x2234430849505be)) (q (w 0x1e7c407884f0fb2 0x120c5f986910bf2 0x235447484b1090a 0x51c0e385c9020e) (w 0x17d2348c10301ba 0x13041ec8433136e 0x5c70548d58c2e 0x167c285850f0bc2))) (q (q (w 0x10cc5f489b696cb 0x227c5b285f10bde 0x59c693803f02de 0x185c11682c704e6) (w 0xc4c5e74b658042 0x23541d0839d086a 0x172457584c107b2 0xfa5e7c89510a6)) (q (w 0x1a92705c1b10416 0xaec21c86a58d56 0x26da719c89510a6 0x2b6421083a50626) (w 0x185c2fa8e331c6b 0x16340bf89a09c67 0xc3467d88a50a1a 0x2f1c56c8421074a)))))) (q (q (q (q (q (w 0x124c71984330bc2 0x16a426d8bcf091e 0x163c5f98b650b5a 0x2ac3d1861713ae) (w 0x194452889830c62 0x219459088c50dae 0x5bc1d289b682ff 0x349c219803f15b2)) (q (w 0x96c0b385f10bde 0x8b4163823d04e6 0xba211ec8130c2e 0x108a5b2c2c913c6) (w 0x23545e783130b2e 0x82c4db81a88b2f 0x7b40b3816f0402 0xfc4d0805303e2))) (q (q (w 0x38ac0d581b7036a 0x204c59086530cea 0x38d246ac4b110ca 0x185c2f885ef0866) (w 0x22944db840c979f 0x7b4105816f0402 0x6dc01f805303e2 0x23545e78a7f0356)) (q (w 0x2194010817f047a 0x260c33a84b10906 0x2c8432886530c62 0x275c34888130156) (w 0x51c0e38617020e 0x1e72206c10301ba 0xb2c66c82c91c16 0xbbc68f85bd0402)))) (q (q (q (w 0x16b42d48aad05e6 0x3054462822d0d2a 0x1a464e786171642 0x130c053804f1b59) (w 0x256407b80f901d2 0x1a5c34e88c50c92 0x2ab421c84350d2a 0x200424a82df160a)) (q (w 0x201c3e387ff0f12 0x12c424186911b5b 0x1a5455687188d23 0x12c46d68b21118a) (w 0x335444f46918d22 0xfc105816f114a 0xb2c16481b103aa 0x35e417982ef0402))) (q (q (w 0x231411686310d2a 0x26845908c150ca2 0xac415986911026 0x71c083840d050e) (w 0x103608180dd028e 0x2f1c01885590f79 0x15242cf85f10866 0x1ee430b82c70a9a)) (q (w 0xc62c787af0f4a 0xa2410183690aa9 0x3a426183d90c2a 0x256439b8aad05e2) (w 0x1bdc378869f0c96 0x5bc0c485030df2 0x2d940da892f1922 0x16b42d484db0b5e))))) (q (q (q (q (w 0x35343dd83130062 0x1edc3d282bb17e6 0x1f0c3c182df1a82 0x17e43df40318f62) (w 0x121424180310aab 0x1ec2018c7c30962 0x28c4258841b071e 0xac0168091048a)) (q (w 0x18f432180350002 0x130c1b486a705fe 0x19244ac80e701d2 0x1a5c34e81bb135e) (w 0x324421c84350d2a 0xac41598b05155a 0x1ea416f8031050e 0x1edc3e187831a82))) (q (q (w 0x51c035840d0f5e 0x71c06081070206 0xbac53c402b81ba 0x13ac0e4402d8ca6) (w 0xe841ce84350063 0x1b5c17884c30982 0x193c46287370d2a 0x10d42758e2e806b)) (q (w 0xbc426083690872 0x1a5436b80e913ea 0x231432487371306 0x2c84575864f0ca2) (w 0x38ba048c2df0156 0x10e421a85f10b5e 0x27d417884c10866 0x1cdc4c186950dae)))) (q (q (q (w 0x185c3278651118a 0x916287879a8393 0x31ca206c1b71a4d 0x1ea220dc5a10b46) (w 0xb45cd44eb8966 0xb6055805301ea 0xc3c21c83a11569 0x15341d784e2861f)) (q (w 0x2cdc11c82c7090a 0x6d470f45a1855e 0x1684015463d86ae 0x754649402b838e) (w 0x2e0c5d08acf181e 0x20e41a7843309c2 0x1b5c62e838b098a 0x2e6c32988c512be))) (q (q (w 0x12c441783a70092 0x1eb43a685f9107a 0x185c08381310276 0x37e42d0c7fd1082) (w 0x260c5dc84208c87 0x19441438b7d0b3e 0x3dc60a8ba10a9a 0x185c20b82c7090a)) (q (w 0x8b4258882f0156 0x285401f46978f5a 0x29440db883916fa 0x19445b284db09c2) (w 0x120c07b8bf30b5a 0x1a5c258882f090a 0x1eb405585f9107a 0x1ff42d08643026a)))))))) (q (q (q (q (q (q (q (w 0x21040e38107082e 0x199c41e45a18056 0x21042d082af0bf2 0x7fa015c1c70056) (w 0x82467b45a180ce 0xc4c3508dc88c87 0xa2443d8bf702de 0x1a5443e8aad1562)) (q (w 0x2314100820b14a2 0x14c5cd89570ca2 0xb7c43c87d310ee 0x322a34bc87f0156) (w 0x17e443f82371b0a 0x2d92378c883036e 0x1bc4242848317e6 0x215c34b803f036e))) (q (q (w 0x1ed42fc887f0962 0x380c09d81350f2a 0x20cc0e38107100a 0x21fa378c02b1106) (w 0xac44185f90cce 0xae37881c7055e 0x1d7a0e3c43b0981 0x1bc670a84c10876)) (q (w 0x1f4e3d08cf311b5 0x12544558cf111b5 0x1d6a378c6f10fa6 0x1f4e6518751074a) (w 0x35dc0f88db70a05 0x143243bc16f0626 0x79c5cd4a318a5e 0x2d962fc87c29563)))) (q (q (q (w 0x388c4554bb98f7e 0x102c1a4847099ef 0x1cfa693c5f10bde 0x162a6a0c7490522) (w 0x36b62998d85844e 0x6c46dbc21b03f5 0x33ae67587a89b93 0x2d5e5068b570ed1)) (q (w 0x28365068a4f0ed9 0x105c6ae80a30ec9 0x382e0da8c76949f 0x1df270ac5f90f01) (w 0xa6c5fd4e238bf2 0x182c574895705de 0x38ce02980fa9c5f 0x388c3c04e358142))) (q (q (w 0x87c0ba81fc9c47 0x5d459181fc9c6f 0x38ee2fc89a09c73 0x9e01382b301a5) (w 0x1a7c48e8ab105e5 0x38f64e7888e9563 0x2f1a71fc94903e1 0x12c50449cf939e)) (q (w 0xa4c3a44e418412 0x16bc53e4e438ebe 0x31942eb83dd0b32 0x2ac411686d10e4e) (w 0x10ec70c827104de 0x200443180ab0526 0x2b043294a7d8f62 0x2b062888bdc9563))))) (q (q (q (q (w 0x131247dc20b11f5 0x276c4ac856f14ea 0xe94178869b0d3a 0x2a341ec4a758416) (w 0x2ebc1ec4a8d91f6 0xe840184baf874a 0x13041fe824b06d2 0x3a417882ef0986)) (q (w 0x1a5436b85f901ce 0x193c46286490e6e 0xb7c24a805301f2 0x215443a87b30f26) (w 0x211443488671062 0x40c701813b095e 0xfc01584b1020e 0x82c5d740318b92))) (q (q (w 0x14c7088aac81d3 0x21d43d981038f26 0x22921b4c83110aa 0x24a270cc79d05be) (w 0x7ba722c3d912b6 0x18dc48e89eb1b82 0x11326e0c2090d3e 0x1cd4260444d8666)) (q (w 0x2fea724c4331c8f 0xcc3164e4b8d56 0x130c3058c6d1c82 0x1b8c052838b0a3e) (w 0x37041d38d970d82 0x1d4c439899118b6 0x215440188750f66 0x21a43e888671062)))) (q (q (q (w 0x41c25784b3108a 0x1ecc4c881029c83 0x40e418885510ea 0x390409d8135095e) (w 0xac25881070062 0x37045ad4e41807e 0x6fc1704b5b874e 0xbc40f682a1053a)) (q (w 0x393634f863713d6 0x393e249848f0d59 0x1a1e0f88687127d 0xa0a728c48b0985) (w 0xbc2610c6e31842 0x39560298e539c22 0x2ab272bc2df007e 0x80c10388bd0df6))) (q (q (w 0x17e44388e570416 0x211443a82df092a 0xfc43987d110d2 0x231436b851e8df7) (w 0xb5c5fd80f90d56 0x22f6247849300a6 0x4d43c986fb0f65 0x20c442a8e030276)) (q (w 0x3904258810710ce 0x3932015c0310056 0x17e444140318412 0xae257802a9c07) (w 0x390616980ab0c85 0x220c4028755103a 0x194c15f8a789c9b 0x1d44720886494f3)))))) (q (q (q (q (q (w 0x381a720c8011032 0x20ac05583a7061e 0x1f2440b881f0e96 0xafc3214e078ff6) (w 0x17ec33a87611be2 0x316c0558b9b0ca6 0x17ec4094df181e6 0x39047038df11caf)) (q (w 0x15440798e4d18b6 0x381e25987aa9be3 0x381c720c4b30dd1 0xfc25881071be2) (w 0x12cc3da4e4d8056 0x14066ac85009cb3 0x25960b7896518b9 0x23140e4869516d1))) (q (q (w 0x14c24a82df01f6 0x1eac415878b0156 0x227a5b4c7fb1032 0x21dc6acc9b717be) (w 0x22a4528867512be 0x17f432886530416 0x14c5cd89570bf6 0x314c3748e5b8156)) (q (w 0x2da65b48e57138e 0xb615f82bd0059 0x4ec01f810716d1 0xb4472d42bd826a) (w 0x20143da881d0f2a 0xfc08382bd10ae 0x12c472681350276 0x2e2215ec02b0aa2)))) (q (q (q (w 0x13925c4c43b0526 0x175c63284e5811e 0x80c10388e11306 0x2e6c46f8c790ca2) (w 0x20a4029843b0526 0x37d272ec0ab1032 0x17ec46288ab0d2a 0x271c53e80531736)) (q (w 0x2afc4fb4e5f9cba 0x207453dca7b13ef 0x2afe0558e5f1336 0x80c72fc62f1c9d) (w 0xbc426082a1053a 0x231434a86d705de 0x14c16889b301f2 0x1fec40889950f12))) (q (q (w 0x1f1c3ff88051002 0x2afe2a88abf100e 0x10ec1498b050f85 0x1e0c3e087b50f52) (w 0x4ec09a84b1157e 0xfc08382bd1c9a 0x205215ec02b0aa2 0xac15e8abf98ae)) (q (w 0x29d430580e8857b 0x167c377830a81d3 0x3a441285311632 0x17d42f885110b7a) (w 0x209c30b89d7007e 0x308447b40e98bf2 0x20aa064c4330192 0xabc08380c901d2))))) (q (q (q (q (w 0x206402583a70412 0xfc3a582bd0962 0xac25987ab0056 0x125472480e88193) (w 0xfc02982af020e 0x29d632a80f881d3 0xb5c16d818b0549 0x1a7417882f303de)) (q (w 0x3a44154c218cee 0x4d43d5813b0f16 0xac06484b11032 0x355c3b040c9857a) (w 0x214c44a87dd10ca 0x41c60e82d3059a 0x3a60798c5b055e 0x3a46abc20918b1))) (q (q (w 0x39260298c5281d3 0x268260ec9c7183a 0x162c2ad85331bbe 0x185c62e839b0b12) (w 0x3e4329895f1ab2 0x17ec2fe88a51152 0x8041058c5300a6 0x41c074813b183a)) (q (w 0x1544258803f055e 0x390406482bd0056 0x3260158c6f0192 0x1b1c7278331170d) (w 0xa1c6f640e98c5a 0x24744f581ef01f6 0x23dc371869f0c6e 0x1e2c09d874b074e)))) (q (q (q (w 0xcc602981070e2e 0x4ec3c584951c8d 0x41c19882090e96 0x1b8a198c0530876) (w 0xe9c07188f70062 0x3cc083874b028e 0xc6029881f0f92 0x393c04c88fd0981)) (q (w 0xa840b3862f0506 0x7bc16b82db050e 0x3512071c2f105e6 0x1b5c2c58313135e) (w 0x130437e85110a42 0xbac45e86590bb2 0x1c944d9861705ae 0x80421d805314ea))) (q (q (w 0x148610382030416 0xa743178e4f1c8d 0x81c412852105de 0x19dc071820b0406) (w 0x4ec3c58a750d3a 0x14c4d983310062 0x205c40f88190876 0x154408388290f92)) (q (w 0xcc653c80f88063 0x41c72980f318b6 0xc46ab80f318b6 0xfc15e80c90962) (w 0x14c19845218056 0x3a2168c2d10f22 0x23dc24780a70bfa 0x1e4421d8b7701ee))))))) (q (q (q (q (q (q (w 0x218c42187cf10b2 0x25647298053009a 0x1a5434e88c51312 0x22aa074c2d105e2) (w 0x397c26042d18bf6 0x231417786d7053a 0x26cc53a80f90d3a 0x22543ee88650f46)) (q (w 0xb442fd843b10a6 0x80c10389c71c92 0xc4290813b01d2 0xac2a8803f020e) (w 0x31bc25880c9057a 0x12cc3d840318056 0x37e409886e88193 0x3a601580311c0e))) (q (q (w 0x381c07481350dd1 0xac55f802b0062 0xc614382828057 0x7bc17980e982ce) (w 0x231433a86950263 0x12bc01542bd8ca6 0x148629385f48057 0x1302152c8070549)) (q (w 0x393c35588bd886a 0x18bc0ab83ad0762 0xb5c16d828f032a 0x37043218d970dc6) (w 0x20045cd82090156 0x216462d87510f22 0x3cc42a88430f9e 0x37401f84b10236)))) (q (q (q (w 0x23f653a8c20875b 0x231433a869501c5 0x23dc1d880f90ca6 0x172447e40e38876) (w 0x21643e782690182 0xec608d803f0412 0x1b8c1d880e310c5 0x1d443c88209123e)) (q (w 0x210c3e7885918b6 0x3741d684b110aa 0x38e08d803f01e6 0x347a1d6c97b1af1) (w 0x14442b743b18562 0x185c21984bd0bea 0x25ee01c807c91fb 0x29d608d83ad05e5))) (q (q (w 0x24253cc60b1bf5 0x12542e4811b0512 0x36041774b778bf2 0x46c43282df16ee) (w 0x215406e87911002 0x12c442a8a7d0962 0x386253ec11b01e6 0x1a3a5bbc2ef1252)) (q (w 0x103e06a80cd081e 0x307601080b31632 0x3074157856710c5 0x38c53e885501ba) (w 0x12c401580f30236 0xe3422688f681c7 0x29f608d8e52889b 0xbac305860511e5))))) (q (q (q (q (w 0x2fec5748e46983b 0x25e2610c0530236 0xd26a2c29d0b6e 0x22ac5fd85f915d2) (w 0xa4c14488910fb6 0x260c34a89f505de 0xc3c4ab8651118a 0x14c08d80ab1736)) (q (w 0x355e7068760806b 0x1d026acc5f91141 0x182c0c582a516b6 0x9240a681bf05be) (w 0x384c0f682f103de 0x722152c0530236 0x1d04055849505be 0xa920e4c11b0e92))) (q (q (w 0x19d42e481c90412 0x72646286950ca6 0x27ac0ca824905e1 0x214c3ee88950412) (w 0xe0c08d876119e2 0x656462869500a6 0x46c02980f90392 0x6520e4c0c1007e)) (q (w 0xbbc4f5874105be 0x46c07c88c50d2a 0xfc0e4828700a6 0x124c247844c8393) (w 0x37045ad86c10dc6 0x1d4c4018793074e 0x3040e4884510d2 0x38c01f80530236)))) (q (q (q (w 0x2420e4c5c901ba 0x17e43cf880f092a 0x7dc474824117e6 0x7b2048c5c90236) (w 0x6ac249848f1c96 0x235416485970482 0x8411e830f1152 0x1f7444a80ab02fe)) (q (w 0xe0c40987a310a6 0x29444c186310906 0x1b5c32986750ca2 0x46c02980f9118a) (w 0x2f3c53f8e2a82ff 0xb0c08d88130156 0x19444c1817f058a 0x46c01f805301f2))) (q (q (w 0x37407184830122 0x12543cf40918392 0x227c0ea8cd482ff 0x35e4116816f0592) (w 0x386440989a118f2 0x24a416582010d22 0x18c434a82ef05e6 0x46c07c8651118a)) (q (w 0x24414382b10566 0x374071803f00a6 0xe842dc40918392 0xbc426084c307fa) (w 0x1cdc34a86d701ce 0x3e432788c50c92 0x125416f80530236 0x200c3c9887506d2)))))) (q (q (q (q (q (w 0x24442288690fa2 0xe0c08d80f30b92 0x24606e803f01c6 0x22aa0e4c25b02c9) (w 0x385c01a87a105be 0xd601f811b01e6 0x46c01a8e171021 0x37407980e3007e)) (q (w 0x3cc04881030122 0xfc07183830236 0x2c207403581ba 0x2460598b190506) (w 0x3740158103855e 0x2ab445541f7806a 0x24414385670f42 0x1b5c34a80f30de2))) (q (q (w 0xac08d80f9118a 0x7dc01f80530706 0x7de07180dd006a 0x7dc3c981030df5) (w 0xac07180dd006a 0xb2c0f140358236 0x7de629881881c7 0x2d0211ec0350962)) (q (w 0x17c212dc02112f6 0x2d045e3802919ca 0xe045e342a58c2e 0x21400781db01aa) (w 0x2292161c02100fa 0xbc447e860b0afe 0x354007807b0402 0x130c47b84330bea)))) (q (q (q (w 0x46c30b82c30736 0x182c45242c38042 0xe6c04a84c319b2 0x804165808501e2) (w 0xa1c49482f305de 0x46c30b80210586 0xb4c72d42c3806e 0xafc305882a86d3)) (q (w 0x10cc0f682f10982 0x3c04280d50402 0x14c08d82290042 0x2406b4085807e) (w 0xe40768bc701a2 0x2144f2854881db 0x19d42428df10056 0x231436b86950ca6))) (q (q (w 0x46c01f805301f2 0x8f41c180350372 0xc2c29885f4810b 0xe02114c617178e) (w 0x3c404a82290ab2 0x3c066422985ce 0x8a4049825b0042 0x96e29985f48453)) (q (w 0xf2c1528bc702ca 0x185c07680850452 0x231434a86d70586 0x14c07c865313b6) (w 0xe0c6f8847b090a 0xfc01a823d0236 0xb4c64340858056 0xac415982ef1342))))) (q (q (q (q (w 0xac1618085050e 0x194c4ed848508f6 0x3e446286d70d2a 0xe0c08d8df100a6) (w 0x21601f8035047a 0x20244108369112d 0x8f401f80850236 0x332042c0350aa2)) (q (w 0x2cc15e40938126 0x1d2a076c11b01f2 0x8240ca82298bf6 0x14c08d80ed01f2) (w 0xa9662c874a832b 0x1ea0cac195007d 0x3b410080211a66 0xfc02982af006e))) (q (q (w 0x2c04940ed832a 0x2cc526828302ca 0x185c15789d701da 0x15440158085047a) (w 0x12c45b44085806a 0x154408d803f01e6 0x209a049c085006a 0x40c04940ed8bf2)) (q (w 0x1fea042c02b010a 0x37d2049c11b1cba 0x1a544558865005a 0x39245cd88c50bf6) (w 0x12c40498e570236 0x4c2016c551007e 0x1a7c31b891d1696 0x182c26086e30127)))) (q (q (q (w 0x40e029811b14fa 0x65621d811b1839 0x40c0ca8d451841 0x46c02989b30876) (w 0x1f2440b881f1056 0x14441ff85d28207 0xe6c1ce858b0d56 0x1b8c39384c111ee)) (q (w 0x185c14e8bfb123e 0x46c02989b30876 0x2b0447b41958402 0x1a7447089590bb2) (w 0x6560ca82ef0d32 0x40e40c81031051 0x40a11ec11b0661 0x394a15ec03f05a2))) (q (q (w 0xfc6298053047a 0x373c260423d8236 0x231447086d70bae 0x1c542fe80f90ca2) (w 0x10ec3ee88950cba 0x46c16682d305d6 0xb0e02982070406 0x225442981951149)) (q (w 0x10ec08d86170fba 0xb0c2fd820b0402 0x40c15e823d18a6 0x1544042802d0962) (w 0x1432016c03f006a 0x389c17740358656 0xb6257802c810b 0x35ca081c6171529))))))))) (q (q (q (q (q (q (q (q (w 0x220c2fc82df0d2e 0x2e6c46286950ff2 0xfc02980f3100a 0x220a0cac02d0f2a) (w 0xbba11ec79505be 0x8f404882871c22 0x14c016802b032a 0x12c442b80dd007e)) (q (w 0x9ca048c02d10ce 0x3743ca419593f2 0x31bc0168091021a 0x156c0f1402d805a) (w 0xb201bc037036a 0x12c4064402d895e 0x49c16f8a5a8123 0x8f606e87828193))) (q (q (w 0x1f0c04883a50192 0x31dc64840c98966 0x6ac26d82b10566 0x23040f585031a96) (w 0x10cc178869511de 0x1e0c093871705be 0xc4c06487bd01ba 0x35343df87bb02de)) (q (w 0x1eac3d487c30bf2 0x24430b84b30f66 0x10ec38b823c8193 0x1eac11ec7c30f82) (w 0xfc06484b30f66 0x4bc3a040c9805a 0x271458c42bd824e 0xb9e25982af0587)))) (q (q (q (w 0x12cc173823d0f65 0xb40648e07005a 0x12142a440c9895e 0x96a11eccc90ab6) (w 0x17c212dc6170566 0x3244173c2b10b7e 0x155a175c61704b6 0x1efa198c6170ab2)) (q (w 0x2f1c2fc823d05d6 0xb43e183310f72 0x26bc4c4808c847b 0xbae30185d6811b) (w 0x23436b871d097e 0xe6c1e8830b07de 0x5bc48285110b16 0x353404887bb0626))) (q (q (w 0x1f04149843b0bf2 0x1e9430b87c3047a 0x1ea43d987b90f5e 0x1ef410487430662) (w 0x804016803f0416 0x5bc67a40c98192 0xa4c21d85d8847b 0xf2e189850286d3)) (q (w 0x2fda1fec5bd0615 0x49c582440f8d42 0x32625980c8889b 0x267223dc95b07b1) (w 0x37dc3d0455785c6 0x200414988628acf 0x302c1498d0c8b2f 0x32625780c88b73))))) (q (q (q (q (w 0x324157802d0585 0xa1c71042c38966 0x1f0c3c18127160a 0x1ecc06e87c10876) (w 0x32401682c30966 0x326257802d1c0e 0xb0e30b89d71c61 0x12cc01686e90191)) (q (w 0x3240168e588193 0x20bc6418876805b 0x18dc4af890d0f5a 0x2bda064c6d10d9a) (w 0x1a240d5895f121a 0x2ac0b78273032a 0xe744b18c5c8cbb 0x1b1463f82ff0dee))) (q (q (w 0x23c2d683e309b6 0x10d41ee865d045a 0x2df421084230872 0x20bc64180c90156) (w 0x20f425784b11062 0x20b441a88410bf2 0x1f8c25987ad1066 0x32601687fd1072)) (q (w 0x2c0b38dd10105 0xe9c3a6850f188a 0xe3c1c5830d0736 0x17e4420465d8fc6) (w 0x324c31e88148d23 0x16f42df85fb0616 0x1a4441e8c731082 0x185c57a852f0a5a)))) (q (q (q (w 0x1a5e01680c9106e 0x1384362c6911079 0x1a5e01680c90d2e 0xd3c2d682c70a99) (w 0x257c20f865d07ba 0x194432989830cea 0x3f4257883109c2 0x12bc41880ab0876)) (q (w 0x17e42fd883d102a 0x320c34b883f1082 0x1f8c419802b105e 0xb425987ad0ffa) (w 0x1a42015c4b10192 0x326016883d005a 0x21042fd86671029 0x20547148d7e8cbb))) (q (q (w 0xaac1538c9318ae 0xb401580c90cba 0xb6087878c8057 0x2b72064c2011b21) (w 0x17ec40a465d9692 0x73e0e781648d2f 0x208c4128d231051 0x43c08c87408dd3)) (q (w 0x1c5600a80ce8df7 0x1d0a3fccca90f85 0x1eaa37dc6fb1832 0x3da43bc81900a6) (w 0x5bc6e348d5821e 0x17ec4d048e98ca6 0x17ec45448fd990e 0x3b4415495b8bfa)))))) (q (q (q (q (q (w 0x153c49340ed92b6 0x42c3ca49278356 0x1dec096883a92f7 0x46c08a876c9367) (w 0x46c096876493cb 0x296e1d28aba93f3 0x59253ec3131131 0x291c2844a958eae)) (q (w 0x2e840ea8b829583 0x1e0422588aa95ef 0x2c6624a87a0960b 0x1e725a0c1031149) (w 0x21d25a4c8a5092a 0x22aa5a5c781087a 0x4ac3b24b199632 0x45439f4b5b8232))) (q (q (w 0x1de25adcb5b0e86 0x3743c64b69887a 0x2a8471a4bcf892a 0x12c4418882f087a) (w 0x1eb44f2876d095e 0x2f3c25d81e50056 0x2a862598abf1082 0x318a5e7c00f1505)) (q (w 0x29541414c0b80a6 0x2cee5fe8b3a94ab 0x1d725fec30708e9 0x20a260cc861074e) (w 0x35644524c1d85a2 0x31660298c609843 0x2184630c5f910c9 0x3326277850898c7)))) (q (q (q (w 0x11d2672c325085d 0x11d621584310682 0x7b267ac1a30a15 0x1e640b249499292) (w 0x352e2fc88749a8b 0x35663bd843d10dd 0x35ce3a083b30f39 0x37063b5843d1035)) (q (w 0x371e3b1843d0f25 0x2d526e7c1871891 0x12c4314dd18172 0x356c3ae4ddf8ebe) (w 0x34560f08d149ab7 0x292a0f0c1e11b11 0x129c6cc4a4b83ca 0x1fb630d87ec9b13))) (q (q (w 0x2872527c269149d 0x18744714a1d8962 0xde112803691c7 0x148a4eaccf913a9) (w 0x1874251452389ce 0x128609d84a08947 0x365a321c1170c85 0x5842af4d97822e)) (q (w 0x33660b08cd88abf 0x1cb249dc4ad1275 0xb9401b472d860a 0x366667c8dbe806f) (w 0x33622afc61b0abd 0xe9c62e4cd9844a 0x37b60ea81649b7f 0x1eea6f8c30d0699))))) (q (q (q (q (w 0xc4c40c4d479a8e 0xc3450e4df59046 0x37e62fe874a9bef 0x285a6fdc95f18b9) (w 0x4243d14e078172 0x118c1e34e0d8f86 0xea462e43c789a6 0x38864fa88449c2f)) (q (w 0x377e3af8ddf1c2d 0x206e40d843b1039 0x1bec3aa897b0f69 0x220c21d88748df7) (w 0x389e2fc88a492f7 0x1e52714c5f91155 0x7d41ca4e2b994e 0x6cc0fd41f58a92))) (q (q (w 0x2cbc5318b069c63 0x10ec6b24e4187d6 0x321a6b2c99d1a1a 0x335c3d54c879c6e) (w 0x36566ca881c99af 0x391e45385fd1051 0x391c21d86831035 0x206c41446839b2a)) (q (w 0x392e2a789469b2b 0x3172726c1b102c9 0xa8c57e4e57874a 0x27944fc87ac9cb3) (w 0x4ae095874c9cb7 0x397640a812d0ed5 0x12ec72fc6210c31 0x181430189a49cc3)))) (q (q (q (w 0x19c633882f0934b 0x1db2731c5fd1079 0xd644b6412b8256 0xb601687ac9ccb) (w 0x1e0a733c5fd1031 0xb601681270236 0x7e2734c43b10e1 0x30a2735c22102ea)) (q (w 0x2df44174c298ab6 0xe461fd83909cdb 0x37d667d85fb1be9 0x39be42084950f19) (w 0x39c61ee848b0911 0x39266708e4910ed 0x39ce097812d0e7d 0x1d32731ce631029))) (q (q (w 0x49615e878d024a 0x9f273ac5fb1051 0x44c3b84e7784ba 0x7fc0cf8e4c9cf3) (w 0x183c1764e4d83fa 0x230434f87090e3a 0x82c4b94e7b8df2 0x332450849739252)) (q (w 0x3326105856a9423 0x2dc273ec35314c5 0x330461c4e7f842e 0x375e5278dd69873) (w 0x2d52740c1230e7d 0x4a43a04b558176 0x3a043b14e83823e 0x285e0568a169d03))))))) (q (q (q (q (q (q (w 0x102742c69f0e5d 0x76603e808303b2 0x22b2743c9db1879 0xad44eb431f863e) (w 0x134a744c16302ba 0x13c42a24e8b826e 0x97c04b4e8d89da 0x1512747c0cf01aa)) (q (w 0x3a0c7404e9186f2 0x283650687fc9d03 0x320c41c8d690ff9 0x3c2174d698f5a) (w 0x4343a04e838026 0x1243b04e93822e 0x27c1488bd49d2b 0x20543b5874b042e))) (q (q (w 0x2f56083813d027e 0x2d6c3ba8d630f69 0x20bc097875096b7 0x4243d64d6390ae) (w 0x1d8a084c78d0eda 0x27c4644e978226 0x4a43aa4d7d9afa 0x3242739ce730eea)) (q (w 0x162c2c485330ab6 0xe9c4b386f49d33 0x1b4c1bb87309d37 0x12dc59f473186e2) (w 0x45404f8d6e967f 0x3a5e0868e969d3b 0x135a74fc5131879 0x1d42750c3cf0282)))) (q (q (q (w 0x3a8e41787b1022e 0x160a752c3211265 0x4343da4ea786ee 0xb601688330f2a) (w 0x3da754c22303f9 0x88c6f34eab9302 0x1ec41d287bc9bcf 0x3abe14e86269d5b)) (q (w 0xbb25d4c0bf1751 0x4ac4194eb18416 0x1b2c3dd412b9ce6 0x26ce1d289b29ce7) (w 0x3a5c3b2811f0f05 0x38b443241098212 0x3a5e0d589489c5b 0x3ace3d1810d1081))) (q (q (w 0x3ad63bd82911019 0x3ade3ac816f0e91 0x2ffa75cc0b515d9 0x26e44a64bff830a) (w 0x28c60bc8a309d77 0x2b9275ec09f1c65 0x68c0fc4ae580b2 0x3b061008c8a9d7f)) (q (w 0xdc61be83711351 0x2332540c2931501 0x45c37a48cd89b6 0x22640b7880c9d87) (w 0x3b1e61f8db09d8b 0x1c324c0c9811c65 0x85c46f470d842e 0x191434c4ec98092))))) (q (q (q (q (w 0x3b3604f89809d97 0x3b3e3c181230e85 0xbca058c0b11589 0x5bc7664ac59d82) (w 0x3b4e29985829da3 0x3b3a76ac8c71b15 0x3c0ff4ecf9d26 0x3c69b4ed784f6)) (q (w 0x7ee0fd803e9a6f 0x375e6ae8dd70f51 0x34aa383c7070839 0x12c3b04ed98032) (w 0x3b7602988ca9db7 0x3b7e2ad86d30b11 0xd32770c9850845 0x1d4a771c013000e))) (q (q (w 0x12407d4dab9b56 0x3b9e0b389d09dcb 0x3b92290c61b0a41 0x9842034ee9923a) (w 0x1ab2203cad30a42 0xfa775c4450892 0x19940b94eed9bc6 0x7b40b9c1bf0c4e)) (q (w 0x194c0c582490cea 0x38d46c8895711be 0x199610580530142 0x135a777c21b1a25) (w 0x46c41e4ef19b32 0x130c1b5856c9de7 0xdae1d586d70e12 0x17d42f885311525)))) (q (q (q (w 0x26e463d4a938c36 0x376e6ed80fa9deb 0x31252dca5b1c65 0x2aba765c9291d96) (w 0x14c31c4aaf8c36 0x14ac1558b988c73 0x76c5574b9982fa 0x156c66a46df8dbe)) (q (w 0x339625a8ce499ab 0x22a2291c1970a45 0x26c07b46138c26 0x3a607481ee9def) (w 0x4c634f86370261 0x33a03bc07701e1 0x1522078c4d30826 0x2eac55b4ef986f2))) (q (q (w 0x3740764efb88b2 0x1efc0868efd8f3e 0x1e7a77fc83d189a 0x45c09187bf01b6) (w 0x3bfe41e8eff0eba 0x3c063df80d901d9 0x1df408f879f0226 0x28e277fc83d1dfe)) (q (w 0x3c0e01f8a39836e 0x15ca5f1c3a517c5 0x26941ff82530756 0x175c26284c10a3a) (w 0x1a7447089590bb2 0xa8c4948ecb0d32 0x3a5c2a442538416 0x153c1a78eff0757)))))) (q (q (q (q (q (w 0x15b448f87128a3b 0xe2c77f851d0ae7 0x1b261d286c88a3b 0x2696096802b0ef9) (w 0x16ee2dd8d9b0461 0x3bfc08984ad0f7d 0x3b2e16f8d8a9b37 0x1302782c47d1635)) (q (w 0xd045484f078896 0x83445f4f09868a 0x1b5c7178a96917f 0x28418788c50d2a) (w 0x14c3be8e5b1c6a 0x22343fa802b1542 0x21fc3df87d9109e 0xc4c4e1889a9c5f))) (q (q (w 0x262407d84210086 0x3c2e37186d7123a 0x31c4786c0dd0f3d 0x330c0508f0b1e1f) (w 0x3c2e0db887f0efa 0x2492787cf0f01d9 0x10ec4538f11855e 0x20f2789c4af10e2)) (q (w 0x1e7c4928287155a 0x3c3c371869f01ba 0x21c43df8f0b1e26 0x12c425784b310c2) (w 0x3bcc45484bb01da 0x12cc25387bf10fe 0x26964d2887e9e17 0x1db2787c1811241)))) (q (q (q (w 0x24343654f138222 0x3c5e4cb84209e2b 0x20ca70ec5af1c39 0x11fc1c94f199542) (w 0x3c6e15382808727 0x96a78ecee101f9 0x3403f4f1f978e 0x3c8e0f7803e9e43)) (q (w 0x30160b281b31809 0x3c9615982b102c9 0xef41fd8aef0615 0x3c9e0ad822a877b) (w 0x2832068c14701a1 0x44c71a4a0d96ae 0x3cae490803e9e53 0xfa774cee90d81))) (q (q (w 0x8746464f2d808e 0x27c089897c9e5f 0x35f60898d7c9e63 0x2dc20bac1751989) (w 0x31f442f4cc58416 0x165e2cb882e98fb 0x3cce22080a1083d 0x33fc622872b0a15)) (q (w 0x36de0d98db69e6b 0x247479bc1131549 0x3cee08687909e73 0x7e279ec54f1351) (w 0x3e279fc57f0a0e 0x31327a0c7b31b56 0x43443387b3095a 0x47c3b98831024e))))) (q (q (q (q (w 0x3742a84f439062 0x3d0c7a3c7931e8b 0x3d2606c85509e87 0x3d243d981171061) (w 0x20c27a4cf430ea6 0x1d4c7a487930246 0x2fe41e34f439e86 0x126c2694f498e5a)) (q (w 0x155e17285569e97 0x231434a808512ad 0x11ac3b9408581f6 0x54c14382910bea) (w 0x3d3e01584709e9b 0x3d462a884e1181d 0x1b3a7a9c4e11639 0x31cc57a83730b7a))) (q (q (w 0x54c2a884e1036a 0x3d447a9899d10d6 0x1b3e0ed89aa86e7 0x14327a8c8c50de9) (w 0x7fc0d180430e7a 0x20c239ec1791822 0x1314371869f1252 0x219c0158c81074a)) (q (w 0x3d0c25c84ad10aa 0x120c2d64f538fd2 0x375c1294f55846e 0x219c0158c810ee6) (w 0x1fa4439884510d2 0x3d4c41884a71e86 0x54c30c83730b1e 0x3442129c3731322)))) (q (q (q (w 0x33d4608437383b6 0x26ac1b9899d02f2 0x18647aa8253036e 0x94e0a9855109c2) (w 0x158c2a881b71a15 0x2dc41d98db286e7 0x3d0c43989910a26 0x5641b94cf59062)) (q (w 0x20c410b8cf486e7 0x6c469c8c8a99eb 0x3d541b9899d1a73 0x121436943738aa2) (w 0x29fc24185a89b67 0x3d4e2a881b7046e 0x1a127abcdb31339 0x68c67a85ef0b3e))) (q (q (w 0x1d4c7ab81591936 0x21b40a98f5309f2 0x15441298373036e 0x3cc21b9c5511a22) (w 0x1dcc41884f98416 0x12cc3d984a70056 0x1a163f4880302de 0x36c413681550461)) (q (w 0x24a434a88ef12ee 0x2b2418a41558416 0x163c60043158a06 0x1a040aa83591593) (w 0x6ac0528dd30cda 0x23bc4bb81eb04e2 0x21143e889290d2a 0x21540b784f51e86)))))))) (q (q (q (q (q (q (w 0xc520aac20b00a6 0x70c46089db09be 0x362c33886950d36 0x1bac0ab86af05b6) (w 0x1340298dd3000a 0x3b2c43a40058416 0x29407b88c50d2a 0xa3c1448d4b000a)) (q (w 0x20c47a2879302aa 0x3d0c42287d110d2 0x1ecc401816f0576 0x162a887e91b8a) (w 0x25f2052c0df1b55 0x313408287730132 0x2bf20aacf430272 0x10cc23588731322))) (q (q (w 0x1dcc1e1814109ae 0x1ecc02984f910aa 0x20c410580a502aa 0x10c342800510ce) (w 0x5bc0a98f430aa2 0x1eca002c7e91006 0xb6e7a1815581f2 0x313418ac4ad0055)) (q (w 0x19dc3b9865505b6 0x82c4b981ef0522 0x200c0b78f431062 0x3d0216dc0050fd2) (w 0x5bc0f786770caa 0xb6c3a9820d000a 0x37c4018f430fd2 0x94c6ea40058aa2)))) (q (q (q (w 0x130a002c00510da 0x11a475042538766 0x13fc35185d485b7 0x1a244bb890d0e3a) (w 0xdcc0a9861889af 0x2b12002c00510e2 0x144461e4373836e 0x1a060c285a08cdb)) (q (w 0x94a002cd4b0009 0x64c5a9468592b2 0x1a8e1168d0e8327 0x20c44c888e51559) (w 0x3d22472c5c91e86 0x14444734ac5827a 0x239e2c485830402 0x25a67a1896905e1))) (q (q (w 0x5525a9c4951e8d 0x18620aacf4301be 0x10142d54c018056 0x13fc11684db0dde) (w 0x1a544bb88c104da 0x264443682ef02de 0x3d0c299852b0a6a 0x21bc6ea886b1006)) (q (w 0x14d64188511000a 0x8c426f86e70cfd 0x9b413884ff0116 0x163c3f085ab82de) (w 0x101233fc8c112ee 0x14a42708aab0dde 0x26740e88c76880b 0x16ac27f824109b6))))) (q (q (q (q (w 0x21ac202886d02de 0x23044bb85110b1e 0xaec7a18aad0d2a 0x155c3c9883110ea) (w 0x1dcc2358c0083a3 0xa1c4c882910be2 0x200c418853503a2 0x144378dd502a6)) (q (w 0x7460f282cb0aa2 0x29442ea85b70b55 0x219a202c8e10c62 0x1dcc219846b18e2) (w 0x3d0c4c882910be2 0x20c443a81531006 0x54c7a986188a6b 0x21bc6458a2d1baa))) (q (q (w 0x1b9e01f81b7000a 0x1e4a0e8c55103a2 0x14ac439855711ca 0x21bc2a8886d1376) (w 0x16bc2888875000a 0x101434c47e183a2 0x3d0c418899105de 0x37542c782bb1006)) (q (w 0x33d6439855110ea 0x1f863f082cb0a22 0x75c4f1836f0abd 0x14c42de899d0616) (w 0x21bc43587e10a66 0x7441328dd5000a 0xfc5168d108fc3 0x1544002886f0fc2)))) (q (q (q (w 0x1a520e8c1d104ca 0x239455685b70cfe 0x375415d88031e86 0x20c4288855110ea) (w 0x23947a3467f9e8e 0x31da3f0c51110ea 0x1a64202886d09c2 0x247407b44058b1e)) (q (w 0xbbc0da840491cb 0x19fc11b899d0c0a 0x200c7a187e10b5e 0x21bc43a8dd50576) (w 0x21cc2888551000a 0xfa202c9911062 0x1544202867f9a22 0x135c46c85aa8fc3))) (q (q (w 0x33d416e82d90c0a 0x264468887e902de 0x624295886d1062 0x1f4443488730fc2) (w 0x37542c782bb1006 0x1544002886f10ea 0x2fdc17944d78a22 0x8c437c867d0d3e)) (q (w 0x9c4136808b0b56 0x136c64f423182de 0xbbc0da8c770d2a 0x3d0c12082d9133a) (w 0xbcc20784de85b3 0x25dc486869509fe 0x21a416c82310d12 0x5bc15d8f430fa2)))))) (q (q (q (q (q (w 0x154429a8dca8463 0x136c27f86f712b2 0xa1c0b7815318e6 0x135c29989bb0462) (w 0x37542c788750a22 0x1544401800510de 0x157c1bd81e285b3 0x267418581b50ab6)) (q (w 0x78e43585bf0b7a 0x37540f182d91061 0x14c429981d10aa2 0x19fc00284d710de) (w 0x6dc16441e38aa2 0xdee516823705b3 0x7ac0d584870a91 0x136c27f86f90c6e))) (q (q (w 0x3b1a207cc0f17e6 0x1be414782890c6e 0x21a426d84ff0462 0x31dc0b782bb0fa2) (w 0x26740e781bb1062 0xdec3f4816f081e 0x163c43588031376 0x14442a888751baa)) (q (w 0x15d40d1820103a2 0x8c6002886f03c6 0x8c40f181a30809 0x8c41bd803e8463) (w 0x21bc6ea81d103c6 0x28720e8c551000a 0x10c42a89210032 0x37c3d980f90dea)))) (q (q (q (w 0xbc434a88c51e86 0x15441008f430596 0x21bc41882230ea6 0x28b411b82d9000a) (w 0x15446ea800510de 0x8c65ef886c83c7 0xb2216cc1d11baa 0x23bc16c89230356)) (q (w 0x21d440189690d2a 0x78c3f482010aa2 0x2884292437b9062 0x294434a86ed0e02) (w 0x62433988ef1532 0x6ac0e789230ce2 0x1f44434816f0592 0x1d4c100886b1e86))) (q (q (w 0x36aa202c86f1bc2 0xba44d6840f81b2 0x378420282cb03ae 0x80443788751e86) (w 0x26f2202c16f1062 0x14d4138826d0116 0x1a74017897712b2 0x25a433889ad0d2a)) (q (w 0xb2c132825d0f26 0x56c120837b0aae 0x3d0c42287d1080a 0x21d46ea858f0576) (w 0x20c41008551000a 0x1fa440182d902de 0x2944d6425d83c6 0x2c4c43340a59e86))))) (q (q (q (q (w 0x21cc1438f4d0bea 0x18c44ac893f04da 0x7bc30586730cee 0x29416f8793081e) (w 0x97411682370dc2 0x1fa441882d902de 0x200c7a1820103c6 0x21d46ea886b02a6)) (q (w 0x7442a8800510de 0xe6c5a984c2814b 0x54c7a186e30b16 0x744002886f10ea) (w 0x2ef42c541e3814a 0x8242f787530b7a 0x2ab417882871322 0x20c47a2879305be))) (q (q (w 0x375443581531e86 0x744002886f10ea 0x78e0f1869f014a 0x219c0a983d30b15) (w 0x21bc0e880a503c6 0x19540aa425d800a 0x215402581ef0cee 0x9743a982091bb2)) (q (w 0x54c0f188671062 0x7442a8800510de 0x8c4401816f014a 0x15443738dd503a2) (w 0x29653784d2800b 0x1ab20aac6cb1071 0x2ae20e8c4350872 0x2e1a0f1c6950e3a)))) (q (w 0x1b1c20e83f50b22 0x97621e84c48463 0x30da16cc5fd0ff5 0x3a14371437b80c6) (w 0xbf41f08b9c880b 0x26bc4c4808d083a 0xbf618984c50dae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14362787926),(19,75263602025642968384438417),(21,123160269013145),(22,123155906789409),(24,100616455241785),(26,127558852731046),(27,1085470326144606353),(31,1425454),(42,9187568545176607203530),(54,14497276114),(59,544756790596415182150296567953),(66,549912921612689062071761653171611609776142),(70,68623707732133345900019043124610875426),(72,14965915678),(73,1072111384775679615552410869774),(82,77379665184065855182930080),(88,8191322730068368826510),(100,53497882315201062444982294),(101,64987511270063823201181838),(104,4543794596931363035288839541391504),(113,8707655931444491026493),(116,91280651564806763794784270),(118,1982650),(120,5192853998655858842441866783408264),(122,16926990841650492131688462),(129,1085490119702847633),(132,86871888822305),(146,85771571437601),(149,123155504037921),(152,1072111387911702669827462397966),(169,17248731222),(170,108207346902780901425987648),(171,14905419600110310195234),(181,16175079631),(184,9445854489055267061929),(185,2069053386018438690991477809799202),(186,828762948562706601),(191,8928926761944420720733),(198,7302553858654636807934968194465862),(201,2271889873848535090615370587144226),(202,16624574905800796888285198),(215,1342104577746755594),(227,12987052816778924843040),(228,1103507265045233832),(229,824254950418882710),(231,1026919682966642856),(232,123314123386405015691821122),(236,62871669612204502599975048),(240,16108069005),(241,8356986654850057351667024616751129),(243,3288653839),(244,100617126535310),(250,71334814648494383852560559),(251,13825949774),(253,96768432914478),(268,1094493471136932041),(276,102264246083600),(280,15054083459546891345990),(286,108202698242195238399959087),(287,1089973376687325334),(290,8338820125312871612444),(294,1855536378965262368),(297,12987016787981905428497),(301,9187564038827596390553),(302,12986944724889504055321),(314,136351858450599),(338,12483428368),(347,133606166544550),(350,702640713217089569),(353,9187564038825448906897),(360,16643981371),(362,702630265642000443),(364,102266796138550),(365,9445746397714729607313),(368,2515266397298923014271456770277404),(371,9445854495651665453209),(373,13872514559909699452984),(382,18943588268311194510422012578941386784),(383,14794739153262386675778),(391,3579060206902842753046),(392,123709354033359),(394,122607224742041),(395,1468229559387750471),(396,9445818460807668302029),(399,73450766964290252902662348),(408,1085490119501545617),(414,927840490828922958),(415,133605092892873),(424,181424519471114),(434,1504253408134668358),(436,113643491624268673533354039),(437,15200626076826045120544),(438,8486430115490425069607),(440,121509793718447),(441,11806758476516061282336),(442,62871706699349633019265160),(445,999917326521598111),(456,72846193346994698733568198),(457,995409880751325326),(463,13245271208861257801798),(469,71334076058067522751291406),(470,11843201539279130247199),(471,127005942538393),(472,9187500967539139477657),(476,999912930488230030),(478,75264524664629065414246607),(479,999913480378753222),(483,633898146307475211744397492377),(484,1026944424327389329),(485,13208332681419566997542),(491,1080987069898670224),(492,12987016787981905813536),(493,999914580024598730),(497,1522279351851835410),(507,100949475365906288218857546),(508,53199119357155448965939336),(509,1085492868750647503),(510,9187582064222027743432),(514,13023694082454073901085),(515,9187568552323835429075),(518,102816082608273),(521,14832533653),(522,73752592536779443454320793),(525,140753797537971),(531,8191178615430451503246),(532,8191327264458147020871),(539,133606166216734),(547,127008761307311),(550,4612122915974116999197),(551,8892357587952868188320),(554,1026944424931434711),(567,1117015867454570701),(569,633900261816965557705260662936),(570,614085967522769794793001386134),(573,11843318655411913613344),(592,77379665184065851223122065),(593,75264044999740253589995677),(611,13209463093723271061574),(622,1085494518957334697),(623,23757471843),(625,16242229475),(626,4316911943906366947368),(629,122607760752670),(635,74962256293718159898493070),(636,34154552728566677006180377),(640,31435871654537908059422734),(653,2454431560583041301546289728946210),(654,454657455856223497386957955487212306161678),(655,12987052816778052313120),(656,1121528813870317752),(657,297137347494716231541116469282),(658,7302553929377092452842147573727270),(668,1080992019110232232),(669,1117020816129196200),(670,1117024664621220008),(680,14362820694),(681,9150666051479267631279),(682,133051511185438),(688,131957301805228),(690,11812552750),(691,9150404801458388541468),(696,101167352119471),(697,34156139261147556065042446),(710,9445818460806594273425),(714,93696068076206599713513494),(715,1117005969499996217),(720,113811198918822),(725,59489240640633882158943991383558881327),(730,1288072927291637791),(732,74960116241692341310070841),(733,307044495029234019142147137554),(738,8929151952371149840465),(739,136355885252788),(741,1117026313418793143),(742,3579060207452397232153),(763,77380440032895789264347289),(767,213863334035514),(774,1085491220020134095),(775,7627097172625338603273428251639856),(777,1089933789302071357),(785,1751936541212688394),(786,999913480378310798),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,1823994135250616330),(790,1842008533760098314),(791,15089887040847405711394),(792,3449143),(793,3023169),(794,1932097572630560800),(795,3547439),(796,1860030079967690783),(797,3350793),(798,13758849197),(799,36574286196933771651383344),(800,3481873),(801,2398346971400487747601),(802,3449113),(803,3547417),(804,3416349),(805,3547421),(806,101167352111254),(811,13097638680886774136866),(812,14499591230488700059682),(813,14647165183078376472610),(814,111229514242656454906224719),(815,14499591248083033849922),(816,219910647988282),(817,25942769225122153660684405521167855167062856171549),(818,1260130955539798662951000489987805245998358553),(819,133603213639863),(820,3186987),(822,13577853039091116417041),(823,3350827),(824,19647258394225192691089440),(826,3481903),(828,26599578134329822517215302),(829,2040033),(832,127007485976746),(833,9150675054829426393177),(834,15827815375333176377361),(835,299601136580997818180438376462),(838,3547447),(839,116560246309013),(840,942144),(841,436897547668414481),(843,12483272768),(847,3547457),(848,3187043),(849,11437787561850562945079),(850,307043587818360484003345612858),(851,14647165200672710262850),(852,224308694499386),(853,14942313105852063088706),(854,15052993570294320398402),(856,3187019),(858,13098692538595090726982),(860,2941263),(862,16712081630),(863,2941281),(865,3187027),(866,1982528),(868,34155733468823776454246414),(869,13208413754460270772294),(871,1094501714923724970),(873,13557440685),(874,436896997308620825),(876,1121529913046376658),(879,1121528813870252205),(880,1085492866602901649),(882,3252579),(884,931005871798895159290219675704),(887,16175087821),(888,871584748658485019619367772192),(889,1288077324264382489),(890,1288072926284996625),(893,1008893188419747873),(898,26296202859679909463449622),(899,31435871780660690543067206),(902,34155991682700714220716049),(903,1094496769671741590),(904,1085485721589465289),(906,7969745628951496261768),(907,4612122915974116933661),(908,133051376967708),(909,122408203798455938494070850),(911,1616840650576674838),(912,27112915043),(916,123708951093393),(917,128104850071694),(918,8892344075503443116185),(919,11806208973589243494429),(920,1153054010590732461),(921,14564368591),(922,194065950040078),(923,3416445),(924,34156139261156903793066016),(925,2292179711696996176202508521848911),(926,100953829121806994521063503),(931,9150422813659485626426),(947,999913480378720398),(979,9150548930945954291766),(994,29319698112935438443741216),(1001,1080977169931051089),(1011,2535600817311215543840439949131810),(1013,141302277398624),(1014,1121530463808970936),(1015,74962367014717751138255046),(1016,134156727894231),(1017,12214755382),(1019,12215115830),(1020,1008893188419584033),(1037,8265105217604838694970),(1083,7600896314764337471503),(1091,1035926881885814886),(1110,133605160050886),(1111,1639378441399271468),(1112,1639378441399312428),(1113,95665095319569),(1114,95667176218673),(1115,12322934001327489499206),(1116,125359158403281),(1117,999912930287362190),(1118,12986944727638753320992),(1119,11142342353119804121105),(1120,3383655),(1121,257522661627068779292225044518),(1122,3383583),(1123,2629919),(1124,176473763995670),(1125,26599578080260235488075790),(1126,1364715488643178534),(1127,31133455732197362028109866),(1128,4464580488031405129753),(1129,1292568831210160160),(1130,1288082821822521366),(1131,8191286726563405881489),(1133,12987052816778589241376),(1134,2941215),(1135,19647110820264355939139598),(1136,3449209),(1137,1121530462734844057),(1138,238046415151126),(1139,5192893616968060929620113137008672),(1140,10588894999310626013198),(1141,133606233923782),(1142,1026940026482163865),(1143,3383599),(1144,3088671),(1145,36574286124867380446691360),(1146,36574286124865180886564896),(1147,12986944725439260139551),(1148,13872496542763753201752),(1149,111225344855148633803726895),(1150,102266662387880),(1151,36573843362462369485094944),(1152,1896081971361808440),(1153,96718234826095207838384153),(1154,36573843430029008950460454),(1155,1117026313418776754),(1156,77380440028378443594170535),(1157,1950106471098482719),(1158,3481959),(1159,14765670607),(1160,74962256293719262832951494),(1161,1094496770007425226),(1162,68916963049800271264268430),(1163,3023183),(1164,1026937277300465809),(1165,1855536378696826912),(1166,3547423),(1167,238046415151118),(1168,102816082608270),(1169,11142297321521979711530),(1170,101167352111257),(1171,71635164107590728847581198),(1172,11806425149669892284448),(1173,14206428078128464511811598),(1174,1589818500908843039),(1175,770202401591640094),(1176,12987016787981636935697),(1177,8412715214940023603353),(1178,123155906691105),(1179,127558852591791),(1180,9482639877615610110094),(1181,1013406134097330321),(1182,9482639851224109817998),(1183,11437526296992653131814),(1184,11806479192865622130736),(1185,936862535503962271),(1186,309519164374091654748703113254),(1187,34156139369264188121284678),(1188,1771099123350495289358),(1189,2951834876848168493070),(1190,10551974489564368805902),(1191,102266998014131),(1192,111610899841052),(1193,1121523315976298665),(1194,9187564043226314105007),(1195,19647258394216945615552526),(1196,3514721),(1197,1982523),(1198,1445708812874547232),(1199,3481935),(1200,534854176828936409132123234440),(1201,3514703),(1202,255041945181199821217651351566),(1203,1292586425543950368),(1205,29319845686888028321480733),(1206,124258371453102),(1207,1026944424931369167),(1208,1040449725382910154),(1209,34154552733070276633559054),(1210,1026944424327389391),(1211,3383607),(1212,36574286084320138514333728),(1213,1008923972597653593),(1214,19647073926779507122053142),(1215,2810167),(1216,195611453197918226425913270294),(1217,3449175),(1218,2810143),(1219,1292581477405999126),(1220,3383639),(1221,3088727),(1222,10588822942266880737311),(1223,1292563332980850710),(1225,1040432131183337622),(1226,9150593984536427307062),(1227,2892119),(1228,16309330098),(1229,1117015865104793657),(1230,963869287847886934),(1231,14315123807345938333762),(1232,98967590600828),(1233,17181712543),(1234,73148277232428469015027745),(1235,102816149790886),(1236,129755929600175),(1237,133606502359210),(1238,19647258394225192422604814),(1239,3383631),(1240,29319698112943136232964110),(1241,8855121755855695503393),(1242,133606166642866),(1243,1121524408642306150),(1244,2744607),(1247,1121520017039089872),(1248,1044962120432017583),(1249,1040432130981970062),(1250,100617327722526),(1251,85766269542459),(1252,1157548806339616832),(1253,127558852665527),(1254,13208413754460270542886),(1255,9187573042727913881753),(1256,14508844000472858901004302),(1257,8892375592454766067885),(1258,77380403125894095123644584),(1259,140754200338616),(1260,1153054010322264240),(1261,3481969),(1262,1914091971019407408),(1263,999917328870719511),(1264,72846304000435343800713352),(1265,13557538989),(1266,83569393541151),(1267,1080987070167130256),(1268,1121529913381609641),(1269,11806208971939372072977),(1270,564567761230167837053526679702),(1271,1026938926702100680),(1272,103366643761203),(1273,999917328669425806),(1274,188022327369750),(1275,2398346976348357255190),(1276,711652310518341665),(1277,12550758446),(1278,247607957051759260403119570954),(1279,1693488165703065656),(1280,13872496542762679066649),(1281,1116979576859156510),(1282,6789163015433742418073),(1283,68177841561655),(1284,19647258394225192691040270),(1285,1441255788969918496),(1286,136351656902713),(1287,1080988169074720955),(1288,9150666051479267909830),(1289,13872496542762075086873),(1290,13208332681418425950255),(1291,113810192195737),(1292,31435871654542306642878486),(1293,1008875042450677789),(1294,13893157006),(1295,299601136617913825975664427040),(1297,927784408285929501),(1298,927803650880184337),(1299,1508768004556062768),(1300,109413219557518),(1301,711635265403674654),(1303,279794095952431733781381193750),(1304,1121523314097250473),(1305,16926990841650492131713038),(1306,36572035410388216220688398),(1307,103915594293390),(1308,102816082632846),(1309,1094496770007408842),(1310,62870599741574576577020040),(1311,11437765008663691845682),(1312,118211594543254),(1313,11437373169657520209951),(1314,132505044361386),(1315,1693481561116835896),(1316,1080959577744744497),(1317,131951059410991),(1318,12282306713),(1319,711652309847171095),(1320,3449191),(1321,1080992019110232231),(1322,8191322758107996020886),(1323,122060220809383),(1324,68916963067816319242567830),(1325,279803768576604364068803043350),(1326,36574286156395326617550880),(1327,1080963428250878096),(1328,29319661219450040407744537),(1329,1026944424662982860),(1330,133605831123122),(1331,1121521666642092236),(1332,136351858401432),(1333,999912930287337631),(1334,1121529364297220297),(1335,125359426871496),(1336,13872496542762007986201),(1337,72542006312015054851145870),(1338,240186664156269352916145717279),(1339,2914918868503589281806),(1340,37783396393906147640672288),(1341,19647221536770239666315286),(1342,8855473044873370263623),(1343,134702725243050),(1344,1042418959786412277015595376678),(1345,1094477526070509718),(1346,1153058410180575337),(1347,125359158263965),(1348,8486186851289478258712),(1349,12987016787981636993041),(1350,279807093454708262015361998880),(1351,1094496769738989718),(1352,13960339654),(1353,75264524628593670587252920),(1354,810742502202146832),(1355,12986944727638752886809),(1356,123617277192009961460531234),(1357,999917328870744214),(1358,13577366650333038239821),(1359,3247018815222586794006),(1360,122602056581167),(1361,97020909219052508233990176),(1362,1288077324331507737),(1363,1094498968359362743),(1364,127007620407462),(1365,134156727935186),(1366,11806479192865420607517),(1367,1121528813870252208),(1368,1292595222710714416),(1369,1544788004408262688),(1370,29319698144468883111936022),(1371,1026944424662892697),(1373,1292586425275514912),(1374,3579064711049474465806),(1375,1523776),(1376,113647550457459571793002552),(1377,1040449725517127830),(1378,77380144812924220183126169),(1379,1099011914909311159),(1380,126457394577523),(1381,1117024664621220025),(1382,29319698112943136233275424),(1383,9445854489054595588249),(1384,1292563883072307222),(1385,1121530463808970968),(1386,1589818499365330969),(1387,26599578134303431016497166),(1388,3579064711049474465814),(1389,9445746397715199402129),(1390,13577312604388730871887),(1391,9445746397714998075537),(1392,3247018808625517027350),(1393,3247018808627060539423),(1394,7674633752569162375308),(1395,122060556353741),(1396,122408351372412926619615298),(1397,3579082725447983947798),(1398,1040453574210543766),(1399,122059751022797),(1400,34156139369260888311283782),(1401,2097359),(1402,15571149026),(1403,133606166577325),(1404,1026942225639629000),(1405,1094498966815826037),(1406,299615645461891771489036132384),(1407,5192893616968060929604719974219808),(1408,3514711),(1409,194065950040086),(1410,1116976278793887833),(1411,122060287959250),(1412,122059751022794),(1413,118211594543306),(1414,101167352135719),(1415,16443416783),(1416,4169319985712998899729),(1418,3247018815222586794009),(1419,101167352135847),(1420,1116978477548707933),(1421,131956563747018),(1422,136904701657257),(1423,972886933268275348),(1424,1288077325875019807),(1425,824256049930616982),(1426,1040455771153162409),(1427,1121529913046130869),(1428,119989577382464785461379138),(1429,16174915754),(1430,1026944424327373000),(1431,15101214925),(1432,29319845722928921377816598),(1433,127007553347743),(1434,96768164479022),(1435,136901480038553),(1436,1121529911972389045),(1437,1117026313419038930),(1438,9482639882013656686742),(1439,127008090284191),(1440,8228184700714440687728),(1441,2097367),(1442,1040453574143393975),(1443,2951834874649145237521),(1444,1080949679992873053),(1445,963853891463290969),(1446,1094506666350182602),(1447,131956563607754),(1448,2434166482744992868098160277864488),(1450,999917325514956945),(1451,1116992773347090489),(1452,1067478470241165512),(1453,1008893188151312417),(1454,127243907144476693860114454),(1455,5213111645829512002355944363393038),(1456,5821685454393598548673618205999129),(1457,999887088877944855),(1458,10604142622),(1459,1153045214430691488),(1460,8486186877131357364311),(1461,122060555313227),(1462,131956563632332),(1463,136905372786914),(1464,34155991687204313848217632),(1465,999917328870326415),(1466,132506319446221),(1467,96722920708922994317451296),(1468,1589819052812550214),(1469,931039717331005828323848421448),(1470,1035945567341568064),(1471,11806461196059701379097),(1472,9150679562278284198098),(1473,133606502359242),(1474,1012735900393213761054998544402),(1475,103375628089503363965288518),(1476,299610809352780439751368302624),(1477,123616834470152191827386402),(1478,133606233923785),(1479,12323911273100780077126),(1480,1157558709326930095),(1481,16309223639),(1482,101167352111263),(1483,127008761258150),(1484,72846303851798961763590289),(1485,10551929453568162258958),(1487,11806479221453327106080),(1488,133606166577322),(1489,127008761258167),(1490,136355885252797),(1491,15054047413157149401158),(1492,999917878962102455),(1493,133056008208589),(1494,12618036865563303231567),(1495,34155991763780352463994912),(1496,6774572421017909044438524787998786),(1497,1974497),(1498,55497297295262840561903855236347904066),(1499,1089998115900416159),(1500,16241639454),(1501,34155991763778151360233489),(1502,1085492868750647441),(1503,1121521666105204940),(1504,1017926229285093550),(1505,1040453574210543799),(1506,1089995918286594247),(1507,1121521666105114777),(1508,75264561580636860640370904),(1509,122059683872849),(1510,8929224051753341321418),(1511,1094477526070509711),(1512,8929070911221921120426),(1513,4192710258614144095408718211193115768867061794),(1514,4564002723181297032928555589623839),(1515,9445854495651665469621),(1516,9445854489604351516841),(1517,1099011913835569323),(1518,1153054011328692305),(1519,16309354727),(1520,11806479192864883736605),(1521,11843318655411645177888),(1522,1288059732078338073),(1523,130307027779789),(1524,34155733468823773904101398),(1525,1932097572362125344),(1526,122059751022734),(1527,102266796220470),(1528,4464548965583463874585),(1529,1121529911972421813),(1530,11806479223652350337056),(1531,117269494144196338226946082),(1532,1026944424931295389),(1533,122105197422654854925770786),(1534,9150593986187239162008),(1535,127005405601937),(1536,140752522166425),(1537,133606166700245),(1538,8892357563210836279438),(1539,109413152407694),(1540,1044962122311000233),(1541,255042247670909137507758366745),(1542,1094501718346637516),(1544,1040428282691272873),(1545,1855536378965327904),(1546,3209985700644520198175),(1547,67707852753721205614714937),(1548,8929151952371149709393),(1549,118211460325521),(1550,16644522104),(1551,8892330556458291241158),(1552,16242311280),(1553,1657454962584191024),(1554,999917878962077863),(1555,571996609764109550677930729494),(1556,9445849990953465929901),(1557,8265082710607321956496),(1558,1094498968359354550),(1559,1896081971361939512),(1560,133605831139506),(1561,1094498968694898870),(1562,1040432681274695830),(1564,968391031765991599),(1565,15168299178),(1566,13577312602188029632529),(1567,11031603344631304355874),(1568,1040453573673607313),(1569,616567892894588971334980010152),(1570,15503999119),(1571,127008760971415),(1572,101167352037535),(1573,8486511180284925698087),(1574,122056462246033),(1575,118209782366383),(1576,16107651184),(1577,13825065019),(1578,510087517066008461280727744544),(1579,524347),(1580,279803768576604378913216659487),(1581,927828394320977935),(1582,12322888959833724805134),(1583,13577312602188029493265),(1584,13825368142),(1585,16242032718),(1586,12617969311018801094687),(1587,279805581116675472230868787222),(1588,15101190349),(1589,12323339334091253866510),(1590,123315045737123898500644930),(1591,15033909344),(1592,12987070831177165439005),(1593,140753864909026),(1594,160949132097932079029763121166),(1596,26296202859679909463449614),(1597,12322934001327489499150),(1598,1080977165501472815),(1599,108202661326189092844003375),(1600,1117015867252736089),(1601,927828388952268815),(1602,1089970077414260850),(1603,460569009612024922585177374778),(1604,999895335282401433),(1605,11812593834),(1606,102816149790893),(1607,7896134288640320413774),(1608,810742502202261534),(1609,98967590600768),(1610,100617260753049),(1611,133606233923750),(1612,102816753819818),(1613,101716571013289),(1614,100949106403997718168330257),(1616,96218878623886),(1617,1080977166776803345),(1618,1013397337601654926),(1619,9150287705671201398812),(1620,1008892086759727135),(1621,1860030081779941390),(1622,7600878270131204579382),(1623,53199082463666751791022216),(1624,124258371461295),(1625,15504023778),(1626,29319845718421472788291606),(1627,1098993769745629248),(1628,102816753770665),(1629,127005405601934),(1630,127008761053359),(1631,96768768680081),(1632,11812593815),(1633,8929233021562488823895),(1634,34155991687204313848209440),(1635,8892141388779454971934),(1636,13577312604388730609711),(1637,132506319184045),(1638,1013431425616298014),(1639,13577348635934797389872),(1640,111225640025577860217970735),(1641,127004197142558),(1642,1121528813869990061),(1643,133053390503966),(1644,9445854494551885324433),(1645,9482747978299311702166),(1646,133606166700233),(1647,96768768655375),(1648,12483543070),(1649,134702725243055),(1650,1040450275608486038),(1651,633894217187867485109344632992),(1652,1117026313418735794),(1653,7600878300365559554063),(1654,12987016787981637378080),(1655,122060220809359),(1656,927820696397815889),(1657,7600761199081552486428),(1659,16644980856),(1660,140753663467696),(1661,1035941172315086919),(1662,702614872478982169),(1663,9150666051479267508390),(1664,1044962119425318983),(1665,1117019159747502185),(1666,2097311),(1667,1062973769357050028),(1668,8265069165717538734161),(1669,131956563345578),(1670,1116991675178483832),(1672,12550799535),(1673,96768768712870),(1674,15906078861),(1675,9445818460808070693035),(1676,17181712599),(1677,9150679559526753444023),(1678,8412728729038313152669),(1679,124806650757288),(1680,8412557571359201657000),(1681,13872496542763753201720),(1682,1085463728873414798),(1683,633900564749405747211666915480),(1684,1094478076094898346),(1685,109413756493990),(1686,8412557571909225906343),(1687,102815746203699),(1688,12618036865013211848726),(1689,12349530255),(1690,1153058407831904440),(1691,100617059385495),(1692,124257364730029),(1693,141302412222634),(1694,1040432681274720431),(1695,15503999081),(1696,6715299469142836846608),(1697,13208413754460270772262),(1698,810742502202245148),(1699,8486430102296889712670),(1700,1704143),(1701,14362239062),(1702,127004197232670),(1703,8375664084311025746090),(1704,1121521114201645228),(1705,13577844094016550699056),(1706,810742502202212376),(1707,16241524752),(1708,8855401009271242760281),(1709,8929151952371149299727),(1710,963870386016215063),(1711,7896044219949998620695),(1712,69518842685763405895426071),(1713,1008919575892967457),(1714,74961665921321318558793817),(1715,2744631),(1716,4665464295148024026030813487562774),(1717,9150620988537844391975),(1718,133606300901577),(1719,279803768724178316658479456278),(1720,11806208974138395328529),(1721,8855139796093801996316),(1722,12322780866295170981919),(1723,100949106358957323512569887),(1724,11437373169657520111647),(1725,9482720952853525373111),(1726,292766964819157017),(1727,1094478076094898349),(1728,1445703312832987167),(1729,309511306356250648309422874653),(1730,9445818460806795567249),(1731,8412557571909225906326),(1732,122601989398551),(1733,11806425149670160719904),(1734,16443170997),(1735,8265069139324829949967),(1736,23878056036510077672480790),(1737,16242180192),(1738,9150593984536695742522),(1739,2398328957001978265617),(1740,9445818454760085913776),(1741,8929237504268106473497),(1742,140754200338648),(1743,8486213926217247629345),(1744,1099011913835569335),(1745,13960339598),(1746,96768768680078),(1747,1288055334098952209),(1748,10588723865274101784601),(1750,9445854494551616856209),(1751,77380439978845446105137305),(1753,14966726829),(1754,15168258091),(1755,96218878451854),(1756,77379665184065855450980497),(1757,1121528814205984849),(1758,136905507086567),(1759,100949106403997718168084494),(1760,7896044216647773003834),(1761,117570471175457090184601610),(1763,7895909108658951888924),(1764,842269349196734606),(1765,117660294234140),(1766,633900564159114441001941958816),(1767,127005942538399),(1768,999899733328912529),(1770,16242098262),(1771,963870386419859479),(1773,14508844018487257410486286),(1774,1094475876803190934),(1775,55500299371676765250809424672625123375),(1777,1040432681274704047),(1778,1612380482799722566),(1779,9445818460256570040465),(1780,103916131229862),(1781,633900564159114441002747265184),(1782,1067478468093370536),(1783,11142189240628413808657),(1784,8560262142083443261511),(1785,11806461178467179749408),(1786,1035941176475836487),(1787,13892698183),(1788,102264246001680),(1789,15680196381248863199246),(1790,8357145076113027251948350610014240),(1791,15200554014284338954257),(1792,102816149790862),(1793,15033327712),(1794,6899906540715941797916),(1795,113811735707807),(1796,770036487831918451533405421600),(1797,132506319282349),(1798,711654511353274393),(1799,1860034478551072799),(1800,176473763995662),(1801,2398328957551801262094),(1802,10201489432),(1803,100949475365900790123339790),(1804,1080949679992610877),(1805,20771641845888319565664811697817518111),(1806,1094477526070108243),(1807,112713499254954),(1808,188030850195478),(1809,16241590296),(1810,37782510891613025818877974),(1811,16107069552),(1812,16643981427),(1813,9150593952648576835612),(1814,927827290380312637),(1815,4908897788625338715049085285097551),(1816,96768768712846),(1817,10551893420373096783894),(1818,86441406191725022686732313),(1819,824254950418817166),(1820,824254950418858126),(1821,98967590600819),(1822,15369650290),(1823,1734183115005916078094),(1824,1094500068877910231),(1825,9150404794861318774800),(1826,279803768724178326555694850080),(1827,136355683713144),(1828,927843788423290895),(1829,71633024244758429632692294),(1830,68915671633582329186009230),(1831,123314123386407213708361757),(1832,1585388571379499040),(1833,2398346971950310744078),(1834,23878683284360877517832223),(1835,100949475365906288218857486),(1836,299615645461891771488432029721),(1837,86871619936289),(1838,837753100084658209),(1839,136355549806814),(1840,136355549790305),(1841,16241868864),(1842,124258706997422),(1843,113262180851790),(1844,8929187968523784953945),(1845,1085468127255675049),(1846,1035945575864393792),(1847,85768417288256),(1848,122059347435603),(1849,886434587192676242981432901662),(1850,136351925117048),(1851,6973693518111768363158),(1852,7600743148397011410975),(1853,888878731603387024313852297264),(1854,8412728726839155613899),(1855,34155991687204313848086545),(1856,702645114417717281),(1857,122060287959183),(1859,15680241426590918516753),(1860,1153058409173926040),(1861,77379554490089514531545241),(1862,1876170),(1863,65289816399338940839149704),(1864,124258841370826),(1865,702640711069343775),(1866,648586521364127759),(1867,6309002671831451426830),(1868,633900564638653202632832958494),(1869,3579082724898228133905),(1870,279803768724178321057532600345),(1871,111225640025575109828288529),(1873,927828394321231905),(1874,8412715214940023627929),(1875,9445818463007429861581),(1876,1085463728604979342),(1877,2066283055127843823638),(1878,8855364983771751915550),(1879,960678044181140015910979174434),(1880,11806425149670160793647),(1881,85770228736031),(1882,8855256894083166642233),(1883,8486322008206566809616),(1884,1040453574210543769),(1885,12359755408787904864270),(1886,86441110935733452277014553),(1887,1049434931854647462),(1888,11745443889),(1889,1288072928499589137),(1890,8855473083357954695207),(1892,279798327561762279809043578897),(1893,96718677764131256539545629),(1894,195611453197918226425913270297),(1895,711654512695713825),(1896,255039526444008785631066185753),(1897,9445854494553496223913),(1898,10588940040805330313248),(1899,824257149844930711),(1900,13356171447),(1901,648586521364258831),(1902,217903743965704388027491803161),(1903,1153054009718292653),(1904,1292580927314640918),(1905,1044953874766045327),(1906,10551893412126692392977),(1907,50474424068028620913950734),(1908,12359674331350228451345),(1909,123314123386405014953541657),(1910,1040432681274703918),(1911,96218878623889),(1912,633898146196781235952697082016),(1913,1089933788496273439),(1914,10588940058398791647246),(1915,1288047087694585875),(1916,114912724074666),(1917,1089996469250498713),(1918,16241279004),(1919,133055806062625),(1920,133051443986462),(1921,102815679758382),(1922,131956563747027),(1923,12987052816778924392473),(1924,14564319433),(1925,1089993717652512882),(1926,133053457252380),(1927,102816619552910),(1928,136901480013977),(1929,684582329947250705),(1930,15680277460337350688838),(1931,1589819052812451862),(1932,123160268111919),(1933,824258249557745814),(1934,3210102802479893889038),(1935,75264524628597518407901337),(1936,7674741847755775393932),(1937,1360182748199043086),(1938,1121521663957368985),(1939,1080963428250910864),(1940,86441406191734919298015257),(1941,102815478431790),(1942,95659592130575),(1943,132503701938349),(1944,2398324453952576544793),(1945,12618117929806504124441),(1946,9150666051479267565734),(1947,1288077326546100249),(1948,1950106471769563161),(1949,7600761162795520892959),(1950,111063225196653),(1951,72846377854976078946623658),(1953,14362001441),(1957,9445746397715736297629),(1959,67708074123674889355853998),(1960,1860030078961049617),(1962,1094498969231777973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563793 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6440e2824f13f9 0x31c1798ef7018a 0x7161e68a6e8323 0xbbc10782131d5d) (w 0xd0457c420f85e2 0x1a52109c395072e 0x7e410082f31ea2 0x45c033885f050e)) (q (w 0x1643ad80630f7a 0x193411981811c9a 0xa140db883b1116 0x644177424f8302) (w 0x2484007824e8323 0x60413f824f04f2 0x93e0db824f1dae 0x11fc1a98ab709a1))) (q (q (w 0xa4c40a42798956 0xf0c13c43539052 0xf0c2558b0884f3 0x4343d0427984f2) (w 0x27944194397907e 0xf8650d8794879b 0x3042207c20b03d5 0xfc41f1447f8442)) (q (w 0xef21f1c4210846 0x18cc47d43bd8ab2 0xc3477080f689af 0x14d6244839907ba) (w 0x14c4a482bf1ca5 0x11c1d98572857f 0x157e0278dc28aaf 0xafa2b9c0ab15d5)))) (q (q (q (w 0xdbc1ba46338416 0x135e26b8d8a86eb 0x205232ac02501a5 0x7fc01f46778236) (w 0x19fe1ac88ba8cfb 0xf62363c3011d49 0x31d2373c0530e6a 0x11c4a447538522)) (q (w 0x1f861a78f3c8fa3 0x14c48f86c10a39 0x231c1b9451d9dfe 0x200e1498a1e8fd3) (w 0x21a614881131465 0x3e2435ce970591 0x82c43582cb1daa 0x23662898a1890d7))) (q (q (w 0xaa03bc07900ed 0xa4413840798956 0xbcc31c869492d3 0x8cc14046398416) (w 0x82c59a4991854e 0x3b845cd49bb8402 0x186c2fb49bd8156 0x27f662e88648bef)) (q (w 0x3662469c8d30de9 0x8740b24a1b9172 0x8cc73581f9143f 0x34cc13d89209443) (w 0x45476e4a2d84ee 0x1fd46618a338626 0x1efc43f877d10e2 0x44c1e64ab99136))))) (q (q (q (q (w 0xf3672d87750f6a 0x21d43c08cfb1db9 0xe0c44187c31696 0x2ae401f85f91627) (w 0x2cc25383cd145a 0x2ae611c80bf0172 0x2ae411c84b118c5 0x1f7433287809573)) (q (w 0x2182332c865112a 0x375433285f91c5e 0x2a841348c21138a 0x149c01f84b11b26) (w 0xf3455c84f50a1a 0x9ec11c8a2d094e 0x5c05f80b30172 0x296c63146658c32))) (q (q (w 0x308450e8e23087a 0x186c0a98e5b138a 0x34cc04c82390cca 0x5c05f80b304ee) (w 0x8e46c94aa18172 0x34cc13d8f2b1542 0x4fc6f5427784ee 0x9ee30e8bf915be)) (q (w 0x19921b7c36f1df1 0x190a13bc2770c3a 0x227c3cd875905be 0x356443e46439072) (w 0x20ec70c82f08ccb 0x229410588409543 0x38cc4dc8d749573 0x1f4c684887c9373)))) (q (q (q (w 0x2b7e0db85468fa7 0x3c6a5a9c4770b49 0x3e43e14b9d846a 0x303e2fd889e97f3) (w 0x86c01f4c219046 0x318e1d4838c986f 0x108219cc3390a45 0x31de21e8c758146)) (q (w 0x1d9e4ba87671659 0x186213bc2770505 0xb946bf4b2d8c3e 0x113468f82e58f22) (w 0x29343338287054e 0x10ec432882f0b96 0x218c596885710aa 0x1e4264fc6190c36))) (q (q (w 0x343e2268cf581ba 0x10ec64f87710546 0x20bc596885710aa 0x186430d886310ca) (w 0xa141f58a56993f 0x327e64f8239017e 0x35c26acc7eb10f5 0x3c50e4d718d3e)) (q (w 0x6400b8a829b27 0x36ae0088a1c9b33 0x36646d58d931505 0x2f3a64fcc9f1b27) (w 0x231479b4bcf8022 0x248401f89290d2a 0x1dc442a87b10226 0x2a0c05980bf0172)))))) (q (q (q (q (q (w 0x217c5e78667050e 0x23342074dab905e 0x326413081ab158e 0xb2c26d88c2919b) (w 0x233419e8d7f1af6 0x217414388630a26 0xb92461c82f0416 0x30944328c8f089a)) (q (w 0x17a41578857067a 0x3664461861d0552 0x20bc42f8667050e 0x60401f817b02ce) (w 0x327c6c98dab030e 0x230e73c87b085cb 0x1952172c2e50c31 0x322a466c2af178e))) (q (q (w 0x10ec47c42c5858a 0x323e1d28aea984b 0x162a64fc05310d5 0x14c48f4d938446) (w 0x9de13b827e9b57 0x9f26d8c5330b15 0x3716059817b0556 0x5ee0bd82ad04ed)) (q (w 0x1c4a6e9c181007d 0x2ac437a4dd59b56 0x24641c94ab1842e 0x37b21c9c31d00b6) (w 0x14c71f4dd989e2 0x1eb4085874c9bc3 0x1f0a6f5cecf0f1a 0x12bc4894ded81be)))) (q (q (q (w 0x2c625b80b09227 0x3bfa717c61b1da5 0x89c5cc49a5934a 0x2e6630d8cd8844f) (w 0x2b1266cc15d1e3d 0x50413c4ac58c3e 0x1d4e089875284f3 0x3a6a50dccf91435)) (q (w 0x186c74c4cf98232 0x339e2548ce69c7f 0x2ac20c9c4e70325 0xc0c1c94ab18752) (w 0x39062548e408727 0x155a373c11b0dcd 0x12c429a4557841a 0x17c25c83948a6b))) (q (q (w 0xc14363405f8786 0x396e08b8ec88d8f 0x2ac2466c0b31199 0xc141c94ab1822e) (w 0x1d9e25587668727 0x394a73cc4591725 0x2e4a742c0470412 0x19c29a4e9788be)) (q (w 0x3a6630e86188a6b 0x139620f84e50bad 0x26f274dc053007d 0x3692750c3130092) (w 0x2242dd4da580ce 0x31413782470802 0x110405182991426 0x1c74368868d0c8e))))) (q (q (q (q (w 0x10ec47940899312 0x10060758096848f 0x3b9a2ddcef501f5 0x1ea2752c0530402) (w 0x80c0c94a2b9456 0x34c2763c29d1d5f 0x79c6bc4d318156 0x337e1008cde9d93)) (q (w 0x1f42769c14701a9 0x3ac06947d18412 0x306e48c8c1a81d7 0x2d6645d8b590729) (w 0x10c0298e31007d 0x1eec6a389cc9c63 0x3b563d987c10f7a 0x26e274ace950f85))) (q (q (w 0x37d427e4ed78626 0x10f45664edd9182 0x397672e881c9dc3 0x3b9e3da8f070f81) (w 0x3bd63b582a31051 0x322a77bcdc9007d 0x6645914ef98366 0x2c8e0298ef68333)) (q (w 0x1fea77bca2b0f81 0xa4c451435386a6 0x1f02783c80d1076 0x342278dc7bb1a46) (w 0x1d0a684c38b18f6 0x3c7e3d687bd042e 0x1a1279ec21f197d 0xbc439c869d0c0e)))) (q (q (q (w 0x282c1644685842e 0x363c3da4a0b8d2a 0x1ef4029885e9b1f 0x1e2c16f882a9e83) (w 0x88450f49c7938e 0x136630b84d8943f 0xd644ba896f1475 0x37642a64a3b9522)) (q (w 0x37c55f4dd98a8a 0x3d1e15389249e8b 0x217a514c0691451 0x2ac3dd4a7d94fa) (w 0x49c40a4f499016 0x32d60518cb49e9b 0x31fc5f7cbef1025 0xf446c288fc9ea7))) (q (q (w 0x14c4181861b1732 0x102c18c84a49b0b 0xc665378a871172 0x186c0b185bf0bda) (w 0x58457c86d29eaf 0x17bc50d819f11fa 0x286e0768f570c36 0x186c50d84f30631)) (q (w 0x12941be8ea69437 0x17b45378a870b7a 0x186c0768a1b1b3a 0xc2c39888fc9437) (w 0x186c07685bd0b7e 0x1cc650d853309de 0x1c1e6108df50e0d 0x26ce26089b3097d))))))) (q (q (q (q (q (q (w 0x1d5250dc3eb14b1 0x4943ca88330246 0x2be678285a4824b 0x4ec3c085fb1b81) (w 0x130c54b84c10fa6 0x1daa753c551020e 0x35a782c7810bf6 0x26cc41740ef81de)) (q (w 0x3c1454b812d087a 0x3b7436b8ea701de 0x1fac2528af909b6 0x1af424585f10c3a) (w 0xd2428883030602 0xd1c5488c210696 0x3b46b685510686 0x36c67040ef8a5a))) (q (q (w 0x262421080a10fd7 0x176c30c4af98dae 0x1cd426140ef81de 0x3a9e48e80fc9adb) (w 0x3d5e44a85fb103d 0x136c27084fd1841 0x39740968c569eb3 0xe944174e5d9e0a)) (q (w 0x116c4564f5b9076 0xc344758df50aa2 0x46c3f54f5d81da 0x26bc36b84c31ebf) (w 0x21047b0c3a5071a 0x20527b1cc6f114a 0x3d8c2fd88251ec2 0x18242b64f6198de)))) (q (q (q (w 0x136c28181e705e2 0x276c45b834f1636 0x1b7434f89af1182 0x3d7c1ec86e30dae) (w 0x20ac4128815074a 0x9ac07b4f638916 0x79c06d82f319c2 0xd3c58d84db0a06)) (q (w 0x24744d788c1116e 0xf6437186d70d3e 0x17ec45288411ebe 0x30827b2c48b1ec6) (w 0x12947b08f65171a 0x3b42fa861d18de 0xc0c18086bd0916 0x2e360fb80ef1eba))) (q (q (w 0x154465a83a518a1 0x119c22d8f0518de 0x1af42458b8d08da 0x2e360fb80ef1eba) (w 0x26cc7828af90aa1 0x26ce219846d08b6 0x136c2cf8b0d0a05 0x230445b834f1636)) (q (w 0x3d7c26186d7135e 0x17ec4528841074a 0x1af424580ed1ec6 0x30842708ba295f3) (w 0x26cc2f98f6115f2 0x122c0768c6f094a 0x3d7418183010d7a 0x2e345f781f701de))))) (q (q (q (q (w 0x299c30e85f49367 0x19545278aea95f3 0x3c1cd8bef126a 0x33845848d330726) (w 0x15442df841301b6 0x3c2410c88bb0be6 0x31bc25289b306b2 0xc0c18280ef15f2)) (q (w 0x3be24580ed0602 0x56c11d8c4901c1 0x17cc2d4853914a6 0x138418583e90822) (w 0xd6458d84ed150e 0x8ec1bb8aee8477 0x8ec45c8b088477 0x3b41ac8b1b09da))) (q (q (w 0x12fa11dc0ef0d7a 0x2ae44b5430596f2 0x92c31343779082 0x13c07380870c46) (w 0x3d5c6708bf901ee 0x17ec3d187dd10a6 0xa445ca8bee810f 0x21c073cc4d1e0a)) (q (w 0x1a7c48e864b05de 0x85410886e30ec2 0x25ac01f83d9042e 0x21041bb8127138e) (w 0x17ec44b8a870f46 0x31441d280ef0916 0x8ec0fb8c6f0d7a 0xfc073874a810f)))) (q (q (q (w 0x314440a8ecb0d0a 0x1a7c3c583a51056 0x39e62883d90dc6 0x39c125caad1029) (w 0x1b8c34f878b1056 0x2052073cc5107b2 0x39e0738377938e 0x189c575855f01f1)) (q (w 0x15c45f743938512 0x854108803f0726 0xbc437382ef0402 0x39c6708815138e) (w 0xf64371869f123a 0x31bc62883a51eae 0x3d3440b87c903ee 0x21c4108a870f16))) (q (q (w 0x1af42458c6f0476 0xe6c6a4408781de 0xf64261886501cf 0x271c177869d12b2) (w 0x31442458841024e 0x31bc54387a30d7a 0x225c5378087050e 0x3d7c42042118bf6)) (q (w 0xabc782423b98de 0x370c3158bef0136 0x1fac07c8aeb009e 0xb3c10a81570c4e) (w 0x3d5c17782f3059a 0xa1c2fd87dd10a6 0x1b8c48e869f074a 0x314411d884107b2)))))) (q (q (q (q (q (w 0x122c2528c6f0bf6 0x3bc18183010d7a 0x26e33d81f70422 0xc346fa88ad0aa1) (w 0x26c30e8af2842b 0x85c0308760859b 0x210449482f3007e 0x10c14385fb1c22)) (q (w 0xb34252823b0fd6 0x3bc04d83591176 0x17ec10883010606 0x92a04dc6bd18a2) (w 0xf64077c6e30d3e 0x194108c82b03ee 0x3bc261423b98a2 0x20ac2458da30736))) (q (q (w 0x21c1438c6f0136 0x36c3c5823b0422 0x26c35e8c510916 0x846043828718de) (w 0x8447a680db0f15 0x323a108cc6f0136 0x86452c81f70132 0x122c076845b07d6)) (q (w 0x338433b86bd18a2 0x2a1c24f8c6f0422 0x2a5a10cc09b1042 0x3c1410c855115aa) (w 0x8446378ce10cee 0x368a11dc09b0916 0xf6426188190736 0x15440558b03059b)))) (q (q (q (w 0x338433b80430432 0x1af4628821118de 0xabc5f7809b0916 0x286a10cc0870476) (w 0x2e6c07d85510132 0x2064030874a859f 0xf6412982cd007e 0x231434a86d71252)) (q (w 0xabc5f78219059e 0x3b424f88150476 0x208435e8c510916 0x8446708677050e) (w 0x86604d8c6f010e 0xa1c41586950495 0x21c1088ce10cee 0x26c10c878b18de))) (q (q (w 0x338433b80f88477 0x231404d8c6f0422 0x3bc166423b8476 0x8643c5823b0086) (w 0xa1c1088ce10cee 0x31442458c6f010e 0x3a6404d882b0d7a 0x36142df85ec810f)) (q (w 0x35b204dc0ed0a62 0x85440a8f630236 0x20945a683a51842 0x1d2c23c86170136) (w 0xc0418184a519f2 0x12cc67084a718de 0x3b404384b103ee 0x3c5c54b40ef8916))))) (q (q (q (q (w 0x357c6fa81150423 0x10cc2368cdd1e0a 0x12bc2a8848b01de 0x12cc67084b101da) (w 0x3be04384a718de 0x264055828317dd 0x3c94281842102ce 0x6cc26d8c211bea)) (q (w 0x23042a485451706 0xc2c36b837d1312 0x102c2388f4f0982 0x12bc2a8848b0866) (w 0x43c23c84b101da 0x20840778a870f16 0x12cc67084a718de 0x167c6ec4219810e))) (q (q (w 0xa040e585f10477 0x2fbc01582af1672 0x185c04c80ab1abe 0x129c07684af0aa2) (w 0xf62125c4b319c2 0x209458d8f590d7e 0x17c42fa87310a22 0x11e430b848b01da)) (q (w 0x1e2c08784b103ee 0x31bc41080ef150e 0x21c2598ce1094e 0x1b4c64542538432) (w 0xb3e47e81b3059b 0x129c01582b30562 0x3c146e082108727 0x122c12983930aa2)))) (q (q (q (w 0x2a1c3c5810f095e 0x129c637882101de 0x86412584b319c2 0x3be043847708f2) (w 0x2f7c27085271635 0x12c423c80ef1bea 0x3b404384af0aa2 0xe946c288a481df)) (q (w 0x11c42e6825519e2 0x17ec30b8f051a4e 0x12cc67081f701de 0x37d42d484a718de) (w 0x12bc2a884771556 0x102c04384b101da 0x1fe476e8c128423 0x2f1c2f7849f0a22))) (q (q (w 0x122c21982110726 0x225c25785510c2e 0x12cc25880ef0bf6 0x136c2538c6f08f2) (w 0x3b45558c2116a6 0x304a108c08708ee 0x3c145a58edd022a 0x17c42f683930a22)) (q (w 0x2aac26d8c210422 0x154430b848b16a6 0x3bc2fd80ed095e 0x338423c84770962) (w 0x21c2538c6f0966 0x2a1c29688ea8423 0x10843d1830d1bea 0x1b5c48e898911aa)))))))) (q (q (q (q (q (q (q (w 0x28408a84c10dc6 0x15442458f051696 0x17ec44b80ed095e 0x12cc67084b101de) (w 0x86604384a718de 0x5c627081711bb1 0x92e10885310e61 0x2e3c25f8b290d65)) (q (w 0x1bdc1cf86d712c6 0xe9426d8f591dba 0x14441258c511636 0x30846fa83930bea) (w 0x154430b848b02e2 0x17ec4298f57095e 0x12c40fb847901de 0x16fc04384a718de))) (q (q (w 0x92e10c80ed0422 0x314461083a505f9 0x127c3988bdf0ff2 0x2f1c23684330bc2) (w 0x31bc10882190496 0x12c425984a703ee 0x17ec42987dd112e 0x21c257855101de)) (q (w 0x17ba043c0ed0b1e 0xa040e5834f0476 0x2fbc45b82af1672 0xf7404c80ab135e) (w 0x12fc1828b310dae 0x1734782802b0c2e 0x154425881f7074a 0x338463780ed095e)))) (q (q (q (w 0x8ea077c4a70966 0x2ac5f782810396 0x338425785510132 0x16fc253802b0966) (w 0x1234420421181da 0x137c27e85151762 0x2e3c17b86b30dca 0x1b344af890d116e)) (q (w 0x84455a84210236 0x178c5e3835b06ae 0x10cc7ab858f09e6 0x7dc1d285cd1e0a) (w 0x3b425785510962 0x129c2598ce118de 0xd5c24089ce8423 0x3bc10885ef0726))) (q (q (w 0x31bc1d285cd1e0a 0x15440fb8df519c2 0x12bc25884b3094e 0x308421980ed0c2e) (w 0x5740b088fc81df 0x46c62b421182c6 0x37d210ccc6f0cee 0x262420e830d143a)) (q (w 0x2af426280430dae 0xe0401e80e08477 0x3cc10c823b0736 0x15740768af718de) (w 0xd5c043848907ba 0x74c59587d2807b 0xe6c57783810076 0x37d201dc55d06ae))))) (q (q (q (q (w 0x49210cc30d14d6 0xb044a2423b8042 0x5bc3c587a30f3a 0x2fbc093858d147e) (w 0xabc2f48e6f024a 0x8ec06682870bd6 0x13140838c89007e 0x1b444c4868d0dae)) (q (w 0xec10c841d060a 0x338406d8097015a 0x21c24483dd007a 0x117c2a884650866) (w 0x2bdc610846b18de 0x8445e3835701da 0x3d3c0d98e1e8077 0x1194236845f0076))) (q (q (w 0x8445e3835708d6 0x3b941148cf08077 0x247436b8935098a 0x2ac21086d11312) (w 0x31bc4928f3d17de 0x12cc67084b103ee 0x12c47a789e91bea 0x1194236843301da)) (q (w 0xacc235845f0aa2 0x24d201ec03b11fa 0x1c1c28881a9043e 0x41c3728c8909be) (w 0x1b5c5c784c50d66 0x2eb4366898912be 0x308463781f71bea 0x24d20d4c02302ee)))) (q (q (q (w 0x1b5c26281071912 0xe64186841d1312 0x163c0d4806711ae 0xf74159835b18de) (w 0x27a404383570912 0x8846d841a981da 0x3144114c61b0433 0xe6c6a481f7074a)) (q (w 0x23f463785510352 0x8ee2ac8e2e8353 0x392408380db1409 0x257c36b8c5d098a) (w 0x2eb41d286cd1312 0x2e846108aef03ee 0xfc1ab85510372 0xacc076823b18a2))) (q (q (w 0x21c1ab848907ba 0x92e54287068477 0xde4129c1b90a91 0x23f401e81a90476) (w 0x31bc22f84330076 0x8445e3835708d6 0x123447b88408077 0x145462686a719c2)) (q (w 0x2e3c62883d70d66 0x17bc4af86d70c36 0x1444366898905ee 0x1c1c5d68679060a) (w 0x31bc7ab81f71bea 0xe6c15880ed0b7e 0x64539403d9842 0x19c1fd88d70732)))))) (q (q (q (q (q (w 0x21c24483dd007a 0x2e0c0ad835b0422 0x94c2a284db01da 0xf61ab815f06f2) (w 0x2ac0d4c71f1eb1 0x37d46708bef0a22 0x12c42598f470bde 0x94c2a2803d0c2e)) (q (w 0x57c1ab83791706 0xf615880ed0b7e 0x2ac2708df50351 0x6a60768bef18e6) (w 0xf7426d84e10e0d 0x14440d48b39164e 0x12c425985ef19c2 0x6a607685bf0c2e))) (q (q (w 0x144429c8f590ddd 0x21047af87a28477 0x14545d8848f091a 0x1acc37284df0e0e) (w 0x33b41828b8f05ee 0x186c62883a507ee 0x243436b823b0bde 0x2eb4366898912be)) (q (w 0x3d5c2c78c211bea 0x3b42df815b06b6 0xd5c0d4848907ba 0x106a11dc1f7010e) (w 0x13845ef85a70bca 0x11ac637846d0476 0x6a424480ed0b7e 0x117c2a8803b0562)))) (q (q (q (w 0x8445e383570866 0xf40d48b09010e 0x15441ab803b0562 0x117c232846b178e) (w 0x11c201dc4330422 0x12c478487331d32 0x6a62df8c72807b 0xc04183867b08e1)) (q (w 0x1c0211dc03b082e 0xe9c00f818d0c76 0x33b426280c7061e 0x5b42f782871cba) (w 0x1b5c7ac85030a22 0x1b344c48647121a 0x17240518c770da2 0x16fc78284331eae))) (q (q (w 0x30346fa8c2103ee 0x31bc01d8417007a 0x136c108823b14ce 0x92a00fc0ed0352) (w 0x2fbc59c8d5107ba 0x10cc0d484db003e 0xf411d8c0d0b7e 0x844076803b02be)) (q (w 0x37745f7401f882e 0xe9455a80990146 0x186c2f48c511cba 0x299c6fa8c6f003e) (w 0xf40fb823b181a 0x3c14219821101da 0x2eb200fc4170076 0x3082063c3f716d6))))) (q (q (q (q (w 0x26bc4c480c717be 0x3b40fb8ced0dae 0x179430b8433010e 0x31bc72e861b18a2) (w 0x11c20c6c03b0c3a 0x18740c68f090e66 0x362a0c6c4170076 0x63430c423b938e)) (q (w 0x3382129c4a70497 0x63478286d51a0a 0x11c46018df518de 0xec20b803d04a6) (w 0x12cc125425381da 0x33746108a3319c2 0x7dc129846718de 0x3c140768417007a))) (q (q (w 0x186201dc4330076 0xd2466e818d01de 0x23f201ec25301da 0x314410c858b043a) (w 0xd1401d803f007a 0x7c0c682530692 0x244c1ab8bbe803f 0x21c076801f0aa2)) (q (w 0x3d4c01f401f8422 0x18642ef81ff04fe 0xe6c1c386bb14a2 0xd3c5c98551069a) (w 0x7c10a854309b6 0x540048017001e 0x16f410883570616 0x3b42708c210b52)))) (q (q (q (w 0xfda01dc35903ee 0x133c37b8c6f12c6 0x14442ed83471eb2 0x154435e8c510076) (w 0x21c0fb834f1726 0xd6427082151842 0x16a42de830b003e 0xee108835701da)) (q (w 0x96012840101a9 0x260c63b8f050caa 0x31bc5f783f70d76 0x186430e85df0502) (w 0x7dc1a78b930aa2 0xd6427082151842 0x16f418585bf003e 0x8441ab80ed0b52))) (q (q (w 0x1af4628403b8076 0x3974770403b8076 0xabc1d2803d9e0a 0x18744a78c5118de) (w 0x15442f685f30c36 0xd3c076801f1726 0x31ba077c35903ee 0x186c30e8c51116e)) (q (w 0x18641ac81f7069e 0x14447ac86f712c6 0x85401d859f01de 0xd6400f80ed09c2) (w 0x7dc1a7803c8077 0x9201ecc6f06b2 0x9646680b3055e 0xe94152809b18a1))))))) (q (q (q (q (q (q (w 0x1544637803d074e 0x7dc076801f1726 0x14b47ae40ef86b2 0x7c5c985511bea) (w 0xe9401e418d81da 0x186c30e8c5118de 0x16fc012818d0c32 0x1b642d28c2d0616)) (q (w 0x2e4c2a882110076 0x7dc1ab80ed003e 0x3792012c48706b2 0x454782403b8a22) (w 0x338401f802b1372 0xf62538c6f0966 0xd640c684a701dd 0x16ea125c0250c2e))) (q (q (w 0xa9449a8c510092 0x31bc670821b043a 0xe3c6b38d7884a7 0x94c0fc8e3102ce) (w 0x92c15988fd0366 0x2e4c2a880ab007a 0x338425381f7069e 0x16fc1ac818d0966)) (q (w 0x3b42fa82870bda 0xf60128617003e 0xf45f782af01dd 0x129c30b801f0bea) (w 0xf61ac818d004a 0x6a42a381b311f9 0x29447828f590056 0x2bc435d85cd0a9e)))) (q (q (q (w 0x14dc62888b7074a 0x63401e85110a62 0x3b400f8b930aa2 0x185c1ac81f7069e) (w 0x129c63784b319c2 0x10f4210403d804a 0x1bdc7828b010142 0x14444a784fd055e)) (q (w 0x17c42f68c21042a 0x16f426d84e10b52 0x31bc01e830b0db2 0x12cc253848119c2) (w 0xd5c1ac80250c2e 0x7c5c985510422 0x1b54670402581da 0x7c5c985510966))) (q (q (w 0x945e0403d81da 0x84407683e90616 0x7dc72e8cec81df 0x24c415280ef11ae) (w 0x1b5c7ac86ef18a2 0xc2c3668989121a 0x12241ee83e9083a 0x10f40128211007a)) (q (w 0x7c5c9855118de 0x144478280ed010e 0xd844af86b4807b 0x1cec33c86cd09be) (w 0x12241ee841d0e0e 0xe942e68ce10966 0x30846288a9103ee 0x14b42988343068e))))) (q (q (q (q (w 0x942c78511007a 0x2e4c2a88c6f087a 0x3c140768087003e 0x3be2fd87a2807b) (w 0x186c04d418d8f16 0x7dc6768cf1114a 0x368a04dc4c5003e 0x13141cd809b1dc6)) (q (w 0x1b5c0c6812118e2 0x1074670898901b6 0x9424483dd0daa 0x7c5c98551087a) (w 0xa9204dc0ed010e 0xe941d38c511b0a 0x7dc67085bf0b9a 0x185c25884b30bda))) (q (q (w 0x7c5c985510136 0x15641fe409b81da 0x314430d85830bda 0x844076839b074a) (w 0x484559424b803e 0x36c1ee818d083a 0x173467084b30912 0x35240fb4121887a)) (q (w 0x26c090839b0496 0x2e4c2a88c6f007a 0x940768087003e 0x5c201ec67b1e0a) (w 0x26e6fa84e10352 0x84430e84a71476 0x3b400f8b930aa2 0x143a090c30d004a)))) (q (q (q (w 0x149c5a68bc1030a 0x3382125c4e111d6 0x10c0328b5b157a 0x2a441cc839b1232) (w 0x12241f4824b042a 0x10f418680250422 0x154401e812118de 0x3b4043801f1726)) (q (w 0x12c404d42539e0a 0xf4129809b8c2e 0x3b400f8b930aa2 0x26c2a8403d804a) (w 0x94076801f1726 0x8342a783aa8137 0xfc67081190aae 0x19c0328c51054a))) (q (q (w 0xfec48c804304a7 0x92c10a8a910732 0x31bc04d848907d2 0x7c108830d0242) (w 0x26e01280ed010e 0x2464021825318dd 0x2a441cc8a3b0722 0x14d479641218422)) (q (w 0x338449a80ab137a 0x22cc4674215854a 0x1cac2f94253807e 0x28a46508f250456) (w 0xa145f7821504a6 0x136c2ce85a30356 0x2d6415285450a92 0x6400b89751232)))))) (q (q (q (q (q (w 0x8446288b090026 0xf7404d803d0aa2 0x7c5c981211842 0x94043848907d2) (w 0xfec584421581da 0x12241f48211042a 0x8560768087004a 0x3b410a83290495)) (q (w 0x9642d34215804a 0x5c06988fd0b7e 0x25b47928953001a 0x3b42708af70496) (w 0x9401e801f0422 0x3c9454985608497 0xc042a2825383aa 0x7c5c98211065a))) (q (q (w 0x21c0128489007a 0xc16125821501da 0x338472480ab1e39 0x14e42df85f28687) (w 0xd1600f80ed11fa 0x2b605680630035 0x10c0248a3d0549 0x26407580d4868f)) (q (w 0x338407083471e3a 0xd140bb8023015a 0xc041bc86ef06fe 0x25b40ea82531e4a) (w 0x154410883050a8a 0xf4076801f1726 0x9424483dd0136 0x92c10a81f7010e)))) (q (q (q (w 0x10c35c838c8047 0x144439583a51eb2 0x314447185f318de 0x5642fb82b30372) (w 0x26c01e801f01da 0x2ec417b88b6815b 0x1bdc1cf843512c6 0xe947ac8707065e)) (q (w 0x31bc288853918a2 0x17c447185f30c36 0x7c5c985511eae 0x7dc1ee809b007a) (w 0x167426d824b042a 0x3b404380250912 0x8409a807a81d7 0x7c4021804b054a))) (q (q (w 0x5bc1a186f90c6e 0x6cc0e9803f18fe 0xabc79281cf17de 0x167405680eb0562) (w 0x8440d5802309b6 0x3b400f8b930aa2 0x12241ee809b007a 0x8540fb8087004a)) (q (w 0x33a011c24b1842 0x3a2a056c021026a 0xbdc5d841778c3a 0x130c0eac38706be) (w 0x49421c8435074e 0x2b4152817718de 0x2ac67080db012e 0x256420e84230132))))) (q (q (q (q (w 0x15447ab89631602 0xf7404d801f1726 0x21c012848907d2 0xac410a81f701da) (w 0x2b601e82af17de 0x1bdc63f82cd007d 0xabc47e8bef015a 0x2e4c2a880eb0562)) (q (w 0x8540fb803d003e 0x9426d824b1842 0xe9472540ad81da 0x17cc63785110a92) (w 0x17dc1598c5111c6 0x3b426d859d015a 0x122404d803d003e 0x8540fb8087004a))) (q (q (w 0x8c2a6824b1842 0x3d6432e4023804a 0x1aec4d78a510e12 0x1cac1d28043071a) (w 0x96c2fa8c510a22 0x9400f80ed0566 0xf401586170136 0x129c63784b103ee)) (q (w 0x6a46ec40878046 0x17c42df82ce8137 0x129c01580870726 0x9401e80230c2e) (w 0x3d2200fc0ed003e 0x107c20e8c65195a 0x2eb2011c41d1a8e 0x31b2012cced132e)))) (q (q (q (w 0xf626084c50742 0x21e3b282a30f81 0x5d2056c3370cc5 0x2e4c2a840eb8442) (w 0x32420bac4330876 0x9ea0bbc21b043e 0x4220d4c4a3079e 0x29bc26a421581ba)) (q (w 0x1552125c4a705b6 0x1f0c49782c9046e 0x94e0bb82bb03ca 0x2b9213dcccd1b71) (w 0xfa44d483c903c2 0x17e43df85a9090e 0x95c13287c30f72 0x3444111817704a6))) (q (q (w 0x5de0838215005a 0x78602c802107f1 0x2f2210accc71c7d 0x3172129c5270632) (w 0x20da12bc513144e 0x9963dc8799021a 0xb3618980ab1431 0xb3e025820d12c9)) (q (w 0x318c288801d1be1 0x19044af8c3d00ea 0x7610b83a913b6 0x1d606a825f019d) (w 0x302a182c0431645 0x288c3c843198882 0x10c02981fa865f 0x78e22081e28687))))))))) (q (q (q (q (q (q (q (q (w 0xd1618687ef1cd9 0x1ef43e08d471ce5 0x159c0868ef6868f 0xd86105856c8693) (w 0xde63e084410ec9 0x20ba1c0c2a30f19 0xabc1d743939186 0x7740e98d28873f)) (q (w 0xeae55182f283bb 0x16142c48f3f0a8d 0x2e7468643d78c2e 0x1dfc3af8e471b6e) (w 0x21cc43186f30dea 0x26471c84af0962 0x1e8407c804301ee 0x2c84257855087f3))) (q (q (w 0x1dfa1fcc3f91022 0x12ac439802b0de6 0xfc0298863096a 0xfe63d080f907f2) (w 0xff6440812f0ebd 0x29b21c0c3810ec5 0x165420f44018b1e 0x13fa208c98912ee)) (q (w 0x21220dc1970316 0xef222dcae90c16 0x2c9467f43bd860e 0xf9c229842a88cf) (w 0x49c3b643e7895e 0x1e52229c7630eea 0x37ec329446d823e 0x11de77283a70092)))) (q (q (q (w 0x11e63998f090615 0x2a441cd84331579 0x51c1f48e8e891b 0x7c24580dd121e) (w 0x1b5c41f876d0986 0x2af4462843b087a 0x1234456883101f2 0x16c54888330736)) (q (w 0x20dc02184b11476 0x3d143d68007001e 0x22b4418448d8026 0x257c55e8c5d0866) (w 0x33ba251c0f90ca6 0x59225fc4af07d6 0x2fcc76f8413004e 0x20fc219801f0c36))) (q (q (w 0x122424581c70982 0x2a0c00f4027906e 0x26f421d87fd107e 0xac01383dd175a) (w 0x35dc36a834f0eda 0xe9c3a68059007e 0x1b5c251839b1eb6 0x194c462898312be)) (q (w 0x3c02180f90ca2 0x20e44188f450f5a 0xadc25f8e6d105e 0x12ec24680110026) (w 0x1ff45418abe804f 0x38229ac9bd0947 0x1ff42448a830936 0xf7453b8ae3069e))))) (q (q (q (q (w 0x4400780430a6a 0x129c25f88310f5a 0x1a8426345479066 0x29bc1a6899f0a22) (w 0x12241cd835d066e 0x29444af834f18ba 0x3ec328865314ee 0x10c1ee841907e2)) (q (w 0x20b441a88370b1e 0x20e441887ad000e 0x151c2198833094e 0x20bc25f8e6d004e) (w 0x4c15b8f45091a 0x123473685350022 0x3d143d6800f0086 0x4c15b84bf1062))) (q (q (w 0x11a474740278022 0x125c24d8a6f0212 0x23e219bc107106e 0x137c30086eb0e36) (w 0x1c2427e8a9d0ad2 0x1aec4d788e114a2 0x210441f883b18ba 0x187430f89c90736)) (q (w 0x20b441a84d309a2 0x108475386d0869b 0x106405584a28833 0x39b419b834d0866) (w 0x163c2538a3b105e 0x20e441887ad106e 0x205219bc107056e 0xb442085fb01ba)))) (q (q (q (w 0x3d1425f8027066e 0x3c00880070026 0xb6c53740278086 0x94e30d8252866f) (w 0xd362a289270a99 0x20dc3a68ac51e25 0x1cfc3ab8ac48833 0x106620c8113022e)) (q (w 0x123606e80df0059 0xfac1ea8c2b07b5 0x2f6c2a4433f867e 0x20f41f48359161e) (w 0xf562fd85f9102a 0x2c8402181e90ff9 0x1314371891d157a 0x24d40f4c83f0876))) (q (q (w 0x20cc2c0839b0f5a 0xf6e7a2861b0c3e 0x98420185f9196d 0x6c067816504ea) (w 0x1640f0832d019a 0x2ffc0108cbf1982 0xb41e68095106e 0x105c4208581020e)) (q (w 0xf441e2861f0c36 0x3d1441b83db177a 0xe6c7a287ad03d2 0x186c30f88330b02) (w 0x7f41f28a568037 0x20c42c0861700b2 0x7a641b8bbd0036 0xcfe2fc833f1079)))))) (q (q (q (q (q (w 0x210430f861703d2 0xfea0f4c01b1062 0x20c40f488371872 0x205200dc5810036) (w 0x1c520f4c5fb091a 0x187c0f443d18042 0x36c09241e99082 0x123621d869287b7)) (q (w 0x20bc246833f1061 0x20fc30f88330c2e 0xcfe3a688410c36 0x20dc19f83d507f5) (w 0x1eb219fc8410aee 0x246a19fc33f1e8a 0x38cc3b688c50896 0xf945af80b50132))) (q (q (w 0x10ec55e43d5907e 0x320c1ea8831091b 0x2ef44178f450f5a 0xfc0f4833f078a) (w 0x186c419883f0036 0x6e1cd88370c3e 0xfa40708a87121d 0x12ac78c41e98606)) (q (w 0xf560338f0e867f 0xfc19f82e50d89 0xcfe55f838307aa 0x1d74251c047123d) (w 0x1f446ab44c78f7e 0xfc271854d0356 0x34cc66d8aca8a6b 0x2aa450e857b001e)))) (q (q (q (w 0x61c19489cb15e6 0x151e25883591612 0xd6406e8ecf0a69 0xcfc1ea85471772) (w 0x37c1c184b105ca 0x1534163828487ab 0x28742718019002e 0x12c417283590a8e)) (q (w 0x1e6a29ac05b0706 0xf522a3c89f05be 0x179c13b43d58a6a 0x155621d841c8a6b) (w 0x155e0838e071269 0x15763bf81130f81 0x1a122afc2a704f9 0xf5400f43b38766))) (q (q (w 0x15c600786248ad3 0xbcc177820101c5 0xbbc1438ed881c7 0x1b8c032869f143a) (w 0x127426180e1138e 0x3b41f4890f0916 0xfec1ea833f18de 0xe6c1e285571d1a)) (q (w 0x12c40b583591612 0x127605f8a40867f 0x4c51d89e70241 0xd6425880ed00b6) (w 0x1d9c72f41219a92 0xf542b481210962 0x18845794121867e 0x3b409083e90622))))) (q (q (q (q (w 0x48619f856907aa 0x48419fc3591d19 0x6c410e81f88243 0x199c1a441b18302) (w 0xd26016861d050e 0x29625382db0149 0x271c01f82011919 0x155e1778b7705e6)) (q (w 0x9dc58b8e050f45 0x17ec3c5457b831a 0x1e8c1f587188b03 0x1636660803e8b0b) (w 0x25c0ad82671885 0xadc38c459d8812 0x31043c8459f830a 0x1e741cd83a51ae6))) (q (q (w 0x177e4a883988b7f 0x1e4430b85e180b6 0x287400882b68bc7 0x15c406843ed87da) (w 0xfb44f384091666 0x85c1d582910ec6 0x1e442f181250e82 0x15ec3c4878d0f46)) (q (w 0x1e542df879d0b0a 0x34630b861b0c3a 0xfc30586091519 0x4943a083b30b3e) (w 0xece3c6879d0f2a 0x2ac6b7830f08b5 0x1d8c626878300a6 0x1e143cb83ab0522)))) (q (q (q (w 0x18743ca86170f1e 0x82c2bd87890f46 0xfb63c6861b0f3a 0xb40968c4d08a5) (w 0x167c01f45e38c2e 0x3441d985e307da 0x18743ca86170b7e 0x1e4c3c687a30c36)) (q (w 0x2ed426140d18b0a 0x26244af86d7070e 0x10d405584230d9a 0x313401287830872) (w 0x185c3c787970bc6 0xc4c530876307ba 0x1e3430d879d074a 0x18743ca857b0f12))) (q (q (w 0x1e0a1d9c5850f26 0x1d04750859f81be 0x1e2430e83b3024a 0xf742bd80ef0f16) (w 0x3b4a1d9c5850f26 0x28740078065000e 0x85c1d582910ec6 0x1e5409287411ae6)) (q (w 0x1e243c687a30c3a 0x1e4430d879d0af6 0x1784068879b0766 0x3443cd83b30f22) (w 0x25441ca40d18c2e 0xe6c1d287910767 0x1e7430e87950c2e 0xc742ce45e18c36))))))) (q (q (q (q (q (q (w 0x1d8c3c880d30652 0xfc2f08a6107da 0x18743ca85e3081a 0x15ec077878b0f12) (w 0x5c18685850f26 0x3440098019001a 0x51a18ec61b0f1a 0x29843b180d501be)) (q (w 0x5c006831d1ae6 0x1e5430d80d1061a 0x15ec3c4878d0c3a 0x16143c980ef0f16) (w 0xc762f1812481a3 0x33b41cd8d490f21 0x10744c486d7098a 0xc7430d879d061a))) (q (q (w 0xf7430e87950f1a 0x161406884330f26 0x1e4402d891487db 0x185c3cc83a51ae6) (w 0x186c3ce861d0f2a 0x2624632859e8b3b 0xfb42ce84c50dae 0x1e4c06884330806)) (q (w 0x1e2c3c483dd0b0a 0x1e3418e857b01de 0x1e0a068c61d0f2a 0x31745cd879100ca) (w 0x33bc28687930f36 0xfb630b80430022 0xbcc13881671375 0x1d8c3c982910146)))) (q (q (q (w 0x186c3ce846508a2 0x1e3418e857b0f12 0x1292228c61d0f2a 0x31fc063803f06e2) (w 0x1d8c517803e818f 0x10c422f8b910132 0x8b43cd80c7000a 0x16942d48aab09b6)) (q (w 0x24543c885f90f3e 0x262446083ed08a2 0x1a7c48e868d135e 0x177426286e30dae) (w 0x185c3cc84330bca 0x1e243d1861b0f3a 0xc742bd80ef0f16 0x34430e87950f1a))) (q (q (w 0xdc474d8782818f 0xd3c24480df094a 0x1e5430b8c5d07ee 0xdc630d879d0c3a) (w 0x1e6c47585db1555 0x1e8c2fc879f06e2 0x37c590878286e3 0x2ebc303894687db)) (q (w 0x294c3cd89bb0626 0x17cc55584db0a22 0xc7418185bd0db2 0x1e7c30e87950f1a) (w 0x1e4c30d879d0bf2 0x1e8c30b80d1160e 0xfb648e83ec88a3 0x11441b884658d82))))) (q (q (q (q (w 0x3bc3c5857b0f12 0x18743ca878d063a 0x3440638b070f26 0x177c3c843718c2e) (w 0x1d8a1b8c61706e2 0x51c524875301aa 0x19402d80670f06 0x1c00780430f1a)) (q (w 0x3114270879e894b 0x1e4462e879b0bf2 0x11941b88043094a 0x185c0638b070f26) (w 0x15ec3c487a30c36 0x1e3418e80ef0f16 0x31e068861d0f2a 0x114404b8bf30e31))) (q (q (w 0x3400b80d101a6 0x26ec1d582910ec6 0xc7406380130032 0x3bc3c5861b0f3a) (w 0x1e243d1861d0f2a 0x1e7a1b8c78d0af6 0x117c19685f9192e 0xe0c1b885e50682)) (q (w 0x26ec1d582910ec6 0xc7406380130032 0x18743ca861b0f3a 0x1e342bd87890f46) (w 0x104c45c80d2865b 0x25445f984891b46 0xcb43c885f90f3e 0x26ec1d582910ec6)))) (q (q (q (w 0x6400b8013001a 0x1e7430b8799018e 0x1e2c3c487a30c36 0x1e3418e857b01de) (w 0x31e068861d0f2a 0x35cc3c8805b0765 0x185c063839b074a 0x186c3ce861d0f2a)) (q (w 0x80410581fa818f 0x31c0db8c9881a3 0x1e4472d874081df 0x27c0cf8da5197e) (w 0x186c3ce8789056a 0x1d8c06382870f1a 0x1e4423d855683f7 0x1e5415685691a8a))) (q (q (w 0x1e3430d879d0c3a 0x1e42196c0c7050e 0x25641ec84c31796 0xacc6a285570d3a) (w 0x1e5430b832d03f6 0xa1c3c6861b0f3a 0x187401680ef018e 0xeaa0fdc0df0f06)) (q (w 0xc7472287911796 0x1e8c30e87950c2e 0x1e3410580c7050e 0x186c3ce81fb007e) (w 0xc743c641fb831a 0x632196c61d0f2a 0xc1407c434181be 0x1e442ab8695118a)))))) (q (q (q (q (q (w 0xaa4156856902ca 0xa1c3c6861b0f32 0x3843c1832d018e 0x383c3c943058682) (w 0x1e7c17789130d2a 0xc143c485f90c16 0x1e343d183410f06 0x7ec24580c7050e)) (q (w 0x85c1d541fb865a 0xcb40fd87411ae6 0x186c3ce861d0f2a 0x31c143878d0f46) (w 0x3512182c95103f7 0x3bc6e48e4d0336 0x1d040218053007e 0x1e641828b111296))) (q (q (w 0xd3c063861b0f3a 0x2542063c1fb0f06 0x18743ca80c7074a 0x37c0fd861b0f3a) (w 0x3be18e8794818f 0x31e0c6832d018d 0x18820fdc15b14bd 0xc1606385630976)) (q (w 0x54a196c55b0a91 0x2c1c0a943718856 0x7f42be850a8767 0x1c9a209c185188a) (w 0x1e242b385d707da 0x10ec3c6831d0b96 0x31c3d0861f0f2a 0x9121f6c7a30b02)))) (q (q (q (w 0xda40b384fb061a 0x2624470893f083a 0x1e3434a869912ee 0x1e8430f87950876) (w 0xcd40c94245818e 0x24fc20e836909f6 0x1b6c346898911c2 0x184426086e30dae)) (q (w 0x91417782f305ba 0x6342e587890ace 0x169c2d2822d07ba 0x10ec1f685af0b6e) (w 0x158c06387a10f0a 0x1e343ca831d0f46 0x2cec58342458c3e 0x185c06383eb066b))) (q (q (w 0x15ba122c24502a6 0x1c242fd8cd11162 0x1c0c26f84ff1182 0x6ec313865b0d42) (w 0x8d401f8d450416 0xa040b381810a26 0x2934141878b0f36 0x159c33383af0166)) (q (w 0xa1c1c0829d0542 0x31c3d087850f2e 0x6ee122879d0b1e 0x1e8428981750bb1) (w 0x2384122879d018e 0x1e5418e82ef0d32 0x331401f43818376 0x142c2a985bf0a22))))) (q (q (q (q (w 0x1e740638617030e 0xe021d7c795063a 0xebc3cd8d2315f6 0x9143ce80c70f42) (w 0xc74177869911c2 0x54a1c0c1bb0f2a 0x348c1b485af0fe2 0x9143ce87a10a26)) (q (w 0xc74177869911c2 0xe043c481bb0f2a 0x3ae40a94381818e 0x13142198e2b0876) (w 0x25641c0879b0b7e 0x1e5418e82ef0d3a 0x91406387a10c2e 0x5428743818376))) (q (q (w 0x311a1d7caed0656 0x1f9c2b543ed802a 0x26ec28881890baa 0x1e3c3c2850b19fe) (w 0x31143ce80c70f42 0x1a6c4ed869911c2 0x61c6bc87888313 0x32943c1818902ce)) (q (w 0x1e4c220843f0ec6 0x1e8430b8433075e 0x31143d18245018e 0x62634a897707da) (w 0x31c3d080191581 0xebc523850a875f 0x1e8434c88e10312 0x6143c34189818e)))) (q (q (q (w 0x62417689bb0416 0x6ec122879d188a 0x74c65743818702 0x85c068874100f6) (w 0xbbc17681070402 0x6342e5878880f7 0x2c03d86991502 0x144c0dd81670022)) (q (w 0xe043cd82450f3a 0x269a068c0c70f42 0x333c3c381d38402 0x16dc30087890b56) (w 0x17ec0c68d230b96 0x25dc46088e113b6 0x163c34a86990d36 0x9143ce85130f46))) (q (q (w 0x1e1a1d7c0c70f42 0x85c105874100b2 0x3441d782ed1376 0x9143ce83810f36) (w 0x172c4e340d18376 0x13da0ddc0d1018e 0x34421c0cc45030a 0x1c2c3048ccf0402)) (q (w 0x1e8c3ce80c70f42 0x1e4c5218782875f 0x169c7418063045a 0x59c2d784331242) (w 0x18c45408d230bb2 0x1e6c28983af11c2 0x1e242b389c70702 0x31c3d086170376)))))))) (q (q (q (q (q (w 0x6ee06882450f3a 0x2a043858609199d 0x271c2e5878902de 0xfc10580d10f46) (w 0x9143ce85130376 0xa0a068c0c70f42 0x33fa1d7c18708ce 0x241a228c50b034a)) (q (w 0x169a13ac45104ea 0x34c04b868f04ce 0x14443c988d10ec6 0x2844284830315da) (w 0x59c00580191222 0x1e243d086170f32 0x1e6c1f683af04ea 0x25e063824501a2))) (q (q (w 0x30f40838caf0e81 0x1c8c34f89db1252 0x41c49442678e4e 0x1e543b1818901aa) (w 0x17641b484330882 0x68c3c8879304ce 0xca4195851102b2 0x143c2858cff001a)) (q (w 0x1e242b38275012e 0x1e6c62283ed075e 0x1e840dd803f01a2 0x1e34122879d018e) (w 0xd2c0d3853c812f 0x34004870e81a3 0x68411541898c2e 0x1e4465081fd1272)))) (q (q (q (w 0x1b2c0b783130f0e 0x159c4dd8e7b09fe 0x1e8c3c680070f12 0x344286879b0a26) (w 0x187c3ce800d0016 0x6320d0c0c70f42 0x136c0d081a79506 0x2c0c48793012e)) (q (w 0xa0c2b341a18012 0x69a0ddc0c7050e 0x632122c00b0012 0xbac0e342679242) (w 0x1bdc46089590e3a 0x1e1c50e879118fe 0x34122878904ce 0x1e843c9843b000e))) (q (q (w 0x6ec18e87a3018e 0x6240d087950f1a 0x2c004809709b6 0x24270879a8013) (w 0x3b245cd4009812e 0x1a7c48e868d05e6 0x22b45978a628313 0x1e44189815307d6)) (q (w 0x185c3cc830d1476 0x68604b84e10f36 0x159c3c3820b1cf5 0x144c3c68bcf00b2) (w 0x1e6c26d81a10d96 0x1e540c687a109c2 0x6ee0638097060a 0x1e84691860500f5))))) (w 0x7b818e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14362787926),(4,1157558705367097372),(13,141303419117632),(14,70619618791591853543300132922932207630),(15,2039994),(17,846820507706706249576388157522),(18,279805582297415733729571758112),(19,16308625472),(21,123160269013145),(22,123155906789409),(24,100616455241785),(26,127558852731046),(27,1085470326144606353),(29,1612416770911297606),(30,8276094665860160089353458796740640),(31,1425454),(42,9187568545176607203530),(47,1013423729169129617),(54,14497276114),(58,7969808679346279465096),(59,66498631664601462463430801),(60,122609439457433),(61,4192975701458029723946619479486219486925094940),(66,549912921612689062071761653171611609776142),(67,9150296712868308394014),(68,6957173539756478022558477596229657),(70,68623707732133345900019043124610875426),(72,14965915678),(73,1072111384775679615552410869774),(75,1157558710064873500),(77,9445854495652336713896),(82,77379665184062552889565329),(86,3166841946426044148030950735741819418986151965),(88,968361341327909006),(99,141303955554332),(100,53497882315201062444982294),(101,64987511270063823201181838),(104,136355549880457),(113,792352958149339777467081490464),(115,1695825),(116,91280651564806763794784270),(117,1085468677548400809),(118,1982650),(119,9482635345969509834780),(120,5192853998655858842441866783408264),(122,16926990841650492131688462),(129,1085490119702847633),(132,86871888822305),(144,1695927),(146,123155772473377),(149,123155504037921),(152,1072111387911702669827462397966),(169,17248731222),(170,108207346902780901425987648),(171,14905419600110310195234),(181,16175079631),(184,77380440028386692079108276),(185,2069053386018438690991477809799202),(186,1094476972153380953),(187,56523739139064225023139870),(189,136901748514985),(191,8928926761944420720733),(196,130869429999517199419834399),(198,12483526684),(200,239478555724302879372056982676053456799775627191435274),(201,277330306866150144393750085666),(202,16624574905800796888285198),(204,100617193595030),(208,9482720952301688250396),(211,8965941869824586203164),(212,75264044999740250368745617),(215,1342104577746755594),(216,1085470326815842477),(221,636374628192264301587332997148),(226,1085492869623161041),(227,12987052816778924843040),(228,1103507265045233832),(229,824254950418882710),(231,1026919682966642856),(232,123314123386405015691821122),(233,102816082608177),(234,826974172819597133426425659462),(236,62871669612204502599975048),(238,1094477526070567053),(240,53199193202680189032800401),(241,8356986654850057351666474860937241),(243,3288653839),(244,8966144557649763975326),(250,71334814648494383852560559),(251,13825949774),(253,131953543487632),(263,7870367244415686452791706793541649),(264,1876154),(265,68916963067817418620002446),(266,75264524538501884414246942),(268,9445854494551616905385),(275,8892371075658583056529),(276,1121528812326477993),(280,15054083459546891345990),(285,96720928460589422568923168),(286,108202698242195238399959087),(287,1089973376687325334),(291,36574286124867380379582496),(293,77379665184058154843054225),(294,1855536378965262368),(295,1080966727188471920),(297,75264561580636860640370888),(299,299615645461887276137289482254),(301,9187564038827596390553),(302,12986944724889504055321),(306,125904685858849),(315,1121499123901980838),(316,1026944423991386257),(317,5192861427203010370434265609543710),(338,12483428368),(347,133606166544550),(350,702640713217089569),(351,23878683279857277890461727),(353,9187564038825448906897),(354,103916399624367),(358,257522661221303457866307723295),(359,279805581928444819058503049233),(360,16643981371),(362,702630265642000443),(364,102266796138550),(365,9445746397714729607313),(368,2515266397298923014271456770277404),(370,1094496767792570446),(371,9445854495651665453209),(382,18943588268311194510422012578941386784),(383,14794739153262386675778),(386,1157510873725280284),(391,3579060206902842753046),(392,123709354033359),(394,122607224742041),(395,1468229559387750471),(396,299612622557006382263531986969),(398,9482635345971657580577),(399,73450766964290252902662348),(406,132504708554922),(407,927827290380279867),(408,1085490119501545617),(410,9150679559529102500050),(411,77379665184065855518089361),(412,297137347494756763937762803746),(414,927840490828922958),(415,1876175),(416,10671587356),(417,792726998207422479),(418,5030639293108668816011464708513856),(419,7261716728910819167369514036420638),(420,636374629336020988095279603745),(422,68311761801783068609339406),(424,181424519471114),(425,1116994974383554617),(432,13577312604387119996975),(434,1504253408134668358),(436,113643491624268673533354039),(437,15200626076826045120544),(438,8486430115490425069607),(439,14027432106),(440,9482626371765335670870),(441,11806758476516061282336),(442,7564079388915934544008),(443,102265050865722),(444,9150296712869919252510),(445,999917326521598111),(448,1117024664487215279),(456,72846193346994698733568198),(457,927828394858102817),(459,1116978477548183583),(463,136904701304985),(469,309519165554777856006695551008),(470,11843201539279130247199),(472,9187500967539139477657),(473,1157547164522135638),(476,999912930488230030),(478,9187564041576778424525),(479,999913480378753222),(483,633898146307475211744397492377),(484,1026944424327389329),(485,13208332681419566997542),(486,123155906756641),(488,7969745628951496261777),(490,13893066935),(491,72846488535438319966085290),(492,12987016787981905813536),(493,123155973799969),(496,1008892086827352125),(497,103375628089502813068115986),(499,1094492921246458006),(502,15503999127),(507,100949475365906288218857546),(508,708176664100139236426242064415),(509,1085492868750647503),(510,9150593946049359388705),(512,1121528812863561843),(514,13023694082454073901085),(515,9187568552323835429075),(518,102816082608273),(519,11142342363015744405542),(520,1022573837773095336522956595222),(521,1157557610889363631),(522,73752592536779443454320793),(524,72846082666500015677251615),(525,1612345298024603689),(531,8191178615430451503246),(532,8191327264458147020871),(539,133606166216734),(547,127008761307311),(550,4612122915974116999197),(551,8892357587952868188320),(552,9150666051479267647654),(553,1008892088638775320),(554,1026944424931434711),(557,93545240256123844041895175843850739252726542584954894),(566,8264843959344669401113),(567,1117015867454570701),(569,633900261816965557705260662936),(570,614085967522769794793001386134),(571,255044967754003262176997064721),(572,125358889885900),(575,1085494515534741673),(582,36573585103549982381957134),(590,118211594543287),(592,77379665184065851223122065),(593,1950084479322415121),(607,16309215375),(611,130875148909063197197459488),(619,279807093454649707523289243680),(620,8302039256846978121888),(622,1085494518957334697),(623,23757471843),(625,16242229475),(626,511841506800300719987525046715560516452374),(629,122607760752670),(636,34154552728566677006180377),(640,31435871654537908059422734),(653,2454431560583041301546289728946210),(654,4908892803919702134946283980709919),(655,12987052816778052313120),(656,1121528813870317752),(657,297137347494716231541116469282),(658,7302553929377092452842147573727270),(666,9482747978299580276902),(668,1080992019110232232),(669,1117020816129196200),(675,1035913683047817277),(680,14362820694),(681,9150666051479267631279),(682,12618117935304398225478),(686,9150296712871999447073),(687,6752323580377926148246),(688,131957301805228),(690,11812552750),(691,9150404801458388541468),(696,122059751022743),(697,29319845718421471781715999),(710,11812397102),(714,93696068076206599713513494),(715,1117005969499996217),(720,113811198918822),(730,1288072927291637791),(732,74960116241692341310070841),(733,279803768244540444497489870862),(738,8929151952371149840465),(739,136355885252788),(741,1117026313418793143),(742,3579060207452397232153),(767,213863334035514),(774,1085491220020134095),(775,7627097172625338603273428251639856),(777,1089933789302071357),(785,1751936541212688394),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(790,1842008533760098314),(791,15089887040847405711394),(792,3449143),(793,34155069282443334821085215),(794,1932097572630560800),(795,3547439),(796,34155069282441685553643551),(798,13758849197),(799,36574286196933771651383344),(800,3481873),(801,69518990660566599514447894),(802,3449113),(803,3547417),(804,3416349),(806,101167352111254),(811,13097638680886774136866),(812,14499591230488700059682),(813,14647165183078376472610),(815,14499591248083033849922),(816,219910647988282),(818,8855446079355061403737),(819,133603213639863),(820,3186987),(822,13577853039091116417041),(823,3350827),(824,19647258394225192691089440),(826,3481903),(828,26599578134329822517215302),(829,2040033),(830,93469629595694),(831,122059683864718),(832,127007485976746),(833,9150675054829426393177),(835,299601136580997818180438376462),(838,3547447),(839,116560246309013),(840,942144),(841,436897547668414481),(843,12483272768),(847,3547457),(849,11437787561850562945079),(850,307043587818360484003345612858),(852,224308694499386),(853,14942313105852063088706),(854,15052993570294320398402),(856,3187019),(862,16712081630),(865,3187027),(866,1982528),(867,122060220735641),(868,34155733468823776454246414),(869,13208413754460270772294),(871,1094501714923724970),(873,13557440685),(874,436896997308620825),(876,1121529913046376658),(879,1121528813870252205),(880,1085492866602901649),(884,931005871798895159290219675704),(887,16175087821),(888,871584748658485019619367772192),(890,1288072926284996625),(893,1008893188419747873),(898,26296202859679909463449622),(899,569514684613642303519270297682),(902,34155991682700714220716049),(904,1085485721589465289),(907,4612122915974116933661),(909,122408203798455938494070850),(912,27112915043),(916,123708951093393),(917,128104850071694),(918,8892344075503443116185),(919,11806208973589243494429),(922,194065950040078),(923,3416445),(924,34156139261156903793066016),(926,100953829121806994521063503),(931,9150422813659485626426),(937,2398324453952106733582),(979,9150548930945954291766),(994,29319698112935438443741216),(1001,1080987069696835665),(1008,102816082141259),(1012,10589273367651230875680),(1014,1121530463808970936),(1015,74962367014717751138255046),(1016,134156727894231),(1017,12214755382),(1019,12215115830),(1020,1008893188419584033),(1025,36572404367797585294180384),(1037,8265105217604838694970),(1076,2398324455051618361358),(1077,463043376060961994285355622414),(1083,7600896314764337471503),(1091,1035926881885814886),(1111,1639378441399271468),(1114,95667176218673),(1115,12322934001327489499206),(1116,125359158403281),(1118,12986944727638753320992),(1119,11142342353119804121105),(1120,3383655),(1122,3383583),(1123,2629919),(1124,176473763995670),(1125,26599578080260235488075790),(1128,4464580488031405129753),(1129,23878683284360876511191057),(1132,299615645461810701747874029590),(1133,12987052816778589241376),(1134,2941215),(1135,19647110820264355939139598),(1136,3449209),(1137,1121530462734844057),(1138,238046415151126),(1139,5192893616968060929620113137008672),(1140,10588894999310626013198),(1141,133606233923782),(1142,1026940026482163865),(1143,3383599),(1144,3088671),(1145,36574286124867380446691360),(1146,36574286124865180886564896),(1147,12986944725439260139551),(1149,111225344855148633803726895),(1150,102266662387880),(1151,36573843362462369485094944),(1152,1896081971361808440),(1153,96718234826095207838384153),(1154,36573843430029008950460454),(1155,1117026313418776754),(1156,77380440028378443594170535),(1157,1950106471098482719),(1158,3481959),(1159,14765670607),(1161,133605428486346),(1162,68916963049800271264268430),(1163,3023183),(1166,3547423),(1167,238046415151118),(1168,102816082608270),(1169,11142297321521979711530),(1170,101167352111257),(1172,11806425149669892284448),(1173,14206428078128464511811598),(1174,1589818500908843039),(1177,8412715214940023603353),(1178,123155906691105),(1179,127558852591791),(1181,1013406134097330321),(1182,9482639851224109817998),(1183,11437526296992653131814),(1184,11806479192865622130736),(1185,936862535503962271),(1188,1771099123350495289358),(1189,2951834876848168493070),(1190,10551974489564368805902),(1194,9187564043226314105007),(1195,19647258394216945615552526),(1196,3514721),(1197,1982523),(1198,1445708812874547232),(1199,3481935),(1200,534854176828936409132123234440),(1201,3514703),(1202,255041945181199821217651351566),(1203,1292586425543950368),(1204,11437274089914821189654),(1206,124258371453102),(1207,1026944424931369167),(1208,1040449725382910154),(1209,34154552733070276633559054),(1210,1026944424327389391),(1211,3383607),(1212,36574286084320138514333728),(1213,1008923972597653593),(1214,19647073926779507122053142),(1215,2810167),(1216,195611453197918226425913270294),(1217,3449175),(1218,2810143),(1219,1292581477405999126),(1220,3383639),(1221,3088727),(1222,10588822942266880737311),(1223,1292563332980850710),(1224,842273747780182166),(1225,1040432131183337622),(1226,9150593984536427307062),(1227,2892119),(1228,16309330098),(1229,1117015865104793657),(1230,963869287847886934),(1231,14315123807345938333762),(1232,98967590600828),(1233,17181712543),(1234,8929233033657116532769),(1235,102816149790886),(1236,129755929600175),(1237,133606502359210),(1238,19647258394225192422604814),(1239,3383631),(1240,29319698112943136232964110),(1242,133606166642866),(1243,1121524408642306150),(1244,23879015370789649801011222),(1246,26297162157928485549760526),(1247,1121520017039089872),(1248,1044962120432017583),(1249,1040432130981970062),(1250,100617327722526),(1251,102265050898493),(1252,1157548806339616832),(1254,13208413754460270542886),(1256,14508844000472858901004302),(1257,8892375592454766067885),(1258,77380403125894095123644584),(1259,140754200338616),(1260,1153054010322264240),(1261,3481969),(1262,1914091971019407408),(1263,999917328870719511),(1264,72846304000435343800713352),(1265,13557538989),(1266,83569393541151),(1269,11806208971939372072977),(1270,564567761230167837053526679702),(1271,1026938926702100680),(1272,103366643761203),(1273,999917328669425806),(1274,188022327369750),(1275,2398346976348357255190),(1276,711652310518341665),(1277,12550758446),(1278,100952906554882888905129998),(1279,1693488165703065656),(1280,13872496542762679066649),(1281,1116979576859156510),(1283,68177841561655),(1284,19647258394225192691040270),(1285,124526259304324568889884704),(1286,136351656902713),(1287,1080988169074720955),(1289,13872496542762075086873),(1290,13208332681418425950255),(1291,113810192195737),(1292,31435871654542306642878486),(1294,13893157006),(1295,1085492866602901679),(1296,596756014607177867081553363110),(1298,927803650880184337),(1301,819742001720664094),(1302,842273747646144663),(1304,1121523314097250473),(1305,255044967790932804961032200217),(1306,36572035410388216220688398),(1307,103915594293390),(1308,102816082632846),(1312,118211594543254),(1313,11437373169657520209951),(1314,132505044361386),(1317,131951059410991),(1318,12282306713),(1320,3449191),(1322,8191322758107996020886),(1323,122060220809383),(1324,68916963067816319242567830),(1325,279803768576604364068803043350),(1326,36574286156395326617550880),(1328,29319661219450040407744537),(1329,1026944424662982860),(1330,133605831123122),(1331,1121521666642092236),(1332,136351858401432),(1335,125359426871496),(1336,13872496542762007986201),(1338,240186664156269352916145717279),(1339,2914918868503589281806),(1340,37783396393906147640672288),(1341,19647221536770239666315286),(1342,8855473096552094556231),(1343,134702725243050),(1345,1094477526070509718),(1347,125359158263965),(1348,8486186851289478258712),(1349,12987016787981636993041),(1350,279807093454708262015361998880),(1351,1094496769738989718),(1352,13960339654),(1354,810742502202146832),(1355,12986944727638752886809),(1356,123617277192009961460531234),(1357,999917328870744214),(1358,13577366650333038239821),(1359,3247018815222586794006),(1360,11806997156854105505824),(1362,1288077324331507737),(1363,1094498968359362743),(1364,127007620407462),(1365,134156727935186),(1366,11806479192865420607517),(1367,1121528813870252208),(1368,4169450592853186306065),(1370,29319698144468883111936022),(1371,1026944424662892697),(1372,131949717233711),(1373,1292586425275514912),(1374,3579064711049474465806),(1375,1523776),(1377,1040449725517127830),(1378,8892357587953001930905),(1379,1099011914909311159),(1380,126457394577523),(1382,29319698112943136233275424),(1383,9445854489054595588249),(1384,1292563883072307222),(1385,1121530463808970968),(1387,26599578134303431016497166),(1388,3579064711049474465814),(1389,9445746397715199402129),(1390,13577312604388730871887),(1391,129757540212911),(1392,3247018808625517027350),(1393,3247018808627060539423),(1395,122060556353741),(1396,122408351372412926619615298),(1397,3579082725447983947798),(1398,1040453574210543766),(1402,15571149026),(1406,299615645461891771489036132384),(1407,5192893616968060929604719974219808),(1408,3514711),(1409,194065950040086),(1410,1116976278793887833),(1411,122060287959250),(1412,122059751022794),(1413,118211594543306),(1415,16443416783),(1416,4169319985712998899729),(1417,4665508870660845252996294051749920),(1418,3247018815222586794009),(1420,1116978477548707933),(1421,131956563747018),(1422,136904701657257),(1423,972886933268275348),(1424,1288077325875019807),(1429,16174915754),(1430,16175079646),(1431,15101214925),(1434,96768164479022),(1435,136901480038553),(1438,9482639882013656686742),(1439,127008090284191),(1440,8228184700714440687728),(1441,2097367),(1442,1040453574143393975),(1443,2951834874649145237521),(1444,1080949679992873053),(1445,963853891463290969),(1447,131956563607754),(1448,2434166482744992868098160277864488),(1450,999917325514956945),(1451,1116992773347090489),(1454,127243907144476693860114454),(1456,5821685454393598548673618205999129),(1457,999887088877944855),(1458,10604142622),(1459,1153045214430691488),(1460,8486186877131357364311),(1462,131956563632332),(1463,136905372786914),(1464,34155991687204313848217632),(1465,999917328870326415),(1466,132506319446221),(1467,96722920708922994317451296),(1469,931039717331005828323848421448),(1470,1035945567341568064),(1471,11806461196059701379097),(1472,9150679562278284198098),(1473,133606502359242),(1474,1012735900393213761054998544402),(1475,103375628089503363965288518),(1476,299610809352780439751368302624),(1477,123616834470152191827386402),(1480,1157558709326930095),(1481,16309223639),(1482,101167352111263),(1483,127008761258150),(1484,1121528812594897041),(1485,10551929453568162258958),(1486,1094475326912929942),(1487,11806479221453327106080),(1490,136355885252797),(1491,15054047413157149401158),(1492,999917878962102455),(1493,133056008208589),(1494,12618036865563303231567),(1496,6774572421017909044438524787998786),(1497,1974497),(1499,1089998115900416159),(1501,34155991763778151360233489),(1502,1085492868750647441),(1503,1121521666105204940),(1504,1017926229285093550),(1505,1040453574210543799),(1506,1089995918286594247),(1507,1121521666105114777),(1508,75264561580636860640370904),(1510,8929224051753341321418),(1511,133603213631631),(1512,8929070911221921120426),(1513,4192710258614144095408718211193115768867061794),(1514,4564002723181297032928555589623839),(1515,9445854495651665469621),(1516,9445854489604351516841),(1518,1153054011328692305),(1519,16309354727),(1520,11806479192864883736605),(1521,11843318655411645177888),(1522,1288059732078338073),(1523,130307027779789),(1524,34155733468823773904101398),(1525,1932097572362125344),(1526,122059751022734),(1527,12483739702),(1528,4464548965583463874585),(1529,1121529911972421813),(1530,11806479223652350337056),(1531,117269494144196338226946082),(1533,122105197422654854925770786),(1534,9150593986187239162008),(1535,127005405601937),(1536,140752522166425),(1538,8892357563210836279438),(1539,109413152407694),(1540,1044962122311000233),(1541,255042247670909137507758366745),(1542,1094501718346637516),(1543,15435874363),(1544,1040428282691272873),(1546,3209985700644520198175),(1547,67707852753721205614714937),(1548,8929151952371149709393),(1549,1026938926769234065),(1550,16644522104),(1551,8892330556458291241158),(1552,15436562534),(1553,1657454962584191024),(1554,113643491678320666228826199),(1555,571996609764109550677930729494),(1556,9445849990953465929901),(1558,1094498968359354550),(1559,1896081971361939512),(1560,133605831139506),(1561,1094498968694898870),(1562,1040432681274695830),(1563,97318390079534),(1565,15168299178),(1566,13577312602188029632529),(1567,11031603344631304355874),(1570,15503999119),(1573,8486511180284925698087),(1574,122056462246033),(1575,118209782366383),(1576,16107651184),(1577,13825065019),(1578,510087517066008461280727744544),(1579,524347),(1580,279803768576604378913216659487),(1581,927828394320977935),(1582,12322888959833724805134),(1583,13577312602188029493265),(1584,13825368142),(1585,12322933991431280402446),(1586,12617969311018801094687),(1587,279805581116675472230868787222),(1588,15101190349),(1589,12323339334091253866510),(1591,15033909344),(1592,12987070831177165439005),(1594,12617969311017995788313),(1595,12618009843414642122777),(1596,26296202859679909463449614),(1597,12322934001327489499150),(1598,1080977165501472815),(1599,108202661326189092844003375),(1600,1117015867252736089),(1601,927828388952268815),(1602,1089970077414260850),(1603,460569009612024922585177374778),(1604,999895335282401433),(1605,11812593834),(1608,810742502202261534),(1609,98967590600768),(1610,100617260753049),(1611,133606233923750),(1612,102816753819818),(1613,101716571013289),(1614,100949106403997718168330257),(1615,463043376061025054576750100511),(1616,96218878623886),(1617,1080977166776803345),(1618,1013397337601654926),(1619,9150287705671201398812),(1620,1008892086759727135),(1621,1860030081779941390),(1624,124258371461295),(1625,15504023778),(1628,102816753770665),(1629,127005405601934),(1630,127008761053359),(1633,8929233021562488823895),(1636,13577312604388730609711),(1637,132506319184045),(1640,111225640025577860217970735),(1641,127004197142558),(1642,1121528813869990061),(1643,133053390503966),(1644,9187564038826791084185),(1647,96218407903247),(1648,12483543070),(1649,134702725243055),(1650,1040450275608486038),(1651,77379665184062006355394720),(1652,1117026313418735794),(1653,7600878300365559554063),(1654,12987016787981637378080),(1655,122060220809359),(1656,927820696397815889),(1657,7600761199081552486428),(1658,113262247657500),(1659,16644980856),(1660,436899746691670033),(1661,1035941172315086919),(1662,702614872478982169),(1663,9150666051479267508390),(1664,1044962119425318983),(1665,1117019159747502185),(1666,2097311),(1667,1062973769357050028),(1668,827011653689239581708784320526),(1669,131956563345578),(1671,510087818079766573147346182200),(1672,12550799535),(1673,96768768712870),(1674,15906078861),(1675,9445818460808070693035),(1676,17181712599),(1677,9150679559526753444023),(1678,8412728729038313152669),(1679,124806650757288),(1680,8412557571359201657000),(1682,1085463728873414798),(1684,1094478076094898346),(1685,109413756493990),(1686,8412557571909225906343),(1687,102815746203699),(1688,103366957998188231465033759),(1689,12349530255),(1690,1153058407831904440),(1691,100617059385495),(1692,124257364730029),(1693,141302412222634),(1694,1040432681274720431),(1695,15503999081),(1696,6715299469142836846608),(1697,13208413754460270772262),(1699,8486430102296889712670),(1700,1704143),(1701,14362239062),(1702,127004197232670),(1703,8375664084311025746090),(1705,13577844094016550699056),(1706,810742502202212376),(1708,141302681043040),(1709,8929151952371149299727),(1710,963870386016215063),(1711,7896044219949998620695),(1712,69518842685763405895426071),(1713,1008919575892967457),(1714,74961665921321318558793817),(1716,4665464295148024026030813487562774),(1717,9150620988537844391975),(1719,279803768724178316658479456278),(1720,15975173134796753993745),(1722,12322780866295170981919),(1723,100949106358957323512569887),(1724,11437373169657520111647),(1725,9482720952853525373111),(1726,292766964819157017),(1727,1094478076094898349),(1728,1445703312832987167),(1729,309511306356250648309422874653),(1731,8412557571909225906326),(1732,122601989398551),(1733,11806425149670160719904),(1734,16443170997),(1735,8265069173412978876431),(1736,23878056036510077672480790),(1737,9445818460806795616401),(1738,9150593984536695742522),(1739,2398328957001978265617),(1740,133604018970807),(1741,8929237504268106473497),(1742,140754200338648),(1743,8486213926217247629345),(1744,1099011913835569335),(1745,13960339598),(1747,1288055334098952209),(1748,10588723865274101784601),(1749,1950102072515100703),(1750,9445854494551616856209),(1751,77380439978845446105137305),(1753,14966726829),(1754,15168258091),(1755,96218878451854),(1756,77379665184065855450980497),(1757,1121528814205984849),(1758,136905507086567),(1759,100949106403997718168084494),(1762,100617260703897),(1763,7895909108658951888924),(1765,117660294234140),(1766,633900564159114441001941958816),(1767,127005942538399),(1768,999899733328912529),(1769,12282290222),(1770,1661871696363388959),(1771,963870386419859479),(1772,124258371403944),(1773,14508844018487257410486286),(1775,55500299371676765250809424672625123375),(1776,2914797255920890150943),(1777,1040432681274704047),(1779,9445818460256570040465),(1780,103916131229862),(1781,86871888756769),(1782,12550373406),(1783,11142189240628413808657),(1785,11806461178467179749408),(1786,1035941176475836487),(1787,13892698183),(1788,102264246001680),(1790,8357145076113027251948350610014240),(1791,15200554014284338954257),(1792,102816149790862),(1793,15033327712),(1796,770036487831918451533405421600),(1797,132506319282349),(1798,711654511353274393),(1799,1860034478551072799),(1800,176473763995662),(1801,2398328957551801262094),(1802,10201489432),(1803,100949475365900790123339790),(1804,1080949679992610877),(1805,20771641845888319565664811697817518111),(1806,1094477526070108243),(1808,188030850195478),(1809,16241590296),(1810,37782510891613025818877974),(1811,16107069552),(1812,16643981427),(1813,9150593952648576835612),(1814,927827290380312637),(1817,10551893420373096783894),(1818,86441406191725022686732313),(1819,824254950418817166),(1820,824254950418858126),(1821,98967590600819),(1822,15369650290),(1824,133605965439191),(1825,9150404794861318774800),(1828,927843788423290895),(1831,123314123386407213708361757),(1832,1585388571379499040),(1833,2398346971950310744078),(1834,23878683284360877517832223),(1835,100949475365906288218857486),(1836,299615645461891771488432029721),(1837,34155069282441684479819793),(1840,136355549790305),(1841,16241868864),(1842,124258706997422),(1843,113262180851790),(1844,8929187968523784953945),(1845,1085468127255675049),(1846,1035945575864393792),(1847,85768417288256),(1848,122059347435603),(1850,136351925117048),(1851,6973693518111768363158),(1852,133605764030617),(1853,888878731603387024313852297264),(1854,8412728726839155613899),(1855,34155991687204313848086545),(1856,702645114417717281),(1857,122060287959183),(1858,2398346971400554930193),(1859,15680241426590918516753),(1860,1153058409173926040),(1863,65289816399338940839149704),(1864,124258841370826),(1865,702640711069343775),(1866,711647914283884559),(1867,136905506873497),(1868,16711950558),(1869,95662813470735),(1870,279803768724178321057532600345),(1871,111225640025575109828288529),(1873,927828394321231905),(1874,53501129086278171204247574),(1876,1085463728604979342),(1877,2066283055127843823638),(1878,8855364983771751915550),(1879,2271889873847502041422045460684834),(1880,11806425149670160793647),(1881,85770228736031),(1882,8855256894083166642233),(1883,8486322008206566809616),(1885,12359755408787904864270),(1886,86441110935733452277014553),(1887,1049434931854647462),(1888,11745443889),(1889,1288072928499589137),(1890,8855473083357954695207),(1891,20106845326120700079711506580979965986),(1893,96718677764131256539545629),(1894,195611453197918226425913270297),(1896,255039526444008785631066185753),(1898,7261716728910819203424703360581662),(1899,255041945144283810672975011862),(1900,13356171447),(1901,648586521364258831),(1903,1153054009718292653),(1906,10551893412126692392977),(1907,871584749322576784880501506073),(1908,12359674331350228451345),(1909,123314123386405014953541657),(1910,1040432681274703918),(1911,96218878623889),(1912,633898146196781235952697082016),(1913,1089933788496273439),(1914,9150422813657874776121),(1915,1116992773749678110),(1916,11812593837),(1917,1089996469250498713),(1918,16241279004),(1919,133055806062625),(1920,133051443986462),(1921,102815679758382),(1922,12483493912),(1923,1117024661197946937),(1925,1089993717652512882),(1926,133053457252380),(1928,136901480013977),(1930,15680277460337350688838),(1932,123160268111919),(1933,931005871429635980159749652510),(1935,1080950781651591198),(1936,7674741847755775393932),(1937,1360182748199043086),(1938,1121521663957368985),(1939,1080963428250910864),(1940,86441406191734919298015257),(1941,102815478431790),(1943,132503701938349),(1944,2398324453952576544793),(1945,12618117929806504124441),(1946,9150666051479267565734),(1947,1288077326546100249),(1948,1950106471769563161),(1949,7600761162795520892959),(1952,8855364983772758269967),(1953,14362001441),(1955,100617462079641),(1956,8486322015906839584791),(1957,9445746397715736297629),(1960,1860030078961049617),(1962,1094498969231777973),(1963,1523813),(1965,1080977166776803392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563793 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91614386670acd 0x1ec10b81bb0e81 0x1a7c38e82451cf6 0x68436586f91182) (w 0x634270879b0a26 0x1e8418287950f1a 0x2404b84db018e 0x8e40c6407b8f46)) (q (w 0x6ac4628a0a8343 0x1e0c0298de101f2 0xa1c0c682e501be 0x6043c381a10502) (w 0xc7430b81a702ce 0x1e743c6861f0f2a 0x28cc3c341a180f6 0xb9427089210f36))) (q (q (w 0x1d8c7158783031a 0x3c05980b90f26 0x185c0d080bf002a 0x187c3ca8097018e) (w 0x3ba0d0c07b0f3a 0x1ec3ce878d0c3e 0x23cc305897881df 0x1e8c30f87950f42)) (q (w 0x1e3406381a10ace 0x16a42d7807b0f3a 0x10cc21d83b2834f 0x1e840d381bb8c2e) (w 0x1e74063861f0f2a 0x1b44632421780f6 0x1e0c3c98189048b 0x159c3c480df07d6)))) (q (q (q (w 0xf743c680c70342 0x10ec1f5815284cf 0x1e8410b818d04ce 0x1ec3ce861f0f2a) (w 0xdc210bc0ef018e 0x9d630b84330876 0xbae371869f173d 0x1e0a182c4c111e6)) (q (w 0x159c3c48c150682 0x8b4077878d0342 0x20a1a0c0c7042e 0xe6c67981450dc2) (w 0x2b34476823701be 0x29043c88357031a 0x122c244834f19de 0x9d407780090f32))) (q (q (w 0x1ec3ce861f0f2a 0xc3421580c70f42 0x168c1a081530862 0xc1430b8097042e) (w 0x3bc10b85a304ea 0x187c3ca80970f42 0x31c0d085670f46 0x2603d879d0f1a)) (q (w 0x8b4137831d1c11 0x1e8c30f87950f42 0x31c0d085670f12 0x26403d879d0f1a) (w 0x1a7c6fe40978012 0x69a0a2c6d11312 0x25c3c689c704ce 0xfac20f8792834f))))) (q (q (q (q (w 0x2404c87a3028a 0x25e42d785a907ba 0x6842b387a1034e 0x130404b878d018e) (w 0x69c177869d12b2 0x6842b3861f0f2a 0x1ec3ce878d018e 0x329c05a8152812f)) (q (w 0x2407780970876 0x1ec3ce861f0f2a 0x1e8a004c0c70f42 0x26004879f0bf2) (w 0x342a03dcbe31251 0x7d40dc40979a72 0xd542ac8edf0b12 0x21ea063c3b7148a))) (q (q (w 0x9540e740ef96d2 0x7cc5ca82850332 0x69e48b8c5e8343 0x339a0f9c2991d99) (w 0x25a0e2c44f038a 0x234c3ae4097836e 0x103408682df10c2 0x1efc3cf8681030a)) (q (w 0x138c45480df01ba 0x10ec63841f5836e 0x11c1068948842f 0x2f9414c8ad084cf) (w 0x129c015431d813e 0x42e0858da68683 0xf1a1b8c0ab10e1 0xebe253872d14de)))) (q (q (q (w 0x22a21d9cd4910c1 0x181445443c794f2 0xf1c4798bf1089f 0x1df409682a30896) (w 0x113478643c7907a 0x119641e801f1152 0x21c42598f290f7d 0x4845a1861910c2)) (q (w 0x186c2328291101e 0x1aa2232c83d0fea 0x18240e684678c5e 0x203c0908861151a) (w 0x240c6c5829f0536 0x1194450847b9252 0x1304371869f123a 0x4b43fa888d0fb2))) (q (q (w 0x119600f82bb107a 0x1fd444687d908f5 0x228223dc83d025a 0xaec34f847b0d7a) (w 0xf641d9447b803e 0x130c1cd86bd1142 0x21c4257847b0dc6 0x4b425d84651986)) (q (w 0xf1c453883d0efa 0x119630588a88767 0x135c30381c308cd 0x9dc0b384650ce2) (w 0x1f64143829f0536 0x7c15d812d111a 0x21843fa883d0416 0xeac454429f8242)))))) (q (q (q (q (q (w 0xe943fa883d0416 0x218441e812d053e 0x324557429f8242 0x1314286839b02ce) (w 0x226c36b830d0a4e 0x14c51988c51196 0x1efc21e80a11e52 0x1af45a184b310e2)) (q (w 0x218414f88a10c36 0x20f409687f50242 0xc3c22d88a88193 0x21844388dd700a6) (w 0x12cc25884af0f7e 0x1fd4446884f0fb2 0x1df4064880f025a 0x1af4453429f907a))) (q (q (w 0xf1c45383b3053e 0x1efc5f2879e853f 0x1a5446280df01ba 0x203c14f88a11206) (w 0x229c1d9801f0192 0x1df409687f5078e 0x5ac43f40c9907a 0x484407416b8192)) (q (w 0x3b214fc83d0522 0x22fc1d5c7bf01be 0xd842a785490356 0x1a6c47789db06b2) (w 0x228414f89eb0d2a 0x1d7409487f502d6 0x6ba0b5c83d0efa 0xd4435b866f12b6)))) (q (q (q (w 0x1cc01983630382 0x26bc32081ed0716 0x27ac34a869b11de 0x1ce3fa883d0412) (w 0x1cc151867b114d 0x21fc0b588611ab6 0x1d7409487f50192 0x39c039c83d0efa)) (q (w 0x17145d988a082d7 0x32443f807302d6 0x5ae5d9887e80e7 0x3bc426a41c18192) (w 0x70431c88a0853f 0x32443f8d9b0fea 0xd8e1d5883d0efa 0x17c02187530f7d))) (q (q (w 0x4841ac8da3101e 0x82c1b188610786 0x21fc3fa81c11142 0x1cc41e877d0192) (w 0x32433d887e80e7 0x1df403982a3114e 0x5041254073907a 0x22843ae861f07a6)) (q (w 0x1fd4447820b0412 0x3a12064c073107a 0x37c3df41c185be 0x1d7416f8e8506c7) (w 0x29bc24d82db0f3e 0x129c77f8073111e 0x3b445487f5107a 0x1efc0e0879e8757))))) (q (q (q (q (w 0x134c3ae8137027a 0x3bfc45483ab1b72 0x223c0398efb094e 0x3a1209ec7f5107a) (w 0x17120e0c3610c12 0x1c4c0e0839b1a92 0x20f43fa875d098e 0x187c45088a91dfe)) (q (w 0x706079813d094e 0x1c4c1b086091ca9 0xe6c1e188611b56 0x1fd40e0814109a2) (w 0x1cc77d8eff107a 0x187c45088a9111e 0xd8c253813d0192 0x356c00e40c981da))) (q (q (w 0x313450b875d10c2 0x132c26480731df6 0x3b2c34d888f14de 0x22a4064849b0f3e) (w 0x4f430f88a10fea 0x762538eff107a 0x70600e81c10f7d 0x38cc3478099019d)) (q (w 0x2f145b64361993e 0xa41b088611522 0x231400e87bf0382 0x12643cf8ecb0d2a) (w 0x132c53784970936 0x3b445080c90992 0x3bec09e861f1152 0x1fd444784a71dfe)))) (q (q (q (w 0x147200ec073107a 0x74015887f074a 0x1fd441e820b00e6 0x22a434f8eca8193) (w 0x1fd41cd84c30dc6 0x20f400e89a510fe 0xa1c53a413d8916 0x226c58f887102de)) (q (w 0x243c19483270812 0xe5423c830b027a 0x223c33f83b9143a 0x1cc00e802b10fe) (w 0xd643fa883d0416 0x3244308121101e 0x3bf4064886100b6 0xbbc2e784c08193))) (q (q (w 0x1cdc34a86d70c2a 0x193c462849505be 0x153c06e80f90f3e 0x744d2887f0a8a) (w 0x35244308053107a 0x3b445484e30fea 0xc4c4f68870827b 0x223c2438a77061a)) (q (w 0x74015883d134a 0x226c3fa805300e6 0x32445084e30dde 0x3524430813d069e) (w 0xc4c21d8420827b 0x70405a88708383 0x26471986511306 0x21fc039889b027a))))))) (q (q (q (q (q (q (w 0x218441e801d134a 0x175209ec7f51a92 0x113c12182030326 0xa4c07a82ef05e6) (w 0x13d402980c90fb2 0x1a5432888e1027a 0x38cc46286d70a3e 0x3524430887f0fea)) (q (w 0x3d641e801d134a 0x26407a80b3101d 0xc4556424380e6 0x382c2c3879f0a0e) (w 0x32142ad8225006e 0x89c45480ed1322 0x3d4462880f0d2a 0x20f44d287f51c66))) (q (q (w 0x3244508073003a 0x90c09e8d4910c2 0x11344998e6881eb 0x2cac2828283050e) (w 0x6d42c3879f0a0e 0x156c11280371c16 0x22a40768991190a 0x21fc41e888f044e)) (q (w 0xde039801d0056 0xc161498a790609 0x22a4182843315d9 0x7401589a510fe) (w 0x2ac438883d00e6 0x22841218037101e 0xde09e80f50192 0x1e7c46284950499)))) (q (q (q (w 0x22a407680dd01f2 0xe6c1e2886100a6 0x269443f87f5006e 0x324450801d107a) (w 0x1b5c7288488806f 0x3e44a588c5069e 0x125424786a481eb 0x300209ec88d109e)) (q (w 0x229c30d8073003a 0xde06488a1006e 0x1b8c261860b1d09 0x21fc3fa88a90946) (w 0x1d7400e883d134a 0x90e1cd80c9806e 0x21fc0648d491831 0xde1218037003a))) (q (q (w 0x1cc00e802b1899 0x1e7a064c0370f7e 0xb4c16f882701b2 0x90e01b87bf107a) (w 0x1d72126c0371e01 0x130c06486e31ae2 0x1fd4126879f092a 0x20f400e89a510fe)) (q (w 0x22a412188a90736 0x285c0808da2860b 0x1a744ac84c31832 0x3243ae820905e2) (w 0x1cc41e89a50fea 0x90c18280370f7e 0x21fc126879f092a 0x2d4200ec8a9003a))))) (q (q (q (q (w 0xde0cb833b0ba2 0x1ce38486130ad9 0x2282064c2f11079 0x3c49041018446) (w 0x90e00e8197802a 0x209a126c29904e1 0xac46d7430592b6 0x29fc2f742b18c2e)) (q (w 0xcee30b81b71932 0x31d2064c2010191 0xabc14043618882 0x12bc1b8880e86c7) (w 0x21c21b8c01d1e16 0x6dc18243ab895e 0x31ec45043b3803a 0x77c1a7804307ae))) (q (q (w 0x138c4f18a3703ae 0x740af8d3917a2 0x229c67185f08773 0x1cf4219843b190a) (w 0x185c00e83a519da 0x3743f686f0878f 0x32146888ce30446 0x741e388a108fe)) (q (w 0x32121e3c4b110c2 0xf5e00e8c991936 0x17d41a185751141 0xd3c2198a7707ee) (w 0x153456f88a715c6 0x226c27181c10626 0x1b5c1dc83d7078e 0x194c462898312be)))) (q (q (q (w 0x203c07b88610ca2 0x7478583710962 0xecc253887f0c2e 0x21fc77983050756) (w 0x1cc2614343894e 0x1ce34a86d705e2 0x7410d821f1909 0xeae12a899286e3)) (q (w 0xd0e1a184b30f7d 0xece00e8d1101d9 0x7460c83a50201 0x181c31a41018706) (w 0xbc439c88a90d3a 0x74111883d1142 0xecc10083431dfe 0x75c79343b98596))) (q (q (w 0x26bc63589a8878f 0x10c39c80730a9e 0xf1c6428a39107a 0xd0c77f801d0ac6) (w 0xee40eb82cb0402 0x130a1dcc3b30202 0x256417188a902fe 0x324110869d190a)) (q (w 0x7408083b91142 0x75c16583431dfe 0x1a0427140c98766 0x32443083591962) (w 0x1ca064c01d036e 0x20f465188611ea2 0x2f443ae83d51142 0x3bfc4478371143e)))))) (q (q (q (q (q (w 0x1efc1d982010686 0x740db80c901be 0xc3c1af813c80e7 0x218460c838b19f2) (w 0x10342d080430eba 0x257c13981671242 0x2c8432886530c62 0x1cc119880f0156)) (q (w 0x8b415d83431dfe 0x6dc06f87bf0592 0x7406480dd0f3e 0x124c199813c80e7) (w 0x3bfc67c8b470d26 0x37c3df82bb0686 0xecc08080dd0f3e 0x229c22f80d28203))) (q (q (w 0x2c79888030efa 0x1d7441e840d02ce 0x90c1008eff003a 0x19c1cc40d38686) (w 0x203a09ec359064e 0x8cc64c825901a6 0x2184080875d06e2 0x1efc0398871027a)) (q (w 0x32416480df045a 0xecc1a1801d036e 0xc6c60f407381da 0x1ce039816a8193) (w 0x1032069c3b5077d 0x7d404b4101830a 0xc1441e8201003a 0x344400e407380e6)))) (q (q (q (w 0x353a00ec0ed00e6 0x25c076407383ae 0x5fe30e8dcc82d7 0xb220fac5751915) (w 0x60c0fc8d3d00e6 0x8ce11c86c480e7 0x6dc1198d371325 0x5c15b8e628467)) (q (w 0x90e11981831326 0x68c0e786cf1925 0x325c2708235197a 0x398c1218183106e) (w 0x318a119c7e30466 0x8d450f41a7834e 0x388a121cd3d1bc6 0x303212cc7771c82))) (q (q (w 0x72171c4e10dde 0x36c4fc42b7856e 0x72182c4530eea 0x30345c9431b9862) (w 0xd0e182876c8667 0xd7e3a480491001 0xdc63af804910c5 0x2ad21d9c6c10719)) (q (w 0x7ba1dcc313074e 0x18c40b48d79031e 0x63e32986750ca2 0xefe6eb809f04b1) (w 0xe520e4c4f30391 0x16b400e43958782 0xf1e1ee84db0b36 0xb3a1eac0491c2d))))) (q (q (q (q (w 0x19c50e42cf8752 0x20fa1ebc5a10032 0x263c77243f78aba 0x287c11b8cf68813) (w 0x2ac2227cd111126 0x20fc08b8b110fc2 0x1f04431844f1146 0x1640db83d70ebe)) (q (w 0x45c72943d780c6 0x1f046458201107e 0xf5c16482cb0086 0x18c02c875f036e) (w 0x26d426d815487af 0xf3c1f48a65068a 0x20fc41d83c90786 0x187423580a4889f))) (q (q (w 0xb46f5810904ca 0x3cec4174453820e 0x424052802c88b7 0x29608382651bd6) (w 0x99408383c90495 0xb405284631bd6 0xf0c5f640a58212 0x61c5be424b8c2e)) (q (w 0x1ff404c82e51506 0x10cc632841d083e 0xfac1e48f4309a2 0x118e08383dd07d2) (w 0xe6c1e78345070d 0x173c5e9856c88cb 0x9cc146829703ce 0x2ac52180fd0842)))) (q (q (q (w 0x113c11682390ffa 0x23844c18a510e12 0x1aec4d7891d0d1a 0x12241a784650d82) (w 0xf3c1f783e9068a 0x185c268839b0792 0x92c41d882d0f96 0xa40ec40fd804e)) (q (w 0xa6264849914de 0x1b3441c84db1e29 0x34542318b830a8a 0xd1403e8b2f06ae) (w 0x3f423484cd156e 0xa40108e791e86 0x2054013824b08b6 0x4347598c571076))) (q (q (w 0x37ac1328107072e 0xb400486170212 0x3342014c0a508a6 0x23844ed8f1b0c02) (w 0x82c17686990d36 0x33840bb8349007e 0x1ef46f584370f76 0x1eb416f84530f82)) (q (w 0x29400480290f86 0x187c396827a8053 0x99408383ae814b 0xb4014861f0212) (w 0x30147ad82fc8053 0x28471c876d173a 0x20b43e5858f0132 0x20bc2578831106e)))))))) (q (q (q (q (q (q (q (w 0x484736802715c2 0x1eb425788331062 0x8cc41c803f0052 0x36dc0a340fd9e32) (w 0xd2c0138c9312c2 0x17d42de830b0a6e 0x1db45eb82af0be2 0x10cc21d843d107e)) (q (w 0x185c78c803f01fa 0x12bc4198831106e 0x34e40b24147894e 0x20e400f84e1159e) (w 0x1ff4055883708ee 0x185c17384af1062 0xacc39585f482ef 0x5dc3a68db71926))) (q (q (w 0xb9c2588027105e 0x1db401581778c2e 0x10cc21d843d107e 0x51c01484a71066) (w 0x7663d684af1062 0x2b8418688eb1cd9 0x79e25788310e56 0x20dc6028f5b15b1)) (q (w 0x1704185424b8962 0x3d6c1ee8de71556 0x2b6454f874d1cda 0x79c125869315c2) (w 0x20bc01388370c2e 0x79e25788310962 0x231436b8e6f0981 0x20bc0f3803f1c66)))) (q (q (q (w 0x1ff405581d90962 0xa42538833028e 0x51e25788310f5a 0x28cc2ac8b831071) (w 0xac52d876d1076 0x20cc41887ad007e 0xcc20ecc82f095e 0x2b643a68f5b0446)) (q (w 0xd5c41781d90d26 0x3f43fe80ab0962 0x12bc41981471062 0x14e207ec0290f5a) (w 0xabc2fa872b180a 0x9c1ab817702e2 0x185c1738301106e 0x10f441f876d0056))) (q (q (w 0x20cc07e84330876 0x12bc41887ad0052 0x59207ec4a7028e 0x1eaa0a3c21f0436) (w 0x5de3d687c31282 0x1cfa0ecc0a11cb5 0x1d920f3c7430226 0x4a60f38129022e)) (q (w 0x5340a7814b0329 0x3ccc70e8a70829f 0x7479c86d10e4e 0x5560aa883a832b) (w 0x79e41286cb1045 0x92e5c085c11555 0x3b92132c21d1a25 0x7213dc3a712ce))))) (q (q (q (q (w 0xfac00e42979356 0x8d611a801c8567 0x7211bc2370039 0x169c00e43498b82) (w 0xe5e2d2801c8697 0x721e7c5a90039 0x168c00e43eb89c2 0xfa61f4801c87df)) (q (w 0x7211cc2390039 0x242400e44378b7a 0x116e2c784e2889f 0x72231caa70039) (w 0x2e0400e44659506 0x11ee475801c88cf 0x2f2223fca650039 0x163c5db44a58b1e))) (q (q (w 0x13262c78bcc898f 0x72265cbd70039 0x163c5d544d38cce 0x13863f7801c89af) (w 0x7202ac58f00a9 0x163c11f44e39866 0x13de606801c847f 0x72282c9070039)) (q (w 0x33a400e45099a36 0x14de5ef801c8a3b 0x7229ccb930039 0x2b1c00e453d8fe2) (w 0x1576694801c8aaf 0x722b3cda10039 0x30b400e456997e6 0x16065c8801c8af7)))) (q (q (q (w 0x722c2cd7f0039 0x36f400e459b9af6 0x167e2c78bd08b3b 0x3b22d1caab0039) (w 0x390400e40ed8b1e 0x169e2c78cd68b4b 0x1a0a2d4c5cb0039 0x244c00e45ab8b1e)) (q (w 0xc7e18f801c8b5b 0x72203c58f080d 0x325c00e45b79eaa 0xb96172801c8b7b) (w 0x722dfce970039 0x266400e45c1979e 0x172e6cc801c8b8b 0x722e7c6d90039))) (q (q (w 0x5d400e417182e2 0x7760ee801c82eb 0x721a2c3450039 0x163c129409b8136) (w 0x9e013801c84a7 0x722e8ca8f0039 0xcd400e43e787ce 0x7a60f4801c866b)) (q (w 0x5aa25fc4bf0039 0x90c00e416b8b1e 0x163e4da801c8487 0x72171c2e30039) (w 0xb9c00e43338666 0x176e5ce801c85cf 0x72014c0290039 0x92c00e40fd81fa)))))) (q (q (q (q (q (w 0x92e45a8f22803b 0x36e22eece430e99 0x13642684337866e 0x13661f782c889a3) (w 0x15aa2efcb051105 0x2b3219cc56d0672 0xdcc01f45e1874a 0x17961808bfc8bc7)) (q (w 0x100e24484030991 0x179e71a843d1575 0x1ff408687f70f51 0x3745f745e98f12) (w 0x13422f4c5e90bd7 0x14445b845ed8936 0x17de1f580968be7 0x11b21fec3fd107d))) (q (q (w 0x33f4419446d825a 0x22d2236c34308da 0x2eb2303c1e5189a 0x26241d2808d07ea) (w 0x18461ab85ac87eb 0x231436b8c711025 0x65c40087df1c66 0x16b42f4809906b2)) (q (w 0x1ea406e87890866 0x1844531880501be 0x29da308c5391012 0x200449087df19d6) (w 0x18442188a41061a 0xd3c2f480df0f52 0xacc52b84bf0b5a 0x1f7a308cbef095e)))) (q (q (q (w 0x1b24675835f081a 0x1ea440085e9061a 0x1ea452b8aeb13be 0xacc2578bef01be) (w 0x115440283a50916 0x10cc40088090c22 0x1f7a309c80d0bd2 0x295c3a48ceb1d52)) (q (w 0x1ea467c80f9097e 0x12bc40086130fee 0x1304371891d0566 0x17a44048455100a) (w 0x184e308848b0866 0x22e425784bf0425 0x14e430986111012 0x184637f8b7a8427))) (q (q (w 0x33c44db8d931149 0x13b465946138736 0x2b4c13081648c2b 0x1896110821d0a42) (w 0x185415682a902c9 0x271c16a88408c57 0x18d63028b8885ab 0x8242c383d31529)) (q (w 0x5840ae81630402 0x82c44584f109de 0x18ee0e181ae8c73 0xa1c2dc861d13ad) (w 0x16e60b0815d02c6 0x1874744846b1b39 0x144c73d823c8c83 0x2db442d8537110e))))) (q (q (q (q (w 0xfc31c8b2d1116 0x16e43208adf1126 0x14f42ab899d1012 0x129c4d08e3b0422) (w 0x13bc18484f309da 0x58c0ae8c9309e2 0x37c3dc45b982c2 0x221c105896500a6)) (q (w 0x2674404803f074a 0x155c56f885b0a6e 0x38ec1088b6d0a7a 0x13bc18484f309da) (w 0x58c0ae8c9309e2 0x222c2dc887902c2 0x5740b18e3a8613 0x25fc20e44ef82c2))) (q (q (w 0xc4c4498d65127e 0xfc42d86bd02de 0x2b7c19f899d0902 0x155c404853d1bb2) (w 0x38f411683dd0422 0x185444384ef0b8a 0x13c427984ed0612 0x5840b1815d1926)) (q (w 0x26449d415d8b72 0x58e09f8f4a82c3 0x1762108c4a715b5 0x25ec45543099316) (w 0xb5616a8376867f 0xdde00780171439 0xc3421284230009 0x2752212c3dd0132)))) (q (q (q (w 0x16c419f44818ab6 0x1322276c5d50bb2 0xc2a264c30706ae 0x574476430b82ba) (w 0x13c60ae897489df 0x298a279c15d1265 0x5744f7453d82ba 0x16c60ae89148aaf)) (q (w 0x2ada2dcc15d14cd 0x57423345c582ba 0x5960ae816488cf 0x2efa252c15d0949) (w 0x57445c461582ba 0x19060ae8a868c73 0x1382325c15d178d 0x57402a44e182ba))) (q (q (w 0x13de0ae84f680ab 0x25ba1e4c15d0791 0x5741fd465582ba 0x19760ae8d2087f7) (w 0x2962331c15d1a59 0x5746c3466782ba 0x12860ae84a08cef 0xe422d2c15d0b49)) (q (w 0x57473e439182ba 0xc7e0ae831e8d03 0x3472341c15d14dd 0x574602468582ba) (w 0x1a860ae8f248d1f 0x2b12352c15d1779 0x5740e746a782ba 0x1aa60ae8c1a839f))))))) (q (q (q (q (q (q (w 0x6a2359c15d1441 0x57450f41a982ba 0xef60ae83bc8d6b 0x94a1a2c15d0689) (w 0x5740d0425382ba 0x9e60ae82788343 0xac21d7c15d075d 0x5740f442b182ba)) (q (w 0x11e60ae847883d3 0xcda0e2c15d0389 0x574199433782ba 0x51e0ae81468667) (w 0x5fa052c15d0149 0x57400e417f82ba 0x90e0ae8242803b 0x1152171c15d05c5))) (q (q (w 0x574312445582ba 0x936051824c82bb 0xbba1cbc5af072d 0x198c13b46259532) (w 0x38820afc15f0552 0x3392331c8450156 0x46c416437786ee 0x304468b8c088d6f)) (q (w 0xe2235cc6170a56 0x1a5402483a7135e 0x80411182f10e9e 0x21121c4c2f705ea) (w 0xbd44de86bf895e 0x10c65d46c585f2 0x210c16983890d8a 0x214c41686b70962)))) (q (q (q (w 0xe2406e88168713 0x23943684389908e 0x1b3e05589f50d8b 0xe243c7810f0d7e) (w 0x3aec3b7410f908e 0x1f9401580531aea 0x211c2588843021e 0x2cb425382f705ea)) (q (w 0x332c26e81c8821f 0xacc1f585a30b1e 0x205a0e4c8530bf2 0x242c36843898bf6) (w 0x724367884489bb 0x43e08788470d6e 0xcca0e4c5fb10a5 0x214a199c3eb0dde))) (q (q (w 0x1ade199858f8bf2 0x59c23f8b970615 0xa4c5218d79045a 0x16744168b7510a2) (w 0x35d4421858f07d6 0x1b44366868d12be 0x1adc42280ab1c42 0xbdc17a810f0fca)) (q (w 0x16f4351834a821f 0xda42eb85110b5e 0x1b444c4868d0e3a 0x211c149843b083a) (w 0x1af430f882d10a2 0xfac17c82f50c32 0x43c3d788450966 0x14e2087c58f0666))))) (q (q (q (q (w 0x3741c4447f8866 0x11fc429844d0f1e 0x167630f8847105a 0x205c17681d30fc9) (w 0x17ec302816702de 0x175c17d82f50a06 0x262434f890d0e3a 0x10ec20e86d10d9a)) (q (w 0xa4c2fc859d108a 0x20b4428884710a6 0xbe417a861b0c3e 0x18620e9c10f1096) (w 0xfea351c1d30972 0x7a64908da303d2 0x1843a781171059 0x35e40b38b2103d2))) (q (q (w 0x3884368891d0d1a 0x211435187af0156 0x14446c9874e83d3 0xe1c27e80490736) (w 0x1b344af890d071e 0xbdc17a80ab1c42 0x212c42281d305f6 0x72440b46a3821e)) (q (w 0x59c02189210393 0x257c138838f0d6f 0x388436886cd0d1a 0x140a35fc2f705ea) (w 0x257c486838f0d6e 0xbec17b82f50d9a 0xb9c10c868e8d6f 0x3294423843b10a2)))) (q (q (q (w 0x1adc20e80630866 0xe2210cc2f505f2 0x1a9a1c4c853134e 0x4bc3c78847095a) (w 0x20b43a782f30246 0x59c1c482010446 0x1aec34f8a510a06 0x8641cd83870d82)) (q (w 0x1afc04c80a30ede 0x7a442186a30f5e 0xbec17b82f5108a 0x28e0e9810f1096) (w 0x28a0f4c01f10a1 0x28e2c781d31686 0x1d3c06f80470f5d 0xe6c1c38843078a))) (q (q (w 0x1eba023c2f705ea 0x210c6ba821981be 0xbd402180471b46 0x2ac10c438985ee) (w 0x11e422d85d1108a 0x12c41ac8a450a9a 0xe3c0f888430356 0x1bdc4b182f70712)) (q (w 0x1a340e482710132 0xbec28186f90c6e 0x28c3f2816f05ea 0x368a051c10f1096) (w 0x258c0f88043008e 0x140c37c86f70c6e 0x212c17d82f502de 0x74c2fa4047821e)))))) (q (q (q (q (q (w 0x8660db8a450c96 0xc2c22d84370be1 0x6dc0fa853115be 0x21443b7864b0432) (w 0x291441682930522 0x11c3f281b70433 0x28c14381d3021e 0x1dbc32585f4808f)) (q (w 0x20b4149829110a2 0xa1c0e985830ab2 0xe9c42343898146 0xe1c428876f11c6) (w 0x258c149829114fe 0x1bdc416874f1a3e 0x874110822315be 0x144464581f509fa))) (q (q (w 0xa1c17d82f705ea 0x7d60db810f1096 0x140c1358b431c41 0xe6c1c386bb14a2) (w 0xbd435b81f50712 0x28c0e982fb05ee 0x1eba0fac10f1096 0x1bdc4b18d751a0a)) (q (w 0x7d43f2816f0a06 0xbdc17a80471086 0x74c087884b05f6 0xe26149882c808f) (w 0x4d418a8b631c41 0xa4441640b18162 0x1ebc3a780b10ede 0xe3c6ba80430096)))) (q (q (q (w 0x1bdc580896305ee 0xbec3f2816f0a06 0x2c6087884b05ea 0x186209ac38910a1) (w 0x375c710431583a6 0xc5425c84af00f2 0x1bdc58080b11086 0xbd43f2816f0a06)) (q (w 0x43c425826905f6 0x86442140798146 0x11c0d5807903ea 0x28c14381d3021e) (w 0x11e0518135003e 0x1e617d82f51429 0x211a051c9f1127d 0x45c08d874f0352))) (q (q (w 0x41c41687af08a6 0x198c1bb88428163 0x26bc17b82f51aea 0x230403c884b1312) (w 0x1c5c76584330d2a 0x3a6442380dd0f1e 0x214c023884d0416 0x1f943d7882d0162)) (q (w 0xf3402989bc80f3 0xd0425388451086 0xbd403c84af0962 0x1f9406f87af05f2) (w 0xb2c0d580a280f3 0x18dc3468eb11246 0x5bc36586f90d3e 0x213410582fb05ea))))) (q (q (q (q (w 0x18fa087c293008e 0x16f4313851104a2 0x1f34424816702d2 0x354a09ac047109a) (w 0x82c051868913b6 0x153c1f58047109a 0x1f94087884b052e 0x6bc2a78669026a)) (q (w 0xc0d581bf052e 0x11c426820b0576 0x1f94087884b0526 0x34fc2ea40038596) (w 0x9b4116834b0b5e 0x28e31888e107d6 0x16f4288860f10a5 0x238438480a302ce))) (q (q (w 0x11c426867311de 0x9bc061876e826b 0xd2c212822d01aa 0x17642d784330b46) (w 0x238431889830baa 0x30e08383eb04d2 0xe6c03780830e9d 0x68c061870b0ade)) (q (w 0x33fc228851101a2 0x59c02182b70b7a 0xc09a81eb03da 0xa4c023884d0416) (w 0x2144087884b07d6 0x30a001c1070fca 0x16f4228851101a2 0x1a640518167056e)))) (q (q (q (w 0x2134105800305da 0x212c1f58293008e 0xe3f28851021e 0x17542b5860110a5) (w 0x34fc4288047109a 0x1a6434d88e113b6 0x212c1f5800305e6 0x1e44288293021e)) (q (w 0x11c426882d0416 0xe0e4858f0fca 0x1e617c82f50aa9 0x28e25a813d0005) (w 0x2c82061c0df0391 0x1d3a087c7af0162 0x2c84490811900c2 0x7c08784ab108e))) (q (q (w 0x1b2c281885102ce 0x1b44366891d121a 0x211406187af0cc6 0xc17d82f50146) (w 0x186023884d1096 0x198c71081610f5d 0xa41b940a38006 0x1b2c37c80dd0d3e)) (q (w 0x3a6441688510526 0x11c42682fb05ea 0x212c254800301be 0x43e22d80968187) (w 0x30e00180470186 0x2c42dd826b06e5 0xc4908043105a 0x22dc360869f0f5e))))))))) (q (q (q (q (q (q (q (q (w 0xbd4023884d05ee 0x1b2c281885102ce 0x211c45b86bb14a2 0xbd406f80c3095e) (w 0x213442582fb05ee 0x7240308843008e 0xea4051874e8163 0x2c0445b8387108e)) (q (w 0x213417b82f512c6 0x2c40308843008e 0x198c03187ae8147 0x10c1c786bb1306) (w 0x210c00182f71242 0x59c05881c900c2 0xbec05186f70a06 0x722030c84b05ea))) (q (q (w 0x163c00180470bee 0x34c29e400380c2 0xfac2fb84e2808f 0xfac23181c880c3) (w 0x25b2051c0030ffe 0x172c18580b186ae 0xfac0c382b7172e 0x28c1f480030ffe)) (q (w 0x30e1f585528147 0x1ffc0518b2d1d32 0xbc2051c4a70006 0x37c16582010052) (w 0x6dc2ae8c8b01ba 0x1be434f85fb102e 0x3a6442888530d96 0xbec17a8b2d109a)))) (q (q (q (w 0x129c00187ff105a 0x3742069c0a31096 0x35d43a787af0272 0x4842b788430752) (w 0x1bdc46089630e12 0xbdc17a86cb0a26 0x82c42584a705f6 0x1f9400187ff105a)) (q (w 0x4d433d8850826b 0x2132051c0a301a6 0x28e25380a3165a 0x1dbc428809906c5) (w 0x260c21e843b1c42 0x22dc1d286bb0cf2 0x1ffc17c82f705ea 0xb92069c8450006))) (q (q (w 0x8e406988430962 0x28c42380030ffe 0x19e421d81e881a7 0xbe417b82f5074a) (w 0x4d40908842826b 0x211c00187ff01a6 0x34e42688450146 0x10cc3b7812d0bc1)) (q (w 0xbdc17a85390b7e 0x34c0518847105a 0x2d144254135909a 0x294409a88510d96) (w 0xbdc17a88b70d76 0x211c00187ff05f6 0xacc257884d0146 0xd64585413581a6))))) (q (q (q (q (w 0x210c069813d8566 0x167457f40d3826a 0x1dbc1cd82a30a7e 0x13bc5668851066a) (w 0xd5c42184330c2a 0xbdc17a83590a72 0x46c06982b3095e 0x28c423882d0f5e)) (q (w 0x127c07041358b5a 0x295c05f84650cce 0xacc25780030ffe 0x11344294135826a) (w 0x10cc76c878f050e 0x2f42e8843101b6 0x20b425782b3026a 0x28c42380030ffe))) (q (q (w 0xaf410b878e826b 0x2dfc3b78c4d01b6 0x1b5c06f881705a6 0x1e436889890d3e) (w 0x20b435e885110a6 0x211425980a3108e 0x71a0b0c0d3026a 0x34a0d1c079132e)) (q (w 0x2844dc41c98d7a 0xbd43f283410ede 0x74e258884305ee 0x1dba0f4c3eb12a9) (w 0x1adc20e843d1e22 0xbe417a81e91096 0x7240e984b11086 0xc3ff882d0236)))) (q (q (q (w 0x1ebc06980a3108e 0x72609a884502c2 0x10ec416814510a5 0x210a0a2c0790346) (w 0x212c35b81a39a92 0x34c0a282870486 0x1b5c47b839b0236 0x211421d80791312)) (q (w 0x211c0b087af026a 0xc3ff882d0146 0x1f946ba81a28007 0x1b5c47b839b0006) (w 0x1e4366898912be 0x211417b82f50876 0x20b40b087af026a 0x2142001c0a3108e))) (q (q (w 0x1422001c0030392 0x163c00140799a9e 0xbcc66f80fa8007 0x1832051c69f123a) (w 0x164452e40d38d06 0x961d28513004a 0x2474983370211 0x43407984a701ba)) (q (w 0x56400c8cfe826b 0x16220a2c3eb0ac2 0x5ec0b241618d4a 0x1dc479b885482f7) (w 0x72612788248347 0xa1c13f8a2d0505 0x7e402182011c26 0x79411981b71242)))))) (q (q (q (q (q (w 0x144474341d38306 0xc34761850d0ca6 0x74c62a8e671bf2 0x17f407982330306) (w 0x3b20f4c1e50242 0x17f40e481e9021e 0x7a673b82c8821f 0x1acc73581971342)) (q (w 0x2b7c0ed85f9021e 0x43e0c081b703f2 0x7e4087822302d5 0x116c0768181036e) (w 0x43c0e980ec821f 0x13cc31e8676821f 0x204c3c080bf1db2 0x5ae14382930546))) (q (q (w 0x26840edc5c30615 0x116c2998e0b0dde 0x148420085f10bea 0x7ae2fc80ed0c36) (w 0x542ab85290a19 0x7d6583832b15da 0x28d43288593185d 0xa6406e8e0d01f2)) (q (w 0x17e43e180ed1c52 0xc5c5d842179c2a 0x197c32986af12be 0xe942248445129a) (w 0x85c4db8e991106 0x2254257841706b6 0x10cc1bb886509ea 0x144470a85f90f86)))) (q (q (q (w 0x17b470642178006 0x2d7432880fb020e 0x2aa471485df0532 0x14c10b830b0a5a) (w 0x143401f8e150a22 0x204c04c8197016a 0x2bb41f280150f86 0x2c1c1958b3f1786)) (q (w 0xddc43280ed095e 0x210210bc5f90866 0x352210cce1509f2 0x90e5b683591d22) (w 0x41c3b080211d1d 0x2f9407c810b0f02 0x3a0c790410b8f46 0xdbc3b0837f085e))) (q (q (w 0x6ac100820d0a96 0x194c33a81f103de 0x10cc25783070216 0x85c44f816f08b6) (w 0xc84185420d8bf2 0x834215842f07ca 0x14c7138433095e 0xfc2fc824310ca)) (q (w 0x3b410b845b012e 0x9ae243842a841b 0x37421984af041a 0x17e407680df0f86) (w 0x83405a8218841b 0xfc0b780df0f86 0x116c0768e27012e 0x17e44098217113e))))) (q (q (q (q (w 0x38a414381ea841b 0x219470681f31302 0xfc50e8e1502de 0x65c00b800f016a) (w 0x85c44f84330132 0x3b406f87c301ba 0x10a453b41eb8bf2 0x6ac2a6834f090e)) (q (w 0x3e4329867503e2 0x32c20f9c16f00a6 0x187c0e2421984d6 0xe420e2c1071952) (w 0xc9c1ac842d07ca 0xfc0e281f310ca 0x37c3e181eb0432 0x10cc07684af01ba))) (q (q (w 0x1bbc2fc8813113e 0x130a0e2c21708b6 0x46c42041eb873a 0x7160e2820c83e7) (w 0xa1c3778ab91c25 0xfc76c830b00a6 0x2c1c087842f07ca 0x1f0c08680bf1752)) (q (w 0x219406e80df0f46 0x116c0e281211082 0x3b42578433042e 0x3a45bb41c58bf2) (w 0x18ba074c8411572 0x16cc101820d840e 0x194447085d71c26 0x1304727816b01f2)))) (q (q (q (w 0x1af44418e290a3e 0x1a5436b80e9165a 0x3e432988c50cea 0x2fc087803f00a6) (w 0x37c3d187c3021a 0x22543ee84af01ba 0x219442080ed038a 0x3a600185f90242)) (q (w 0x3af2087c3570615 0x220a0b5c1131b52 0x3b42fc811b026a 0x164c4708a12826b) (w 0x3af451a82178ca2 0x1fe470a8e2900a6 0x14f42778615007e 0x295c6778b071242))) (q (q (w 0x71425780dd090e 0x21941ab80e91026 0x3b406f87c306b2 0x1b1c2ab42198bf2) (w 0x34bc434426b960e 0x21040b5c05302d6 0x65c05d803f0f86 0x19fc2178e1510ca)) (q (w 0xf9418583210d8e 0x3a44098b071d06 0xaf625780ed0bf2 0x1f0c5f282170639) (w 0x17e406e80df0f46 0x3854714821781da 0x71415e84ef0c2a 0xaf62fc80e91026))))))) (q (q (q (q (q (q (w 0x14c2b68ec1007d 0xe9436e8abd13b6 0x1f0c44187f919da 0x2d45768ac885db) (w 0x38a410b878108b2 0x352443282ed137e 0xdf471380dd01be 0x204c0e28b2b06de)) (q (w 0x15242a785f901d2 0xaf425780ed0432 0xaf606f80ec8433 0x327c22d837710c9) (w 0x21047598e27141e 0x6dc01f86150d7a 0x3742fc82bd0f86 0x12bc10c80ed058e))) (q (q (w 0x1e04277826a85db 0x7141768e29042e 0x17e425780e91026 0x383464f8840842f) (w 0x6dc01f80b51c2a 0x17e43e1821901da 0x23a444f42ed9c4e 0x14c1768aed0216)) (q (w 0xfc0d580e91026 0x86407684af036e 0x17e43e18217060e 0x219406e82c70d7a) (w 0x8640768e8313e6 0x3b406f85f9095e 0x10c2d888648217 0x23bc4ac81ed19da)))) (q (q (q (w 0x4b448186950d3a 0x116c19588411572 0x6ac0748813038a 0xc1c07681b7007e) (w 0x38542fc80551106 0x1af4713810b08be 0x4b62578219042e 0x23ec0848dd50f85)) (q (w 0x153c06e80df1082 0x4b412188650a8a 0x117c44186bd1c4e 0x6dc01f810b00aa) (w 0x86407685f9095e 0x42e13387c280ab 0x1a1c33985931201 0x1f0a096c29303e2))) (q (q (w 0x7140968053057a 0xfc0d580e91026 0x38a40768219036e 0x4b62fc884100aa) (w 0xb82133c0531bd9 0x130428f8df31c9e 0x220c06f87c3026a 0x9042c4862f0c3e)) (q (w 0x14ac3b08d1f0d4a 0x80455c82090406 0x18dc4ac826703da 0x176439387250d3e) (w 0x143428785110a82 0x5a40b7889f0656 0x1f742fe812d02ce 0x6d40d581c5112a))))) (q (q (q (q (w 0x86407681b7007e 0x21041498217060e 0x38a42fc80e91026 0x389a02ac00300aa) (w 0x1943b089350216 0xe643548391076a 0x15443283271a92 0x17e42578217060e)) (q (w 0x8640db803f0356 0x13bc0fa405581da 0x3af40b78781113e 0x14c31b891d03e2) (w 0x143c44f406590ca 0x1e02085c16702de 0x42c495809f09e6 0x194360838f061a))) (q (q (w 0x7142578c591c4e 0xd3c0d580e91026 0xfc029854306ae 0x21940768219036e) (w 0x7cc2fc805506b2 0x14f413540658bf2 0x5a60898840825b 0x24ac4dc830d0215)) (q (w 0x4b470a83bf02d2 0x204c25780651106 0xd5c1a781ab01d2 0xfc02980f30a86) (w 0x21940768219036e 0x37b42fc805506b2 0x11d202ac5f901da 0x199a032c42b0816)))) (q (q (q (w 0x14cc29b40e98aae 0x1d3408887ac8217 0x1432088c1290eda 0x14bc156817d1a56) (w 0x4b610f803e8253 0x6dc2278ebf0be9 0x5f60ac86171972 0xd2a0e2c3eb0a39)) (q (w 0x59c1f585bd13fe 0x23841378271045a 0xacc21841f58c62 0x5ea10bc4af0656) (w 0x144c0d3415f82be 0x69e6d98ef882f7 0x52c0a883cb0fa9 0x12ec0d3802a8433))) (q (q (w 0x5f60be8164843f 0x185c173821f003e 0x87e21984bb0056 0x992077c0ef10d9) (w 0x129c63742418302 0x9ae1f5838084cf 0xfe2137c48d1139 0x26bc48e86d711b6)) (q (w 0x317413742bd8d82 0xb8621d82fc84df 0x1241b887590e8a 0x2eea176c00304de) (w 0x217c21d8513144a 0xbb442e875110c6 0x1bec2578551057a 0x12c425387d30966)))))) (q (q (q (q (q (w 0x1f043d282e085db 0x154417687bb0122 0x1f4c25986fb095e 0x9ac00184a70962) (w 0x9ae13384a70056 0x399c13780491bf1 0x1a4c3ad42e18b4e 0x2704336823285db)) (q (w 0x318c5cd830d05b2 0x276c1768df90092 0x131437186dd123a 0xb842d385ab03ca) (w 0xb662a886fb0fa6 0x2004119832f041d 0x2ac053869f0c46 0x2af456c86e3008a))) (q (q (w 0x218c42f843b1516 0x21643e788190ea2 0x169c15e82e105b2 0x12cc37d84af0aa2) (w 0x1f4c133802b03ca 0x9ac00184a70962 0x1d7c58c8cf8808b 0x83e13384b30f82)) (q (w 0xc345f78183056d 0x2e6c137838d01da 0x1b5c4d786e3123a 0xa92135c43b098a) (w 0x1eea135c26b0092 0x169c3d28cd305fa 0x1bec001843b04d6 0x99c253802b0966)))) (q (q (q (w 0x83e2578551041e 0x99c10783a70549 0x9042ed833c841f 0x2ac40081cb1cce) (w 0xac25785510132 0x9062588091094e 0x3dc46286d70de1 0x11425386fb0482)) (q (w 0x12c410784b30122 0x7c257855104ce 0x2f640ce8276808b 0xcac15b419d855a) (w 0x64a00ac217002a 0x83e101819384a2 0x932120c993007d 0x231c5cd426782de))) (q (q (w 0xc38d426b9be6 0xaf6001862c84df 0x1aaa16cc00305fd 0xc4cf42e18006) (w 0xbd600186ac85db 0x146a17bc0031709 0xc57442f98006 0xbfe0018e4e85f7)) (q (w 0x3baa046c0030119 0xc0c843078006 0x74600181d08323 0x2b217ec00305f9) (w 0xc01e40ad8006 0xde0018036807b 0x1302001c00307e9 0x191436b80c501ca))))) (q (q (q (q (w 0x35f45f28651118a 0x31608d8291013e 0x39611c80bf0509 0x16fc783844d1149) (w 0x3743ce80c50ef6 0x14e4219887d1076 0xacc52b80e5101a 0x37c3de40c5895e)) (q (w 0x1742062c5a5018a 0x12dc5aa40e5895e 0xc5e30f83ae862b 0xcda01bc4e7006d) (w 0x46413d431d894e 0x9ee07983be8233 0x3422190c1150bcd 0x10f451943278706))) (q (q (w 0xa7e30f829e8657 0xcbe49a84191bd5 0x23f219ac53b13a5 0x72c1cd83a51682) (w 0x1f7404c82fd0bb6 0x59219bc2bb0bfa 0x31445a080eb1e8e 0xcdc55a839b074a)) (q (w 0x12bc2a884a71106 0xbf2075c2bb0682 0x1f742fe80eb19e2 0xaec257855110ca) (w 0x25ec3c084a71106 0x129c14388410546 0xe1421040eb895e 0x2d840f180fb1312)))) (q (q (q (w 0x78e1cd80a11156 0x21941d288a5003e 0x2d2c420811b0c2e 0x28456c85510f02) (w 0xaec2a887811696 0xd0219bc8410236 0x3a94286433d9e22 0xc4c45289b7155e)) (q (w 0x296c589839b061a 0x2d2c08a83211196 0xfc01580530f02 0x1f0c40980ab1106) (w 0x24b412e434190ea 0x13d40f986170c26 0xd2c4968cec8697 0x1b521a5c1f310ca))) (q (q (w 0x2d2c1a5835b99f6 0xd2e3e188750f02 0x322a1b1c4dd0841 0x116c04b81b70446) (w 0x11dc3b08ae3043e 0x21940f9889f19f6 0x38ea1b7c8130156 0x17c42838a7f1dde)) (q (w 0x21041b982870bea 0x308a1b8c1b7159e 0xd3c64589a90402 0x1a541b88e95064e) (w 0x194c46289db12be 0x25c59085f7036e 0xd040f9834b0c2e 0xe9443a87c31026)))))))) (q (q (q (q (q (w 0xc9e4328883114a 0x149c797833b1341 0xd2c30b8acf064e 0x220c40988650682) (w 0xcee67688a4864f 0x6dc4628b2b0dae 0x1f0c25788751642 0x220c25888650966)) (q (w 0xc9c219864b094e 0xd040f9834b06de 0x12bc43a8813003e 0x12c443284b30f86) (w 0xcea193c4a71106 0x18ac0518f2f0dc6 0x21940c18277050e 0x21d4050835b1082))) (q (q (w 0x26846c687ec8677 0x2c4c09486df0c56 0xc8452d839b114a 0x284415833b007e) (w 0x27943c08b4b066e 0x12bc43a8327067a 0x12c443284b30f86 0x2292094c4a71106)) (q (w 0x2841908a5b03c6 0x185c01f802b0f02 0x220c08d833f10ea 0x1b8c0c180a2864f) (w 0x46c2e6825d19f6 0x72212ec0a11082 0xa8c12e83a503c6 0x21d430b8781066e)))) (q (q (q (w 0x210408d88ab10ca 0x340c680823083c7 0x17641288b8b0a22 0x225447a82ef05e6) (w 0x8c642088ab0fba 0xa1c61a809915b1 0x262436d88e10462 0x33b4371869f0dae)) (q (w 0xc9c43a811b074a 0x4a419f88651082 0x12cc3e184a71106 0xa118c4af0962) (w 0x8c444f8c25004a 0x33b436b86db11c2 0x12c443288750fba 0x12bc094833f1156))) (q (q (w 0x12cc3e188410236 0x1202001c4a71106 0x8d411c88fd0d6a 0xf742d78591079e) (w 0x20ac797865c804b 0x22ac14380eb0502 0x227c00188a50236 0x78c0e5887519f6)) (q (w 0x21041938883067e 0x1f0c25888650252 0x3ae25784a70966 0xbd407c804f0579) (w 0x23d41b283f30742 0x72c01280eb048e 0x7045d68099014e 0x225446289af1312))))) (q (q (q (q (w 0x46c45586170fba 0x2194420832703c6 0x129c4418129067e 0xc45284b30f86) (w 0x21d42588cfb113e 0xa1c4924025895e 0x88c2c585110bb2 0x1c74262839b19e2)) (q (w 0x46c45586170dae 0x2194420832703c6 0x129c4418129067e 0xc45284b30f86) (w 0x9601284af0962 0x72c12a82651341 0x2cc0c18993186a 0x78c00188a5004a))) (q (q (w 0x12cc3e18841064e 0xcfc44184b110ca 0xe25384af0252 0x12c4678822317fd) (w 0x7d2012c4a71106 0x23d436b86db0822 0xa4c012804f898a 0xcfc45588830236)) (q (w 0x204c05584a70252 0x21d425987c30006 0x2ac0274025895e 0x2102027c8751026) (w 0x16640fa4025804a 0xa643288ad718f2 0x14c3c0894d022a 0x2ac441803f0056)))) (q (q (q (w 0x220c0f987c281d7 0xe94503804e822b 0x21d40758025114a 0x220c25888650f86) (w 0x12bc094833f1156 0x129c08a80031026 0xec2c540258966 0xfc02182231d52)) (q (w 0x24344528e331736 0x1d841cd83a5123a 0x11dc55a86d10d9a 0x9444f8cfb0382) (w 0xc40980ab022a 0x220c09488ab067e 0x129c43a87c310ca 0x185c25784b30962))) (w 0x7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1826940),(2,14362787926),(4,17248256028),(10,15503908978),(13,141303419117632),(14,1117019715275235442),(15,2039994),(17,846820507706706249576388157522),(19,9597501504),(20,86871888511009),(21,123160269013145),(22,123155906789409),(24,100616455241785),(26,127558852731046),(27,4132543599405718667321),(30,1010265462141132823407404638240),(31,1425454),(34,1004404981955240080),(35,8302034751598016192710),(42,1761395),(47,1013423729169129617),(48,8855477605104222593138),(50,614085967522796818040033050774),(54,14497276114),(57,69823841746828046554751146),(58,7969808679346279465096),(59,66498631664601462463430801),(60,614074783593735162487037575282),(61,279803768576604373966018437152),(66,549912921612689062071761653171611609776142),(67,9150296712868308394014),(68,6957173539756478022558477596229657),(70,8376917447770183825685918350172194),(72,14965915678),(73,1072111384775679615552410869774),(75,131956563468463),(77,9445854486304876986482),(81,1072108970650359255324858507286),(82,596755109203981646931562733598),(86,386577386038335467288713041540026365902877),(88,124258572779694),(97,9150666051476381884530),(98,1080982120619196528),(99,9445818455309170614458),(100,8892371097101610336457),(101,64987511270063823201181838),(104,136355549880457),(105,1085491219751624904),(113,792352958149339777467081490464),(114,118761685434482),(115,1695825),(116,8191349782455881629846),(118,1523827),(119,8486511197880870289497),(120,5192853998655858842441866783408264),(122,549708849627267291789582917646),(126,1004389588792131648),(128,127006143799441),(129,1085490119702847633),(132,86871888822305),(133,1121528813869932658),(135,14228742344),(136,86871620321313),(140,3579082724898160951313),(144,1695927),(146,123155772473377),(149,123155504037921),(150,97318121644078),(152,1072111387911702669827462397966),(154,63226280943647),(158,14430101618),(162,74962256320742508388212850),(163,98967926202513),(167,247723820377620494),(169,17248731222),(170,108207716328559133046915136),(171,14905419600110310195234),(174,9187564043225642967215),(175,136901748514988),(176,9445818463006087315601),(177,9445746397715736273041),(178,12081004712),(180,68171935768601),(181,463040956954944172413809844249),(184,77380439974335249273749618),(185,2069053386018438690991477809799202),(186,837736058795597913),(187,11806753963569981030430),(189,299615645461851241840631750670),(190,616561545148398604416890273906),(191,9187491980683266064544),(196,130869429999517199419834399),(198,12483526684),(199,86743637538542289527496718),(200,29233222134314316329594321042099601097795785900042),(201,2373319253934111589751169952874530),(202,3793263718511453111298992850067481),(203,12550791319),(204,100617193595030),(206,9445854480806312337577),(208,6752305564330484818070),(209,86446092236734625036640287),(211,14966710445),(212,9187491980680044454033),(215,1342104577746755594),(216,1085470326815842477),(221,1157540561076101209),(224,103367622153040725921095702),(226,1117019713261944946),(227,12987052816778924843040),(228,1080964527627829306),(231,98967926169768),(232,15052993577442018517068),(233,8523238035801189384223),(234,826974172819597133426425659462),(236,279800745929950888722046328849),(237,1121531011081502901),(238,842273747243212914),(240,53199193202680189032800401),(243,886437612163849164542370693178),(244,56524034390564292112203926),(245,12986944727638216384544),(250,127247965455200005283831830),(251,13825949774),(253,131953543487632),(262,1012665177679242374300905603106),(263,19442231328228242143259605249863049250),(264,1153045213624901777),(265,118209714733110),(266,75264524538501884414246942),(267,127008022642802),(268,1612415116274950179),(271,9187482935544551055449),(275,8892371075658583056529),(276,1121528812326477993),(281,127005874454574),(282,100617462112370),(283,102816485367922),(284,102816619585650),(285,96720928460589422568923168),(286,108202698242195238399959087),(287,837770147146154099),(288,1040432131183132718),(289,16107978959),(290,15938383244286520385567),(291,36574286124867380379582496),(293,11142617126028152455182),(294,11437526309087280939033),(295,1080966727188471920),(297,9187564043225978699891),(299,299615645461887276137289482254),(300,123709487775768),(301,9187564038827596390553),(307,93696215596118192817561625),(309,299607786041985620508739362830),(311,14942407690241203429452),(314,9482572292279950385241),(315,1121499123901980838),(316,123708950913169),(317,8301854571868054609943),(331,129757875617906),(335,8892344075503913009312),(338,12483428368),(344,9187523506430144848025),(345,14430134386),(347,127006881923186),(350,224852409729034),(351,23878683279857277890461727),(353,9187564038825448906897),(354,103916399624367),(358,257522661221303457866307723295),(359,34155954825249060334985233),(360,16643981371),(362,12483526717),(364,1805998431794724936),(365,9445746397714729607313),(368,1824012830304206920),(369,132506655072370),(370,999901933895303246),(371,9445854480805909438578),(373,13023964330318157512736),(374,1747451636638908488),(378,1837523629186318408),(379,123624987840968476691021842),(380,299613227610234533879222730786),(381,14942425704640249831496),(382,2312449739784081361135499582128160),(383,15052993577442286829597),(386,1008889883777048600),(387,15052993577442018426905),(388,1544801199621603384),(389,14228750536),(391,3579060206902842753046),(392,123709354033359),(394,118208238706833),(395,132506251952281),(396,299612622557006382263531986969),(397,124259243802738),(398,140752589103249),(399,8523368657785053610098),(400,29319661219454987001913369),(405,31133418915283602346598425),(406,132504708554922),(407,8892330529516362670111),(408,1085490119501545617),(409,132506655055986),(410,5030634338325422321666999583088808),(412,61146921975065661993044060364001869858),(415,1117015867252506713),(417,123155503128600),(418,614090802930859809130188169280),(419,7261716728910819167369514036420638),(420,134704470073458),(422,68311761801783068609339406),(424,181424519471114),(425,1116994974383554617),(431,7600878292668978028559),(432,12618117929805699014681),(433,26599578080272879938953238),(436,113643491624268673533354039),(437,15200626076826045120544),(438,8486430115490425069607),(441,11806758476516061282336),(442,7564079388915934544008),(443,127008090284239),(444,9150296712869919252510),(445,999917326521598111),(448,1117024664487215279),(457,927828394858102817),(458,8892344075503846113422),(459,124258907758706),(463,136904701304985),(469,8523229028602338467990),(470,11843201539279130247199),(472,9187500967539139477657),(473,1945599024791339022),(476,255044967790932804960025493521),(478,1121528813266264269),(483,97863179329587),(484,123709286916241),(486,123155906756641),(487,134154512908402),(488,7969745628951496261777),(490,100949475365900790123454481),(491,1116995523670302840),(492,12987016787981905813536),(493,123155973799969),(496,1008892086827352125),(497,103375628089502813068115986),(499,968391028141899890),(500,14295916658),(501,15504007282),(502,15503999127),(503,124808731189362),(507,1116979579208007713),(509,132505379938511),(510,1117015862554853409),(513,8191345279956436992115),(514,13023694082454073901085),(515,9187564043225643245683),(516,195611150781955346336275677201),(518,102816082608273),(519,11142342363015744405542),(521,1157557610889363631),(522,73752592536779443454320793),(525,1612345298024603689),(531,8191178615430451503246),(539,136905641074802),(547,127008761307311),(550,4612122915974116999197),(554,123709890961623),(557,15436898419),(562,842273746773524594),(563,1117019715409690738),(566,123155772538913),(567,1117015867454570701),(569,633900261816965557705260662936),(571,255044967754003262176997064721),(572,14564319436),(573,127558852591730),(575,14429339737),(590,118211594543287),(592,9445746397711776817297),(593,1950084479322415121),(594,9187564043225978830963),(607,14429577330),(611,1040433780786192499),(612,999920077918281843),(613,9445854480806043885682),(616,1013430876934635680),(617,102816686727282),(619,123709421101171),(620,8375772172352155369586),(623,23757471843),(624,9150666051477522923634),(625,1017931725769457778),(626,511841506800300719987525046715560516452374),(629,122607760752670),(630,931005871208527255603281461304),(631,119311441690777),(632,123709286916303),(635,127008157302898),(636,34154552728566677006180377),(640,31435871654537908059422734),(642,1117016964818419826),(644,9150602976892477169778),(654,1117016964482875506),(655,12987052816778052313120),(656,1121528813870317752),(657,297137347494716231541116469282),(658,7302553929377092452842147573727270),(666,9482747978299580276902),(667,15571148914),(668,14497276018),(669,1117020816129196200),(675,1035913683047817277),(680,14362820694),(681,9150666051479267631279),(686,846779546565165170),(687,6752323580377926148246),(688,131957301805228),(690,11812552750),(691,1098993770350174322),(692,1121511768487010418),(696,122059751022743),(697,29319845718421471781715999),(701,1017928976990388338),(704,1157543314284994674),(706,846779546565189746),(710,11812397102),(714,93696068076206599713513494),(715,1117005969499996217),(717,9482644370219249098866),(719,6936818044912748806259),(720,113811198918822),(722,15101255794),(724,1117016964952678514),(726,120960709116018),(730,1288072927291637791),(731,1017936123883069554),(732,136904298930380),(734,127558852329586),(735,136903627317362),(736,102816619290738),(738,123709622419609),(739,136355885252788),(741,109413957820530),(743,1121520566325100658),(749,824258247879999602),(750,1116992772810154000),(752,34155733468823776722993184),(753,11806758416042317692960),(754,1117015867454496920),(756,12214255649),(757,12215099446),(758,1013428677374115997),(761,70424098317036515861332000),(763,1080990916712718450),(767,213863334035514),(771,8191070525188016054319),(776,1000369195234265582234898202696),(786,8296297847301297351307029624668192),(788,2312442300355490579888528234397714),(791,15089887040847405711394),(792,3449143),(793,34155069282443334821085215),(794,2535600817310625171477133848404000),(795,3547439),(796,14832836817),(797,1342132616232787978),(800,14832697501),(801,69518990660566599514447894),(803,3547417),(804,3416349),(805,136903761952921),(806,101167352111254),(810,123709890896079),(811,13097638680886774136866),(812,14499591230488700059682),(813,14647165183078376472610),(814,842273747646120104),(816,219910647988282),(818,8855446079355061403737),(823,3350827),(824,19647258394225192691089440),(826,3481903),(829,2040033),(830,93469629595694),(832,1013429227600077003),(833,15101305032),(834,1013431426757615773),(838,3547447),(840,942144),(843,12483272768),(847,3547457),(848,136901614207129),(850,132505379938449),(851,1085491220153868441),(856,3187019),(857,72844680538322124993282214),(858,132503232192687),(860,8892371097649285554345),(862,16712081630),(865,3187027),(866,188568391901206),(867,122060220735641),(868,34155733468823776454246414),(873,13557440685),(884,931005871798895159290219675704),(887,16175087821),(888,871584748658485019619367772192),(890,1288072926284996625),(898,26296202859679909463449622),(899,569514684613642303519270297682),(902,34155991682700714220716049),(904,1085485721589465289),(907,4612122915974116933661),(912,27112915043),(916,123708951093393),(919,11806208973589243494429),(922,194065950040078),(924,34156139261156903793066016),(931,9150422813659485626426),(937,2398324453952106733582),(979,9150548930945954291766),(994,29319698112935438443741216),(1001,1080987069696835665),(1012,10589273367651230875680),(1017,12214755382),(1019,12215115830),(1025,36572404367797585294180384),(1037,8265105217604838694970),(1077,463043376060961994285355622414),(1083,7600896314764337471503),(1111,1639378441399271468),(1115,12322934001327489499206),(1118,12986944727638753320992),(1120,3383655),(1122,3383583),(1124,176473763995670),(1125,26599578080260235488075790),(1128,4464580488031405129753),(1132,299615645461810701747874029590),(1133,12987052816778589241376),(1134,2941215),(1135,19647110820264355939139598),(1136,3449209),(1138,238046415151126),(1139,5192893616968060929620113137008672),(1143,3383599),(1144,3088671),(1145,36574286124867380446691360),(1151,36573843362462369485094944),(1154,36573843430029008950460454),(1159,14765670607),(1166,3547423),(1167,238046415151118),(1168,102816082608270),(1169,11142297321521979711530),(1172,11806425149669892284448),(1173,14206428078128464511811598),(1178,123155906691105),(1179,127558852591791),(1182,9482639851224109817998),(1185,936862535503962271),(1188,1771099123350495289358),(1189,2951834876848168493070),(1190,10551974489564368805902),(1195,19647258394216945615552526),(1196,3514721),(1198,1445708812874547232),(1199,3481935),(1201,3514703),(1202,255041945181199821217651351566),(1204,11437274089914821189654),(1206,124258371453102),(1208,1040449725382910154),(1209,34154552733070276633559054),(1211,3383607),(1212,36574286084320138514333728),(1213,1008923972597653593),(1214,19647073926779507122053142),(1215,2810167),(1216,195611453197918226425913270294),(1217,3449175),(1218,2810143),(1219,1292581477405999126),(1220,3383639),(1222,10588822942266880737311),(1224,842273747780182166),(1226,9150593984536427307062),(1227,2892119),(1229,1117015865104793657),(1230,963869287847886934),(1232,98967590600828),(1233,17181712543),(1236,129755929600175),(1238,19647258394225192422604814),(1239,3383631),(1240,29319698112943136232964110),(1246,26297162157928485549760526),(1248,1044962120432017583),(1249,1040432130981970062),(1250,100617327722526),(1251,102265050898493),(1252,1157548806339616832),(1254,13208413754460270542886),(1256,14508844000472858901004302),(1260,1153054010322264240),(1261,3481969),(1262,1914091971019407408),(1264,72846304000435343800713352),(1265,13557538989),(1269,11806208971939372072977),(1275,2398346976348357255190),(1277,12550758446),(1278,100952906554882888905129998),(1280,13872496542762679066649),(1281,1116979576859156510),(1284,19647258394225192691040270),(1286,136351656902713),(1289,13872496542762075086873),(1290,13208332681418425950255),(1292,31435871654542306642878486),(1294,13893157006),(1301,819742001720664094),(1302,842273747646144663),(1304,1121523314097250473),(1312,118211594543254),(1314,132505044361386),(1317,131951059410991),(1318,12282306713),(1320,3449191),(1322,8191322758107996020886),(1328,29319661219450040407744537),(1332,136351858401432),(1338,240186664156269352916145717279),(1339,2914918868503589281806),(1340,37783396393906147640672288),(1341,19647221536770239666315286),(1342,8855473096552094556231),(1348,8486186851289478258712),(1350,279807093454708262015361998880),(1352,13960339654),(1355,12986944727638752886809),(1356,123617277192009961460531234),(1357,999917328870744214),(1358,13577366650333038239821),(1360,11806997156854105505824),(1362,1288077324331507737),(1366,11806479192865420607517),(1370,29319698144468883111936022),(1372,131949717233711),(1373,1292586425275514912),(1374,3579064711049474465806),(1375,1523776),(1377,1040449725517127830),(1382,29319698112943136233275424),(1383,9445854489054595588249),(1387,26599578134303431016497166),(1388,3579064711049474465814),(1390,13577312604388730871887),(1391,129757540212911),(1392,3247018808625517027350),(1393,3247018808627060539423),(1395,122060556353741),(1397,3579082725447983947798),(1402,15571149026),(1406,299615645461891771489036132384),(1408,3514711),(1409,194065950040086),(1410,1116976278793887833),(1412,122059751022794),(1413,118211594543306),(1415,16443416783),(1416,4169319985712998899729),(1418,3247018815222586794009),(1420,1116978477548707933),(1421,131956563747018),(1422,136904701657257),(1424,1288077325875019807),(1429,16174915754),(1430,16175079646),(1431,15101214925),(1434,96768164479022),(1435,136901480038553),(1438,9482639882013656686742),(1441,2097367),(1443,2951834874649145237521),(1444,1080949679992873053),(1445,963853891463290969),(1447,131956563607754),(1451,1116992773347090489),(1454,127243907144476693860114454),(1458,10604142622),(1459,1153045214430691488),(1463,136905372786914),(1465,999917328870326415),(1467,96722920708922994317451296),(1469,931039717331005828323848421448),(1471,11806461196059701379097),(1475,103375628089503363965288518),(1476,299610809352780439751368302624),(1484,1121528812594897041),(1485,10551929453568162258958),(1490,136355885252797),(1491,15054047413157149401158),(1494,12618036865563303231567),(1497,1974497),(1504,1017926229285093550),(1514,4564002723181297032928555589623839),(1518,1153054011328692305),(1520,11806479192864883736605),(1523,130307027779789),(1524,34155733468823773904101398),(1525,1932097572362125344),(1527,12483739702),(1528,4464548965583463874585),(1530,11806479223652350337056),(1531,117269494144196338226946082),(1533,122105197422654854925770786),(1539,109413152407694),(1541,255042247670909137507758366745),(1543,15435874363),(1546,3209985700644520198175),(1547,67707852753721205614714937),(1550,16644522104),(1552,15436562534),(1555,571996609764109550677930729494),(1556,9445849990953465929901),(1562,1040432681274695830),(1563,97318390079534),(1565,15168299178),(1566,13577312602188029632529),(1567,11031603344631304355874),(1570,15503999119),(1573,8486511180284925698087),(1574,122056462246033),(1575,118209782366383),(1576,16107651184),(1577,13825065019),(1581,927828394320977935),(1582,12322888959833724805134),(1583,13577312602188029493265),(1584,13825368142),(1587,279805581116675472230868787222),(1588,15101190349),(1591,15033909344),(1592,12987070831177165439005),(1595,12618009843414642122777),(1596,26296202859679909463449614),(1597,12322934001327489499150),(1598,1080977165501472815),(1599,108202661326189092844003375),(1600,1117015867252736089),(1601,927828388952268815),(1603,460569009612024922585177374778),(1604,999895335282401433),(1608,810742502202261534),(1610,100617260753049),(1612,102816753819818),(1614,100949106403997718168330257),(1616,96218878623886),(1618,1013397337601654926),(1621,1860030081779941390),(1628,102816753770665),(1636,13577312604388730609711),(1640,111225640025577860217970735),(1641,127004197142558),(1642,1121528813869990061),(1644,9187564038826791084185),(1648,12483543070),(1649,134702725243055),(1653,7600878300365559554063),(1654,12987016787981637378080),(1656,927820696397815889),(1658,113262247657500),(1661,1035941172315086919),(1663,9150666051479267508390),(1666,2097311),(1667,1062973769357050028),(1669,131956563345578),(1671,510087818079766573147346182200),(1674,15906078861),(1676,17181712599),(1679,124806650757288),(1682,1085463728873414798),(1688,103366957998188231465033759),(1689,12349530255),(1690,1153058407831904440),(1692,124257364730029),(1693,141302412222634),(1694,1040432681274720431),(1696,6715299469142836846608),(1697,13208413754460270772262),(1699,8486430102296889712670),(1700,1704143),(1701,14362239062),(1702,127004197232670),(1703,8375664084311025746090),(1706,810742502202212376),(1708,141302681043040),(1710,963870386016215063),(1711,7896044219949998620695),(1712,69518842685763405895426071),(1713,1008919575892967457),(1716,4665464295148024026030813487562774),(1717,9150620988537844391975),(1719,279803768724178316658479456278),(1722,12322780866295170981919),(1723,100949106358957323512569887),(1728,1445703312832987167),(1729,309511306356250648309422874653),(1732,122601989398551),(1733,11806425149670160719904),(1735,8265069173412978876431),(1736,23878056036510077672480790),(1738,9150593984536695742522),(1739,2398328957001978265617),(1743,8486213926217247629345),(1745,13960339598),(1749,1950102072515100703),(1750,9445854494551616856209),(1754,15168258091),(1755,96218878451854),(1757,1121528814205984849),(1759,100949106403997718168084494),(1762,100617260703897),(1763,7895909108658951888924),(1765,117660294234140),(1767,127005942538399),(1768,999899733328912529),(1769,12282290222),(1771,963870386419859479),(1772,124258371403944),(1773,14508844018487257410486286),(1775,55500299371676765250809424672625123375),(1780,103916131229862),(1781,86871888756769),(1782,12550373406),(1783,11142189240628413808657),(1785,11806461178467179749408),(1786,1035941176475836487),(1787,13892698183),(1791,15200554014284338954257),(1792,102816149790862),(1793,15033327712),(1797,132506319282349),(1799,1860034478551072799),(1800,176473763995662),(1801,2398328957551801262094),(1802,10201489432),(1804,1080949679992610877),(1805,20771641845888319565664811697817518111),(1810,37782510891613025818877974),(1811,16107069552),(1812,16643981427),(1814,927827290380312637),(1817,10551893420373096783894),(1819,824254950418817166),(1828,927843788423290895),(1835,100949475365906288218857486),(1836,299615645461891771488432029721),(1837,34155069282441684479819793),(1840,136355549790305),(1842,124258706997422),(1845,1085468127255675049),(1846,1035945575864393792),(1847,85768417288256),(1848,122059347435603),(1850,136351925117048),(1853,888878731603387024313852297264),(1855,34155991687204313848086545),(1856,702645114417717281),(1858,2398346971400554930193),(1866,711647914283884559),(1868,16711950558),(1869,95662813470735),(1870,279803768724178321057532600345),(1871,111225640025575109828288529),(1873,927828394321231905),(1876,1085463728604979342),(1877,2066283055127843823638),(1878,8855364983771751915550),(1879,2271889873847502041422045460684834),(1881,85770228736031),(1882,8855256894083166642233),(1883,8486322008206566809616),(1886,86441110935733452277014553),(1889,1288072928499589137),(1890,8855473083357954695207),(1891,20106845326120700079711506580979965986),(1893,96718677764131256539545629),(1896,255039526444008785631066185753),(1898,7261716728910819203424703360581662),(1899,255041945144283810672975011862),(1901,648586521364258831),(1906,10551893412126692392977),(1907,871584749322576784880501506073),(1908,12359674331350228451345),(1910,1040432681274703918),(1914,9150422813657874776121),(1915,1116992773749678110),(1916,11812593837),(1921,102815679758382),(1922,12483493912),(1923,1117024661197946937),(1935,1080950781651591198),(1941,102815478431790),(1944,2398324453952576544793),(1946,9150666051479267565734),(1947,1288077326546100249),(1952,8855364983772758269967),(1953,14362001441),(1955,100617462079641),(1956,8486322015906839584791),(1963,1523813),(1965,1080977166776803392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563793 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2102012c02106e9 0x3aca01dc761022e 0x33a027c3c90bda 0x41c75980950042) (w 0x1f0c01d85c50f86 0x13c01d87c281d7 0x3ac2e287c3020e 0xec0b487808077)) (q (w 0x1b4c19a403b8f86 0x31c0dc861b02b2 0x12bc1db8a4512e2 0x2fda027c3550602) (w 0x1e8c17782d70bfe 0x3e446280dd0d2a 0x210441587dd112a 0x384c41582e500a6))) (q (q (w 0xb940298841050e 0x20ac26986171056 0x3ae06e8028818f 0x12bc43a411581e6) (w 0xf740638b150c32 0x1e0458283cf007e 0x32641538261036e 0xb92094c82b0472)) (q (w 0x380401f802b00a6 0x1a5446280f90086 0x161416581d705de 0x210409482b91342) (w 0x20ac232819b050e 0x4a64158ded0976 0x31e06380030c31 0xb2403c81d70589)))) (q (q (q (w 0x8e4063803f036e 0x3b6c4b940799056 0xfc08288a50272 0x6042e082e5165a) (w 0x4a40b38883095a 0x1e43e180b908ca 0x1e614388411056 0x12bc7008e9b05c9)) (q (w 0x2a9407c88750086 0x1a5446280df0f86 0x161416581d705de 0xab44d087811082) (w 0xa1c03c82a9055e 0x220a03cc2bb09a6 0x170405c8781194a 0x3643d1811f024e))) (q (q (w 0x210403c81150f86 0x31e00f833e80f3 0x12ec4d786d7098a 0xbf425d80c681b3) (w 0x1f7406f882b0bfa 0x11da063c875074e 0x21d406387c30156 0xe9c5a387c2818f)) (q (w 0x37c08ac8750626 0x7fc0d081fc8253 0x317401f80430302 0x26409480d9193a) (w 0x31c4098875074e 0x4a400f40c7822a 0x21d406383b9067e 0x16542eb40c78976))))) (q (q (q (q (w 0x122c26440d98526 0x105c46286d70982 0x220c08d80f70236 0xc219846b0c96) (w 0x34945f488a4822b 0x14c01f80ed036e 0x4a607980431d2a 0x1b5c67686bd1149)) (q (w 0xc09480fb118a 0x4a608988650866 0x4a444184d70b71 0x45608a84170f02) (w 0x1ac678812f0f89 0x4a609b831680d7 0x3aa20b4cf1f02ed 0x357c72d419b80b2))) (q (q (w 0x68640c874b0392 0x1d8445281d90f01 0x15440d085fb10ca 0x32ac34a41a1850e) (w 0xbcc1a78df503ee 0x6cc0fc82010da6 0x29340d089c48373 0x15440c081b902ca)) (q (w 0x3b0c3a541a1850e 0x1a7c48e85fb02d2 0x13441cd838b0d82 0xd3c1ab803b0b8a) (w 0x5940d981f90da6 0x3a8c6f58a4d0936 0x8d40d081070222 0x2cb46998285050e)))) (q (q (q (w 0x129c25f8027056e 0x3c00980430302 0x8fc033806300b2 0x59201dc00f0302) (w 0x6c473586b303d2 0x74c4e241698302 0x37ac04b828508b6 0x5a42e0806301ba)) (q (w 0xec0db8059001e 0x67c0b2403b8302 0xa120b4c1fd0506 0x604650816904aa) (w 0x5a60c0803b0506 0x60401d892101d9 0xa9477483d48343 0x7dc62889c51842))) (q (q (w 0x59428e8e370222 0x3a642a881811942 0x9fa0d8c4a7165a 0x6040d882350a0a) (w 0x27220d8c4a71d32 0x308478287071e6e 0x1b4434f891d02ee 0x1dc2688433083e)) (q (w 0x97c1e7849b07ba 0x4fc13f828704c2 0x1de10081fb046a 0x9fc1f7849b0911) (w 0x6040fe84a7033e 0x5946f4807682ef 0x6c426d854302ee 0x32840fe81ff143a)))))) (q (q (q (q (q (w 0x154405980b90132 0x1864596803b1242 0x5c0d082b7094e 0x5e0b480bf0302) (w 0x60401d892101c1 0x5e0b480b9002e 0x135201dc09f0e09 0x141203bc4a70c3e)) (q (w 0xfac2bd416987d6 0x205408d87aa82ef 0x6c61d280f48343 0x6ce189843d1195) (w 0xd820dbc43b1575 0x30d20dcc77b14fa 0x185c6d641c98756 0x8045fd8eec8397))) (q (q (w 0x7664e0803e83a7 0xf3a0f1c5590615 0x16920f4c26104aa 0x13bc07241f380aa) (w 0xacc5f384ee8463 0x3c211fc4af01ca 0xf6a078c4af08b2 0x1c078825180ae)) (q (w 0x942078c1070176 0x41c078807508b2 0xf6a003c0070176 0x15c05d8007167a) (w 0x4bc43d40078026 0x41202bc8390eb2 0x41c25780bb000e 0x1d3408e878c800f)))) (q (q (q (w 0x41c18a40759d02 0x3c42d2812a81e3 0x13ba003c00700aa 0x16941e68935004a) (w 0x14e400381070b5a 0x11741e64025897e 0x14e401286850c82 0x1e02a80070052)) (q (w 0x73a012c1a11039 0x3c60fe81ff033e 0xc5208ec223007d 0x180c509412f8266) (w 0x73e36b8c708343 0x7f6257801f1901 0x1dd40ffc4af1695 0x95610e803e84a3))) (q (q (w 0x97624289e30b09 0x132c12e819d1aa9 0x12bc64084330c2e 0x15a212fc1fd1c2a) (w 0x69c01f42618906 0x1cfc5cc86651ade 0x12c43b887750232 0x375c64083430eca)) (q (w 0x10dc257825f0966 0x125430b82b50be2 0x9846aa80dd1b8e 0x38540fe825f0866) (w 0x1dd412884af1902 0x19941cd81ca834f 0x4646b784c30e7e 0x38cc46286d70eea))))) (q (q (q (q (w 0x69c0ac817d007e 0x10cc70a81fd04c2 0x97c6eb84b10ee2 0x320425983430eca) (w 0xd3c0b84119895e 0x12f462e838b01de 0x14c329895f0232 0x5640be803f1c66)) (q (w 0x97c6eb8261034e 0x1dcc219861703fa 0x1d9425887710eea 0x12bc64084b30686) (w 0x17e40ff40ef9c2a 0x5c62fc80028233 0xf3208cc1191c05 0x9744ce41a78966))) (q (q (w 0x142a884cb033a 0x32042198617087a 0x67608c80ef095e 0x37414383e113ed) (w 0x12cc3da883309a6 0xa446c141ff8006 0x201406e87951066 0x1ed4050800303fe)) (q (w 0x67443380ef0966 0x69c257811903fa 0x466518803e81df 0x31fc139822d078d) (w 0x129c077419d82de 0x2a94189898681df 0x7f643187c1113a 0x65201dc22d0075)))) (q (q (q (w 0xe0401f41958546 0x20a42fd800283ff 0x130406e8b1884a3 0x1f0455288c50dae) (w 0x94425788730966 0x11346e5425f81de 0xa8c2a880ef0006 0x99612f84af1062)) (q (w 0x29e45f88605048d 0xc34b827f8546 0xab6132825f01de 0x3f2157c27f00f1) (w 0xab415782b581ba 0x97c259817101de 0x654637425f84ca 0x219c0b884b30f6a))) (q (q (w 0x97c4198881095e 0x7d436d4195834e 0x9961f58c2684bf 0xfc156cd8106e5) (w 0xc060ca8bee855f 0x94418ac27f0005 0x654257800501de 0x9941868ae284a3)) (q (w 0x37d457142658532 0x94441f8ce104ca 0x375c258800501de 0x6540b884af0966) (w 0x3bc18a42518602 0x1ff440884af000a 0x51c7004265832a 0x16dc01d81c4828f))))))) (q (q (q (q (q (q (w 0xc540fe403b87d6 0x5c40778b570076 0x12cc6eb84b1000a 0x9941288195095e) (w 0x71625982b48077 0x7120fecced14f9 0xee12881710076 0x1b5c38e81a10981)) (q (w 0x351c63b89890112 0x3bc01d87c119a6 0x12cc258800502e2 0x94415d8195095e) (w 0x13ec43d403b84ca 0x7d42ec824d06c2 0xa6447086311306 0x12cc59087b48113))) (q (q (w 0x201444080890ca2 0x3bc2598dd70076 0x12bc0ca800502e2 0x107a01dc4a7034e) (w 0x2384318898301b2 0x36601d8e148113 0x1de426089970381 0x134c143816914f2)) (q (w 0x3bc0018f050472 0x1dc425787730efe 0x129c18287750962 0xa0b4c0d90076) (w 0x5a43b48a0d1c36 0x12bc3b9877f01de 0x129c18287750eca 0x3c120b4c03b0eda)))) (q (q (q (w 0x375c06c828709a6 0x3c1206cc03b095e 0x656226876301ba 0x1dd40b4800301b2) (w 0xec3b680ef094e 0x3662fb803e8077 0x1e4a01dc4b30075 0xea0b4c287089a)) (q (w 0x7f421041a1803e 0x194446289830dae 0x134c06e816883fb 0x3bc253886700f2) (w 0x20c425780050aa2 0x173a0b4c171095e 0x57c00f425187d2 0x9740d042658076))) (q (q (w 0xea0d0c17104ca 0x12146ec425d84c2 0x974132cd1f04c3 0x2034085880a8533) (w 0x1b5c2108ced0626 0x2a9432888c51306 0x28401d80ef1002 0xad629785368217)) (q (w 0x80401f8c5b0ea5 0x34d44ec82c30452 0x17bc2fa843708e2 0xec25786170a66) (w 0x7f4552422981e6 0x8a467a81fd8142 0x129c0778291089a 0xc01d84b1056a))))) (q (q (q (q (w 0x7f45ee83208453 0xdb475541fd8c2e 0x69465c803f03fa 0x42c1488229033e) (w 0x28414c82b5038a 0xec0d084b1003e 0x42e077817102d2 0x201443d831315c5)) (q (w 0xa6415a810b10ae 0x12c4253801f02e2 0x3bc01d81690342 0x23140e787888217) (w 0x67e0778aa501ba 0x1a54148816b0bc5 0x2a9406e88c501fa 0x343a07ec1b501e6))) (q (q (w 0x67c07e882f0522 0x12c400f810b0006 0xec07781690342 0x3f4402416b82e2) (w 0x7c085816b10ae 0x5a40d084b1094e 0x9c207ec03b02e2 0x334a051c0a302ce)) (q (w 0x42e0b880fd0966 0x5a65c386c305d9 0x9740e581031921 0xe6c756801f0e86) (w 0x351c6eb8a610772 0x13ac3da87ad0f76 0x1425384b30122 0xec07784af0342)))) (q (q (q (w 0x12c4085817101fa 0x40e10e8ef881fb 0x3f607e84a7034d 0x121404d410b9c2a) (w 0xec30b82b507d6 0x375c1b1403b8216 0x1de418981a10ed2 0x12cc3b887650076)) (q (w 0x1dcc07783430962 0xee25380fd095e 0x14845b78cd50761 0xec30b8acf02ba) (w 0x3f63f480f681df 0xc36b8c7119e9 0x1ae2085cb21118a 0x14c40ed415d8442))) (q (q (w 0x36fa0b5c2b10be2 0x5aa0cfc74906be 0x336432581650d42 0x7c20b5c03b0c2e) (w 0x30d20d0c14d0296 0x1a3405141a581e2 0xa4c16989f68147 0x71610d8ef8834f)) (q (w 0x7c0b884830039 0x5c41f582608397 0x57479a41cb8396 0xac0bc817107d6) (w 0x7c0e5815d8076 0x72e23b875e82f3 0x33846fa8d9515c1 0x12cc2ed80990bf6)))))) (q (q (q (q (q (w 0x5c400184af0aa2 0x9920e7c4b10076 0x11401481cf038a 0x5e4259803b0056) (w 0x11dc152404582e2 0x12c46708c2103ee 0x24d40bc84af0aa2 0x176c04c8c6f0966)) (q (w 0x1b220e7c1710076 0x37d42fd80491b2a 0x338462881f7054a 0x73c1328c2918de) (w 0xec0158617126a 0x12bc2a884b30962 0xaa024c00302f2 0x7820e7c03b1e8e))) (q (q (w 0x4ec0e782650436 0xec01580450092 0x2fba022c03b149a 0x69c43140498156) (w 0x704610413b9032 0x39d414980a30da2 0x12bc2a8803b0056 0xc258813b0006)) (q (w 0x15440248bef0d2e 0xc0228179095e 0x92022c4b319c2 0xc25980450bf6) (w 0x40c132402598de 0x5c4173802b04b6 0x5aa022c6170076 0xac1118ef90662)))) (q (q (q (w 0x7c01240a38076 0x5c411c8c94804b 0x592081c03b0056 0xfac0ae8d390b6e) (w 0x4ee01d802b02e2 0x5761d381b71dc9 0x920a3c059028d 0xb8c077413b8276)) (q (w 0xec01581710bee 0x702077c0250276 0x12bc08180050d8a 0xe9c36b88da8277) (w 0x5ae0cf8749135e 0x8dc6718483079d 0x5e601d802b02e2 0x69e01d802b028e))) (q (q (w 0x14408880b02d6 0x942588103095e 0x72c44e416b81de 0x57409d8758836f) (w 0x12bc0818005036e 0xec0158179028e 0x140b580ab01de 0x4ee25780250206)) (q (w 0x20bc40085970559 0x12c401d802b0276 0x9408184af000a 0x71c30180028277) (w 0x1a7447089590bae 0xec01583730d32 0x12bc08180050876 0x4ec3d687c11dee))))) (q (q (q (q (w 0xe01281030966 0x20144cd8d8901f9 0xac00188330f6a 0x9408184b30076) (w 0x1d244d78dfe8007 0x202c10f81a7033e 0x1425881710076 0x9408184af01de)) (q (w 0x28c3ac40fd8006 0x13141898899074e 0x1b5c10f842119da 0x2c8432888c51306) (w 0xc077803b02e2 0x40c00280fd0156 0xea051c4af004a 0x42c0018171043e))) (q (q (w 0x1425880a31002 0x28e25780250206 0x3f61cd82151d59 0x26bc04682f7174d) (w 0x131455a86d70152 0xec015817901fa 0x1eec3d487a502e2 0x40c00284b31a8e)) (q (w 0x87c04884b1095e 0x3bc0b8803b0146 0x1d52046c003004a 0x21f40e2895f07aa) (w 0x5e4022817d0ca6 0xc4c57184331642 0x1ed443d8857100a 0x5c40778003011a)))) (q (q (q (w 0x12cc258803b0056 0x12bc0128103000a 0x12cc0b8802501d6 0x964c68b9a8007) (w 0xae26f82bd0dd9 0x692001c4a70005 0x186201dc1830392 0x11600183eb0826)) (q (w 0x26405582170aa1 0x246294847a811b 0xc1bb8325008d 0x139c274856a808f) (w 0x2a61b0876c8147 0x3be1ce84910985 0x18bc07ec3070079 0x1842081c0ef0536))) (q (q (w 0x147c0e3860305f6 0xfc6d586e30e4e 0x20a440f84f5008a 0x15446ca882b0ac6) (w 0x42e40e80ed0666 0x247c1a786c118f5 0x3cc43b820b069a 0x97c46d413b874a)) (q (w 0x1fec1a98551011a 0x4ec01f80c300c2 0x20740858825074a 0x18607683eb1052) (w 0xb845bd83ff038d 0xe841ce88e10dae 0x3e455e8651118a 0xa740e986590dfa)))))))) (q (q (q (q (q (q (q (w 0x10ec02984f5050e 0xbba046c203040e 0x1a542eb85d90326 0x194446283a111c2) (w 0x80c04680f9157a 0x3d5c2fd82bf0fba 0x11401f80530876 0x158c03084f505a2)) (q (w 0x11607683330aa2 0x2360fa86511641 0x42e1688bef0526 0xccc2a880450092) (w 0x3142022c06101da 0x3b4061803f0c66 0x314209dc04500c2 0x124168843b17d2))) (q (q (w 0x11409d84e30aa2 0x31bc03080ed07d6 0xc064404583ee 0x226055808880c3) (w 0x3b41f584471cc9 0x2cb4022cabf008a 0x11f423340c98006 0x4ee1f584971636)) (q (w 0x33fc0a281591a0d 0x25b41ab8187056e 0x324061c0c307d6 0xfa40bb40c981da) (w 0x51e0fa8698828b 0x10cc122415d9be6 0xb545ea84d10312 0x396c3a583c902ba)))) (q (q (q (w 0x20a441287fb06a6 0xf7409d810b1032 0x1240a28bb308ce 0x3241f584e30aa2) (w 0x34a024c04501da 0x3b427040c980c2 0x35241dd83290782 0x11655f80450092)) (q (w 0x31ba024c32313c1 0x42e02280d38236 0x37ac08480090639 0xcbc1e980768213) (w 0x1de001810701e6 0x46e02281170549 0x134427b83810161 0x30c0a2811b0792))) (q (q (w 0x42424d8077020e 0x3cc022810d0216 0x11655f80ed07d6 0x2c627384e915b9) (w 0x147c17a84430079 0xc30c403d81de 0x52c20787d68213 0x2b641cd85708217)) (q (w 0xc04c83770866 0x126422a831e821b 0x1a042d6411b892e 0x7aa08dc3770236) (w 0x55c31782e105fe 0x31c3b0413b85ae 0x57600186a682af 0x313c141823501e1))))) (q (q (q (q (w 0x3c20b5c0bf0302 0xa120b8c64d0302 0x5c60c08171046a 0x6c20bbc2b30939) (w 0xd3c53b41798006 0x10c4320830d0b5a 0x3cc05f80e11536 0x220a070c0030566)) (q (w 0x3840fb417d965a 0x39c45d641938242 0x67e0018175038e 0xc4c53b834f02fa) (w 0x260c36b81930aa2 0x227c07c8651118a 0x5f6001812103ee 0x392401f81811d51))) (q (q (w 0x3cc0be80431d2a 0x18820bec12103ee 0x18cc01f8619002e 0x22ac0fb817d114a) (w 0x3b402281211056 0x11fc676417d8006 0x39e07388da8303 0x127c26084050319)) (q (w 0x220c1ab85ad0916 0x394219845909de 0x2ac04f85510f02 0x204c1498a7b0132) (w 0x3b40be882b1156 0x64e02c803e82fb 0x5dc43b816b007d 0xd3c0cf416b8086)))) (q (q (q (w 0x260c4af86d7071e 0x5de3288653118a 0x79c54e826f0e41 0x260c52889db0842) (w 0x144c40f86510ca6 0x5ac070419f9046 0x3b4090881901e6 0x5ae0bb80f881c3)) (q (w 0x39240b8c171007d 0x2b8404c816b0086 0x20a40798c6f1b2a 0x15446fa88191046) (w 0x41f1416b8242 0xbb435886c306a2 0x260c53b8c5d06ba 0x3dc329895f0ca2))) (q (q (w 0x2cb40cf8c5082ef 0x4846fa881901ee 0x3a143a5419f8006 0xc5c353814105aa) (w 0x182466841a58006 0xfc0d28c511b16 0x23144ed8695002e 0x321a0d2c8230ca6)) (q (w 0xa9401f85db1b6e 0x3e437a80431c92 0x67c04c8d5f034a 0x2064070855102d6) (w 0x5f402288290242 0x5f42fd80f301da 0x29e431a88f281c3 0x20a440e8d9502d7)))))) (q (q (q (q (q (w 0x11fc2eb419f8aa2 0x27dc328860511c2 0xd4c414817d01ee 0x1e2a07bc0e101da) (w 0xd5c22685ad093e 0x10cc22c84ef103a 0x26404f80e50ed6 0x1fec0be80ed01ee)) (q (w 0x1d1a07bc0e106a6 0x260c27286e90d4e 0xb74302816d11c2 0x27dc755865105aa) (w 0x67c0558b21182a 0x1fec1a980f70aa2 0x3840be88291046 0x5f42fd8003008a))) (q (q (w 0x34e06980e1957e 0x1c1c02c84db1781 0xd5c01c83dd00fa 0x17b421985c5165e) (w 0xb3401f40398042 0x3c14380f10bd6 0x33c06b83490166 0xfa404a841507a2)) (q (w 0x144c01c84cd0792 0x7dc2508021183a 0x41c1528f0518a2 0x126c03b80071e86) (w 0x34c61080ed0052 0x38408b811301e6 0xa92007c003008a 0x34c0078f0504f2)))) (q (q (q (w 0x2afc0708113022e 0xd201cc01f001f 0xc35e4035830e 0x1de0018ae680b3) (w 0x1f6159810d1585 0x13da04acb0301cd 0x101c48740cf88de 0x1841de825308f2)) (q (w 0xe62030c00306b2 0x252069c003180e 0x54401540d78156 0x38629881e28057) (w 0x752079cb2b0461 0xe941ec83130162 0xdea058c439086a 0x1a3413340f78006))) (q (q (w 0x250c01f410d8da2 0x45e00184308227 0x12220a8c003099d 0xc082416d8006) (w 0x5f60018472820b 0x2f9a0cfc0031611 0xc5b941a58006 0x6c60018c88834f)) (q (w 0x29520dbc0031899 0xc6e841c78006 0x72e0018e608393 0x1b1a0e7c00305b5) (w 0xc17241d38006 0x6a600181a883ab 0x3d20edc003084d 0xc05240f58006))))) (q (q (q (q (w 0x786001829e814b 0xe520bfc00302fd 0xc20141e38006 0x58e001816283cf) (w 0x1920f5c0030c0d 0xc07440658006 0x99c289877a8007 0x19e033803e81d3)) (q (w 0xfa0c2c185007d 0x18c01f41f1926e 0x7e60fc803e80c7 0xfa0c1c183007d) (w 0x1a401f405d80ba 0x7f64d4803e80d3 0xfa10ac1e512d9 0x160401f421b9386))) (q (q (w 0x87e6a7803e843b 0xfa110c553007d 0x103401f42238e52 0x8c60f28e648453) (w 0xfa11ace6b007d 0x93c01f42459852 0x94e56f803e849f 0xfa12dca2d007d)) (q (w 0x34f401f425d858a 0x986359803e84bf 0xfa132c5a1007d 0x3aa401f42678d6a) (w 0x25e04b803e84df 0xfa13cc413007d 0x40401f4197832e 0x1ce039803e8203)))) (q (q (q (w 0x92a142c3d7007d 0x794027424b83ca 0x3c6078803e809f 0xfa0cdc19b007d) (w 0x3dc01f4017802e 0xee01d803e81ef 0xfa069c0d3007d 0x6c401f41c5838a)) (q (w 0x6c60038f42807f 0x1be038806f03dd 0x6e2038c00f19c1 0x3a644c80e912fe) (w 0x6e61868099022d 0x422073c95901cd 0x36c0c641e58c42 0x39c34e4127824e))) (q (q (w 0x39e14987a30e5e 0x37cc34e817517d5 0x36c08989c70736 0xacc585411386b2) (w 0x1440d816a82eb 0x9a4415813d02d7 0x16b214cc0ed0526 0x2ec02787110006)) (q (w 0x36c073400386b2 0xa642fd8003000a 0x1c413480ed0226 0x632001cabf03ca) (w 0x3fc06d8275089a 0x3b407b82b31686 0x9a40b5404f9056 0x6e450a40e78526))))))) (q (q (q (q (q (q (w 0x5bc4bb88c104e2 0xf416e820c81ef 0x1b5c6f982f317ea 0x136c02780f70d2a) (w 0x20ac07384e30566 0xa4c03882690f92 0x7dc7ab80ed157e 0xa92027cc210006)) (q (w 0x2cd40cd820100d6 0x45c13a81a70032 0x3b405d82b31686 0x4cc68a85868033) (w 0x2414041807f0a22 0x17413781670016 0xbf4152839b023a 0x1419f80c719f6))) (q (q (w 0x30840fb80ed0032 0xa9200cc5fb0fba 0x37cc4f582d5025e 0xacc26d80f70d2a) (w 0x3b4149826909c6 0x20e4c4816880d7 0x2e244bc869507fe 0xb5205dc2931be6)) (q (w 0xe741d080bb01b6 0x1419f8cfb05fa 0x17ec3ee801900d6 0x3d5c0fb8c21009e) (w 0x1c4134800301da 0x31bc55f829303ca 0x1c40938abe8007 0x130a001cc6f0006)))) (q (q (q (w 0xc60e4019815a 0x13e09b803e8007 0xc22035ce6d0151 0x1c32054c3610882) (w 0x209440c874b0a26 0xac6a140ad9046 0xb04017808b104a 0x248c40181ef04e2)) (q (w 0x23044bb88ef02de 0xae14982f30d2a 0x368c152839b1cfd 0xbe55f80690446) (w 0x12034c3130151 0x7dc034808b8b4a 0x13c2898f05005e 0xa4c076826918a2))) (q (q (w 0x13ec1b0402f957e 0x1a544bb8989049a 0xb542208df311fe 0x2d0c06d8f05000a) (w 0x9a4017861f0252 0xaa017cabf0526 0x2afc0768c510416 0x25dc126808a8057)) (q (w 0x3c1416a8df30d2a 0x5bc015812901b6 0x3b46108abf005e 0xae038800304d2) (w 0xbe06d82231d01 0x3c14017806903ed 0x314401f82930a26 0x41c0018c21157e))))) (q (q (q (q (w 0xbe038802b0362 0xf4c08e805d0101 0x5f406d8e810082 0x91400381070252) (w 0xc0178abf0c3e 0x15ba017c02b00e2 0x230431b870900de 0x17c27f82a50df2)) (q (w 0x82c118835909b6 0x24f418e403f957e 0x140415280990086 0x7dc6fa82cf11b2) (w 0x144c4688f05007e 0x31440b782930416 0x1c40018c21157e 0xbe017802b0362))) (q (q (w 0x8240f083d30eb1 0x47c0c6403f8402 0x2afc09480db1e0a 0xc038802b005e) (w 0x4fc0d44003983a 0x9c6fb8a148057 0x19545b3402f9072 0x187463485b902fe)) (q (w 0xde21a8036809f 0x1a940b080e10b15 0xe00f800280bb 0x135c1ac84790191) (w 0xfac13c4047808e 0x17e1f581ff1a0a 0x51423384870429 0xfac0228cd300be)))) (q (q (q (w 0xe07682690006 0x1160b385110b79 0x17e1f580d115e9 0x5b2001c01f0005) (w 0xce2034c407094a 0x4740f0406f8a9e 0x5746f5408187a6 0x2a60018bee8117)) (q (w 0x2bc09840bb8242 0xe601c8ce0815f 0x72a063c1310765 0xc3fb40c9803e) (w 0xee031803a81a3 0x5c2070c0bd042d 0x31ba073c0b900c6 0x3a7c3a540c98192))) (q (q (w 0x2ec41488191046 0xe400b80d081ff 0x4e40e440d18192 0x3bd402580ae8227) (w 0x3fc056874b0e26 0x2ec41288291032 0x34452580a90072 0x2b405d8c52815b)) (q (w 0x2a401c8abf0226 0x30f43b040af8192 0x26bc4ed8ddf0a26 0x8ec05d86950d36) (w 0x2bc60780d10bf6 0x16942a88abf015a 0x2a4076811301b6 0x17ec45280c90072)))))) (q (q (q (q (q (w 0x32455f8113015a 0x30c00f80a90072 0x2b600f80a901da 0x1c4057c1070391) (w 0x30e00180ad0bd2 0x10c03181eb04ad 0xff402b87d303b6 0x41c05d8d630256)) (q (w 0xc05685e90362 0x1c408980710186 0x15e00180ad0bd2 0x7dc6fa817b1839) (w 0x76c0218c21054a 0x17a408381b10176 0x36c74040638006 0x292c05680630193))) (q (q (w 0x1c40688abf00ae 0x61c00982b680af 0x15c08381db098e 0x2b400185e900e2) (w 0x1db406d807480af 0x30c02b80c9015a 0x1ef202bc0ad00e2 0x2b42f4800f015e)) (q (w 0x36c3ce40638006 0x20ec031875b0246 0x15c056800f0f7a 0x1d43b6400f803e) (w 0x50405240579d02 0x1c607780fc80c7 0x12c10483a7018d 0x1d606d80388097)))) (q (q (q (w 0x31ba02bc12900ad 0x1fc1cd81f7159a 0x6642d68041069e 0x52403285e514d2) (w 0x3408280cb0572 0x45c0d381e9061a 0x3941598433038e 0x2ec01c80a9017a)) (q (w 0x20a006c07501da 0x1a54249848f0a32 0xa8c5bf8bf111fe 0x12c15281b71e0a) (w 0x308421d80b901ce 0x3d5c60e818d18de 0xb5455f81f71bea 0x3b4054800d0aa2))) (q (q (w 0x3603a80bb0072 0x3430f8d050071 0x2e401d400d801e 0x121c1cb403b8072) (w 0x373c10a828712f2 0x31bc60e83eb0876 0x1d416a803b157e 0x3407680e10aa2)) (q (w 0x268a006c0390152 0xe4007800d0c3e 0x4940db846c801b 0xee006803900ea) (w 0xec06d811300ad 0x342f48039001e 0x227a001c01f0006 0xaec001400d82ae))))) (q (q (q (q (w 0xc22d8096801f 0xd6403380d2803f 0x21ba01cc00313f6 0x3143de8f07055e) (w 0x1201dc003101a 0x8740168e6f0ae6 0x1eb441983a501ba 0xe441787fd1076)) (q (w 0x3604002404b8006 0x804716821d05e2 0x20043d8856501ba 0xe4084804b13f6) (w 0x4ea02bc003003e 0x8642b680a3039a 0x1c242f182f10836 0x10e434f8a510dae))) (q (q (w 0x1b0435d89af086a 0xc4c1d288b70bc2 0xb2c26c40658006 0x153c2b08739034a) (w 0x25c4fd81fd0da6 0x3892033c0030402 0x1943dd889f1e92 0x136c1d28067069e)) (q (w 0x1960018201012e 0x20343de8d811541 0x8740028d5900ca 0x159406e82010012) (w 0x42402589fb00ae 0x7c0758003003e 0x75c0af401f8006 0x25c22d855d04ba)))) (q (q (q (w 0xc4fd81e5003e 0x12e11b8002803f 0xa02bc1b50005 0x374001406593f6) (w 0x1d606f800280cf 0xa041c2c70005 0x3c0d740a38592 0x2a611c8002814b)) (q (w 0x1982056c4650005 0x134c00140af801e 0x2ee0fe80028173 0xa05ecf2b0005) (w 0x142400140c39932 0x32632e8002818f 0xa065c5670005 0x161400140d1843a))) (q (q (w 0x36e2cd800281a7 0xa06ec21f0005 0x16a400140df8452 0x39e2cf800281c3) (w 0xa075c24f0005 0x3c0c00140ed84a6 0x3f612d800281df 0xa07fc00f09c9)) (q (w 0x974001410583aa 0x47e13b80028227 0x18a2091c2610005 0x382c0014125801e) (w 0x4a64c88002824f 0xa095c86b0005 0x774001412f8b96 0x25e04b80028263))))))))) (q (q (q (q (q (q (q (q (w 0xa099c5350005 0x4040014137832e 0x1ce03980028203 0x18ea09cc2850005) (w 0x364001400f801e 0x1e603c800281b3 0xa062c0c50005 0x34c44314003855e)) (q (w 0x265421d87c1113a 0x422011c0050046 0x116c07685650af2 0x2d0a076c065003e) (w 0x2c843d640d181a2 0x1a7c48e82f10ffa 0x266c00188328277 0x1b8c37888050f6a))) (q (q (w 0x47406880050276 0xb2c03381130402 0x99c2b240038146 0xe407680030096) (w 0xb2001c065003e 0x2192001c00300ce 0x7a006c883001a 0x9f2001c00300b2)) (q (w 0xba406181371ba6 0x159412a80c90146 0x7c032823500ce 0xec41d40038006) (w 0x4dc06180cc803f 0x2c4676402d80ca 0xe03a80028077 0x17ac3c48be11025)))) (q (q (q (w 0x34ec08440b18ffa 0x30e032845b0aca 0x1ff2066c1fb05d1 0x375c50689f71d56) (w 0x3b40a0802c81db 0x98c06f81670016 0xb2c0eb82e903f6 0x71409681648017)) (q (w 0x165c58885dc805b 0x9c1a78e1301bf 0x158407780bb0086 0xd7a05dc04b02ca) (w 0x3052076c0f91642 0x231434a80b101be 0x2ec369834f01da 0x12c1f78b2f005a))) (q (q (w 0x19400580a3045a 0x1400f80970402 0x144c73d400b81a2 0x28ac3d687c3005b) (w 0x2c3dd87c1068e 0x136c068801f000a 0x19c2b28201012e 0xe403280c30006)) (q (w 0xa2005c0031766 0x2c061801f80ce 0x20404581108017 0x115c0724039820e) (w 0xa025c0991bae 0x20fa005c00b0cf6 0x1d4005406b80d6 0x2c00b80028017))))) (q (q (q (q (w 0x4b461b80c88007 0x2061d682ee8017 0x332045c2930049 0x7ec073409783ae) (w 0x19c2b28101012e 0x7c204bc0650006 0x35343e140a38afa 0x4c05181088177)) (q (w 0x25c2b281850cfa 0x24d204bc00300ca 0x34ec2b240398072 0x25c001810907d6) (w 0x17cc286409780ca 0x4c14389350fa6 0x99407e8283002e 0x7e403982010016))) (q (q (w 0x60c1198065017a 0xc04b822101d6 0x15fc2ba88e68017 0x237c2858a030afa) (w 0xe404c828701ba 0x47412a824104be 0x48c02181390402 0x8cc032821b03f2)) (q (w 0xc04b800b0306 0x4bc051858c802f 0x2c00b8109015a 0x2e00180970306) (w 0x8ac0fd81d701cd 0x7e40c980130232 0x2c03281850cfa 0x16400180d90006)))) (q (q (q (w 0x4cc0ec40178016 0xaa407881090026 0x5c0c1800b023e 0x1ff2001c0750006) (w 0x320c73687ad137a 0xcc4a5400b800a 0x70c61f800e8027 0x257c61d89fc802f)) (q (w 0x2e6c49586530356 0x108a019c0ab02de 0x10c0194039833a 0x33ec5488a1d0736) (w 0x9cc2cc8423061a 0x2c8432886311306 0x1f0c40980ab02de 0x17e402a8d4b113e))) (q (q (w 0xea019c45b0006 0xee4b189590e12 0x1960a6810b0f95 0x175c2ea843f1d5d) (w 0x24a42c9822f1146 0x23840558c7911be 0x2e6c46286950ca2 0x62c14e817280e7)) (q (w 0x364446f89571bb6 0x28e1058e12812f 0x5c45783670025 0x6fc32d83390e06) (w 0x24a46c581ed0512 0x1a5444a88651572 0x17e471389db0cea 0x53c32988c5031e)))))) (q (q (q (q (q (w 0x12009c0ab1736 0x1724348801300aa 0x1ca009c00309ea 0x38a43ee88750526) (w 0x4c34885f900aa 0x2ec01984f50006 0x36ec1c540138066 0x454034834f0a7e)) (q (w 0x194c4af85f910ca 0x145b780ab1736 0x3aba00bc69100aa 0x237c5ae843f045e) (w 0x38a4149808918f2 0x2ac5cd814f0ca2 0x13d40018055000a 0xcc34880170ac6))) (q (q (w 0x4e01980bb0026 0xc009805318c1 0x1522009c0330176 0xa240d581bf00de) (w 0x362c49481ed0526 0x1a543ee88411572 0x194c46289db0cea 0x389c27a80031736)) (q (w 0x1542fc887506b2 0x1a61948a1c802f 0xcc00980170086 0x220c06b8e28802f) (w 0x1540238061000a 0xcc00980170bf2 0x1e22009c0330176 0xf6424a801780ce)))) (q (q (q (w 0x4c3f940338dc6 0xa0c14380a28027 0x11e04b81870132 0x4240c381330069) (w 0xc841cf8e14806b 0xc2fc8865074a 0x54c71380131c06 0x4c0848621006a)) (q (w 0x21940298046806b 0x17e471487dd112a 0xc10584f504d2 0xd430e86911c4e) (w 0xd65b280130212 0x14c6d586c11cad 0x2294432888310ea 0xd400185f9113e))) (q (q (w 0x79c0a8404780aa 0x35dc62e834f0736 0x35dc1a78b4e80c3 0x227c4328dab0d82) (w 0xc2fc8d4b09ae 0xd402a804708b6 0x40c312403596ca 0x11e0388203040e)) (q (w 0xd2039c6950dae 0x3b1c2eb408980b2 0x19442c888e10ba6 0x14c18780fb15ae) (w 0x13b447880f88147 0x14442838283050e 0xd3c4d8839b0b0e 0x15c093855b065a))))) (q (q (q (q (w 0x385411381291342 0x1d8405180990142 0x14c27a82010412 0x4240a985630d22) (w 0x17e44bd88830fba 0x28e714800300aa 0x1444283803109d9 0x49c2ad82250b0e)) (q (w 0x33c411381291342 0x28446d8e150736 0x25c37187270132 0x225444180a30126) (w 0x9a42fc8e290fba 0x54c348805309ea 0x224084800300aa 0xd45d98013006a))) (q (q (w 0x26140e0403198c2 0xf7c17c40939c66 0x175c2e98bad053a 0x1aec1ce88e11306) (w 0x25e1898d77159a 0x1fc0b280110abd 0x2af40208dc50736 0x2cc2a680670106)) (q (w 0x260c5d640118042 0x35dc04b86bb0b22 0x8041018011069e 0x36d44a4401180a6) (w 0x1063608d75069e 0x6cc70a80111b56 0x352c4bd800d0626 0x1bbc44f87dd00aa)))) (q (q (q (w 0xc029845b024e 0x3852006c8831156 0x11043418761039e 0x6ac21080611bde) (w 0x15344c1867512be 0x38cc1a786510ca6 0xc4c00180531dae 0x824020401190ea)) (q (w 0x385418e87610946 0xc02980110142 0x187c68c88750626 0x116c455889f001a) (w 0x22401a801310ca 0x2d942fc86910062 0x13a46648888801b 0x10cc0b1401189ce))) (q (q (w 0x4c090800c8063 0x1dfc18e875e801b 0x3409a86908027 0x3b2c3b1400d96ca) (w 0x2ddc14887810ef6 0xdb44b48770806b 0x15618980388083 0x20e2006c0750019)) (q (w 0x1eb43fe882f1da2 0x3af41b684f880c3 0x186030876c80ff 0x25dc67580530081) (w 0x24a4105869511be 0x4142da80028083 0xc6444c4089801a 0x4ac451877b10de))))))) (q (q (q (q (q (q (w 0x3408280a900a6 0x3d6c19040978006 0x28e419882f0eda 0x1a5402988c50345) (w 0x375c105892911be 0x237c46280728177 0x1f5c452880d1736 0x21f442f877b1112)) (q (w 0x375c00280bb1e82 0x276c03782968177 0x52c0d581bf0492 0x36446ed89570ca6) (w 0x13d400680531c66 0x2002037c0030416 0x3ad205ec7710522 0x28c05d80bd00de))) (q (q (w 0x375c0028cd30006 0x1641e6800d002a 0x2ec05140c38b92 0x1942051c3cd000a) (w 0x23441f40bb83ea 0x3260068cd30ffa 0x740b2852b0a6d 0x1dc200ec3eb024e)) (q (w 0x191c42c87cf0322 0x134029869f123a 0xf7420f8ad70da2 0x320405180c9003a) (w 0xc1e680c3141a 0x546eb800519a6 0x14b4087404d801a 0x94458e85370136)))) (q (q (q (w 0x26e00683eb0c3a 0x82c45181f51019 0x14c71988df0ca2 0x24a2051c00d0006) (w 0x217c4008863028e 0x334c00180c90146 0x3400f40a3801a 0x7c5d980a2803f)) (q (w 0x375c026809b141a 0x1360068015000a 0x358462580331025 0x24a434f805312e6) (w 0x1dc403f88008137 0x24a434a88c50136 0x6043da407f8082 0x1a744ac807f0f62))) (q (q (w 0xc02680611252 0x1fe00680c5079a 0x1db474e80671cdd 0x1eb441987fd105e) (w 0x26e00680c50006 0x231462586d70301 0x340018e331b22 0x3940bc8c168187)) (q (w 0x3406180990566 0x31400180530416 0x1ea2061c0bd001a 0x30c064c7650522) (w 0xf34026807f0136 0x6f4317807080ff 0x23146b4892b0dae 0xa54145809f02de))))) (q (q (q (q (w 0x320c41c8061129a 0x1ff4417876d1082 0x1eb43e588351066 0x11c44f409b879a) (w 0x312c0b78779110a 0x1a5402988df1302 0x30e71988c50dae 0x20143b480471025)) (q (w 0x1b5c0d080c3100e 0x194c46286750d2a 0x11e02988df1c66 0x1e0407284330329) (w 0x264006809f0eea 0xc023800d0426 0x82402e87488187 0x17630d80030402))) (q (q (w 0x1bb43808a010a49 0x1a541778a990c0a 0x25dc10386f90e4e 0x27c1388f3111ca) (w 0x20041b6885d10ca 0x21643e788570ee2 0x158c001800d0186 0x9c44bb80728187)) (q (w 0x136c18d40cd92fa 0x9b4159822d01ee 0x1e94006807312ee 0xc0b787c30f6e) (w 0x1c402882bc81a3 0x1a74477895903de 0x27406882f30d2a 0x1eec3e1816f019a)))) (q (q (q (w 0x1d943d887b50f52 0xc06187a50f6e 0x1c402c8b5680e3 0x13404d83cd00fe) (w 0x182c54b40718006 0x219447280810dc6 0x215c3b8880106da 0x332023c003008e)) (q (w 0x1ea43dd87c302de 0x1edc3b287b10f6a 0x11e00180470f4a 0xc14880550ef1) (w 0x15652889830c62 0x20143b4832b1015 0xc719865100aa 0x375c02380bd0192))) (q (q (w 0xf3404d8071000a 0x292023c04d0006 0x9cc33581250002 0x24ac0de86310cb6) (w 0x3af40b78d690ca2 0x18414a827b0516 0x20bc3b68c831072 0x1eb43e588350ffa)) (q (w 0x1e22000c003001a 0x18640985eb155a 0x3adc2a3813f007d 0x1844c08ec502de) (w 0x237c462869505de 0x14c71980411b2e 0x9ec1098d5c807f 0xfe0068003007e)))))) (q (q (q (q (q (w 0xf4c17782111c59 0x25dc3a8861f0d2a 0x3cc41388d9718fa 0x1dc4400836d04f6) (w 0x11c0008003007e 0x8443c1403f809a 0x1a5430f83d3155a 0x8244bb87bd0e86)) (q (w 0xc4be82710416 0x16946eb40418f86 0x1ea43dd816f0082 0xc006803f0eca) (w 0xfe02680470002 0xa4402a82590ee5 0x118424b815080ab 0x20346a0805d07a6))) (q (q (w 0x154058820b0412 0x38cc32888c50d2a 0x12c5ab861d0006 0xfc05e8b57001a) (w 0x324023804d0002 0x11c0268001007e 0x20e4086806a8003 0xc4210403f8eda)) (q (w 0x1a2c0748b010c3e 0xc4c1388a1911b2 0xfdc01f8d9f02de 0xe4c6eb81a9141a) (w 0x6c401485e90222 0x11c0008107000e 0x60068003009a 0x4241f580db0171)))) (q (q (q (w 0x4bc08b4007801a 0x20c4014c2b3017e 0x20e400681050366 0x1eb4419876d1906) (w 0xf3400080070006 0x1d8c3cb80728063 0x2ab417980670f2a 0x19d40d088c50d2a)) (q (w 0x41402980890ca6 0x2e201fc003001a 0xa1c01f4047801a 0xfe0068079008e) (w 0x1f02014c00d0051 0x1ec13f87bd00b2 0xc0068105087a 0x12c01487b28097))) (q (q (w 0x1ed43b2800d00f2 0xa414380b88053 0x341e68031007e 0xfc40bb40298002) (w 0x31742118c0b0746 0x7cc4188e6d0142 0x20e43b68835020a 0x340148bb31076)) (q (w 0x194c4af86511306 0xc64187ad0112 0x25a018c001000e 0x2ddc062875b0056) (w 0x11c143892913d6 0xc04488c50d2a 0xde457e402b801a 0x7cc3d9867b0f82))))) (q (q (q (q (w 0x1ef400387bb0006 0x19ec043403f9766 0x1c018802b007e 0x7c00080291766) (w 0x1f4419400180ea 0xa600680010f5a 0x4015c3eb0485 0x1be2018c059001a)) (q (w 0x1eb43fe802f11ca 0x341c181050006 0x19c4648034805f 0x10f456c40358006) (w 0x17ac0a1403f8736 0xfc402804f0786 0x146a480350ed2 0xd640ba8dd7005e))) (q (q (w 0x136c0068383020a 0xfe00080310486 0x1ea43de8c670f75 0x375c017803f0eca) (w 0xd6412184db02ea 0x40068383020a 0xc602c80310006 0x4006811b0051)) (q (w 0x41404687fc8053 0xa4002800d0706 0x27c018883f141a 0x41c181050ffa) (w 0xa63d6876d001a 0xa441c816f1d55 0x1eb43b687fd013e 0x4140188a0d0006)))) (q (q (q (w 0xa600680010706 0x341f58c4500d1 0x3409e403f8002 0x3fa026c0010097) (w 0x80c47089830882 0x237c328818f1ad6 0x13e5cd8c79004a 0x78c1868c8115c1)) (q (w 0xe0c0828005143a 0x2a2202ac359001a 0x1540218025009e 0x145068003006a) (w 0x340008383020a 0x20140f1880c806b 0x1d2404a8e5900b6 0x1da440588110f4e))) (q (q (w 0x365c0028359006a 0x41c18105141a 0x375c01f8003001a 0xe0c0828031009a) (w 0xd6014800d0002 0x112c4ac8a791dcd 0x10413887b50d16 0x2902020c7c30f82)) (q (w 0x10404c8dd70566 0x1d943d487bb02de 0x2834014803f006a 0xe0c08280030062) (w 0x1d400f800d0002 0x5600680148003 0x363c43e820b13a1 0xa63da88331896)))))))) (q (q (q (q (q (q (w 0xc64178e6f1add 0x29d446f805306d9 0x2e6c46e8a14806b 0x1ef47a08a7d1132) (w 0x10638b8864807f 0x2c841d289dd0ca5 0x1bdc460803a8087 0x6f414486568077)) (q (w 0x24ac6c8898109be 0xfc0558b9b031e 0x1f5c42f8ec51112 0x343de883b1e82) (w 0x36ac019403f8006 0x2014409880d1002 0x342df80008067 0x1be43188038809b))) (q (q (w 0x2e6c47286510da2 0x320c41788391cda 0x20e201cc0ab0006 0x13e417883f0126) (w 0xda401a820f0bad 0x2274149843b04d6 0x2384029814f061e 0x1560558e330ca2)) (q (w 0x8f44c080370841 0xe7402a816f0626 0x294401183dd01ea 0x14c71986511306) (w 0x8e00280ab0006 0x175c210860519f5 0x239421d86d10e4e 0x165c1b688630102)))) (q (q (q (w 0x91a011c04f0046 0xde53c84c105d6 0xda027c1ad1411 0xc441d40378876) (w 0x386400c8c708063 0x664528aa11692 0x64765806f10c9 0xc0188b770022)) (q (w 0x21f476588828033 0x1b5c03280191066 0x19244ed86750d2a 0x2c843278653118a) (w 0xcc00480030156 0xc0068cd300ce 0x13400281090b92 0x25940df85228033))) (q (q (w 0x10c0a789571bb6 0x2ac02983a5061e 0x1302018c2890416 0x10e3058a9903a2) (w 0x383c34a836b1b16 0x1f3c43288e50dc6 0xd4147803110b2 0xfc01c80290416)) (q (w 0x142e480030156 0x6402680030066 0x2a3400786708053 0x14417d866f1532) (w 0x145428b86eb0dda 0x82c11e84df12ca 0x1f0c0b7803b18fe 0x1eec3de87b11d5a))))) (q (q (q (q (w 0x1edc3d687a90f6a 0x1400c80290f4a 0x1884001800d009a 0xb64057400f8212) (w 0x10d424984950022 0x2bac00489db0872 0x2c84033865315b2 0x3564055800d0006)) (q (w 0x4608480ab005e 0x6624a895d1d95 0x20144068813002e 0xc00280110ffa) (w 0x90c26d804b0056 0xd64006819f0736 0x19c3c14011801e 0x1ef43e18019002f))) (q (q (w 0xe6c00887ad0f6a 0x3c1ac8003033e 0x2b5c1ee801c801f 0x20cc641883f0876) (w 0x140068cd30006 0xc2c18680908023 0xf741f489830846 0x14c71980f50ca2)) (q (w 0x341f586ef0006 0xbec45e82e08033 0x231436b8043010a 0x38cc187839d031e) (w 0x1f6c43188ab00a6 0x1082014c0ab1122 0x309c0c4830d0da2 0xbe05582930876)))) (q (q (q (w 0xbc43180290031 0x341f5861b0006 0x2ec5cd40198156 0x644cd88811b1e) (w 0x334c00180ab0022 0x186c00a8005001a 0xc2a008c109001e 0x7401083e90092)) (q (w 0x2af41cd83a70e92 0x20144008ceb132a 0x5406786ef0022 0x340018cd307d6) (w 0x424007861b0002 0x363c02980408023 0x161c10089491906 0x18e42e3815b0a76))) (q (q (w 0x20c03b8009079e 0x10cc27780670356 0x74c1f3823f01e6 0x3415980b500da) (w 0xc084861b0002 0x2ac0118d588013 0x13a00cc0050006 0x2a6415e862f0406)) (q (w 0xdc01e82a1053a 0x204c04980a70e6a 0x2044400880b19d6 0x1f1c40387fd100a) (w 0x158c00480050032 0x3c30d80110006 0x113400b40098212 0xdc00282b30376)))))) (q (w 0x3bdc3da87c10f86 0x186c00680090f5a 0xf3a004c109001e 0xfa458785490106) (w 0xd640cf83fb0aee 0x424006800f0012 0x13 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,46),(2,14362787926),(3,1892535),(4,123157517418528),(5,4665484109443093376875582791737376),(6,115),(9,9445849982149989695504),(10,1892567),(13,141303419117632),(15,1294369),(18,26296202859673312393682958),(19,9597501504),(21,131956899176562),(22,888878731603387023764096483376),(27,37783396411919996394340384),(31,4868347819560867213300346294558752),(34,127001244278823),(35,1507511),(38,2040023),(43,1417387),(44,2040049),(47,1117024664486486130),(49,8892344040315849678878),(55,4685533758208033641640025139699734),(58,159),(60,12281938034),(68,157242443956255),(69,299607786041963093164753674254),(81,41210936219627833005802066018807578646),(84,12282388594),(86,100616455241842),(92,12349530226),(99,1117016964818460786),(101,134154512949362),(105,103366375350386),(112,136354609946738),(113,792352958149339777467081490464),(114,118761685434482),(121,8892299010916645781618),(130,12281856078),(132,256),(146,282280554021248159845097685010),(152,100616924930162),(169,17248731222),(170,108207716328559133046915136),(174,132506251927705),(199,86743637538542289527496718),(249,1843415),(286,108202698242195238399959087),(293,11142482000992471924750),(359,34155954825249060334985233),(392,123709354033359),(398,140752589103249),(418,614090802930859809130188169280),(438,8486430115490425069607),(500,14295916658),(501,15504007282),(502,15503999127),(516,195611150781955346336275677201),(632,123709286916303),(669,1117020816129196200),(715,1117005969499996217),(757,12215099446),(801,69518990660566599514447894),(826,3481903),(829,2040033),(1122,3383583),(1134,2941215),(1135,19647110820264355939139598),(1172,11806425149669892284448),(1211,3383607),(1217,3449175),(1238,19647258394225192422604814),(1254,13208413754460270542886),(1256,14508844000472858901004302),(1261,3481969),(1284,19647258394225192691040270),(1317,131951059410991),(1318,12282306713),(1320,3449191),(1435,136901480038553),(1441,2097367),(1485,10551929453568162258958),(1490,136355885252797),(1497,1974497),(1581,927828394320977935),(1583,13577312602188029493265),(1601,927828388952268815),(1641,127004197142558),(1653,7600878300365559554063),(1663,9150666051479267508390),(1669,131956563345578),(1679,124806650757288),(1699,8486430102296889712670),(1700,1704143),(1708,141302681043040),(1716,4665464295148024026030813487562774),(1717,9150620988537844391975),(1736,23878056036510077672480790),(1745,13960339598),(1800,176473763995662),(1817,10551893420373096783894),(1846,1035945575864393792),(1853,888878731603387024313852297264),(1858,2398346971400554930193),(1893,96718677764131256539545629),(1898,7261716728910819203424703360581662),(1915,1116992773749678110),(1923,1117024661197946937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2563793 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x340548b370001 0x1f02008c621001f 0x356401b88c50112 0x161c00d80e30d2a) (w 0x32c5d283030a76 0x15240eb8153090e 0x15c2ad80d301e6 0xa1c1538d1f0262)) (q (w 0x2e40598a4d01c2 0x4402c8079000e 0x400681090012 0x35ac6c888628013) (w 0x25dc1b682708023 0x24a446f869500a6 0x4610580110526 0xfa00bc67b0011))) (q (q (w 0x4605580030022 0x292c125804518bd 0x20ec00680030e9a 0x11a41a284208033) (w 0x5041f680d50866 0xfac000805f0032 0x20bc00a8005001a 0x194c4c189db0cea)) (q (w 0x320c1438e330ca2 0x1ff405580a3105e 0x5c00a80050006 0x340048bb30056) (w 0x165c0378f068033 0x5c05580a30526 0x33fc0ac8d0a8037 0x26b450481670356)))) (q (q (q (w 0x33ac3c4820b05be 0x6c40985eb101a 0x145d9802b0032 0x3400183eb002a) (w 0x8f200ac0170012 0x7cc0028b9b11ba 0x1ff441c883b0a26 0x23c09240198006)) (q (w 0x10240c7828d040a 0x2ac5cd80251ad2 0xc74002800b0e9a 0x320c00c861f1686) (w 0x24000800d105e 0x5c41f88350f96 0x1ff400a883902de 0xfa4188400b8006))) (q (q (w 0x2c6d184f10033 0x2e004800d004e 0x22c4e882090025 0xc7462d864302de) (w 0x2ac008815d0c3e 0x4600180010182 0x1d22009ce111d95 0x203430f831d1d0a)) (q (w 0x33ac3c482df0026 0xc00888130bd6 0x13c46a440118002 0x1400880138032) (w 0x3400a800b03e6 0x1e0a005c0170012 0x26b43de82df02ba 0x43d88c5b059e))))) (q (q (q (w 0xc3a1820902de 0x4e00680128023 0x13418e80110009 0x1eec3d480010c3a) (w 0x56009800d19a6 0xfc76a820b0059 0x7cc002801100c6 0x1f0c00a8ef70f82)) (q (w 0x1eb400480010026 0x3466987bb02de 0x16001800b0f52 0x39b422c80b701c9) (w 0x77c071883f02aa 0x136c098805701a6 0xaac15380c71a3e 0x294434a8047050e))) (q (q (w 0x40448651118a 0x3408283831766 0x2732005c00f000e 0x351c0b382871cf6) (w 0x2cc3d980ad0502 0xe0c054800103e6 0xc1058079020a 0x2ecc3de87c10a26)) (w 0x1eb400387bb001a 0x24002800f0016 0x75003e 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h67 h77 h95 h96 h97 h109 h117 h119 h123 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563793 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4038,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1182,(R u34 Z2137 34),(R u61 Z3182 61)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R (R Z1390 u95 95) u123 123),(R u109 Z2313 109),Z3560⟩,⟨(R u77 Z752 77),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨(R u67 Z960 67),Z1955,Z2905,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4058,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1215,(R (R Z2195 u47 47) u59 59),(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z519,Z4162,Z519,Z519⟩,Z1412,Z2368,Z3620⟩,⟨Z790,(R u67 Z1781 67),Z2670,Z3861⟩,⟨(R u82 Z1008 82),Z2016,Z2948,Z3959⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4078 u96 96) u126 126),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1288,Z2233,Z3395⟩,⟨Z565,(R u61 Z1465 61),(R (R Z2458 u47 47) u64 64),Z3688⟩,⟨Z821,(R u98 Z1827 98),(R u117 Z2733 117),Z3896⟩,⟨(R u18 Z1082 18),Z2045,Z3001,Z3979⟩⟩,⟨⟨⟨Z336,Z4111,Z336,Z336⟩,(R u82 Z1329 82),Z2261,Z3495⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z1525,(R u117 Z2525 117),Z3763⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R Z2805 u126 126),(R Z3917 u126 126)⟩,⟨(R u82 Z1121 82),Z2068,Z3111,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4043,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1190,(R u98 Z2152 98),(R u61 Z3186 61)⟩,⟨⟨(R u1 Z414 1),Z4145,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1395,(R (R u109 Z2323 109) u125 125),Z3577⟩,⟨Z778,(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),Z3826⟩,⟨Z970,(R Z1980 u47 47),(R Z2909 u119 119),Z3944⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,(R Z1230 u96 96),Z2218,Z3324⟩,⟨⟨Z528,(R Z4166 u126 126),Z528,Z528⟩,Z1424,(R u127 Z2414 127),Z3637⟩,⟨Z794,(R u67 Z1791 67),Z2679,Z3865⟩,⟨Z1021,Z2021,(R (R Z2961 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨Z309,Z4087,Z309,Z309⟩,(R u18 Z1299 18),Z2241,Z3452⟩,⟨Z598,(R (R Z1495 u95 95) u125 125),Z2475,Z3716⟩,⟨(R Z829 u96 96),(R u98 Z1839 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3901⟩,⟨(R u18 Z1089 18),Z2052,Z3071,Z3985⟩⟩,⟨⟨⟨Z346,Z4116,Z346,Z346⟩,Z1341,Z2267,Z3517⟩,⟨(R Z695 u13 13),(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),Z3771⟩,⟨Z922,(R u34 Z1918 34),(R (R Z2880 u55 55) u64 64),Z3923⟩,⟨(R Z1150 u31 31),(R u109 Z2096 109),Z3116,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4048,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1197,(R u98 Z2160 98),Z3196⟩,⟨⟨(R Z483 u2 2),Z4149,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1400,Z2343,Z3602⟩,⟨Z782,Z1752,Z2647,Z3831⟩,⟨(R u18 Z982 18),(R Z2005 u119 119),(R u61 Z2918 61),Z3949⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4068 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1260,(R Z2222 u123 123),Z3333⟩,⟨Z545,Z1436,(R u127 (R u109 Z2422 109) 127),Z3661⟩,⟨Z804,(R u34 Z1800 34),Z2690,Z3871⟩,⟨Z1051,Z2029,Z2966,Z3969⟩⟩,⟨⟨⟨Z316,Z4099,Z316,Z316⟩,(R u18 Z1306 18),Z2252,Z3463⟩,⟨Z614,Z1503,Z2483,Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1877 u45 45) u53 53),Z2767,Z3906⟩,⟨(R u82 Z1107 82),Z2056,Z3091,Z3995⟩⟩,⟨⟨⟨Z373,Z4121,Z373,Z373⟩,(R (R Z1366 u31 31) u59 59),Z2271,Z3536⟩,⟨Z723,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨(R Z938 u3 3),(R u98 Z1936 98),Z2896,Z3928⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),(R Z3120 u123 123),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4053,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1203,Z2174,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1404,(R u109 Z2357 109),Z3616⟩,⟨Z786,Z1777,Z2655,Z3849⟩,⟨(R u82 Z997 82),(R Z2010 u119 119),(R u61 Z2931 61),Z3954⟩⟩,⟨⟨⟨Z288,(R Z4073 u96 96),Z288,Z288⟩,Z1274,Z2228,Z3341⟩,⟨(R u67 Z555 67),(R Z1446 u96 96),(R u127 Z2428 127),Z3680⟩,⟨Z812,(R u34 Z1811 34),Z2696,Z3875⟩,⟨(R (R Z1070 u69 69) u81 81),Z2041,Z2989,Z3974⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4106,(R u67 Z332 67),(R u67 Z332 67)⟩,(R u82 Z1322 82),Z2256,Z3488⟩,⟨(R u77 Z647 77),Z1513,Z2487,Z3759⟩,⟨(R u82 Z906 82),(R u117 (R u109 Z1892 109) 117),(R u117 Z2782 117),Z3912⟩,⟨(R u82 Z1114 82),Z2062,(R (R Z3096 u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨Z399,Z4134,Z399,Z399⟩,Z1375,(R u109 Z2304 109),Z3543⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2598,Z3792⟩,⟨Z950,(R u98 Z1943 98),Z2900,Z3934⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),(R u63 (R u61 Z3125 61) 63),(R Z4033 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4039,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1184,(R u98 Z2145 98),(R u61 Z3183 61)⟩,⟨⟨Z404,(R Z4140 u126 126),Z404,Z404⟩,(R (R Z1392 u95 95) u123 123),(R u109 (R u77 Z2315 77) 109),Z3561⟩,⟨(R u77 Z754 77),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨Z961,Z1958,(R Z2906 u119 119),Z3940⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4059,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1218,(R (R Z2196 u47 47) u59 59),Z3317⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,Z1413,Z2370,Z3632⟩,⟨Z791,(R u67 Z1782 67),Z2671,Z3862⟩,⟨(R u82 Z1009 82),Z2017,Z2958,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z300,Z4079,Z300,Z300⟩,(R u18 Z1293 18),Z2235,Z3417⟩,⟨Z572,(R u77 Z1479 77),(R (R Z2459 u47 47) u64 64),Z3697⟩,⟨(R Z824 u96 96),(R u98 Z1828 98),(R u117 Z2745 117),Z3897⟩,⟨(R u18 Z1083 18),Z2046,Z3007,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4112,(R u67 Z343 67),(R u67 Z343 67)⟩,(R u82 Z1331 82),Z2262,Z3496⟩,⟨Z671,Z1532,(R (R Z2538 u81 81) u97 97),Z3764⟩,⟨(R u82 Z914 82),(R u34 Z1912 34),Z2859,Z3918⟩,⟨Z1126,(R Z2089 u45 45),Z3113,(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4044,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1191,(R u98 Z2154 98),(R u61 Z3187 61)⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1397,Z2329,Z3578⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3828⟩,⟨(R u18 Z972 18),(R (R Z1982 u47 47) u55 55),(R Z2910 u119 119),Z3945⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4064 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1234 u96 96),(R Z2219 u123 123),Z3325⟩,⟨⟨Z531,(R Z4167 u126 126),Z531,Z531⟩,Z1428,(R u127 Z2416 127),Z3639⟩,⟨Z795,(R u67 Z1792 67),Z2680,Z3866⟩,⟨Z1023,Z2025,(R Z2963 u125 125),Z3965⟩⟩,⟨⟨⟨Z310,Z4091,Z310,Z310⟩,(R u18 Z1302 18),Z2242,Z3458⟩,⟨Z610,Z1500,Z2477,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R (R u117 Z2751 117) u125 125),Z3902⟩,⟨(R u18 Z1093 18),Z2053,Z3085,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z353,Z4117,Z353,Z353⟩,Z1349,Z2268,Z3521⟩,⟨(R u77 Z698 77),Z1617,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z924,(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z3924⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2102 109),Z3117,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z4049 u126 126),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1199,(R u98 Z2161 98),Z3197⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,Z1401,Z2344,Z3613⟩,⟨Z783,Z1763,Z2652,Z3832⟩,⟨(R u18 Z983 18),(R Z2007 u119 119),(R u61 Z2919 61),Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4070 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1262,Z2223,Z3335⟩,⟨(R u67 Z546 67),Z1440,(R u127 (R u109 Z2424 109) 127),Z3665⟩,⟨Z805,(R u34 Z1801 34),Z2691,Z3872⟩,⟨(R u117 Z1053 117),Z2031,Z2969,Z3970⟩⟩,⟨⟨⟨Z320,(R Z4101 u126 126),Z320,Z320⟩,(R u18 Z1308 18),Z2253,Z3464⟩,⟨Z615,Z1504,Z2484,Z3726⟩,⟨(R u18 Z891 18),(R u109 Z1880 109),Z2768,Z3907⟩,⟨(R u82 Z1108 82),Z2057,(R (R Z3092 u59 59) u64 64),Z3999⟩⟩,⟨⟨⟨Z377,Z4122,Z377,Z377⟩,(R (R Z1367 u31 31) u59 59),Z2273,Z3539⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨(R Z941 u3 3),(R u98 Z1937 98),Z2897,Z3929⟩,⟨Z1156,(R u34 Z2122 34),(R Z3121 u123 123),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4054,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1211,Z2179,(R u127 Z3295 127)⟩,⟨⟨Z513,Z4155,Z513,Z513⟩,Z1406,(R u109 Z2359 109),Z3617⟩,⟨Z787,Z1778,Z2656,Z3854⟩,⟨(R u82 Z998 82),Z2011,Z2932,Z3955⟩⟩,⟨⟨⟨Z289,(R Z4075 u96 96),Z289,Z289⟩,(R (R Z1282 u73 73) u81 81),Z2229,Z3359⟩,⟨(R u67 Z556 67),Z1447,Z2435,Z3683⟩,⟨Z814,(R u34 Z1813 34),Z2697,Z3878⟩,⟨Z1076,Z2042,Z2990,Z3975⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4107,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u82 Z1323 82),Z2257,Z3489⟩,⟨(R u109 (R u77 Z648 77) 109),Z1514,Z2488,Z3760⟩,⟨(R u82 Z907 82),Z1905,(R u117 Z2783 117),Z3914⟩,⟨(R u82 Z1115 82),Z2063,Z3108,Z4013⟩⟩,⟨⟨⟨Z400,Z4135,Z400,Z400⟩,Z1381,(R u109 (R u77 Z2306 77) 109),Z3550⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2604,Z3793⟩,⟨(R u67 Z951 67),(R u98 Z1944 98),Z2902,Z3936⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),(R u63 (R u61 Z3128 61) 63),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4041,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1185,(R u98 Z2148 98),(R u61 Z3184 61)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,(R (R Z1393 u95 95) u123 123),(R u109 (R u77 Z2317 77) 109),Z3572⟩,⟨(R Z775 u95 95),(R u98 Z1737 98),Z2623,Z3816⟩,⟨(R u67 Z962 67),Z1965,(R Z2907 u119 119),Z3941⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4061,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1224,Z2211,Z3318⟩,⟨⟨Z524,(R Z4164 u126 126),Z524,Z524⟩,Z1418,(R Z2381 u126 126),Z3633⟩,⟨Z792,Z1789,Z2673,Z3863⟩,⟨(R u82 Z1011 82),Z2019,(R (R Z2959 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨Z302,Z4081,Z302,Z302⟩,(R u18 Z1296 18),Z2236,Z3434⟩,⟨Z588,(R u77 Z1481 77),(R (R Z2460 u47 47) u64 64),Z3703⟩,⟨(R Z826 u96 96),(R u98 Z1836 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3898⟩,⟨(R u18 Z1087 18),Z2047,(R Z3016 u126 126),Z3981⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z4113 u126 126),(R u67 Z344 67),(R u67 Z344 67)⟩,(R u82 Z1332 82),Z2265,Z3498⟩,⟨Z690,Z1534,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1916 34),Z2875,Z3919⟩,⟨Z1129,(R u109 Z2091 109),Z3114,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4046,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1192,(R u98 Z2157 98),Z3194⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,Z2341,Z3579⟩,⟨Z780,Z1746,(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨(R u18 Z974 18),(R (R Z1983 u47 47) u55 55),Z2911,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4065 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1235,(R Z2220 u123 123),Z3327⟩,⟨(R u67 Z543 67),Z1429,(R u127 Z2418 127),Z3641⟩,⟨Z796,(R Z1793 u97 97),Z2681,Z3868⟩,⟨Z1026,Z2026,(R (R Z2964 u123 123) u125 125),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z314,Z4095,Z314,Z314⟩,(R u18 Z1303 18),Z2247,Z3460⟩,⟨Z612,Z1501,Z2478,Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3903 u96 96)⟩,⟨(R u18 Z1094 18),Z2054,Z3086,Z3989⟩⟩,⟨⟨⟨Z361,Z4118,Z361,Z361⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3524⟩,⟨(R u77 Z702 77),(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨Z926,(R u34 Z1923 34),(R (R Z2883 u55 55) u64 64),(R Z3925 u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),(R Z3118 u123 123),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4050 u96 96),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1200,Z2166,(R Z3203 u64 64)⟩,⟨⟨Z498,(R Z4151 u126 126),Z498,Z498⟩,Z1402,Z2345,Z3614⟩,⟨Z784,(R Z1768 u3 3),Z2653,Z3847⟩,⟨(R u18 Z984 18),(R Z2008 u119 119),Z2922,Z3952⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4071 u96 96),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1265,Z2224,Z3337⟩,⟨(R u67 Z547 67),(R Z1441 u96 96),(R u127 Z2425 127),Z3668⟩,⟨Z808,(R u34 Z1802 34),Z2692,Z3873⟩,⟨(R u117 Z1058 117),Z2039,Z2977,Z3972⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4103,(R Z321 u3 3),(R Z321 u3 3)⟩,(R u82 Z1316 82),Z2254,Z3465⟩,⟨Z616,Z1510,Z2485,Z3756⟩,⟨(R u18 Z894 18),(R u117 Z1881 117),(R Z2776 u53 53),Z3909⟩,⟨(R u82 Z1109 82),Z2059,(R (R Z3093 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨Z378,(R Z4123 u126 126),Z378,Z378⟩,Z1369,Z2275,Z3540⟩,⟨(R (R Z745 u13 13) u31 31),(R u34 (R u1 Z1663 1) 34),Z2594,Z3789⟩,⟨Z948,(R u98 Z1938 98),Z2898,Z3931⟩,⟨Z1158,(R u34 Z2125 34),(R Z3122 u123 123),Z4031⟩⟩⟩,⟨⟨⟨⟨Z141,Z4056,Z141,Z141⟩,Z1212,(R (R Z2191 u47 47) u59 59),(R u127 Z3296 127)⟩,⟨⟨Z515,Z4156,Z515,Z515⟩,Z1407,(R u109 Z2362 109),Z3618⟩,⟨Z788,(R u67 Z1779 67),Z2664,Z3858⟩,⟨(R u82 Z1000 82),Z2013,Z2946,Z3957⟩⟩,⟨⟨⟨Z293,(R Z4076 u96 96),Z293,Z293⟩,(R (R Z1285 u73 73) u81 81),Z2230,Z3375⟩,⟨Z557,(R u61 Z1454 61),Z2446,Z3684⟩,⟨Z816,(R u34 Z1814 34),Z2699,Z3881⟩,⟨(R u18 Z1077 18),Z2043,Z2994,Z3977⟩⟩,⟨⟨⟨Z334,Z4108,Z334,Z334⟩,(R u82 Z1325 82),Z2258,Z3491⟩,⟨(R u109 (R u77 Z654 77) 109),Z1515,(R Z2511 u53 53),Z3761⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R u117 Z2789 117),Z3915⟩,⟨(R u82 Z1119 82),Z2064,Z3109,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z401,Z4137,Z401,Z401⟩,(R Z1388 u95 95),(R u109 Z2307 109),Z3553⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),(R u34 Z1723 34),(R (R Z2615 u55 55) u59 59),Z3794⟩,⟨Z952,(R u98 Z1948 98),Z2903,Z3937⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2132 34),(R u63 (R u61 Z3137 61) 63),(R Z4035 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4042,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1187,(R u98 Z2151 98),(R u61 Z3185 61)⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1394,(R u109 (R u77 Z2320 77) 109),Z3575⟩,⟨Z777,(R u98 Z1739 98),Z2624,Z3823⟩,⟨(R u67 Z963 67),(R (R Z1979 u47 47) u55 55),(R Z2908 u119 119),Z3943⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,Z1227,(R Z2217 u123 123),Z3319⟩,⟨⟨Z525,Z4165,Z525,Z525⟩,Z1423,(R u127 (R u109 Z2411 109) 127),Z3635⟩,⟨Z793,(R u67 Z1790 67),Z2678,Z3864⟩,⟨(R u82 Z1012 82),Z2020,(R (R Z2960 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨Z308,Z4085,Z308,Z308⟩,(R u18 Z1297 18),Z2240,Z3439⟩,⟨Z590,(R u77 Z1490 77),Z2473,Z3706⟩,⟨(R Z827 u96 96),(R u98 Z1837 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3900⟩,⟨(R u18 Z1088 18),Z2051,(R Z3017 u126 126),Z3983⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4115,(R u67 Z345 67),(R u67 Z345 67)⟩,(R u82 Z1334 82),Z2266,Z3505⟩,⟨(R Z694 u13 13),(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),Z3769⟩,⟨Z917,(R u34 Z1917 34),Z2878,Z3922⟩,⟨Z1135,Z2093,Z3115,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4047,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1196,(R u98 Z2158 98),Z3195⟩,⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1399,Z2342,Z3582⟩,⟨Z781,Z1751,(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),Z2912,Z3947⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4067 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1239,(R Z2221 u123 123),Z3328⟩,⟨Z544,Z1430,(R u127 (R u109 Z2420 109) 127),Z3644⟩,⟨Z797,Z1799,Z2682,Z3870⟩,⟨(R Z1048 u53 53),Z2028,Z2965,Z3967⟩⟩,⟨⟨⟨Z315,Z4097,Z315,Z315⟩,(R u18 Z1305 18),Z2250,Z3462⟩,⟨Z613,Z1502,Z2482,Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2753,Z3904⟩,⟨(R u82 Z1103 82),Z2055,Z3087,Z3993⟩⟩,⟨⟨⟨Z362,Z4120,Z362,Z362⟩,(R (R Z1364 u31 31) u59 59),Z2270,Z3525⟩,⟨(R u77 Z704 77),(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨Z935,(R u98 Z1932 98),(R (R Z2884 u55 55) u64 64),Z3926⟩,⟨(R (R Z1154 u31 31) u55 55),Z2117,(R Z3119 u123 123),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4051,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1202,Z2170,(R u127 Z3251 127)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4152 u126 126),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1403,(R u109 Z2356 109),Z3615⟩,⟨Z785,(R Z1770 u3 3),Z2654,Z3848⟩,⟨(R u18 Z985 18),(R Z2009 u119 119),(R u61 Z2929 61),Z3953⟩⟩,⟨⟨⟨Z287,(R Z4072 u96 96),Z287,Z287⟩,Z1268,Z2226,Z3339⟩,⟨Z548,(R Z1442 u96 96),(R u127 Z2427 127),Z3670⟩,⟨Z810,(R u34 Z1810 34),Z2693,Z3874⟩,⟨(R u117 Z1064 117),Z2040,Z2978,Z3973⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4105,(R u67 Z331 67),(R u67 Z331 67)⟩,(R u82 Z1319 82),Z2255,Z3467⟩,⟨Z617,Z1512,Z2486,Z3758⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 (R u109 Z1886 109) 117),(R Z2778 u53 53),Z3911⟩,⟨(R u82 Z1113 82),Z2061,(R (R Z3094 u59 59) u64 64),Z4009⟩⟩,⟨⟨⟨Z395,Z4133,Z395,Z395⟩,Z1370,(R u109 Z2303 109),Z3542⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2597,Z3791⟩,⟨(R u67 Z949 67),(R u98 Z1942 98),Z2899,Z3933⟩,⟨(R Z1176 u95 95),(R u34 Z2126 34),Z3123,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4057,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1214,(R (R Z2193 u47 47) u59 59),(R u127 Z3298 127)⟩,⟨⟨Z518,(R Z4157 u126 126),Z518,Z518⟩,Z1411,(R u109 Z2364 109),Z3619⟩,⟨Z789,Z1780,Z2665,Z3860⟩,⟨(R u82 Z1007 82),Z2014,Z2947,Z3958⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4077 u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1286 u73 73) u81 81),Z2231,Z3388⟩,⟨(R u67 Z558 67),(R u61 Z1456 61),(R (R Z2456 u47 47) u64 64),Z3686⟩,⟨Z818,(R u98 Z1826 98),(R u117 Z2732 117),Z3895⟩,⟨(R u18 Z1081 18),Z2044,Z2995,Z3978⟩⟩,⟨⟨⟨Z335,Z4110,Z335,Z335⟩,(R u82 Z1328 82),Z2259,Z3493⟩,⟨(R u109 (R u77 Z660 77) 109),Z1516,(R Z2513 u53 53),Z3762⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z2795,Z3916⟩,⟨(R u82 Z1120 82),Z2067,Z3110,Z4017⟩⟩,⟨⟨⟨Z402,Z4138,Z402,Z402⟩,(R (R Z1389 u95 95) u123 123),(R u109 (R u77 Z2311 77) 109),Z3559⟩,⟨(R u77 Z751 77),(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨(R u67 Z953 67),(R u98 Z1950 98),Z2904,Z3938⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
