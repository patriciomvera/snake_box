import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2563448 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 15033213024) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 132503030849705) (lf 133605361377491) (lf 68727329415253)) (node (lf 1237015) (lf 101717107974297) (lf 123709622395033) (lf 3195205)) (node (lf 18144022437905) (lf 1679561) (lf 1013430876934635680) (lf 10469228572)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 129758144315562) (lf 117659958689846))) (node (node (node (lf 1663119) (lf 16643981413) (lf 1663119) (lf 1663119)) (lf 133603213631667) (lf 16443416787) (lf 66528238960728)) (node (lf 84122774184073) (lf 102816351084699) (lf 1810525) (lf 3342691)) (node (lf 123705863938193) (lf 117661570236615) (lf 1941733) (lf 11677319198)) (node (lf 1053944579064430763) (lf 113813078204559) (lf 7584211051) (lf 12483076154))) (node (node (node (lf 43433863667727) (lf 136355683172466) (lf 43433863667727) (lf 43433863667727)) (lf 12416622741) (lf 119311441748119) (lf 909407)) (node (lf 1269787) (lf 8389107741) (lf 121510733455517) (lf 95667175669776)) (node (lf 1876149) (lf 15638143177) (lf 1908841) (lf 11677319203)) (node (lf 15906218125) (lf 53331750363153) (lf 62129722499121) (lf 16643981379))) (node (node (lf 6493974569610265067656) (lf 101167352135830) (lf 53332287332377) (lf 3195173)) (node (lf 121508719730843) (lf 4228243487) (lf 6376054863) (lf 10200793112)) (node (lf 1384489) (lf 14698537163) (lf 1925227) (lf 11677491246)) (node (lf 1450033) (lf 123709085524113) (lf 64329148424243) (lf 15369683030)))) (node (node (node (node (lf 4765048839) (lf 131956428636256) (lf 4765048839) (lf 4765048839)) (lf 1080961229026328744) (lf 133055538446547) (lf 112434676543674628493180980)) (node (lf 30238650327059) (lf 136901614297241) (lf 51133398278171) (lf 3342663)) (node (lf 53328528793617) (lf 1876173) (lf 106994141352965631956762658) (lf 113260167282716)) (node (lf 10994736874783114616866) (lf 8707854109071898132620) (lf 68727060930667) (lf 15369420854))) (node (node (node (lf 909820593553129612) (lf 128658296356966) (lf 909820593553129612) (lf 909820593553129612)) (lf 3825639475) (lf 16443482325) (lf 16712114409)) (node (lf 101715631349911) (lf 103366643761306) (lf 53332555816989) (lf 3244397)) (node (lf 123156108083344) (lf 5436416071) (lf 495453140528414790) (lf 13825064990)) (node (lf 4094042157) (lf 114363102445710) (lf 7449960551) (lf 131953878499386))) (node (node (lf 13892968591) (lf 16443154581) (lf 118761685926038) (lf 2040049)) (node (lf 32437673615379) (lf 103916332548252) (lf 1008927827197329612) (lf 113259361976336)) (node (lf 56628540203047) (lf 1663051) (lf 66527500754985) (lf 13825064995)) (node (lf 61026184060967) (lf 132505178595533) (lf 508967238280806448) (lf 123159127523406))) (node (node (lf 7674638256168252850312) (lf 1515577) (lf 103971162662587912732344344) (lf 3326245)) (node (lf 6936696433977169445004) (lf 4094107681) (lf 53332555800657) (lf 10201096216)) (node (lf 3825541129) (lf 1679437) (lf 61030076801099) (lf 123156980039726)) (node (lf 3288719377) (lf 8265082710607389065360) (lf 63228495937586) (lf 133055269191766)))) (node (node (node (node (lf 109962438246537) (lf 15435874405) (lf 109962438246537) (lf 109962438246537)) (lf 1466419) (lf 7852433491) (lf 134706483601589)) (node (lf 47832447049751) (lf 1116994424494424216) (lf 423388398255423514) (lf 3342667)) (node (lf 53328528777241) (lf 47834058006599) (lf 133056343867619) (lf 15369207836)) (node (lf 129204361732267) (lf 61028197556295) (lf 132507057873101) (lf 133053121708086))) (node (node (node (lf 11611119757) (lf 15436054630) (lf 11611119757) (lf 11611119757)) (lf 3825639445) (lf 1761367) (lf 136904835801273)) (node (lf 119307280490633) (lf 4094124077) (lf 68725987057749) (lf 3309941)) (node (lf 811043) (lf 7047159881) (lf 128108608643271) (lf 827422)) (node (lf 7315365933) (lf 53331750412361) (lf 7449927727) (lf 13825065027))) (node (node (lf 2951695242168969052168) (lf 279253966913945622) (lf 53332287348821) (lf 3162371)) (node (lf 14698127515) (lf 516151) (lf 1008927826794610844) (lf 15369109520)) (node (lf 100617059377319) (lf 12175328519691929477186) (lf 108807751456828358694338600) (lf 15435874339)) (node (lf 4058562945234340462606) (lf 114912858284177) (lf 16175177905) (lf 128656685744206))) (node (node (lf 3422773267) (lf 8120639543) (lf 123709622509769) (lf 3244331)) (node (lf 8117414155484147122316) (lf 34088887386144) (lf 436900847076114464) (lf 123155503644696)) (node (lf 11342766217) (lf 7315529805) (lf 495454789460115498) (lf 128654538260526)) (node (lf 7583703085) (lf 8855446076609772716176) (lf 133605898215603) (lf 14630559834)))) (node (node (node (node (lf 1400973) (lf 16107044965) (lf 1400973) (lf 1400973)) (lf 92487031319405306755432466) (lf 7852499029) (lf 66528306077785)) (node (lf 14362787991) (lf 279256166205571098) (lf 990912328639266970) (lf 3318163)) (node (lf 6509830169) (lf 118211393167559) (lf 893029) (lf 133051376877596)) (node (lf 12550791339) (lf 4058707078016750108686) (lf 1080994218402152652) (lf 113262180548666))) (node (node (node (lf 1171471) (lf 15704490090) (lf 1171471) (lf 1171471)) (lf 12685058227) (lf 423386749323591702) (lf 68727262249052)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 68725718491165) (lf 3219847)) (node (lf 1482921) (lf 13490512009) (lf 127558852821190) (lf 16107044894)) (node (lf 12685025453) (lf 62127843434513) (lf 62129856946225) (lf 15435874371))) (node (node (lf 114908697059465) (lf 101717107957911) (lf 53332287348761) (lf 3326211)) (node (lf 1286173) (lf 4228341807) (lf 6510338079) (lf 133050571571216)) (node (lf 100067236446375) (lf 129207314784459) (lf 136904835915945) (lf 16643981347)) (node (lf 96768768688294) (lf 132506252353741) (lf 132506789224625) (lf 13825441870))) (node (node (lf 117108525703317) (lf 8120639541) (lf 119311441666201) (lf 3309875)) (node (lf 18144022470681) (lf 680003) (lf 15101305041) (lf 131951596797976)) (node (lf 15637815465) (lf 14027432139) (lf 129207851638955) (lf 11677958190)) (node (lf 91882494582086001678942224) (lf 102158438020455122562727954) (lf 133605831098546) (lf 131956025983066))))) (node (node (node (node (node (lf 2617319431) (lf 15369764960) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 119861130461395) (lf 68727597867093)) (node (lf 30238650343447) (lf 136901614297269) (lf 9150593986187843240136) (lf 3227973)) (node (lf 2214846489) (lf 1745097) (lf 1859683) (lf 95667980976156)) (node (lf 1400875) (lf 15906611405) (lf 1062978719843958954) (lf 119858981978166))) (node (node (node (lf 1400987) (lf 16644874360) (lf 1400987) (lf 1400987)) (lf 102266796671155) (lf 14295916693) (lf 66528238960696)) (node (lf 101715094462613) (lf 846779546229620890) (lf 53332555817045) (lf 3211625)) (node (lf 123705863905425) (lf 126457663258823) (lf 2007269) (lf 12214255646)) (node (lf 1417261) (lf 114363102478534) (lf 7584211047) (lf 15369453626))) (node (node (node (lf 11745239183) (lf 16241361010) (lf 11745239183) (lf 11745239183)) (lf 16443187381) (lf 119311441649815) (lf 909375)) (node (lf 32437673631771) (lf 103916399665309) (lf 121510733389981) (lf 100065222246416)) (node (lf 125356406571176) (lf 14564270217) (lf 66528037642343) (lf 12214255651)) (node (lf 8707709976289488486540) (lf 62128917192721) (lf 62129454063665) (lf 1015875))) (node (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 66526963769417) (lf 3227941)) (node (lf 121508719763613) (lf 4228358201) (lf 6376054815) (lf 95667712540696)) (node (lf 3288670247) (lf 15772278987) (lf 61030211084387) (lf 113261375242286)) (node (lf 3288719405) (lf 132505178546321) (lf 63779392733266) (lf 126458199326806)))) (node (node (node (node (lf 92919001391241) (lf 133055940280416) (lf 92919001391241) (lf 92919001391241)) (lf 1080961229026328720) (lf 1744981) (lf 112434676557187076642734132)) (node (lf 47830836371475) (lf 136901614182553) (lf 423388948615282762) (lf 3162443)) (node (lf 6509830175) (lf 1876181) (lf 106994141370980030466244642) (lf 117658213859356)) (node (lf 10994736881380184383522) (lf 1695823) (lf 68727060930637) (lf 126456051843126))) (node (node (node (lf 10537279629) (lf 131956831289446) (lf 10537279629) (lf 10537279629)) (lf 4094074931) (lf 14832803989) (lf 16712114393)) (node (lf 119307817394327) (lf 102816283967642) (lf 68725718605909) (lf 3309933)) (node (lf 319523) (lf 5973286983) (lf 495453140528414758) (lf 14362001438)) (node (lf 3288702989) (lf 113813011087502) (lf 7449960527) (lf 133053390143546))) (node (node (lf 113261375783055) (lf 9002857885867424759956) (lf 118761685827734) (lf 2040033)) (node (lf 50029859659795) (lf 103916332482716) (lf 1008927827197329564) (lf 117657408552976)) (node (lf 56628540137479) (lf 58829979639883) (lf 66528037642313) (lf 14362001443)) (node (lf 4058562945784431853606) (lf 114912858316945) (lf 508967238012370992) (lf 13825253454))) (node (node (lf 7674638256168252833928) (lf 3825655861) (lf 123709622509781) (lf 3162407)) (node (lf 8117288054694580748428) (lf 3825606689) (lf 53332555735073) (lf 113259898847256)) (node (lf 7046897705) (lf 5436448843) (lf 495455339820105802) (lf 11677769774)) (node (lf 7583703087) (lf 8855378520966094717072) (lf 134706483716307) (lf 136353804124246)))) (node (node (node (node (lf 109962438312073) (lf 15436914790) (lf 109962438312073) (lf 109962438312073)) (lf 32439284441139) (lf 6241853525) (lf 1103514964915290292)) (node (lf 118209782161559) (lf 1531963) (lf 121510733439179) (lf 3244369)) (node (lf 2214830097) (lf 56630151028807) (lf 133056612303075) (lf 126454307012636)) (node (lf 12550774955) (lf 4058707078566841499718) (lf 132507057873069) (lf 136351656640566))) (node (node (node (lf 13758603405) (lf 131957099724906) (lf 13758603405) (lf 13758603405)) (lf 7852204085) (lf 52232775721031) (lf 1121530463204868280)) (node (lf 119309428007061) (lf 4094124061) (lf 68725987057741) (lf 3342709)) (node (lf 434217) (lf 14027399367) (lf 128108608643239) (lf 1875998)) (node (lf 11879686315) (lf 62127843434569) (lf 7449731119) (lf 14362001475))) (node (node (lf 79724190736521) (lf 279253966913847318) (lf 66526426882133) (lf 3187075)) (node (lf 120409073885339) (lf 516143) (lf 6510338139) (lf 126453501706256)) (node (lf 127005338443943) (lf 120410416455883) (lf 132506789404873) (lf 15704342563)) (node (lf 97318524477583) (lf 132506252353743) (lf 132507057660081) (lf 131955220676686))) (node (node (lf 5570453523) (lf 66524279136297) (lf 136904298930391) (lf 3326251)) (node (lf 8117414157133615890572) (lf 34088618950688) (lf 436900846807679008) (lf 15369175064)) (node (lf 15637749927) (lf 5436448781) (lf 130307900334283) (lf 131953073193006)) (node (lf 3288670225) (lf 1728595) (lf 134156727894226) (lf 15369715802)))) (node (node (node (node (lf 1663117) (lf 16108003440) (lf 1663117) (lf 1663117)) (lf 102816619602099) (lf 7852433429) (lf 66528306077753)) (node (lf 1253401) (lf 279255615845777434) (lf 120960977617050) (lf 3162467)) (node (lf 6509830161) (lf 127007486189767) (lf 958565) (lf 136349911810076)) (node (lf 129205167055019) (lf 114912858300615) (lf 1080994218402152620) (lf 117660227125306))) (node (node (node (lf 25840603766799) (lf 133057014022256) (lf 25840603766799) (lf 25840603766799)) (lf 12148170901) (lf 423386749323493398) (lf 68727262249020)) (node (lf 7969822186296669536392) (lf 8389107765) (lf 123709890978005) (lf 83572547584016)) (node (lf 1876137) (lf 14564335817) (lf 127558852821158) (lf 16241279006)) (node (lf 15906250925) (lf 62128917192781) (lf 62129856716849) (lf 15704342595))) (node (node (lf 114908697043081) (lf 101717107859607) (lf 66526426882121) (lf 3350935)) (node (lf 3394471143134332141588) (lf 4228341791) (lf 6376087639) (lf 136349106503696)) (node (lf 126455515512999) (lf 14698520779) (lf 8855486620552901755048) (lf 1015843)) (node (lf 96768768688270) (lf 123709085556881) (lf 16174948529) (lf 119861129461846))) (node (node (lf 117110136316053) (lf 8120639529) (lf 136903762043033) (lf 3211577)) (node (lf 18144022470673) (lf 811075) (lf 15101304993) (lf 133051108442136)) (node (lf 12416524425) (lf 14832738507) (lf 129758144512202) (lf 102266795671606)) (node (lf 97318524526737) (lf 120410953392339) (lf 2007157) (lf 133055537627226))))) (node (node (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 133055269994707) (lf 68727597867061)) (node (lf 47830836387863) (lf 101717107875993) (lf 9150593986187708924056) (lf 3293509)) (node (lf 53328528793625) (lf 1876169) (lf 63229100089443) (lf 100066027552796)) (node (lf 58827831894059) (lf 14832738445) (lf 129207784521898) (lf 123157516910646))) (node (node (node (lf 1663131) (lf 1015909) (lf 1663131) (lf 1663131)) (lf 133053122248883) (lf 14832836821) (lf 66528238829624)) (node (lf 119307280507029) (lf 103366643826858) (lf 53332555817037) (lf 3309929)) (node (lf 123156108116120) (lf 126458200129735) (lf 1892455) (lf 12482723870)) (node (lf 3288703019) (lf 936862535504150670) (lf 7584211023) (lf 126456320278586))) (node (node (node (lf 13892722831) (lf 16644014200) (lf 13892722831) (lf 13892722831)) (lf 12685058197) (lf 118211661586583) (lf 778303)) (node (lf 50029859676187) (lf 103916399599773) (lf 123709890928797) (lf 102264245534736)) (node (lf 1368103) (lf 15638012041) (lf 62129454243881) (lf 12482723875)) (node (lf 1433647) (lf 101553310987325458780586000) (lf 508967238281003088) (lf 117661569302606))) (node (node (lf 7674638247921714299016) (lf 101167352037526) (lf 53332287234073) (lf 3260709)) (node (lf 121508719730837) (lf 4228259873) (lf 6375989279) (lf 100065759117336)) (node (lf 3825606697) (lf 15772377291) (lf 61030211084363) (lf 117659421818926)) (node (lf 3288719401) (lf 132506252353681) (lf 63779392733234) (lf 128657222615126)))) (node (node (node (node (lf 110511187435657) (lf 136354475212896) (lf 110511187435657) (lf 110511187435657)) (lf 1080961229026295952) (lf 5973385299) (lf 136905641320661)) (node (lf 30238650327047) (lf 833265998702641304) (lf 423388948615282714) (lf 3195211)) (node (lf 18143888220177) (lf 125358554317000) (lf 133606435250403) (lf 119857237147676)) (node (lf 102816082665643) (lf 61028331806795) (lf 68727060930605) (lf 128655075131446))) (node (node (node (lf 11611021453) (lf 133056342933606) (lf 11611021453) (lf 11611021453)) (lf 7852171315) (lf 16443416725) (lf 16712114361)) (node (lf 101715094462601) (lf 1548349) (lf 68725718605901) (lf 3211631)) (node (lf 352291) (lf 5973352521) (lf 495453140528185382) (lf 14630469662)) (node (lf 7315267629) (lf 1712209) (lf 7449960495) (lf 136351925076026))) (node (node (lf 1187857) (lf 1499191) (lf 118211594469526) (lf 1974497)) (node (lf 50031738740763) (lf 103915929829532) (lf 1008927827197264028) (lf 119856431841296)) (node (lf 88858040197222780681601030) (lf 12175256455500821782594) (lf 66528037642281) (lf 14630469667)) (node (lf 4058562945784431853582) (lf 123709085573321) (lf 16175177961) (lf 15369617486))) (node (node (lf 3422724115) (lf 3825655849) (lf 136903762043093) (lf 3211559)) (node (lf 8117414157133615939732) (lf 34088887451696) (lf 436900847076180048) (lf 117657945423896)) (node (lf 11879653543) (lf 6241755211) (lf 495455339820105770) (lf 15369355310)) (node (lf 62125695688721) (lf 8855446076609906966672) (lf 134706483716275) (lf 14362312790)))) (node (node (node (node (lf 1171597) (lf 15704342629) (lf 1171597) (lf 1171597)) (lf 63225878454323) (lf 7852466261) (lf 1117027413064843444)) (node (lf 12215058583) (lf 279256166205636650) (lf 121510733373595) (lf 3162451)) (node (lf 6509830173) (lf 56630687948871) (lf 827491) (lf 128653330300956)) (node (lf 129205167038635) (lf 4058707078566841499662) (lf 130307900154029) (lf 12214829110))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 7852236853) (lf 52232641470487) (lf 68727329366077)) (node (lf 6789122479188201341064) (lf 8389107771) (lf 68725987057693) (lf 3252619)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 128108608413863) (lf 15435874334)) (node (lf 12684992683) (lf 62128917192783) (lf 110620845065368920025317422) (lf 14630469699))) (node (node (lf 114908697059469) (lf 279253416822489110) (lf 53332287348809) (lf 3285391)) (node (lf 14698373275) (lf 516127) (lf 6510338135) (lf 128652524994576)) (node (lf 127005875314855) (lf 129206509478091) (lf 132506789404841) (lf 16107044899)) (node (lf 96218744414351) (lf 123709085573265) (lf 16175145169) (lf 133054732320846))) (node (node (lf 10182981059645553156114) (lf 66524279136281) (lf 123709622509721) (lf 3211569)) (node (lf 17044242358287) (lf 581699) (lf 123709890961617) (lf 126454038577176)) (node (lf 12416589993) (lf 7315628109) (lf 130307900334251) (lf 133052584837166)) (node (lf 7583703081) (lf 63228026216531) (lf 134156727894194) (lf 126458467762266)))) (node (node (node (node (lf 1269903) (lf 16241279077) (lf 1269903) (lf 1269903)) (lf 133602945179827) (lf 14564368595) (lf 66528305946681)) (node (lf 3246879176145877778452) (lf 103916399648939) (lf 120960977551514) (lf 3228003)) (node (lf 88521223381137) (lf 127008023060679) (lf 1876195) (lf 10469998620)) (node (lf 15772016811) (lf 114912858300559) (lf 1067481769849749676) (lf 119859250413626))) (node (node (node (lf 43432789811215) (lf 136355548954736) (lf 43432789811215) (lf 43432789811215)) (lf 16443154611) (lf 423386199232135190) (lf 68727262117948)) (node (lf 7969822190145161576584) (lf 4094009373) (lf 123709890977997) (lf 85771570872336)) (node (lf 1482925) (lf 15638077641) (lf 127558852591782) (lf 16643981342)) (node (lf 12684992653) (lf 53331750395921) (lf 62129722695761) (lf 16107044931))) (node (node (lf 114910844559497) (lf 100617327796375) (lf 66526426882073) (lf 3178773)) (node (lf 3394471143134332141580) (lf 4228309039) (lf 6376087631) (lf 9664692240)) (node (lf 126456052383911) (lf 15772262603) (lf 9150634525732254580904) (lf 100067235512366)) (node (lf 96768768655502) (lf 132505178579089) (lf 1085497268139327664) (lf 123159664394326))) (node (node (lf 116560313385109) (lf 8120639513) (lf 123709622493337) (lf 3350935)) (node (lf 2214846493) (lf 598083) (lf 15101272273) (lf 136349643374616)) (node (lf 15637881001) (lf 15906480331) (lf 129758144512170) (lf 12214362166)) (node (lf 132503030849709) (lf 133605092925651) (lf 68727597867123) (lf 136354072559706))))) (node (node (node (node (node (lf 2617434119) (lf 128657893703776) (lf 2617434119) (lf 2617434119)) (lf 132503030800529) (lf 133055538430163) (lf 112434528969722038816768052)) (node (lf 47832447000599) (lf 136901614297257) (lf 1794139) (lf 3342661)) (node (lf 2214846481) (lf 1745101) (lf 106993846205060452603936802) (lf 102265050841116)) (node (lf 10994520702001000833058) (lf 15906480269) (lf 1941613) (lf 12214640694))) (node (node (node (lf 1663147) (lf 1876092) (lf 1663147) (lf 1663147)) (lf 133053390684339) (lf 16443449557) (lf 66527433523256)) (node (lf 88520954929289) (lf 103366643826842) (lf 68725987057755) (lf 3342697)) (node (lf 123156108116112) (lf 1646665) (lf 61029942616163) (lf 548894)) (node (lf 4094009387) (lf 114363102478478) (lf 7584210991) (lf 128655343566906))) (node (node (lf 113811198713999) (lf 16443220149) (lf 118761685926086) (lf 7382745150)) (node (lf 50031738724379) (lf 103916332548268) (lf 123709890863261) (lf 9664225296)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 66527500755017) (lf 548899)) (node (lf 61026184060971) (lf 123709085573325) (lf 508967238281003056) (lf 119860592590926))) (node (node (lf 7674638256168252850316) (lf 100617260679318) (lf 66526963769369) (lf 3309861)) (node (lf 121508719730829) (lf 4094107697) (lf 1843297) (lf 102264782405656)) (node (lf 7046832169) (lf 1053962173398221003) (lf 59930565173323) (lf 119858445107246)) (node (lf 62125695688745) (lf 8855446076609906966728) (lf 63779392602162) (lf 131955757547606)))) (node (node (node (node (lf 110512261243017) (lf 15033401440) (lf 110512261243017) (lf 110512261243017)) (lf 1080961228892078224) (lf 6241820755) (lf 136905641320629)) (node (lf 47830836371463) (lf 1116994424628740264) (lf 423388948615217178) (lf 3244363)) (node (lf 2214830105) (lf 1630279) (lf 128658297356515) (lf 123155772080156)) (node (lf 11745468587) (lf 61028331806791) (lf 110016382146554406048989228) (lf 131953610063926))) (node (node (node (lf 13758505101) (lf 136354877866086) (lf 13758505101) (lf 13758505101)) (lf 4094107701) (lf 9003002018649834406036) (lf 136905641107641)) (node (lf 119307280507017) (lf 4094124085) (lf 68725718605853) (lf 3244399)) (node (lf 417827) (lf 7047094345) (lf 495452590436827174) (lf 15033171998)) (node (lf 4094009357) (lf 53331750412365) (lf 7449927759) (lf 12483264570))) (node (node (lf 2951695242168969052172) (lf 279253966913945638) (lf 1777753) (lf 16644964576)) (node (lf 12550643867) (lf 516155) (lf 995415378645057692) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 12175328513094859710530) (lf 108807456308923179341512744) (lf 15033172003)) (node (lf 4058562945784431820814) (lf 132505178595529) (lf 16175177937) (lf 126457662455886))) (node (node (lf 5570224147) (lf 3825655833) (lf 119311441764505) (lf 3162411)) (node (lf 8117414157133615939724) (lf 34088887451680) (lf 436900847076180000) (lf 119856968712216)) (node (lf 12416524455) (lf 6241787981) (lf 495455339819909162) (lf 126455514972206)) (node (lf 3288702993) (lf 8855446076609906933904) (lf 134706483585203) (lf 123159932829786)))) (node (node (node (node (lf 1269901) (lf 15705350250) (lf 1269901) (lf 1269901)) (lf 63225878470707) (lf 5973385237) (lf 2039929)) (node (lf 14362542231) (lf 279256166205636634) (lf 120960977617098) (lf 3342681)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 860261) (lf 131951865233436)) (node (lf 15772000427) (lf 4058707078566841466894) (lf 132507057627309) (lf 12482797626))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 12416622771) (lf 423386749323591750) (lf 68726792364093)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 68725718556701) (lf 3187075)) (node (lf 1417385) (lf 15638012103) (lf 127008828350631) (lf 15704342558)) (node (lf 15906218155) (lf 53331750412305) (lf 1974385) (lf 15033172035))) (node (node (lf 97316511015049) (lf 101717107957927) (lf 66526963769431) (lf 3293443)) (node (lf 119859250954395) (lf 4228341815) (lf 6510338127) (lf 131951059927056)) (node (lf 127005875364007) (lf 13893214411) (lf 136904835915977) (lf 16241279011)) (node (lf 792729753094504590) (lf 132505178595473) (lf 16175145137) (lf 136353267253326))) (node (node (lf 99516339658901) (lf 3825639449) (lf 136903762043081) (lf 3277107)) (node (lf 1318945) (lf 614467) (lf 15101305049) (lf 128653061865496)) (node (lf 11879653513) (lf 7315496973) (lf 130307900137643) (lf 136351119769646)) (node (lf 7583703057) (lf 102157552558725185994768402) (lf 134156727763122) (lf 128657491050586)))) (node (node (node (node (lf 1400975) (lf 16242221170) (lf 1400975) (lf 1400975)) (lf 133603213615283) (lf 14832804051) (lf 66527500640313)) (node (lf 3246879176145877778440) (lf 103916399648923) (lf 120410617757850) (lf 3309923)) (node (lf 123705863938201) (lf 127008023109831) (lf 1908965) (lf 286750)) (node (lf 15772115115) (lf 114912858267791) (lf 1080994217999302828) (lf 123157785346106))) (node (node (node (lf 43433863553039) (lf 16107143280) (lf 43433863553039) (lf 43433863553039)) (lf 12685090997) (lf 119311441748167) (lf 68726725247036)) (node (lf 7969822190145161560200) (lf 8389107757) (lf 123709890977949) (lf 9663922192)) (node (lf 1876141) (lf 14027399305) (lf 127008761233574) (lf 1015838)) (node (lf 15906349229) (lf 62128917192777) (lf 62129722695729) (lf 16241279043))) (node (node (lf 114910844690577) (lf 101167352135846) (lf 66526963769429) (lf 3178789)) (node (lf 103914386186389) (lf 4228309023) (lf 6376087583) (lf 85772107743256)) (node (lf 126456052433063) (lf 129207314800843) (lf 9150666052578913616040) (lf 102266258800686)) (node (lf 96218677297294) (lf 132506252353737) (lf 1990771) (lf 14362124374))) (node (node (lf 116560313417877) (lf 94300641405253634983526424) (lf 136903762026649) (lf 3178821)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 15101206689) (lf 10201563160)) (node (lf 15637749897) (lf 14832771277) (lf 1062978719843958954) (lf 113261912113206)) (node (lf 97318524493969) (lf 133605361361107) (lf 66528306159669) (lf 14630748250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da2423c401088d 0x1b02424c6cf03da 0xe4a425c1f703d6 0x21361da85a509ae) (w 0x213e2d185a50f9d 0xe9a428c33b0619 0x172a429c3ab0666 0x169c3b748559096)) (q (w 0x16c43b948579056 0xbca42bc8570b46 0x119c37a485983d2 0x11c1e583a690b7) (w 0x20bc42d880490bb 0x217e0fb82f290b7 0x188a430c0c1054d 0x143429c486384e2))) (q (q (w 0x219e00f858090cb 0x1882434c4790619 0xb443ae486b8a86 0x9f4179486d85a6) (w 0x21c626c84f290df 0xf0c35f48738216 0x9c412748758e72 0x514295487785a2)) (q (w 0x21ee1af849690f3 0x157a43ec27d0c45 0xde4428487f82e6 0x13ca441c3a91103) (w 0xf4418648858236 0xe2418648878796 0x222e1ab830c9113 0xc92446c30f086d)))) (q (q (q (w 0x77a447c3ab10a6 0x7ac17948918336 0x1fe425487169127 0x225e1598716912b) (w 0x1dea44cc5410c41 0x20aa44dc2cf05a2 0x70a44ec5a10b52 0x1240228015041a)) (q (w 0x220c1d541c3803e 0x70e0e181429107 0x227e1d5801d0939 0x150c42a48a186c2) (w 0x134c26c872c90ab 0x1fbc26f872e9147 0x6140e648a39146 0x42c08386ce914b))) (q (q (w 0xb4c167875e914f 0x22ae30f85ca9153 0x1572456c3d50751 0xbb2457c3370a6a) (w 0x90c30a48b1856a 0x22ce0f581ca8487 0xade30282b70c75 0x79e0f3854d0b8d)) (q (w 0x22d6199833b0895 0x189a45bc5430a59 0xf2418648b98a86 0x160245dc3330646) (w 0x7f42c981db0042 0xab443048bd8322 0x22fe11b822290c3 0x42c460c2b505dd))))) (q (q (q (q (w 0x23160ab853a9187 0xbc2463c2d505e1 0x136427848c9859e 0x233626d872c9197) (w 0x233e06780d10f39 0x19a417f865b0d0d 0x234e1e6830c91a3 0x234a46ac31f0745)) (q (w 0x11bc43448d3897a 0x235e1e3830c90d3 0x236639f84e30fd9 0x236e39484e30f89) (w 0x237627284e10e55 0x84414b48db91b6 0x23860c781da91bf 0x238e3c082710fd5))) (q (q (w 0x1e4a472c15704cd 0x239e3c2878108ae 0x23a63c282711019 0x199410c86550ced) (w 0x19963f081428cab 0x50a33bc67f05fd 0x169439448eb904e 0x196c33448ed8e72)) (q (w 0x8c4343865b826a 0x1240ef423185fe 0x77a477c1990cd3 0xa9412b88f1803a) (w 0x1272479c18d0552 0xb4439148f586c2 0x138c26a872e91ef 0x23ee29185f491f3)))) (q (q (q (w 0x11141d548fd8a3a 0x240601182a491ff 0x66c0ec4903854e 0x241e0cd8580920b) (w 0x1232484c50d0af9 0x39403f490b87ea 0x1d92486c2450856 0xe8a487c72109c6)) (q (w 0x244e1d489118042 0x245639984e30fc1 0x245e3b184e50e41 0x1f6a466c8cd0e55) (w 0x233646684e309be 0x1cda48cc361092d 0x77a48dc7390b42 0x247e013891d82ae))) (q (q (w 0x1241d483a7064a 0x1cd42d787289243 0x1ca42d587369247 0xad4159871c924b) (w 0x1e941598712924f 0x23be47787249253 0x24ae38182c10ef1 0x24b616a82d30e41)) (q (w 0x24be39e84df0ff9 0x24c639e84e50fad 0x24ce39e84e30fd5 0x1f8a49ac2d505e5) (w 0x1caa49bc7c50b5e 0x23e647c87dd09b2 0x24e640284d90e69 0x24ee39d85050e6d)))))) (q (q (q (q (q (w 0x202c49ec505100d 0x1fa49fc93b09b2 0x136440149418476 0x148c2f949438e66) (w 0x6640ed49458a3a 0xb840e749478092 0xf242cb85dc9293 0x16a42d188328b2f)) (q (w 0x20cc2d687729297 0x169c2d08770929b 0x1604289494d929a 0x115c3bb494f804a) (w 0x16b440349518eca 0x1fba4aac76912a7 0x255e387880f095e 0x25660da81bf0b01))) (q (q (w 0x256e29083810b3d 0x2576181830707e1 0xbba4afc5fd0c49 0x61414c49618582) (w 0x85c14b49638572 0x6400f806092cb 0x25a62a185c492cf 0x25ae09b813d051d)) (q (w 0x18924b6c3f30bc5 0x162431c496f88ce 0x25ce10b85e492e3 0x16724bac3ad0751) (w 0xae414c49778a42 0x8dc11f82a692f3 0x25f615c863e92f7 0x1cf24bfc5410c45)))) (q (q (q (w 0x10d412849818bfa 0x4221ac6450bce 0x9c441b43438686 0x26064c0873e9307) (w 0x24c2c2b90c79 0x25ba328c6530ca2 0x17f431e465384ea 0x261e2c4863e92df)) (q (w 0x13424c4c5fd0bcd 0x784178498b883e 0x9bc13886fc931b 0x210c2828570931f) (w 0x1d724c8c8391062 0xf3c186499384e2 0x265e2508638932b 0x26124ccc5870c7d))) (q (q (w 0xd7c2bd499b896a 0x144628e8510933b 0x8c4cfc0250b09 0x268e4c2870e9343) (w 0x16024d2c35f0755 0x842c249999332 0x17f421a49a7803e 0x26a613882f2886b)) (q (w 0x26ae26b84d90e51 0x26ac3e484e50e5d 0x26b6451835f1357 0x93a4d7c19b03b5) (w 0x136439149b1842e 0x85c2f449b38f0a 0x26de2c385c8936b 0x9424dcc149039d))))) (q (q (q (q (w 0x26f613a89bb8106 0x4d434a86b70cbd 0x1da426c8720937f 0x201c26c87369383) (w 0x6d40dc81da9387 0x271e0b681da938b 0x15c24b6c96d0935 0xab417849c98c82)) (q (w 0x1a5635b86949397 0x1f62345c6b70d15 0x12ec46949cd8bfa 0x273e1af849e91a7) (w 0x1b5a42fc64510bd 0x7ac4e8c77303d2 0x212c4e849d3838a 0x275642585c893a3))) (q (q (w 0xc324e4c1851391 0x1134224831908d6 0x276618c844a93af 0x100424f49db88e2) (w 0x277e2c485c893bb 0x27860ad816f04c1 0xe9a4f1c31f0755 0x12f418649e5803a)) (q (w 0x27a625e849693cf 0xc324f5c5430c45 0xc641d149ed884a 0x27c601381da93df) (w 0x25e24f9c13d041d 0x11c418649798c8a 0x17f42f149f588d6 0x27e6108826693ef)))) (q (q (q (w 0x126a4fdc1370521 0x107c18649fd86f6 0x25e60c2897893ff 0x82a500c4bb13cd) (w 0x14aa105c20d026e 0x85c2f3420d8292 0x125c012849a9407 0x111a503c401140b)) (q (w 0x9424b4a098736 0x28362a185c69417 0x1712507c365093d 0xf3446b4a118b12) (w 0x191432088a491af 0x28561e983a29427 0x99a50bc16f02b5 0x150c1064a1993c2))) (q (q (w 0x286e1238614841b 0x17d2106c6410419 0x8841334a1d8a06 0x28860f681ce943f) (w 0x4d2511c2210555 0x17ec31e48d191a2 0x1d8c2708764944b 0x1d9426d8766944f)) (q (w 0x28ae257863e9453 0x1da2287c51d0a1d 0xc82516c76309ae 0xc1c2664a2f866a) (w 0xf0c27944cb8996 0x28c601283aa899b 0x126c519c4290be5 0xacc4644a3587fe))))))) (q (q (q (q (q (q (w 0x28e61af83a2946f 0x1dbc18a876311ae 0x28ee187876d0a1a 0x4d251ec99304a1) (w 0xe1403246558caa 0x76c4e84a3f86fe 0x12842774a4183c2 0x27f64fe849e9487)) (q (w 0x1442522c2210bf1 0xad414b4a478a6e 0x134c32342db85b6 0xcf4199853c9493) (w 0x293606182989497 0x191a2cec3830b39 0x110c2174a4f90da 0xed41ca4a51888a))) (q (q (w 0x16242b54a538b4a 0x3342474a558b42 0x178c2b4849094af 0x11f418645698c8e) (w 0x3142474a598902 0xba43124a5b8696 0xd2c2b84a5d89de 0xc341c0857e94bf)) (q (w 0xa92530c33b1102 0x13ca531c23d048e 0xdfc24e4a65876e 0x1240ed83a70046) (w 0x3ec36f4a6786c2 0xc7c2264a698d76 0x29b6253848e94d7 0x27924e3c9c703bd)))) (q (q (q (w 0x160c40349e5804a 0x18ec0c181850b0e 0x1e7c28182b50532 0x255c2fe80cf0bc6) (w 0x3043b4880f101a 0x29c622b843694df 0xc3c53784a7108a 0x124424683490746)) (q (w 0x3041fa864d0c92 0x29ce2d9864694df 0x1adc2d8869b0a0d 0x4d432f86470bc6) (w 0x15a40b481af0576 0x14402782f105e6 0xf5c367803b03d2 0x29cc3e48a6f075a))) (q (q (w 0x20043b4880d0bfa 0x1934407874f0f6e 0x3041fa84870c92 0x8c2c2404f85aa) (w 0x17f42f1850300a3 0x2024325883f107a 0x12444a685a70692 0xfd402780c10c8e)) (q (w 0xd24028404f85aa 0x1dc42f184910a06 0x1ddc2fe80c10ad2 0x13c3b4864b0ef2) (w 0x1a42027c2d507ea 0x41a786590cfa 0x6be42b864682d3 0x17122b4c2210be9))))) (q (q (q (q (w 0x129c31c474f876a 0xf41db839494df 0x29de15682a894eb 0x13ba53cc0910875) (w 0xac0144a7b8952 0x29fe0cf8a2294fb 0x2a060aa85550a75 0x13ba541c3b109e5)) (q (w 0x129c2774a8588ce 0x56a544c779150f 0x3c43814a8b82da 0x18e431d84af055a) (w 0x2a3e25a84ee951b 0x1dbc548c5af0c8d 0x2a5625387789527 0x2a5e2fd8a6f0ef1))) (q (q (w 0x1b8a343c68705fd 0x4dc2ad4a998172 0x96431986490b3e 0x183423685f70892) (w 0x4145444a9b860e 0x1dca544c72109be 0x1da43268a9d90d6 0x97a54fc76f1512)) (q (w 0x56c14885850bda 0x19342cf8137032e 0x1b8c54f84670ed2 0x184421384490126) (w 0x1ddc183876d0bf6 0x2a2654486e2953f 0x2a22550c44908de 0x14a2550caa10126)))) (q (q (q (w 0x1dcc42b8aa38a86 0x111c187864d154b 0x2a9e3b7876d13ea 0x1124554c0930dc5) (w 0x1da4550844f08ce 0x2a7c2f98503154e 0xc1c3b68a9b0eee 0x2a7e0858a869537)) (q (w 0x4e431986490ab5 0x182550c223117e 0x192c1f880a9015a 0x18cc4f2801d051a) (w 0x6fc0e0855b0552 0x19242cf81370376 0x11242ba8aa1043e 0x183423685f30bee))) (q (q (w 0x161c53740a9860e 0x14a2146c7790bf6 0x6dc2c28aa18a06 0x215c553c59f0a86) (w 0xa343b4864d0ee6 0x1db42138447061e 0x1dba146c76f060e 0xb7c4dd4aa5954a)) (q (w 0x9d410887211377 0x17dc3ae846f0dc6 0xb7c51e4275851a 0x84451ec7210eba) (w 0x13c2555c4490102 0x9d45554aad875a 0x2a43bb828d0bee 0x2a63b38a9b0eda)))))) (q (q (q (q (q (w 0x6ba13ac64d1549 0x2a6e324828d925a 0x1de4555c4a709d9 0x1dcc42b8968955f) (w 0x2abe1d68aae9563 0x2a6c19283a312a2 0x1da450a8ab09567 0xeb454d87771566)) (q (w 0x2a451483250746 0x2a63b3876f0b0e 0x2a6e2d784dd149d 0x27d42378a890ed1) (w 0xc1c3b68447089e 0x2ac654d876e9513 0x16bc559c8a90c8d 0x2ac411084dd0ede))) (q (q (w 0x2ad632587689563 0x2ac63068ab10bed 0x2a6c55bc2211565 0x13742d78a970bee) (w 0x140c13a4a978b0e 0x2a9c3b942758be6 0x16bc32683070eda 0x16bc5514a9b8ec6)) (q (w 0x1ddc18a8a9a954f 0x1d945588a970ed2 0x2a43b183231512 0x2a92054c76f0ece) (w 0xae414b4a898a06 0x3543af88a9152f 0x34438180c10422 0x125c21487790bee)))) (q (q (q (w 0xc8a054c0a9093e 0x2a3254dc44706c6 0x1d9c546c01b004a 0x10a421685fb0b0e) (w 0xd942b985f30ef2 0x2a743b740a98152 0x2a7618a83928ae7 0x13ba558c3ad0b89)) (q (w 0xa243194ab98232 0xb6e06682da9577 0x1dda55ec3ad09d9 0xc3c2944abf9546) (w 0x2b0e2fd8a6e9583 0x215c55bcab7149d 0x2b1e08582ee958b 0x88a564c2a50ebd))) (q (q (w 0x167c0a18acb9502 0x2b3628681b7033e 0x161c5668a8d0b09 0x18442fd876d060e) (w 0x1de42fc8429085a 0x2a36054850d0be6 0x161429c83630641 0x2a365468766959b)) (q (w 0x10a45468a0b1469 0x2a6054850d0be6 0x18e2505c323088d 0x215c5274a8d8bf6) (w 0x2b4619283a2959f 0xf0c569c10909e1 0xe9c02287210d82 0x2b5e2698ac495ab))))) (q (q (q (q (w 0x161c56b8a8d0bed 0xc343bc84a70b22 0x1722546c76d0152 0x113c2764ad7876a) (w 0x140c3258abe95b3 0x1dbc3b9801f0b0a 0xe8c1d3830f10ae 0x1d8c26e8ac4957f)) (q (w 0xe045468769157e 0x1db4186837d0b22 0x56c12f4adb8152 0x185409c8a4f15bb) (w 0x2b6c2fb864b0486 0xdf455f876309ba 0xc342c888570702 0x2a343b4876d0152))) (q (q (w 0x97c09c815a951b 0x2a3424b8766957f 0x2a4186838306fa 0x67c1114a8d8eda) (w 0x18542ac853b02aa 0x17e42c2823d0286 0x1654546850d0be6 0x1db4054830d06fa)) (q (w 0x2a3615a82948153 0x16143af8183059e 0x2a410885f10442 0x2b7e066848c95b7) (w 0x18fc15682b51591 0x2b6c56185f50aea 0x161c3bc84a7159e 0x2af22bac76909a6)))) (q (q (q (w 0x10da561c4a709a6 0x2b443b18ac9862a 0x1d9432489511586 0x16443bc830d07fa) (w 0x2a41f9876d0aea 0x15d63b484d30ede 0x122a567c2211151 0x129c2454adb89a6)) (q (w 0x134c2ba83490ef2 0x15d63b480a907e6 0x142570c4d5086d 0xdf41c1849d0bd6) (w 0x1d9c3b683ff061a 0x293a028c0a90aea 0x10043b2885709aa 0xffc18685910ed2))) (q (q (w 0x1db405485750ece 0x1b8c22780511576 0x2b842e2854108b2 0x1d8c1da831507e6) (w 0x1da41be838115a2 0xc342c8877310ae 0x10043b2876d07fe 0x1dbc05485750ece)) (q (w 0x2b443b140518b0e 0x1443bb85430e9e 0x16441c0877310ae 0x10041ff830d06fa) (w 0x1db43b485750ece 0x1463b780a90b0e 0x212c2e345758c96 0x1b8a2f5c3a7008a)))))))) (q (q (q (q (q (q (q (w 0x212c13e874f8246 0x112a527c5c70c4e 0x24b43234abb8646 0x1d8c26e828c95c3) (w 0x215c20087670bd6 0x17ae3b787730a86 0xbfc34d86b70cfd 0x1b041dc85c48cff)) (q (w 0x117428086e30246 0x1d8c5138ac9089e 0xe042f5876515a2 0xfcc2c3837d0706) (w 0x150c42b80510152 0x1dbc2ba87770ee6 0x2b8e1b18ad08bd7 0x17ac054830d07fa))) (q (q (w 0xd242454ae58eda 0x140c3818585095e 0x11743718aa7023e 0x2b943b18315086e) (w 0x14043bc859f036e 0xff451487650ee6 0x107420f83ff0ece 0x1ddc2f5876d061a)) (q (w 0xfcc3b780510aea 0x215c2a18ab10152 0x15d43bb85870ee6 0x146028864d0ede) (w 0x182434286990d61 0x5d4132457585fe 0x18cc12b88be8bd7 0x2a9e1da84ec8c13)))) (q (q (q (w 0x122c0db83490b09 0x14ea572c3070b3e 0x2ba62ac8ae782aa 0x2bae307821d0be9) (w 0x1d9c576c0230939 0xdf41c1858514de 0x17ec210830d0ef2 0x143405485870eda)) (q (w 0x67c3044a6f80a2 0x150429c853b087e 0x1d8c2d283b50b8a 0xdf41c088d50b0a) (w 0x161c3b6830d0806 0x1442868a6f0bea 0x134c2538ae50152 0x2a41f9876d090e))) (q (q (w 0x18263b980510a1a 0xe0c537caed0b09 0x2b961ff830d06fa 0x14430487670a1a) (w 0x2ad43b680a90ef2 0x1a0e34182fe8c13 0x4dc0db855f1599 0x2bb61908538959b)) (q (w 0x21fe29c887f0a7d 0x2bbe24384030151 0xad4578c0cd0531 0x67c454875f0e42) (w 0xdf42c287790306 0x2a43b683fd061a 0x1445778af38a1a 0xc1c566859e95df))))) (q (q (q (q (w 0x1db42868af315de 0x1d9a304c60900a2 0x2a43b6860915ca 0xe9a304c0510a1a) (w 0xd8c2c28acd803e 0x14fa577c50d15cb 0x50c10e832102b2 0x2bce2868aed0aaa)) (q (w 0x2bbc3b489511585 0x192457987790c9a 0xff421087670bea 0x164c2c8830d07fe) (w 0x1434054876d0c12 0x129c56d405180a2 0x1826060848c8153 0x2b0e1da8ad91415))) (q (q (w 0x2b661da84d31555 0x134c00f8aaf074d 0x13c2557c3550b02 0xeb43bc8adb894e) (w 0x1c8437183a7020a 0x16042698093003e 0x21b45244aef86aa 0x2abc227844915de)) (q (w 0x1d8a557c85700a2 0x282c227877315b2 0x1db41868aaf0ef2 0x1d8c5168ac2955f) (w 0x125c250837f13ca 0x2abc3b389fd06b2 0x1dcc3b6830d09ce 0x18bc1304aaf956a)))) (q (q (q (w 0x2b0e066829a8c5f 0x235c56cc35515a1 0xd644f44aef861a 0x156a579c76713d3) (w 0x13541464af582e6 0x2abe55a8aaf0eca 0x191c16b819f0ebd 0x1db418683550b02)) (q (w 0x24c24242d780a2 0x1d745608447089a 0x1ddc2a184d305ae 0xd542bd85030ed2) (w 0xb5e028876d061a 0x1d9c242c02313f9 0x1441aa858105ae 0xbfa16bc76d061a))) (q (q (w 0xd6424b46858d0a 0x2a9c25084a70ece 0x1d8c5168a0b089e 0xc343b7876905ae) (w 0x2abc42b87730eda 0x2ad626f864685af 0x17cc2fc823d0c29 0x2be6552877695ef)) (q (w 0x215c390892d1569 0x1db418682d715e6 0xd5455e8ad085af 0x25442538aa70ec6) (w 0x14a255ec76509b6 0x1da45778763062a 0x150c42b830d157a 0x140c3b787730eee)))))) (q (q (q (q (q (w 0x1d943b68aaf15ee 0x25445534abd85ae 0x2b443b48763144e 0x125c250837f097a) (w 0xb5c55e876706b2 0x2abc3b9876d061a 0x9f408782ee85af 0xb5e16b8778955f)) (q (w 0x17dc1218abf0c29 0x192416b4abd8442 0x2bce085872095df 0xf2457dcacd0b01) (w 0xc34028835515fb 0x292257fc2d70eda 0x2af44544b018b5e 0x2bfc3b18b0110da))) (q (q (w 0x1db4577876f0ed2 0x160216bc2d70c9a 0xc341ac8051090a 0xb5e16b87670eda) (w 0x1d7c39088a91585 0x2a6c2c0819f0306 0x21b2242c21108da 0x19245624abd959e)) (q (w 0x14424284871452 0x121616b860d0bee 0x127a561c0d5093d 0x2a6c2c08ac58046) (w 0x2adc2fb4acf88da 0x2b3c3b284d50c1a 0x192c324876910ae 0xb5c02884850ece)))) (q (q (q (w 0x2ade54d857a890b 0x2b3e36084a715a5 0x282a217c079085d 0x28b45138ad388d6) (w 0x2bbe08584ee945b 0x2bfe2c081830529 0x2c063718119150d 0x1da44a88a9f0e41)) (q (w 0x2c0e013857a953f 0x19341464b058afa 0xa362428779153e 0x17e254fc5ed156d) (w 0xc3c13a8a9f1512 0x144326846b088e 0x9d6242877705ae 0x28f604080931479))) (q (q (w 0x28f4371846709d9 0x160400f83a7075a 0x14450584491536 0x9d43b484850eee) (w 0x2c0251ec5f70422 0x1db451e844f10d2 0x1da425382d7060e 0x2b3a51ec28d04ea)) (q (w 0x7c1d383ad07ae 0x2a261b187210b02 0x2a6e4c9827d1551 0xc3c2818a891549) (w 0x2a7c50584470bf2 0x9d43b48a3d084e 0x12143bb82d700a2 0x1d7a13ac779051a))))) (q (q (q (q (w 0x127c49582a115fe 0x21ec1af84c10b02 0x84455e8a910ec6 0x1dbc16b80510bee) (w 0x2a4a146c2750ece 0x10a443d8763125a 0x9d43b382d7051a 0x12ec43d8a0a84eb)) (q (w 0x12ec3b4428d88d6 0x1d9451484d510f6 0x121626f87208543 0xa841468a3d8ece) (w 0xb5c13a89c1145a 0xa3625d887a84eb 0x2c0a150c31f088d 0x9d416bc9090a1a))) (q (q (w 0x9f4177427580a2 0x2a2613782f2945b 0x24b4514864d035d 0x2aa60b88012953f) (w 0x22ba309c5230c25 0x148c12148af8a3e 0x185629186148487 0x157a2adc51f0ab5)) (q (w 0x14842cf455f8a3e 0x166629085988b3f 0x15722cdc5210b35 0x10a450d455d8a3e) (w 0x62609681889437 0xd422a7c5170a9d 0xbdc1a7435185ee 0xd3617b834c869f)))) (q (q (q (w 0x15420c5c12d0315 0x146c30545518a2e 0x181e28d86068c17 0x53210cc12f0431) (w 0x14642c7414d8256 0xfe617c83f88b1f 0x61a1fbc2f907ed 0x4ac0a74187825a)) (q (w 0xc5e17a8316829f 0x141a284c1310a11 0x4c428545078262 0x29b62698a6c8a17) (w 0x5a2458c2cf1161 0x168c42a416985ee 0x230e16a88c290ab 0x9424dec2df1379))) (q (q (w 0x135421d4ab785be 0x2af626b84f289ab 0x2a1a532c4e514c9 0x134c2464acf89a6) (w 0x195e32b800095ff 0x4d2000c6590001 0x198409a46598cbe 0x198633181348cbf)) (q (w 0xbfa09ac6670269 0x1abc2da42ff8d02 0x16d635685b48cc7 0x19aa333c6b70d35) (w 0x1adc337466b8d6e 0x1a0635c868c8cdf 0xbfa32fc6b90cbd 0x1ad434e42ff8d72))))))) (q (q (q (q (q (q (w 0x198635a86608d1b 0x195a341c6b50d05 0x1a6434246578d32 0x19ce33e86728d0b) (w 0x1422000c67d0001 0xbec283450985f6 0x142e17d850a8a0f 0x141a284c5150a11)) (q (w 0x145428545078a2a 0x144e28e85128a17 0x286a33ec173115d 0x169c0f346998a46) (w 0xb6616c896283cf 0x295a34dc4d714a5 0x8c4a7469d89be 0x1abe0848a648d5b))) (q (q (w 0x2a7a35ac4e314f1 0x9d418683fd07fe 0x114c34246b78eda 0xd5457d445388b6) (w 0x215c2d783d90ec6 0xf6c42a46b98ede 0x1ae43234855875a 0xe8a242c485125a)) (q (w 0x14424246b9861e 0x2be2242c7670d6e 0x15ec281864d0c96 0x1d942bd8a3b06b2) (w 0x144242840106b2 0x121635b830704ea 0x1216242805105ad 0x1de235bc34b1539)))) (q (q (q (w 0x16a42a185c50b12 0x1ada457c4850ee2 0x22bc3bb46b78b52 0x1d8a457c7730c96) (w 0x1ade1d683d30d6e 0x188a4a7c259117d 0x258e2e3863b05ce 0x17ec50dc5430b12)) (q (w 0x17cc3bc87730eee 0x16a4287864d0c96 0x294e24287710ede 0x12143b886b7115d) (w 0x1db418683fd0eca 0x212a35bc3ad0ede 0x293c2e3845d0e9e 0x16242a186b70a02))) (q (q (w 0x192c3bc87730eee 0x10743b28a290c9a 0x1d9c529841f07fa 0x12143b8876f0b52) (w 0x1dca35bc76d061a 0x19343bc87771436 0xffc2f985fb0c1a 0x143c3b6830d0d6e)) (q (w 0x12143b8876f0b52 0x22be2d486468d6f 0x122a50dc27d12c1 0xcb44684a4f8696) (w 0x151c2a488d094a7 0x2996430848c94af 0xad44644a798c7a 0x19e632b8678953b))))) (q (q (q (q (w 0x264c54d814504c9 0xca4313852d04d2 0x196c2018687065a 0x17142e381f103ea) (w 0x1dac4b186050c06 0x16242a187410ec2 0x1de43b9877715ee 0x143c3b6864d0c96)) (q (w 0x12143b8876f0b52 0x2a7e35b8369060e 0x191a57cc35315a1 0x21544968af9144e) (w 0x2bdc3b987770802 0xc1c54f864d0c96 0x16a4287876d0d6e 0x1ade24287710ede))) (q (q (w 0x17e242ac41f1465 0x2ada519c5f50842 0xd2c52a4a9f8122 0x2c0e2d586469603) (w 0x1dca583c94d0c8d 0x1d9a584c77114aa 0x289c26e83fd140a 0xff45144a278ec6)) (q (w 0x24ac31f4b0b87fe 0x1de42c484a1098a 0x19344a68ae0961b 0xf544ea4b0f890a) (w 0xafc32d49d5875a 0x212c49582f09623 0x1dc45868a269627 0x12ec1508a28944f)))) (q (q (q (w 0x24645144b0d884a 0x28a423582a09453 0x2c3c5858a27161a 0x1adc242864d0ee6) (w 0x28aa242c76d061a 0x2c0c3b846b78572 0x1c0c4958a2a944f 0x1b8c425886e9453)) (q (w 0x28ae08f812110df 0x28a607b87771452 0x2c2e077824500f9 0x18fa586c2471205) (w 0x8844814b158582 0x2c6615a82f0962f 0x189258dc3f30bed 0x84450e4b1d84fa))) (q (q (w 0xad4069875e943b 0x2c7e4b082ef0e06 0x9f458f81030e41 0x10041ad8496963f) (w 0x2c3c51e84bd121e 0x14142f14485890a 0x1284495863c961f 0x1dd42fe84c50ef2)) (q (w 0x12143b6830d0ef2 0x26143af4b218eee 0x2c9628185e29647 0x1232590c64b1641) (w 0x8442f34b27818e 0x21421c4a7994f2 0x1b8c3908b2988ba 0x3144854b2b823e)))))) (q (q (q (q (q (w 0xb0431e4b2d8e42 0x2cc62fe84af165f 0x16945704b338eee 0xbca59ac7730ec6) (w 0x1e407649939326 0xbc413e82ad0dc6 0x1c84083804f05e6 0x14041ea86c109ce)) (q (w 0x212c5998703125a 0xc342808b3507aa 0x1de43b98b210eda 0x13e3bb84850eea) (w 0x2cac38184af1659 0x1ddc1fa8779009e 0x21ba027c4850eea 0x6dc2cf486f823e))) (q (q (w 0x15ec596c5851657 0xa841cd85111667 0x9f454c4b37888e 0x1c8254cc2691536) (w 0x108c54c82f3020e 0x1b04425892d166e 0xc342808b3507aa 0x1d943b98b210eda)) (q (w 0x13e3bb8485009e 0x24b45988a2b0e05 0x1ddc3bc804f01ee 0x13e3b984850eea) (w 0x24b44ea8a270ec5 0x16244a68b210a02 0x13c3b887730ef2 0x27544968a2893ab)))) (q (q (q (w 0x13c3b887790b12 0x9f44af404f8ee6 0x28a62d2864693ab 0x27543bc4a2b8ec6) (w 0x11f4371844f0eee 0x1dd43b6830d009e 0x1aaa027c64d090a 0x6c4355c58f0d0a)) (q (w 0x2a6e351854e9533 0xfd45644b358cbe 0x2cde1af849c9593 0x1dca59cca290ee5) (w 0x14143b74a2b9456 0x1dc42898b0910fe 0x21ec1a4839b8736 0x2c263ba876d092e))) (q (q (w 0x35459dc22704bd 0x2fc008813902e2 0x2cf413482f2967b 0x1c8408389939326) (w 0xf5442586c1090a 0xc342118b210a02 0x2cf622e86e30eda 0x1db41a4835f0735)) (q (w 0x264c371439b8eea 0x2cf439089d5020e 0x2c24211839b093a 0x28ac1ea86c11096) (w 0x1de43b9876d061a 0x1ddc2428775125a 0x13c3b38b210a02 0x212e1fd8a048737))))) (q (q (q (q (w 0x279424e835f160d 0xe6c27f8b390ec6 0x1db4186884b0eca 0x24b402787671642) (w 0x264e00880ba8737 0x1de21cdc64d0735 0x11f4371849b163e 0x1d9c496839b083a)) (q (w 0x2c843b6830d009e 0xd841d3404f8eee 0x28f4425890e8737 0x2c843b6830d009e) (w 0x16ac1a58392809f 0x2616257898488fb 0x162e2c6858b11a1 0x2cca4eac26912c1))) (q (q (w 0xfcc2244a2b86be 0x13e325804e9613 0x21be09080f710dd 0x13b258fc211054d) (w 0x13b6323848b071a 0x122a590c16b0a9d 0x152c2e24b3387e6 0x2cfe2038446967b)) (q (w 0x18e431e81b10b1d 0x163e354858e8363 0x2d0618e85530a71 0x1de42fe8a5d0c79) (w 0x2d0e28185e494bb 0x6c25a2c3f30919 0xebc0d8c6830d52 0x13c42d587610ed6)))) (q (q (q (w 0x117c3bc8af30bfa 0x191c514877708c6 0x2d1e57984ee8d53 0x14e2354ca950d52) (w 0x14345a04b49863a 0x1445a6ca931697 0x2d3e58187710eea 0x1dbc286835d0af5)) (q (w 0xff418686470b5e 0x1dc43ba876d04ea 0x1dc45a68b4f1606 0x254459c87751606) (w 0x143457b4b4d8d52 0x1441818a93169f 0xfcc35487750eda 0x13b65138b4d09da))) (q (q (w 0x2c14548850d0edd 0x1aa42768a270eea 0x1aa6286857a89db 0x13b25a6c0930895) (w 0x1400044ed952a 0x1bc1fc4001872e 0x1892002c4370876 0xbfc35186211642)) (q (w 0x178c03983f680df 0xd642bd43f78bca 0x34424e43f98b22 0x1dc454ac3650d47) (w 0x12d438186470b56 0x13b43bc84a10ece 0xdd41b6856a9643 0x2d4632d86a68ad7))))))))) (q (q (q (q (q (q (q (q (w 0x2d4e4ee80d109a1 0x2d1a5aac31d088d 0x2c8c3814b579642 0xd9424f80d101aa) (w 0x2c945a04b238bfa 0xfec0d88369061a 0x1db42b08b2307e6 0x117c23187610ed6)) (q (w 0x289c2fe85b70ece 0x2d4a0d8ca930eea 0x9d41b283010606 0x6c45038a270802) (w 0x1d9c4a88b2109ce 0x1de43bb8b5709da 0x13b62fe89708363 0x2ce24b8c0d113b9))) (q (q (w 0xd9424e41b18362 0x1612549c0d5144f 0xc042cf4b21833e 0x1aa42c28051036e) (w 0xd945374b238a1a 0x14fc19b853a9683 0x2d5e13482ee96a7 0x2afe30a8243157d)) (q (w 0x8925acc2470c29 0x2d6e15582a90472 0xaa25aec3491099 0x33c1544b5f804e) (w 0x14e25b1c19f16c3 0x9ec4584b65861e 0x16fc3114b6783ea 0x2dae1a48b3296d3)))) (q (q (q (w 0x1da25b6c61d0c79 0x2aba0d8c1b10c9a 0x2c4a557c7031256 0x1b0636087030226) (w 0x1b063608aaf0e9d 0x162c13d81f505d9 0x18fc31e86050c06 0x1b0643786c08e9f)) (q (w 0x29e62fe83f514f1 0x2d3a0d8c1b11671 0x2c4e3b68b230926 0x2dbe181831d167d) (w 0x97a360c6c10a01 0x1fc05f4b718442 0x2dd64e882f296e7 0x6c25bbc4b509e1))) (q (q (w 0xc320d8cb390c92 0x2caa59cc4c30982 0x2cae2bd85850706 0x2de633086710311) (w 0x14ea5bdc3b509e1 0x8dc1134b7d82b2 0x13ca5bfc26704ca 0x10744404b81889e)) (q (w 0x2e0e2c8857a9103 0x2e1623b846d0619 0x21425a4c5571691 0x125a428c42506fe) (w 0x18042f14b87880a 0x196433781868c03 0x19be1238612830f 0x13a5c4c00b0179))))) (q (q (q (q (w 0x17d25c5c303060e 0x19fc284462f8c5e 0x2e361bf830c8cff 0x17da5c7c221054d) (w 0x17ca5c8c60f043e 0x88456e4b938806 0x2d262868b48972b 0x19625cbc1bb00c9)) (q (w 0x2e1a5ccc50b0cce 0x2e6e5158b2b060e 0x10da5cec31f0a71 0xcd45684b9f87ea) (w 0x107443d4ad18746 0x7e432f86749743 0x19d602283aa83f3 0x2e8e33b868b069d))) (q (q (w 0x141c1df86010d05 0x1a3c340868d0b6a 0x1dac245836b069e 0x108443d434f8ec2) (w 0x1141d345b58852 0x1a0601083a88c03 0x1a3618f868391aa 0x2bcc0d78769155a)) (q (w 0x19243b481b10ec6 0x2e9613486328d1f 0x6c4579834f09e1 0x1de42b0864707ea) (w 0x6bc3248b070a4a 0x1da43b3868f0eca 0x2e6a1a7c7750c92 0xd7c56a468f86be)))) (q (q (q (w 0x19243b981b10ec6 0xd3c5838af3155a 0xa9a1a7c7690c92 0x2ce424e4ad5848e) (w 0x2e9e457876e9737 0x2ea61818319167d 0x1d8a5d0c4251741 0x2bcc55681b10d1a)) (q (w 0x2e0e1aa8b829757 0x2eac2888aad15c9 0x1da40d8876315e6 0x2eae4f2849c955b) (w 0x29743ba4bad86be 0x1ddc3b48aad12a2 0xd8446a4aad869e 0x175419e887e975f))) (q (q (w 0x1db418f8b9d0d1a 0x17544a88a5c8bab 0x1ddc3b481b10ec6 0x1dd45568513069e) (w 0xd3c5d38770869f 0x7d432d434f955a 0xc6413a45d583e2 0x1a14358860694bb)) (q (w 0x2ab61bd89ec8d63 0x1d8c58383631645 0x2c242464b238362 0x8d420a86b0974f) (w 0x2ec606a8a7e846b 0x1145d9c363074d 0xff430685f2976b 0x18fc11a8638976f)))))) (q (q (q (q (q (w 0x297652e8446846b 0x6be1a78b23035d 0xe8a591c4ef0ed1 0xd541d14bb9887e) (w 0x26561e489949777 0x1db40288afd0619 0x27ba028ca5d07fa 0xc0456c4a5d879e)) (q (w 0x6bc324877695b3 0xc341fe827495fb 0x161c2ee42758eda 0x2c8e2278b22977b) (w 0x2bce5918af30ed1 0xa8434683fd1329 0x244a5dfc76d1647 0xd5413a4bc18632))) (q (q (w 0xf3c5e0405180a2 0x1dc2028c05104eb 0x2efc3b78051115e 0x88a028c1b10ec6) (w 0x25445a3476f8472 0x1da457980510c2e 0x14657e81af069e 0x17a20d7c37b13fd)) (q (w 0xcbc037434f8422 0x21c23b8c4f30c42 0x34447a495192ea 0x1d9c25a87030942) (w 0x1da40288779094e 0x101a028c1b10ec6 0xd0443f4769883a 0x741d549758a72)))) (q (q (q (w 0x2bce0b6815893ff 0x214a57ec3810619 0xfd421c4b4786c2 0x22361fa888c977f) (w 0x2f0e2e582eb0c4d 0x1d3c15a8a790ebd 0x1d943a087610ed6 0xd544a647419752)) (q (w 0x235c4fa864711aa 0x1db40d887631716 0x144a3afc0510c9a 0xc0443f83a306aa) (w 0x1b8a3b5c5df111a 0x1d943b58a59163a 0x235c22785730ebe 0x1db40d887631716))) (q (q (w 0x192c3bb85fd0c9a 0xc9c3a0457380a2 0x140425084c7009e 0x2e2c46b85df0ae6) (w 0x1dcc3b681b10ec6 0x14432587770c9a 0x235c48945738ece 0x1d8c3b68b8b0e83)) (q (w 0x2bda3afc0510362 0xc6c55285030806 0x12145e0875f061e 0x2e2c46b85730eea) (w 0x19343b681b10ec6 0x1de4028864b0eee 0x1ddc326877310de 0x2c1a2b9c0510c96))))) (q (q (q (q (w 0x12fc5d680510c9a 0x1445c588d70ae6 0x15ce3b681b10ec6 0x1c0c3b384af0c79) (w 0x1ddc2fe85731256 0x1d7e3bc80510c96 0x2cac027831b0a21 0x2eb41af84bd0746)) (q (w 0x177c326875f160e 0x1d8c0288b8b11ae 0x2a92027c76d0362 0x2c4c51585031476) (w 0x120455786e28ebf 0x13c3ba84850ae6 0x1b8e028864b0eee 0x2e2c46b84cf0d81))) (q (q (w 0xc043b681b10ec6 0x1dcc0278775090a 0x14432587770c9a 0x211a2b9c6e30ae6) (w 0x1d7c5d646c18632 0xc043b68b8b11ae 0x1d9432587770c9a 0x121437185730d82)) (q (w 0x1d8c027877500a2 0x1443268b070362 0x14618c8446809f 0x18f20d8c3f50915) (w 0x190c2e44573896a 0x1d7e0c1856c8dc7 0x1d8e1a081790abd 0x1dae30286030b15)))) (q (q (q (w 0x21fa3b6c5410b95 0x4f42cf47738a1a 0x2b3c3ca47798c2a 0x17440ed486f8f06) (w 0x290c24e488d8b02 0x1e342d5877e9257 0x29e61b283611477 0x1e52552c2b50ef5)) (q (w 0x6742c04a87950e 0x2c1e0cc82a8955f 0x6ac1b984170461 0x36e06e80db02ca) (w 0x112a0d5c10b0e45 0x12743c1423188ea 0x1e4a1b9c4a1094e 0x2cc43c1441784fa))) (q (q (w 0x6ac1b984f09627 0x2eb625484f09717 0x2e0626b8b810891 0x16125e2c19b0555) (w 0xb043ca4bc78a1a 0x152c2a6858a9793 0x277e2d089de9797 0x2e2a5e6c1f705e1)) (q (w 0xaa4013872309b2 0xb0438280cf055a 0x7325c5c2b50ef6 0xeb41d3877f0082) (w 0x60c39182d51716 0x6643ae85ad003e 0xaa40138b630f1a 0xb0438280cf055a))))))) (q (q (q (q (q (q (w 0x1b925c5c2b50ef6 0xeb4033811d150a 0x19243c9872309b2 0x7ac36184f10f1e) (w 0xdcc5c581e103d2 0x9c00c81990eba 0x1dec06782a9003e 0xab416082b50e0a)) (q (w 0x2a1639184d90356 0x2e2e39181ab1195 0x2f3e02283d7074d 0x7a40f586c30f1e) (w 0x2f4e02483a697a3 0x1772526c2d51499 0x2aa4180834512ee 0x1dec5268705023a))) (q (q (w 0x63c0ce806700ca 0x7740c180190332 0x1e3c021820303b6 0x1dfc1db83b50d86) (w 0xeb4542872317a6 0x181431e4a4d9716 0x117c342813517ab 0x7340f181e509de)) (q (w 0xbc25ebc4d905aa 0x231a5ecc2d503ca 0x2f545ec8135034a 0x1e4c5eb845f0d0a) (w 0x16cc020878f0c92 0x2e2c1da83b1075e 0x2a141b98a4d0eba 0x1d0c3c387230356)))) (q (q (q (w 0x13640d584ef0efa 0xbc25eac3730e46 0x1d745ea877f17a2 0x6ac16a8373149a) (w 0x23421b9ca850e46 0xbbc277827908be 0x1e1c3a1877d17a3 0x2a1426c81ab05aa)) (q (w 0x1e4c0f281e30e46 0x2f560f5878f0c92 0x1a1409a827905dd 0x19243c98bd50962) (w 0x78c0f581e50f1e 0xb543c387430efa 0xbc454287230356 0x2a1439181ab05aa))) (q (q (w 0x2f5e2d6864697ab 0x2e2a5ecc3630f1a 0x12cc5ec877f075e 0x2f6639184d905aa) (w 0x13ba5edc3b11715 0x13640d58b8b065a 0x115455e4bdd8e46 0xc341fd83b10f02)) (q (w 0xd841ad8a050efe 0x2f7425084a70f06 0x1e245ec8bd5064e 0xb0c0a14abd8356) (w 0x26340ed4bd5858a 0x840138abd0eba 0x6ac39182d506e6 0x3443c14373950a))))) (q (q (q (q (w 0x2af625a84a70e0a 0xbc40f181e517a1 0xed43c786490f26 0xe9c3bf83af17b6) (w 0x2e2c52683ad0eba 0xdcc00e8025157a 0x1e1c3a1877d150a 0x1c8c26c81ab05aa)) (q (w 0x29360f582f086e7 0x2a1613c82bb05dd 0xaec17782330c79 0x78c0f28658957b) (w 0x131c262830c9717 0x78c0f2813497a3 0x21761aa885c97b3 0xaaa5edc0fd05e1))) (q (q (w 0x50a5eec2a90472 0x2f243824bdf8f12 0x19343c74bc9898e 0x2bbc3914be18b4a) (w 0x2f843c28641089e 0x1694324878e95df 0x12cc258806e97c7 0x1b92037c5a50b5e)) (q (w 0x1bc3c28481163a 0xc9c22787870efa 0x2f8c3c985fd15de 0x1e3443287910f2a) (w 0xcd42d7878b0b56 0x2444441406f8682 0xcec19a83030f12 0x2bca037c06f0efe)))) (q (q (q (w 0x244c3bf491183a6 0x17ca577c78d0b56 0xc34579c427083a 0xe8a58ec50d07f2) (w 0x2f965778be386c6 0x1e140d58641150d 0x2f9e2d2878f0c9a 0x13ba5f4c9270ae5)) (q (w 0x1e442fe87710966 0x1e245f38783163a 0x190422787870efa 0x1e2c2058aef00de) (w 0x1e5432487930b5e 0x1e3c32687850356 0x1dc65f2877f0b4a 0x27da58ecbe70f05))) (q (q (w 0xdcc3ca4be58a06 0x2fae326878486e7 0x1dfc2d2878f06e6 0x2bbc3b8830d1776) (w 0x1c8a1b9c06f0f12 0x113c55547718d5e 0x21cc3c24aab8c82 0xeb422784fd0e46)) (q (w 0x80c0ed437386e6 0x2fb60cd82a895df 0x76a5f7c1e91539 0x14345794bf18ba6) (w 0x2aae555879495e7 0x24625f9c0490755 0x1bc1e4830d083a 0x1e2402483a710a2)))))) (q (q (q (q (q (w 0x10142868a6097eb 0xc7c0ce8ba110f6 0x168c2d0878b0f1a 0xe9c4288bf50f1e) (w 0x298602483730f12 0x1e425fac41d0805 0x113c2868bf7973e 0xc7c3c0830f0c82)) (q (w 0x1e340ce858506e6 0x1e3c2d185a10f16 0x2aaa5fcca610f06 0xf4c3c28783075a) (w 0x271c0ae81de9557 0xe9c5558bf897f7 0x2a1a530ca610092 0x19343918785114e))) (q (q (w 0x190422781db0406 0x1e342d0878f004e 0x29841b083630f06 0x2e7c3c14a618092) (w 0x16443c8830d1742 0x1e2457285810a1a 0xd8c187806f0c82 0x1e2c18f87810f1a)) (q (w 0x16c42d3878f06e6 0x113c530875d0b5a 0x16b43c68363159a 0x2fda543ca610eba) (w 0xc3c320844f15e6 0x2e843c1878b06e6 0x1e0454383c9061a 0x1e343c5878f063e)))) (q (q (q (w 0x1d742d685b10b4e 0xdcc037878914c2 0x2a1e2ef8a4694c3 0x7724f3c42513cd) (w 0xedc4424aab8406 0x125a442c2030d86 0x113c5f3878314f2 0x10742128a610efe)) (q (w 0x1be3c4806f061a 0x2c7253cc1530a75 0x1e2c2ee853107f2 0x16943c785910b5e) (w 0x190444285ab0f1a 0x16943c785b30eba 0xf743b886c2910b 0xdcc227806f110a))) (q (q (w 0x29843bf85a50f1e 0x1dfc2d2878f17d6 0xb54323406f94c2 0x1dc602381dc86e7) (w 0x2cb2442c17302b9 0x17d2530c6a90a1a 0x762566c21f0c1e 0x31c16c4b1d82a6)) (q (w 0x2cb61a5848e85b3 0x127a5f3c31b0619 0x23e44518445003a 0xbb25f5c9ab0742) (w 0x2dc148864913a2 0x49c16681370022 0x250411382a9055a 0x9941338269046e))))) (q (q (q (q (w 0x2ce421f81491366 0x127424f89c1083e 0x11400e804913ba 0x228c4a18645003e) (w 0x24e41d08319028a 0x2fac47c89ab063e 0xe8632282ee8523 0x9bc474847b0de1)) (q (w 0x2fae0a281de9367 0x26ac47c831f13fd 0x26644c389c297ef 0x35401187250572) (w 0x128459c873f0e02 0xfec39c8497093e 0x250c47c88a3061a 0xf5c45189ab06c2))) (q (q (w 0x26664d583cb07a2 0x26664cc86011355 0x73a5fcc49f1145 0xd844cc4bfd828a) (w 0x12624ccc8a31356 0xe8c1d58851003a 0x26ac4a18bff86c2 0x300647c84471146)) (q (w 0x1cec32489811335 0x1c9418683f110aa 0x2fe44f280d506fe 0x228c4a18b390e02) (w 0x143c39f89990e5e 0x26ac60083190a4a 0x228c4d5891911f2 0x266e4d588a306c2)))) (q (q (q (w 0x14ba5fcc9810bc5 0x19245fc42918522 0x100449f873b07e6 0x266e47c88a31336) (w 0xf0c5fcc1f713bd 0x1cfc4cc86bf0e5e 0x266e4cd89c30e72 0xc34601c38115c9)) (q (w 0x15ec47c89430632 0xc32602c9ad1356 0x28e41c0895b14ba 0x15ec2c281b7180a) (w 0x250c20083fb0a22 0x26b445189ab11f2 0x28e44288446980f 0x161c4be4c0990f6))) (q (q (w 0x8c06a85810e4a 0x1c044d6849f0942 0x23e460483191672 0x250c45189ab10f6) (w 0x149439f899b180e 0x302e0fb85ca9337 0x228a606ca210e71 0x1342607c9ab06c2)) (q (w 0x12741fd83831672 0x14fc2898c090b02 0x277446a89431496 0xeac00f88a317ee) (w 0x1cd447c831f181e 0x3032604c9ab1336 0x12741bf830d14ba 0xc7c1d5803911aa)))))))) (q (q (q (q (q (q (q (w 0x1afc4a186410c8a 0x27044518bf71332 0xc7c60783ab0092 0x26ac4cd873511f2) (w 0xa824cccc09028a 0x26641fd8bf797fe 0x250c4cd8735063e 0x266645189ab11f2)) (q (w 0x23e44a1831f17ed 0x27924cdc8a31356 0x27f424b8bf786fe 0x228c4d58c0986a6) (w 0x35454b879e981b 0x17dc060870f0422 0x16d44ee880f0982 0x228c32289ad10f6))) (q (q (w 0x300418c8c0d061a 0x13644a188f91356 0x215448c45b59332 0x303418685b50a1e) (w 0xc644cd88a31286 0x16d647c89ab1802 0x268a2b8c1850ae1 0x261a4d1c4a10982)) (q (w 0x202425084c1124e 0x228c4d586491232 0x270c4cc84d9101e 0x13644d188a2952f) (w 0x27224d1c5fd1332 0x77c34589c1069a 0x14bc2a381450cee 0x26ac1c586410a52)))) (q (q (q (w 0x20043db88a3090e 0x18ec1ba899909b2 0x34438782b90c7a 0x268c24c801d0046) (w 0x1e7c54b880d0bfa 0x24fc1b0880f1586 0x266c49c88a31386 0x202c4d58c01061e)) (q (w 0x102c4cc84d90b6a 0x26b45628584869b 0x16d428888a3069a 0x3024186434d9336) (w 0x250c6008319069a 0xd3647c88a31356 0x12722a3c76d0a79 0x203a2dac8a3135a))) (q (q (w 0x21244e1868b93be 0xeac00e80490b6a 0xf2440483cb075a 0x16d64cc84d91356) (w 0x25e44e0898d14cd 0x228c4d586450572 0x1e7c38780fb101e 0x127406080d501a2)) (q (w 0xc7c2888c051386 0x26ac1e586cf0b6a 0xd341fd830d0802 0x13644a188a311f2) (w 0x228c4d58bab1332 0x16d418c889e8b6b 0xd8445188f91356 0xa422dac8a31356))))) (q (q (q (q (w 0x24fc1d183a7061e 0x190446a8939180e 0x124c47c84011356 0xa46451834d0b6a) (w 0x202442483ad0d15 0xc344d583d1079e 0x250c1fd85b506fe 0x270c47c88a30522)) (q (w 0x266426c834d180e 0x1a2c5fe8a4a8d17 0x202442486410c8a 0x1b3c4e0803b079e) (w 0x16d41bf830d07a2 0x228c47c834d07f6 0x13644d582911286 0xc3418c8bf31332))) (q (q (w 0x16d4249829106fe 0x26ac451834d07f6 0xb32148c94311f2 0x16d60dc834d8472) (w 0x127c24e841f1719 0x88a44fc3330d17 0x228e2fc85f3047a 0x14ba47cc02317f5)) (q (w 0x220422549398a0a 0xcd419148818752 0x17e249fc44d0892 0x250e20085f3047a) (w 0x10044a182230bf1 0x26660cc8b5a92f3 0x9924cdc1f71539 0x111424f49a382ae)))) (q (q (q (w 0xad4153879a9357 0x9c5fd49ad855a 0x27061d483a7063e 0x14e429f817302b1) (w 0x27260898a369387 0x26cc3c24a3783d2 0x20241eb86ce9367 0x94a533c1eb03d2)) (q (w 0xe0c2cf4a978c8a 0x2e3618f853e958b 0x14ba600c8e305e5 0x52454b4c05861e) (w 0xeac44f83a6952f 0x301e18e830c913f 0x982604c31f1385 0x56c09c816f044e))) (q (q (w 0x173c2c04c0d96fe 0x30460f686c4981f 0x304e1a485870b01 0x2a2260ac5410b8d) (w 0xdfc1f84c1783d6 0x147c5ce88129833 0x22045354c1b8a3a 0x14b2440c31f13c6)) (q (w 0xcdc2254c1d8292 0x78454e4c1f8682 0x308e2ad86329843 0x30960db81c10051) (w 0x167a613c5890add 0x113c44c4c29837e 0x30b618e844a9857 0x2f02617c44f0895)))))) (q (q (q (q (q (w 0x7a458c4c31916a 0x101420f849c9633 0xd242b74c339586 0x10d610b8434986b) (w 0x201261bc41f0809 0x7a41784c398292 0x30f62fe87fe9877 0xa424fcc14513f1)) (q (w 0x19341484c3f8c96 0x310e19a83249883 0x1792622c2711161 0xdf42c24c478a0a) (w 0xee46054c498afa 0x10435f4c0b8b4a 0xec3644c4b807e 0x172a626cc4b0e52))) (q (q (w 0x30e43c24c4f8772 0x31460f589349873 0x1c3a629c0910871 0x164c2be4c558582) (w 0x15f461482a898af 0xcf43194c299892 0x2d742c24c598676 0x316e40f814296bb)) (q (w 0x76a4c2c5fd1309 0xfd457f4c5d803a 0x317e62e82a895ff 0x31863998143031a) (w 0x1cea47bc2d511ed 0x31741554c6392de 0x50c0da81d904ae 0xa14140892d18c2)))) (q (q (q (w 0x1ccc47b82cf0e4a 0x319e20f840698cb 0x23ce16788f30e49 0x50a634c92d11ee) (w 0x6e46344c6b8e66 0xa141408c6518d6 0x12bc4c34c6591ee 0x31b649d852a98d3)) (q (w 0x90a637c1fd18b9 0x3192121c5f51466 0x5740ec4c6585aa 0x31ce1fa85e298e3) (w 0xc8263ac3b709e1 0x2d0c2be4c7796a6 0x31ee286853e98f3 0xa9263ec50d0a75))) (q (q (w 0x5bc0ec4c7f847e 0x107c2014c8182ea 0x6344e282a89907 0x31fe11b8c7e990b) (w 0x321e1db83c30fa5 0x322625384a90e39 0x322e3fe84670ddd 0x32363cf84a90e0d)) (q (w 0x323e32d86a10a11 0x1ffa648c4a712dd 0x3226644870d096a 0x20d2649c9cd0fa9) (w 0x113c3124c958bfa 0x326618a877e992f 0x1cda64dc02113b9 0x5bc0ee4c9d930e))))) (q (q (q (q (w 0x32864ef8736993f 0x1612651c3c315b5 0x17ec58d4ca58336 0x329e16887829637) (w 0x32a61808303099d 0x255a655c587120d 0x261c3fc49579912 0x32ae6558736995b)) (q (w 0x1122657c5890e6d 0x150c2954cb1812a 0x66402181da9967 0x172265bc1ff196b) (w 0xc32655c9df1956 0x31aa65cc3db07c2 0x318265dc20103fa 0x6fc0dd8137027a))) (q (q (w 0xaac0dc8c5c98c3 0x32fe1108cbd854a 0x16a402781570e69 0x330632086430b5a) (w 0x294a661c19118ad 0x6a40b2822f06de 0x171c31d86390b8a 0x17162d385ca8353)) (q (w 0xfb61f6830107dd 0x28321f7c30707d1 0x191a529c5b103d6 0xdbc4684cc589ba) (w 0x332649d85e4998f 0xc32665c3f50bd1 0x34c24d43e387c6 0x333e1918b3e999b)))) (q (q (q (w 0x18c40be83410abd 0x3346253872c8c63 0x2192669c3c91775 0x88a66ac341066a) (w 0x14346014cd782aa 0x298466cc3630d52 0x161266dc64906c6 0x156429d4cdd86c6)) (q (w 0x1934538872e99bf 0xab40784a7194c2 0xd8c5384ce18e02 0x1cac1f983ff119a) (w 0x67c5658c6a94e3 0x1aa42c28a61036e 0x3c43804acb8a1a 0x167c35b81c1037e))) (q (q (w 0x2df235bc73f0b0e 0xd8c5654ce38abe 0x28cc53885f30c22 0x336c39e8cd9061a) (w 0x1434399831f0636 0x5f41324a71861e 0x336e1b2840299b3 0x2bda5aecb5d0e5d)) (q (w 0x1ccc181831d19b6 0x12bc6704ce58a1a 0x17ec21686390c76 0xc841fe85f30e7e) (w 0xd94396801b004a 0x161c672830d10aa 0x1ccc013857d1892 0x2b2a670ca710a1a))))))) (q (q (q (q (q (q (w 0x28cc1fe85f30c22 0x982565c50d060e 0x2df410e8ce58486 0x14ea673c1390abe) (w 0x17d4111815519b2 0x1114673861518d6 0x2b2c186859115ee 0x1ccc0ce819f0642)) (q (w 0x161435481b714e2 0x192565c50d19c2 0x7440e58c4d03c2 0x339e326872e99b3) (w 0xe5c1dc83b70e72 0x16cc03286bf1896 0x22a42d98cd899d3 0x6740cf80190e42))) (q (q (w 0x16140c18729134e 0x29c419c833319c2 0x14345658b53028a 0x336613282229597) (w 0x1ca4187864b16b9 0x2b2c0cb8c570e72 0x31ac5aeca710a1a 0x1434565821d15d2)) (q (w 0x67c546872499c3 0x167c47b8c490306 0x33845ae8649160a 0x2b2c39f850d0422) (w 0x5b40b88ce8951b 0x64635895b0e42 0x2d7639481b7033a 0x3124186831d19b5)))) (q (q (q (w 0x28cc2fc87330b0a 0x2d7266dc50d151a 0x269c538830f187e 0x156429d80270d52) (w 0x183c66d819718d6 0x14345658a8d0bea 0xc32538cacb0c92 0x2982546c5910aa6)) (q (w 0x183c546855f0602 0x31ac10e85f51466 0x6740cb86a91386 0x14fc0b98733004e) (w 0x2b2e53888650a1a 0x88a5aec1c51385 0x30fe09e815718c2 0x19435f8c4d1441))) (q (q (w 0x51445489a706c6 0x2b2c2c28a710a7e 0x288639085a70a1a 0x30fc51082211385) (w 0xcf41a286150bea 0x14fc0b9855f0606 0x4f439c8a7110ca 0x31242cf81c10376)) (q (w 0x28862868acb0afa 0x21b43258a490e5d 0x18342f983ff0e5a 0x29c44328557061a) (w 0x1ccc2868acb1892 0x1c9401286b699b7 0x1cb42d38cdb0442 0x30fc1ff84230e42))))) (q (q (q (q (w 0x183442a8a330be6 0x167c5108557061a 0x14fc43287330e72 0x1614624857d14e2) (w 0x21942e6850d1596 0x1434565857d14e2 0x1ade1af83a68b9b 0xe9a510c8db0c8d)) (q (w 0xb2a538c3d5008e 0x157a164c2c9027a 0x117437842cb867a 0x1164406445d88ae) (w 0x1bb222ec45d0dfa 0x76a565c7dd08ce 0x30fe19e855b0bb2 0x336e181830707d5))) (q (q (w 0x117622e8acb0fd5 0x20e2565c4a9164d 0x7c0ec4b278696 0x270602489c099c3) (w 0x1cea670cce103b9 0x5cc0ee4ce98b9a 0x176c0ed4ceb82f2 0x42676c9e50046)) (q (w 0x112c05e8cef8672 0x1afc08d872e99e3 0x3fc53d48a7914e 0x33d61c0858099e7) (w 0x33de15c80c3052d 0x229267cc077017d 0x45417848a58b5a 0x11c44f34cfb8566)))) (q (q (q (w 0x33f62208bf493cf 0x1672337c4290cdd 0x147c57a459d8a42 0x314e2718c5295eb) (w 0x1ab25dfc4db177d 0x137452d46ad8a3a 0x2b2626e8ac894b7 0x2a3267fc4d906e5)) (q (w 0x16946274a8d8a42 0x2bde4a28af6989f 0x2e8a358c51b0d61 0xb4460b4ba385ee) (w 0x340608a8a8e982f 0x2ca257cc30115f1 0x14642c54b2989c6 0x340e26d84908b17))) (q (q (w 0x2f2a682c4d309e1 0x14643b54bcb8a2e 0x341e16981cc8ed7 0x191a544c2d11511) (w 0x145c52b4d09859e 0x33162d58cc494af 0x24e2508c5a11421 0xb4c44949398b52)) (q (w 0x343626984ee9a17 0x2ea25cfc4db173d 0x135c5bd4d0f88ee 0x28a626b8a2896f7) (w 0x6c2688c1191459 0x18542fa41b189b6 0x2cbc3d744db9466 0x344e2d18aa28c2b)))))) (q (q (q (q (q (w 0x227a68ac32110c9 0x14d44424d1786be 0x346e3228a8e9a33 0x1b72004c0090299) (w 0x1c220a6c7d9076e 0x92a68ec6bd076e 0xae44b7424b8592 0x34860ce81da9a3f)) (q (w 0x348e28e85211609 0x34963ec83151061 0x340a693c02318b9 0x34ae1d38d298692) (w 0x34b629d8b530abd 0x1442697c027074d 0x2d442a84d318be2 0x1b3c1dc87c88aa3))) (q (q (w 0x15f4624859e96a3 0x34d641181429a67 0x223a63bcc770a7d 0x17c424f4d3786c6) (w 0x17f43f64d398a26 0xdf44bb4d3b8fd2 0x77433e83a892ef 0x34f604982608cfb)) (q (w 0x143a69fc2210485 0x8845b884db02aa 0x350e26389f49a83 0x209a6a2c5890b8d) (w 0x351e411881f0bfa 0x14740a14d498286 0x353610d81429a97 0x20ea6a7c4210c25)))) (q (q (q (w 0x61a6a8c83f0bfa 0x60c61a4d53834e 0x31e663c873a986b 0xaa26aac5fd0f25) (w 0x66c62f4d57804a 0x256c29b83a49ab3 0x357620085f29ab7 0x13c26afc0d30939)) (q (w 0x31aa6b0c645022a 0x86c0a88cb503f6 0x261a6b1c26104ca 0x256c5d94d658582) (w 0xa941558959003a 0x359e0cf83630b02 0x359c12e88ef1259 0x359e167872511ee))) (q (q (w 0x161428881571259 0xb3c392822106c6 0x359c1308265033e 0xb3c3928c6511ee) (w 0x1ca41da8d609acf 0x16dc6b287371ace 0x2b0a6b0c72f0dc2 0x26042f34d6786ca)) (q (w 0x35ae56285809ad3 0x358c0a8812719e1 0x115c395809304ca 0x192439e8d1b089e) (w 0x358439c892d022a 0xb3c39288f701b2 0x31963708c650e5e 0xaac15482c51a99))))) (q (q (q (q (w 0xb0c10d82a299e3 0x35b611082a49ac3 0x32fc28880211239 0x66c63089070afa) (w 0x97a630c2cf0e4a 0x1ccc6358d4d0506 0x1afc0f08c4e997f 0x6343344d6f83f6)) (q (w 0x35ce00e82a89ae3 0x1c946b88d6f0e51 0x24b40c681d9059e 0x1ce416787250a82) (w 0x35c64ef873e9adf 0xb3c39281991259 0x35de4c086249aeb 0x1124226833513d9))) (q (q (w 0x27b615682a4889b 0xb3c392801d0555 0xb3c392892d031a 0x6e44e281d904ae) (w 0x1c9411f8c6b031a 0x24b212bc92d059e 0xa92479c25711e6 0x24b416787250332)) (q (w 0x35e600e891c938b 0x95c4798d4d1389 0x95e16787250e66 0x5d40b78d7503b1) (w 0x95e47b8257125a 0x32aa479ccc90e69 0x77c0f08021076a 0x190c477872919c2)))) (q (w 0x24b439782cf0e4a 0x1cfc324864b0e72 0x88410d861291df 0x31940888d1a938b) (w 0x354067870112ae 0x1cfc16787250556 0x1118e5e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67959012582317134502898406325194252306),(2,836881924411169340971496931398),(4,10847005300604660940839),(39,95663820357678),(40,972895731106570441),(55,119309226336310),(84,563003285842837578),(109,9135411188751258165245873797788206449078548275226),(136,8264943079219945529374),(154,14905419600110310195234),(166,927820696397815889),(167,10847144907794660253702),(180,32039412254177977467813894),(195,247605539200129040543652315170),(196,1342130966160048171),(197,1342130966965354539),(212,1393954484703992034737852033073080888092729378),(213,100062068129825),(215,1026942225236975816),(216,517964540790104138),(225,594282553892987441173482504335),(243,544997684566941737),(252,2271877479334687806636249575604240),(261,131953275027600),(262,36574175471427834958241839),(268,11289920815357093109778),(280,1013428126947156118),(282,20771621605574722358532351492748804162),(289,1117026313418776754),(293,73751338014049648795418772),(299,12415655966),(314,132505581248713),(326,8670983144970466771151),(328,1835103),(336,1040450275608510671),(347,563016481123033141),(356,12685099164),(357,1117024664621293736),(363,133606502392039),(364,4612167953619255418909),(365,562999985160208415),(383,14499591248083033849922),(395,12027664488512367419398),(417,119308287082633),(422,103915862720668),(423,98414009008210),(424,1486246157188956235),(441,7382745119),(461,120410483581070),(464,52230829309984),(497,8892357580805304320145),(502,1080987069898670224),(503,8265100726655300206736),(507,102158511920029105136517204),(508,1085496717980950733),(523,1116992766971658265),(535,73752592536779443454320793),(538,309521584070567438007828676663),(550,8412710711340798935190),(553,122408203798455938494070850),(558,1117015867252736089),(574,3948026620171965292614),(578,1094498417932353582),(613,123160135155868),(614,4169401061505165950993),(618,436897548205604886),(621,1117026313418735794),(630,4612231017211802509404),(643,194620672491619),(644,194621209362531),(645,194621209395299),(647,15705358563),(648,16242229475),(649,16242262243),(675,69822771741057691754823728),(679,13282160193960348811304),(680,2434149150677748454006948261855266),(685,1080992019110232232),(686,1117020816129196200),(687,1117024664621220008),(692,1099011914909311159),(693,495454789460271181),(696,4058765635257266298927),(697,563013731605774365),(698,2515308503280075497729613917339700),(709,2535581007851665260734022372622370),(711,14610325769466728251436),(715,8892375592454766067885),(716,131957302051020),(717,131957302050988),(718,130307833176236),(719,131957301805228),(730,103915862761628),(738,508963937866612783),(742,133606435250206),(746,15089945614031377539106),(757,824256049930616982),(768,114363102478481),(771,13724918087124272185396),(772,698109625463693394),(773,13724936103172250435636),(777,134706416484532),(778,837733308539813917),(791,75264598406563314047271062),(792,131957033476281),(808,1751936541212688390),(809,544999333096251417),(810,2312442300355490579888528234397714),(811,1823994135250616326),(812,14315123789751604543522),(813,15089887040847405711394),(815,14499591230488700059682),(816,14647165183078376472610),(817,119687788712478638835613742),(818,963869287847886934),(819,3187043),(820,113811198918822),(821,3186983),(823,134706416558269),(825,3350827),(826,113813011087505),(827,14315123807345938333762),(828,1382641371768307718),(830,74961997935707891241967758),(831,282281160255261593010564563010),(832,114363102486726),(833,1040449725382910150),(834,14942313105852063088706),(835,15052993570294320398402),(837,8412701700842472407194),(838,127008023118031),(839,73148867582310617599099087),(842,3187027),(844,136355885326525),(845,508960089509019662),(846,414381198463688735),(849,120960977551517),(852,1094504467595583690),(853,2271899778577775247328590166507564),(854,133056746512539),(855,436897547668414481),(856,297140974714950986839901093940),(858,396364600662482975),(859,1058466322915647630),(860,114363102478407),(864,8966104026902922125513),(881,508966136889991216),(928,1026944424327372998),(935,20771641885506027784754795814628851746),(943,770176016668516450),(945,1117024664621359281),(948,133055538471123),(949,2535600817311215543840439949131810),(950,1049400842966925360),(951,103916332564659),(952,932341891634348177),(953,614091710584585833374241325254),(956,9150688574425945243852),(1059,1094495120471548102),(1060,8264925050529462878257),(1061,120960977658069),(1062,508960089509019718),(1063,126457662546031),(1064,125359158403281),(1065,113813011112078),(1066,133605831188693),(1067,131956831797359),(1068,279253966376927249),(1069,9150621011629736509529),(1070,1058459725644292241),(1071,508958988453543953),(1072,102816283074587),(1073,66528238960695),(1074,1094503917638443206),(1075,129758144315535),(1076,1026940026482163865),(1077,544999334170386520),(1078,12215238719),(1079,8043600124601765904416),(1080,436897547735531551),(1081,53332220182559),(1082,1080943081916342302),(1083,66524144877606),(1084,752161617890566242),(1085,1058466873409683663),(1086,66528238960665),(1087,74962256293719262832951494),(1088,8523422700980246069390),(1089,8412692695292820635790),(1090,128108541165735),(1091,1026937277300465809),(1092,584376615431939793531317059724),(1093,1026937277166215368),(1094,8892389100502855794830),(1095,1035945575932575886),(1096,1058448728514674830),(1097,508940846511808544),(1098,8855419025868775497821),(1099,1080949679992578107),(1100,128101225758808),(1101,12483739711),(1102,131956831281259),(1103,8412701699742960402574),(1104,120960977592518),(1105,1094498968359354550),(1106,3947882487389555646478),(1107,15033565217),(1108,12483674175),(1109,36574175502948083540893744),(1110,1013423728900579470),(1111,58830785069118),(1112,68723436617776),(1113,4169459590705384341542),(1114,118211527385238),(1115,4464621033075656671270),(1116,544997684231733304),(1117,8892366596800853450951),(1118,132506923163821),(1119,102266998014131),(1120,562984042241654816),(1121,563003283695140895),(1122,1044962122311065775),(1123,32988570320927),(1124,32989308649504),(1125,436899746758787103),(1126,14631485535),(1127,86322065391674),(1128,2028448957264014187371642338213922),(1129,8412728729038447321295),(1130,1040449725382910154),(1131,1026944424327389391),(1132,14362312799),(1133,14362984543),(1134,14362075215),(1135,806178422186795034),(1136,96768768712846),(1137,1117010367546572857),(1138,1040432131183337622),(1139,9150593984536427307062),(1140,1117015865104793657),(1141,98967590600828),(1142,131955220668446),(1143,1121489776844202014),(1144,96218677297307),(1145,73148646198803254827434014),(1146,120960977592474),(1147,1491007),(1148,1035927981598662798),(1149,133606032556210),(1150,16309330098),(1151,7933050325029493072014),(1152,103366643826843),(1153,12617998514),(1154,1058448728581857446),(1155,1062978718233223343),(1156,1094504467595583658),(1157,4243174525901812195354),(1158,14832607381),(1159,117659421892654),(1160,100067437764751),(1161,13960339654),(1162,15369683039),(1163,113261375381550),(1164,120960977617103),(1165,131957099716638),(1166,1040432130981970062),(1167,1040443126635159694),(1168,7896143326083057901743),(1169,126457662529566),(1170,128656685785118),(1171,10469482555),(1172,1035930179346415677),(1173,66196141802114401211973664),(1174,1425471),(1175,136354072559711),(1176,136353267253343),(1177,136353804124255),(1178,30789547065375),(1179,1035945575864721494),(1180,517972787932479526),(1181,1089999759597133854),(1182,8634085096041432768608),(1183,1035946125889749142),(1184,116560246309013),(1185,1094498968963571893),(1186,16309330130),(1187,113812004274351),(1188,4058499894839288782862),(1189,131957099716711),(1190,131957100232815),(1191,102266997989527),(1192,62569216715274728079884319),(1193,1053965465556877359),(1194,1053965469784858720),(1195,123159933321309),(1196,129206173802669),(1197,131957301846188),(1198,1080987070167130256),(1199,563016481593032760),(1200,562984042040131613),(1201,37783396497502685985865832),(1202,4243030393119402549274),(1203,792727553399988360),(1204,4464621033075992485968),(1205,136351858475181),(1206,8117553765420777758818),(1207,563016481593065532),(1208,1094495120404332701),(1209,522480785270726711),(1210,74962256293719262833090758),(1211,130307833028780),(1212,8966135553749580988598),(1213,102816753819802),(1214,563009333223710749),(1215,128101225758776),(1216,136347294523422),(1217,1117021357562339383),(1218,4612231017210325721117),(1219,563012083009683516),(1220,563016481592983602),(1221,1008927826727501980),(1222,97310940299296),(1223,136349642858551),(1224,73148646198807652538597418),(1225,534850550051423518200377278608),(1226,1085492868750647503),(1227,121504424427628),(1228,1089973926376104090),(1229,563012079787966481),(1230,1062978719844098255),(1231,129207784259739),(1232,15772434587),(1233,1040432681274695830),(1234,1058466322848465038),(1235,15772434575),(1236,544969643463671840),(1237,8080642289268698595479),(1238,7896008188952144691261),(1239,1058448728581857422),(1240,4243030392569445408806),(1241,8265118744350733107257),(1242,517967838720778295),(1243,1067415241476407344),(1244,33249260347934903160397838),(1245,252231819058208793),(1246,544965794837291033),(1247,12507342870528068485154),(1248,968388282986971311),(1249,1040455772025569454),(1250,1103498469489172659),(1251,96218677321870),(1252,32438814482449),(1253,103908009967648),(1254,927808051544481870),(1255,1058466323049865370),(1256,131953073455153),(1257,131951059410991),(1258,833234654701289501),(1259,68917073721256414755258518),(1260,972895730905194646),(1261,1013428127551529110),(1262,1094495120404332698),(1263,563012083009585200),(1264,8486326530506415726742),(1265,1040449725315760270),(1266,13960339611),(1267,8412728729038447386839),(1268,1058469622188753101),(1269,544999334170386488),(1270,102816283967549),(1271,968388282987135177),(1272,111612242813070),(1273,1080963428250878096),(1274,1026944424662982860),(1275,563016481593114706),(1276,100615380688935),(1277,1116994424494465176),(1278,120410617782426),(1279,113813011087515),(1280,1026944424931451080),(1281,522480784196984887),(1282,14765744338),(1283,133605428519127),(1284,7969961829225159319755),(1285,8486475169637500305608),(1286,4464621033075992485936),(1287,129207314825370),(1288,563012083009781840),(1289,3948031106177258872846),(1290,1085491219147604166),(1291,126456253759655),(1292,1035928531555958934),(1293,4612230988069307916313),(1294,134156726853683),(1295,1094477526070509718),(1296,117661569499198),(1297,1094477526070542490),(1298,134698563764284),(1299,129207382007962),(1300,62128917176382),(1301,8855495625552529318092),(1302,544969643799085081),(1303,119311374598343),(1304,113812742299790),(1305,133605831123122),(1306,1094498968963555482),(1307,32438747373585),(1308,1058466322915647686),(1309,1053955574717079606),(1310,119858445148206),(1311,8154384215269987958920),(1312,1080957378722119729),(1313,995348850271780896),(1314,1094498968359362743),(1315,133056142303399),(1316,60479649833022),(1317,127007620407462),(1318,508940846780244000),(1319,3948026620722459328591),(1320,73752592532275843088703636),(1321,544997684567400495),(1322,563012083009732682),(1323,2454431560583041301546289728946210),(1324,1026944424662892697),(1325,3948017612972643049501),(1326,1085485721589465289),(1327,4058765635258407313450),(1328,8966198612941531087050),(1329,134702725243050),(1330,56523849531263103133171773),(1331,8265082711149895884847),(1332,5756068777307792465944),(1333,1040449725517127830),(1334,563003285842771994),(1335,1058470172011749578),(1336,1013423729169260689),(1337,51682348613679),(1338,33249039131134402605867025),(1339,102815746965565),(1340,1044962122311000233),(1341,3579091738698310746141),(1342,7453250304037310570638),(1343,1094503914618151066),(1344,1085494518957400233),(1345,3579091737048439660576),(1346,563016478035976224),(1347,124807925784691),(1348,30239791251481),(1349,126455716888743),(1350,8892398125847945208020),(1351,4612122919274195189789),(1352,56631157710910),(1353,129207382007995),(1354,129207382007965),(1355,3800457151938784780310),(1356,2271899778577775247328590166507581),(1357,14462751814677760114728),(1358,68723436552224),(1359,391843957598208031),(1360,1022377595532795974),(1361,4464621033075656900678),(1362,837769594638147638),(1363,4169401061505434845263),(1364,109962371203209),(1365,1085463728604979342),(1366,1026942225639629000),(1367,129758144315567),(1368,941314451910262888),(1369,102266259226718),(1370,60479246942239),(1371,252231819058208790),(1372,436900847076179993),(1373,8486475169637231820950),(1374,563000535117373472),(1375,74962440756647601322213550),(1376,896276805966422114),(1377,120410617757883),(1378,131957301944492),(1379,436883252742389791),(1380,4243215057748501389391),(1381,3579091738697908314141),(1382,1121529913046163637),(1383,563003285842886688),(1384,8486479672687237652682),(1385,69521536631065378811396296),(1386,1103484725191131290),(1387,4169459615997507526704),(1388,8671005660219488985293),(1389,4612122919274396909600),(1390,8486331036855090659496),(1391,3468402267056396263455),(1392,11677843550),(1393,8671005660219488985288),(1394,129207784571087),(1395,1044962122311065769),(1396,1121523315976364201),(1397,1121529913046130869),(1398,8560329705974331457736),(1399,1085463728873414798),(1400,3357586677581343965215),(1401,1094503917571219669),(1402,1080992019110232231),(1403,1117026313418997970),(1404,8486488679886492393677),(1405,1062978718636040394),(1406,1067478470241165512),(1407,4243188036700694306842),(1408,4612194984015730270287),(1409,58830180966462),(1410,15839617250),(1411,103366643802266),(1412,118761685434451),(1413,544757696257672149703024877708),(1414,134702725243058),(1415,522480785875066962),(1416,123617277192007761833295906),(1417,65893172346856601891029021),(1418,68726725247005),(1419,133603280773303),(1420,4611965274043032272913),(1421,133602609111123),(1422,1040428282691272873),(1423,103366643630131),(1424,129207784521915),(1425,73451135912689123112706255),(1426,124802355322962),(1427,1053910488633172043),(1428,544983389170819097),(1429,1080993118353596618),(1430,3948026620722459303962),(1431,68727262117917),(1432,563016481593057309),(1433,950311204596441162),(1434,2271889873848535090615370251567138),(1435,1058466873409659034),(1436,1026942225773822109),(1437,8929061902373466046630),(1438,4464621033075992297545),(1439,8929206035155875692742),(1440,129207784669403),(1441,124802355322930),(1442,950311204596441114),(1443,120410416423054),(1444,9187573052624927908041),(1445,8966203116541158547657),(1446,972895730301067417),(1447,74962366992199753001500882),(1448,8265069165717538734161),(1449,127008761258150),(1450,1040450275608510665),(1451,101708986810400),(1452,136355885252797),(1453,1089973926376063130),(1454,1040455772025569327),(1455,111613048217754),(1456,103366643761309),(1457,129205234262173),(1458,127558852821063),(1459,563016481458577449),(1460,4464634545524208762929),(1461,950371128114380891),(1462,4612231004565807792185),(1463,8929264583050610270409),(1464,1094477526137757862),(1465,534854176828936409132123234440),(1466,8855220860884745650208),(1467,4612122919273658318877),(1468,262473513392659557448776220706),(1469,508960090381475872),(1470,8560329705972183711912),(1471,1089973376687325334),(1472,64987511112390551941013536),(1473,1085496717980852429),(1474,1121521666105204940),(1475,8929215044004330766538),(1476,65288783422205408773849233),(1477,14315123789751940145186),(1478,1040455773166624934),(1479,1094478076094898330),(1480,1121529911972421813),(1481,9003105606939157643476),(1482,73450729886136926427529384),(1483,71636529436903901433528456),(1484,282282369181081190045405478946),(1485,8412701696994047139994),(1486,1044962122311327951),(1487,517963990832963654),(1488,1058466323519676623),(1489,32040223946947669793529928),(1490,1121530463204868153),(1491,65289927034733297868169242),(1492,8929206035155875651785),(1493,990912328505090250),(1494,3579091738697773875229),(1495,1040451924875935951),(1496,1094503916765667511),(1497,129206576603278),(1498,129206576603281),(1499,1121529913046393045),(1500,8006855317922267128010),(1501,1058460275534569670),(1502,1085495067505197165),(1503,517963990832963606),(1504,118211460325577),(1505,36574175502956330415161377),(1506,1058448728716075162),(1507,1094503917571096746),(1508,8302030241399103266870),(1509,2535600816102142132265419658395682),(1510,508940846780121105),(1511,132505044336785),(1512,1026944424931295389),(1513,114363102478511),(1514,1026924631440031901),(1515,58830180827183),(1516,14905419600110645796898),(1517,279256165467283485),(1518,102816485294234),(1519,819754099772031030),(1520,1013409979166220342),(1521,129206576603334),(1522,1022385843010953298),(1523,8523422699330979070151),(1524,5755947164728985870365),(1525,96218677100583),(1526,1058449279075868826),(1527,562982392168710161),(1528,8892398111550401233038),(1529,113813011087535),(1530,119861331804371),(1531,121509928083611),(1532,563012083009585169),(1533,1035927981598785678),(1534,6161707950666083065870),(1535,8412701705241055846598),(1536,74961296842272971862442016),(1537,1067482319471370445),(1538,896276805899272230),(1539,8523422700980582056135),(1540,8523413693780991590574),(1541,62129386938385),(1542,8929260061856581927062),(1543,1085496716839960746),(1544,6862837375892594237487),(1545,129204025663563),(1546,1049400842967154736),(1547,508936997617008665),(1548,8855446083207178027152),(1549,125908511481958),(1550,4058752127206894788655),(1551,128107534688406),(1552,97315168149536),(1553,616567892894588971334980010152),(1554,1067464173972308110),(1555,4612194985665601552426),(1556,8855495625550381531290),(1557,128107668250740),(1558,1040450275608436886),(1559,118210788769881),(1560,118211393167510),(1561,8929210537655118815386),(1562,914324739983245419),(1563,133055739773139),(1564,8486511180284925698087),(1565,279256165400182801),(1566,981851247072927834),(1567,70428415436174596618125454),(1568,1974367),(1569,126458401571015),(1570,563016477834666032),(1571,522480785875066930),(1572,129207784546474),(1573,79170139185167),(1574,113259361722383),(1575,508963937799503889),(1576,508937547372822559),(1577,396364601467789343),(1578,1008892086827352125),(1579,1085496717980573866),(1580,1121530461661241528),(1581,1089970077414260850),(1582,96768768688283),(1583,846779546095444138),(1584,8670793969594175840286),(1585,8928787148155472281630),(1587,133055739805907),(1588,4612194984015260254237),(1589,98967590600734),(1590,73148645658364701667803166),(1591,1085463729074946203),(1592,8486322025807343861928),(1593,522480785270988887),(1594,3579091739247462580241),(1595,1040455773099507878),(1596,73148720008327234683551774),(1597,1094503917571063974),(1598,1094503917638443174),(1599,102816753819818),(1600,101716571013289),(1601,121510666354899),(1602,842269349196808334),(1603,1080977166776803345),(1604,119857237205085),(1605,9150566928848098377817),(1606,8264979100320718872634),(1607,282281160255261575416230772770),(1608,4612231017210728636476),(1609,1089984367642452046),(1610,8929278042715825545322),(1611,119305132736568),(1612,7600878270131204579382),(1613,1094495120403939471),(1614,8633639238578072944670),(1615,833262699832221838),(1616,8633639238577267539998),(1617,37783101264018667076845585),(1618,1058470170803527855),(1619,119858981978175),(1620,121510666248348),(1622,72543592520302671315025980),(1623,1053911039865626654),(1624,972895731106365592),(1625,4464621033075656900646),(1626,102816149790865),(1627,102816082632849),(1628,1026944424327389329),(1629,1085466478122491934),(1630,842270998598623402),(1631,75262532177547534582202398),(1632,824250548479680542),(1633,1085496717980590253),(1634,58829979639870),(1635,16617236419402998021066510551551901730),(1636,73148645685392346746077214),(1637,517967839324987442),(1638,990912328639144093),(1639,599232500292505206097327014088),(1640,981853444753825822),(1641,1085496716705767622),(1642,1094503917571219657),(1643,8523233530552564129959),(1644,6863017556719449718934),(1645,1080981022584717456),(1646,129207784562858),(1647,1121523315976249510),(1648,11812593830),(1649,614090803558139179633424580776),(1650,9150679559526484951190),(1651,16174022686),(1652,129208119345182),(1653,128104850071694),(1654,1085481321395085454),(1655,109412682432649),(1656,68915671624569631903293594),(1657,3579091738698310737949),(1658,1058460825156141226),(1659,4611965274043233591325),(1660,65288783476248604570755208),(1661,436883252675215389),(1662,119861331779735),(1663,7382769695),(1664,563003286044213277),(1665,409875400350056474),(1666,436899747497377824),(1667,495422350444281870),(1668,7382745147),(1669,62126165450784),(1670,436899747497443360),(1671,9187568539678377894089),(1672,544988885387018265),(1673,544997684231815238),(1674,73450914556265487358607560),(1675,8670996655768945770638),(1676,128106460790951),(1678,7600761199081552486428),(1679,4612231017210392829981),(1680,129204428857486),(1681,1925349),(1682,1035941172315086919),(1683,11812593819),(1684,914280757974417434),(1685,62871780211568413543907354),(1686,9150666051479267508390),(1687,114363102224526),(1688,126459072635059),(1689,1080993118353195178),(1690,1116991675178483832),(1691,1058472370632253582),(1692,8634098664021563957402),(1693,1089988765688963158),(1694,968375087236792473),(1695,9150679559526753444023),(1696,614091710363008705866069606569),(1697,8412728729038313152669),(1698,4612194985665601798192),(1699,136355684065397),(1700,9150675030637351862389),(1701,124806650757288),(1702,8412557571359201657000),(1703,134706416476340),(1704,1090003059340124272),(1705,247606446115881703097323814946),(1706,9150404784419448447030),(1707,111613048217770),(1708,1058449279075877039),(1709,4868365158278864008908126553432206),(1710,1099011914909573335),(1711,990912328102273181),(1712,6899906541816393212058),(1713,56524071293057988176257054),(1714,563012083009683485),(1715,129207314825403),(1716,1116955935009816606),(1717,8855495622802609111210),(1718,1094478076094898346),(1719,8855486589212658491422),(1720,508965587134054430),(1721,103366643761295),(1722,11476131870),(1723,9150130059342674067486),(1724,1040432130981970075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563448,get4 s2563448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x358c35f88a70999 0x192439c811104ba 0x23bc496864b0e5e 0x95c16787250c8a) (w 0x762088c44f11ee 0x33c6b044cd9976 0x31961108c6c91df 0x1cec28988c511e5)) (q (w 0x18a465e82110442 0x23dc63082cf0e4a 0x32f463287348c53 0x35bc2a0814502ae) (w 0x190c31488f38c66 0x44432482cf0e4a 0x18a647b825718c2 0x318431485fb11e5))) (q (q (w 0x95c16787250c86 0x18a6088864911ee 0x12d42cf85811939 0x1cbc1568301004a) (w 0x192c481855b0556 0x1ce439f82570c66 0x23bc38087331a9a 0xb3c39288f718d6)) (q (w 0x31ac65f815714c6 0xb3c39286490c52 0x32ba2adc11111ee 0xc1c2cf86e318f2) (w 0x1afc2fd86130772 0x5e40ff87290c66 0x77c0ec804903c2 0x2dc409b81110e7e)))) (q (q (q (w 0x97c10882cf0e4a 0x544266873904ae 0x24b42ad813911ee 0xb3c06787248223) (w 0x318c5a285f68ab7 0x12bc65e8c6b14c6 0xab4088873d0c8a 0x1cb42ad87010182)) (q (w 0xb3c39282ab01aa 0x23dc12f892d02a2 0x1afa12bc73f04ae 0x7840fb81d70086) (w 0x156e04986e083af 0x1cda309c21b0599 0x1b8c2c385890b02 0x8402186bf0772))) (q (q (w 0x1cfc024872903ae 0x95c10d84cd0e72 0x75e167872511ee 0x1cda266c1b903b1) (w 0x24744488735188e 0x1cec4c0821103ae 0x1c9447b82570442 0x33220ebc111059e)) (q (w 0x55c6a6873518c2 0x1ccc4c081d702a2 0x88439d82110222 0xb3c39288f704ae) (w 0x1c9415281d7925a 0x6ec2be4257859e 0x7b435f46299a66 0x1c944cf82a88dc7))))) (q (q (q (q (w 0x84466481d7059e 0x1cec292851104ae 0x1c9447b81d71ada 0x35e447b4257859e) (w 0x95c39a82a9125a 0x23ce0bc8d2c84af 0x75c16782570e49 0x4446b6873b1302)) (q (w 0xb3c39288f703ae 0x75e0ab825e8223 0x34ba088cd750221 0x2c6c31e4257803e) (w 0x168c39a499f891a 0x2d1618a87289637 0x1cec623c5cd0e6d 0x318e2fe863a98c3))) (q (q (w 0x32046a54c658b12 0xa1c6a54c6d98fe 0x2b542b44c798506 0x8c01389dc95ab) (w 0x32ae1608c3a993b 0x32fe22384930745 0x50a664c8170285 0xb3c14c4d1b8f9a)) (q (w 0x16c42d688289a5f 0x358e454804e9ac3 0x22926b7c0c30e19 0x16b42b74d75859e) (w 0xf741864d79830a 0x35be0668d6e9af7 0x33826bec34b0d39 0x20c3764d7f82ba)))) (q (q (q (w 0x85c1284d818122 0x26c616789b09b07 0x31e06380cd0e01 0x361626e84df0e51) (w 0x360437280850f01 0x361e16781cc810b 0x50a6c4c8030285 0xec6c34d8b9026)) (q (w 0x363614886469b0f 0x361e2d681851b0d 0x10044fe844d0935 0xcdc1a088469b1f) (w 0xccc19d88468683 0x364e27283989b23 0xa5a6cac09104a5 0x34c41554297859e))) (q (q (w 0x2b0c06a819f0b0a 0x14ac2fd8a1c9a63 0x72a50ec62310ee 0x18b42b44d978306) (w 0x13346364d999a7e 0x366e0f088c6899b 0xbba6cec3d70bb9 0x18a26cfc26f0206)) (q (w 0xa52314c57d0ba2 0x167a0c4c2cf0312 0x140c6394387870e 0x16cc02089489b43) (w 0x36962d886469b47 0x442501c3f51405 0x16e431d4da785aa 0x1e340a488289b53)))))) (q (q (q (q (q (w 0x1f42452c1cf114a 0x8226d5c5b30b5a 0x5dc1044dad82ea 0x1cd26d7c06700c6) (w 0x17da6d8c6f50206 0x16bc1cb4db38442 0x4f44fd4db5862a 0x7040dd806693f7)) (q (w 0x36e625080ee9b6f 0x36ee3268a530fcd 0x161c2b3857b0fc9 0x188a2b3c3490a06) (w 0x142c350865b0c0a 0x34ec3114dbd8bbe 0x1fac3a587df1b7a 0x31043234dbd8fda))) (q (q (w 0x370616985b11b7f 0x1f746e1c10b0e55 0x36726e3c64d1b8b 0x76c1d3867d0aee) (w 0x36fa33ec3d7008e 0x7cc365867d126e 0x2e626cec1e10a4a 0x1e6a5ccc5fd0c0a)) (q (w 0x1fb415682b51ab2 0x12cc355863a9b93 0x1b2c0f78b990c7a 0x1f7c3d989370cfa) (w 0x7846e487ed0e96 0x1f74231845f0fca 0x1aae3f587e70c9a 0x191a6e5c3650b09)))) (q (q (q (w 0x31042928d9d0d56 0x1f9c3f28dc10eca 0x9ec31346ab9b4e 0x1a122a4c7eb0a92) (w 0x2e643104d9d8962 0x149c33e86cb03de 0x14943a587df126e 0x15240f087ed0fd6)) (q (w 0x191c3f28dc10eca 0x1f9c3558da71882 0x15261af87da8a4f 0x19f4365811b05e1) (w 0x1f946e4864d0fba 0x19f449b86468cfb 0x1f9c2938c410a4a 0x1e6c08d8a9c8cfb))) (q (q (w 0x18a4101819b0d96 0x1f743f285030cfa 0x149c3f387ed0c9a 0x19f615d8b108a4f) (w 0x1d92355cdc705e1 0x1f9c62085271b4a 0xf6c57c45279b4e 0x236c0838a2b0d96)) (q (w 0xbc4588c72b119a 0x193c3f285030c8e 0x149c2d185250b6e 0x66c3148c5e9b83) (w 0xab415a879b1b8f 0x193c58886469b9b 0x2d8c3854b118b6e 0xad4160879b1b9f))))) (q (q (q (q (w 0x1f946e082ad0fda 0x233434788da9b83 0xcac1c987c49ba3 0x1704280858b07aa) (w 0x128422784130ace 0x37444b7886b12c6 0x1ecc5cc864f0246 0x9f437687e50a06)) (q (w 0x1754350850b0bbe 0x7dc3658dbd04f2 0x168c2a181f103ea 0x1f7c3a587eb0b6e) (w 0xe4e3f68dc10a4e 0x140c1c98dcd0fd9 0x37040f587650fca 0x6fc62f43938a4e))) (q (q (w 0x66c2be8d330c52 0x159e2c38b048a17 0x17062fd85691a75 0x16dc28582d30ec9) (w 0x149c1c982cf0f36 0x261a1c9c5030fca 0xcb445c452786de 0x180c09a85270d0a)) (q (w 0x1d2c3ef87b30c0a 0x150c3cd82b50c46 0x191c4a388da8a4f 0x150c50885a90a4e) (w 0x2be43e245278fda 0x1a1452c8bf50766 0x17cc250836f0a02 0x258c2fd86030c7e)))) (q (q (q (w 0xeb43f087df0f66 0x1bb409a81231422 0x149c173827d04f2 0x7dc0f881f50d96) (w 0x1d2c3ef85c703c2 0x1fac2a185a90a4a 0x16dc32787ed0b12 0x149c52987648a4f)) (q (w 0x1fac28287e90a06 0x149e1c987ed0b12 0x11c0ed8c35074d 0x30d602283a89173) (w 0x1aaa6decdc305e5 0x1f9a355c7ed056a 0xe4c2d485271b7e 0x29b42a443939b4e))) (q (q (w 0x15263258d8c8a4f 0xe4c32487e70b46 0x8a611481888727 0xad454e84eb130d) (w 0x12c434344eb93be 0xeb445c4d8d8966 0x66462f48b98f8a 0xe4e6d383929b7f)) (q (w 0x196c0d1819d1a65 0x1f7c4588b6704f2 0x1a843f285030e96 0x19343f383930a0e) (w 0x37063cd864b0fd6 0x191c4ad83a711b5 0x34cc0138b05134e 0x2d9c13c865b0346))))))) (q (q (q (q (q (q (w 0x37043b285a71162 0x140c3a587df0f36 0xe4c28386a10fca 0x192c3f5864d0fce) (w 0x68c0cf8d329b83 0x1f7c13d82790cb6 0x1a843f285030e96 0x1fac32683930a0e)) (q (w 0x62c0e54dd18c96 0x196c0b08d2d028a 0x374417682bb057e 0xa4c28587650b4e) (w 0x140c3a587df1b82 0x1a8433987e50fc6 0x19343f383930a0e 0x67c531418b8c96))) (q (q (w 0x37062b4822109b6 0x3672541c4631505 0x159c31d4d9d8966 0x37466e18a9c8acf) (w 0x34ca6e9c18b0fba 0xa541118183027a 0x1e6a6eac5f50422 0xb046e74dd39ba6)) (q (w 0x375e1788dcf855a 0x1f746e98dd99b86 0x1d920c5c7e50316 0x374e3f3850b03d6) (w 0x17546e1822905dd 0x1f743f381eb03e2 0x1d2c3ef864b0c92 0x1f9a114c2b50ce6)))) (q (q (q (w 0x2e6413c82b716d2 0x1f9c5b381f10baa 0x8a43f5874b0fbe 0xe4c28386a10316) (w 0x376e0ab8ce08ce7 0x370c6eec2ef11c6 0x1d94339864d0fba 0x8a415a81e10fc6)) (q (w 0xe4c28386a10316 0x78c5cc85668ce7 0x8a43f5867303ca 0x140c3a587df056a) (w 0xe4c28386a10fca 0x55c47142298316 0x66c6e481d905de 0x370c5428b8b0eca))) (q (q (w 0x193432487dd0fd6 0x1f7c114879b1ba6 0x1f943f185030e96 0x7841c985070cce) (w 0x177c59d418b8316 0xe4c6ed87e28453 0x10642fe867e8acf 0x18ec2e3832f06de)) (q (w 0x16842c489df130e 0x17f43028c8e8ce7 0x7c40fa863b0cff 0x2c7c2f34b998b12) (w 0x1a1c255840f119e 0x142427685fd06de 0x152c2a6865b0d42 0x16842c489df0b8e))))) (q (q (q (q (w 0x192c27587dc963f 0x1f7c3d9867289d7 0x13ac3f582b50726 0xcc427946738316) (w 0x17546c683bf1422 0x261c31d82ef0466 0x192c14887dd1b86 0x16243a587df0f66)) (q (w 0x8cc5cc87ea8467 0x1d2c3ef87e70ce6 0x1e6c15a818b0726 0x159c47182ee8ce7) (w 0x199c5c587651b86 0x1f7c2fe86050a12 0x7843f583930e96 0x9a40eb88e28acf))) (q (q (w 0x1882647cdc305de 0x158c3234dc9865e 0x159c620818b0c76 0x192432687dd1ba2) (w 0x158e3cd82b50ce6 0x1f9c6e1823305e1 0x19ce32586490fba 0xbb447185c10c75)) (q (w 0x158c33987eb0a06 0x1f9c5cc818b0b12 0x1fac1c9874b0fbe 0x13ca5ccc18b0ce6) (w 0x18f46ce84631b92 0x238c6ed876517b2 0x2a1417781e10ace 0x31043ee8dc305e2)))) (q (q (q (w 0x19cc3f58b990c9a 0x1f8c3a587df0f66 0x15422b3c18b0726 0x277c2e383bf02d6) (w 0x16843a587df1b7a 0x22e42784b998b12 0x1f6a45cc5a116f6 0x22e425084a71abe)) (q (w 0x317c0c1856f0692 0x7ac0fb87650d96 0x16842c48b9903c2 0xa443ee87e71b86) (w 0x15be30b864b0c92 0x376c462815711e5 0x1ecc58f87e69173 0x1fac149874b0fbe))) (q (q (w 0xafc160870b0ade 0x158c2b382ad0576 0x376a479c3930316 0x1f8c28188c50bae) (w 0x2f5c3b24b1f8726 0x36f44718b1f1733 0x23cc3268c410fba 0xafc160870b0ade)) (q (w 0x158c2b382ad0576 0xc82479c3930316 0x14e4280833307aa 0x13b422785410942) (w 0x48428486250c46 0x1754365867f0d42 0x1f9c32781f703ea 0x1f8c281874b0fbe)))))) (q (q (q (q (q (w 0xb04385856f0fd6 0x158c15682bb057e 0x23cc17383930316 0x155453c43938ace) (w 0x31046df8b988adf 0xab447981e10726 0x62e0c585630ace 0x19ac003c007029d)) (q (w 0x1fb20a7c87704a2 0x365c699418b8316 0x62e6d3818a8727 0x370c3f68dcd05e1) (w 0x23122b1c64b0fba 0x61a2b3c5a1182a 0x15b415d82bf0a8a 0x16242d082f10b8e))) (q (q (w 0x23ce0cc8cbc8a8b 0x159c3f18a9d0a89 0x370c2b187e50b12 0x1f7c32587dd0fda) (w 0x15160e2818b0e96 0x1f8c2d18b111539 0x142c3cd85451172 0x35143f245678b6e)) (q (w 0x1f8c2a185a30ace 0x15143f585b71172 0x13ac3f645458fda 0x9b41358d5289d7) (w 0x1f7c6de82f10ada 0x16242d0818b0e96 0x370c2b187e509d6 0x71432587dd0fda)))) (q (q (q (w 0x375469d44eb8f02 0xbb22b1c79b0bf6 0x61c2b645679b9a 0x15340c3c5890b42) (w 0xbb415d82bf0b8e 0x1f942d085891162 0x62c3a587df0ace 0x1fb427587eb038a)) (q (w 0x13ae2a284eb11c6 0x2dc410885e50fd1 0x514134863504be 0x62c0e58dbd05e2) (w 0x1f746e18a9d0f36 0x1d942c3857d0306 0x118427741cb8c96 0x19ec6ce868504fe))) (q (q (w 0xaec15f865f026a 0xbc419783bb02d6 0x1ecc2e385c91b7a 0xa4430b874b0fbe) (w 0x9fe32587dd1b86 0x9343b285a70396 0x18e420a84ee8397 0x105609a8d9d0d0a)) (q (w 0x171c2a2c61b0c75 0xbb458285870acf 0x72c3f587650b4e 0x153466385c88cf7) (w 0x258c2f1840f0a96 0x1fa458285870c72 0xafc3cd85c11b82 0x1ecc33d82bb056a))))) (q (q (q (q (w 0x169c0c5874b0fbe 0x13ac0e587eb0eca 0x4dc0a283928397 0x15221c9cb7d0a76) (w 0x2cda33dc7650b4e 0x18d42e3496381a6 0xe4c3f146358c46 0xbb431a85410a86)) (q (w 0x72c33d87eb11c6 0x1d942d385b70fca 0x151417641cb89d6 0x88420243938b12) (w 0x1f6c46789ad199a 0xdbc342840b0956 0x1c2c2e086390942 0xb0415f81350f36))) (q (q (w 0x152c1c982bb056a 0x1fac4ef85c703ce 0x1d2c3ef87b304fe 0x162427587650b4e) (w 0x10520f3c24d0396 0x9ac15f83bb077e 0x36f433989df04da 0x192c14887dd1b86)) (q (w 0x16243a587df0f66 0x1ac00a8068882b 0x2df429d800b02da 0x15043f186cb0dda) (w 0x41c08180f7075a 0x224c4ef85c71b76 0x1fac471864f0e56 0x1d942d385b7082a)))) (q (q (q (w 0x1e040e5858909d6 0x22420e5c7ed03ce 0x67433441e78092 0x1f6c4b1870a89d7) (w 0x151625084a7096a 0x17063f48d3b12e5 0x84415282ad05d9 0x62c3f48d3b0bca)) (q (w 0xaa406085268ce7 0x240a293c3490af2 0x19ee11082f1055a 0x1f144b9c15709d5) (w 0x169c2d287e30eca 0x103c2f149ad8b46 0x188253cc7e90316 0x2f2c34385cb065a))) (q (q (w 0xdd42c6865b14f2 0x1fa469d896f0c76 0x1d2c3ef87b30a1a 0x2b8a2c6c9ad0fda) (w 0x1404250874f064e 0x1f7c3d98ad914b2 0x192c3f5874b0fc2 0x162c209886a94f3)) (q (w 0x1f141d9874f0ed6 0x172c2e383ad14f2 0x26b42c687e30a86 0x2d9c13e82790dda) (w 0x1ecc32587eb11c6 0xad40e5874b0fbe 0x1fb44588a9d01ee 0x104e3f68a9d1b8a)))))))) (q (q (q (q (q (q (q (w 0xb0415480cf0e15 0x66c6e182f1055a 0x79a376c5a70eca 0x238c33941e782ae) (w 0x1f7432587eb03ce 0x1f14286819b0dda 0x169c2d287e30eca 0x1e6c3f681cb0b46)) (q (w 0x10342f141e78826 0x1f946ec87dc881b 0xaec2068bca8ce7 0x1d2c3d982ed0c4a) (w 0x12ac4b7440d8316 0x359c15487db055a 0x1fa4202819f0d5a 0x9e45e5840b0a1a))) (q (q (w 0x17242e58587081a 0x1e6c3f6874b0f66 0x34ec3f481e70826 0x102e0e5850d0fd6) (w 0x16f422789970a01 0xbcc311862501ee 0x10361d6864b0fd6 0x9ec13c82e90b19)) (q (w 0x103447187ed1bae 0x192c3f58d3b0816 0x1fb40e5850d0ce6 0x102e3f284130f36) (w 0x10362e4863709e1 0x16f429386b90a51 0x62c3ef87b3046a 0x15141df83bb075a)))) (q (q (q (w 0x151427783b50f8a 0xab420683b50f8a 0xa443ee8dc305e2 0x2dc211ac6170c96) (w 0xbb413488e310f2 0x8d43f585430316 0x1f8c0e585110bbe 0xefc1748634877f)) (q (w 0x177c11a87eb0a86 0xba63f181cb0a22 0xefe179867b11c5 0x14442ef823505d2) (w 0x1e6c0f3840b0fc6 0x1f940e587ed0826 0x162420a827e83cf 0x35b211ac5a10fda))) (q (q (w 0x1e6c156818b0ebe 0xd2c3ed427f856a 0xdac15483c501a6 0x62c2b68a550306) (w 0xab408385890b42 0xb0438582b50f36 0x1a4c13f8c010e56 0x152c15d82bf0cc2)) (q (w 0x139c2e3854d0726 0x1fb4327858913be 0x16842db874b0fbe 0x1fac0e585610a26) (w 0x34820e5c1e7046a 0x7842d287c5008e 0x7ac3b281f70d96 0x1f942a481e78396))))) (q (q (q (q (w 0x79e0f387e4846b 0x1fac0c585c10f01 0xba631187ea84ff 0x103c234832b1545) (w 0x1a5c4b785e310d6 0xba413e82790baa 0x9fc45c87e30a86 0x1d2c3ef87e91a76)) (q (w 0x72c0f587650316 0x16dc32784e70fd6 0x53a1c9c7ed056a 0x18142fa86590422) (w 0x1d2c3ef86230bf6 0x53e3c085250fda 0x1fb43cd82b50ac5 0x53c2df863b078b))) (q (q (w 0x7d40f888b911c6 0x1fac0e581eb0eca 0xe4c3f682b50b6e 0x24295414f8f36) (w 0x19c40c440099546 0x18142fa86610422 0x150c00441898bf6 0x9e432c866b0013)) (q (w 0x9340c482e90817 0x7c40c5874b0fbe 0xad40e581eb03ea 0x150c0f383930fda) (w 0x188a0c4c2350fd6 0x150c0c488e3078a 0x1f942db814f0fc6 0x1e6c0f382350fd6)))) (q (q (q (w 0x7740238a20829f 0x181432f418982ae 0x150c00486230cda 0x7d411a87eb03ce) (w 0x62c0e581f103d6 0x1f8c20587df0e96 0x1d2c3ef824d0312 0x7d40f881e10316)) (q (w 0x7dc36581eb0eca 0x8d40f387eb0396 0x1dc43e240098fda 0x2a8c2958313028a) (w 0xc5a0c4c5430316 0x14ac0c4814b11ba 0x1a242a1818b1546 0x1d940f086050baa))) (q (q (w 0x1e040fb86cb03d6 0x9fc28687e30c8e 0x1e6c004814f0fca 0x8d43f581e70fda) (w 0x188c3ef874b0396 0x9fc28687e30a86 0x1e6c0a7800911c6 0x2611a87eb0fca)) (q (w 0x238c69d8b690c75 0x7ac3b281570a1a 0x1f8a0a5c7ed0fd6 0xab40a2814b1966) (w 0x142c0cd8c5f03b2 0x7842db818b0012 0x1f940e581eb0eca 0x260f382350fd6)))))) (q (q (q (q (q (w 0x354a0a5c9a71a41 0x8cc2b682bb056a 0x1d2c3ef87ed0b12 0x72c0fa81eb0316) (w 0x18ea0a7c0090b42 0x181431d41898b12 0x1f7c2c481870576 0x7d40f8818b0e96)) (q (w 0x28420c3c1cb03d6 0x1a1c3e2854b0766 0xdb42ea841914e2 0xadc31f863b0692) (w 0x1d2c3ef87b314aa 0x1b2c0f587650316 0x16243f581cb03ee 0x16dc32782b50012))) (q (q (w 0x1faa0e5c7ed029e 0x72c004814f030e 0x238c0ab8b708013 0x243f6414f84d2) (w 0x61e02188e08013 0x6740e5c04903b5 0x7d62cf8b0483cf 0x34c2119c3490d35)) (q (w 0x1aac3f3423586ca 0x370c1df427f8012 0x1f74324827f0f36 0xade00487e70c9a) (w 0x179415682111205 0x1fac69d818b05e2 0x370c15b87e90c92 0x19343ee827f0f36)))) (q (q (q (w 0x1f9213fc0090fce 0x1f8a15bc1e103ce 0x192415b85a91bba 0x1fb43cd82b503c2) (w 0x1f9c32687dd1b86 0x87447142b78012 0x15bc33282ef191e 0x16ac3f2850d1986)) (q (w 0x192415b87c5126e 0x370c3f6879b056a 0x243f3864d0fba 0x18ec1d68bbc856f) (w 0x150430f861b09e6 0x1f8c67081450a56 0xadc17788e31bb6 0x19243f58c410316))) (q (q (w 0x1e6c15a827f03c2 0x19343ee8dc30fda 0x26fa15bc0090fce 0x18ec1fb8165035a) (w 0x129c2588a8505de 0xadc3f48d3b12de 0x62c3a587df1b86 0x19243f5864d0fba)) (q (w 0x1fb43cd82b504fe 0x2b9215bc0090fce 0x1f8c3e2850d07ae 0x16b42d885b30fca) (w 0xba63b281e90d96 0x13ba189c0090fce 0xc4c323431796da 0x1f9c13f82b71882))))) (q (q (q (q (w 0x1a545c543138012 0x12c42f283f7042a 0x1fa469d896f094e 0xad415b87650626) (w 0x62c3a587df0f36 0x1fac3f6864d0fba 0x9fc00487e70c92 0x24dc286814a842b)) (q (w 0x9fc0f087e503ce 0x1f8c0a782ee856f 0x370c32482b70b52 0x1f9c32687dd042a) (w 0xab46df414f8012 0x243f382e9029e 0x53e10a827f03c2 0xade10a8dcf0fd9))) (q (q (w 0x1f9c620814f0c8d 0x3334385414f8012 0x129c25a83f30fb6 0xbbc18b85e30942) (w 0x8546e18c410316 0x1fac69d864d0fba 0x1fb40a787e90c92 0x1f9415b80090fce)) (q (w 0x1f144a38764829f 0x53c32385ab0b5a 0x310413f81e1042a 0xe6a004c0090fce) (w 0x369c004414f808a 0x27ec0cc8c6c8013 0x8561678af08317 0xbba13fc15319bd)))) (q (q (q (w 0x163a15bc2b5059e 0xd542c042e98cc2 0x41c4cd43138b22 0x17e45198402862f) (w 0xe6e13882b68727 0x21da1dfc3c715f1 0x23432843c5828a 0x102e1678cf687ef)) (q (w 0x182a206c4d915b5 0x19ac32c440f8822 0x104e2d487e28823 0xe9a20ac2cf12c9) (w 0x2a72234c8531832 0xb3c5ab44d983d6 0xb3c14a4527856a 0x3260648650852b))) (q (q (w 0x151615c80c30829 0x2f5a1fbc08907ed 0x1040e84549859e 0x179420785e88a9b) (w 0x196c33386b30a0e 0xf145a9440f8cb2 0x141c2ff85e48ac7 0x1caa2b7c69f026a)) (q (w 0xab420a458d810a 0x129c066899e8b1f 0x269c011889e8b7b 0x36745ec45c18b0a) (w 0x182e15a8c908bff 0xb3c06688df0b79 0x6cc0dd85808b7b 0xf8e1ee83e28c37))))))) (q (q (q (q (q (q (w 0x2b9a31ac03500cd 0x150c2e2463782fa 0x8e411f825e8cbf 0x19b60a88b3a8cd7) (w 0xb1a338c03f1a0d 0x8430d467380ee 0x1c642fe871c8cf7 0x22744a588288d13)) (q (w 0x1a5e13882ee8d27 0x1a6e41a85ab0fa9 0x86234fc2710e09 0x129c3fe42198cf2) (w 0x22bc4174679908a 0x1ae60f489a88d57 0x33c2376c19916c1 0xbe421e474b819e))) (q (q (w 0x1c410c475f85ea 0x7a44634071825e 0x1ce42e68b1a825f 0x369c32342199236) (w 0x1dc602489c68ecb 0x18f23eec01901e1 0x36944184879894e 0x16562ca8580913b)) (q (w 0x20ca46ec2c10e11 0x173449148df96f6 0x115426a48e1924a 0x16046b043118622) (w 0x24de2d087f891c7 0x25962d585a10fa5 0x321c36483b50dad 0x26b62d887ce932f)))) (q (q (q (w 0x156429e49bf8b66 0x28862d58cfe93f7 0x26b253cc4291389 0x1f1a4d6c64714e6) (w 0x13bc27984a7076e 0x2b8e0fd81da95b3 0x105c3724ae7831a 0x21c3704417931e)) (q (w 0x1bba043c431010a 0x2445df4af1959e 0x2c466b0864695f3 0x2a7a4dcc5b11371) (w 0x81c0a14b1b84e2 0xc3c5cf4b1f840a 0x2d5e1388892966f 0x19c256bc1eb15ad))) (q (q (w 0x169c3e9467183d2 0x9c43614b698b66 0xd942c04b998db6 0x1f4c52987ce977b) (w 0x2f5e66287369797 0x1b32600c4a71a09 0x1cfa60cc6dd094e 0xb0441f4c8799a2)) (q (w 0x3143fc4c8f8e2e 0x12a452d4c918e2e 0x32f666287149967 0x331e3da8cc50f75) (w 0x334639186970e79 0x232256dc3b715b5 0x33414cc299038e 0x33de630873499bf))))) (q (q (q (q (w 0x337a682c1551675 0x1c1a66fc647056a 0x145c3104d31951e 0x2443c14d538a36) (w 0xdc454c47db8fb6 0x18d21b8c6390c7a 0x60c4f64205840a 0x2a660e482528c6b)) (q (w 0x2b3a6cbc1930551 0x60c6834dbb88ae 0x36fe33e8d8c9b7b 0x21126e1c23d0285) (w 0x25326e2c71b0582 0x3aa6e4c8570a1a 0x19cc0754dcd806e 0x941c4467381de))) (q (q (w 0x374603c80ea9b9f 0x5c41324dd38982 0x375e0a48da29bab 0x34f25c4c2851711) (w 0x337a6ecc281043a 0xac0314cdf85aa 0x377e0b7853a9bbb 0x191a6e7cdcf01dd)) (q (w 0x46c35e4de185a6 0xb0c6354de3822a 0x16243e94de5858a 0xb0c68d4de78fa2) (w 0x1a7c38d4de98e12 0x1dfc13887d68d3f 0x2f7c1388d349bd7 0x37be03c80be9bdb)))) (q (q (q (w 0x332a6f8c1150e11 0x1ed44684df3842e 0x3772468c7f10e9a 0x5c40ad4df5801a) (w 0x20e425387f69bef 0xb1c0de80ea9bf3 0xa146ea80bc837b 0x37ee0d981429bab)) (q (w 0x34b26fec45709a9 0x1b8c39c4dff82b2 0x5345478d1c8dc7 0x10742414a8f89e6) (w 0x1ea40c288328907 0x29e05381809a3b 0x1c920c0c3b513bd 0x1ce2700c7990082))) (q (q (w 0x1ea2701c73f13be 0x7b43644c119822 0x3ec3874e058fa6 0x381e08c86f881f7) (w 0x382608581190dc1 0x1f5a705c81b0285 0x1eb2706c6eb08ce 0x119c35d4e0f88ce)) (q (w 0x13c470683b70db6 0x1b440a14e1189de 0x2f1c0db86a89c27 0x1bfc23388449c2b) (w 0x383e70786e69c2f 0x13cc27784a70299 0x38442538e169c33 0x19ac59d4e1b9c32)))))) (q (q (q (q (q (w 0x1f646f3863e9677 0x3bc215807c9c3b 0x29fc2874e1f81d2 0x388e4d38d369c43) (w 0x2caa6e0c50d1b81 0x389624e849f0be2 0x1602713c3c313bd 0x322c56c4e2992b6)) (q (w 0x384470d8c190ffe 0x322e1bd802895b3 0x38463d780cd0ffd 0x126270dc37f0991) (w 0x102c38d4e2b81a2 0x20e2716c7ad108a 0x19d2717c7af030a 0x2ebc5b74e3186c6))) (q (q (w 0x2e744ba887f0596 0xb2e292831f1836 0x14e25d7c1391a09 0xc7c2254d058a3e) (w 0x3236646879c9c67 0x102a71ac443145d 0xd8c46a4e378422 0x2e421189409c73)) (q (w 0x25060498d3d0892 0x1afa64ac5891929 0x5e429d4e279c4e 0x1c440a14e3b82aa) (w 0x264671789909c7b 0x38be35e83c30e2d 0x166c2cc83811b6d 0x36de12c82428b33)))) (q (q (q (w 0x184033833f0025 0x7060e08386867f 0x21a0c3c1fb030d 0xb3c14d4087849a) (w 0xe1e2708db48537 0x2b2a23ec4dd08f9 0x86c56a44e189a6 0x2b561688d9e9597)) (q (w 0x328a26bc4d71505 0xb4c42c4a8389a6 0x154628b855090b3 0xba2098c1310cfd) (w 0x16cc56b42e98a32 0x2b5e2698cf28cff 0x26e235cc2d30d71 0x16cc33849b985ba))) (q (q (w 0x4be083812e8ce3 0x73216ec2dd16ad 0xb3c4524b578b66 0x26a616889a8914b) (w 0x2eb2651c4e514e5 0x4e46a04bad89a6 0x350609b8d7e99e7 0x16f2668c11119a1)) (q (w 0x14342f944d389a6 0x33b60248cec8b7b 0x360a6bfc2df1b29 0x168c5064d83859e) (w 0x137626e8b2c941b 0x33ea098c51b0261 0x35844524b2d859e 0x2b1e16a8ac6914b))))) (q (q (q (q (w 0xa62651c2e11945 0x3fc5d642998c86 0xfbe18183ee99f7 0x365636684a90d79) (w 0x1cd20dbc1b70285 0xb643964b45968a 0x34740f686d485b3 0x169c0e741ed830a)) (q (w 0x40608086bc9a3b 0x402534ca690dc1 0x1e9a07cca6901f2 0x1eca080c7af130e) (w 0x5444824d9f8ebe 0x36d60ab8d2c920b 0x38fe3cd84570f3d 0x213c41585af0fa5))) (q (q (w 0x2efa720c647109f 0x38b439e4e4388ae 0x20c469289389c5b 0x330439b4d259072) (w 0x20d42d4882c9983 0x20e42d488309c8b 0x104e20987e49c8f 0x392640285af0f91)) (q (w 0x1fb2725c5af0fb1 0x1cba692c8431a4a 0x3ee6f186cf01f6 0x1e7a726c0491a6d) (w 0x1fb2698c7af1a62 0x1e923f6c80f08ae 0x1c52727c7a70b52 0x1fda728c7130b52)))) (q (q (q (w 0x1fd2729c7f50b52 0x2a0c3624e55894e 0x19b609c866c9caf 0x1fe20d4c58b0351) (w 0x5cc1654e59959e 0x125a165cb9d171a 0xee47014e5b8802 0x1cdc37186bf0e52)) (q (w 0x1cdc16c87009c07 0x2d5418642d98e4a 0x2c262278b0896ab 0x2bda72ecb11009d) (w 0x10045028e5f90aa 0x398e2d587ce9cc3 0x20c2732c5af1569 0x43435f4e4b9c96))) (q (q (w 0x3e607c8a690e02 0x4363d485a30f49 0x29a640485a31009 0x199469a84571b11) (w 0x1f9c22b88089ccf 0x38fc3d64e69907a 0xc3c0a288b69c7f 0x17a44fc852e9cd7)) (q (w 0x112422583f3061e 0x31c6b7872c8a5f 0x1b3c01f8b5693f3 0x39b61878d12807f) (w 0x3382737c18d0285 0x38a45d94e7182a2 0x168c4174e2986c6 0x317464d4e73907a))))))))) (q (q (q (q (q (q (q (q (w 0x348264dcc9d03b6 0x34470f4d218086 0xad443c40318062 0x143c56584da9ceb) (w 0x39e61108a7f1cef 0x278611089e1143d 0x16041d381bb12b5 0x6741b1804903b6)) (q (w 0x182e30586fa9cf7 0x1eaa73ec0cf1cf1 0x18742fe82ef056a 0x3a060228d369cff) (w 0x19a5cdc0d11735 0x4740218e838056 0x3a1e273864e9d0b 0x226decdbd0555))) (q (q (w 0x33c3804e898126 0x115c22480089d17 0x9f442c4e8d889e 0x1a4c66e884e90b3) (w 0x3a3e0f08ce099bb 0x31726e5c19d1b95 0x4740744e9183c2 0x34a6694888e9d27)) (q (w 0x191c27985bb05e5 0x45408587008b77 0x3a560858728822b 0x2d274bc10b0e69) (w 0x18a1a1c0b90686 0x8ec0784e99801a 0x3a761af888e9d37 0x16a43908e4d0e6d)))) (q (q (q (w 0x1ca432387350b62 0x1cac39d84571592 0x39e408887350e5a 0xc0c20e8aba8e43) (w 0x35a255dc93f080e 0x2864224821107e6 0x113c23386e10126 0x14ba564c73b09de)) (q (w 0x13bc22784670ab6 0x1cec39b893b0b52 0x15f42e8814a8a5f 0x3a1c56481990a5e) (w 0x1c8464385110e6a 0x24c68886e08a5f 0xa9c0cc82ad13c2 0x44429782210556))) (q (q (w 0x315c309452f8e42 0x17460cf82ab0552 0x12a40628aff0825 0xb543238e451ca2) (w 0x184e73c85110ba2 0x391a390c92d1cb9 0x115c564c4ef094e 0x2b82209c3730826)) (q (w 0x2bfe496804f137e 0x50c57f820103b5 0x388c62b88ef0a42 0x104c0cf857d134e) (w 0x14442978e870c26 0x394c32344139cf2 0x1f1a57fc2d50c27 0xb5457f8e231522))))) (q (q (q (q (w 0x39e428884130fea 0x2cc441c44138a5e 0x49c05b4aff8b52 0x101c57780110846) (w 0x112402487711752 0x216c2d580930f9e 0x29ec2278aff1052 0x6641b98e451ca2)) (q (w 0x3a1c27385d10e42 0x104e28884130a5e 0x50a53dc04315dd 0x251c3b88aff83fa) (w 0x35a61b9852e9753 0x16bc40b8ba90fa1 0x362a5d4c1990b52 0x1f3c4a3877103fa))) (q (q (w 0x35a45d488290b56 0x3a1c390819911de 0x76c57044138826 0x14444d3819f0c52) (w 0x24b402789bf0826 0x16141b1862903b6 0x1444209819f134e 0x174458844139cf2)) (q (w 0x174616a85111d0e 0x23be29782d51621 0x161c1568c630ffd 0x23bc0cf857d16c6) (w 0x1fec288852f0ba2 0xd8c3e345d18826 0xdcc72985af0b0a 0x14442e887670332)))) (q (q (q (w 0xdce20987f50a5e 0xb541b98a7f0c25 0x191a16ac52f0826 0x66c73b43739592) (w 0x2c42209c2210556 0x1cd2297cd631b4e 0x1e946b1883119be 0x369c6b186470b62)) (q (w 0x5a468145d185aa 0x1cdc047808b019a 0x5a62d485af0ea6 0x3343e780491a51) (w 0x5a441487350b56 0x13bc1fa84a51c86 0x115c3238e4f1c8a 0x2b3c72341698012))) (q (q (w 0x50a477c7650c27 0x440fe80bb0502 0x264a05dca7b03b6 0x95c0a183d70502) (w 0x108c0a880bb031e 0x30c47468b7f080e 0x1f4404980bb8092 0x16a42d788170dee)) (q (w 0x1f3a4c9c467089e 0x216c2d580930176 0x113c4c988131052 0x139c0b4876511de) (w 0x3a1c2e882d51b4e 0x115c7268e188177 0x2fc42bf41698012 0x6741b18049074e)))))) (q (q (q (q (q (w 0x119c3058e168aff 0x2aec0498e191c1e 0x67453d81690afe 0x3a1c28885d10176) (w 0x393c3b240bb85aa 0x182e723864682d3 0x23be167845706e5 0x1bda1b9c2cf06e5)) (q (w 0x2e9a4c9c85b0b52 0x16a439a8ac9819a 0x2b84564873695c3 0x129c68489930126) (w 0x2b26233844f09ce 0xdcc5648e471a11 0xb540b488ef0012 0x2f4c2e9858082d3))) (q (q (w 0x79e0ce836303ce 0x1ebc3628adb0f31 0xdce0f3819d14f6 0x52a2e9c2011ce1) (w 0x1baa0a5c19d0c52 0x246ec885b1522 0xb3c70c845708ce 0x67453d84e706e6)) (q (w 0x22f40a58d4b03ce 0x2ec0b485d10ba6 0x189205dc2d51d0e 0x2b3c421416985c6) (w 0xb3c6d287f485c7 0x1e722e8c79d06e7 0x15fc3e346299a12 0x1fd43148e530b5e)))) (q (q (q (w 0x3a1c2e88d630a22 0x8040a881d88ba3 0x22f61678da48c53 0xdce3ce83731ac5) (w 0x14b2477c8bd0f39 0x1ed452b88d10652 0x3a14366452d8e9a 0x33840a2852d03de)) (q (w 0x9ec37781e1075a 0x12c454282ef1a22 0x13cc54e89570966 0xad416784e709de) (w 0x39343e3452d8ffe 0x358c2968e530b5e 0x1fd4004845711de 0x367431e452d8f3a))) (q (q (w 0x2a141778bd90c3a 0x118c16782b5153a 0x16bc0f387c68c3b 0xdcc32387f51ca6) (w 0xb5405d879d059e 0x22bc6c540bb9d0e 0x25b216acc851992 0x262472248d18942)) (q (w 0x8424f83f30c8e 0xaac108821b05aa 0x369c30585d30332 0x8d405d8e870e42) (w 0x182e29782d58176 0x20c454e8a850bfd 0x289a2ffc7510f4a 0x2ec30588ef9486))))) (q (q (q (q (w 0x1eac58787a68c17 0x39fc31e82b50f4a 0x112c30c8ac092db 0x1bfc28280930bc6) (w 0x25b441888431072 0x127c24e83f30942 0x22f43d34619889e 0x187245ec5e30a0a)) (q (w 0x1eac40e87bf0eae 0xbec28a85fe8c3b 0x25b430e85e3117a 0x26422ffc4631cfe) (w 0xad470748bd9ac2 0x3a34250809312de 0x18742ff83f30936 0x358430c8349117a))) (q (q (w 0x17fe22b800908ce 0x16c42d9889f0f9d 0x269c2bd86470a42 0x144430585ff06ca) (w 0x2ec16a88a91ac6 0x17f40b4896e8bff 0x1e9c2fe850511a2 0xb3c3d287ab0f5e)) (q (w 0x16bc1b087d082d3 0xd843e7460b8b52 0x127430588290b56 0x5a432384ef0942) (w 0x1e942d7879882d3 0x186608e80b88c17 0x26520b4c8ef02d1 0x12444783a707f6)))) (q (q (q (w 0x16a42d788170fa2 0x2ec16a81688c3b 0x16ac5e987ce82d3 0x187440988291176) (w 0x9c61081da8c3b 0x112c1fd861d0042 0x391c4c980931d1a 0x246e587651c9e)) (q (w 0x5a4227845708ce 0x2ec74384e70bfe 0x34ba0b4c2d50a22 0xd946b042d58566) (w 0x391a2ffcd631566 0xd940ed860b1842 0x1d94010802706c2 0x5a424e8e790bfe))) (q (q (w 0x24c4c945ff8176 0x119c5078e8d0012 0x2ec2738a4308ae 0x22ee73188288c3b) (w 0x124c00484571255 0x369c323861d0802 0x2ee05d81690bfe 0x39420b4c9950745)) (q (w 0x394c7228e471662 0x2ec0678da70c8e 0x223c5678d248bff 0x51401285ff0ba2) (w 0x8c390801d03be 0x24c56c45d18176 0x17442ffcced1576 0x2ec011872114f6))))))) (q (q (q (q (q (q (w 0x17fc00445d19d0e 0x8c53d85d108ae 0x174674387210176 0x139c6b08d091a61) (w 0x2a3c1d689e48bff 0x17fc6b18a7b09e6 0x2fa22ffc02301a2 0x391c7278e510bfa)) (q (w 0x35406887651c8a 0x2ea2e8c0bb0ba2 0x17462e885111342 0x1f422b9c2c10ae5) (w 0x187645d85a90b5e 0x1c8639a85a90e6d 0x22ee012801d111d 0x15a40118a6309b5))) (q (q (w 0x174405d8221117b 0x22ec70c48d18a1e 0x115c297802314f6 0x2ec743852d0012) (w 0x2344297452d91a2 0x191c3098e528a5f 0x23ac6ec8e168c27 0x191c54e8e4e91df)) (q (w 0x7846d3861311de 0x8c2e981db18de 0x14bc29680bb003a 0x14b64688e870ba2) (w 0x35400484570bfd 0x3984743852d0176 0x14b62e8850f0a5a 0xb3409c8c7f1729)))) (q (q (q (w 0x8c067890312b2 0x2272297c221004a 0x115c1b985d3959e 0x14bc4548d630012) (w 0x17fe2e8852d0176 0x1744296852f1565 0x129c5d346138176 0x16c442d88310126)) (q (w 0xdcc2e9844f0c26 0x358c45484e70182 0x174429685ff0a5e 0x8c44643738176) (w 0xdcc2e9c025003a 0xdce2968e870176 0x1ada2ffcd371359 0xc0c2128a0b0b9e))) (q (q (w 0x17fc200849709a2 0x8c06885810b22 0x22a46b18025003a 0x3a1c05d84e70a5e) (w 0x174c1b985d10a5a 0x2ee74380bb0a5a 0x3a5a1b9c0cf0229 0xf5c5da452d9b4a)) (q (w 0x13c29680ba8a5f 0x297c394452d925a 0x42c39687371276 0x17fe42a84c88ba3) (w 0xf5c30e85d10ce6 0x664033850f07ba 0x10c6908183031e 0x382407b8a7b0056))))) (q (q (q (q (w 0x229c1018e97022a 0x3a1c29680bb09ce 0x184e00683248ba3 0x174445382031a4d) (w 0x3a1c29680bb09ce 0x19ce08587328ba3 0x374c033800d1af5 0x29ec015804312ce)) (q (w 0x3dc743885b8406 0x139c4538e090a5a 0x2ec2e88673022a 0x2ec2e8811501a2) (w 0x53e1eb814e8177 0x20bc3bb85b10ec9 0xad4269452d8176 0x15fc457883689a7))) (q (q (w 0x15fc73287d68aff 0x1cf46d3882f0ffa 0x2ec2888e870a5a 0x372c35588368aff) (w 0x2ec6d385110afe 0x79c41b457f8a5a 0x17462d785a90fae 0xd8402489dd111d)) (q (w 0x174468487ac8d57 0x3a1c296857f0826 0x235a209c0bb105e 0x138c3f2452d87fe) (w 0x13943e3457f8e6e 0x23222e8cd850e5a 0x10cc2944777924e 0x162452944338c82)))) (q (q (q (w 0x206c6a3886a8a53 0x13943e6488d9026 0x13943e7489d8e66 0x13943e947cf8e6a) (w 0x139437548af8e72 0x137c39a48d18dc2 0x137c39f48ef8fea 0x137c3f9496d8ffe)) (q (w 0x284c39249918e66 0xe402289d31327 0xd84004888f09c6 0xa246db4a0f96e2) (w 0x4e432584da9427 0x284c507815b04ba 0x283e4878291012e 0x283c355c8bb0d55))) (q (q (w 0x1c1a507c50f0afe 0x27444c946158c2a 0x223c2718039008a 0x27841b0890f0012) (w 0x1aae507857f0d56 0x236a4c9c1990555 0x22c439246ab8d56 0x9a44e984e31163)) (q (w 0x23644878add0012 0x17c42c0859f026e 0x388c740801f093e 0x3a7402488bb14fe) (w 0xa4435583bf06be 0x1aae493863c877f 0x2bda1dfc3bf11b5 0x192c730490f8c96)))))) (q (q (q (q (q (w 0x13943ec4a0f8522 0x1aac30a4a138e7e 0x3446b385f70bf6 0xc6450984a113ba) (w 0x125c42384bb061a 0x143c4f489f506ca 0x10044a28291141e 0x344c4984615877e)) (q (w 0x18542f682590c66 0x1f3c1a0830f0a06 0x12ec1868319115e 0x11244238365092e) (w 0x283c28789e913ea 0xefc20089450522 0x1fe426f87388683 0x185646b83a2877f))) (q (q (w 0x1aae148846b0886 0xa441fe84450e81 0x137c3bb879c8e83 0xb660f5896d05b2) (w 0x1dde37784df0dc1 0x2edc497854310f9 0x1d042f9890f0bf6 0xefc2e888ef0522)) (q (w 0x233404987771322 0x111430a47778682 0x24ba30ac29107fa 0x23bc148864b1a26) (w 0x111c487c30f077e 0x143c1b186ab0c2a 0x26442e887770a06 0x24ba30ac341119a)))) (q (q (q (w 0x113c23985fb10d6 0xc341ab8bb88d57 0x264414889db07fa 0x1dde1a088cd0c2a) (w 0x166c0df807d01e1 0x13ec16c8389023e 0x283e14883bf01ee 0xb640e18dd501f1)) (q (w 0x140426383830592 0x87400a8045141e 0x27941d389e1147a 0xd5c3bb8bd31432) (w 0xa444ed83fd061a 0x233430a83bf1322 0x1aac22441c38682 0x2b940e185f30522))) (q (q (w 0x233430a88ef077e 0xff44eb41c38682 0xe8a164c3c711ae 0x140c2878363121e) (w 0x18544c882c90386 0x17441488341119a 0x138c39a41c38682 0x138c39c42d98fc6)) (q (w 0x10cc43543418fce 0x150c39d893b1302 0x192c004893309c6 0xd0416c81c30522) (w 0x23340e185110d1e 0x354619443391b6 0x1a3e50484968c2b 0x1aae3fb84df0e6d))))) (q (q (q (q (w 0x317446b813f041d 0x30344e38bd314e2 0x35400e802311fe 0xa4448c849d07f6) (w 0x1dde1b084330386 0x205c41384ed1045 0xe8a3f1c81b103e 0xa4427c89e51356)) (q (w 0x23fe3bb83610866 0x209c2c48d470c71 0xc3440d88170c96 0x12f425d88ff13b6) (w 0x70c14887770942 0x13943ea46398866 0x1cdc27287d08eef 0x1dde3bb873a91ff))) (q (q (w 0x24c42a185fd10f9 0xa4404988d10c96 0x1ddc50988af0866 0x21f631c87cf0386) (w 0x11cc49885fd161d 0x2a8c49848d18522 0x2344225830f0c96 0x190443e893f07e6)) (q (w 0x284c45784330522 0x23fc0e187770a0a 0x29ba219c6390f9e 0x10cc0e183650a22) (w 0x144421983651656 0x294c51e44338386 0x39ac0ef450591de 0x12432082570752)))) (q (q (q (w 0x174432085051562 0x1624477892f0a86 0x10cc35583bf12da 0x1fec26f873a8a0b) (w 0xa4432585048c73 0xf1c612859e8a0b 0x2b944d389a10af6 0x10cc2e8850506c6)) (q (w 0x70e0e185110522 0x10ce183837d170d 0x70a282c741088d 0x12720e1c2910c9a) (w 0x2eaa3a0c35b01aa 0x236c466887d86c2 0x138c58a870091a3 0x28e42bf85890012))) (q (q (w 0x12fc46c830d0636 0x234425084bd0976 0x245446682910682 0xa4432681c311b6) (w 0x243e682897491a3 0x24ee468868d0385 0x13947028d750f31 0x313447f88af1c06)) (q (w 0x10fc289887e927f 0x1394392443f8802 0x305429c487f8f32 0x25d60f581c30c82) (w 0x48c2cd8aa9172d 0x7400b893f0712 0x1d041ad8b7f093a 0x25d418e8445061a)))))))) (q (q (q (q (q (q (w 0xfec28988b9122e 0x23440e18a050802 0x22bc47f8589113a 0x24fe49d82911426) (w 0x1404238843f1409 0x227446881c3127e 0x1dda21fc2911276 0xfcc20089a117ca)) (q (w 0x23441b28497093a 0x24c421f893b1426 0x13b447f443f9276 0x24fe3bb8931115e) (w 0x24fc4bacb251655 0x1ddc1f984930bfa 0xc3418e8847088e 0x12f425d8a1313ea))) (q (q (w 0x2274498843f0942 0x24ec46881c30522 0x24ec2e882910c96 0x1afa21fc2910c9a) (w 0x212a468c6c909ca 0x22742e8830d0976 0xf4c1ef83d911b6 0x17221ecc43f0522)) (q (w 0xfec48b8cb913a6 0x144c50285891172 0xeb40e1864111fe 0x192c1ec88af113a) (w 0x174446d8291087e 0xfcc59289a087bf 0xf7c1b28497093a 0x284c32589310bfa)))) (q (q (q (w 0x281c3bb85d10522 0xa4427c85d111b6 0xfec46b43df887e 0x1e6c27187249097) (w 0x27d41fd82a08f37 0xa4421f83c711ae 0x245e0e185251836 0x192c1658be5125d)) (q (w 0xa841f9863907b2 0xf1c2928c1b13ea 0x70c1ef8291087e 0x245e1ef891712da) (w 0x7dc1d689df0afd 0x10fc1ef83d50d7e 0x2427183d90682 0xfcc592493b8522))) (q (q (w 0x24ec43d8a2b127f 0x24cc271873b0bfa 0xf7c1e3864b0012 0xf644668291087e) (w 0x319a1ecc91711b2 0x149460d82a111a6 0x10fc14884f50386 0x233448a88d2922f)) (q (w 0xf7c21f8291122e 0xff415043d987b2 0x149460d88d713ea 0x10fc1ef83c70386) (w 0x24620e1c3d90522 0x245446b88d307fe 0xf7c1ec81c3119a 0x2eba0e1c43f0522))))) (q (q (q (q (w 0x13943bf43d98c6e 0x270a1efc1c30e46 0xc3418e80d5160e 0x21fc50283fb0e82) (w 0x70c31d82ad056a 0x192c49885fd113a 0x23fc2c488db0522 0x27ac3e7443f915e)) (q (w 0x22bc289843f09cb 0x1ddc50985fd0c9a 0xa44325893104e2 0x3dc1d0443f87be) (w 0xa4415a8c970a02 0x21fa1d0c2710bfa 0x10fc1d086379526 0xa4432589311426))) (q (q (w 0x26221d0c3df0eee 0x311431b487f842e 0xfec65c88d103ee 0x193449888af140a) (w 0x227446d82910c96 0x284c21f83a107be 0x10fe1a989f48743 0xe8231bc0831b05)) (q (w 0x138c3c048d190fa 0x1cea3c0c1c30e46 0xb2c446491789c6 0x11cc4fa851d1046) (w 0x204a446c291089e 0x207c6a38817161e 0x24ee1f983fb11ae 0x28ac1fd851d11ad)))) (q (q (q (w 0x26261e383d310f6 0x192c165893b0d1d 0xf4c44689890a26 0xa441d088d1078e) (w 0x34ec2fe89168d1f 0xd8430a488d91b2 0xe861d0868f11a3 0x138c39d82710869)) (q (w 0x1e041d080090f36 0xe86347893311b2 0x10d636584e30d7d 0xe86148864b0741) (w 0x70c39184df0f05 0x23bc2a1886289bf 0x31041df82cb0d1f 0x17f426f85d1119a))) (q (q (w 0x144c1d08639125e 0x16244b488ee8d97 0x245e71c868e8f37 0x2334148864d077e) (w 0x24bc2fe84df0ba2 0xe844b686cb0c72 0x23344fa82908d97 0x24fc150493b9322)) (q (w 0x174431c88cd0596 0xefc34783a11276 0x17f436583d3078e 0x18e42e88291125e) (w 0xe861d0896d09be 0x1a3e4778a9709bd 0xe86148864b0741 0x21f446d46cb940e)))))) (q (q (q (q (q (w 0xa4427e86cb127f 0x10d409087009313 0xa44322885f12c2 0x19341a0850101ee) (w 0x9c400484e311b2 0x19163c089330522 0xeb41ea8bf90869 0x262432683410c8a)) (q (w 0x1b2c46d857f11b2 0x21c2c644358522 0x60c4f6863a810f 0xa4432584348b1b) (w 0x21ec296893e886b 0x10d436588db122a 0x28f221ac3a10522 0x23bc294852d9382))) (q (q (w 0xefc294c96d0d1a 0xa44325892f0c9a 0x1aac46685d10386 0x25a44974645886a) (w 0x25b4477864b0b12 0xefc4fa83fd0542 0xeb41e983c711ae 0xa4432086ab0c8a)) (q (w 0x10d446689910ba2 0x12451e46458742 0x150c26f8641183a 0xefc4978e3911de) (w 0xa44466864b0c9a 0x19141d1830f074e 0x19141b184350ba2 0x137a365c4350ba2)))) (q (q (q (w 0xa44325892f04e2 0x39ec51e485f886a 0x204150885f0d1e 0x235c164893b07fa) (w 0x191436583d3078e 0x10d446685d11322 0x24c2164c2910742 0x22ba1d0c64b04e2)) (q (w 0x192c326893109da 0x284c3bb84a111fe 0xa4221ac2910592 0x25d21d0c3df0742) (w 0x27d422383f30926 0x284c2fe84bd113a 0x13921efc2c90522 0x22bc2fe83df063a))) (q (q (w 0xe84325864d1262 0x1ddc509830d086a 0xb2425d84bd113a 0x38e428943a18522) (w 0x28ac3f143df8596 0xf7c18c8511061a 0x192c32684f7197e 0xa4425d84bd0942)) (q (w 0x2a821d0c2c90742 0x24c457b88af0a86 0xc743e7864b0c9a 0x27d41868847061e) (w 0xa4425e84bb0c82 0xe8420089450592 0x27d4360830c87bf 0xe841ef8401128a))))) (q (q (q (q (w 0xa4416484bb097a 0xa4427c82c88743 0x138c38043a18742 0xb2414884bf0e16) (w 0x9c43c043df8742 0x27ac16c44358742 0x138e1d08341111a 0x28e4289897f0a71)) (q (w 0x310421a84e30636 0xc3446d88d3111a 0xb2425d84bd122a 0x24ca21ac3a10522) (w 0xe8414884350c96 0xf7c2508b14886b 0x236462083410b12 0xe842bf82c90742))) (q (q (w 0xc3c68982d887bf 0x28ac51c8a610a06 0x31041a083df06be 0xb2448a88d3097a) (w 0x24cc21a829111b6 0xb66148864b0742 0x1aac62084ed077d 0x25b431c892f0942)) (q (w 0x137a1a0c2d90592 0x24bc4b685fd122e 0x17441a08c41077e 0x13e416c8639119a) (w 0x14a21a0c2c90522 0x233449785d10386 0xb6462083bf0d56 0x25b4150879a8743)))) (q (q (q (w 0xf4c46b83bf07fa 0x1aac1d083ad09ea 0x174416482910c82 0x23341a0892f1322) (w 0x6bc59543a185b2 0x14b21efc85515ee 0x140c28688ef041a 0xa4432683bf07be)) (q (w 0x137c4c882c90386 0xe841a088cd125e 0x276a0e1c2d90ba2 0x70c23883190a0a) (w 0x23341a089910522 0x23ba0e1c2d90ba2 0x140c28684471cda 0x235c1df83df07fa))) (w 0x70c27a83d3079a 0xa4449783410742 0x26442e888cd0592 0x70e148864b05b2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67959012582317134502898406325194252306),(2,836881924411169340971496931398),(3,10847144907794660253719),(4,1753174),(24,66195625410415713527767192),(31,554640662471487170415975325738),(39,95663820357678),(40,972895731106570441),(55,119309226336310),(56,34456821090472030252523526),(66,963870386016215063),(67,963870386016411671),(83,574459795310133834048288792727),(84,563003285842837578),(93,9150620989087667724382),(99,85768014356507),(100,117570471193471488694116358),(109,9135411188751258165245873797788206449078548275226),(124,85772108693537),(125,123155772473377),(128,8633913958155342544954),(134,1080990366889271354),(136,516126),(138,10469777441),(151,32988503203857),(152,37783396502000237560561704),(154,14905419600110310195234),(165,15772434607),(166,927820696397815889),(167,132505849684113),(180,8892357580805170086086),(192,4612194984015663063088),(195,11745468561),(196,563013732679901244),(197,9150607480492104474776),(212,93546701936190281051610632972559879971672774001623074),(213,100062068129825),(215,1026942225236975816),(216,517964540790104138),(219,1067478468093370536),(222,544750745893543643508466991252),(224,16108069005),(225,95),(229,113811266068650),(235,1040432681274720431),(243,132506923425967),(246,594281947880267333963476230187),(250,1080993118353457324),(252,2271877479334687806636249575604240),(258,72845455256526777952116878),(261,131953275027600),(266,409860555399315487),(268,133606769811486),(276,6863017558368784269427),(280,1013428126947156118),(281,914292853273387022),(282,129208053096635),(289,1117026313418776754),(293,73751338014049648795418772),(299,13960339627),(314,132505581248713),(319,1121523315976298665),(326,8670983144970466771151),(330,32989308665898),(331,32989308665882),(332,4095447432779910086682),(333,32438948806682),(336,1040450275608510671),(347,68723436617760),(357,74962330121229603585056975),(362,32438411829274),(363,133606502392039),(365,562999985160208415),(366,544997681010171936),(369,8928737595365364793376),(372,277331515939561726010775109666),(383,14499591248083033849922),(392,436896997912944662),(393,1085496716705767594),(395,563012079787958289),(415,53198934889711963091353740),(417,55616786528941771532173456),(422,103915862720668),(423,98414009008210),(424,1486246157188956235),(440,20771540470983943131799324541116284994),(441,102814739865633),(451,463918595744325646),(457,1094498968896454834),(461,563016477834666016),(482,91817341542450),(492,8929264587446643253417),(495,614091710584585831724839837896),(497,1085492868750647441),(502,1080987069898670224),(503,1008923428546789520),(507,14351864157160289329175),(508,1085496717980950733),(517,562982392370028573),(518,4612122917624390877215),(519,168799994745461830155495944966730982686754),(520,10884029392041627942946),(521,9150620989089882316894),(522,517946946456313882),(523,136351656902713),(535,73752592536779443454320793),(537,8929291605748087439565),(543,68917073739274662092333259),(550,8412710711340798935190),(553,122408203798455938494070850),(558,1117015867252736089),(564,72543814313632103021019278),(574,481935193277063238),(577,9150593986187843231944),(578,1094498417932353582),(613,123160135155868),(614,68613513974664914764382374),(617,8965680623108684734495),(618,436897548205604886),(619,544988886527975456),(620,563012079788089376),(621,1117026313418735794),(622,481935743771074586),(624,436899197137412125),(629,129206509232294),(643,194620672491619),(644,194621209362531),(645,1080993118353318063),(647,15705358563),(648,16242229475),(649,16242262243),(659,101713214660640),(663,132506923425937),(674,4612203964823819771933),(675,69822771741057691754823728),(676,58830180802607),(678,33248374904214966652682271),(679,13282160193960348811304),(680,297137347494716228791800496162),(685,968374535332282392),(686,1117020816129196200),(687,1117024664621220008),(689,8523413686078637793330),(691,309521583996848027252340236336),(692,1099011914909311159),(693,495454789460271181),(695,67128468243458542767206983551720685602),(696,4058765635257266298927),(697,68727262158877),(698,2515308503280075497729613917339700),(709,2535581007851665260734022372622370),(710,6899883993028306501675),(711,851243555451494426),(714,1058458625931321514),(715,8892375592454766067885),(716,8855504637145870639246),(717,131957302050988),(718,130307833176236),(719,131957301805228),(730,103915862761628),(733,34155733495850321484120096),(734,1099011915513651410),(736,8670996659618042208458),(738,508963937866612783),(742,133606435250206),(745,132506923163803),(746,15089945614031377539106),(757,824256049930616982),(767,8966135556498762973388),(768,114363102478481),(771,13724918087124272185396),(772,698109625463693394),(773,1035941176476033082),(777,8486466153638326837385),(778,1089991520709853371),(780,65288783368158364753363089),(781,129206173704365),(782,128658297176175),(788,1085468127255675049),(791,75264598406563314047271062),(792,131957033476281),(794,102816283074603),(795,4243016880121228550169),(808,1751936541212688390),(809,544999333096251417),(810,2312442300355490579888528234397714),(811,1823994135250616326),(812,14315123789751604543522),(813,15089887040847405711394),(815,4464621029225822289967),(816,14647165183078376472610),(817,119687788712478638835613742),(818,963869287847886934),(819,3187043),(820,113811198918822),(821,103916131229862),(822,8929061902373466005673),(823,134706416558269),(824,43433863757841),(825,15368724513),(826,113813011087505),(827,14315123807345938333762),(828,1117012562409168989),(829,129204495949967),(830,15089999657227509891106),(831,508966138030972975),(832,114363102486726),(833,1040449725382910150),(834,14942313105852063088706),(835,15052993570294320398402),(836,1089956879851757596),(837,8412701700842472407194),(838,127008023118031),(841,131957100691567),(842,3187027),(843,544969643799273504),(844,136355885326525),(845,1089999766509469807),(846,414381198463688735),(847,1116992773615460380),(849,120960977551517),(852,1094504467595583690),(854,133056746512539),(855,436897547668414481),(856,297140974714950986839901093940),(858,396364600662482975),(859,1058466322915647630),(860,544965794635972625),(864,8966104026902922125513),(881,1080943078694838302),(886,103366643802269),(912,128658296397854),(928,120960977576123),(933,8412557571358597644445),(935,20771641885506027784754795814628851746),(943,51682885525526),(945,1117024664621359281),(946,901214),(948,133055538471123),(949,2535600817311215543840439949131810),(950,1049400842966925360),(951,103916332564659),(952,113811198918825),(953,614091710584585833374241325254),(956,9150688574425945243852),(1005,8043744286519219970071),(1006,8117414163180929892500),(1014,1008923972597653593),(1059,1094495120471548102),(1060,8264925050529462878257),(1061,68917073739273562312286415),(1062,508960089509019718),(1063,131956832059503),(1064,125359158403281),(1065,113813011112078),(1066,133605831188693),(1067,131956831797359),(1068,544961395582771217),(1069,4888625281333112410565649596883089),(1070,1058459725644292241),(1072,102816283074587),(1073,66528238960695),(1074,1094503917638443206),(1075,129758144315535),(1076,1026940026482163865),(1077,544999334170386520),(1078,12215238719),(1079,8043600124601765904416),(1080,436897547735531551),(1081,53332220182559),(1082,1080943081916342302),(1083,66524144877606),(1084,563013731606028348),(1085,1058466873409683663),(1086,120960977600719),(1087,4612231017209721741367),(1088,8523422700980246069390),(1089,8412692695292820635790),(1090,128108541165735),(1091,1026937277300465809),(1092,584376615431939793531317059724),(1093,1026937277166215368),(1095,1035945575932575886),(1096,1058448728514674830),(1097,508940846511808544),(1098,8855419025868775497821),(1099,1080949679992578107),(1100,128101225758808),(1101,12483739711),(1103,8412701699742960402574),(1104,120960977592518),(1105,1094498968359354550),(1106,70730646769417284110114830),(1107,15033565217),(1108,12483674175),(1109,36574175502948083540893744),(1110,1013423728900579470),(1112,837738253926137886),(1113,4169459590705384341542),(1114,118211527385238),(1115,4464621033075656671270),(1116,9150666051479267631279),(1117,126458200187035),(1118,74962366951643164079177883),(1119,102266998014131),(1120,562984042241654816),(1121,563003283695140895),(1122,1044962122311065775),(1123,32988570320927),(1124,32989308649504),(1125,436899746758787103),(1127,86322065391674),(1128,1089991520709894331),(1129,8412728729038447321295),(1130,1040449725382910154),(1131,1026944424327389391),(1134,927827293534535741),(1135,72544182730539139542409248),(1136,133604488110110),(1137,8707899141767287398447),(1138,1040432131183337622),(1139,9150593984536427307062),(1140,1117015865104793657),(1141,98967590600828),(1142,131955220668446),(1144,96218677297307),(1145,102816284008621),(1146,120960977592474),(1147,1491007),(1148,1035927981598662798),(1149,133606032556210),(1150,16309330098),(1152,103366643826843),(1153,12617998514),(1154,8670811988390934077609),(1155,1062978718233223343),(1156,1094504467595583658),(1157,4243174525901812195354),(1158,14832607381),(1159,9150666051479267909830),(1160,100067437764751),(1161,13960339654),(1164,120960977617103),(1165,131957099716638),(1166,1040432130981970062),(1167,1040443126635159694),(1168,7896143326083057901743),(1169,126457662529566),(1170,128656685785118),(1171,10469482555),(1172,1035930179346415677),(1173,66196141802114401211973664),(1174,1425471),(1178,30789547065375),(1179,1080983764786307162),(1180,517972787932479526),(1182,8634085096041432768608),(1184,65289927187904618030137497),(1185,1094498968963571893),(1186,16309330130),(1187,113812004274351),(1188,4058499894839288782862),(1189,131957099716711),(1190,131957100232815),(1191,102266997989527),(1192,62569216715274728079884319),(1193,1053965465556877359),(1194,1053965469784858720),(1195,123159933321309),(1196,129206173802669),(1197,131957301846188),(1198,1080987070167130256),(1199,563016481593032760),(1200,562984042040131613),(1201,8670960626971927077021),(1202,131955220668523),(1203,792727553399988360),(1205,136351858475181),(1207,563016481593065532),(1208,1094495120404332701),(1209,1058472919918108847),(1211,130307833028780),(1212,8966135553749580988598),(1213,102816753819802),(1214,563009333223710749),(1216,136347294523422),(1217,1117021357562339383),(1218,4612231017210325721117),(1219,563012083009683516),(1221,1008927826727501980),(1222,97310940299296),(1223,136349642858551),(1225,102816284008602),(1226,1085492868750647503),(1227,1080977169931051089),(1228,1089973926376104090),(1229,563012079787966481),(1230,1062978719844098255),(1231,601692660903777071975251804186),(1232,15772434587),(1233,1040432681274695830),(1234,1058466322848465038),(1235,15772434575),(1236,66524144861216),(1238,1035941170301616175),(1239,1058448728581857422),(1240,517946396499173414),(1241,8265118744350733107257),(1242,517967838720778295),(1243,1067415241476407344),(1244,463901001410535438),(1245,252231819058208793),(1246,544965794837291033),(1247,126457662529583),(1248,968388282986971311),(1249,1040455772025569454),(1250,1103498469489172659),(1251,96218677321870),(1252,32438814482449),(1253,103908009967648),(1254,927808051544481870),(1255,1058466323049865370),(1256,131953073455153),(1257,131951059410991),(1258,833234654701289501),(1260,972895730905194646),(1261,1013428127551529110),(1262,1094495120404332698),(1263,563012083009585200),(1265,1040449725315760270),(1266,13960339611),(1267,8412728729038447386839),(1268,1058469622188753101),(1271,968388282987135177),(1272,111612242813070),(1273,1080963428250878096),(1274,1026944424662982860),(1275,563016481593114706),(1276,119857236893723),(1277,1121523314097201318),(1278,120410617782426),(1279,113813011087515),(1280,1026944424931451080),(1281,4280162589091381600311),(1282,14765744338),(1283,133605428519127),(1285,8486475169637500305608),(1286,544997684567400496),(1288,563012083009781840),(1290,1085491219147604166),(1291,126456253759655),(1292,1035928531555958934),(1293,4612230988069307916313),(1294,601675433157490283339464499238),(1295,1094477526070509718),(1296,58830382293023),(1297,1094477526070542490),(1298,134698563764284),(1300,62128917176382),(1301,8855495625552529318092),(1302,544969643799085081),(1303,119311374598343),(1304,113812742299790),(1305,133605831123122),(1306,1094498968963555482),(1307,32438747373585),(1308,1058466322915647686),(1309,1053955574717079606),(1311,8154384215269987958920),(1312,1080957378722119729),(1314,1094498968359362743),(1315,133056142303399),(1316,60479649833022),(1317,127007620407462),(1318,508940846780244000),(1319,3948026620722459328591),(1320,73752592532275843088703636),(1322,563012083009732682),(1323,2454431560583041301546289728946210),(1324,1026944424662892697),(1325,3948017612972643049501),(1326,1085485721589465289),(1328,8966198612941531087050),(1329,134702725243050),(1330,56523849531263103133171773),(1331,8265082711149895884847),(1332,1080990369439408224),(1333,1040449725517127830),(1334,563003285842771994),(1336,1013423729169260689),(1337,51682348613679),(1338,33249039131134402605867025),(1339,102815746965565),(1340,1103503417291497651),(1341,132502896590993),(1342,7453250304037310570638),(1343,1094503914618151066),(1344,1085494518957400233),(1345,4612194978517701885969),(1346,563016478035976224),(1347,124807925784691),(1348,30239791251481),(1349,126455716888743),(1350,8892398125847945208020),(1354,129207382007965),(1356,33549979142802918573727766),(1357,14462751814677760114728),(1358,68723436552224),(1359,391843957598208031),(1362,837769594638147638),(1363,4169401061505434845263),(1365,1085463728604979342),(1366,1026942225639629000),(1367,129758144315567),(1370,60479246942239),(1371,252231819058208790),(1372,436900847076179993),(1374,563000535117373472),(1375,74962440756647601322213550),(1377,120410617757883),(1378,131957301944492),(1379,53330340937759),(1381,8966135536155247419546),(1382,1121529913046163637),(1383,563003285842886688),(1384,8486479672687237652682),(1385,69521536631065378811396296),(1386,32989040074777),(1387,436899197539835933),(1388,614084153543460798323030212640),(1391,3468402267056396263455),(1393,788225053955334286),(1394,129207784571087),(1395,842269349196734606),(1396,1121523315976364201),(1397,1121529913046130869),(1398,8560329705974331457736),(1399,1085463728873414798),(1400,65892065542198983366279192),(1401,1094503917571219669),(1402,1080992019110232231),(1403,1117026313418997970),(1404,4243161012903638130719),(1405,1062978718636040394),(1406,1067478470241165512),(1407,8892357563210970554536),(1408,4612194984015730270287),(1409,58830180966462),(1410,15839617250),(1411,103366643802266),(1412,118207567044691),(1413,544757696257672149703024877708),(1414,134702725243058),(1417,65893172346856601891029021),(1419,133603280773303),(1420,4611965274043032272913),(1421,544983387359035423),(1422,1040428282691272873),(1423,1085492866602901649),(1424,129207784521915),(1425,73451135912689123112706255),(1426,124802355322962),(1427,1053910488633172043),(1428,544983389170819097),(1429,1080993118353596618),(1430,53330273763357),(1431,68727262117917),(1433,950311204596441162),(1434,2271889873848535090615370251567138),(1435,896279553872953431),(1436,1026942225773822109),(1437,8929075414271926919334),(1438,4464621033075992297545),(1439,8929206035155875692742),(1440,129207784669403),(1441,124802355322930),(1442,1035941169831927838),(1443,120410416423054),(1444,9187573052624927908041),(1445,8966203116541158547657),(1446,972895730301067417),(1447,74962366992199753001500882),(1448,8265069165717538734161),(1449,127008761258150),(1450,69823878770938177635631308),(1451,2914864813214439653390),(1452,136355885252797),(1453,1089973926376063130),(1454,1040455772025569327),(1455,111613048217754),(1456,103366643761309),(1457,129205234262173),(1458,127558852821063),(1459,563016481458577449),(1460,131955220668463),(1461,950371128114380891),(1462,4612231004565807792185),(1463,8929264583050610270409),(1464,1094477526137757862),(1465,534854176828936409132123234440),(1466,8855220860884745650208),(1467,4612122919273658318877),(1468,262473513392659557448776220706),(1469,508960090381475872),(1470,8560329705972183711912),(1471,1089973376687325334),(1472,64987511112390551941013536),(1473,1085496717980852429),(1474,1121521666105204940),(1476,65288746528717261354746001),(1477,14315123789751940145186),(1478,1040455773166624934),(1479,1094478076094898330),(1480,1121529911972421813),(1481,9003105606939157643476),(1482,73450729886136926427529384),(1484,1116992772810154000),(1485,1026941125121343645),(1486,1044962122311327951),(1487,517963990832963654),(1488,1058466323519676623),(1489,32040223946947669793529928),(1490,1121530463204868153),(1494,436899197002973213),(1496,1094503916765667511),(1497,129206576603278),(1498,129206576603281),(1501,1058460275534569670),(1502,129758144454826),(1503,517963990832963606),(1504,118211460325577),(1505,36574175502956330415161377),(1506,1058448728716075162),(1507,1094503917571096746),(1508,8302030241399103266870),(1509,72544035606959707816312879),(1510,508940846780121105),(1511,132505044336785),(1512,1026944424931295389),(1513,114363102478511),(1514,1026924631440031901),(1515,1053892345885868062),(1517,279256165467283485),(1518,102816485294234),(1519,819754099772031030),(1520,1013409979166220342),(1521,129206576603334),(1522,1022385843010953298),(1523,8523422699330979070151),(1525,96218677100583),(1526,1058449279075868826),(1527,562982392168710161),(1529,113813011087535),(1530,119861331804371),(1531,121509928083611),(1533,1035927981598785678),(1534,6161707950666083065870),(1535,8412701705241055846598),(1536,563003285842821152),(1537,1067482319471370445),(1538,896276805899272230),(1539,8523422700980582056135),(1540,8523413693780991590574),(1541,62129386938385),(1543,1085496716839960746),(1544,8855274904080005603375),(1545,129204025663563),(1547,508936997617008665),(1548,981863890114289680),(1549,125908511481958),(1551,128107534688406),(1553,616567892894588971334980010152),(1555,4612194985665601552426),(1556,8855495625550381531290),(1557,128107668250740),(1558,1040450275608436886),(1559,118210788769881),(1562,114363102445713),(1563,133055739773139),(1564,8486511180284925698087),(1565,279256165400182801),(1566,981851247072927834),(1567,70428415436174596618125454),(1569,126458401571015),(1571,133606165790750),(1572,129207784546474),(1573,79170139185167),(1574,113259361722383),(1575,508963937799503889),(1576,508937547372822559),(1577,396364601467789343),(1578,1008892086827352125),(1579,1085496717980573866),(1580,1121530461661241528),(1581,1089970077414260850),(1582,96768768688283),(1583,846779546095444138),(1584,127001244287006),(1586,4612231017211802509372),(1588,4612194984015260254237),(1589,98967590600734),(1590,8375664084311025746090),(1592,8486322025807343861928),(1593,522480785270988887),(1594,3579091739247462580241),(1595,1040455773099507878),(1596,1121521114201645228),(1597,1094503917571063974),(1598,1094503917638443174),(1600,101716571013289),(1601,121510666354899),(1602,842269349196808334),(1603,119853277749278),(1604,119857237205085),(1605,8154384211972057055372),(1606,8265123232005697019962),(1607,131951865233469),(1608,8855419025868774957083),(1609,1089984367642452046),(1610,73148645725928042867335277),(1612,7600878270131204579382),(1613,1094495120404119727),(1614,133605361377451),(1615,833262699832221838),(1616,8633639238577267539998),(1617,5301985311),(1618,1058470170803527855),(1619,119858981978175),(1620,121510666248348),(1621,4611965267444955848721),(1622,72543592520302671315025980),(1623,1053911039865626654),(1624,972895731106365592),(1625,3948040130970779901981),(1626,102816149790865),(1627,102816082632849),(1628,1026944424327389329),(1629,1085466478122491934),(1630,8633778838071021125660),(1632,1053942929326727198),(1633,1085496717980590253),(1634,58829979639870),(1635,1053962164874272830),(1637,517967839324987442),(1638,990912328639144093),(1639,599232500292505206097327014088),(1640,1116992767172804638),(1641,1085496716705767622),(1642,1094503917571219657),(1643,8523233530552564129959),(1644,6863017556719449718934),(1645,1080981022584717456),(1646,1080990369574109295),(1647,37782400260703023943385119),(1648,11812593830),(1649,614090803558139179633424580776),(1650,9150679559526484951190),(1651,16174022686),(1652,129208119345182),(1653,128104850071694),(1654,132505044115611),(1655,109412682432649),(1656,68915671624569631903293594),(1657,74962366987671961165291689),(1658,1058460825156141226),(1659,62679277158430),(1660,65288783476248604570755208),(1661,436899197002965021),(1662,119861331779735),(1663,7382769695),(1664,563003286044213277),(1667,495422350444281870),(1668,7382745147),(1669,62126165450784),(1670,436899747497443360),(1671,9187568539678377894089),(1672,544988885387018265),(1673,544997684231815238),(1674,73450914556265487358607560),(1675,8670996655768945770638),(1676,128106460790951),(1677,927840490828922958),(1678,4169243410226689130510),(1679,4612231017210392829981),(1680,129204428857489),(1681,1925349),(1683,11812593819),(1685,62871780211568413543907354),(1686,9150666051479267508390),(1687,32989308600346),(1689,1080993118353195178),(1690,1116991675178483832),(1691,1058472370632253582),(1692,8634098664021563957402),(1694,968375087236792473),(1695,9150679559526753444023),(1696,1035927981665935533),(1697,8412728729038313152669),(1698,4612194985665601798192),(1700,9150675030637351862389),(1701,124806650757288),(1702,8412557571359201657000),(1703,134706416476340),(1704,1090003059340124272),(1705,8121000024),(1706,9150404784419448447030),(1707,111613048217770),(1708,1058449279075877039),(1709,4868365158278864008908126553432206),(1710,1099011914909573335),(1711,990912328102273181),(1712,128658296397871),(1713,102266259095598),(1714,563012083009683485),(1715,129207314825403),(1717,8855495622802609111210),(1718,1094478076094898346),(1719,981870484633411611),(1720,508965587134054430),(1721,103366643761295),(1722,481917598943272974),(1723,9150130059342674067486),(1724,486447588594638895),(1726,3948017612972643278879),(1727,391843957598109727),(1728,963853886832238615),(1729,517946396499173398),(1731,3947868970543292342289),(1732,1008905284121591904),(1733,1035926881885814886),(1734,123315045737123898500644930),(1735,8966144560948835467414),(1736,1094495120404390089),(1737,4058639521273291726862),(1738,8043483056850581823504),(1739,103366643785882),(1740,1094498966815842487),(1741,97310805852191),(1742,122408351372412926619615298),(1743,117654052954134),(1744,1022380894805778519),(1745,355810761995763743),(1747,63),(1748,4612208498114019426353),(1749,128656685785135),(1750,1080965627274182828),(1751,594274089419844137426158207116),(1752,126454038577185),(1753,1099011913835569335),(1754,74962256293718160435437736),(1756,6936696433977169379421),(1757,4612231007314721300512),(1758,56523849801488973494083598),(1759,2535548817784198423396314847182882),(1760,9150679564477508575415),(1761,1103507265045233832),(1762,136349911810109),(1763,1058470169864003759),(1764,1094506666081501295),(1765,129207784661167),(1766,66498483964537087903039633),(1767,584374197137547170308611612812),(1768,66498779112442267255906444),(1769,66196547657538609962229900),(1771,3800385093794521276447),(1772,1094492919233421465),(1773,127005875372207),(1774,7674566196924947480712),(1775,1044962122311082153),(1776,7382745135),(1777,85771571437601),(1778,851283145185796126),(1779,8855491110951476633678),(1780,62266653421680964301078556),(1781,1117005969499996217),(1782,9150404814659709632569),(1783,65289853400915678606860424),(1784,927827291655487521),(1785,4243192539750297198647),(1786,62871558931740610635374734),(1787,126455515504777),(1788,1053962166686457949),(1789,1026919682966642856),(1790,544988887064821782),(1791,74962256293718160368320680),(1792,927843781712404495),(1795,1080947480969617441),(1796,10201341985),(1797,1080962878159519856),(1798,9150512885652569923662),(1800,981886981669904411),(1801,810742502202146832),(1802,1094503917571096749),(1803,1116976278793887833),(1805,1008927827197329617),(1806,8855491110949261787196),(1807,56826155070416369027842188),(1808,8966153572544257908890),(1810,73451099037210425460940954),(1811,43525941701110665952231454),(1812,8855495615104014434446),(1813,990912328639266973),(1814,1116994972639232050),(1815,8855139796093801996316),(1816,129206509420689),(1817,1040450275608486038),(1818,119310837670039),(1819,806213056735731741),(1821,1040455771018895529),(1822,810742502202245148),(1823,9150593984536695742522),(1824,1080990368231309374),(1826,1089999768120082543),(1827,128658296504431),(1828,1035951073422860384),(1829,126457662636143),(1830,1058472370632253615),(1831,1053968769125048378),(1832,1053968767111782428),(1834,8486484127351483146333),(1835,460557220555862567430465732640),(1836,72543592520305420429623328),(1837,1094495670428688586),(1839,1117026313419071698),(1843,74961665921321318558793817),(1844,9150666047630171045977),(1847,8412557569709665771688),(1849,1117024664419237999),(1850,563013731606028347),(1852,9150679561725776683162),(1853,131957167612079),(1854,9150679561725776683165),(1856,1058472370632253585),(1857,7674638256169058181262),(1859,16644964449),(1860,100615582834774),(1861,102814739316764),(1863,11745411121),(1864,96218677207089),(1865,56825306493165181198278796),(1866,113256207859745),(1867,126450683093025),(1868,62871558931738411075223692),(1869,66497856869826268782346380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83636b81170df1 0x211a148c41705e5 0x302c3d442c9980e 0x1eba16cc6c50f32) (w 0x1c1c3d387a91aca 0xe860cc8bfa8683 0x261a1dfc64d1035 0xd9472d4435856a)) (q (w 0x137e0cf8580897b 0x2dc05e824100fd 0x138e0e1864680ff 0x13743ff44e59b56) (w 0xd9a276c8390fb2 0x169441944f586f6 0x26a43d6450592ca 0x14b665687f68a53))) (q (q (w 0x14b22bfc18516ad 0x13b60e184ed091a 0x17463bd89b90f49 0x1ffa31cc41705dd) (w 0x1cfc41c87d91afa 0x41c07e86bc8c83 0x1e2404186f28c8b 0x1cb45eb87288d1f)) (q (w 0x1b2e0e18ade8d57 0x70c52746f387e6 0xfbe1f78e1a8eef 0x1cdc3c68dd71051) (w 0x1e6e13888c28f03 0x201a3e7ce950f91 0xad470e47e38216 0x202421a88069053)))) (q (q (q (w 0x217e0e184f0886b 0x1cda446c10b0e59 0x26a442247e38fc6 0x1c3244eca9d0f2a) (w 0x1b7a457c72d01fa 0x70c68448cd8206 0x236e0e184ee91b3 0x133a477c10b16f5)) (q (w 0xb5c286838310aa 0xc0418184c891ff 0x245e0e18c74922b 0x201a497c4d30f91) (w 0x238449785ab09a6 0x13bc5b68ac6925f 0x22343f749318386 0x14341c185fe9267))) (q (q (w 0x1bcc50545ff85ae 0x1f1c2d787f48de7 0x24fe59984489277 0x238449785ff0de5) (w 0x193448a84a111b2 0x1ff415a89308de7 0x23863f7872d111a 0x193425086490de6)) (q (w 0x25a62818e5e8de7 0x2362320c4a10c81 0x19042ff88310b5e 0x190637987d90c9a) (w 0x1f42379c94516a9 0x23644a2c9650a0a 0x245c36a49658c82 0x2bdc5b58b2a92db))))) (q (q (q (q (w 0x1284427850d10aa 0x2dac53049758386 0x23624bfc1c3169e 0x25d64b2864112ea) (w 0x26260a0851d09b5 0x9ce139814704a5 0x70c3e385a51a11 0x25d632089750ff2)) (q (w 0x23fc2ff852117a1 0x25d44b282d71692 0x70c32082cf1c82 0x1906657873885af) (w 0x209c662897f1071 0x25962d288d8904f 0x23324bac777102d 0x13dc16b48cd81fa))) (q (q (w 0x17fc49788d892ff 0x25fc25088e112fe 0x236c4c38e0691c3 0x24bc5538832925f) (w 0x192441482b5086a 0x12842ff88e108f6 0x70c4bf82d7089e 0x1fbc44684ee886b)) (q (w 0x392426989229053 0x113c250882911b2 0x70c21a897f05ae 0x1f2455c86ea886b) (w 0x382427748298386 0x24be662883891c3 0x13bc4c8c10b0e7d 0xb5c407844f0942)))) (q (q (q (w 0xb5e0e1897f086a 0x1b2221ac1c30919 0x2df24bfc729020e 0x26ae28e813b0a3e) (w 0x45438780fd0e5d 0x1f242d5880693af 0x27ae18e89c293c3 0x331440b49ed8a1a)) (q (w 0x88455f4a098f9a 0x19342654a0f8ad2 0x2f2416e8dc49427 0x286c37c4a27991e) (w 0x286e526883d0e2e 0x28f641c8a5b0e7d 0x286e50d87d90e3a 0x2334370810f0e01))) (q (q (w 0x31465e8708821f 0x70c47b86ab091a 0x237646e87d8919b 0x309a51ec2c11479) (w 0x28f438e87150696 0x13c62f818311ba 0x289c64782ad03c2 0x128447b86390522)) (q (w 0xb32148c1c3128a 0x55c31cc8f30cd6 0x24b450d4a279206 0x240c1568a27090a) (w 0x133c65482910442 0x128416b8a130682 0x22f473c4a1b8996 0x286c28782910442)))))) (q (q (q (q (q (w 0xb5c5098341099e 0xa4608784cb0942 0x191a45ec4fb0995 0x286e47b81c3128a) (w 0x99c225853719c9 0x11d450d82210126 0x34fc4a04a278996 0x143c50583f3119a)) (q (w 0x11d465488bd144e 0x284c16b83410522 0x1ce2148c4a10996 0x2c043d443419aca) (w 0x22f63cc87a70f5e 0x140c45e8db31435 0xa4420f842910aa 0x191a148c2d71426))) (q (q (w 0x70c3b2489b9136 0x233620f8ad28ecb 0x193450dc84f0ec9 0x132c14888ff144f) (w 0x31344e981cc8523 0x290e07e871c947b 0x1cb2527c2d31499 0x284c2964a5381fa)) (q (w 0x1ffc38682c10942 0x294c5274a138522 0xe0c1bd8907090a 0x193446687f9099e) (w 0x1c341608a1311fe 0xb5c14887ff0f3a 0x1e3a148c4cb1952 0xa42242c6f904de)))) (q (q (q (w 0x191a148c4cb0c96 0x39ba265c04f1b56 0x70c53a44cf843e 0x23361018dda8c8f) (w 0x19343cf8a210e49 0x42c39248ff8f4e 0xb5c47f87989427 0x288648b86be91ff)) (q (w 0x2b62529c8f709c5 0x133c1534a5b8386 0xb146f444cf8552 0x3642aa80cf099e) (w 0x346c10085dc81b3 0x1bb416182c50b3a 0xa4432683ef01b2 0x16ac4b640d99412))) (q (q (w 0x23dc52989e101b2 0x36632688ff0942 0x2dc4049818b1a7d 0x62e110815704ce) (w 0x36632488ff01b2 0x36221f7c15319c1 0x23ac69a8de51262 0xb0c15684a107de)) (q (w 0x80c32486ed058a 0xa4447f864d01b2 0x50c3398d8881b3 0x1bb416182c507de) (w 0x23fc06c88a70406 0x1fda06cc2910c9a 0x369c0e187c71606 0x24b426540d981b2))))) (q (q (q (q (w 0x24d206cc0d90386 0x70c49f43ef83c2 0x19ce0e18de08997 0x23fe3b387f70b56) (w 0x122a49fca130f3d 0x33f4317448b8386 0x187630e87648c5f 0x350c37940d981b2)) (q (w 0x2c024b6c4c5098e 0x1ea43bb83f312d2 0x12843cc87a70f5e 0x70c5328e1c92d3) (w 0x1234430874e9427 0x1d4c40a88371066 0x284c41387770f76 0x14742f88bd1064e))) (q (q (w 0xfcc26384c50942 0x8442b1448d8386 0x1f5c3bf8a1317a2 0x1bb22b1c4a10f9a) (w 0x2f445a9815317aa 0x12342b18975102b 0x13dc47b86f307e6 0x131c26284a10316)) (q (w 0x1236436848c8de7 0x36b40bd89671479 0xaac0a1818319e6 0xb0c16280e3009e) (w 0x123458b892d019e 0x251428e896d0be2 0x2f42246c1c30de6 0x25d424686f313d6)))) (q (q (q (w 0x2bdc1f984a10ac6 0x2c5a2b1c4c5091a 0x12342b185690d32 0xa4406c89690c9e) (w 0x17544ef448d85ae 0xaec52a85090d42 0x1e7c1a58987076a 0x1e9c3d087af0f52)) (q (w 0x158e29287450f32 0x1bb4379c2ad1c39 0x12842ef864b0ac6 0x201c5808808904f) (w 0x32dc36b4861901e 0x25a65bd87390c8e 0x237e4b4834b11bd 0x25a6145800b017d))) (q (q (w 0x218446f88a71c12 0x39416280e31a96 0x192c2508b910dda 0x3844c948df8a06) (w 0x27ae2f886ed12eb 0x27ac4a288df104d 0x12842ef864b0ac6 0x7fc4cb8b80904f)) (q (w 0x218458e80951c12 0x1bb4162829d0286 0x11ec31585f71052 0x14742818827089e) (w 0x192c2b189eb1722 0x2dc2413c4a10bbe 0x209c6d981570c5a 0x177c325856313d6))))))) (q (q (q (q (q (q (w 0x379c2b648278942 0x20a64a287d90fa2 0x50a46fc15313f5 0xc2437682c504fe) (w 0x209c42a8acd0992 0xb5c2ef84a10ac6 0xa44246864b01b2 0xaa40c188288ac7)) (q (w 0x18cc1458cb0904f 0x2e446a589030bda 0x14c458b8b610326 0xa4428188bd088e) (w 0x27ae24682d701b2 0x1dfc3758119182d 0x21824fdc7c90fa6 0x33c70f80f709de))) (q (q (w 0x27ec0e1844f0a06 0x128458b886d009e 0xe1423d8b910c96 0x27ac0e1851d170a) (w 0x12342b18503117a 0x13be16b80d90522 0xa9c0e184a10c11 0x22f427783f30be2)) (q (w 0xa9e16b80d90a06 0x36bc4e98c4d1a0d 0xaac1bf8183003e 0x32c420f85f10992) (w 0x13c16b88bd128a 0x13be0e1850310da 0x2c4e98c4d1b79 0xa2c31980bf0bda)))) (q (q (q (w 0x2514436804f09de 0x140c16b88bd0ab2 0x55412f428b8386 0xa2c277c22118f2) (w 0xa2e16b8503117a 0x27ec43081c311c1 0x384145844f08f6 0x13c07180e501ce)) (q (w 0xb0c6a584ef10da 0x140c45e82a7058a 0xb5c06c82910c96 0x70c2b1848d0942) (w 0x358c0f5818081cf 0x1e9c3d787a90f3e 0x19f20c0c1c30f32 0x64c350814302c2))) (q (q (w 0x33c15488270a12 0x1d243e585250bbe 0x1f6456689870fb2 0x128437987d30fa2) (w 0xfc08e8dae8517 0x2540c1801f0326 0x20240f580cf0552 0x132c0e1886d009e)) (q (w 0x18ca01fc8070696 0x156465885ef1bbe 0x229c6d18a20854f 0x5b40b88a3f13a6) (w 0x50c2ac853b028a 0x33c154801f0326 0x2b34184864b0942 0xa2c1c2837f007e))))) (q (q (q (q (w 0xc24250864b0302 0x2c5c0e1886d009e 0x1b7201fc64b0302 0x36bc36b86d5130e) (w 0x132e0c1801f0ce2 0xa415389690095 0x2b340a184cb0556 0xab40e1886d009e)) (q (w 0x2ba40a142a7858a 0x38c1628acd054e 0xa2c01f80e101ca 0x6041c2837f0612) (w 0x1cba01fc4a10c96 0x40c40489b318a2 0x13c470872f0de2 0x70c23d844f10da))) (q (q (w 0x8843178a448517 0x13240c0803f0516 0x192c2b180e710aa 0xa4416b84a1091a) (w 0x14b201fc0d909ea 0x140c2f8856d0c6a 0x1fdc2c484a1102a 0x1fcc4b687f90ffe)) (q (w 0x39c49684e281cf 0x6066538a2881cf 0x1fbc0c0818b11fd 0x39e3fc879d01ce) (w 0x1bb40c5c2ad0a59 0xa2c33f87668517 0x1624073864b0fde 0x1ffc3ce87f70ff2)))) (q (q (q (w 0xb5c250803f0f8e 0xfe06c89450522 0x12843cc87770f4d 0x2bdc1f986ed01cf) (w 0xa4401f850f10aa 0x1dac419428b85ae 0x18fc31e8753106e 0x50c662832702c2)) (q (w 0x38744978cc717a2 0x1a642b488f71412 0x128415682c3058a 0x379c5e542a78a1e) (w 0x20ca246c7d90fae 0x1234662878103d6 0xa2c4968a0f009e 0x2bdc1f980e7054e))) (q (q (w 0x36401f850f10aa 0x39e0e1829105ae 0x39e07380d90c9d 0x1e0a0c5c4a10315) (w 0x283c02081eb1372 0x62c376872d0ece 0x1fe43ff850f10aa 0x39c3e3879d0fea)) (q (w 0xfc06c829105ae 0x1284477872481cf 0x62e3cf87a90f32 0x192c073428b8c96) (w 0x23dc55a86aa854f 0x2c5a246c0d9128a 0x3872277c22112ea 0xab407182ab0996)))))) (q (q (q (q (q (w 0x2e5458b8137019e 0x13c11084a11b32 0x70c28784ef125a 0x364073828b091a) (w 0xe141bf82d70522 0x143c42a82a70992 0x13bc0c0403f807e 0x1f1c14882a70fde)) (q (w 0xfc3ce80d90ff2 0x19fc3f7418185ae 0x1ffc2c487c70c96 0x1fdc3fc81810ece) (w 0xfe06c80e7007e 0xfc2ff860b1135 0x2ea06cc1c305ae 0x1e7c06c80bb8386))) (q (q (w 0x1eb401f864d0bfe 0x10c5f540d985ae 0x1e942a182d90a56 0x6740a585030a1a) (w 0x1ea42d2803f0f5a 0x36616b879901b2 0x1e644548a731ac5 0x36606c82d70386)) (q (w 0xbbc0f082ad18bd 0x32c400780be81cf 0x352c63684ef0be2 0x3941628c290556) (w 0x13ec37680e10586 0x193469189f5061a 0x66c14884c5098e 0xdec483400f807e)))) (q (q (q (w 0x109450541818706 0x604264828b883e 0xfc00789150bfe 0x27b41ef400f81b2) (w 0x1cd20c0c50d1356 0x3902153c6d3020e 0xfc007864d0302 0x3e007886d0386)) (q (w 0x39f20c0c2711439 0xfc148800f1b82 0x70c4d6400f81b2 0xe0c1bd84de8523) (w 0x245406c828b0992 0x3e01f800f0bfe 0x366184830b0991 0x1e3a16cc64b001d))) (q (q (w 0x62a1c2c82b0292 0xb64007864905ae 0xe0c1bd8581033e 0x17fc48a828b0992) (w 0x245a007c03f05b2 0x7dc49a403f8212 0x1c0408986be8213 0x39e07382f28227)) (q (w 0x1cf20c5cdf10f91 0x1e1216bc80d0216 0x24d439441ab8356 0x44e322811285b3) (w 0xa2e007828b199d 0x20da1efcc930fad 0x20e2212c7d70b56 0x2dba246c7d90b56))))) (q (q (q (q (w 0x13c2265cbd11a86 0x70c24781c3071a 0x10de0e18436871b 0x123a26fc1c309e5) (w 0x70c21d448f8386 0x10f60e1843c8877 0x124221cc1c30871 0x70c1ca44918386)) (q (w 0xe5e0e18396872b 0x21ccc1c30731 0x70c00240018386 0x13be0e18b76800b) (w 0x3402027c1c3009d 0x70c6b144f18386 0x13d60e1854889e7 0x1d7a284c1c3133d))) (q (q (w 0x70c581452d8386 0x158e0e18cde8a93 0x367a2ffc1c31215 0x70c2dd46098386) (w 0x18be0e1892a8b77 0x13a0e1c1c30825 0xd2c1cc441383b6 0x21404387228733)) (q (w 0x21e1f98438810b 0x34ba31ac3150879 0x22140ec46719ade 0x1a861fa843c8cff) (w 0x2352355c3ad1195 0x5144a446f386a6 0x1d7e18783968ea7 0x1d9e38c86ed0f55)))) (q (q (q (w 0x50a3c0c02b01d5 0x202a40ac1fb03fe 0x12fc26548278c96 0x118423286868997) (w 0x119615b87aa88c3 0x293c0f08ddb009d 0x644289486185e2 0x22160fd81d918ee)) (q (w 0x338244dc64d1075 0x1041cb43ef87de 0x112411e8d4e872f 0xeb442f423d84c2) (w 0x22f64ef88349153 0xbca470c1750cd9 0xeb426f48ef8236 0x242e324884091ff))) (q (q (w 0x18ca0b5c16b0aa1 0xf8c031423d847a 0x24ae2d384e28aa3 0x154605080790aa1) (w 0x24aa496c10b0e75 0x214405f492f859e 0x16cc271496981d6 0x25d62d284e292db)) (q (w 0x41c39d499f8faa 0x1146ee49ad8db2 0x3427c80f71367 0x1cec07e871917a2) (w 0x24b4405881f135a 0x202c44d8da7133e 0x9407749eb925a 0xbb415682c10e32)))))))) (q (q (q (q (q (q (q (w 0x8403149ed9086 0x3cc0dc8dae93f7 0x2bc05880571346 0x3f439d49fb93f6) (w 0x140432689fb0e32 0x9c43c8826901ee 0x202c4f5864b1082 0xecc3ea49fb925a)) (q (w 0x171c64a876b06aa 0x1d5c3df886b0b96 0x210c4f6827b0b46 0x150c40f8a59089e) (w 0x192c420864d1076 0x1d5c4fd882c8eaf 0x29641c48da713da 0x207c4f580f70a02))) (q (q (w 0x2964017892d1016 0x207c07b89eb0a02 0x29623abc92d1016 0x24b4405881f005e) (w 0xe2401080668ed7 0x29643ab876b0f7f 0x207c4f580f70a02 0x267a3abc92d1016)) (q (w 0x14f4288476b874e 0x166c699817902da 0x2c40df8c5b00d6 0x3ac0778a2f00ee) (w 0x70400e8045003e 0x369c07e87190ed6 0x29643ab837d0e76 0x20ec07b850108ea)))) (q (q (q (w 0x202c40f89eb0c9a 0x26dc41d4757925a 0x1c640158dd08ed7 0x27b607b873b01fa) (w 0x1ab401185851179 0x210c3b589ed004a 0x1f542d28cb9075a 0x193441d875707aa)) (q (w 0x24b4405881f13d6 0x7040df80f28eaf 0x11c4cf476b8b3e 0x13c0f08d26917b) (w 0x202c326883b03d6 0x267e3ab82e5125a 0x27b607580b100d5 0x140452c89fb806e))) (q (q (w 0x316c02a8c9e9413 0x16c01a80bf047e 0x32e403c80eb01da 0x3f438c8a0909fa) (w 0x7ac027899f0e76 0x20ec3ab81e105ca 0x202c07b881f0c9a 0xd64d689eb125a)) (q (w 0xd437d81030e75 0x15609c855e806b 0x19ca172c0411b25 0x113c47f46fb8b4e) (w 0x24b645483a28eaf 0x35340ec867b03bd 0x142233dc19904ba 0xc3c21e4509895e))))) (q (q (q (q (w 0x14fe0ab853e933f 0x2a7a4d6c5b503b5 0x12bc2ff4a09842e 0x283e1d6847c8bff) (w 0x1b3c4038d870e5d 0x1a8604886a09427 0x279412b80490051 0x9c30a4a1d86c2)) (q (w 0x288601e83948c2b 0x124230ac6150341 0x22942e84a29819a 0x22966b084e28ba3) (w 0x28f63c28ad50de1 0x13a51fc5a9100d 0x40c5444a5390da 0x29960cd80e694bf))) (q (q (w 0x213a455c8ab05e5 0x2b8a537c9450a1a 0x16344144a738322 0x37322c6c7d91bce) (w 0xf740354829898e 0x170c26f43dd806e 0x8222e1c62705e6 0x217a104c139027a)) (q (w 0x1d7c29e4a758786 0x2a262d389488ebf 0xe9c1d4835317cd 0x8ac32a4a8f910e) (w 0x2a462d084e28457 0x2cd2549c5a309c5 0x2ce44b14a9782ce 0x2a8648883a892c7)))) (q (q (q (w 0x123a551c5ad09c5 0x138a2b2c63f0aca 0x7b46084aa78b62 0x51415581cf03a2) (w 0x13c1e78a4b1b92 0x2f1c436868b1a72 0x7c022801d1386 0xeac01c83a31356)) (q (w 0x114422a8686839f 0x7b601383aa83a3 0x138a436c2b51a5d 0x16ac1ca49ab8b5e) (w 0x25bc3c943958696 0x2ac615a863e9553 0x2ab2559c4171269 0xcd61d383a9066a))) (q (q (w 0x98255ac69309c5 0x206c6a68e0b047e 0x27541304ab982a2 0xa7c39c8da701fa) (w 0x2ae41628717107e 0x2aee6d38ab493ab 0x275451185110afa 0x55c55c81bf036a)) (q (w 0x138a55ccb0713ab 0x35b40ab851119ba 0x240255fc18d13aa 0x54440d8abf1a9a) (w 0x24066d38ab913aa 0x41c17949d584ca 0x76402181e10dae 0x275439c826903be)))))) (q (q (q (q (q (w 0x24066d389010332 0x83a4eac17519c1 0x2ae667081df0086 0x369c5ed4abf8332) (w 0xab462e81e11583 0xaac06787170e72 0x1ce408388c6958f 0x76402181e10dae)) (q (w 0xab4563825d03be 0x9744784ac79202 0x240456382a50552 0x344d948f18332) (w 0x2964480c50117a2 0x2362563c0771052 0x2b1c0a14ac98b46 0xd846544ac787aa))) (q (q (w 0x92e155824a95a7 0x92c12e89c10131 0x6c4457424b8172 0x27042fb800913d6) (w 0x77c1258281046e 0x10a42158143004e 0x2b4c50081af061a 0xd24250837b066a)) (q (w 0x2b1c1ea804714e2 0xcd61ab8a58835f 0xf5453881af0a02 0x27ae52c8500835f) (w 0x6ba563c2710f59 0x27920d7c3d513ca 0xcd45384ad387aa 0xbce6d382f2866b)))) (q (q (q (w 0x10ac1258ad584d2 0x345e8830d0852 0x95c00d81df00c6 0x14041bd8ad3035e) (w 0xcd40a18a7107aa 0x7fc02381fb03c2 0x92e4a68764835f 0x6be0d783630c9a)) (q (w 0x6be0d783d50c01 0x1ea219ac0fd0e35 0xba21bdc7f9019a 0x6fc2ce437586ea) (w 0x180654f872e8b3b 0xfc2569c2011639 0xfcc2484ad98676 0x2b7622b88da95b7))) (q (q (w 0x1fa256fc1590a79 0x207c04080911102 0xd8c0ce858495c3 0x2c06048843c95c7) (w 0x442581c69b09c5 0x26dc2bd4b0f85be 0x17061af85c0936f 0x2242588c1eb0b91)) (q (w 0x2c560cd81db02da 0x12a595c26f1375 0x127a025c3e3132a 0x286a4c5c49d1316) (w 0x2cc60cc86290092 0x16044e283070b3d 0x15642898e350c66 0x18a4598827f11be))))) (q (q (q (q (w 0x66412c8221026e 0x2afa598c0490042 0x9745838ce10372 0x2afe00e8b310c92) (w 0x86c3148aff03b1 0x2cc642b84e28c53 0x382437881030e5d 0x24f649e88049667)) (q (w 0x1ce439f86410b8d 0x2d261bc8cf4966b 0xbc25aac1990c51 0x2da43b24b61991e) (w 0x2db6527873896d7 0x1f4a5bbcc870e5d 0x19245b54a4d949a 0x1cfc1608b6c9703))) (q (q (w 0x33c3c04b6d8e02 0x2e1e07b89d7114e 0x9740cc8abf03bd 0x369c5c0804e957f) (w 0x27143194b95957e 0x271612c8079014a 0x1f4216846d0c65 0x96410d89c5012e)) (q (w 0x10b65b5804e80fb 0x5e403049c59b4e 0x33c678802b02fe 0x147c07b89d7114e) (w 0x265c5a88808972f 0x3dc03088a6932f 0x19240cf824a974f 0x33c4ab4ba9957e)))) (q (q (q (w 0x6fc1544bab81aa 0x15641d58143003a 0x160459085110a62 0x147c5d4824b06c6) (w 0x2e54324821b0442 0x169c4044ba9957e 0xeb45b684e31196 0xaa45b189e51756)) (q (w 0x3aa5b6c19f1b4e 0x1f41c1820b014e 0xb340a1859f008a 0x2db414f89590052) (w 0x144429e831f012e 0x160459085210382 0x86c110819f06c6 0x2e54324825d04b2))) (q (q (w 0x369c55f804f0c96 0xac1f840a79752 0x214c1d380290066 0x192455f824a8383) (w 0x214431940a7814e 0xd845c3866f01b2 0x2e5c0e08daf00fa 0x964110829d058a)) (q (w 0x33c07b8abf0c92 0x229c0158b95008a 0x1f632580a713ae 0x24c21586150991) (w 0x3a40c9825706fe 0xaa45b180ef1c3e 0x229c067802b00fa 0x2afc05380f713ae))))))) (q (q (q (q (q (q (w 0x2e5410d82210c96 0x278c1b1851280fb 0x4bc36940a7971a 0x7ac6a240d98e6a) (w 0x82e4d08c288383 0x19ca016c02d067d 0x66c2be421b9b56 0x1ebc72b879c84b3)) (q (w 0x7ac2e2429d8f52 0xb361628b16853f 0x5ae2e3832f02d5 0xe4a19fc6490f25) (w 0xa140a143f18442 0x5bc4bd81428857 0x171e567879e8afb 0x247230acb0f09c5))) (q (q (w 0x247445d466f833a 0xde41d4497b8046 0x2a243974abf8756 0x261a424c8091092) (w 0x178443c4a8992ae 0x129c06682970d96 0x21e602383a88d97 0x99229ac53515e9)) (q (w 0x354565407d80fa 0x18ba132c22109b6 0x115c1618df1004e 0x1f5c32687c90f8a) (w 0x3545c78a230c92 0x352c1428cf28c5f 0x288c5c781b50c5e 0x1f2405d80d50a1a)))) (q (q (q (w 0x192413287d70c9a 0x352c166870884cb 0x236a166c28509e2 0x1f5c3e284570f9e) (w 0x9943e384a70f92 0x192432687c90fb2 0x2c5c1568d1084cb 0x1f2413286eb09e3)) (q (w 0x369c32487d70c9a 0x13c66d384f084cb 0x99c1668537185d 0x376469e809309b6) (w 0x99405d84f10dd6 0x8843e487d90fae 0x2862132c6490c9a 0x24c142814311e6))) (q (q (w 0x2ec37e8dd91a7a 0xb3611089891646 0x22a2278c8bb0385 0xdce4f28bab06e6) (w 0x14dc5b8866b0855 0x9c4ca83ab1466 0x288c12b81b5003e 0x11742788b1706e6)) (q (w 0x8844c4844f059a 0x20426a442b8c92 0xc3c29b8009143e 0x26541d589e31466) (w 0x262412b801f004e 0xaaa317c6490442 0x10ac110862f06e6 0x143c0cd83128857))))) (q (q (q (q (w 0x24c43484db1432 0x1bf427882cd1bb2 0x8844c4842b0176 0x279415542cd8c92) (w 0x4bc027431384ae 0xf5c2ed86cf128e 0x1cbc58b82ad0626 0xb36166842b8442)) (q (w 0x2654213841d1b65 0x8844c483131646 0x46447f8312884f 0x1924213845d0442) (w 0x26e21582cd0136 0x26541b98e211465 0x2624215809b0626 0x137a04dc6490442))) (q (q (w 0xdce00482cd88ae 0x369c326809b04c9 0x2424281858c8137 0x2c5c0c981bf09b6) (w 0x17ec110809b027a 0x9945868d1a84cb 0x22ca132c1550442 0x109e3e985a71b4e)) (q (w 0x10ae06a8c690f8d 0x1f6421381830556 0xab43e887d31bd2 0x1f642158708884f) (w 0x109c0c982c50556 0x14343e88b17055a 0x5143e982210ad2 0x369c0ab804f02aa)))) (q (q (q (w 0xb140c58a4c884f 0x183c0a18b17055a 0x13c21382650c96 0x26c6d3815702aa) (w 0x3a44027418b8f9a 0x1ca407e8a4f05e2 0x369c15580cf0e12 0x259c4bf42658442)) (q (w 0x7ac178842781ee 0x6640278df71516 0x1f4c6d382ad04ca 0x884481809b0316) (w 0x109c527804e8317 0x346c0ba817b13aa 0xab411f8265036a 0x1f4c0c58b711206))) (q (q (w 0x5ee04d82211b4e 0x62e3168c790ad1 0x366428789e3012d 0x14ec192426596e2) (w 0xa140498d4b0abe 0xeac429818b04ca 0x6d40cf801f004e 0x62e58b866b16e2)) (q (w 0x311a132c6450e71 0x99432284279ae2 0xf5404989d3064a 0xbbc1d689d7021e) (w 0xeac42981df009e 0xaac0678025003a 0xab45b882690316 0x62e1108313162e)))))) (q (q (q (q (q (w 0x299c527889510bd 0x290469383d5009e 0x8c1d682f103c2 0x109c192442b803a) (w 0x34f413286451482 0xeb44eb810f07aa 0x2c5c15682210856 0x214c06a80cf0046)) (q (w 0x741d5801d004a 0x96c1108313004a 0x111452242658316 0xc4e1d5888f0a1e) (w 0x17d456585230285 0xeac18981550a6e 0x29fc0da801f004e 0x8840c582651446))) (q (q (w 0x352c47d418b962e 0x88451181b50afa 0x285a132c23f02de 0x366429b8d4b11e6) (w 0x994012801d0756 0x99c130816f047e 0x5ec1108b170316 0x1b6204dc09b1b4e)) (q (w 0x1f412f417b979a 0x62e29081b680fb 0x315a0dbc38b0a09 0x16cc1cb4195832a) (w 0x486090882884cb 0x22da133c5b305c9 0xe0c21943138b46 0x6be09181ae872f)))) (q (q (q (w 0x732016c1370059 0xb7c12941cd85c2 0x109e167857e85c3 0x2a5a215c12d16f1) (w 0x744bd44338a2e 0xc609e803089e3 0x2cd2282c11d13f5 0x47442d45179236)) (q (w 0x154608e85508afb 0x42205dc6170175 0x3442be4109820e 0xb4e1698a4c8afb) (w 0x1c8a2bfc0d51325 0x2bf41d3458d84e2 0x2d1421b462f90a6 0x97e3a9825e8c8b))) (q (q (w 0xf6709803d18d5 0x124424580c11b71 0x1f165fe804e8ea7 0x35d219bc3370a69) (w 0x24f4295453583c2 0xde41b3452b9016 0x20a600e802c86cf 0x1a2a295c52b1009)) (q (w 0x17da42dc01d0042 0x3141c64895929e 0x35c00b80f29167 0x6f60de80ec81af) (w 0x22de3928a9d0e7d 0x1ca43e380cd0f31 0x274c62681cc9177 0x17ae0b685ea91f7))))) (q (q (q (q (w 0x1ffa444c3471111 0x3bc4eb493d964e 0x7dc455497b81ee 0x26262c6873c9157) (w 0x20f24c9cac70ef5 0x28824eac78f04e2 0x1f2440486cf16a2 0x1f24403834b0e5e)) (q (w 0x26e439a49fb8fde 0x1ce40fb86be942f 0x1f6245bc8b7143f 0x5740ee4a21894e) (w 0x1c1c16087ae949b 0x740784927924e 0x35c0764a7f802a 0x288651087c681af))) (q (q (w 0x20ba545c20115fd 0x127a54bc7d70b5e 0x2e8a563c49d186e 0x62c2c2436b86d6) (w 0xd845cd418b8af6 0x2bf61e982569597 0x20fc57fc5a31061 0xad410b8842961b)) (q (w 0x1cd214dcd2f0536 0x25c2587c78b0122 0x3264587497186ca 0x2d1421c843718a6) (w 0x67455c4b0f886e 0x137c1d88d8c9573 0x69421543b191b6 0x9f439e4295852a)))) (q (q (q (w 0xcb406d442b8dc2 0x26543408a5c81b7 0x7fc635432d8632 0x2c9e65a868183f6) (w 0x4442714b358586 0x2cd659a810e968b 0x3a2593c139164d 0x66401582a30476)) (q (w 0x3dc65a8681019e 0x1ce211dc10f166a 0x23b45a24b358c9a 0x32d410181af16a3) (w 0x8ee11d873313ae 0x8ec5938de50dd9 0x2db62d88672964f 0x1c0439f84a10681))) (q (q (w 0x311c326873317a2 0x192c4c08b2e8683 0x2f44380873f0942 0xd0439d8b2f8e66) (w 0x2dc654987348683 0x193408887390682 0x4445b887388683 0x1ea42d087a696e3)) (q (w 0x2f412080b696f3 0x31406387068483 0x10f2062cd6f0f3a 0x1b0a063c4910722) (w 0x41c3664391820e 0x1ce407e8716971f 0x1a7c07e8988972b 0x10ec1c78872972f))))))))) (q (q (q (q (q (q (q (q (w 0x217c06d88da871f 0xacc16788c905de 0x21ce4ee800e81b7 0x1b12464c2b50db9) (w 0x232615688c9162e 0x2e6e1fe846f0891 0x29d2300c6010f09 0x115c21c4ba98942)) (q (w 0x2ede0a48d1c975f 0x274a5dccb33159d 0x1ce25e4c3d507a6 0x1c8a5e5c6d7020e) (w 0xd8c5f943918722 0xc325ebc31f179b 0x23fa579caf319aa 0xac5854bd988ae))) (q (q (w 0x2f6e27a804e9617 0x30f25f3c41d016d 0x2fa62f485e507ea 0x1fc440e8c730fbd) (w 0x10da28ac51b0a2a 0x2e3c39647df88ae 0x2e3e0e28b30903b 0x2fae37e81030e79)) (q (w 0x205a5f8c8570ce5 0x158c3fa4bf989ea 0x108c5f34bfd8e6a 0x2abe1b18aae97cf) (w 0xe8257dc36315f5 0xe0c2ee43a18092 0x3f43884c0b86fe 0x61c2164c0d8e66)))) (q (q (q (w 0x2e246d383d50286 0x2504140864d0226 0x275c23a80f70126 0xa2216cc0d021e) (w 0x27941ab802f04ae 0x6c1d3402f808a 0xf5402281af00ce 0x44c08789d701ee)) (q (w 0x16cc3394941981a 0x30564a087089823 0x261a60eca910e29 0x1624558870714ee) (w 0x255c38e86490e2e 0x1c541d3836114ef 0x2ed44f28257008a 0x1c3c32483ad1c5e))) (q (q (w 0x29dc38a4c218c96 0x94013836306c2 0x249c5444a778c96 0x10c6938947113e) (w 0x7ac0fb804f0d7a 0x192c38889df03c2 0x369c38e86490e2e 0x13aa544ca771842)) (q (w 0x1c4c0a58bf30a6e 0x1c5c2d385a3009e 0x1c5453b8da70c92 0x12746444a779512) (w 0x29dc2714a898942 0x192c4eb4a779b4e 0x30962d287649843 0x192438b8a770e12))))) (q (q (q (q (w 0x7840f5841294ef 0x27ce09c89f28827 0x124613c92b009d 0x30be61287091b4e) (w 0x1c4c275853715c5 0x16842d187030e2a 0x138c61287090b4e 0x369c3848c2f0756)) (q (w 0xd8c60e44eb984a 0x30946d3870909d6 0xab458b892689d7 0x1c1c5ed8714983b) (w 0x3545e3891d1b4e 0x2ec0128023003a 0x29dc38d864d0e1e 0x1c525edc4eb0e2e))) (q (q (w 0xd841b287090a92 0x2f6c24e8c2f9b4e 0x193438784a11912 0x1c2a618c4eb0e2e) (w 0x2f6c61789dd15ba 0x13ac38b864d0e1e 0x1c2e6188a770e36 0x55c5e985db19c1)) (q (w 0x16b42d587030e12 0x1c5c326870f0176 0x176e53b871b09d6 0x38f410e8dd90725) (w 0x1c542868e151502 0x344436f84e30bb6 0x1c6c326870f0176 0x13ac38b8c1d14ee)))) (q (q (q (w 0x18e448146df8e16 0x1af231cc15716aa 0x328c0978709179e 0x1c04381c4eb0e2e) (w 0x2f3e6d3804f055a 0x8446a68b431501 0x1a2438c8bcf1206 0x2ec31c8da70dbe)) (q (w 0x29dc38d864d0e1e 0x18e638884eb0e2e 0x138a2c9c5930b01 0x64c2c987150bb6) (w 0x13ac38b8da70c72 0x2474381804e8b27 0x369c544801d0e02 0x1c6c326870f0176))) (q (q (w 0x1c5c2c9892714ee 0x29dc38d896f09d6 0x369c36f87190e3a 0x18f22edc593124e) (w 0x249c2ed80231512 0x1c6c36f86890b26 0x1c74326870f14ee 0x164e6d384eb0e2e)) (q (w 0x29dc38d896f0e39 0x1c342b187008bb7 0x1c1c2ed87190e16 0x8448e804f0e3a) (w 0x1c3c05d8593004e 0x1c5c53b871b0c9a 0x1c6231ccda709d6 0x9431c8a230bb6)))))) (q (q (q (q (q (w 0x249a2edc593004e 0x139231cc2ad0552 0x176c644836106ca 0x8448e804f0c72) (w 0x2ec2c98025004e 0x19343878a770e36 0x13966d384eb0e2e 0x1a7c2c9cda705dd)) (q (w 0x262a2edca7709ca 0x249c3a08bab16be 0x128464485db055a 0x13ac38b864d0e1e) (w 0x13c55187148bb7 0x249c6d38199033e 0x13c2e788e28d13 0x1c2467689e513c6))) (q (q (w 0x2a7c0048765071a 0x7406a8e8b0e1a 0x1a2415480c1004a 0xab449389030422) (w 0x1c146d3864d0e1e 0x1c5c53b84e50d3e 0x1a7c17785db09d6 0x275c6d38a7709ca)) (q (w 0x139627587170c9a 0x14ea275c30f1601 0x5f469645d78bae 0x5fc2af45db8a76) (w 0x16fc31d4345868a 0x187c0d445bf85da 0x18fa0d4c27904f6 0x284439c45b98b72)))) (q (q (q (w 0x266c39c461f8e7e 0x357434c82a88d13 0x1a66200849b1146 0x2a8234fc1f70da9) (w 0xc7c5ce8b8d0bb2 0x1c0e55f830c8dbf 0x1c2e111876f1d35 0x1c0e18f8c1b0e05)) (q (w 0x18ca388c2a107fa 0x8741c9471d912a 0xe40e9875e8e83 0x1d7e2d088d883a7) (w 0x22563d6876f906e 0x1c641608ac10e75 0x66c1548843019e 0x238e0cd8c5f03c2))) (q (q (w 0x7dc4d788bd0db1 0x238c15682f103c2 0x33c38c873b01fa 0x28465488834917b) (w 0x1dd46d38aa31069 0x46608c885894ef 0x226a42cc64d1015 0x226e3b287750b4e)) (q (w 0x27b2544c6fb0ee9 0x14bc3ea49ed823a 0x1dd42d685b3106a 0x188a544ca891076) (w 0x2a243b24aa18866 0x258c65587189513 0x138c2d987d5079e 0x1dd46d3881f1086))))) (q (q (q (q (w 0x258e54486d9006a 0x258c3d58b191085 0x2a2436c80351b4e 0x1ab424e49638eea) (w 0x29d458884a10b0e 0xfb42d3835f136e 0x202c1d689631076 0x1b640f4889b006a)) (q (w 0x258e53b87751512 0xd7c46a89e5158d 0x16c42d9882d0faa 0x29dc3ba89630eca) (w 0x1fa422b82e292c7 0x1f543fd880b11aa 0x20ec32488410b66 0x138c2d8882d0b4e))) (q (q (w 0x369c44d803512c6 0x1f5453b83630eea 0x1dd46d384e30b66 0xeb4600884285c7) (w 0x202c4b187fb05c6 0x2412171c89b006a 0x2d6c156867b1b36 0x66440f8bed178a)) (q (w 0x22cc3ea467b85c6 0x138c52384a917e6 0x33c3fd88910e32 0x268401280d5003a) (w 0xd41718da70cf6 0x1aac4f247758e76 0x1fec38c869b0952 0x369c06a80cf09c6)))) (q (q (q (w 0x1b7c04c44a9806a 0x39142d0891d1076 0x1c6641a851305c6 0x2e7441d83ad0ed9) (w 0x2641d086df1382 0x12438c81e10a26 0x1dd417181990396 0x9744e582a28e33)) (q (w 0x1240f081df0e32 0x66401a8da70396 0x1cec3ba84a905c6 0xa8e3ba8da71606) (w 0x20ea254c67b0e75 0x369c254864d117a 0xa8c405803505c6 0xa8e15188588953))) (q (q (w 0x369c1518a911075 0x2632151c4a9106a 0x21b442144a99b4e 0x20ec6d38a108cf7) (w 0x1db622b890a8e33 0x11923bac23711c9 0xd41718da714ca 0x1e446ed80ba88cb)) (q (w 0x21b6171846504e2 0xea2232c27108c9 0xbc244dc1dd1a32 0x60c33d48bd9b4e) (w 0x239669382e28cf7 0x9c0ab89e30131 0x1a6c7228ce10092 0x1352482c76505c6))))))) (q (q (q (q (q (q (w 0x1fa41878ae10eda 0x55c44083ab0f22 0x24146708049004e 0x1a6c39d82e3103e) (w 0x20d42d0883b1c8a 0x72c17144d58eca 0x135626a87650d36 0x19ee171867b03b5)) (q (w 0x11c36c8a831085 0xd417180cd0cf6 0x1b6233dc83b0e76 0xd7c023849d1752) (w 0xd4171881f1a2e 0xab4023817a8d37 0x19ec3d58d59135e 0x369c41d869b0ff6))) (q (q (w 0x5ee26a803505c6 0x210c324886d1081 0x5ee26a817b0cf7 0x1f542d2867b1075) (w 0x239426a876502f6 0x2a74160876682f7 0xd425482ad1086 0x5ee0bd82e303c2)) (q (w 0x13560bc816d0a79 0x216233dc3c71775 0x1b6638c869b82f6 0x218238cc17b104d) (w 0xd601a873b9b4e 0xad401a84650f21 0x1c6442087ab1086 0x119442040359076)))) (q (q (q (w 0x5ec40587910c96 0x6e463644659086 0x55c26689a28e33 0x142c0cd82a308ca) (w 0xd447182e3006a 0x5ec405864d05c6 0x2a4c41d40358db2 0x369c01a882d0d36)) (q (w 0x75c38c82a4806b 0x74a0bdc15703b2 0x74e1dc8c4f0a82 0x75c6ed821d1515) (w 0xb8e1d683948547 0xe5637585a50df1 0x17da196c3030659 0x1a321dcc429083e))) (q (q (w 0x8440eb446587a6 0x13c5eb86ea899b 0x169c2d286f70dea 0x172a34dc5a10b46) (w 0x138a2e5c62305d6 0x369c32686f90d36 0x105424485e68d37 0x12262fe821712de)) (q (w 0x19da2f3cc7b0069 0x1ff236cc4a3094a 0xec4244719977e 0x1a6a3b3cc390d9e) (w 0x148c6e1476d8106 0x1eae1e983a68f23 0x36022fcc5f90069 0x945f9476d8eda))))) (q (q (q (q (w 0xaf432a47d5863e 0x9b413583f500e6 0xb8412a843d05e2 0x1e4c0a2830f0122) (w 0x1ff438d81df0756 0x9427887eb066a 0x1cf406a80cf0092 0xa4c3ac88210faa)) (q (w 0xaf662e81e11b4e 0x144449c8ca5106d 0x26c0a2830f006a 0x941d081df17e6) (w 0xaf4417838b0092 0x34d40dc81ca857b 0xaf43b88bdd0552 0x2d540e9883c857b))) (q (q (w 0x1b6c0f081571046 0x2a5c3b241d38086 0x20da32ac2bd066b 0x321469a45498a92) (w 0x1c6e0cd8bdd162a 0xaa469a802112b1 0x1f5638d819b17ba 0x31f42d281d31331)) (q (w 0x54c5698179107a 0xaac38d87d5163a 0x66c15e87d70caa 0x1f5c6d38549003a) (w 0x1b6c083873c83a7 0x74e02481d28a93 0x2fa38dc0fd09c9 0x5f61a2855f02fa)))) (q (q (q (w 0xd162a583b31785 0x9e413d858b0acd 0xfcc322427b85da 0x17344f4835915a2) (w 0x296427e844f0e36 0x275c23a8009181a 0x175413d4567821e 0xbac28b427b8d0e)) (q (w 0x181413d854b0c4e 0x159c39b81890c06 0x369c2278a5906d2 0x1c9c398810f181a) (w 0x1cf439c82190e3e 0x1c6c39f82c11842 0x2cf2175c4e513ae 0x12e4280827b075a))) (q (q (w 0x180c30289870942 0x1cc439b86410312 0xb0439c871f0e4e 0x116c1a243698e7e) (w 0x12f41ea80090e52 0x3dc1938a010a02 0xeb430285ca864f 0x12e425b850104f6)) (q (w 0x3dc193874f0942 0xb0438f87270e62 0xda42e687350a86 0x303407b8da705d6) (w 0x1cf439c82190226 0x275c38d873f1842 0x26c5cb427b89ca 0x7ac2e282ed0766)))))) (q (q (q (q (q (w 0x8ec3a7804f0a96 0x22bc25788d90e4a 0x1cf439f82c104f6 0x1c9c38f82190e72) (w 0x3084272871b0e62 0x275c32681131b4e 0x9ee5e2804e8477 0x1f643e385630f31)) (q (w 0x87434042eb92da 0x3742176c1d71bb6 0xc9e00d8cb9004a 0x1cfa1a2c1070da5) (w 0x45c34443699162 0x1b8439f86bf0e4a 0x20cc66287f88767 0x40c35d445b9b4e))) (q (q (w 0x41c37044b78d7e 0x105208bc4b7022e 0xb0c6a544b7856a 0x2d3c30885bc8973) (w 0x85c13582948a2f 0xad4365429582ca 0x162e0218a7c8acf 0x172e1b08b391c55)) (q (w 0xd8443e884b092d 0x28044698bc08b9b 0x242401a45cd8b9a 0x100620080348c07) (w 0xd2113c5df044d 0x87c01a421d843a 0x183e3078034843f 0xd22fac5f50069)))) (q (q (q (w 0x17dc01a45f38be6 0x143628680348bef 0xd2289c5df0a25 0x17c401a45ed8bda) (w 0x8962ef82248be3 0xd2203c5df080d 0xffc01a43fd87fa 0x10162ef840487ff)) (q (w 0xd2204c5df0811 0x88401a45ef8bde 0x183630680348443 0xd2308c5df0d59) (w 0x177c288464193ba 0x191652280348a23 0xd2340ca350069 0x2d3c01a46ad95ee))) (q (q (w 0x1d3e2ef8b3e8d77 0xd23eacb4b0069 0x215401a47e990ca 0x1fee51980348fd7) (w 0x2dba354c6a90069 0x211c01a480b8bbe 0x209e5c98034903f 0xd23b9c7730069)) (q (w 0x177c68746c18d82 0x20d64bc8034905b 0x2dfa41dc9430069 0x298401a48418bbe) (w 0x211e56680349087 0xd2424c5df1331 0x136c01a42438486 0x212e68a803489b7))))) (q (q (q (q (w 0x354242acd5d0069 0x177c6a448598bbe 0x15a62b4803490c3 0xd2432cd6d0069) (w 0x2e4401a486d99e6 0x228e451803490fb 0xd2458cc9d0069 0x363c01a48e39b22)) (q (w 0x2416575803491cb 0xd21c9c3930069 0x339401a4909978e 0x86610c80349217) (w 0xd249ccdc90069 0x177c16549439c2a 0x16f62de80348597 0xd24acc5df1675))) (q (q (w 0x177c33649639c4a 0xe5e2ef83968cdb 0xf624b6cc9b0069 0x177c46843d98bbe) (w 0x3e007803491a3 0xd24bcce5b0069 0x133c01a498d962e 0xb261648034899f)) (q (w 0xf7a0c0c1810069 0x288c01a43df8bbe 0x23862ef88e09333 0x221211ec5df0479) (w 0x31f401a48858bbe 0x73e0e780349397 0xd204dc09b0069 0x142401a49dd9646)))) (q (q (q (w 0x27a62ef8b5a8a13 0x14aa3b4c5df0ed1 0x177c053452b8bbe 0x23f647e8034814f) (w 0xd2508c5df158d 0x21cc01a44bd897a 0x2326464803490e7 0xd214dc5df0535)) (q (w 0x134c01a497192e2 0x281e503803489a7 0xd23a0c7410069 0x177c28a4a2395e6) (w 0x1c7638e80348a2b 0xd2388c7110069 0x2e6c01a4a339762 0xfc61f88034946b))) (q (q (w 0x132a34cc6990069 0xa8c01a44cb8bbe 0xee61dc80348547 0xd211dc23b0069) (w 0x29bc01a42ed85da 0xd628b80348bbf 0x20fa28bc8970f51 0x385c40748979cb2)) (q (w 0x291e2d58764948b 0x1e9a530cadb0bf1 0x1f72537c7990b56 0x115c3fe47dd8046) (w 0x16b40274a778fde 0x24dc3fb46438c86 0x1e342d0878e926f 0x5ae0b585c894fb)))))))) (q (q (q (q (q (q (q (w 0x1e12541c94d09c5 0x1bc2714a8991b6 0x12d468f4ac19b4e 0x2b360588062958f) (w 0x2b4631d81ad0cb5 0x2b6e38280fd0e45 0x2b8656d80f71bb9 0x37ba575c02b15b5)) (q (w 0x2bce0d58cb909fa 0x2b6c07b878915c2 0x3dc5798ada95c3 0x2b0405f4af38f12) (w 0x2a944b74af781ee 0x128407288730552 0x6ac32585010f26 0x26400f8021003a))) (q (q (w 0x2bcc3ca80f7014a 0x2b8456d8af7008a 0x161c506878a81cb 0x1d8c1c483210a7a) (w 0x11d427b87930f1e 0x192c3268a590902 0x1ac0f089110356 0x2bcc3c4802b0042)) (q (w 0x2f45708adb008a 0x2f7a072c0f701ca 0x1ac0798175047e 0x192c65c84c712d6) (w 0xc1c56d80f70f12 0x2ce07280b30356 0x2cc240ca590355 0xdc24040b38f12)))) (q (q (q (w 0x2ce56d87890166 0xb1a240ccb90a01 0x3ac079823f019e 0x3dc32584c512d6) (w 0x6e416344c795b6 0x2bac26381aa8ec7 0x2aa2263c0e50146 0x192c43982ad0942)) (q (w 0x6ac04c8e9301d6 0x3dc0228021003a 0x2bac0518adb0f2a 0x32e40d540a381ca) (w 0x1e2426380a300c6 0x1aa051caeb01ee 0x192c65c828f02ea 0x2bac07287890356))) (q (q (w 0x28c05b80790482 0x28e56d80b301ee 0x2f44280801d13d9 0x16402b80530356) (w 0x3456d80f70f12 0x8fc14740538146 0x16044ef878c80af 0x1dac01180250826)) (q (w 0x23dc03383ad07b6 0x1e3c56d879501ee 0x174560850080b3 0x3dc02980df00b2) (w 0x28c0068bd10c9a 0x1202029c78915b6 0x345e880790162 0xdc02d89ea80b3))))) (q (q (q (q (w 0x3aa02dc00d17a2 0x16402d80f300a6 0x2b6c07b878917a2 0xe440d580a3001a) (w 0x1b94081872280a7 0x105c460405380a6 0x36a454e405980a6 0x33c4f440a3856a)) (q (w 0x3554051877b0336 0x29f4029864b0f2a 0x19343c785a70eba 0xdc03340b38eca) (w 0x1b0c0f0875d008e 0x296418b8a9d09b2 0x1c8c029878909fa 0x240205bc11f0f2a))) (q (q (w 0x1b0a06fc11f07aa 0x1e2405b80df062e 0x19343c7877b0e46 0x1dec6d380590f2a) (w 0x138a02cc64b0f2a 0x1dfc6d380b797c2 0x142c5be405980b2 0x3961ac8d5e81bf)) (q (w 0x1d74285850d0f15 0x1e3c2d38a7d0b46 0xa3e286850a8357 0x16432681ab0ec9) (w 0x25dc2ee40598166 0x11c1eb83a71136 0xc5e0c781ca8357 0x63609b818d18e1)))) (q (q (q (w 0x93a1c8c9f90829 0x19ca003c251000e 0x301c4e1424f8c86 0x12062d386148827) (w 0x1a043c48b850d59 0x131e20089fd0a1e 0x1e3c3618b1f00c9 0x217c3c483b5076e)) (q (w 0x192c35646e580a6 0x8400d86e50f0a 0x207c36083390efe 0xc3425088e3098e) (w 0x1a0424d864113fa 0x1e24287883b0802 0x20d406a849a898f 0x359c26346e58802))) (q (q (w 0x10044fe8b850592 0x20d2164c789106a 0x22c434c44c781aa 0x1b9426387eb0592) (w 0x1e244f38a888593 0x281c250844f00a6 0xeb44658722898f 0x143c3c289cf13ca)) (q (w 0x14c36082a11402 0x128416484010f12 0x1e5234cc4c7140e 0x1c142c0858712fa) (w 0x359c4b888b10ef6 0x100450384a1092a 0x12541b28640892b 0xae4250863c892b)))))) (q (q (q (q (q (w 0xc743ca8b390e0a 0x131c40f82c90a1e 0x1c8a372ca070f12 0x17ec2fb82110816) (w 0x1c14200877b0dca 0x143c18e87951672 0x1e24263881f0592 0x1d72372c495140e)) (q (w 0xd2401082e503be 0x1b943918ac31162 0x1e3428785ab0a6e 0xc3c1648401092a) (w 0x1a643bf84c7103e 0xd441b68b7a8593 0x1d0c42680010d22 0x158424380530efa))) (q (q (w 0x12000c3b50b4a 0x1e52002c6770d2a 0x137c1b780050962 0x1df43c38add09ae) (w 0xb24004848700a6 0xb24324879311ce 0x22c000878f09ce 0x1e12000c2c90012)) (q (w 0x1dec1678001016e 0x169446c877a8003 0x330c4e140058f1e 0xffc3fd85bd0f22) (w 0x141fc8553061a 0x14342f387e902e6 0x418783150f16 0x616480090f12)))) (q (q (q (w 0x1ea2002cceb0285 0x147c576408b8b4a 0x36ec3eb40b7860a 0xc563e387c90fb2) (w 0xd463cc89750f51 0x1e3a1b6c5a50e2d 0x17f4501436f8b4a 0x1b3c4e4870e890f)) (q (w 0x147405b44958f3e 0x1f244b28808816f 0x131e33c880c8963 0x16c440b8259009d) (w 0x135e290851d0b52 0x138c1dfc5a3077d 0x4fc0a0813b1b16 0x24ac40d45bd9b4e))) (q (q (w 0x16f4462804f0c9a 0x16f66d3851f0a3a 0x35fc13486331bd9 0x147c29186b5089e) (w 0x1e2409f81410276 0x50409d8b9d0cca 0x14ec0a285bd027e 0x140233bc51d0a3e)) (q (w 0x48c23a84dd0942 0xeb4129868f01ea 0xf43f9881708fa 0x1e2409d8141027e) (w 0x2dc3258ded1a46 0x50409d86770f9a 0x16f429d8145027e 0x2d9428e851f1b4e))))) (q (q (q (q (w 0x1a3a01ec51f0a3a 0x37b412980810462 0x4fc0a0813b0c96 0x37b205bc7891b4e) (w 0x4fc09d81410c96 0x348c2d5881681eb 0x8c61df8c1b0f9a 0x306c01e83990f99)) (q (w 0x205a01ec7f31026 0x206c189803d1a46 0x2dc18782310c9a 0x208c07a8d7f0fc2) (w 0xf62de87890c96 0x14741df853b1025 0xf40a287650a3e 0x12fc666403d8e66))) (q (q (w 0x1f345158816816f 0x147440d85a50b42 0x1d9401e864d0612 0x148428e899c807b) (w 0x2df45538d8a81eb 0x4ec28f851d009e 0x8c66d3813f0282 0x19246f68a9f0e65)) (q (w 0x215433288fd0422 0x1e2409d8141027e 0xc4e28e85230ad2 0x16cc40b80f50f99) (w 0x3d602787650c86 0x135c27143999b4e 0x13764628d8b077f 0x369c28f851d0732)))) (q (q (q (w 0xe660a0813f0276 0x1f345ce8e670c49 0x1d9426b85ab1026 0x147c28e8259102e) (w 0x208c01e8da70a42 0x5046f6831310c2 0x3d409f83990276 0x1b4207ac6491b4e)) (q (w 0x369c0f0820311de 0x399a189c03d1006 0x138c31284d71836 0x4ec184830507d2) (w 0xf46d3813f0282 0x33143e643059046 0x1924430830507ae 0x369c28f83130bba))) (q (q (w 0x4fc09d80f50fe6 0x147412c88170282 0x19246f643058a42 0x50409d824d060a) (w 0x13743c44305827e 0x369c28f851d060a 0xc160a0813f0276 0x306c3328e67173d)) (q (w 0xc3c3b285b30f9a 0x14740a088130a72 0xf428f813f0276 0x19245538da7009e) (w 0xc1402780f50fe6 0xefc60d43059b4e 0x96440b8cc50f9a 0xc142b488270462))))))) (q (q (q (q (q (w 0x148c28e80f50fe6 0x3d66d385210616 0x1fcc53680cd0e65 0x1f340c5834906be) (w 0x14742d485af102e 0x50409d803d1006 0x23ac07a87a311b2 0xf60a0813f0276)) (q (w 0x14840278b0517f1 0x147407a87a31b4e 0x50411188fc8463 0x23143c48ded1362) (w 0x204c29d81450462 0x147c28e8649007a 0x4fc09d80f50f46 0x115c2dd403d8282))) (q (q (w 0x369c61340f584e2 0x348c54888168277 0xf601e881b1b4e 0x13a09fc045114d) (w 0x1cd40a0cda7154e 0x284420442318092 0x743b2864318c2 0x2ea424e42598042)) (q (w 0x192439c895d0e9e 0xc7c08d84e7003a 0x1afc2ad81190e7a 0x369c027802111aa) (w 0x12411882590882 0x26c4ee88b68233 0x8c412c84410232 0x1241c586bf0236)))) (q (q (q (w 0x16c446c4119807a 0x1cd46d38049009e 0x1ce450f8d708237 0x1cdc1d483ad07a6) (w 0x26c46884088463 0xc3c11842598716 0xfcc3958d37087a 0x10f418788ad0102)) (q (w 0x8c604083f30e56 0x108431985410c3d 0x30d41d683d7110e 0x10e421e844f061e) (w 0x1cac1f98e810e6e 0x19244ae4305807a 0x2654344873e8613 0xf445386bf0612))) (q (q (w 0x46421e830f0752 0x2ec39e8289060a 0x1cac1f980810e5e 0x8c2182c2590e4a) (w 0x96439283050236 0x2ebc39e411b812e 0xbb418442318e56 0x37f439e43058512)) (q (w 0x24740f6830f060a 0x1cbc39580811242 0x46c20484030606 0x1ce42a081c0860b) (w 0xa2432486330e7e 0x318402786430462 0x70402483048383 0x2fd420184090842))))) (q (q (w 0x46c1f980811b4e 0x67448d41c18e5e 0x8c6024891d15fa 0x8c402785a71669) (w 0x171439c42319b4e 0x244c1d683d31792 0xeaa182cda7009e 0x12448e8027133e)) (w 0x613 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4766908530817115286564888622915607),(2,8597209658031483486350),(3,727939572995852271643682783272),(4,1753174),(7,995415378846400626),(22,6494033124652429222030),(23,114363102503057),(24,8080520676133223768216),(26,74962071826278524663537778),(30,229),(31,436899746691670033),(37,8892357580805304074383),(39,11677450286),(40,972895731106570441),(41,12214255649),(42,1117024664621220021),(43,1116996623853338792),(44,123707273224246),(45,564568665895151981096003018889),(55,119309226336310),(56,34456821090472030252523526),(62,1121499123901980838),(63,65289816399338940839149704),(66,117659959230487),(67,116004383023126),(69,1080966172600033338),(77,102816619053134),(81,4612208498114019418144),(83,8523364149784292212851),(84,563003285842837578),(89,1013409982253522998),(91,1013430326775996573),(93,126456119107681),(98,981886983817388059),(99,33551049193585627596275734),(100,117570471193471488694116358),(107,66498963705999737239085204),(108,1035907085978009647),(109,2028481148540517493253328098009114),(111,594282251809214597388112937128),(114,8670960626971792859293),(115,6899870506964811710496),(122,36574175444400187665473568),(124,85772108693537),(125,123155772473377),(128,8633913958155342544954),(132,62126165319697),(134,1080990366889271354),(135,10470228001),(136,516126),(137,10470162465),(138,10469777441),(139,10201727009),(140,522473265241783986763084865566),(141,69521130784678058344505374),(144,8301958157414907936913),(151,32988503203857),(152,37783396502000237560561704),(154,14905419600110310195234),(157,1425521),(159,123159195017249),(160,1425511),(165,15772434607),(166,927820696397815889),(167,132505849684113),(180,8892357580805170086086),(181,19940712121438404135620792215157440546),(189,69823841746828046554751146),(190,614090803631881119930512515220),(192,36574212396444478840692774),(195,11745468561),(196,563013732679901244),(197,1058470170803470504),(198,8486344547104082747565),(202,1085496717980688557),(212,1393961290849851804105826533386441266420981794),(213,596757828733772546724802691217),(215,8412728721339046895761),(216,517964540790104138),(219,131957099716687),(222,66497783078335928956305556),(224,4543799557760419408491545032319006),(225,1117019163707261025),(229,113811266068650),(230,4058499894839557218318),(231,571994494476331470455060152434),(232,123314123386405015691821122),(233,1116995523670302840),(235,1040432681274720431),(243,132506923425967),(246,113812742430862),(250,1080993118353457324),(252,2271877479334687806636249575604240),(258,72845455256526777952116878),(260,131953543487662),(261,1080993118353318058),(262,1080947483117223969),(266,409860555399315487),(268,131949046652958),(269,15705161775),(270,100617462112370),(271,102816485367922),(272,102816619585650),(274,100067639189619),(275,102266662445171),(276,6863017558368784269427),(277,2312442301262406305528384630046738),(280,8523409185781706514462),(281,914292853273387022),(282,129208053096635),(285,10469916705),(286,616564265231618840321659682931),(288,7969808679346279465096),(289,1117016964818419826),(293,16108044462),(295,11677818927),(299,13960339627),(300,963886332627083447),(303,455617249380803623038665089038),(306,360331405596942367),(307,355825057190502431),(313,4464575970687882436630),(314,132505581248713),(317,8670811985640677687342),(319,1121523315976298665),(325,69521389070625237620080840),(326,8670983144970466771151),(327,8855495628299160641650),(328,126457662128175),(330,2332739577933629964770504813715502),(331,32989308665882),(332,4095447432779910086682),(333,517946396431958042),(334,72543592795042589885022240),(335,62129386946607),(336,1040450275608510671),(337,72846304054465343981478002),(339,126453501706273),(347,68723436617760),(350,9150517408498885935224),(356,986406528108871734),(357,74962256293718162583183475),(358,544988887064903712),(361,8855364939788803498016),(362,32438411829274),(363,136354475212833),(364,927784407950295072),(365,562999985160208415),(366,544997681010171936),(368,252231818252902422),(369,941311152100073486),(370,4058639521273291857951),(372,277331515939561726010775109666),(373,65894058065259277062504479),(374,69822255308818908762226718),(377,3758489632),(383,14499591248083033849922),(386,8301967187155492864030),(388,69823103859046295509024790),(392,436896997912944662),(394,74961665939350005014446112),(395,113811266068653),(403,4624946529148891009929788924305553),(406,1085492868951957705),(410,136354878570616),(411,131957033328807),(415,132503365943350),(416,123709890822174),(417,55616786528941771532173456),(418,1035907085977788447),(422,103915862720668),(423,98414009008210),(424,1080977172749336634),(435,1053962173599563979),(436,102258339872798),(437,32040223946949319195189320),(438,1080949679925616668),(439,1080963973576777782),(440,20771540470983943131799324541116284994),(441,963836847220981792),(442,277331515939638287204440408098),(445,8855419042361449373723),(450,8855473083357954695207),(451,463918595744325646),(454,33551270577037458050121754),(455,33551270559020860517376022),(456,8043483040905179914295),(457,1017933376915914866),(458,1080977170468036632),(459,1067473522573025395),(461,563016477834666016),(464,1035941726299537583),(472,1010196854678518973768973959200),(473,1080966175352029214),(476,121510330515570),(482,91817341542450),(492,8523413677836462268531),(494,72845344589573134576918664),(495,1117005965138223182),(497,1085492868750647441),(502,1080987069898670224),(503,788221198013300767),(504,8338910223695779127410),(507,14351864157160289329175),(508,1085496717980950733),(510,118211795902578),(511,120410819158130),(512,120410953375858),(514,117661972979827),(515,119860996235379),(516,119861130453107),(517,562982392370028573),(518,4612122917624390877215),(519,168799994745461830155495944966730982686754),(520,10884029392041627942946),(521,571997215260460432664879874222),(522,517946946456313882),(523,136351656902713),(530,1117021364273741935),(531,3947959048583220944910),(533,136349642858526),(534,968388831131959329),(535,73752592536779443454320793),(537,277330306866150144393750085666),(538,50583642456090),(539,48384350765126),(540,48384350765078),(541,48384350666774),(542,47834259308566),(543,68917073739274662092333259),(550,8412710711340798935190),(553,122408203798455938494070850),(557,1080992568060018767),(558,1117015867252736089),(560,123314123386405014953541657),(562,1085494518890553551),(564,72543814313632103021019278),(574,481935193277063238),(576,7583752239),(577,9150593986187843231944),(578,1080963976328511545),(579,37783396492986990186684471),(580,37783396492986988374745143),(581,50583642456138),(582,128656685891695),(583,50583642390554),(584,50033282596890),(586,8264979100324141465648),(596,11878760480),(600,1080987069696442427),(603,563013179299782682),(604,8375673092609590755485),(606,1058466873409724530),(611,1117015867520909405),(613,69823878811473873017741427),(614,1040432681274695731),(615,68915708536074926610923634),(617,4612199482117329477663),(618,127006882013353),(620,563012079788089376),(621,1117016964482875506),(623,53332220182560),(624,436899197137412125),(625,901182),(626,1277980),(629,896264160105914399),(630,594281949061138196001941061658),(631,563003285104230429),(632,963884131993116827),(633,12483674158),(634,7181131823),(642,4462667441652123926058495919726737),(643,194620672491619),(644,53801811172329814988398618),(645,1080993118353318063),(646,129208120270962),(647,15705358563),(648,15436898419),(649,15705333875),(650,119861129666661),(651,1080966175620202557),(659,101713214660640),(660,9150422761980157100064),(661,579425459884845129289482108966),(662,5839020054),(663,132506923425937),(666,797195961876471822),(671,1040455772025577647),(674,4612203964823819771933),(675,69822771741057691754823728),(676,136349106503713),(678,33248374904214966652682271),(679,13282160193960348811304),(680,4888625262593950509262858871750796),(686,1117020816129196200),(687,1117024664621220008),(689,4612095878432226017311),(690,37783027522077269000945690),(691,4612203985716956848159),(693,495454789460271181),(695,67128468243458542767206983551720685602),(696,4058765635257266298927),(697,68727262158877),(698,2515308503280075497729613917339700),(702,72846193333463555530498193),(703,120409074057391),(709,7453272829182474403985),(710,100063678767134),(711,851243555451494426),(713,4026990624),(714,1058458625931321514),(715,8892375592454766067885),(716,8855504637145870639246),(717,131957302050988),(718,130307833176253),(719,131957301805228),(730,103915862761628),(732,4612194986214350618673),(733,4169401058204886433824),(735,37783212016546748740108344),(736,1058471271926030543),(737,36574175444400737421295648),(739,67706708650214640843178016),(741,8412701701392563765405),(742,1026944424797200591),(744,70730646787499302584705038),(745,132506923163803),(746,15089945614031377539106),(747,1085494518957351078),(749,9150666051479267647654),(751,1080988718964031599),(755,1058472919313989746),(757,100617193595030),(758,134705409581170),(759,134704335839346),(760,124808731189362),(761,134155586912370),(762,134155586650226),(763,134154512908402),(764,124258908258418),(767,4612203982418153283610),(768,8264961052936457617458),(769,1062978720179241074),(771,13724918087124272185396),(772,14361845782),(773,1035941176476033082),(774,136905641074802),(775,136905640812658),(776,129757607059571),(777,8486466153638326837385),(778,901175),(780,65288783368158364753363089),(781,129206173704365),(782,15705358542),(783,1080922741420982302),(788,596756014607177867081553363110),(791,8744783628215493673102),(792,131957033476281),(794,463918595878543382),(795,4243016880121228550169),(796,93468958605373),(800,986406529451376754),(801,11677851755),(802,1017928977057505394),(803,4058720588815631900689),(808,1751936541212688390),(809,544999333096251417),(810,9150620991290315456632),(811,1823994135250616326),(812,14315123789751604543522),(813,15089887040847405711394),(815,4464621029225822289967),(816,14647165183078376472610),(817,119687788712478638835613742),(819,3187043),(820,113811198918822),(821,103916131229862),(822,6863017558368448749683),(823,1058472918307430542),(824,8043483010668542902303),(825,901167),(826,113813011087505),(828,1117012562409168989),(829,1058469621383405766),(830,15089999657227509891106),(831,8597218666330316988586),(832,1017933926604423282),(833,1040449725382910150),(834,14942313105852063088706),(835,15052993570294320398402),(837,8412701700842472407194),(838,127008023118031),(841,131957100691567),(843,544969643799273504),(845,123709487775768),(846,414381198463688735),(847,1053921485226065969),(848,4243161012352741466143),(849,120960977551517),(852,1062978720179503218),(853,941305654608658463),(854,1117016966630621298),(855,436897547668414481),(856,297140974714950986839901093940),(858,396364600662482975),(859,1058466322915647630),(860,544965794635972625),(861,74962071826278524797993074),(864,8080646800015688802418),(869,37783175050993310567456799),(876,117269494288334069109948482),(879,72846304045475188767637681),(881,1080943078694838302),(886,103366643802269),(889,8523382168583667310797),(893,925743),(897,69823399137573463825432678),(901,66497783087353573571510412),(904,571993588077137183757495582822),(908,74961444137018329305636886),(909,10469253151),(910,616567892599378012461369319538),(912,128658296397854),(925,1040432126820319264),(928,8338910223695510675570),(933,8412557571358597644445),(935,8043753311868605218931),(937,56825417187133271686398026),(939,119311038160928),(943,7584178235),(945,103916332548273),(946,110),(947,4868347825001033473641364408623135),(948,119861331779699),(949,72544293924472767756083348),(950,1013393482733314071),(951,1117021358502322235),(952,113811198918825),(953,614090803705735665615608791154),(954,8523229028602338467990),(955,481935743771099215),(956,9150688574425945243852),(960,8117288054694580748433),(968,134702188298408),(973,4612231007312573554719),(981,1085491219147604110),(991,584374197137547163711541747852),(994,6420219099265995505678),(999,123159127375905),(1002,8892389116448459006066),(1005,8043744286519219970071),(1006,990895283591422100),(1007,544988887064920134),(1009,128657893703713),(1012,1058473471284658290),(1013,124259646742642),(1014,1008923972597653593),(1021,124259109585010),(1029,8523377665534265466995),(1034,1026919682966675601),(1038,119856431841313),(1043,9003029041347177382002),(1044,6494033124652630605969),(1046,9187460451637516640371),(1050,8338914727845095194738),(1056,837770147146154099),(1057,8855495628300301713522),(1059,1121520564580032626),(1060,842273197621723251),(1061,71032952232058840738758770),(1062,508960089509019718),(1063,131956832059503),(1064,125359158403281),(1065,113813011112078),(1066,1099002568590942322),(1067,131956831797359),(1068,1080930438875078768),(1069,1026941125591105679),(1070,1058459725644292241),(1071,53332488618016),(1073,66528238960695),(1074,846779546565165170),(1075,129758144315535),(1076,1026940026482163865),(1077,544999334170386520),(1078,74962034734607802572284018),(1079,8043600124601765904416),(1080,436897547735531551),(1081,8154429267762761384050),(1082,1080943081916342302),(1083,66524144877606),(1084,936862535235526801),(1085,1058466873409683663),(1086,1121511768487010418),(1087,4612231017209721741367),(1088,8523422700980246069390),(1089,8412692695292820635790),(1090,571992983282041853086264336499),(1091,1026937277300465809),(1092,321265106610177820609422879338280969666696),(1093,1026937277166215368),(1094,119853277724705),(1095,1035945575932575886),(1096,1058448728514674830),(1097,508940846511808544),(1098,1117021362931564657),(1099,8855419001678512980000),(1100,128101225758808),(1102,1116992767105826848),(1103,8412701699742960402574),(1104,120960977592518),(1105,1017928976990388338),(1106,128658295996463),(1107,15033565217),(1108,114905475416096),(1109,299615645720150700367336964113),(1110,1013423728900579470),(1111,119857237147681),(1112,120410953048178),(1113,274852008567090856346597449757),(1114,118211527385238),(1115,1080966174814240798),(1116,9150666051479267631279),(1117,981897980947316763),(1118,4026925088),(1119,102266998014131),(1121,563003283695140895),(1122,1044962122311065775),(1123,32988570320927),(1124,824237904296910864),(1125,436899746758787103),(1126,1085494516071653521),(1127,86322065391674),(1128,986405980031377523),(1129,8412728729038447321295),(1130,1040449725382910154),(1131,1026944424327389391),(1132,901179),(1133,53332488683552),(1134,113260167282749),(1135,1121523314097250473),(1136,6863013051470286495859),(1137,986406529921523826),(1138,8412701704137785655410),(1139,9150593984536427307062),(1140,1117015865104793657),(1141,98967590600828),(1142,131955220668446),(1144,1080966727188471920),(1145,102816284008621),(1146,120960977592474),(1148,1035927981598662798),(1149,72543149884014941452976159),(1151,114905475383328),(1153,12617998514),(1154,1121520564311597170),(1155,1062978718233223343),(1156,1058472919582457970),(1157,9150602974692983881842),(1158,14832607381),(1159,9150666051479267909830),(1161,13960339654),(1162,123160135155913),(1163,436899746691678225),(1164,120960977617103),(1165,131957099716638),(1166,1040432130981970062),(1167,1040443126635159694),(1168,7896143326083057901743),(1169,126457662529566),(1170,128656685785118),(1171,12483526717),(1172,1035930179346415677),(1174,7637861882498644672544),(1175,7583785007),(1176,37783396411922744837668895),(1177,123159932780577),(1178,30789547065375),(1179,1080992568060010586),(1180,1080988716816547951),(1181,1035947774887977050),(1182,1053962167894270027),(1183,123157785034785),(1184,13892812833),(1185,1058472919582482546),(1186,131957100494959),(1187,113812004274351),(1188,4058499894839288782862),(1189,131957099716711),(1190,131957100232815),(1191,102266997989527),(1192,62569216715274728079884319),(1193,1053965465556877359),(1194,1053965469784858720),(1195,123159933321309),(1196,6973707030560253460595),(1197,131957301846188),(1198,1080987070167130256),(1199,563016481593032760),(1200,562984042040131613),(1201,72544220132991775053922418),(1203,792727553399988360),(1204,37887237359087562859652910133361606792),(1205,136351858475181),(1206,986406527706718322),(1207,563016481593065532),(1208,1058466323385000050),(1209,1058472919918108847),(1210,7583948862),(1212,990912328974811250),(1213,8265132240304329556001),(1215,113259361976353),(1216,136347294523422),(1217,1117021357562339383),(1218,4612231017210325721117),(1219,563012083009683516),(1220,136351656124446),(1221,8265127745504016564378),(1222,103366643867762),(1223,136349642858551),(1224,8322293793),(1225,1116994974383554617),(1226,1085492868750647503),(1227,1080987069696835665),(1228,842273747041992818),(1229,563012079787966481),(1232,15772434587),(1233,1040432681274695830),(1234,1058466322848465038),(1235,15772434575),(1236,66524144861216),(1237,6912860222),(1238,6973675500414187045006),(1239,1058448728581857422),(1240,517946396499173414),(1241,7674777867757506666632),(1242,517967838720778295),(1243,71032730740470035249758256),(1244,463901001410535438),(1245,252231819058208793),(1246,544965794837291033),(1247,126457662529583),(1248,968388282986971311),(1249,1040455772025569454),(1250,16107815086),(1251,96218677321870),(1252,32438814482449),(1253,1058473471284396146),(1254,927808051544481870),(1256,131953073455153),(1257,131951059410991),(1258,1117024661197946937),(1259,15033663521),(1260,972895730905194646),(1261,1013428127551529110),(1263,563012083009585200),(1264,1053965471932342368),(1265,1040449725315760270),(1266,13960339611),(1267,8412728729038447386839),(1268,842273197286178931),(1271,968388282987135177),(1272,111612242813070),(1273,131953543487632),(1274,1026944424662982860),(1275,563016481593114706),(1277,594281949282553230758308069472),(1278,120410617782426),(1279,113813011087515),(1280,1026944424931451080),(1281,4280162589091381600311),(1282,14765744338),(1284,4243142982560129671199),(1285,8486475169637500305608),(1287,941311152100073542),(1288,986405979695562867),(1289,70730425237371955458736175),(1290,1085491219147604166),(1291,8485749998277332549646),(1292,1035928531555958934),(1293,16108011726),(1294,986402681496395916),(1295,131951059410974),(1296,981897974974750798),(1297,8671010171516301705330),(1298,134698563764284),(1299,15436882126),(1300,409872651033993247),(1302,544969643799085081),(1303,119311374598343),(1304,113812742299790),(1305,1058466321506164850),(1306,968391028141899890),(1307,32438747373585),(1308,1058466322915647686),(1309,1053955574717079606),(1310,8264961083723387207711),(1311,1053965465556934752),(1312,1080957378722119729),(1313,85770228736031),(1314,1117015863091757145),(1315,876623),(1316,60479649833022),(1317,127007620407462),(1318,8486322025807343845518),(1319,62126433886240),(1320,73752592532275843088703636),(1321,12215238702),(1322,563012083009732682),(1323,2454431560583041301546289728946210),(1324,1026944424662892697),(1325,74961444524348241982791712),(1326,1085485721589465289),(1327,30239791243289),(1328,8338730024728659574810),(1329,134702725243050),(1330,8670811983985236181024),(1331,8265082711149895884847),(1332,1080990369439408224),(1333,1040449725517127830),(1334,563003285842771994),(1335,1053955574985515066),(1336,1013423729169260689),(1337,1058442131310518414),(1338,508960090381090833),(1339,9150593986729276547159),(1340,1103503417291497651),(1341,132502896590993),(1342,1080992565644091446),(1343,990895282651824271),(1344,1085494518957400233),(1345,131957100232766),(1346,563016478035976224),(1347,124807925784691),(1349,1085492866602901679),(1350,8892398125847945208020),(1351,69823878784447326914224270),(1352,7584178238),(1353,7584145470),(1354,129207382007965),(1355,1117019165250486383),(1356,33549979142802918573727766),(1357,14462751814677760114728),(1358,68723436552224),(1359,391843957598208031),(1360,20106926473090275236347991073147420706),(1361,7181156399),(1363,6912720943),(1365,1085463728604979342),(1366,1026942225639629000),(1367,129758144356527),(1368,68726725247035),(1369,9150404799258224230431),(1370,131957100691518),(1371,252231819058208790),(1372,8855495597511828373670),(1373,16108044518),(1374,563000535117373472),(1375,113813212414094),(1376,14564114486),(1377,120410617757883),(1378,131957301944492),(1379,4612231017210728374301),(1380,7584145467),(1381,1026941125456887965),(1382,537328847096122236276697055372),(1383,563003285842886688),(1384,8295815047965892936346706767052834),(1385,1085494515534741673),(1386,12415533088),(1387,436899197539835933),(1388,8855446081008154804368),(1390,544988887400505376),(1391,8560329690579020923048),(1393,129207784562863),(1394,129207784571087),(1395,842269349196734606),(1396,1121523315976364201),(1399,1085463728873414798),(1400,65892065542198983366279192),(1402,1080992019110232231),(1404,4243161012903638130719),(1405,129758144364751),(1407,126452159619183),(1408,391858252256043039),(1410,15839617250),(1411,103366643802266),(1412,118207567044691),(1413,544757696257672149703024877713),(1414,131956831387759),(1415,8486430115491096485970),(1417,65893172346856601891029021),(1418,1058448728514699406),(1421,544983387359035423),(1422,1040428282691272873),(1424,129207784521915),(1426,124802355322962),(1427,842269347316768798),(1428,544983389170819097),(1429,30239925461017),(1430,53330273763357),(1431,1013431425615945758),(1432,131956831797310),(1433,15033630753),(1434,15100411934),(1435,896279553872953431),(1436,1026942225773822109),(1440,129207784669403),(1442,901150),(1443,120410416423054),(1444,129206643695786),(1446,972895730301067417),(1448,16107814942),(1449,127008761258150),(1451,2914864813214439653390),(1452,136355885252797),(1454,1040455772025569327),(1456,8855139778499266871328),(1457,129205234262173),(1459,563016481458577449),(1460,131955220668463),(1461,16107814959),(1462,843823),(1464,16108011550),(1465,534854176828936409132123234440),(1466,8855220860884745650208),(1467,123159932805150),(1468,1080992565912526906),(1469,508960090381475872),(1470,8560329705972183711912),(1472,16711794735),(1473,1085496717980852429),(1474,1121521666105204940),(1475,1008927275360616481),(1476,65288746528717261354746001),(1477,14315123789751940145186),(1478,1040455773166624934),(1479,131956830879791),(1482,131951865233441),(1484,1116992772810154000),(1486,1044962122311327951),(1488,1058466323519676623),(1489,32040223946947669793529928),(1490,1121530463204868153),(1491,8264934056631018258465),(1493,123157852938333),(1494,436899197002973213),(1497,129206576603278),(1498,129206576603281),(1499,34155954712645875041427470),(1500,8264825960891226480728),(1501,1058460275534569670),(1502,129758144454826),(1503,517963990832963606),(1506,1058448728716075162),(1509,131951059927073),(1510,129206509420719),(1512,1026944424931295389),(1514,1026924631440031901),(1515,1058472920455176367),(1516,941318849084186656),(1518,102816485294234),(1521,129206576603334),(1522,1022385843010953298),(1523,7859263322892843270280),(1524,8043325414920772313138),(1525,136349643374625),(1527,562982392168710161),(1528,131956831797295),(1529,113813011087535),(1530,119861331804371),(1531,121509928083611),(1533,1035927981598785678),(1534,69521277971263347384246304),(1535,8412701705241055846598),(1536,563003285842821152),(1537,1067482319471370445),(1538,896276805899272230),(1540,8523413693780991590574),(1541,1085495068377850032),(1543,1085496716839960746),(1544,647215),(1545,129204025663563),(1546,85767141728284),(1547,508936997617008665),(1548,981863890114289680),(1551,128107534688406),(1552,16711385121),(1553,616567892894588971334980010152),(1554,925775),(1556,8855495625550381531290),(1557,128107668250740),(1558,1040450275608436886),(1562,114363102445713),(1564,8486511180284925698087),(1565,279256165400182801),(1567,70428415436174596618125454),(1569,126458401571015),(1572,129207784546474),(1573,79170139185167),(1574,113259361722383),(1578,1008892086827352125),(1579,1085496717980573866),(1580,1121530461661241528),(1582,96768768688283),(1583,846779546095444138),(1584,127001244287006),(1586,4612231017211802509372),(1590,8375664084311025746090),(1600,101716571013289),(1601,121510666354899),(1602,842269349196808334),(1603,119853277749278),(1605,8154384211972057055372),(1606,8265123232005697019962),(1607,131951865233469),(1608,8855419025868774957083),(1616,8633639238577267539998),(1617,5301985311),(1624,972895731106365592),(1625,3948040130970779901981),(1628,1026944424327389329),(1629,1085466478122491934),(1632,1053942929326727198),(1633,1085496717980590253),(1634,58829979639870),(1637,517967839324987442),(1640,1116992767172804638),(1641,1085496716705767622),(1643,8523233530552564129959),(1644,6863017556719449718934),(1645,1080981022584717456),(1648,11812593830),(1649,614090803558139179633424580776),(1651,16174022686),(1652,129208119345182),(1654,132505044115611),(1655,109412682432649),(1659,62679277158430),(1660,65288783476248604570755208),(1661,436899197002965021),(1663,7382769695),(1669,62126165450784),(1670,436899747497443360),(1673,544997684231815238),(1680,129204428857489),(1683,11812593819),(1685,62871780211568413543907354),(1686,9150666051479267508390),(1687,32989308600346),(1691,1058472370632253582),(1694,968375087236792473),(1696,1035927981665935533),(1697,8412728729038313152669),(1701,124806650757288),(1702,8412557571359201657000),(1705,8121000024),(1707,111613048217770),(1709,4868365158278864008908126553432206),(1712,128658296397871),(1715,129207314825403),(1717,8855495622802609111210),(1721,103366643761295),(1723,9150130059342674067486),(1724,486447588594638895),(1727,391843957598109727),(1729,517946396499173398),(1732,1008905284121591904),(1734,123315045737123898500644930),(1737,4058639521273291726862),(1738,8043483056850581823504),(1739,103366643785882),(1742,122408351372412926619615298),(1744,1022380894805778519),(1745,355810761995763743),(1747,63),(1749,128656685785135),(1752,126454038577185),(1754,74962256293718160435437736),(1757,4612231007314721300512),(1759,2535548817784198423396314847182882),(1763,1058470169864003759),(1765,129207784661167),(1767,584374197137547170308611612812),(1769,66196547657538609962229900),(1773,127005875372207),(1774,7674566196924947480712),(1777,85771571437601),(1781,1117005969499996217),(1785,4243192539750297198647),(1786,62871558931740610635374734),(1788,1053962166686457949),(1789,1026919682966642856),(1791,74962256293718160368320680),(1792,927843781712404495),(1796,10201341985),(1798,9150512885652569923662),(1800,981886981669904411),(1811,43525941701110665952231454),(1812,8855495615104014434446),(1814,1116994972639232050),(1816,129206509420689),(1817,1040450275608486038),(1818,119310837670039),(1819,806213056735731741),(1821,1040455771018895529),(1823,9150593984536695742522),(1827,128658296504431),(1828,1035951073422860384),(1829,126457662636143),(1830,1058472370632253615),(1831,1053968769125048378),(1832,1053968767111782428),(1834,8486484127351483146333),(1844,9150666047630171045977),(1849,1117024664419237999),(1850,563013731606028347),(1853,131957167612079),(1857,7674638256169058181262),(1859,16644964449),(1860,100615582834774),(1863,11745411121),(1867,126450683093025),(1868,62871558931738411075223692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563448 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac00880f7017d 0x1afc39e815504b6 0x192c29e84230e72 0xf3446b83d307aa) (w 0xc144898541075a 0x10e421e844f061e 0x46c04b83091b4e 0xf404083f30e56)) (q (w 0x46208dc11b0462 0x10f418783ab008a 0x46c39781c106c2 0x25c39583f30102) (w 0x70615b873e8237 0x287c179864b0855 0x193448983d5022e 0x8c608d8093088a))) (q (q (w 0xeac39f83631941 0xc141d68c34860b 0xc12184c0450e72 0x1ce4184811910ea) (w 0x46c118872f088a 0x3ac5d68700860b 0xea400d8025075a 0x111408c81290756)) (q (w 0x24c1188b330e5e 0xfec396841f0846 0xf5c61a43098236 0xc2608d84450612) (w 0x13c185c9f117e5 0x78450f81eb008a 0x369c1848739060a 0x30d2182c11b088a)))) (q (q (q (w 0x222c0b44309910e 0xc22189c03d065a 0x101c4cc83b3007a 0x24c1b08027004a) (w 0x46c22283050626 0x1cbc08c83aa865b 0x46c222832d0462 0x11444383a48233)) (q (w 0xc1419681190463 0x46601e811b088a 0x231c08dc2b5107d 0x4ec10687a9060b) (w 0x369c02789d30126 0xf41c5809b02d2 0x83608c86750092 0xcb601e85cd114d))) (q (q (w 0x256c09482ad0061 0x2d2446b88c71316 0x1d944a683a30b02 0x83400e874f065a) (w 0x124027801f13a6 0x24c2208da702d2 0xc601e81190cea 0x1fdc38a8cfb12a9)) (q (w 0x18e4463420d8c86 0x20f2196c12901d6 0x285449a827d0c96 0x24c2d3832d0d36) (w 0x542718da7009e 0x107c5f9801d003e 0x4646d386750846 0x3ac089432d8062))))) (q (q (q (q (w 0x365442f439981ee 0xeb40758a6703d2 0x274c50a83a30252 0x540278399065a) (w 0x24c6d38bf3003a 0x107c21183fb0cea 0x1b12018c3ab0062 0x3582196c6cd1452)) (q (w 0x1c421d2c76506c6 0x29e29280a71496 0x1fdc09487530419 0x25244a683d30c86) (w 0x7a401d812f055a 0xcb201dc1c5075a 0x51412e803b0556 0x9c00d8025014e))) (q (q (w 0xfcc1d2836106c6 0x24c01883a90692 0x201201dc1190882 0x19240e1820d947e) (w 0x24743b2869307a6 0x13c1b18027004a 0xc46d383a90076 0x2cc201dc0310042)) (q (w 0x77c1eb80a7814e 0x96c2208da70752 0xc4013803b008a 0x369c0ef80a6874b) (w 0x150c29540a78882 0x70c4068809100a 0x5143498af50c66 0x1fe451487a88767)))) (q (q (q (w 0x13c2a082ab053e 0x9741d9891d173a 0x11041f98da7014e 0xff42898421075a) (w 0xf5444383d707a2 0xe941a481190752 0xd8c1b0803b008a 0xf40188025004e)) (q (w 0xee452804e8063 0x2282053c45d0871 0x4fc1d5429f897e 0xe961b08941053e) (w 0x229c0158a3101d5 0xece11d80f7027e 0xe6600e80150731 0xefe00d802501d5))) (q (q (w 0x14041ea83990755 0x3dc11d83bf0766 0x320c20184090846 0x1e7a1d2c3a517ea) (w 0x2ad21d9c7ef1452 0x18cc0e183b30c9a 0x77c3b88c3f04b6 0xfcc6d38921123a)) (q (w 0x10841818bf50232 0xd2401882590806 0x94010802706c6 0x47e08f83be8387) (w 0x1e74386818505a9 0x96e06284910fee 0x474156812f0659 0x13c12d83bf01e2)))))) (q (q (q (q (q (w 0xd8c00d80250386 0x25c1f98da70692 0x100c2118c830232 0x138a0e1c03104b2) (w 0x369c5f987a70c86 0xab453f83aa84b7 0x369c5f9804f025e 0x3344648d2e85ab)) (q (w 0xb5436a86cd030a 0x96c6d38bf3009e 0x2a9c06c41858cea 0x7c53f8909055a) (w 0x13c33a81850756 0x3620c2cda717e6 0x7c4848aa71252 0x2fcc02783ab008a))) (q (q (w 0xacc14c40d99b4e 0x138c32187a70e2a 0x13c0c280c501b2 0x108c12c81c317e6) (w 0x369c64184030812 0x36608c8031074a 0xeb446b885f0929 0x2fcc02789d31226)) (q (w 0x61601e81691b4e 0x6120e1c03d0461 0x70c4ff849d0942 0x31641d1418586c2) (w 0xe412f42318512 0x13c11885ef0756 0x193c1448da717e6 0x344565849d097e)))) (q (q (q (w 0x25340e189d3030a 0x25c1d283ff02d2 0x13c01882590232 0x369c06c836117e6) (w 0x107c4504119807a 0xc406c8119080a 0x284449c84e28233 0x170442d801d079e)) (q (w 0x2fcc08c89a51472 0x369c01880d906c2 0xfcc21e4031807a 0x11140408009061e) (w 0x4743c040318062 0xf54091850081b3 0x4764e882f08233 0x35fa091c7ed1089))) (q (q (w 0x168c3fa41858292 0x36ec41842318ff2 0x9663fa882f100a 0x96e3678c1910bd) (w 0xc2212fc0310131 0xf412f83fd088a 0x25242e4838485ab 0x2edc39c42f18072)) (q (w 0x369c17887230e6a 0xeb42c389d30072 0xe8c2c08939009e 0x269c1898049003e) (w 0xbc61fe8da706c6 0xc265eb850d1385 0xbc2196c7790be9 0x97c222830905aa))))) (q (q (q (q (w 0xd8c1d542d58062 0xb5612f844505aa 0x19e2178c8cb0765 0x1924474885f0d72) (w 0x1e1460087948613 0xeb40f489350612 0xeb412d43099226 0x13a12dc9130612)) (q (w 0x96e6d3825b179a 0x19244e18be50ff9 0x13c27185b10fea 0x369c12d87ff179a) (w 0x25745f1425b87e6 0x24b212dc74f04b6 0x96c3978c8706c6 0x111416a8031114e))) (q (q (w 0x1114718825f0882 0x4dc4ad425b84be 0x14442c08a4b02b2 0x17045e6801f10b6) (w 0xf451c89a506be 0x10041fd835f02d2 0x97c222803104b6 0x2fcc5414159807a)) (q (w 0xfec2228da702d2 0xd8401e815904be 0x56439084e284b7 0xaac45b42d59b4e) (w 0xcf45ce85f1114e 0x278c3818027004a 0xff444389950a4a 0x1f142a34309807a)))) (q (q (q (w 0xe4024804f0dc6 0x221c48d87390612 0x5646d383fd132a 0xb542228683075a) (w 0x1cda184c03d04be 0x72a1c2c3ad0c3e 0x1240f683850dbe 0x144c29c85411812)) (q (w 0xc416a86830612 0x72e0ac825f088a 0x302436f80490615 0x7b45fd42d58a26) (w 0xb5616a815f0092 0x32342718a29126d 0x30240af42f185e2 0x275c178415f9092))) (q (q (w 0xd2401280d902be 0xb544ae80450756 0x369c04a8913075a 0x144c0e5803107e6) (w 0x1d3c20f842302b2 0x96c12f8441088a 0x3dc1df89d682bf 0x1240f681de85ab)) (q (w 0x2e342228da70076 0x564289825f02be 0x57e2f882aa8077 0x1c44013833d173a) (w 0xbc634185250756 0x12400f815f1811 0x74518415f85e2 0x5642208abb02be))))))) (q (q (q (q (q (q (w 0x111401d83fd0626 0x2de20afc03104be 0xd2427189371452 0xc4c1f98da717e6) (w 0x369c0af8a8307fa 0xc4c0e5815904b6 0x97c222803b07fa 0x6c74c830c8077)) (q (w 0x221c02281c306ae 0xf4c1254159807a 0x72e42b876482bf 0x96e1b188670755) (w 0x256c0e5813715bd 0x108c0be815f04b6 0x244c1e688d709fe 0x1114220864b0c9a))) (q (q (w 0xc404a803b04be 0xb2c5fd415f807a 0xf4c1fe85130c96 0x2fcc1d4802711ae) (w 0xec0af8bcd0092 0xf4018825f088a 0x110c23788828077 0xec028415f807a)) (q (w 0x96e01d844680a3 0x174212fc407001d 0xf402785130826 0xcc64580ee85e3) (w 0xc2643787848067 0x21a2185c03d0619 0xf446b430d807a 0xe1601e89f486af)))) (q (q (q (w 0x29621d2c03d1105 0xf435d43b3807a 0x50e01e8142877f 0x21421e7c03d1709) (w 0xf459c43d1807a 0x101601e877287d3 0x2202204c03d17fd 0xf43454413807a)) (q (w 0x10f601e889e8843 0x234a220c03d1971 0xf44ca4443807a 0x125601e8aac8923) (w 0x113226bc03d1a99 0xf4472444d807a 0x5a601e816889bb 0x15f221fc03d087d))) (q (q (w 0xf4267451d807a 0x147e01e8a00899f 0x2f42290c03d1a85 0xf41f14523807a) (w 0x14ae01e855087c7 0x2f5229dc03d12d1 0xf40d7453d807a 0x151e01e8dfa835f)) (q (w 0x17022a8c03d110d 0xf43a5455b807a 0x15f601e86288ad3 0x18ba025c03d0095) (w 0xf444445bd807a 0x171601e8aca8b83 0x2a3a2e4c03d1515 0xf451145d1807a))))) (q (q (q (q (w 0x132e01e84ca8bdf 0xd2193c03d064d 0xf41514035807a 0x172e01e85ca8547) (w 0x20522e6c03d0b99 0xf402d45f1807a 0x187e01e89e680b7 0x90a002c03d0009)) (q (w 0x1dc074403d846e 0x18a64aa88d8846f 0x13c32185b119ed 0xbec4fb41118222) (w 0x18e63e1862f85f2 0xbdc27986430ae1 0x14b22b8c79705f6 0x1996393852d8122))) (q (q (w 0xa86150803b1c65 0x185233ac6490f81 0x1c9a33bc7b10b56 0x19e617b82f504ce) (w 0x93e126824f14a5 0x93c2e481991639 0x172418b4683843e 0x87c3418143049e)) (q (w 0xf3c15043178cee 0x19dc67682aa8d07 0x93e18b824f0332 0x192418bc6390f81) (w 0x28a43da424f849e 0xbdc18683c90de6 0x1f0231cc2a105f2 0x7bc32484330c4e)))) (q (q (q (w 0x2cac52f86c70426 0x16dc17e8747008e 0xa8422785710a4a 0x1ecc31c86e904de) (w 0x19dc12787970cca 0x113c18f87b712a2 0x18e437481030542 0x93c3cb86650f66)) (q (w 0x10fc50a42138cee 0xbdc51487b50426 0xc7c127879705f2 0x19dc33287b30542) (w 0xadc3cb42138e4e 0x1f0c138824f94ca 0x84c3dd86490f82 0xad434b42df85be))) (q (q (w 0x1edc08582de85fb 0x2e840b442df8c9a 0xbe417d89b48867 0xbe417b8a28887f) (w 0xc2c21484bc8ae3 0x14343ea83f910aa 0xbdc17a826687f3 0xa8418f843284cf)) (q (w 0x2c043d9443386be 0xbd413387b10866 0x1d8410987bb05f2 0x2ee43db463985be) (w 0x113c18683850f86 0x1ecc18f82a119a6 0x1ed410987bb0a5a 0x99c3d842138c72)))))) (q (q (q (q (q (w 0xb7c3b0821304cf 0x2a43e142138e4e 0xbe417b864d0f6e 0xbdc05442df8f6a) (w 0x93c3b0452d85f2 0x24c2127c7c30b62 0x12844b88d67124e 0x29243da8401097a)) (q (w 0x1f04393810b049e 0x1f0c32687b70c92 0x1ab43f58a04849f 0x16a452487b50802) (w 0x1ee412787bb0a1e 0x93e32687b70c92 0x18bc12787df0f65 0x1f043db87c304e2))) (q (q (w 0xbd4324864d05a2 0x1f7a109c21305f2 0x1c9a127c2f905ea 0x15c43da44bd8ae2) (w 0x18be68987c08ae3 0x84c3de84810ec1 0xbdc17a884c8c73 0x11ce23982a08ccb)) (q (w 0x1d9233bc50d1811 0x1ef43dc86898b46 0x192c317468b8426 0x1a3e2868ae28c5f) (w 0x1a2c2d287b10c72 0x84c3de85a10f76 0x10fe16884e3087e 0x2b8c1b18d5b1121)))) (q (q (q (w 0x84402488f3155e 0x10fc3cb828f0bd2 0x16842d287bb0f62 0x1ef417c82fb09c6) (w 0x18e434582d10426 0xb4633d83848427 0x20d221fc52d0f85 0x2d02296c50d051e)) (q (w 0x161c55846398a1a 0xd943cb867b8d52 0x18e425087c31466 0x1ef231cc2130efa) (w 0xbdc32687c314aa 0x18e631c87bb05f6 0xbd4326862f0f79 0x18be31c87b905f6))) (q (q (w 0x84c3be86650135 0x1eea31cc62f0f6e 0x169c2d0876112e6 0x1a2e109877d09c6) (w 0x1ec43458a930f71 0x18e43cb82cf0cca 0xb3e3de862f0f6e 0x1c9c31cc4a10d55)) (q (w 0x17143208de313ca 0x9d40a783611232 0x1004167862f0f6e 0x1ee448487ba84eb) (w 0x1d82332c5af0b56 0x1a2e6c9804115de 0x7401f86c70cca 0xb3c17b82f5004a))))) (q (q (q (q (w 0x199631787b70e4e 0x1eec36385ab0d15 0x19041b28021122e 0xbd4393810b0cca) (w 0xb3c31787b705ee 0x9d613a87b11162 0x100413a84a11409 0x1edc127867484eb)) (q (w 0x9d43d982cf0c5e 0x26a167c2df04eb 0x84c3be8da712ea 0x62a167c2cf0f7a) (w 0x14344828ae906c6 0x1e5c13a857085bf 0x1ef213ac727059e 0x268c32487610b4e))) (q (q (w 0x11643e086e90512 0x182421b824f0102 0x1df417c82f50f66 0x2ec3e0424f8426) (w 0x168c3de87b70c92 0x138c109877d0f72 0x10cc12742cf9b4e 0x1ed43b285a70f7a)) (q (w 0x1e5c16787b7097a 0x2352127c72704ce 0x2344133c2a107a2 0x3541af8275093a) (w 0x93c16786790f62 0x93c21f87b4849f 0x190c3b2424f8f6e 0x71412787bb05eb)))) (q (q (q (w 0xbe417d834e849f 0x9a41f742f784ea 0x1c9c08582f703ae 0x84c3be81570f6e) (w 0x84e167824f0ec2 0xc7c150846b0749 0xc5c3258212849f 0x100c1df421384ea)) (q (w 0x52c4e142758606 0xc0c1df42cf8a1a 0x1e4462b864b080a 0x5cc28685f30bf2) (w 0x101217bc5e70fd2 0x1d040a1864b18ae 0x5cc286830307fa 0xb3c17b85e70fd2))) (q (q (w 0x155c12e832c85f3 0x100c1858a8d0896 0x31242f782f705f2 0x1fa42f3850d0c06) (w 0xc0442142f7859e 0x24143fd8a8d0abe 0x9c354818b043a 0x1fa40b9850d05ee)) (q (w 0xefa0b9c2cf0bce 0xc2c18e84030c96 0xb3e0b9850d1892 0x4dc2af83631095) (w 0xff432682f78b3e 0xc0c62489090c06 0xbe6325850d059e 0x157c12e80df1145)))))))) (q (q (q (q (q (q (q (w 0xbdc09b84491a5a 0x2424301864d0b3e 0x1fec1818c490bde 0xbe4325850d059e) (w 0x37c01386a881bf 0xb3e326884284bb 0x37c12e8577060e 0x4e410e8b7c85ef)) (q (w 0x335c0c542f98a1a 0xbe628689cb05f2 0x157c2ed813919b1 0xbee28682f9066e) (w 0x136c485813919c5 0x11140a5819f05f6 0x164432583bf0642 0x15dc0b9850d0616))) (q (q (w 0x5ce17b80df04ba 0x9742bb8301059d 0x300c18540df81be 0x97406f81730a1a) (w 0x168430a40df85ee 0x97625c84ce82e7 0x1402167c4bf0a01 0xbee1fd82f78882)) (q (w 0x50a18bc3fb0615 0x66c58a8c8517ba 0x132420f844c8337 0xc5e18b844c865b) (w 0x4821a7c5591395 0x1bb462a41219616 0x2dea1d2c2ad101e 0x2b3c3c243ef92ae)))) (q (q (q (w 0x12942518574880b 0x40c39f44378426 0xc2c2f78c2c887f 0x20f417e87a888b3) (w 0xbe217ec83f0f1e 0x37fa02ac22300aa 0x67402a84db0272 0x11641808c4906fa)) (q (w 0x15628688a307fa 0x17bc22c83fd0891 0xdf4590805488b3 0x15622c850d0b22) (w 0x38ec0bf806511f5 0x269c26d814305f2 0x33a42798b690a1a 0x249c2a682d282ff))) (q (q (w 0x2d64124897b0fba 0x87469685f5028a 0x2da4674817f0272 0x13cc6d3859100aa) (w 0xe04572801910e6 0x6740cb819f0d52 0x60c1838023004e 0x37c28684591892)) (q (w 0x2ba4482814280ab 0x23ec67441398a1a 0xd3c0b6817100ca 0x2da428689a70286) (w 0x19c421a879c82db 0x33a44ab8927018a 0x5b430785f50e16 0xe0409c88a307e6))))) (q (q (q (q (w 0x21cc2bd84f30b22 0x6740cb819f0826 0x26844d3801906ba 0x143422c8c490306) (w 0x3124458805501be 0x224a02ac50d08b2 0x2fc209cc7d31bd6 0x23fc404416d838a)) (q (w 0x113c23a830d1776 0x1be40048e33063e 0x1e3c04080830122 0x5fc54c893482ff) (w 0x1e3c0e28673129a 0x26aa0bfcb8f13aa 0x369c12841979b4e 0x9462a88bb48493))) (q (q (w 0x111c022838515b1 0x243a169c3ab0746 0x11ec16542f9863e 0x94614434f8542) (w 0xd760cf89090a1a 0x18fa105c19f0415 0xba21bec83f191e 0xdf406e8abd06ee)) (q (w 0x25840b28c8f0eaa 0x369c5b08717107e 0x369c5b0837d035a 0xa6614c876481bb) (w 0x102c1088a250bed 0x1a9c2a742b98572 0xbbe4ea82ee86ef 0x369c0db85b304f5)))) (q (q (q (w 0x9ee2758a38836f 0x215a1bec26f0c6d 0x1a5a205c94d01be 0x16c03344599b4e) (w 0x16e1ea81af00d2 0x12e642780df1289 0x1ea225ecda716e9 0x2da430a44c99b06)) (q (w 0xbbe6d382ee89b7 0x236c567822d086d 0x21c454f83290c4a 0xcbc21b44e38d6a) (w 0x189c46d8acf045a 0xcbe43882490c4a 0x952129cda704a5 0x369c52442559b4e))) (q (q (w 0x114e109845289d7 0x1a12279c2130cad 0x84c343454d8426 0xbfe10982fe8aaf) (w 0x1ac22afc2130ca1 0x369c02745718426 0x15d66d38a84809f 0x33122bbc21314ad)) (q (w 0x84c6ce45db9b4e 0x18266d38b568be7 0xfda307c2131b19 0x84c06443f78426) (w 0xdc610983708193 0x16ea038c21300e1 0x369c07345bb9b4e 0x9ce6d3827281cf)))))) (q (q (q (q (q (w 0x742230c21308c1 0x369c53241d18426 0x170e6d385c28c5f 0xec231bcda71875) (w 0x84c06d43b18426 0x6a610981a881b7 0x28b22dfcda70b7d 0x369c17546519b4e)) (q (w 0x195e6d38aa285d7 0x1b62332c2131b7d 0x369c14842138426 0x3d66d380f48523) (w 0xd42178cda705e1 0x369c08e43519b4e 0x1e6d38006823b 0xbf2338cda71521))) (q (q (w 0x369c09c42fd9b4e 0x5fe6d3817e8273 0x15ee4a689390af5 0x164a33ac0cf1331) (w 0x1d9233cc98d055a 0x35426e4685928a 0x2f742f8896c89bb 0x111c18782e5009e)) (q (w 0x254323830d0dae 0x26644a287d30e72 0x22c46b3834906c2 0x35426e849f13fa) (w 0x2c1a26ec4011012 0x84027857f135a 0x213c3e982e51162 0x111c18e86c1061e)))) (q (q (q (w 0x126c1a4861f0a3e 0x100426e80b7093e 0x1d92172c73901aa 0x39ec25c44dd8816) (w 0x1543b282e510ae 0x23c41ab89c08c3f 0x1d94172894d0972 0x72a30fc61f08d6)) (q (w 0xe2c323c09b0742 0x1d92345ca1b0d0f 0x1a2c15086918972 0x191a30fc61f05ca) (w 0x1ce2323c38b0542 0x1a56404868b8216 0xd2c40480a9107d 0x1f4c19180551066))) (q (q (w 0x112c22483f30c8e 0x2a617287f90c3e 0x191c054831d1435 0xb9444b40a98896) (w 0x113c30f86951012 0x24e43b240a98152 0x1a1c1c5809b1812 0x254024815e85cb)) (q (w 0x26c34382a105ca 0x2512054c0a90716 0x2a43b2884f051e 0x2a460887d285cb) (w 0x13a054c2e5009e 0x97c64142e59822 0x3fe07f88b284bf 0x187e150876914d5))))) (q (q (q (q (w 0x191e42b8e4d0d25 0x18dc36b855113c9 0x145e278804f0a2e 0x145c4938a4f009d) (w 0x26c1ff80d10476 0x145e20084f10716 0x7428b8491074d 0x1b5228bc3ff06c2)) (q (w 0x190c3d38715146e 0xc6c2e2804f0eca 0x53c1c5809b1212 0xffc0b4849104ae) (w 0xd8421e8049093e 0x30c15982988d0f 0x1a5e5b687128567 0xacc34ccb6d0f49))) (q (q (w 0x4443b242b38d2e 0x13c11d82b30d2f 0x1b3c05d86da8567 0x20c20f4c1e90c92) (w 0x1a6433985b1153a 0x13c1c5809b03d2 0x1a1c15984bf027e 0x26c0a7843d0092)) (q (w 0x7a61b0849d0716 0x2ccc09f85511be9 0x8ec2e284bf114e 0x6cc0d0468781ee) (w 0xce40148a1d00ca 0x154412881c30056 0x10f2032c361008a 0x9a425e41a186c2)))) (q (q (q (w 0x167c09b815b04c6 0x92c2c0884312c6 0x1940d0801f0092 0x7a4018838b0136) (w 0x127424f83ff0d0e 0xc04268830106c2 0xd8424e849f07fe 0x10f4022811c8063)) (q (w 0x10842e28921124e 0x19041c5809b0062 0x127c1ff868703d2 0x244a018c361093a) (w 0x12415980658636 0x12fc1ab851f0342 0x127c24e83ff0062 0xc61c5809b06c2))) (q (q (w 0x6ce018801d168d 0x40614b81010f51 0xc428b8bf71409 0x11a430d88288387) (w 0x24c09285cf1c52 0x34dc35b8581089a 0x70c18587eb0a1e 0x147c1b0801d0046)) (q (w 0x145c0688a050366 0x30408041258062 0x8c48489270942 0xc2c21485f70422) (w 0x7409283a706fe 0x34450281b306c2 0xc428b838b0136 0x70e31b86d48203))))))) (q (q (q (q (q (q (w 0x70c27a82cd0f3d 0x4040a786491c5a 0xc2c21485f70422 0x13c00483ad06fe) (w 0x242448e89e3074e 0x6cc28f8927024a 0x7428b8a050476 0x26c018802301a2)) (q (w 0xe9a018c3610716 0x1244628ce10bb2 0xbd43d3410182ae 0xd8401885130202) (w 0xd8408082f4824b 0xad409787368367 0x40402781b31072 0x4941b080310a26))) (q (q (w 0x4bc27a86d4825f 0x144c080804f029e 0x40609283610062 0xa84189841d0811) (w 0x23440804125863e 0x1d92080c031024a 0x6ce027812f9ac2 0x10c444781c38092)) (q (w 0x193445341e986c2 0x126431c8cc08497 0x2cb40f08d2719c2 0x3584728804f041a) (w 0x172c07d87651c9e 0x1eac1d3849107f6 0x7a40048a5d029e 0x4040e183610202)))) (q (q (q (w 0x4dc2ae85968387 0xaa4155834d0b6a 0xec1f4801f062e 0x192424e8a5d087a) (w 0x70c46880d51586 0x40601883610202 0x1b720e1c6370d9d 0x13bc35e41e98c6e)) (q (w 0x13c0e181e90c6e 0x249c08987ab075a 0x34400e89e509e2 0x144409288d11422) (w 0xd840a781010ab6 0x39ec55d41018062 0x740118101123a 0x1bec14c87a8824b))) (q (q (w 0x49402780c10202 0x6bc0334125924e 0x275c089810f07aa 0x7400b812501ee) (w 0x192c632873c802f 0x2e544eb873f0e6e 0x114024811c824b 0x47649389410202)) (q (w 0x6820d7c8e1041d 0x10f200bc017023a 0x3441b0811d8092 0xc6416941c3802e) (w 0x7a61b085cb0602 0x34401883611421 0x8e41134263802e 0x18c4094826101de))))) (q (q (q (q (w 0xec2898b9d069e 0x5420e8a9506ae 0x99c46a81e9008a 0x72c13189e30542) (w 0xd8400b80d10386 0x18ca00bc1010062 0x17141438c1f08ee 0xec01888d10ad2)) (q (w 0x1f2094c3611586 0xd3409b815b15aa 0x4fc4e982a90252 0x17343278045003e) (w 0x29e40278101087a 0x99c561803b1432 0xd8424e803111a2 0x35408e801701aa))) (q (q (w 0x23e200bc361002e 0x5c024836113c6 0xc60248361087a 0x3544eb89271179) (w 0x40669381e101a2 0x44c5f384170b25 0x13fc0088497124e 0x29c4325851f06ae)) (q (w 0xe9c42989c70202 0x34401183610092 0xc400b809901aa 0x246c0488a7c8023) (w 0x124008843c8063 0x29d4361401186c2 0x1cba080c78f0f0a 0x1c5208ec04f0ece)))) (q (q (q (w 0x1e343d387370a8a 0x4a63b286431072 0x3e20adc13f0341 0x56a07cc0f700fe) (w 0xc0c19c80f9059e 0x1141cf83251886 0x68400b809901ee 0x114089815b053e)) (q (w 0x110c03240f98342 0xd8424e80658a3e 0x3e60d080f9027e 0x3e607c85cd02b5) (w 0x56e39186e3142d 0x274c19c807f1565 0x13dc27d891302b6 0x5c04c864d0c96))) (q (q (w 0x11401c8011009e 0x110c28f84bf01f2 0x68447a80650976 0x23d428f844313de) (w 0x156c097406586c2 0x190424e82670a22 0x1fe008804f06c2 0x56e39c8a750d7d)) (q (w 0x4020d9c0110365 0x1e1446d88e70c92 0x6cc0e7830f1602 0x3e40d080450022) (w 0x284400b800900ca 0x127425083f300fe 0x4434b8361093e 0x6ce1b0807f1422)))))) (q (q (q (q (q (w 0x56c0a48c0502d1 0x1c8c39781110e6a 0x2b743c9415b809e 0x24248827b0c92) (w 0x24242ad850302b6 0x128420f81b3003e 0x284424f83f3093a 0x11407c806500fe)) (q (w 0xd8400b80110342 0x404454827a82d3 0x140c0ad800902d2 0x6cc00f89090ab6) (w 0xfcc24e84a1083e 0x19403f8a11093e 0x440d0804501f2 0x9ea080c361002e))) (q (q (w 0x4043c2811d0922 0x156c484850302b6 0xfcc250841f0366 0x2424f849d1422) (w 0x7c07c806500fe 0x5c1b081a1008a 0x30e412a40658022 0x53c07d86970c72)) (q (w 0x88c040813d12b6 0xa341dc844d0422 0xe0416489790802 0x1adc69b85110b7a) (w 0x5c1b0855b0b02 0x3440118011009e 0x4bc03280d5003a 0x3ea03fc011009e)))) (q (q (q (w 0x3441b0814f0f56 0x2e5207cc065003a 0x13c06880f90902 0x5c03280530022) (w 0x1cfc277872e81f3 0x16f42f483f3051a 0x1cdc2ad85810a06 0x4402784f5042e)) (q (w 0x3e41d383ad0046 0x741b080170e46 0x35439280d10e02 0x44446c40fb80ca) (w 0x354008872501f6 0x15ec3b240fb80ca 0xe9c00885bd0922 0x406032801d06c2))) (q (q (w 0x13d441c82b90e29 0x38fc46d879e823b 0x17dc45f8633023a 0x128428f83d10852) (w 0xffc4518a050a62 0x344008804f0202 0xe9c1d5885301aa 0x3e400b801d13c6)) (q (w 0x8c1b0890901f6 0x2362080c07f00ca 0x44094411d8c86 0x19408080d501a2) (w 0x15144074129802e 0x1284465870f0f3e 0x2c041f9887b051a 0xeac18780d501a2))))) (q (q (q (q (w 0x3ec07c83a7075a 0x16f44f180090202 0xd8409480230b02 0x1fe03f8065003a) (w 0x1eac07dc6fb0f1d 0x13bc3ca4101809e 0x1fc38281010f0a 0x741d383ad01f2)) (q (w 0x5c008806501a2 0x100424d401186c2 0x1ebc1348678802f 0x1ebc608809a80cb) (w 0x23ac325886c80ff 0x26340cf82c50586 0x6d44c640f98cea 0x3e4140828511d6))) (q (q (w 0x8ec37f880f0cea 0x13a07cc1030216 0x9a42c9407f80fe 0x1fe149807e8203) (w 0x26bc287893d14c1 0x743ff88bd03c2 0xab44cc80c10afe 0x8844c681d70332)) (q (w 0x26c149806500fe 0x19407c873e80cb 0x18942f0824880cb 0x1bec41f407f84e2) (w 0x4a62d2883e81f3 0x53e0ab80471555 0x56e0a9819d03b1 0x1ea45e583050e71)))) (q (q (q (w 0x5a60ad81ff03c2 0x2244478801d13d1 0x56c0bc89cb02d2 0x83a0adc19d02a6) (w 0x5a60ce861b0b16 0x13220d0c94b0ec9 0x220d9c26f0106 0x132454f80810826)) (q (w 0x20aa0dac7a9042e 0xd3c34241a18342 0x6cc37c85130342 0x1ea410b8a9f0012) (w 0xdec20a87a88343 0x70e3d4811b0367 0x106c03a855f0cb9 0x27c04e800300da))) (q (q (w 0x194c129822d020a 0xe23380831376 0x1b62818df30a19 0x228a03ac4e7114d) (w 0x1b42c2409d8a1a 0x2474446800900a6 0x6740088363063e 0x13c5938725179a)) (q (w 0x1d4297868b0b4e 0x1b603a80450216 0x1a2c04fc2031a41 0x16cc02780750b4a) (w 0x1b6273806d0f9e 0x10c08a80f71d05 0x62a03ac4e7114e 0xac03041059a96))))))))) (q (q (q (q (q (q (q (q (w 0x454704800b0086 0x3dc27388a70402 0x229c1f18074822b 0x26405e407589ce) (w 0x2d423a80988397 0x2ef205ac07719f2 0x16943fc41cf833a 0x16943ec41e98f8e)) (q (w 0x16bc72a4201907e 0x2882107ca211c96 0x89e0f484a70252 0x268a116c36d0e11) (w 0x85c4de42398eea 0x98e55082f284c3 0x1d9213dcddb009d 0x7ec453428193c2))) (q (q (w 0xa364b782d6850b 0x1d2149c0790615 0x12bc27240758406 0x11142f3429792de) (w 0x271214fc0550533 0x1ac1e582b38086 0xc3401b83dd00c2 0x11c53942b98016)) (q (w 0x51412a42c9809e 0x104c0af82a084ab 0xb4e18e830a82bf 0x151a180ce971009) (w 0xc0e0ee81df02ea 0xd1a182c6a313ad 0x20242a9831d07c6 0x24fc46c85a51c92)))) (q (q (q (w 0x1f3c4538b33001a 0x1a2c03a804e862f 0xc5c3b285a50b66 0xc3426087cf114e) (w 0x4459983e90986 0x203a03ac9d7060a 0x1dc3b143059322 0xc5e01580d901de)) (q (w 0xccc18b8493088d 0xc2c006806300c2 0x841ad8dd3061a 0x275c59980f70056) (w 0x275c03a80d1114e 0x13c62682f080eb 0x14e40498d411482 0xccc45a8763058e))) (q (q (w 0x1dc1f580ef067a 0x9c00d80210882 0x12741fd811f06f2 0x144c23a8501140a) (w 0x3dc32680d1002e 0x1d400884bf152a 0x2c2c2118a048037 0x6c08b802b01d6)) (q (w 0x1d407b84bf01a2 0x128417d84968037 0x1cf4092896f06ca 0x192c27280fd0e7e) (w 0x1934089823b01ee 0x249c013c10f08ea 0xa8200dc0750036 0x5dc0094075889e))))) (q (q (q (q (w 0x1222009c06300ce 0x40c392411f856a 0x3ac15680c1082a 0x32c41fe842301ae) (w 0x43c00d80f700a6 0x1ce46328736824b 0x18442c1810317d6 0x108c06b876b055a)) (q (w 0x10fc08780f707fa 0xbc6011801b004a 0x282c17dc91d1389 0xb2178c02305e2) (w 0x3ac12282c70ec6 0xac07b82f101de 0xac09282b3021e 0x43c34d84c50c96))) (q (q (w 0xe1422083e107ca 0x9943e8402d87b6 0x233c2ed8798824b 0x49439b424591b2) (w 0xc8c48e804f048a 0x2514049844b061e 0x91626d8052824b 0xb1c02e823f0169)) (q (w 0x1e406c81871a4e 0x13a05ac441098a 0x160409280b5048a 0x3643b5801d0046) (w 0x131403c832701ae 0xf941d6801b01ee 0xf6c1c2844107c2 0x290c39f402d805a)))) (q (q (q (w 0x1c1c07e8724816b 0x249c21680530722 0xb600d802d0476 0x19345e585a50c29) (w 0x1b52092c02d12fe 0x11f40c3cc61020e 0xc3c191840701be 0x24c45a844b0892)) (q (w 0x193466d812500a6 0x45c40e897f08ea 0xb61d6801b005a 0x362092c307080d) (w 0x494185832d00f2 0x2ccc04988a713ae 0x25bc1328b76848b 0xf9c027864905ae))) (q (q (w 0x740118307123a 0x1f8c02a8245080e 0x24fc1d682b508fa 0xc3c3e7801b1266) (w 0x2ccc04983330646 0x11f43f14245805a 0xb4122830484cb 0x6c5078932848b)) (q (w 0xace016830f0f9e 0x15458285371081 0xc341c082b30fc6 0x2ccc04982450892) (w 0x9161998323005a 0x11f43f1848900a9 0xeb423d8e3505ae 0xc8c18787cf1666)))))) (q (q (q (q (q (w 0x21fa159c3050666 0xb1e224805507e6 0xb1c222811f0139 0x14c00d8933127e) (w 0x19241f3411f860a 0x2845d342c78702 0x2d2406c8317003e 0x184432483e706fe)) (q (w 0xac59980f7160a 0x111404e88a713ae 0xacc08f82d7058e 0x9140298305056a) (w 0xc8c49f801b1266 0xf9a163c02d0666 0x112402a8649024a 0xc8c08f82d7058e))) (q (q (w 0xc1415a82b30666 0x6c499824500a6 0xeb4132802d127e 0xb43e7801b1266) (w 0x11ec327411f861e 0x11bc45383e31666 0x35a092c02d1666 0x14c1fe841f0b1e)) (q (w 0x247429580cd07c6 0x112c223872f1012 0x13c036819d0086 0x16ac2d983010fc6) (w 0x2ccc07b85a50b5e 0x1f3c00d8933127e 0x275c0158125023e 0x111a016c02d114e)))) (q (q (q (w 0xb43b2411f87fa 0xc04344868a805b 0x2b2440441258542 0xc341508301024a) (w 0x229c49f83cb07ae 0x1b4a092c02d1666 0x2f2c08386c51592 0x45c1e984750542)) (q (w 0x916092802d07aa 0x277c0278aaf0e6d 0x1cd439f873d0cbe 0x2f2c1d68245143e) (w 0x148c3b584750542 0x3dc1ab8079079a 0x44c32583c707a6 0x49401683d5022e))) (q (q (w 0x14602889da805b 0x11d4092c5010a46 0x3dc08b88a70226 0xd04291871a848b) (w 0xb407b850100a2 0x9a469e88e884cb 0xb1e023804e8567 0x1d942d48bb50fc5)) (q (w 0x994180802d048a 0x11d40a0830084cb 0x80c327414184ca 0x3dc0a0804700ce) (w 0x11e4237830b006e 0x11d44eb802d048a 0xe14092414184ca 0x504599810f005e))))) (q (q (q (q (w 0x49601680f7048a 0x4c00e8b0b01d5 0x4945134013806e 0x17f415a863a806f) (w 0x1f3c0cb83008283 0x13a01bc037024a 0x7842f880391372 0x1dc050806b00c6)) (q (w 0x7403341258056 0xac06b80d90ec6 0x24c0928052848b 0x7418b412581ee) (w 0x996015806b00c6 0xc8c07581250895 0x11ec180813f003a 0x275c132800d0056))) (q (q (w 0xdc32588a71666 0x912092c0f7005a 0x57405081df0412 0x8c1918b4d0896) (w 0x494033831713ca 0x6c132800b001a 0xac3248b3308f6 0xdc32588a713ae)) (q (w 0x308a092c0f7005a 0xcb40058429015a 0xa2c01789b30616 0x275c00d8125122a) (w 0x192c599847b114e 0xdc32480f7005a 0x113c44c85dc805f 0xc142fe864f0406)))) (q (q (q (w 0x1c6c1a0403785ae 0x1404007880b0996 0xa84016801b01ee 0x29ec02740ad805e) (w 0x8261468304824b 0xa2411e83371081 0x10540298093169a 0x128449f82090c92)) (q (w 0xbc00d82a1001e 0xad449980cd015a 0x2b400d8305127e 0x236403689248413) (w 0xa8449f82090e5e 0x912036c0ad005e 0x1e405c80d7047e 0x3dc0498449080e))) (q (q (w 0x229c4eb802d0036 0x163a104c06d015a 0x8f607580d70182 0x101c22480a104c9) (w 0x275c01680f700f2 0x6c03680ad114e 0x3dc1048053047a 0x275c015893f0036)) (q (w 0x82603680ad114e 0x13a08fca51023d 0x9166bc823d8406 0xc2c1c485870b32) (w 0x91c11f80b9023e 0x6e43f181430696 0x19c484800b001a 0x35c00e802300c6))))))) (q (q (q (q (q (q (w 0xb407b80eb05aa 0x1f3c00d8933127e 0x275c015802f0542 0x82403680ad114e) (w 0x242421387e281af 0xe4010801f009e 0x1ac03181e10be2 0x24fc01680f70142)) (q (w 0xac01782a10f9e 0x35c03b8209114e 0x2f2050c0ad13ae 0x47e005806b02ea) (w 0x50c3b181bf0f7d 0x112c18e830b023e 0xbc01680f70142 0x1dc03688a70056))) (q (q (w 0x2b44eb80d700f2 0xc2c0dd8dce8143 0x19c005800d0286 0x2844bd801d00c6) (w 0x1b406b807700f2 0x2b44eb88a70056 0x2b32036c02d01ee 0x3dc4bd80f3003a)) (q (w 0xb92050c8a713ae 0xc2c1c188a7006e 0x125413387cf08de 0x3c23a847b08f2) (w 0xb4050849504ce 0xac00d8479005e 0x1b423a88a713ae 0x12844b78304806f)))) (q (q (q (w 0x28418b85048143 0x28645389d701ee 0x242428285350fc5 0x7402780a1001e) (w 0x4fc010801f0086 0x24fc017802d0072 0x11bc23c830b0036 0x229c4eb847b05ae)) (q (w 0xdc156806d08ea 0x161c122859a81af 0xb543f183890696 0xac499800f00aa) (w 0x3ce3e788a713ae 0xe2208fc5870281 0x229c4eb802b05aa 0x50407080a08283))) (q (q (w 0x6e418280f3023e 0x18c03380af0162 0xdc15680d70e06 0x24fc18582d70056) (w 0x11e423d89d7114e 0x3dc036847508de 0xbc292802d0036 0x11c429080128037)) (q (w 0x45c056838508d6 0xb400d8b33021e 0x846ee401381ee 0x19041f4800d11c6) (w 0x2ccc07b80d3002e 0x5e00988a713ae 0x944015800f01dd 0x6e00980f7019e))))) (q (q (q (q (w 0x229c4eb858b05c9 0x8458a82e4805b 0xb0c3e78143005a 0x5c00d8251058a) (w 0x275c067819f114e 0x14bc6b5401b8026 0x3a400782c506c6 0x67c00d8079170e)) (q (w 0x33c00b8b3301ee 0x229c4eb802b0026 0x170418e83008037 0x5e4186830b1372) (w 0x3dc035838903c2 0x162c027867500a6 0x2c5c380790072 0x25ec16282c30286))) (q (q (w 0x5c014813f001e 0x4c4eb802b019e 0x166c17188a71666 0xe400d87e31266) (w 0x3c4bd82c50f9e 0x33c00b8029027e 0x275c00988a70056 0xf8c103806a805b)) (q (w 0x1e40a1800b005a 0x25ec5c382c50586 0x3dc014813f001e 0x4c06780171666) (w 0xa645389d70056 0xb603b82c301d1 0xab45bb89870609 0x3c304897b0082)))) (q (q (q (w 0x14ec03c85510f9e 0x78410381750d2a 0x50c005896700c6 0x64c0cc801f009e) (w 0x6c3f180170306 0x33c453802b005a 0x3dc0098b3313ae 0x154403c853a805f)) (q (w 0x18c030836702ea 0xc6418540378016 0xcc007807902b2 0x50c16280ef01d2) (w 0xbc0148021006e 0x33c015801b005a 0x2ccc00980f7002e 0x365a00bc8a713ae))) (q (q (w 0x275c00982c5019e 0xa615480128037 0x3dc04985eb0571 0xbe59989d7114e) (w 0x1d92019c20707b9 0x1f8c12887cf036e 0x894019869518ca 0x11ec18682d7005e)) (q (w 0x33c00b80f708de 0x2ccc00d81430016 0x4c18282ad114e 0x27a400b402f93ae) (w 0x5e00989d7019e 0x50c00b80931711 0x3dc59988a70036 0x33c0168029005e)))))) (q (q (q (q (q (w 0x3dc0098b3313ae 0x1a544ef8304802f 0x18c0f08207075a 0x67c00f89670fc6) (w 0xb40a1800b002e 0x2ccc00980f7019e 0xac00d88a713ae 0x188a005c9d7114e)) (q (w 0x108c22040178b7e 0x97a00dc50101d6 0x148c25f84c500a2 0x1e4220401b8036) (w 0x27a2014c0d90a02 0x144031800f003e 0xa427c8523001a 0x6c05b84490126))) (q (q (w 0x4c07b80cf0056 0xa9a006c00b08ea 0x1dc402785490cbe 0xb0c00c81431482) (w 0xe6407680eb058a 0xd5c08b8bcb00f2 0x148c28083ad07aa 0x2cba00dc64b01ee)) (q (w 0x44c272811901fa 0x14400d823b021e 0x6e00580130542 0xe140878121022d) (w 0x6c23a846b09ee 0x44a00dc00b01ee 0x6c06789e507aa 0x1b72009c00b0026)))) (q (q (q (w 0x10fc083869b001a 0x4a00dc0b50e7e 0x2a009c00b0c9a 0x41c4c4401b8036) (w 0x30944bf40299732 0x4c005864d1796 0x1a6c0818b50805b 0x1934009802d001a)) (q (w 0xa5c457400d8016 0x3f4160873d004e 0x192c006823b09ca 0x1f8a005c00b0036) (w 0xca426f400d89ce 0x12cc30781d10876 0x6e0fe804e8027 0x13a013cc85009d))) (q (q (w 0xadc3ff402d91be 0xce6a9832e805f 0x13a01bc0e7009d 0x66c02740398c5e) (w 0x97416284ce80a3 0x18e03f843880c3 0x1cea033c28f009d 0xbac027406b856a)) (q (w 0x1fe293848c80db 0x1e62050c2e70529 0x2b60488e3f071e 0x36d2057c0630e31) (w 0x16e445e40b187b2 0x1e5425382b5016b 0x35e1068764816f 0x38641785a9106d))))) (q (q (q (q (w 0x632073c5a90f19 0x28415b40e983fa 0x3b626c80eb953a 0x261420a80590e09) (w 0x24dc3b240ef856a 0x43e5bc876481e7 0x46640286891011 0x138a08fc3031345)) (q (w 0x168441c412184e2 0x19c4403413f907e 0x1e2a0acc8090283 0x49c1a141758b5e) (w 0x28ec1cd8a6e82f3 0xad4668418d884a 0x1e34338878e8327 0x6de15688bc8337))) (q (q (w 0x604880010efd 0xb320ddc4570d69 0x104400341fd876e 0x76e0ed804e800f) (w 0x47e0ab8239023d 0x203a080c1010545 0x90a103c7850736 0xc842868055129e)) (q (w 0x55c151853f16a6 0xad408042098a1a 0x231a080c7ff0f3a 0x8fe0ab82259d1e) (w 0x90e3c984b71089 0x27c122c03f0d89 0x1e7c3d387af094e 0x2034263838c848f)))) (q (q (q (w 0x976049884084a3 0x1b7452d86af0fda 0x334128838b101e 0xb6c13484cc84bf) (w 0x27c12f4265856e 0x13c123815704ca 0xe3204fc5ab0b66 0x27c12fc9e11bf2)) (q (w 0x16ac1c58247019a 0x98a04fc5b3009e 0x189415d82bf08c6 0x1ebc2fe84a70c7a) (w 0x1e7c3a287ad1326 0x1a123c5b70a4a 0xabc17989b102c6 0x85c13884150562))) (q (q (w 0x129c3ad88250f2a 0x1e06685b3071a 0x1c40784b70f09 0x129c1c64007819a) (w 0x334003825084c7 0x1d94292809f048e 0x14c04880c6800f 0x24fc1fa80cd119a)) (q (w 0x1c00580090496 0x1e3b285b3009e 0x1a04fc0cd0485 0x99424640078c9a) (w 0x31e027820914de 0x2b63cf80ad0011 0x10c06c802b0a55 0x3c02a803f0d8a)))))))) (q (q (q (q (q (q (w 0x31400186e7015a 0x129c1c680ff0182 0x1e9c3bd89930f5e 0x16ac3cf87450f5a) (w 0x16cc00380c7009e 0x1e52007c38b0eca 0x228a06cc78504c6 0x1fb40a280550532)) (q (w 0x203c286832f05c2 0x1540044243904a 0x90a123c0810122 0x90e1388247056e) (w 0x90c2d5838b04bd 0x3c066825101b2 0x1d942d98007018e 0x2e2007c64d0716))) (q (q (w 0x1dc01e84830132 0x212c2aa8143006a 0x1f8c2868cc304ea 0x8ec00580f71666) (w 0x3c12588cd0c9a 0x13c2d5838b000e 0x1bba003c7650b66 0x8fa007c7fd0ca2)) (q (w 0x1e743ff803d856a 0x1e0c1cd87fe8173 0x31e3fe879d0172 0x1e0a06cc64d1265) (w 0x31a11fc2b508b2 0x16cc027800701b2 0x23643cc40078eca 0x1d603a8008818f)))) (q (q (q (w 0x1f5c3bf839b0fb1 0x97470642518f32 0xeb459b83a284bb 0xfd451484df0692) (w 0x1802131c45704bf 0x239c22b821704e2 0x2be412f878484cf 0x10543bf425f84ce)) (q (w 0x1f6403682b504ca 0x171a036c7991176 0x9d61508465089e 0x19343cf8e3f159d) (w 0x1b43d782750517 0x994027428d800e 0xa56422828f8ac6 0x113c18f88ff1225))) (q (q (w 0xa3c40742978542 0x203a14bc465052e 0x24131828f0c9a 0xa3c41c4263852e) (w 0xa341318294852f 0x2eea131c00700da 0x1bfc237830d0922 0x1bc13084b7052b)) (q (w 0x2c6a130c2a1063e 0x97c0778795042e 0x2e32077c009019a 0x1bc2898217078a) (w 0x27c07782a104c2 0x1b4131828d019a 0x201a036c0070eca 0x1be41b878d0376))))) (q (q (q (q (w 0x1f62077c64d0f91 0x1e6412881bb851e 0x250c082425f800e 0xa8428683630e82) (w 0x14345408b830bde 0x1240f6891c820b 0x986326879e83db 0x1eba131c44f159e)) (q (w 0x1eba13ac25f04ea 0x9d613a828d8516 0xf5c4388a671425 0xa84227868d075a) (w 0xc7c0f6804f0c9a 0x9d4036825f020a 0xbfc0998a9a8533 0x128c25283c1086e))) (q (q (w 0x189431388db059a 0x20944228123101e 0x9a413286dd0c9a 0x16dc292814f0546) (w 0x13d414b41338012 0x9d414c8133009e 0x4ce036825f020a 0x203a131c2630f5d)) (q (w 0xc3420b8871056e 0x113c34683ad0792 0xa84131864d0542 0x1e52131c13304be) (w 0x1e52121c8450486 0x2094091880f0242 0xadc53688e88243 0xd2434e84c70242)))) (q (q (q (w 0x2112132c0cd0746 0x159446c41218242 0x101213ac0cd098e 0xad413a839b11ce) (w 0x994187806f0242 0x4cc004864d00df 0x97c131868f051a 0x1034474426580da)) (q (w 0xf4c090c121056e 0x241468265075a 0x4cc12f806d04c6 0x37c2b1824284cb) (w 0x1bc1d681208487 0x2414682430c9a 0x1b4132804f04c6 0x2eea036c13304be))) (q (q (w 0x57c186846f0096 0x12e150831f001e 0x8a403b8a7f1765 0x2a1c572406f92b2) (w 0x1c34007891300de 0x1fbc4b784a1158e 0xad43fe859304d2 0x1ff43f78bd90f3a)) (q (w 0x1e7415a804b0012 0x13d43fb400f8c9a 0x1ffc05c804f001e 0xc7c0f6400f8f3a) (w 0x1f1c00781008097 0x3c08287f705ea 0x3e03680070f8e 0x1e0c138802f0f39)))))) (q (q (q (q (w 0x3e03687fd001e 0x24fa017c64d0f9d 0x14bc314406d8c9a 0x42c036864d029e) (w 0x3c003802f0496 0xb5c243830480db 0x19340058009127e 0x3c036805301b2)) (q (w 0x80c10281aa80df 0x14bc3148077808e 0x42c11d83d701ee 0x1bc326893f00da) (w 0x3c1258007005e 0x3e1eb8076800f 0x1f62036c1f705e5 0x1d92037c77f096e))) (q (q (w 0x1c1a8407783d2 0xa3c09487648173 0x2e600380b90376 0x3343c784b7107d) (w 0x309400380b906a2 0x2e41a880cd00de 0x1be0038077000e 0x2e622782a11c7d)) (q (w 0x2de406cc973009d 0x4063d487650b4e 0x4166ed89f30451 0x11c28985791239) (w 0x402090ca710162 0x19ba080c06f000e 0x25cc41b4129808e 0x23642d385a1009e)))) (q (w 0xa3c41f4133907a 0x115c1508008829f 0x1b3c0ddc5bb089e 0x412102c2f303ee) (w 0x4a40ab820504d2 0x169c02780b10a26 0x1c099814f0eca 0x82c10100de))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4766908536861892264854642502131735),(1,299610808024470734211828121625),(2,1049437680969285774),(3,9150670555078358155295),(4,1753174),(5,1761313),(6,128649974784033),(7,596757828733772546174040121489),(8,1794255),(9,1010196854678518976518289621014),(11,4612231017761557938232),(13,132503030833198),(19,842268248410013742),(20,1116992772810154017),(22,1121523314097201198),(23,132504976212001),(24,8855491097756397395991),(25,20106885871129542798737606708272816150),(26,9150643533480057020530),(27,842266592565116960),(28,1058448720527736864),(29,14161666199),(30,69822218379274470761431071),(31,436899746691670033),(37,1040449725315604655),(39,1425454),(40,1058448727105191982),(41,12214255649),(42,1058472920454709362),(43,1116996623853338792),(44,123707273224246),(45,68009715026031669142495374),(48,68613440133636077340803186),(49,4464630028179209642006),(50,102816619135090),(51,8855495628299160141870),(53,8523219989512682168352),(54,62126165327889),(55,614088082995339621107706888223),(56,4206118886174890352646),(58,127007485272150),(59,131956026753114),(62,1121499123901980838),(63,8634004069731583615008),(66,117659959230487),(67,116004383023126),(69,1080966172600033338),(77,102816619053134),(78,8671010161618616500338),(79,74960115971445022419017759),(80,284758249259471809359626248238),(81,4612208498114019418144),(83,74961665921305919691046934),(84,1080982120619196528),(86,5030592243528346361173659787649055),(87,74961444114485487694438422),(88,614090803558139171936910303347),(89,1013409982253522998),(90,4612194986214350618656),(91,450644330549896616896580993056),(92,74961924220789191112073274),(93,126456119107681),(98,981886983817388059),(99,113262180810830),(100,14351832620417824284678),(107,128658297323616),(108,1058472919918108718),(109,247617327702668350371729219610),(110,72541305065490186418520090),(111,1058472921126355058),(112,1117021365884354671),(114,8670960626971792859293),(115,1053942375812751414),(116,8892366574258851537069),(117,309519770349819125342000234528),(118,309519770608100586511955058720),(119,132504976359502),(121,131957100593242),(122,4464621025927757226016),(124,16107143215),(125,131953609588783),(127,33551270577037458050113565),(128,5030609575897084292840589308985375),(130,41210753660613866515918328508354658335),(132,62126165319697),(134,1080990366889271354),(135,131957100331066),(136,95665162936350),(137,10470162465),(138,1085463728805912609),(139,10201727009),(140,131956832206944),(141,131948912025659),(142,11677818939),(143,1040432130981806222),(144,41210936219633576325908592766976401523),(145,1117015867252506713),(146,132502560841774),(148,8671010159969147674769),(151,15705358383),(152,37783396502000237560561704),(154,14905419600110310195234),(156,74962256181103973447884832),(157,1425521),(159,131957099823215),(160,128657893761120),(161,12081004712),(165,15772434607),(166,927820696397815889),(167,594281041075078060954119045151),(172,131957100642400),(173,8855495628298355286128),(175,1040449725315358862),(180,594282250702166730546840051866),(181,19940712121438404135620792215157440546),(182,16108011567),(185,7584178231),(186,1035927977303072822),(188,554652754386361290527830343824),(189,69823841746828046554751146),(190,614090803631881119930512515220),(191,614090802672497257324189319199),(192,36574212396444478840692774),(194,3800421123141765816351),(195,8634116637182481219617),(196,563013732679901244),(197,1058470170803470504),(198,614088989246892400119659749408),(201,9150404784415555452958),(202,1085496717980688557),(203,843855),(205,131957100298294),(208,594281947880136758711810449439),(212,170161290386944800305887028001274568581154),(213,596757828733772546724802691217),(215,594267440659900176538755268723),(216,517964540790104138),(217,594277112176858300195380060191),(218,39881525622729316277134950155388641311),(219,12683968544),(221,69823103579789034422468640),(222,66497783078335928956305556),(224,32439351377950),(225,72543592795026647973027871),(229,65289890294415920855195784),(230,4058499894839557218318),(231,129758144454831),(232,15052993577442018517068),(233,1116995523670302840),(235,1040432681274720431),(237,96768432914478),(243,132506923425967),(244,1080983771161682010),(246,1040445326665113775),(250,1080993118353457324),(252,2271877479334687806636249575604240),(254,4464548962835624099857),(256,131955220775023),(259,8264961066680956968992),(260,5030634339837465044396727625703538),(261,131957167767739),(262,1053968771675185248),(263,8486484171882308051037),(265,14315123814493904920648),(266,409860555399315487),(268,131949046652958),(269,15705161775),(270,100617462112370),(271,102816485367922),(272,102816619585650),(274,788221198281736223),(275,8855419053356499083357),(277,2312442301262406305528384630046738),(278,1080977170736472092),(280,1080990369036755034),(281,914292853273387022),(282,129208053096635),(283,56826191963904516446953612),(284,1040432131384664214),(285,10469916705),(286,132503030603822),(287,65893172346856600213348384),(288,7969808679346279465096),(290,56220363711273231666593823),(291,8671010108833265868823),(292,30790016974870),(293,16174415905),(295,1040455223410811022),(296,9150512904349971759136),(297,30790016876566),(298,91812912316438),(299,13960339627),(300,74961887327307085369761824),(301,972895730905170071),(302,41210429097484695157603912787048472654),(304,132503634182202),(307,5030592243527460624726347053981755),(313,544992183451983894),(317,127005875372078),(319,1121523315976298665),(320,128657894522976),(322,1008903635055517729),(325,614091105162224599561704783904),(327,69822218154075797695234079),(328,15436726319),(329,918844285683703957),(330,596758131334310967687963967512),(333,517946396431958042),(334,72543592795042589885022240),(335,8671010164369073160306),(336,127008090284239),(337,8892371076209278574706),(345,74961665925823817398878265),(347,68723436617760),(350,9150517408498885935224),(355,113809185431598),(356,1058459723496562734),(357,74962256293718162583183475),(358,544988887064903712),(359,8302021240248908120221),(360,8670983143871089336518),(361,1040449725651321031),(364,927784407950295072),(365,562999985160208415),(366,544997681010171936),(367,9187537021627274813554),(368,252231818252902422),(370,1425487),(372,277331515939561726010775109666),(374,69822255308818908762226718),(375,9150666024533581332512),(377,3758489632),(379,8302025743848803926161),(380,74962256293718162717466831),(381,8855477600156487336078),(382,9150666026737302634528),(384,126458870415393),(385,833264898855452814),(386,15033401377),(388,8265123229802110042144),(389,14228750536),(390,119311441690777),(392,436896997912944662),(393,1085485721925050566),(394,74961665939350005014446112),(410,136354878570616),(415,132503365943350),(418,1035907085977788447),(422,103915862720668),(423,72544072590571531473723507),(424,131955221282874),(430,1080993118688862322),(436,102258339872798),(437,32040223946949319195189320),(439,1080963973576777782),(440,2535588436399407120580972234022984),(441,963836847220981792),(442,277331515939638287204440408098),(443,15053047625036465766440),(445,8855419042361449373723),(446,517946396431867929),(451,463918595744325646),(455,33551270559020860517376022),(457,1017933376915914866),(458,1080977170468036632),(459,1067473522573025395),(461,563016477834666016),(464,1035941726299537583),(466,1008909132613025853),(472,123315045737123898165157920),(473,123709622419609),(479,9150643533480191475826),(487,136903762043084),(495,1117005965138223182),(502,1080987069898670224),(503,67707889381459041935024160),(504,8338910223695779127410),(507,1751930493898842135),(508,8892389116448727556210),(511,120410819158130),(517,8855450585155188441199),(519,168799994745461830155495944966730982686754),(521,1040449725315334286),(522,517946946456313882),(523,136351656902713),(530,1117021364273741935),(533,136349642858526),(535,73752592536779443454320793),(537,8892389116448727556303),(538,50583642456090),(541,48384350666774),(544,123709286916241),(553,14942407690241203429452),(556,66524480462880),(557,1080992568060018767),(558,1117015867252736089),(560,15052993577442018426905),(564,72543814313632103021019278),(569,1121523315909517519),(576,7583752239),(578,1080963976328511545),(581,50583642456138),(582,128656685891695),(583,50583642390554),(596,11878760480),(600,1080987069696442427),(603,563013179299782682),(604,8855450585157335924847),(611,1117015867520909405),(617,4612199482117329477663),(618,127006882013353),(619,842273747646120104),(620,563012079788089376),(622,1080987620258201714),(623,53332220182560),(624,436899197137412125),(626,1277980),(629,7382769755),(630,594281949061138196001941061658),(632,963884131993116827),(633,222653386473478),(643,194620672491619),(644,53801811172329814988398618),(645,1080993118353318063),(646,129208120270962),(647,15705358563),(648,15436898419),(649,15705333875),(650,119861129666661),(654,8892317028064202793105),(660,9150422761980157100064),(662,594282251772267059997515833458),(663,132506923425937),(670,103916399558813),(675,98967926169768),(678,1824012830304206920),(679,13282160193960348811304),(680,116562259992721),(683,1837523629186318408),(689,4612095878432226017311),(690,37783027522077269000945690),(691,4612203985716956848159),(693,495454789460271181),(695,67128468243458542767206983551720685602),(696,36272091640008665385730100),(697,68727262158877),(698,68727597342752),(699,299613227610234533879222730786),(702,72844680538322124993282214),(703,120409074057391),(710,100063678767134),(713,4026990624),(714,1058458625931321514),(717,131957302050988),(718,130307833176253),(719,131957301805228),(732,4612194986214350618673),(733,508960090112852000),(737,4464621025927824343072),(740,132503232192687),(744,8523382166934332252302),(745,132506923163803),(746,15089945614031377539106),(747,1085494518957351078),(751,1080988718964031599),(755,1058472919313989746),(757,100617193595030),(758,134705409581170),(759,1058472920589369458),(760,98967926202513),(761,14942425704640249831496),(762,134155586650226),(763,134154512908402),(764,124258908258418),(767,4612203982418153283610),(769,1062978720179241074),(771,13724918087124272185396),(773,1035941176476033082),(774,136905641074802),(777,8486466153638326837385),(778,901175),(780,65288783368158364753363089),(781,129206173704365),(782,15705358542),(783,8523377664983972364403),(794,463918595878543382),(801,11677851755),(802,1017928977057505394),(803,1080990368769106031),(810,9150620991290315456632),(811,876591),(812,14315123789751604543522),(813,15089887040847405711394),(816,14647165183078376472610),(817,119687788712478638835613742),(818,309515236545922659105659748386),(819,3187043),(820,113811198918822),(821,103916131229862),(822,6863017558368448749683),(824,925803),(825,901167),(826,842273747042017394),(827,71032915266509249380204658),(829,71032915207917369683574843),(830,15089999657227509891106),(831,8597218666330316988586),(832,1017933926604423282),(833,1121523315238363340),(834,16108044494),(836,925799),(837,131948912320545),(839,1058472919918043250),(840,1080987620258463858),(841,131957100691567),(842,131956428636193),(846,414381198463688735),(847,1053921485226065969),(848,4243161012352741466143),(849,120960977551517),(869,37783175050993310567456799),(886,103366643802269),(889,8523382168583667310797),(893,925743),(897,69823399137573463825432678),(909,10469253151),(910,616567892599378012461369319538),(925,1040432126820319264),(939,119311038160928),(943,7584178235),(945,103916332548273),(946,110),(950,1013393482733314071),(951,1117021358502322235),(952,113811198918825),(955,481935743771099215),(973,4612231007312573554719),(999,123159127375905),(1005,8043744286519219970071),(1009,128657893703713),(1012,1058473471284658290),(1038,119856431841313),(1043,9003029041347177382002),(1046,9187460451637516640371),(1050,8338914727845095194738),(1056,837770147146154099),(1059,1121520564580032626),(1060,842273197621723251),(1063,131956832059503),(1067,131956831797359),(1068,1080930438875078768),(1070,1058459725644292241),(1071,53332488618016),(1073,66528238960695),(1074,846779546565165170),(1077,544999334170386520),(1080,436897547735531551),(1081,8154429267762761384050),(1082,1080943081916342302),(1083,66524144877606),(1084,936862535235526801),(1086,1121511768487010418),(1090,571992983282041853086264336499),(1096,1058448728514674830),(1098,1117021362931564657),(1102,1116992767105826848),(1105,1017928976990388338),(1107,15033565217),(1110,1013423728900579470),(1111,119857237147681),(1115,1080966174814240798),(1116,9150666051479267631279),(1118,4026925088),(1121,563003283695140895),(1122,1044962122311065775),(1123,32988570320927),(1125,436899746758787103),(1126,1085494516071653521),(1130,1040449725382910154),(1132,901179),(1134,113260167282749),(1139,9150593984536427307062),(1140,1117015865104793657),(1142,131955220668446),(1144,1080966727188471920),(1145,102816284008621),(1153,12617998514),(1154,1121520564311597170),(1155,1062978718233223343),(1158,14832607381),(1161,13960339654),(1165,131957099716638),(1166,1040432130981970062),(1167,1040443126635159694),(1168,7896143326083057901743),(1169,126457662529566),(1170,128656685785118),(1171,12483526717),(1175,7583785007),(1177,123159932780577),(1178,30789547065375),(1179,1080992568060010586),(1181,1035947774887977050),(1183,123157785034785),(1184,13892812833),(1186,131957100494959),(1187,113812004274351),(1190,131957100232815),(1193,1053965465556877359),(1194,1053965469784858720),(1195,123159933321309),(1197,131957301846188),(1198,1080987070167130256),(1199,563016481593032760),(1205,136351858475181),(1206,986406527706718322),(1207,563016481593065532),(1209,1058472919918108847),(1212,990912328974811250),(1215,113259361976353),(1216,136347294523422),(1217,1117021357562339383),(1219,563012083009683516),(1220,136351656124446),(1223,136349642858551),(1225,1116994974383554617),(1227,1080987069696835665),(1228,842273747041992818),(1229,563012079787966481),(1232,15772434587),(1233,1040432681274695830),(1235,15772434575),(1236,66524144861216),(1240,517946396499173414),(1243,71032730740470035249758256),(1247,126457662529583),(1251,96218677321870),(1252,32438814482449),(1253,1058473471284396146),(1254,927808051544481870),(1257,131951059410991),(1258,1117024661197946937),(1259,15033663521),(1260,972895730905194646),(1264,1053965471932342368),(1265,1040449725315760270),(1266,13960339611),(1268,842273197286178931),(1273,131953543487632),(1277,594281949282553230758308069472),(1281,4280162589091381600311),(1284,4243142982560129671199),(1293,16108011726),(1295,131951059410974),(1299,15436882126),(1303,119311374598343),(1306,968391028141899890),(1309,1053955574717079606),(1310,8264961083723387207711),(1314,1117015863091757145),(1315,876623),(1318,8486322025807343845518),(1327,30239791243289),(1329,134702725243050),(1332,1080990369439408224),(1335,1053955574985515066),(1339,9150593986729276547159),(1342,1080992565644091446),(1347,124807925784691),(1354,129207382007965),(1355,1117019165250486383),(1358,68723436552224),(1365,1085463728604979342),(1367,129758144356527),(1371,252231819058208790),(1372,8855495597511828373670),(1373,16108044518),(1375,113813212414094),(1376,14564114486),(1377,120410617757883),(1378,131957301944492),(1383,563003285842886688),(1384,8295815047965892936346706767052834),(1385,1085494515534741673),(1387,436899197539835933),(1393,129207784562863),(1394,129207784571087),(1395,842269349196734606),(1396,1121523315976364201),(1400,65892065542198983366279192),(1404,4243161012903638130719),(1405,129758144364751),(1407,126452159619183),(1408,391858252256043039),(1412,118207567044691),(1414,131956831387759),(1415,8486430115491096485970),(1417,65893172346856601891029021),(1422,1040428282691272873),(1424,129207784521915),(1426,124802355322962),(1427,842269347316768798),(1428,544983389170819097),(1429,30239925461017),(1433,15033630753),(1434,15100411934),(1442,901150),(1444,129206643695786),(1448,16107814942),(1449,127008761258150),(1454,1040455772025569327),(1457,129205234262173),(1459,563016481458577449),(1460,131955220668463),(1461,16107814959),(1462,843823),(1464,16108011550),(1465,534854176828936409132123234440),(1468,1080992565912526906),(1472,16711794735),(1477,14315123789751940145186),(1478,1040455773166624934),(1482,131951865233441),(1484,1116992772810154000),(1486,1044962122311327951),(1489,32040223946947669793529928),(1490,1121530463204868153),(1493,123157852938333),(1498,129206576603281),(1501,1058460275534569670),(1503,517963990832963606),(1506,1058448728716075162),(1509,131951059927073),(1518,102816485294234),(1524,8043325414920772313138),(1527,562982392168710161),(1529,113813011087535),(1534,69521277971263347384246304),(1536,563003285842821152),(1540,8523413693780991590574),(1541,1085495068377850032),(1543,1085496716839960746),(1544,647215),(1545,129204025663563),(1546,85767141728284),(1547,508936997617008665),(1552,16711385121),(1554,925775),(1557,128107668250740),(1564,8486511180284925698087),(1573,79170139185167),(1582,96768768688283),(1583,846779546095444138),(1584,127001244287006),(1590,8375664084311025746090),(1600,101716571013289),(1608,8855419025868774957083),(1617,5301985311),(1625,3948040130970779901981),(1629,1085466478122491934),(1637,517967839324987442),(1640,1116992767172804638),(1641,1085496716705767622),(1648,11812593830),(1651,16174022686),(1652,129208119345182),(1654,132505044115611),(1655,109412682432649),(1663,7382769695),(1669,62126165450784),(1670,436899747497443360),(1683,11812593819),(1685,62871780211568413543907354),(1687,32989308600346),(1701,124806650757288),(1707,111613048217770),(1712,128658296397871),(1721,103366643761295),(1723,9150130059342674067486),(1727,391843957598109727),(1729,517946396499173398),(1732,1008905284121591904),(1744,1022380894805778519),(1745,355810761995763743),(1749,128656685785135),(1752,126454038577185),(1754,74962256293718160435437736),(1757,4612231007314721300512),(1763,1058470169864003759),(1765,129207784661167),(1781,1117005969499996217),(1788,1053962166686457949),(1792,927843781712404495),(1800,981886981669904411),(1811,43525941701110665952231454),(1812,8855495615104014434446),(1818,119310837670039),(1819,806213056735731741),(1821,1040455771018895529),(1823,9150593984536695742522),(1827,128658296504431),(1828,1035951073422860384),(1829,126457662636143),(1830,1058472370632253615),(1831,1053968769125048378),(1832,1053968767111782428),(1844,9150666047630171045977),(1849,1117024664419237999),(1850,563013731606028347),(1853,131957167612079),(1859,16644964449),(1860,100615582834774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563448 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24740ee8191035d 0x13c09481570092 0x1fe43b285a7126e 0x4160378007020a) (w 0x13c05889730a25 0x53c094c7650b4e 0x4ce003806f0202 0x484366899b0ffd)) (q (w 0x1fe43b285a7009e 0x1c08081050266 0x7cc330410180de 0x1b5c46c82f30cc6) (w 0xac415780470ac2 0x105402781b50342 0x20641bd817f13aa 0x14943c787a90eaa))) (q (q (w 0x404037838b000e 0x264c2dd879e820b 0x85c20740b98172 0x48413682f28243) (w 0x7dc45e82b1055e 0x27c05c41218a4a 0x4ce0378101020a 0x2b041e182a106e5)) (q (w 0x53e13888e91732 0x3d403ac0750b75 0x53c03686c30d9e 0x1c1403c861880db) (w 0x34ac27080810aa2 0x2447383f5177e 0x105c4748ac102be 0x1e6066826904e2)))) (q (q (q (w 0x104c56080811b05 0x16ec3c2414f8542 0x53c004826715f2 0x4cc036804700f2) (w 0x1d942d3804f0172 0x1b6080806f020a 0x1e0c07a827100e9 0x1b43fe87f90fde)) (q (w 0x1b6080806f000e 0x1eb203ac76d0491 0xc7c1684079813e 0x1a84004409f8542) (w 0x11c1d4824f061e 0x13c08486c507aa 0x1e43bd899305ba 0x1bc080806d020a))) (q (q (w 0x7dc4e487048267 0x9c45cc80b3029f 0x85c03a407980f2 0x1d61508ac108ea) (w 0x2824059814f0d85 0x1d603c80750012 0x93c00483f51a55 0x1d942d3804f008e)) (q (w 0x4cc066807507aa 0x1b4080806f020a 0x1e608487f880eb 0x11c12787db1b05) (w 0xb7402780790d9a 0x1ff43fc878304e2 0x40403680750f3a 0x2ae2036c00700de))))) (q (q (q (q (w 0x13c0ab888502b6 0x280c02988d916d2 0x2f2c41e885908b6 0x1c3e987a90ff2) (w 0x1be036800b0012 0x178a03acc250f31 0x13c058850307be 0xfd43b285a70b4a)) (q (w 0x1b40058009000e 0x1e6003807700de 0x1d942d283df1405 0x1dc005800900ea) (w 0x1c037807900a6 0x25cc3f1406f80da 0x1d942d385a1009e 0x282203ac10b1012))) (q (q (w 0x1d403bc05311d2 0x42c0048007127e 0x1d6037806d0016 0x11637c804500b5) (w 0x4a403cc0f71796 0x1bc08180071282 0x2e52059c06d00ea 0x11607b8bcb008a)) (q (w 0x40602d80470275 0x360a082c6c50dce 0x34aa014c0530052 0x13c01483d5008e) (w 0x305408280cd0902 0x2cc0298091008a 0x2407b800707ea 0x2c08180fd020e)))) (q (q (q (w 0x1d4037838b00da 0x207408086ee8053 0x1d401487f9115e 0x1b407b810300de) (w 0x177c45c4029800e 0x116608804f0eca 0xb847348145053d 0x2514123809d0066)) (q (w 0x1143c789d511b2 0x1fe43d487d31012 0x1a440148007107a 0x13a036c029000e) (w 0x143445c406f823e 0x2514059c04f00eb 0x1e6446c81018b4e 0x30940364045808a))) (q (q (w 0x11140a285e6820b 0x91c02a88a305c2 0x2406389450bbe 0x1f243bf8deb01ea) (w 0x1b402281050fae 0x47a022c0070052 0x1c348406d8102 0xa82022c029008a)) (q (w 0x39a443840c785f2 0x2b944d383ad13c6 0x3d6404850d06c6 0xc3c024806d0875) (w 0x12c0f680091cd2 0x1ea407a8833023a 0x3d603a813a80db 0xa3c082c13f0ec9)))))) (q (q (q (q (q (w 0x1b407a810f0213 0x1b60228029000e 0xa403680df021d 0x1b406f8109000e) (w 0x1fe2036c029000e 0x1b401480f301ea 0x2e43d4406d800e 0x37c0368045000e)) (q (w 0x15473440b98052 0x228c123803b0066 0x20f4404878f13aa 0x37c0368045000e) (w 0x13a019c0290a1a 0x2e446c85a715c6 0xa428680450066 0xcc003810e8067))) (q (q (w 0x9c453e88d88173 0x1c08d82ee81eb 0x20e2084c0b900da 0x3d446c85a1056e) (w 0xcc05c81090ede 0x170a019c06d000e 0x1fbc063800914ee 0x9c43fc80df0a1a)) (q (w 0xcc3c180f30ffa 0xa4003804500da 0x11661288088067 0x1b608580df0f9e) (w 0xac04b866b046d 0x247408f85f10046 0x1a12015c15703ba 0xcc014800700da)))) (q (q (q (w 0x2d4c149817c80db 0x2e62f7850d1396 0x37c03a813b1011 0xcc0858029000e) (w 0xae023802a818f 0x24fc45387e3023a 0xa411d800b01ee 0x3ce063806d0066)) (q (w 0x3d6083875f0da9 0x43c07a802b09b9 0x1c06380f300f2 0xa411d800b01ee) (w 0x1e603680330206 0x217405c81451afd 0x23a430a85a7009e 0x37c59988a71012))) (q (q (w 0xa411d80f7000e 0x1e4029806d0216 0x2e6019800b0012 0x42c40481730fc5) (w 0x11c20540c780a6 0x2f2c37c876500b6 0x3ce081823b01ee 0x61c37b804700b5)) (q (w 0x3cc3b285a10816 0x1b403c80b9018e 0x8ec07b80070206 0x2102003c0290066) (w 0x12cc42f402982ae 0x11841d84033875e 0xcc13b865b00b7 0x12d454a870680db))))) (q (q (q (q (w 0x23343cc82450942 0x1e7c2d9804f0f5e 0x1e63b280070f32 0x137a01ec03d1089) (w 0x7f40048093148a 0x1f6440786dd029a 0x2e415a82248173 0xa60ab8029007a)) (q (w 0xf63648bef0fb1 0x1d94014804f0b66 0xdd2014c8cd00f2 0x2e631d863d0aea) (w 0xad454e81e503c6 0x1d243eb83df0fb2 0x1e4014804f0b66 0xa62db85610eca))) (q (q (w 0x1894231866510bd 0x153c2f986a480f3 0x7cc03c88630c7a 0x17f43128463126a) (w 0x1d143d085250f5e 0xedc4c9877b0f5a 0x16dc362879f0f32 0x28446140c78052)) (q (w 0x2864108793108a 0x22404684f30add 0x9c40f781f3156e 0x1d6c41286dd042e) (w 0x2e2044c5250f2a 0x1d0c36181ef03e6 0xad401485b70ac2 0x2243cd85fd018e)))) (q (q (q (w 0xa4063889d0142 0xe6c3c240898ac2 0x3ce103880c8143 0x3cc0448c110079) (w 0x188a01ec029018e 0x1342db81f902ce 0xafc15d87450f42 0x1d942c985b30f5e)) (q (w 0x264c3d785fd0a52 0xa43cc87ad0ef6 0x15840754089807a 0x328c3c988451042) (w 0x6b431d40c78fae 0x2a7415b816503f2 0x1e5415a85fd0aea 0x26c2075c7870e86))) (q (q (w 0xac415781f902c6 0x1d6c138804d0b6e 0x230c4d48459104a 0x31c60880eb04e2) (w 0xa401e804d0112 0x3cc01482510b6e 0x22014c0290112 0xf63eb845704ba)) (q (w 0x13a014c0290c9d 0x824172404d8162 0x1dec05687648113 0xa400383f90112) (w 0x7ac11989b6815b 0x2c62d283b51c02 0x1d42968e3f09bd 0x1ea41da80b1009e))))))) (q (q (q (q (q (q (w 0x1434003879f015a 0x21c1df40758052 0x3040648681011e 0xa404440878a1a) (w 0x7442b88ad08113 0x164c019816504d6 0x2a7446c838f08a2 0x1d643c98845056a)) (q (w 0x1d92047c3111042 0x40478457071e 0x1c1fc80090112 0x632780750052) (w 0x328c02782090141 0x203403a8029101e 0x600080450002 0x71c5c580871a5d))) (q (q (w 0x115c15a8279118e 0x1d243eb87d919fe 0x82402740758f96 0x2415b8deb00ea) (w 0x1e6400383f90fb2 0x1f4c080876480eb 0xa400087c900ea 0x2422b85c2810f)) (q (w 0x1f4c0438deb106a 0x43eb87c900ea 0x600380290a1a 0x2014c6fb0f51) (w 0xbea000c0070022 0x8e24e8023003a 0x37203ac64d0001 0x139406187650b4a)))) (q (q (q (w 0x21c39d87d2810f 0x1c25084bf124e 0x1d42b083510046 0x1c1b280070002) (w 0x1d61b7877e8047 0x169417e40878eca 0x4011864d0eca 0x1c008802304a2)) (q (w 0x229c46682e48003 0x42c02280010f9e 0x2403b80010f9e 0x4085800b127e) (w 0x19ea011c0070022 0x13041df83050926 0x1c54a89d70942 0x8c00089d7127e))) (q (q (w 0x139425f8a948047 0x8c003800101fa 0x30c25a80da8003 0x268c74486f68047) (w 0x1884134827d08ae 0x23142a085ab0c46 0x1882022c5fd0a26 0x12342fe8045007a)) (q (w 0x144c46281570a82 0xf66d5804f084a 0x28ec13888c30919 0x10944f08a6f007a) (w 0x20f201ec0010eca 0xf2022c8370b42 0x1d9201ec0070022 0x13a03bc00114de))))) (q (q (q (q (w 0x1fc1514089919a 0x467f8dab009e 0x41408077007a 0x291c3e7403d8c9e) (w 0x401e80778fc6 0x1d940c6848c807b 0x403b803d0002 0x251201ec0070022)) (q (w 0xf400087650c9a 0x1742003c0070022 0x9c444a403d808e 0xe6c09f407793aa) (w 0x393c3b24045808a 0x23e073878a80ff 0x392c15a896f152d 0x372c10740a18c16))) (q (q (w 0x26fc724804f0142 0x28600385110eca 0x211415a86cb0ff9 0x217a056c0110f5a) (w 0x118c22f85b706e2 0x2ec4c984a70c4a 0x1e72058c5fd0f42 0x1ebc05880c38022)) (q (w 0x2840568561000e 0x16140c1829a8163 0x2932063c69d0692 0x5840f986dd008e) (w 0x189c231854d026a 0x31c25284a30aee 0xabc15889a903c2 0x2ec3ca8271082a)))) (q (q (q (w 0x20943ad85b1009e 0x14443ff88311c22 0x2843b280ad000e 0x159c11f40c78162) (w 0x2b400380c70176 0x28400880b10142 0xacc10882da815b 0x3934406827d0de2)) (q (w 0x16c43f7804f0142 0x203c3b28007100a 0x203c15b80ad0f3e 0x28400880ad0f3e) (w 0x118c0d486228143 0x150c2fe886b08be 0x1ea43d787a5021a 0x2b63d087450f5a))) (q (q (w 0x2c64188689107d 0x2ea063ce730ec9 0x3b43c140c9800e 0x159c06dc7f10ff2) (w 0x31e00380c70192 0x1d94064c011109d 0x2b405880c701bb 0x4640508561000e)) (q (w 0x1d92050c0070142 0x2b600380a11c8e 0x1c05080e10ec9 0x31e1cd808e8163) (w 0x2b405880bb0eca 0x35c00380a100fe 0x1fe32680070142 0x213a050c75505d1)))))) (q (q (q (q (q (w 0x1a4c42b80ad9cf6 0x1c03f80b18eca 0x39e0a3887680ff 0x1f5a075c64d1009) (w 0x922079c0910c6a 0x196207ac2730456 0x2341fb807101ce 0x18ea038c0cb01ea)) (q (w 0x1e7a046c51b0a32 0x1c2065c64d0176 0x1e742c98575057e 0x32c3bd87450f42) (w 0x443d6810d0f4a 0x1cc07a40718c16 0x164c1248435057e 0x10d45848ace80e7))) (q (q (w 0x129c0398081094e 0x9843d687450f42 0x264c038877b0516 0x1eb408687a50196) (w 0x1c03f87650f5e 0x1d94003860b0186 0x9c40ba8dea80e3 0x168c0f3883e80e7)) (q (w 0x16c40278e4b1c8e 0x30e00387651062 0x1c449d807f09a5 0x1fe3b280c3000e) (w 0x3922039c073056d 0x1d94003807f0c9a 0x32e2d88bfc80ff 0x39e18689d90615)))) (q (q (q (w 0x30c06581e7009d 0x1fc003876500e2 0x83405d80c680ff 0x1d94003807f01c2) (w 0x13a03fc0710186 0x193403f40c79c9a 0x1fc056869280ff 0x1d9400380cb009e)) (q (w 0x2a5a03fc0c300e2 0x2ec72440ad8022 0x30c03f80ad00e6 0x44003876500e2) (w 0x1fc064864d00fe 0x21e2038c0070eca 0xf5c02380690c26 0x29a4724804f0406))) (q (q (w 0x193442740478b62 0x1a4326864680d3 0x123c609863e80d3 0x229c023876480e7) (w 0x3dc00383011666 0x11e038810b0016 0x5e13c8605002d 0x1c02380690ec9)) (q (w 0x1924003c0710016 0x3040de80c4808f 0x24141b2818a80d3 0xdc2038c50d15d2) (w 0xa1c336407f89d2 0x30e4b6804e815b 0x112422583fb05a5 0xa842368702818b))))) (q (q (q (q (w 0x169440440c98a4a 0x372c02740cb8f92 0x22e045879881eb 0x13c4a285df0295) (w 0x40625c80ca81fb 0x41e41e85a50fad 0x36321800d12a9 0x39a084c1970efd)) (q (w 0xc2c18c830d04b6 0x426084878a81cf 0x1bcc1a9837f12f1 0x32641680c88233) (w 0x13a08dc14b009d 0x1a2439a411d8d1e 0x4a64918764823f 0x13a099c151009d))) (q (q (w 0x644027413b833a 0x51e0ec804e828b 0x13a0a5c1dd009d 0x664027414d83be) (w 0x5460ab804e829f 0x13a0abc1c510ad 0x124027415b83aa 0x10e021804e8093)) (q (w 0x13a0a9c153009d 0x7ec027415f83fe 0x58e0c7804e82c3 0x25320b2c947009d) (w 0x24840274173838a 0x5f64e3804e82eb 0x13a0c3c907009d 0x2124027418b90ba)))) (q (q (q (w 0x63e0e28c08831b 0x13a0c8cb1d009d 0x32ec027419798be 0x67662e804e8333) (w 0x13a0d0cc81009d 0x338402741a99122 0x6d6676804e835b 0x13a0dec91d009d)) (q (w 0x23cc02741c7918a 0x756636804e83a3 0x13a0ecc771009d 0x36d402741dd95ce) (w 0x79e5f9804e83bf 0x13a0f6ce7b009d 0x147402741ef8ba6 0x7de376804e83e7))) (q (q (w 0x13a0fdc27f009d 0x371c02741fd8cfe 0x80e693804e83ff 0x13a102cbc5009d) (w 0x2b4c027420791e2 0x83e2bf804e8413 0x13a112c4f1009d 0x15f402741d783ae)) (q (w 0x8ae593804e8453 0x13a119c669009d 0x2abc02742378b92 0x90e555804e847f) (w 0x13a122c3a1009d 0x5ec02742478a16 0x93e32a804e82f7 0x13a0e9c1d3009d)))))))) (q (q (q (q (q (q (q (w 0xa8c0274251857a 0x976176804e84b7 0x13a002c005009d 0x3a4027425f8be2) (w 0x6ae0d5804e81d3 0x19da088c1c50221 0x1840274261838a 0x98e1d2804e80c3)) (q (w 0x13a132c1c50815 0xc0c02741af835e 0x73e0e7804e84cf 0x13a139c285009d) (w 0x5a402742398472 0x45608a804e82d3 0x13a006c1c50019 0x247c02740ad815a))) (q (q (w 0x12e025804e838b 0x13a007c00f009d 0xac027403d807a 0x13e00580088057) (w 0x1ce213ac9811405 0x57412142778df6 0x1d942d88115058e 0x1cd43978193114e)) (q (w 0x1c39c87250e7e 0x93439a86890252 0x28d40734115800e 0x45408f8b3481cf) (w 0x168c39c4115800e 0x1a243d2415d8e6a 0x129c05a41938f52 0x2bfc15a824d01b6)))) (q (q (q (w 0x213c0ae80110386 0x64c2b0876514d2 0x64e2dc8a9c81b7 0x70e39c84d90e7d) (w 0x1d94534810b02b9 0x45432580db02bb 0x16e42ea801281b7 0x164c1358013953a)) (q (w 0x13642b187f88487 0x18ec05180a084f3 0x69432d86b30c0e 0x23454e84ad0956) (w 0x9ac096818300e6 0x33415b821504da 0x2c3415a80dd0462 0x15843b2810d0432))) (q (q (w 0x57406d81150c2e 0x45432481150c96 0x23613782b680e7 0x1c9439880ed0e7d) (w 0x1cc00085610e72 0x4413a872c8143 0x1c943b288ed009e 0x28605080730002)) (q (w 0x93439e858d0381 0x13c22b8d768147 0x1cf42c6872f0146 0x4392864d049a) (w 0x2d72050c0a100e6 0x46a06dc43b061e 0x5bc0a1410d8a1a 0x2f605e824112d6))))) (q (q (q (q (w 0x1cc00080a119d1 0x11ec15080ca8003 0x1bc400080730eca 0x2863cf82171656) (w 0x1d940e7801116d1 0x45600086490b3e 0x22a096c8d906a1 0x3043b28201096e)) (q (w 0x256c1c186f3093a 0xd6403981cf072e 0x2da40964115822a 0x192408a801102bb) (w 0x129c0d841158002 0x5be3cf87af0f3a 0x90a0d2cccb0ffd 0x1fc4396874d0fb6))) (q (q (w 0xad412680090ff2 0x2e8c1dd885e839f 0x167c11f42158716 0xad405a81b28433) (w 0x32c10088ed044e 0x4540d9c3510eca 0x86409642278432 0x32c08588ec825b)) (q (w 0x864113812d0463 0x86614e879e825b 0xa8446a87570141 0x73c3f740a180e6) (w 0x48436e41cf8ffe 0xb6c3ad8825107e 0x1d9445b80a1039e 0x430b80730ac2)))) (q (q (q (w 0x62c10c821706aa 0x34ba090c115025a 0x229c0904227924e 0x1d92090c12d0316) (w 0x45409081b30462 0x1fe42b187388243 0xa43b285a7107e 0x1d942d38694825b)) (q (w 0x484096c12d0463 0x4560008649022a 0x852050c0a1116d 0x34340b7845508a2) (w 0x129c0c586830012 0x1e7c3d7879d0432 0x1cc2b087a10f52 0x282090c0110002))) (q (q (w 0x1a0c5dd82c7073a 0x4039831f0192 0x115410940a18022 0x33457c8667086a) (w 0x69439f83f50a0e 0x32610b88250ffe 0x33610b82db039d 0x32406682c9116d)) (q (w 0x1d9400481150a4a 0x4405081210ac2 0x33439740c980e6 0x443b280c9101e) (w 0x4b2050c0a10242 0x432480a10022 0x32610087648143 0x17ec6c185331749)))))) (q (q (q (q (q (w 0x3142f28081035a 0xd94281861b0b2a 0xdf41ca847b01ea 0x85c0a2876511da) (w 0x454050835116d6 0x2022062c0730002 0x336400880f01da 0x16943e587490025)) (q (w 0xad42c9826b0122 0x7e42f9803e8027 0x1f4c54e81350622 0x9b400987551032) (w 0xad4048859304d6 0x240d1876511da 0x158406680c9018a 0x2dac08a80a106a2))) (q (q (w 0x192405081b30142 0x161c0b540138002 0x42c47688d8807f 0x4c050c93f0962) (w 0x43248011018b 0x9cc16381da8193 0x4c08a8145114e 0x4c324812c8027)) (q (w 0x192406280c90002 0x4e000864b0002 0x1ea437d8073023a 0x47413c80f8818b) (w 0x15846308011018a 0x3d2062c0730026 0x32603980130a1a 0x4040f484d30401)))) (q (q (q (w 0x3141a880c90eca 0x1cc009856118c2 0x1ca062c0c502ba 0x3265b58013021a) (w 0x100c09e830703e9 0x4404e83930446 0x4c00580c90a1a 0x1924062824d00e6)) (q (w 0x1c4c040018002 0xb6c00889368027 0x85c09f89451236 0x1ce000876516f2) (w 0x1a5204ec64b000d 0x246a062c7e30b42 0x1d92064c0c5013a 0x19c43d340cd82e6))) (q (q (w 0x1a0a076c7a90002 0x2aea080c31f157e 0x1c39c410d8002 0x48623d82a0822b) (w 0x502096c0c50ec9 0x45400088950376 0x434000824d00ee 0x4b203bc0010d0a)) (q (w 0x1de03b81158002 0x130423f83ff085d 0x41201ec03d0c1a 0x23437b41058002) (w 0x139471b85f6811b 0x174401e860d07fe 0x1a7c54e403d858e 0x1d942d08945007a))))) (q (q (q (q (w 0x3b403b810d020a 0x64a01ec00100e6 0x168415a80011bf2 0x1dc01e808c80ef) (w 0x3b408287650b42 0x1cc2d08c610002 0x251201ec765021a 0x129c2b240738022)) (q (w 0xad4039893706f6 0x20cc3b280ed020a 0xf439c8001007a 0x4066800102b2) (w 0x1bfc52f873e807b 0x45401e40738242 0x3b40228764807b 0x11601e864b0002))) (q (q (w 0x114c2ab854b0c4d 0x4d420c81310ad6 0x14940f881890baa 0x2d9c15a8017130e) (w 0x1cc439f811f06d2 0x1cf439c87370e3e 0x3b412680071312 0x192c0008045009e)) (q (w 0x4022803d0192 0xf633e8376802f 0x2492022c0070145 0x3dc45389d7001e) (w 0x1c392400f801a 0x4126800f008a 0x19340038765002e 0x600b8649002e)))) (q (q (q (w 0x1c8c39e80bb0e5d 0x1c8a007c0070002 0x3c003800101b2 0x144c026819a802f) (w 0x5e0078001002e 0x6ec43a826904b9 0x1cbc0258009059a 0x5c39187390e7a)) (q (w 0x3e0008007001e 0x1d9200bc1ed1575 0x1e140088783016e 0x116000877b0f1e) (w 0x2fa03bc01701b2 0x1ec02e805f08fe 0x151c0d785510512 0x52c0b18257012e))) (q (q (w 0x2e34056806f037a 0x1dc02481510a26 0x1160078017008a 0x5c022811d0335) (w 0x3c4113405d8002 0x1c7405280ab00d2 0x7ec45b84690bda 0x50c12f8763000a)) (q (w 0x25c14481d7043a 0x60c0b182250032 0x6f40a581c50076 0x44025810f00de) (w 0x5c02e8151023a 0x16024800f008a 0x2aec002800b018d 0x229c01589d6801f))))))) (q (q (q (q (q (q (w 0x4029800b01ee 0x16002800f002f 0x3e325800716e1 0x2740024019800a) (w 0x52a015c0010e46 0x22f40f08a1f058e 0x1c392873f056a 0x192c00c802b02a2)) (q (w 0x4c6d0402b800a 0x2cc008872d009a 0x13c002864b000e 0x64000802b00a6) (w 0x3240038b448033 0x6401580050c96 0x140238722800b 0x1cf405d80198002))) (q (q (w 0x140038ce7000e 0xee00286490057 0x5d2022c01901b2 0x2e345a981ad0bb2) (w 0x140228513038e 0x11600c803b02a2 0x9a4023c1c10e49 0x14022800704b6)) (q (w 0x14324803b0032 0xac32680168033 0x1432480050032 0x1e2a00bc16d000b) (w 0x14000801996da 0x20bc05d80ea8057 0x5c00287650b62 0x44396402b8056)))) (q (q (q (w 0x11637d80048077 0x1cb439f80131ce9 0x33a4392872f0022 0x1ce432680070056) (w 0x1cda009c007008a 0x14009802b8cae 0x13643ca4013800e 0x43c780530ef6)) (q (w 0x19240094045800a 0xa40024045808a 0xa449780048053 0x20fc2b387f88097) (w 0xa4008804b1012 0xb7c00280290386 0x192c0098045002e 0x24bc40440178026))) (q (q (w 0x5c49f80050216 0x1cbc2d384ea8053 0x24cc00280290e72 0x4c32580170022) (w 0x5c0668004802f 0x1cba002c0130c92 0x21a009c0071d0e 0x22a00bc0050002)) (q (w 0xa6002884f00d6 0x9ec068836502d1 0x1d5440c8023045a 0x213c14781e90052) (w 0x80404588ed0196 0x4c00b80ad0eca 0x1c40f44013800a 0x22c476884f051e))))) (q (q (q (q (w 0x5c32787650402 0x145b580050026 0x3c009c0050d0a 0x1cec15a873e801f) (w 0x439187390e4a 0x4c325800f000e 0x1c0028b50801f 0x5e32588088027)) (q (w 0x1405040238d16 0x3e009864b001e 0x4e00280070251 0x400380890e45) (w 0x143948c11001e 0x11a014c0070026 0x6640d640458856 0x54400780930472))) (q (q (w 0xedc1b980010e46 0x1ca439e864d0e5e 0x3c01486bf000a 0x1c0228013000e) (w 0x11660887288053 0x1c0148005800a 0x92c044800e8053 0x1c391800f0026)) (q (w 0x1c00280290002 0x16a000c00f0c92 0x91400040058066 0x3e11a8000800f) (w 0x2009c18d0001 0x67c0004029843e 0x11e06a80008067 0x2025c0d30001)))) (q (q (q (w 0xa94000404d819e 0x176154800080b7 0x202fc2ab0001 0x53c00040698442) (w 0x1be162800080d7 0x2038c1650001 0x240c00040778c8a 0x21e531800080f7)) (q (w 0x2044cb630001 0x2b0c000408b830e 0x24e4238000811b 0x204bc1970001) (w 0x9c000409d8352 0x28626b8000804f 0x2051cd570001 0x21f400040a590ca))) (q (q (w 0x2b60e880008157 0x2059c1d50001 0x7dc00040b783ba 0xde01b8000817f) (w 0x2063cb210001 0x7fc00040c99332 0x3461028000819f 0x2069c53d0001)) (q (w 0xe400040d5840e 0x26e04d80008073 0x206cc20f0001 0x8a4000407d80fa) (w 0x3b64f4800081d7 0x2078cbab0001 0x8ac0004105832a 0x43e6b98000821b)))))) (q (q (q (q (q (w 0x208ac2470001 0x5ec000411d87e2 0x4a61278000823f 0x2096cbdd0001) (w 0x944000413183a6 0x3a60748000826b 0x2072c0e50001 0x184000406780ce)) (q (w 0x4f633a800080c3 0x2028c0510001 0xd74000414184c6 0x52e1058000828b) (w 0x2032c0650001 0x5f40a140018152 0x1f2013c0270153 0x20ba099c2870266))) (q (q (w 0x239c22b873d01e6 0x15ca079c009161e 0x3847238e510bfa 0x3b402580d70eca) (w 0x1bc206bc00f00d6 0x2ca4079833b017a 0x134466885dd01c6 0xffc605859d0616)) (q (w 0x264046849d07e6 0x1c06180210012 0x7f40b88129055a 0x51c0ce809703b6) (w 0x36401482370286 0x3a4035800f01ae 0x7cc453408d81ba 0x6aa04bcb3313ae)))) (q (q (q (w 0x25c04640d7847a 0x192406e408d81ba 0x144407a408d811a 0x25e023813b0192) (w 0x1d9407080bb0419 0x23404b86490177 0x9c401c408d81ba 0x25e0038a1a8073)) (q (w 0x1c08480390669 0x229a06cc0970c92 0x25c09d80d9024a 0x23e047876481b3) (w 0x384138806b006d 0x36404780d90eca 0x35c45380970c92 0x187406c809701d2))) (q (q (w 0x144408d403781b2 0x3240f7864e811f 0x2ec01b813b011e 0x192408a408f806e) (w 0x2da04bc5111576 0x192404b40b7858e 0xa0c03e4097811e 0x4cc0b1815b0286)) (q (w 0x4ec09e83ee8177 0x35632480d50136 0x304156895709d9 0x1ac06480a5027a) (w 0x354287807707e6 0x192404d838b011a 0x35601b808f012e 0x139406082ad0a11))))) (q (q (q (q (w 0x344052813d00ca 0x1dda032c0690276 0xfcc0b180c901e2 0x201c04980771b12) (w 0x3543f780650a1e 0x25c04d8133011a 0x182032c037011e 0x2c4eb811d009a)) (q (w 0x23c099809700ca 0x126a01bc08d006e 0x9a030c4bb07fe 0x5c40a34027825a) (w 0x1c513406582ee 0x13411d4007806e 0x1e34523877e80ef 0x32428889a6811b))) (q (q (w 0x14609d800700a2 0x8ec15684a90405 0x2684288804d014a 0x1e028813b000e) (w 0x1460af81610141 0xdc32680071575 0xde035805e800f 0x1d92047cb130f29)) (q (w 0x6e4038809781fa 0x286009806b00ba 0x193c1a689a900b1 0x2840a1819103c2) (w 0x4c402e80370052 0x1c0358013004e 0x45c51781ca80b3 0x194119815f09aa)))) (q (q (q (w 0x50c0a981910342 0x3dc005823b00de 0x4c014805d00b2 0x2e003803700d6) (w 0xde41b8a470fad 0x24340bc8085014d 0x1274004809907e6 0x15e02b80c3093e)) (q (w 0x1dfc3c18cb30f09 0x15c66884590f1a 0x139409280710042 0x6fc03786030476) (w 0xab40a182370262 0x82402e812d004e 0x2c009864d00d6 0x17fc49b400b800e))) (q (q (w 0x15e2728765027e 0x28c1198a870755 0x38a202cc0cf021e 0x1960ce81b9003a) (w 0xab42728459011d 0x4d4023804d00b2 0x2a038c06b0016 0xe4083408f808e)) (q (w 0xe6038876500ea 0xb2c004804d00ad 0x144c00580c1000e 0xe4342808f0072) (w 0xe40f7800a8073 0x1d61088be880e3 0xe601c81b50015 0x23e035819d0015))))))))) (q (q (q (q (q (q (q (w 0x78404689a9006d 0xde0388039011e 0x134089871b0219 0x193a01bc0370016) (w 0x21c2fa8537115a 0xb1c0a680a90052 0x105c1244039816e 0x2f41088a7d0062)) (q (w 0x2404c80ad0eca 0x2a427f84fd19de 0x27940f389e3029a 0x193c012801d03b2) (w 0x2c01c808f13e6 0x1c01b806700d6 0x16a018c037012e 0x6c0a18029036e))) (q (q (w 0xc4104808f03c2 0x1dc0358037000e 0x9ea005c00b006e 0x23b2018c1df1c76) (w 0x140407b8765118e 0x22c327895b158a 0x17ac26a8e350042 0x17415681b91a96)) (q (w 0x51c02889f303c2 0x27409d811f0466 0x2c0a880310a26 0x144c04e801d000e) (w 0x1c005803102a2 0x1a4035811e806f 0x1c0058031006e 0x75c05985d68063)))) (q (q (q (w 0x1ac0a380eb0036 0x1c005803102a2 0x187c1a780948017 0x1cbc71387368037) (w 0xc639c873f143e 0x6e00d80570011 0x4c035806500b1 0xdc289801a806f)) (q (w 0x304003804d008e 0x2d43e9401b8026 0x80406580ff0582 0x255c5a8876503d2) (w 0x11c026864b09ca 0x6e00580130036 0xde05b82c70151 0x2c00d804d1841))) (q (q (w 0x21cc1c440138026 0x17b43198a2f079e 0x7ec01685590342 0x17403780d30b36) (w 0x10c1f680150042 0x9c02f80490c96 0x1243424015800e 0x1c035802700ce)) (q (w 0x74054401b8026 0x9e03780be8043 0x28f2016c01d0201 0x18b45b988cb0282) (w 0x14dc67788270c56 0xc40f383ad12ba 0x11c01289e501e2 0x9c093802d0466))))) (q (q (q (q (w 0x192c01b8021026e 0x1c00980670016 0x27ea016c06b0036 0x265c02380f110be) (w 0x192c010819d02c2 0x6c00380670016 0x4c01680fd00d6 0x15b428181fa8043)) (q (w 0x5401381830286 0x8c2c4804d000e 0x8ec06287e3060a 0x19c005864b0042) (w 0x13b200ac0070026 0x53415685370756 0x9400e807b01e2 0x1c325806b008e))) (q (q (w 0x3041f980290126 0x2c00a801b0156 0x1924003801300ce 0x192c59940138016) (w 0x784144826905e6 0xa0c13380bb028e 0x4c0a8800b00fa 0x2e0978007800e)) (q (w 0x188c31283310079 0x1a009c27108b2 0x724129401596da 0x4c0b382f28037) (w 0x20bc2fe82710c46 0x20443a885b70c92 0x17f4009401d9062 0x1c5b6801c8027)))) (q (q (q (w 0x1c0b680070032 0x6e00d8934803b 0x4a010cb6b000d 0x1d243e582d903ca) (w 0x16cc3ec8deb0fae 0x149400386490eca 0x4e01085b7003a 0x1a011cb81000d)) (q (w 0x3e400340258436 0x297c1e589d2804f 0x48434186f91776 0x217a014c007063e) (w 0x129c228848b06d6 0x2c041958017005b 0x443fc83f5177e 0x5fc01480090122))) (q (q (w 0x15843b285a71032 0x334013838b000e 0x5e00e8013000e 0x21141378ad70005) (w 0x1d6c14a87ff101e 0x257c37e4003889e 0xc344c7801b0106 0x1924227800319a6)) (q (w 0x10cc04f831f0542 0x4c00b8765000e 0x18c4224003803a 0x23a400d40278246) (w 0xfd4580832b005a 0x2bc28a802714ee 0x6a013c0090122 0x1934013402984e2)))))) (q (q (q (q (q (w 0x1d9400186490022 0x5c2b0838b000e 0x260c00d40038026 0x244013c7650b5a) (w 0x5c3248026805b 0x144c0c780090122 0x1c00e80130006 0x5e13b80068007)) (q (w 0x4400940278006 0x1cf44c486248063 0xa84324844f1302 0x9c0018013003a) (w 0x36ec324873c8027 0x1cac013873f0e5e 0xc018872d0026 0x1dfa001c0270c9a))) (q (q (w 0xc00380139822 0xc07d8006804f 0x1e0c6dd833e8063 0x243ca87850022) (w 0xc43268ac10542 0xe00e8003004e 0x76156808911b9 0x9e143815500f9)) (q (w 0x794036867d0b25 0x1a002c00503c6 0x117c03f40319822 0xb9c312807908c6) (w 0xde0f181e50172 0x1c01b801d118d 0x27343a487cb0b6e 0xc43ec80230fae)))) (q (q (q (w 0x1c10d80210ac2 0x76010803101de 0x7600e8045000d 0x1a0c489801f1691) (w 0x7e00e831f0202 0x10d464880d30111 0x1fe425387e707ea 0x20fc32588090022)) (q (w 0x169c00e8173003e 0xc0138765000e 0x19240ab40038c92 0xe00387650006) (w 0x144400fc363018d 0x7404f864e8047 0x1c0ab81730006 0x216459240278eca))) (q (q (w 0x443fc83f50296 0x5cc41e80270fce 0x1d942d38003003a 0x303c4894027800e) (w 0x9c18f83630066 0x8e00e8023003a 0x2e7415085fd1855 0x144c6b088371072)) (q (w 0x16b4001801d0046 0x6c2011c0070eca 0x1b6c60083bd1746 0x343422884550a5e) (w 0x211440684c70ffa 0x16b4001838b1042 0x24013864d000e 0x743b280230022))))) (q (q (q (q (w 0x279403a805e8063 0x7c2c085030b9e 0x4401883630066 0x7401180270012) (w 0x36ec32689528063 0x1f9441c80110fee 0x9c0118031106e 0x1c00187650b5a)) (q (w 0x4600b8003803a 0x113c186842b0c49 0x1cf418f82a119a6 0x1cac6dd803a802f) (w 0x1cfc4c0872f002e 0x44324864d0e7a 0x1cd2008c01d0006 0xc003801116da))) (q (q (w 0x1c001802a8023 0x304401740038022 0x4600380210006 0x5e0018231000d) (w 0x5cc5e583d51769 0xc00387650b4e 0x3200bc0170022 0x92c00387650a5e)) (q (w 0x193400180170022 0x25402a4003802e 0x1c28680da8023 0x26a00bc0090006) (w 0x1c001801d9822 0x20fc00289348043 0x1f4c37c88190eaa 0x180a002cd0b1012)))) (q (q (q (w 0x60c0d3822f007e 0x368c0e688c70256 0x7ac29280030082 0x9bc3bf4023800e) (w 0x8c24240278dd6 0x1c5b48005004e 0x1924599800319d2 0x117400b40058c2e)) (q (w 0xc0088085000a 0x4e46518006800b 0x460018ce9000e 0x39434085ef05ed) (w 0x8ec08b804b097e 0xc06f850d01ee 0x5c3268010802f 0x1a002c0050c96))) (q (q (w 0x8400280118522 0x19240a24005804a 0xc0a240218006 0x14341b280c68047) (w 0x2bc437840258006 0x464239807314be 0xa8422780030d06 0x11cc1c5809b0612)) (q (w 0x113c00186830232 0x305c39140278542 0x40f580270dc2 0x141c5809b000e) (w 0x9bc00d40018006 0x3ec3b285a70df2 0x4042800719d2 0xc002838b0136))))))) (q (q (q (q (q (w 0x1e32000c007019a 0x2013c5ad0036 0x632480b10c92 0x6a015c50d003d) (w 0x1bdc3c6801b8106 0xc1c5809b04c2 0x9a017c0070b5a 0x1d9401780850056)) (q (w 0x26c0008417000e 0x9e00180050716 0x9c015c1111689 0x1bd2013c003000e) (w 0x1d942d8878b0036 0x40138417000e 0xc002838b0136 0xc01580068003))) (q (q (w 0x1bda000c0010037 0x2ccc00380170cae 0x36c200bc0010206 0x13c0038017030a) (w 0x2ccc325841700a6 0x141c5809b0002 0xc003802b0006 0x1626180e48003)) (q (w 0x3a00bc8e91afd 0x8c0b6400f804a 0x963248023800e 0x8442aa82551395) (w 0x111401a85f90286 0x1c02a808116ba 0x9e001850d020a 0x9c0048ca30629)))) (q (q (q (w 0x94011800f000e 0x143400f80070026 0x4600880138006 0x1c2d88029105d) (w 0xf242c88afa803f 0x1d9400f808101ce 0x1c00c80030002 0x4401280130046)) (q (w 0x2400a82588023 0x9400780130022 0xc003801d0036 0x1c13287648023) (w 0x44007864d0006 0x46010864e801f 0x1f22009c6490d29 0x443b285b30a5e))) (q (q (w 0x3c08588a7000e 0x4434483008023 0x5c0078013001e 0x1c08580111872) (w 0xac007804f00a6 0x4f2008c003000e 0xd12009c0030066 0x1fa44bf8c4b070e)) (q (w 0xcf419983ad0882 0xecc1af830b059e 0x12c00286a300c2 0x13c07b8007097e) (w 0x8ec00080130022 0x1852002c003001e 0x1934002800704ca 0x8ec00980530022))))) (q (q (q (w 0x602002c00f0006 0x1ce439e81490a86 0x140888ce90e6a 0x14c008864d004a) (w 0x1c007823b0026 0x33400340058006 0x460028649001f 0x22007c005001d)) (q (w 0x1410d4009805a 0x195c3c64013800e 0xc7c2378312802b 0x3c00080130542) (w 0x1400880070012 0x60028007002a 0x6c00080050015 0x60038003003a))) (q (w 0x14003800d0ce5 0x193406640018002 0x380050002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h59 h61 h67 h69 h79 h95 h96 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2563448 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4133,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1215,Z2102,Z2971⟩,⟨Z512,Z1423,Z2267,Z3633⟩,⟨Z782,(R u98 Z1735 98),(R Z2483 u111 111),(R Z3940 u79 79)⟩,⟨Z1021,(R u98 Z1943 98),(R (R Z2750 u119 119) u125 125),Z4039⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4149,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1274,(R u98 Z2151 98),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z593,Z1490,Z2329,Z3774⟩,⟨Z818,(R (R Z1794 u67 67) u97 97),(R u98 (R u82 Z2586 82) 98),(R Z3963 u79 79)⟩,⟨(R Z1071 u81 81),Z1997,(R u63 Z2808 63),Z4057⟩⟩,⟨⟨⟨Z320,Z4165,Z320,Z320⟩,(R u82 Z1328 82),Z2200,(R u63 Z3244 63)⟩,⟨Z618,(R u32 Z1516 32),Z2362,Z3900⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),Z2647,Z3981⟩,⟨(R u82 Z1121 82),Z2029,Z2875,Z4099⟩⟩,⟨⟨Z400,(R (R Z1390 u95 95) u123 123),Z2236,Z3489⟩,⟨Z707,(R u63 Z1573 63),(R u63 Z2399 63),(R Z3919 u79 79)⟩,⟨Z970,(R u69 Z1893 69),Z2700,Z4020⟩,⟨Z1182,Z2055,Z2922,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4137,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1230 u96 96),(R (R Z2116 u73 73) u97 97),Z2990⟩,⟨Z524,Z1430,Z2283,Z3651⟩,⟨Z786,(R u98 Z1740 98),Z2512,Z3949⟩,⟨(R Z1046 u5 5),Z1955,Z2755,Z4043⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4153,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u18 Z1290 18),(R u98 Z2160 98),(R u128 Z3108 128)⟩,⟨Z597,(R (R Z1497 u95 95) u125 125),Z2333,Z3813⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1800 34),(R (R Z2615 u59 59) u179 179),(R Z3969 u79 79)⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R u63 Z2817 63),Z4061⟩⟩,⟨⟨(R u69 Z342 69),(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z630,(R (R Z1549 u96 96) u126 126),(R Z2376 u126 126),Z3906⟩,⟨Z935,Z1852,Z2656,Z3993⟩,⟨Z1136,Z2040,(R (R Z2883 u64 64) u184 184),Z4105⟩⟩,⟨⟨Z404,Z1394,Z2245,Z3496⟩,⟨Z718,(R u32 Z1618 32),Z2446,Z3926⟩,⟨(R u18 Z984 18),Z1905,Z2712,Z4025⟩,⟨(R u32 Z1190 32),Z2059,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4141,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1235,(R u34 Z2125 34),Z3001⟩,⟨Z531,(R Z1446 u96 96),(R (R Z2302 u61 61) u173 173),Z3670⟩,⟨Z790,Z1751,(R (R Z2538 u81 81) u97 97),Z3954⟩,⟨Z1053,Z1970,Z2782,Z4047⟩⟩,⟨⟨⟨(R u69 Z281 69),(R Z4157 u126 126),(R u69 Z281 69),(R u69 Z281 69)⟩,(R u18 Z1302 18),Z2170,Z3117⟩,⟨Z606,(R u32 Z1502 32),Z2341,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),Z2623,(R Z3973 u79 79)⟩,⟨(R u18 Z1094 18),Z2016,(R u63 Z2824 63),Z4079⟩⟩,⟨⟨(R Z378 u136 136),(R (R Z1364 u59 59) u155 155),Z2224,Z3317⟩,⟨(R u69 Z653 69),(R u63 (R u32 Z1560 32) 63),(R Z2381 u126 126),Z3911⟩,⟨Z948,(R Z1877 u5 5),Z2671,Z4005⟩,⟨(R Z1155 u151 151),Z2044,(R u128 Z2900 128),Z4109⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1401 32),Z2254,Z3521⟩,⟨Z722,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3931⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),(R (R Z2726 u61 61) u181 181),Z4029⟩,⟨(R u32 Z1197 32),Z2063,Z2958,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4145,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1260,(R u34 Z2134 34),Z3085⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R Z1471 u61 61) u157 157),(R Z2324 u111 111),Z3756⟩,⟨(R u32 Z796 32),Z1777,(R u34 (R u18 Z2560 18) 34),Z3958⟩,⟨(R u69 Z1063 69),(R Z1984 u167 167),(R Z2800 u126 126),Z4053⟩⟩,⟨⟨⟨Z300,(R Z4161 u126 126),Z300,Z300⟩,(R u82 Z1319 82),(R (R Z2193 u59 59) u171 171),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z614,Z1510,Z2349,Z3868⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R (R Z2641 u119 119) u123 123),(R Z3977 u79 79)⟩,⟨(R u82 Z1113 82),Z2021,Z2863,Z4091⟩⟩,⟨⟨Z386,Z1370,Z2230,Z3327⟩,⟨Z671,(R u63 Z1568 63),(R u63 Z2392 63),Z3915⟩,⟨(R (R Z964 u67 67) u81 81),Z1886,Z2682,Z4013⟩,⟨(R (R Z1177 u95 95) u119 119),Z2051,Z2904,(R Z4113 u126 126)⟩⟩,⟨⟨Z498,(R u32 Z1407 32),Z2258,Z3560⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u128 Z2475 128),Z3936⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z2745,(R Z4033 u126 126)⟩,⟨Z1205,Z2089,(R (R Z2964 u123 123) u125 125),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,(R (R Z2112 u73 73) u97 97),Z2977⟩,⟨Z518,Z1424,Z2270,Z3635⟩,⟨(R u32 Z783 32),(R u98 Z1736 98),Z2488,Z3943⟩,⟨Z1023,(R u98 Z1948 98),(R Z2751 u125 125),Z4040⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4150,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1282 u73 73) u81 81),(R u98 Z2152 98),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z594,(R Z1494 u95 95),Z2330,Z3794⟩,⟨Z821,(R (R Z1795 u67 67) u97 97),(R u98 (R u82 Z2587 82) 98),(R Z3964 u79 79)⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),(R u63 Z2811 63),Z4058⟩⟩,⟨⟨⟨(R u69 Z329 69),(R Z4166 u126 126),(R u69 Z329 69),(R u69 Z329 69)⟩,(R u82 Z1329 82),Z2205,(R u63 Z3245 63)⟩,⟨Z621,Z1532,Z2364,Z3901⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1840 98),Z2652,Z3983⟩,⟨Z1126,Z2031,Z2878,(R Z4101 u126 126)⟩⟩,⟨⟨Z401,(R Z1391 u123 123),Z2240,Z3491⟩,⟨Z713,(R u32 Z1607 32),(R u63 Z2401 63),Z3922⟩,⟨(R u18 Z971 18),(R u69 Z1894 69),Z2701,Z4022⟩,⟨(R u32 Z1184 32),Z2056,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4118⟩⟩⟩,⟨⟨⟨⟨Z184,Z4138,Z184,Z184⟩,(R Z1232 u96 96),Z2117,Z2991⟩,⟨Z525,Z1440,(R (R Z2297 u61 61) u173 173),Z3661⟩,⟨(R u32 Z787 32),(R u98 Z1742 98),Z2513,Z3950⟩,⟨(R Z1048 u5 5),Z1958,Z2767,Z4044⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4154,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u18 Z1293 18),(R u98 Z2161 98),(R u128 Z3109 128)⟩,⟨Z598,(R (R Z1499 u95 95) u125 125),Z2335,Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),(R (R Z2616 u59 59) u179 179),(R Z3970 u79 79)⟩,⟨(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),(R u63 Z2820 63),Z4062⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1337,(R (R Z2221 u111 111) u123 123),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z631,(R (R Z1550 u96 96) u126 126),(R Z2378 u126 126),Z3907⟩,⟨Z937,Z1866,Z2664,Z3995⟩,⟨(R Z1151 u151 151),Z2041,(R (R Z2884 u64 64) u184 184),Z4106⟩⟩,⟨⟨Z405,(R u32 Z1395 32),Z2250,Z3498⟩,⟨Z719,(R u32 Z1623 32),Z2450,Z3928⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R (R Z2721 u61 61) u181 181),Z4026⟩,⟨(R u32 Z1191 32),Z2060,Z2946,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4142,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1236,(R u34 Z2128 34),(R Z3016 u126 126)⟩,⟨Z548,Z1447,Z2307,Z3691⟩,⟨(R u32 Z791 32),Z1752,(R (R Z2539 u81 81) u97 97),Z3955⟩,⟨(R u69 Z1057 69),(R Z1979 u167 167),Z2783,Z4048⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4158,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u18 Z1303 18),Z2175,(R Z3121 u123 123)⟩,⟨Z607,(R u32 Z1503 32),Z2343,Z3849⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),Z2624,(R Z3974 u79 79)⟩,⟨(R u82 Z1103 82),Z2017,(R u63 Z2826 63),Z4081⟩⟩,⟨⟨Z380,(R (R Z1366 u59 59) u155 155),Z2226,Z3318⟩,⟨Z654,(R u63 (R u32 Z1562 32) 63),(R u63 Z2385 63),Z3912⟩,⟨Z950,Z1880,Z2679,Z4007⟩,⟨Z1161,Z2045,Z2901,Z4110⟩⟩,⟨⟨(R u1 Z426 1),Z1403,Z2255,Z3525⟩,⟨Z723,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R Z2460 u64 64) u176 176),Z3933⟩,⟨(R u82 Z1000 82),(R u34 Z1918 34),Z2732,Z4030⟩,⟨(R u32 Z1199 32),Z2064,(R (R Z2959 u123 123) u125 125),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4146,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1262,(R u34 Z2137 34),Z3086⟩,⟨Z565,(R (R Z1473 u61 61) u157 157),(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨(R u32 Z797 32),Z1778,(R u34 (R u18 Z2561 18) 34),Z3959⟩,⟨Z1064,Z1985,(R Z2801 u126 126),Z4054⟩⟩,⟨⟨⟨Z308,Z4162,Z308,Z308⟩,(R u82 Z1322 82),(R (R Z2195 u59 59) u171 171),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z615,(R u32 Z1513 32),Z2356,Z3895⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123),(R Z3978 u79 79)⟩,⟨(R u82 Z1115 82),Z2025,Z2869,Z4093⟩⟩,⟨⟨Z392,Z1375,Z2231,Z3328⟩,⟨(R Z694 u142 142),(R u63 Z1569 63),(R u63 Z2394 63),Z3916⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1887 69),Z2696,(R Z4015 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2052,(R u128 Z2905 128),Z4114⟩⟩,⟨⟨Z501,(R u32 Z1412 32),Z2259,Z3582⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R u128 Z2477 128),Z3937⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),(R (R Z2747 u119 119) u125 125),Z4034⟩,⟨Z1211,Z2091,Z2965,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4135,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,(R (R Z2114 u73 73) u97 97),Z2978⟩,⟨Z519,Z1428,Z2275,Z3639⟩,⟨Z784,(R u98 Z1737 98),Z2499,Z3944⟩,⟨Z1038,(R u98 Z1949 98),(R (R Z2752 u119 119) u125 125),Z4041⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z4151 u126 126),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R (R Z1285 u73 73) u81 81),(R u98 Z2154 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z595,(R (R Z1495 u95 95) u125 125),Z2331,Z3799⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z1796 u67 67) u97 97),Z2594,(R Z3965 u79 79)⟩,⟨(R u18 Z1077 18),(R Z2006 u111 111),(R u63 Z2814 63),Z4059⟩⟩,⟨⟨⟨(R u69 Z330 69),(R Z4167 u126 126),(R u69 Z330 69),(R u69 Z330 69)⟩,(R u82 Z1331 82),Z2211,(R u63 Z3246 63)⟩,⟨Z622,Z1534,Z2368,Z3902⟩,⟨Z917,(R u98 Z1841 98),Z2654,Z3985⟩,⟨Z1129,Z2033,(R (R Z2880 u64 64) u184 184),Z4103⟩⟩,⟨⟨Z402,(R (R Z1392 u95 95) u123 123),Z2241,Z3493⟩,⟨Z716,(R u32 Z1614 32),(R u63 Z2402 63),Z3923⟩,⟨(R u18 Z981 18),(R u69 Z1898 69),Z2703,Z4023⟩,⟨(R u32 Z1187 32),Z2057,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4119⟩⟩⟩,⟨⟨⟨⟨Z185,Z4139,Z185,Z185⟩,(R Z1233 u96 96),(R u34 Z2119 34),Z2994⟩,⟨Z529,(R Z1441 u96 96),(R (R Z2299 u61 61) u173 173),Z3663⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2525,Z3951⟩,⟨Z1051,Z1961,Z2768,Z4045⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4155,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u18 Z1297 18),(R u98 Z2163 98),(R u128 Z3110 128)⟩,⟨Z599,Z1500,Z2337,Z3820⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R (R Z2619 u59 59) u179 179),(R Z3971 u79 79)⟩,⟨(R u18 Z1089 18),Z2011,(R u63 Z2821 63),Z4063⟩⟩,⟨⟨Z353,Z1341,(R (R Z2222 u111 111) u123 123),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z634,(R (R Z1552 u96 96) u126 126),(R Z2379 u126 126),Z3908⟩,⟨Z938,(R Z1874 u5 5),Z2665,Z3997⟩,⟨(R Z1153 u151 151),Z2042,(R u128 Z2896 128),Z4107⟩⟩,⟨⟨(R u1 Z414 1),(R u32 Z1399 32),Z2252,Z3500⟩,⟨Z720,(R (R (R u32 Z1628 32) u64 64) u160 160),(R (R Z2456 u64 64) u176 176),Z3929⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),(R (R Z2722 u61 61) u181 181),Z4027⟩,⟨Z1192,Z2061,Z2947,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4143,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1242,(R u34 Z2131 34),(R Z3017 u126 126)⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z1469 u61 61) u157 157),Z2311,Z3697⟩,⟨(R u32 Z793 32),Z1763,(R u34 (R u18 Z2551 18) 34),Z3956⟩,⟨Z1058,(R Z1982 u167 167),Z2789,(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,(R u18 Z1306 18),Z2183,Z3195⟩,⟨Z612,(R u32 Z1504 32),Z2345,Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2630,(R Z3975 u79 79)⟩,⟨(R u82 Z1107 82),Z2019,Z2829,Z4083⟩⟩,⟨⟨Z383,(R (R Z1367 u59 59) u155 155),Z2228,Z3324⟩,⟨(R u69 Z664 69),(R u63 (R u32 Z1563 32) 63),(R u63 Z2388 63),Z3913⟩,⟨Z952,Z1881,Z2680,Z4009⟩,⟨Z1167,Z2046,(R u128 Z2902 128),Z4111⟩⟩,⟨⟨(R Z484 u2 2),Z1404,Z2256,Z3546⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2472,Z3934⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2733,Z4031⟩,⟨(R u32 Z1200 32),Z2076,(R (R Z2960 u123 123) u125 125),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4147,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1265,(R u98 Z2145 98),Z3087⟩,⟨(R Z588 u140 140),Z1478,(R (R Z2326 u111 111) u125 125),Z3769⟩,⟨Z814,Z1780,(R u98 (R u82 Z2577 82) 98),(R Z3960 u126 126)⟩,⟨(R u69 Z1065 69),Z1988,(R Z2804 u126 126),Z4055⟩⟩,⟨⟨⟨Z309,Z4163,Z309,Z309⟩,(R u82 Z1323 82),(R (R Z2196 u59 59) u171 171),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z616,(R u32 Z1514 32),Z2357,Z3896⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R (R Z2645 u119 119) u123 123),(R Z3979 u79 79)⟩,⟨(R u82 Z1119 82),Z2026,Z2871,Z4095⟩⟩,⟨⟨Z398,Z1381,Z2233,Z3412⟩,⟨(R Z695 u142 142),(R u63 Z1571 63),(R u63 Z2396 63),(R Z3917 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1888 69),Z2697,Z4017⟩,⟨(R (R Z1180 u95 95) u119 119),Z2053,(R Z2908 u119 119),Z4115⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 Z1413 32),Z2262,Z3613⟩,⟨(R u32 Z780 32),(R u34 Z1714 34),(R u128 Z2478 128),Z3938⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),(R (R Z2748 u119 119) u125 125),Z4036⟩,⟨Z1212,Z2093,Z2966,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1227,(R (R Z2115 u73 73) u97 97),Z2989⟩,⟨Z522,Z1429,Z2276,Z3641⟩,⟨(R u32 Z785 32),(R u98 Z1739 98),Z2511,Z3945⟩,⟨(R Z1044 u5 5),(R u98 Z1950 98),Z2753,Z4042⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4152 u126 126),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R (R Z1286 u73 73) u81 81),(R u98 Z2157 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z596,(R (R Z1496 u95 95) u125 125),Z2332,Z3800⟩,⟨(R (R Z827 u79 79) u96 96),Z1799,Z2595,(R Z3967 u79 79)⟩,⟨(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),(R u63 Z2815 63),Z4060⟩⟩,⟨⟨Z336,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),(R (R (R u63 (R (R Z3247 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z628,(R (R Z1548 u96 96) u126 126),Z2370,Z3904⟩,⟨Z926,Z1850,Z2655,Z3989⟩,⟨Z1133,Z2039,(R (R Z2881 u64 64) u184 184),Z4104⟩⟩,⟨⟨Z403,(R (R Z1393 u95 95) u123 123),Z2242,Z3495⟩,⟨Z717,(R u32 Z1617 32),Z2435,Z3924⟩,⟨(R u18 Z983 18),(R Z1899 u97 97),Z2706,Z4024⟩,⟨Z1189,Z2058,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4120⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4140 u126 126),Z187,Z187⟩,(R Z1234 u96 96),(R u34 Z2122 34),Z2995⟩,⟨Z530,(R Z1442 u96 96),(R (R Z2300 u61 61) u173 173),Z3665⟩,⟨(R u32 Z789 32),Z1746,(R (R Z2537 u81 81) u97 97),Z3952⟩,⟨(R u69 Z1052 69),Z1964,Z2776,Z4046⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4156,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u18 Z1299 18),Z2166,Z3113⟩,⟨Z600,(R u32 Z1501 32),Z2339,Z3821⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R (R Z2620 u59 59) u179 179),(R Z3972 u79 79)⟩,⟨(R u18 Z1093 18),Z2013,(R u63 Z2823 63),(R Z4064 u126 126)⟩⟩,⟨⟨(R Z377 u136 136),(R (R Z1363 u59 59) u155 155),Z2223,(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨(R u69 Z652 69),(R u63 (R u32 Z1557 32) 63),(R Z2380 u126 126),Z3909⟩,⟨Z940,(R Z1875 u5 5),Z2670,Z3999⟩,⟨(R Z1154 u151 151),Z2043,(R u128 Z2899 128),Z4108⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1400 32),Z2253,Z3517⟩,⟨Z721,(R (R (R u32 Z1629 32) u64 64) u160 160),(R (R Z2458 u64 64) u176 176),Z3930⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R (R Z2724 u61 61) u181 181),Z4028⟩,⟨(R u32 Z1196 32),Z2062,Z2948,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4144,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1248,(R u34 Z2132 34),Z3071⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z1470 u61 61) u157 157),(R (R Z2323 u111 111) u125 125),Z3732⟩,⟨(R u32 Z794 32),Z1768,(R u34 (R u18 Z2557 18) 34),Z3957⟩,⟨(R u69 Z1059 69),(R Z1983 u167 167),Z2795,Z4051⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,(R u82 Z1316 82),(R (R Z2191 u59 59) u171 171),Z3197⟩,⟨Z613,Z1507,Z2348,Z3866⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2636,(R Z3976 u79 79)⟩,⟨(R u82 Z1109 82),Z2020,Z2859,Z4085⟩⟩,⟨⟨Z385,Z1369,Z2229,Z3325⟩,⟨(R (R Z667 u73 73) u79 79),(R u63 Z1566 63),(R u63 Z2390 63),Z3914⟩,⟨Z961,(R u69 Z1882 69),Z2681,Z4011⟩,⟨(R Z1176 u95 95),Z2047,(R u128 Z2903 128),Z4112⟩⟩,⟨⟨Z497,(R u32 Z1406 32),Z2257,Z3559⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u128 Z2473 128),Z3935⟩,⟨(R u82 Z1008 82),(R u34 Z1924 34),Z2736,Z4032⟩,⟨(R u32 Z1202 32),Z2086,(R (R Z2961 u123 123) u125 125),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4148,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1268,(R u98 Z2148 98),Z3091⟩,⟨(R Z590 u140 140),Z1479,(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z816,Z1789,(R u98 (R u82 Z2583 82) 98),(R Z3961 u79 79)⟩,⟨(R u69 Z1069 69),Z1991,(R Z2805 u126 126),Z4056⟩⟩,⟨⟨⟨Z310,(R Z4164 u126 126),Z310,Z310⟩,(R u82 Z1325 82),Z2198,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z617,(R u32 Z1515 32),Z2359,(R Z3897 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u82 Z1120 82),Z2028,Z2872,Z4097⟩⟩,⟨⟨Z399,(R (R Z1389 u95 95) u123 123),Z2235,Z3488⟩,⟨Z703,(R u63 Z1572 63),(R u63 Z2398 63),Z3918⟩,⟨(R (R Z969 u67 67) u81 81),Z1892,Z2699,Z4018⟩,⟨(R (R Z1181 u95 95) u119 119),Z2054,Z2912,Z4116⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1418,Z2265,Z3632⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),(R u128 Z2481 128),(R Z3939 u126 126)⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),(R Z2749 u119 119),Z4038⟩,⟨Z1214,Z2096,Z2969,(R Z4132 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
