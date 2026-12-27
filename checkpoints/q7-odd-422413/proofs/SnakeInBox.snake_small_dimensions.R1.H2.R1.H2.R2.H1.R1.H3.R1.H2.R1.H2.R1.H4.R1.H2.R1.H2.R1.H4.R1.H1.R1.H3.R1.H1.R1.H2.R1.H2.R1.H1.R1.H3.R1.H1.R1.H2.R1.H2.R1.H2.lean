import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1871561 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 193520556802136) (lf 126458870415456) (lf 1161964990027153414)) (node (lf 1368103) (lf 134156727763122) (lf 1368103) (lf 1368103)) (node (lf 8120639529) (lf 3375457) (lf 8120639529) (lf 8120639529)) (node (lf 925793) (lf 15436333158) (lf 925793) (lf 925793))) (node (node (lf 113811198828687) (lf 1612345848116297766) (lf 136355683172466) (lf 113811198828687)) (node (lf 11745468587) (lf 2072701) (lf 11745468587) (lf 11745468587)) (node (lf 8389107741) (lf 3441009) (lf 8389107741) (lf 8389107741)) (node (lf 14295916693) (lf 1876142) (lf 14295916693) (lf 14295916693))) (node (node (lf 102815008792731) (lf 1630362445917470762) (lf 102815008792731) (lf 102815008792731)) (node (lf 96768768688270) (lf 3227907) (lf 96768768688270) (lf 96768768688270)) (node (lf 47834057990151) (lf 3416479) (lf 47834057990151) (lf 47834057990151)) (node (lf 53332287348761) (lf 15033909344) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 87971601793166) (lf 130307900154029) (lf 87971601793166) (lf 87971601793166)) (node (lf 12685058227) (lf 3293509) (lf 12685058227) (lf 12685058227)) (node (lf 129207314800843) (lf 138548666662936) (lf 129207314800843) (lf 129207314800843)) (node (lf 120960977551514) (lf 15369683030) (lf 120960977551514) (lf 120960977551514)))) (node (node (node (lf 1663117) (lf 1859683) (lf 136354475212896) (lf 1663117)) (node (lf 127005875364007) (lf 68727597867123) (lf 127005875364007) (lf 127005875364007)) (node (lf 101717107875993) (lf 3514795) (lf 101717107875993) (lf 101717107875993)) (node (lf 120410953392339) (lf 16644292728) (lf 120410953392339) (lf 120410953392339))) (node (node (lf 47830433718291) (lf 127558852821190) (lf 47830433718291) (lf 47830433718291)) (node (lf 129205167055019) (lf 1711436585126035516) (lf 129205167055019) (lf 129205167055019)) (node (lf 139100906021037) (lf 3424627) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832803989) (lf 16241770610) (lf 14832803989) (lf 14832803989))) (node (node (lf 14698143899) (lf 129758144512170) (lf 14698143899) (lf 14698143899)) (node (lf 132503030849705) (lf 3383707) (lf 132503030849705) (lf 132503030849705)) (node (lf 117661570236615) (lf 3539325) (lf 117661570236615) (lf 117661570236615)) (node (lf 136904298930391) (lf 16107651184) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 123705863954589) (lf 202317723697256) (lf 123705863954589) (lf 123705863954589)) (node (lf 16443187381) (lf 3359063) (lf 16443187381) (lf 16443187381)) (node (lf 14832738507) (lf 117658213859356) (lf 14832738507) (lf 14832738507)) (node (lf 53332555816989) (lf 133055269191766) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 1400987) (lf 133056343867619) (lf 16242221170) (lf 1400987)) (node (lf 11879653543) (lf 134706483601589) (lf 11879653543) (lf 11879653543)) (node (lf 103916399648939) (lf 3506535) (lf 103916399648939) (lf 103916399648939)) (node (lf 119861130461395) (lf 1491118) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 118209782161559) (lf 66528037642343) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992683) (lf 139104664395965) (lf 12684992683) (lf 12684992683)) (node (lf 21475328056) (lf 3252619) (lf 21475328056) (lf 21475328056)) (node (lf 1540279456911376406) (lf 14362787926) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 1279072875734867994) (lf 1941613) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1466419) (lf 3211559) (lf 1466419) (lf 1466419)) (node (lf 15638012103) (lf 12483493912) (lf 15638012103) (lf 15638012103)) (node (lf 1794139) (lf 117661569302606) (lf 1794139) (lf 1794139))) (node (node (lf 10773348927599370633250) (lf 1666395641519816786) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 101717107957911) (lf 3490135) (lf 101717107957911) (lf 101717107957911)) (node (lf 183623744045126) (lf 1491102) (lf 183623744045126) (lf 183623744045126)) (node (lf 123709890977997) (lf 15369715802) (lf 123709890977997) (lf 123709890977997)))) (node (node (node (lf 11611119757) (lf 1941733) (lf 133056342933606) (lf 11611119757)) (node (lf 15637815465) (lf 1693419988130267192) (lf 15637815465) (lf 15637815465)) (node (lf 103366643826842) (lf 3506539) (lf 103366643826842) (lf 103366643826842)) (node (lf 1744981) (lf 14362722390) (lf 1744981) (lf 1744981))) (node (node (lf 972878684850667668) (lf 9150634525732254580904) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15906349229) (lf 2040049) (lf 15906349229) (lf 15906349229)) (node (lf 1876181) (lf 3449251) (lf 1876181) (lf 1876181)) (node (lf 118761685827734) (lf 1523779) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 8117414157133615939724) (lf 139104396091627) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102266796671155) (lf 3440961) (lf 102266796671155) (lf 102266796671155)) (node (lf 129206509478091) (lf 123155503644696) (lf 129206509478091) (lf 129206509478091)) (node (lf 1558295504352788506) (lf 136353267253326) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1482925) (lf 134706483716275) (lf 1482925) (lf 1482925)) (node (lf 101167352037526) (lf 3473755) (lf 101167352037526) (lf 101167352037526)) (node (lf 7584096335) (lf 14631026778) (lf 7584096335) (lf 7584096335)) (node (lf 139103053766861) (lf 133055537627226) (lf 139103053766861) (lf 139103053766861))))) (node (node (node (node (lf 4765048839) (lf 15101304993) (lf 128657893703776) (lf 4765048839)) (node (lf 1324080283297005574) (lf 1099011914909499570) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8120639513) (lf 3408225) (lf 8120639513) (lf 8120639513)) (node (lf 1728595) (lf 15704768618) (lf 1728595) (lf 1728595))) (node (node (lf 116560313385109) (lf 1612345298024710182) (lf 138554706460786) (lf 116560313385109)) (node (lf 12550774955) (lf 1711436585663037532) (lf 12550774955) (lf 12550774955)) (node (lf 103916399665309) (lf 3482023) (lf 103916399665309) (lf 103916399665309)) (node (lf 14832836821) (lf 15436464230) (lf 14832836821) (lf 14832836821))) (node (node (lf 12550643867) (lf 1630361895557480490) (lf 12550643867) (lf 12550643867)) (node (lf 96768768655502) (lf 3449251) (lf 96768768655502) (lf 96768768655502)) (node (lf 56630687883271) (lf 3441021) (lf 56630687883271) (lf 56630687883271)) (node (lf 66526426882073) (lf 1876154) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 87971601760398) (lf 9298240007368016167116) (lf 87971601760398) (lf 87971601760398)) (node (lf 12148170901) (lf 3408207) (lf 12148170901) (lf 12148170901)) (node (lf 14698537163) (lf 10604478492) (lf 14698537163) (lf 14698537163)) (node (lf 120410617757850) (lf 126458199326806) (lf 120410617757850) (lf 120410617757850)))) (node (node (node (lf 1269903) (lf 63229100089443) (lf 15436914790) (lf 1269903)) (node (lf 100067236446375) (lf 112434528969722038816768052) (lf 100067236446375) (lf 100067236446375)) (node (lf 136901614297257) (lf 3359079) (lf 136901614297257) (lf 136901614297257)) (node (lf 133605092925651) (lf 16912728188) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 47830433718279) (lf 127558852821158) (lf 47830433718279) (lf 47830433718279)) (node (lf 15772016811) (lf 14020088509751603462204) (lf 15772016811) (lf 15772016811)) (node (lf 139100906021021) (lf 3473779) (lf 139100906021021) (lf 139100906021021)) (node (lf 1761367) (lf 16644423800) (lf 1761367) (lf 1761367))) (node (node (lf 120409073901723) (lf 129758144315562) (lf 120409073901723) (lf 120409073901723)) (node (lf 131953275027628) (lf 3244315) (lf 131953275027628) (lf 131953275027628)) (node (lf 126457663258823) (lf 3383707) (lf 126457663258823) (lf 126457663258823)) (node (lf 123709622509721) (lf 16241868914) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 123705863954585) (lf 16175177905) (lf 123705863954585) (lf 123705863954585)) (node (lf 12685058197) (lf 3408215) (lf 12685058197) (lf 12685058197)) (node (lf 15906480331) (lf 131951865233436) (lf 15906480331) (lf 15906480331)) (node (lf 68725718605853) (lf 136353804124246) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 1663131) (lf 133056612303075) (lf 16644874360) (lf 1663131)) (node (lf 12416524455) (lf 9298276040562678857908) (lf 12416524455) (lf 12416524455)) (node (lf 103916399648923) (lf 3359083) (lf 103916399648923) (lf 103916399648923)) (node (lf 133055269994707) (lf 1523886) (lf 133055269994707) (lf 133055269994707))) (node (node (lf 118209782210711) (lf 136905372803303) (lf 118209782210711) (lf 118209782210711)) (node (lf 15906218155) (lf 2072825) (lf 15906218155) (lf 15906218155)) (node (lf 1459221260487196738) (lf 3375481) (lf 1459221260487196738) (lf 1459221260487196738)) (node (lf 1540278906820018198) (lf 15033876576) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 121508719763613) (lf 68727060930667) (lf 121508719763613) (lf 121508719763613)) (node (lf 102816619602099) (lf 3309863) (lf 102816619602099) (lf 102816619602099)) (node (lf 127557845983430) (lf 113259898847256) (lf 127557845983430) (lf 127557845983430)) (node (lf 1558296054712647754) (lf 119860592590926) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 1417385) (lf 1666395641519816754) (lf 1417385) (lf 1417385)) (node (lf 100617327796375) (lf 3539287) (lf 100617327796375) (lf 100617327796375)) (node (lf 13893189830) (lf 1523870) (lf 13893189830) (lf 13893189830)) (node (lf 139103322218715) (lf 126458467762266) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 11745353871) (lf 2007269) (lf 131957099724906) (lf 11745353871)) (node (lf 15637881001) (lf 1693419988130136120) (lf 15637881001) (lf 15637881001)) (node (lf 103366643761306) (lf 3539307) (lf 103366643761306) (lf 103366643761306)) (node (lf 14564368595) (lf 14631157850) (lf 14564368595) (lf 14564368595))) (node (node (lf 1269787) (lf 9150666052578913616040) (lf 1269787) (lf 1269787)) (node (lf 8707709976289488486540) (lf 2040033) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125358554317000) (lf 3219847) (lf 125358554317000) (lf 125358554317000)) (node (lf 118211594469526) (lf 13825949774) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 88521357615247) (lf 132507057873101) (lf 88521357615247) (lf 88521357615247)) (node (lf 133053122248883) (lf 3522881) (lf 133053122248883) (lf 133053122248883)) (node (lf 13893214411) (lf 15369175064) (lf 13893214411) (lf 13893214411)) (node (lf 121510733439179) (lf 138552290541646) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1876141) (lf 133605898215603) (lf 1876141) (lf 1876141)) (node (lf 100617260679318) (lf 3490139) (lf 100617260679318) (lf 100617260679318)) (node (lf 794703) (lf 15033679968) (lf 794703) (lf 794703)) (node (lf 139103322218709) (lf 136354072559706) (lf 139103322218709) (lf 139103322218709))))) (node (node (node (node (lf 1171597) (lf 15101272225) (lf 131956428636256) (lf 1171597)) (node (lf 100617059377319) (lf 133605831098546) (lf 100617059377319) (lf 100617059377319)) (node (lf 101717107974297) (lf 3440993) (lf 101717107974297) (lf 101717107974297)) (node (lf 63228026216531) (lf 16107421808) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 116560313417877) (lf 128108608413863) (lf 138555109113976) (lf 116560313417877)) (node (lf 129205167038635) (lf 1711436585663037500) (lf 129205167038635) (lf 129205167038635)) (node (lf 139100906021045) (lf 3359091) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443449557) (lf 15704899690) (lf 16443449557) (lf 16443449557))) (node (node (lf 120409073885339) (lf 130307900334283) (lf 120409073885339) (lf 120409073885339)) (node (lf 96218677297294) (lf 3482023) (lf 96218677297294) (lf 96218677297294)) (node (lf 127007486189767) (lf 3473789) (lf 127007486189767) (lf 127007486189767)) (node (lf 66526963769369) (lf 15436562534) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 87421510402190) (lf 9298240007367613317292) (lf 87421510402190) (lf 87421510402190)) (node (lf 16443154611) (lf 3457359) (lf 16443154611) (lf 16443154611)) (node (lf 15772278987) (lf 11678220316) (lf 15772278987) (lf 15772278987)) (node (lf 1810525) (lf 128657222615126) (lf 1810525) (lf 1810525)))) (node (node (node (lf 1400975) (lf 133606435250403) (lf 15705350250) (lf 1400975)) (node (lf 126455515512999) (lf 136905641320661) (lf 126455515512999) (lf 126455515512999)) (node (lf 833265998702641304) (lf 3408231) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 133605361361107) (lf 1425443) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 100615985504407) (lf 127558852591782) (lf 100615985504407) (lf 100615985504407)) (node (lf 15772115115) (lf 16980549821) (lf 15772115115) (lf 15772115115)) (node (lf 1135011022027194524) (lf 3506547) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1540279456911474758) (lf 16912859260) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 14698373275) (lf 1062978719843958954) (lf 14698373275) (lf 14698373275)) (node (lf 131953275027624) (lf 3522845) (lf 131953275027624) (lf 131953275027624)) (node (lf 126458200129735) (lf 10604445720) (lf 126458200129735) (lf 126458200129735)) (node (lf 119311441666201) (lf 16644522104) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 123156108116120) (lf 16175145137) (lf 123156108116120) (lf 123156108116120)) (node (lf 16443220149) (lf 3424599) (lf 16443220149) (lf 16443220149)) (node (lf 15906611405) (lf 1294371) (lf 15906611405) (lf 15906611405)) (node (lf 68725987057693) (lf 138552827412566) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 1663147) (lf 1876195) (lf 16913309820) (lf 1663147)) (node (lf 15637749927) (lf 2039929) (lf 15637749927) (lf 15637749927)) (node (lf 846779546229620890) (lf 3441003) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 133055538430163) (lf 1425475) (lf 133055538430163) (lf 133055538430163))) (node (node (lf 101715631349911) (lf 132506789404841) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685025453) (lf 2072817) (lf 12685025453) (lf 12685025453)) (node (lf 1745097) (lf 3408249) (lf 1745097) (lf 1745097)) (node (lf 118761685926086) (lf 1876150) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 121508719730837) (lf 62129722712109) (lf 121508719730837) (lf 121508719730837)) (node (lf 133602945179827) (lf 3375425) (lf 133602945179827) (lf 133602945179827)) (node (lf 1663051) (lf 117657945423896) (lf 1663051) (lf 1663051)) (node (lf 1558296054712647706) (lf 131955220676686) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 1482921) (lf 1666395641519685682) (lf 1482921) (lf 1482921)) (node (lf 101167352135846) (lf 3359067) (lf 101167352135846) (lf 101167352135846)) (node (lf 13893189774) (lf 13825720398) (lf 13893189774) (lf 13893189774)) (node (lf 123709890977949) (lf 128657491050586) (lf 123709890977949) (lf 123709890977949)))) (node (node (node (lf 13892837519) (lf 1892455) (lf 133057014022256) (lf 13892837519)) (node (lf 1400875) (lf 1693419987324829752) (lf 1400875) (lf 1400875)) (node (lf 102816283967642) (lf 3285391) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832804051) (lf 15033811040) (lf 14832804051) (lf 14832804051))) (node (node (lf 155033018785810) (lf 1925227) (lf 155033018785810) (lf 155033018785810)) (node (lf 792729753094504590) (lf 1974497) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1630279) (lf 3375485) (lf 1630279) (lf 1630279)) (node (lf 1777753) (lf 14362820694) (lf 1777753) (lf 1777753))) (node (node (lf 88521357582479) (lf 132507057873069) (lf 88521357582479) (lf 88521357582479)) (node (lf 7852236853) (lf 3547567) (lf 7852236853) (lf 7852236853)) (node (lf 129207314784459) (lf 133051108442136) (lf 129207314784459) (lf 129207314784459)) (node (lf 120960977617098) (lf 119861129461846) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 1876149) (lf 134156727894226) (lf 1876149) (lf 1876149)) (node (lf 1515577) (lf 3539291) (lf 1515577) (lf 1515577)) (node (lf 925775) (lf 1294437) (lf 925775) (lf 925775)) (node (lf 123709890928797) (lf 138553095848026) (lf 123709890928797) (lf 123709890928797))))) (node (node (node (node (lf 1400973) (lf 123709823844512) (lf 133055940280416) (lf 1400973)) (node (lf 127005875314855) (lf 2007157) (lf 127005875314855) (lf 127005875314855)) (node (lf 136901614297269) (lf 3490145) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033618214931) (lf 16241639538) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 1237015) (lf 127008828350631) (lf 1237015) (lf 1237015)) (node (lf 12550791339) (lf 1711436585662906428) (lf 12550791339) (lf 12550791339)) (node (lf 103916399599773) (lf 3391859) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443482325) (lf 16107552880) (lf 16443482325) (lf 16443482325))) (node (node (lf 12550660251) (lf 129758144512202) (lf 12550660251) (lf 12550660251)) (node (lf 132503030849709) (lf 3547567) (lf 132503030849709) (lf 132503030849709)) (node (lf 127008023109831) (lf 3506557) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709622509781) (lf 15704997994) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 88521357631641) (lf 1974385) (lf 88521357631641) (lf 88521357631641)) (node (lf 12685090997) (lf 3490127) (lf 12685090997) (lf 12685090997)) (node (lf 15772377291) (lf 12483526684) (lf 15772377291) (lf 15772377291)) (node (lf 68725987057755) (lf 131955757547606) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 1663119) (lf 128658297356515) (lf 16108003440) (lf 1663119)) (node (lf 1384489) (lf 139104664576213) (lf 1384489) (lf 1384489)) (node (lf 1116994424494424216) (lf 3457383) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 133605361377491) (lf 1523747) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 118208171548823) (lf 127008761233574) (lf 118208171548823) (lf 118208171548823)) (node (lf 1053944579064430763) (lf 16980484285) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 499769) (lf 3277173) (lf 499769) (lf 499769)) (node (lf 1540279456911474710) (lf 1523894) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 1286173) (lf 129207784521898) (lf 1286173) (lf 1286173)) (node (lf 131953275011240) (lf 3195173) (lf 131953275011240) (lf 131953275011240)) (node (lf 14564270279) (lf 11678187544) (lf 14564270279) (lf 14564270279)) (node (lf 123709622493337) (lf 16912957564) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 319523) (lf 1990771) (lf 319523) (lf 319523)) (node (lf 101717107957927) (lf 3473751) (lf 101717107957927) (lf 101717107957927)) (node (lf 1695823) (lf 1425566) (lf 1695823) (lf 1695823)) (node (lf 123709890978005) (lf 123159932829786) (lf 123709890978005) (lf 123709890978005)))) (node (node (node (lf 909820593553129612) (lf 1908965) (lf 131956831289446) (lf 909820593553129612)) (node (lf 12416589993) (lf 1693419988130267224) (lf 12416589993) (lf 12416589993)) (node (lf 103366643826858) (lf 3457387) (lf 103366643826858) (lf 103366643826858)) (node (lf 133055538446547) (lf 13825851470) (lf 133055538446547) (lf 133055538446547))) (node (node (lf 7969822190145161576596) (lf 136904835915945) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15906250925) (lf 2072801) (lf 15906250925) (lf 15906250925)) (node (lf 1745101) (lf 3424633) (lf 1745101) (lf 1745101)) (node (lf 118761685926038) (lf 16241836146) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 8117288054694580748428) (lf 68727060930637) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 133603213631667) (lf 3408193) (lf 133603213631667) (lf 133603213631667)) (node (lf 58829979639883) (lf 119856968712216) (lf 58829979639883) (lf 58829979639883)) (node (lf 1558296054712582170) (lf 133054732320846) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 1876137) (lf 1666395090623021106) (lf 1876137) (lf 1876137)) (node (lf 101167352135830) (lf 3391835) (lf 101167352135830) (lf 101167352135830)) (node (lf 13893157006) (lf 14362591318) (lf 13893157006) (lf 13893157006)) (node (lf 139103053766869) (lf 131956025983066) (lf 139103053766869) (lf 139103053766869)))) (node (node (node (lf 13892968591) (lf 1612345848116297798) (lf 138554572243056) (lf 13892968591)) (node (lf 102816082665643) (lf 16712016057) (lf 102816082665643) (lf 102816082665643)) (node (lf 1548349) (lf 3375473) (lf 1548349) (lf 1548349)) (node (lf 16443416787) (lf 1425509) (lf 16443416787) (lf 16443416787))) (node (node (lf 10671595675) (lf 1630362445917470794) (lf 10671595675) (lf 10671595675)) (node (lf 96768768688294) (lf 138555110064352) (lf 96768768688294) (lf 96768768688294)) (node (lf 56630687948871) (lf 3391869) (lf 56630687948871) (lf 56630687948871)) (node (lf 66526963769431) (lf 14631256154) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 87971601793174) (lf 139104127639757) (lf 87971601793174) (lf 87971601793174)) (node (lf 12416622771) (lf 3260741) (lf 12416622771) (lf 12416622771)) (node (lf 14698520779) (lf 136349643374616) (lf 14698520779) (lf 14698520779)) (node (lf 120960977617050) (lf 123159664394326) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 125356406571176) (lf 134156727894194) (lf 125356406571176) (lf 125356406571176)) (node (lf 8120639541) (lf 3318163) (lf 8120639541) (lf 8120639541)) (node (lf 7584096333) (lf 1876126) (lf 7584096333) (lf 7584096333)) (node (lf 1843297) (lf 15369764960) (lf 1843297) (lf 1843297))))))
set_option maxRecDepth 65536 in
private def p1871561 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d2213c34b0615 0x10ae1258429801a 0xcda163c2c705b5 0xce419042db8672) (w 0xce41824321866e 0xa5a217c337085b 0xcdc14d44318462 0x109c19944338586)) (q (w 0x10d61188431043e 0x5ca162c2c5061d 0x25411d430f828e 0x10e60058174886f) (w 0xf2221dc0a90189 0x20407d443d8302 0x11060198064887f 0x8960a882250471))) (q (q (w 0x9a2074c0e90525 0x22411542398642 0xcfc1a083028643 0x111601080608887) (w 0xcf2223c01b0721 0xc2418344498592 0xb9e18482e68897 0x113619f834105ad)) (q (w 0xc04227c34b05e9 0x114e227833c88a3 0xba222ac33905d9 0x116619984578696) (w 0x4ea22dc08901f5 0x115c18041f983f2 0x117e1a0833e88bb 0x1fa230c0210181)))) (q (q (q (w 0x105403f446387c2 0x119e00f80c488cb 0x2c0624469814e 0x27c08d811701de) (w 0x11b600d806088d7 0x854237c21b04fd 0x464008811688e3 0x11d6025806488e7)) (q (w 0x11de00e801b072d 0x11c23cc01b00c9 0x11f6054824a88f7 0x17a23fc02100c9) (w 0x120601980630016 0xbda241c20d0491 0x121617582f78682 0x92243c14702ed))) (q (q (w 0x15607581a900aa 0x54244c0890189 0x7c0bb8175029a 0x10640c283f28917) (w 0x123605380c487e7 0xeb2234c46906e5 0xe0a247c3650242 0x100a248c3870416)) (q (w 0x38c01244038416 0x38e05380c0804b 0x34c08b4493803e 0xe640df83aa892b) (w 0x2c405c824a892f 0xc4e1a583128933 0xc92194c3390651 0x127618f849b8696))))) (q (q (q (q (w 0xa9c192c4490649 0x127e199829c8893 0xcdc15382c30685 0x37c07381188587) (w 0xcd622f83348943 0xc9a251c2890711 0x126c19944a58682 0xc32254c273094f)) (q (w 0x9dc11183270682 0xc9e251838a861b 0x842251c16302e9 0x4c1274211842a) (w 0x34007824e8957 0x12be12c8248895b 0xc5a0fbc1f703f1 0x2d406041f98646))) (q (q (w 0x24406044b18162 0x12d6036805e8967 0x17a25bc2530551 0x24c07b44b9840a) (w 0x840ba44bb811a 0x129e253829a897b 0xa6a25fc073021d 0x1cc06544c18386)) (q (w 0x112413a40cb819a 0x77400981de819b 0x77600981dc8893 0x3ea055c0ab0189) (w 0xcf415444c38976 0x35c07d42c98592 0x131e06b811c898b 0x132615880ed0259)))) (q (q (q (w 0xe9a107c215041d 0x9f2265c39702fa 0x13360c681df034e 0x842267c0d70509) (w 0xb2417a44d1844e 0x8fa269c1d30593 0xc7c134423f84a6 0xc8c17c431f8696)) (q (w 0xc5e12181d3062e 0x3b408b44d582ae 0x12cc06244d781ca 0x136615b812c8967) (w 0x80221cc0130871 0x9fa228c1d508a2 0x97411d44db81ae 0x1376148828d00fe))) (q (q (w 0xe7226fc1790739 0x47c08d44e182f6 0x13960f383ac89c7 0xbb6176842d0401) (w 0x131a216c179074d 0x8d411544e7815a 0x139410044e9810e 0xd2c1d3830104b2)) (q (w 0xe5a272c2e902f2 0xc0c10044eb82f6 0xa8c19fc33f0682 0x4ac1b2434183ce) (w 0x13b60f381e9075a 0xa1c14783410759 0x13be019836e8683 0x5d2278c1a5036e)))))) (q (q (q (q (q (w 0x35c1c944f3803a 0x13c6278828109eb 0xe4227bc01d00c9 0xadc1d644f189e2) (w 0x5360a6817289f3 0x13bc1c844f189e2 0xe9a27dc1bb09df 0xae421644fd8302)) (q (w 0x13fe15d839c885b 0xc24178442d885a 0x13d627a839085e3 0x9441a085018502) (w 0xc7c1854503892e 0xe9a18fc231043e 0xe74282c17d057a 0x52c27d842d0a06))) (q (q (w 0x10b61cd84f1072e 0x78c278c04d0725 0x5940a5442d885a 0xb940b844fb836a) (w 0x13d414242e58646 0xdba122c2450647 0x914216450380d6 0x10b60bc8396848b)) (q (w 0xeaa283c00f00c1 0x14141cb45098576 0x8c411c84308a17 0xd041ce82bd074e) (w 0xa341d582870746 0xc241a382a88473 0xe42183c201060e 0x1fc11a822b010e)))) (q (q (q (w 0xe840bc83a704ba 0x8ac079808a8863 0x992286c20d09ba 0xe742868073057a) (w 0x6dc0a383970862 0xa441d08137036a 0x9f41478285034a 0x5220a3c245041a)) (q (w 0x10c6127822902ca 0x83403980b309ba 0xe7424b834089bb 0x51c26e8265057a) (w 0xe8409b82510736 0x83413e828f051a 0x7742664147848a 0x83413e81a7028e))) (q (q (w 0x52c0da4147848a 0x7760a6842c836b 0x51c09d825b09f9 0xc7c1d542458742) (w 0x3412782090576 0x5d409e83a3074e 0x9141ce84cb02e6 0xe8409d816b04b6)) (q (w 0x3d2122c251028e 0x5f41cb431f811a 0x3d403a808c8683 0x21c05680d880eb) (w 0x1fc14982370456 0x9f4142824f01ca 0x97c1308245041a 0xe840a3813b02d6))))) (q (q (q (q (w 0x51e0c0839c81b3 0x13940d64245874e 0x125c0a68397027e 0x4ec0c583990572) (w 0x60c1d0824504b6 0x9161ce83a301b2 0xc0415c84970401 0x79c0e982f50696)) (q (w 0x62c27e8259075a 0x9140aa816b0276 0xe7406c81830742 0xe9c0c781dc848b) (w 0x63409d816b04b6 0xe8406c82450736 0x741b741dd873a 0x5ac1d3834102ea))) (q (q (w 0x62c0b2814c848b 0xe8412280d90276 0x77415e83a70682 0x776118821e829b) (w 0x87e1828455035d 0x9160b5830f0859 0x8de11b80870455 0x91609d82450321)) (q (w 0x5b4127801103c1 0x5b60c6813b02d6 0xe840e882450299 0x5fc099424581b2) (w 0xa2c197831d05be 0xd2c19e82a301ba 0x5540e984d305ea 0x66413280b3049e)))) (q (q (q (w 0xe540f38245026e 0x60c128826f073e 0xa541d3814d041a 0xe8406c82b3075a) (w 0x5b41cd40dd89fe 0x3641d080dd02db 0x10c206ec14d041a 0x2ce03980b30476)) (q (w 0x8ba0bfc1490451 0xe4a122c229086e 0x5ac1278259815a 0x3641d0818b0276) (w 0x3b408c425f841a 0x7440c880d884c3 0x992145c14d04be 0xa2c09b80b3056e))) (q (q (w 0x83427e839d04be 0x5b406e814d0742 0x53410680d90742 0x594214824e8167) (w 0x8ba0b6c20d01bb 0x1fc06a81490116 0x5b4106817f046a 0x4ec0c5819f04fe)) (q (w 0xe84059825d04b6 0x22e0a6820d01b2 0xe9a059c4fd09fd 0xa4a06cc39709be) (w 0x39613e828501ca 0xa0407480750525 0x1d61c8839301ae 0x2ce1d080b30542))))))) (q (q (q (q (q (q (w 0x22c0ac82590495 0xe7421683a10276 0x2cc1d682b7074e 0x3a615b839c8167) (w 0xa8403a82b90165 0xad41d640758742 0x10aa03ac0b300ea 0xbea059c1b509f6)) (q (w 0xa34280414d8612 0x1340f1415980ea 0xe9c15b814682db 0x5412341b5856a) (w 0x17a12cc249046b 0x976016825b808e 0xdbc1c983910a06 0x3d4047810e84bf))) (q (q (w 0x88416980810106 0xd2c170830b05fe 0x95c19981430266 0x70c11c8297086a) (w 0x8241c8825f069e 0xe9c11884f5050a 0xe7c1c68395057a 0xe8c0ac83ab0332)) (q (w 0xa3c1d68291050e 0xc14100408f80ea 0x9e412c413383ce 0xd3c016836e8287) (w 0x3f41c8810301ee 0x4cc19c83370536 0x23c1ce84970286 0x1404143828f075a)))) (q (q (q (w 0x5641d580750116 0x694280408f8732 0x50e27781b68267 0x22c28081a50165) (w 0xe6a047c08f00ea 0x69c0ef808f09e2 0x23c1cd80750a02 0x120c106823480eb)) (q (w 0x1d60458075011f 0x10fa045c08b011d 0xc2c0d78221004e 0xa74199834b05d2) (w 0x97c1a781c30206 0xeac1d382310722 0x9fc10482bb057a 0x67c1d1818309ea))) (q (q (w 0xe6403a83a10276 0x2ce10b8224811f 0x8ea0acc21b0525 0x8641324199842e) (w 0x89610c8262834b 0x2aa037c06f0105 0xb0400040838036 0x1c616780708003)) (q (w 0x1c2055c2dd0599 0xcc400040718676 0x84e10a82128003 0x23a059c0950165) (w 0xe8403a813b0316 0x62e049808c811f 0xe440c884ef0985 0x13c40f0423589ea))))) (q (q (q (q (w 0x4dc11a81f102ba 0x1d6045808f00ea 0xb8a045c503069d 0x83c191408f85ee) (w 0x13d413f415d80ea 0x1d4107815d033e 0x1420aec3a10276 0x8d407240518156)) (q (w 0x83c1d082b70576 0x2ae0ae813700ea 0x7c4278815f03c1 0x2ae0ae80ab01cb) (w 0x57613f819f0509 0x4620afc2e505f1 0x47c247819f8082 0xd141408287054a))) (q (q (w 0x7e427a836f0726 0xe941d68253047e 0x1c02b41f1874e 0x7ac08e836500d2) (w 0x5340ec81d30076 0x8fc18c836f0726 0xe941d3820904f6 0x69c28040078306)) (q (w 0x89c02e80fa834f 0x554103817302ea 0xe44142820903e2 0x69c02ec4f506de) (w 0x4ce09982b7057a 0x1c0b9c15502e9 0x13d41b7815d003a 0x67415b83ad057a)))) (q (q (q (w 0x4cc0c6839b0342 0xe8409d80ab0a16 0x5a4279400780ea 0x64400e84868267) (w 0x14141cb813300ba 0x2ac03a82bd06de 0xa840e88007026e 0x164075802280bb)) (q (w 0x2c031402380ae 0x8140c884ef0972 0x3b4239405786de 0x13d402b828102b2) (w 0x1c09b82bb0726 0x13e402e82a103a2 0x15c072839a80af 0x23c0e94007800e))) (q (q (w 0xd3c016803680af 0xe4414c80fd0206 0xa9c1a182db06de 0xeb40f28203091e) (w 0xa240fe81a90346 0x4ec0fd83ad0752 0xe9c11880070742 0x114c0ea40378746)) (q (w 0xeac15e803680b3 0x4f401381b2806f 0x8241b7824500be 0x6140ea82710076) (w 0x50c1cc405d8742 0x115c227849b00ba 0x80c24782a7067a 0xea41d5828903ca)))))) (q (q (q (q (q (w 0x6740d183ad000e 0x7ec0f7839b03fa 0xaf401b83a10276 0x94c0ab84d2806f) (w 0xde15d803680bb 0xdba03ac2c70261 0x944123408f80d2 0x9c415181550412)) (q (w 0x113c24d845f03a6 0x81a055c2d505ae 0x40c04540e5806e 0x123c0f580ab0262) (w 0xa24072808f06ca 0xeac0c282b7075a 0x4c2045c0070752 0x40c0c181eb0156))) (q (q (w 0xd3c0db8365091e 0xdbc28184ef00d2 0xadc07283ad0512 0xea41d5808b0732) (w 0x1134155408b800e 0xd94247813103d6 0xdbc1a780690206 0x94c07283ad0a06)) (q (w 0xe9415b83ad0512 0x1c1d483ab0116 0x9140c5408b874e 0x8241c880f701f6) (w 0x9c4013813d01a2 0x126c0d781ad04ea 0xa2414d833308ae 0xeac15b83ad0206)))) (q (q (q (w 0x6140e7834f037a 0x4ec04581c70732 0x22e00383a90742 0x484055c2c30535) (w 0x22a072c28903d6 0x141c0f0408b857a 0x10ca075c36f09e2 0x4c41cc82d90386)) (q (w 0xa240ef848f0312 0xeb4278810300d2 0x140c1a782b706de 0x4ec00383a901d6) (w 0xe6c1d580370742 0x7425140078116 0x22e14483ac806f 0x1fa003c2bb000d))) (q (q (w 0xbc0db40eb8742 0x4ce0a08170805f 0xe209dc33f054d 0x5441154141804a) (w 0x87c1004143845e 0x46c07080da82a3 0x10c08d40db823a 0x4fc0d64169815a)) (q (w 0x63606b84728317 0x3d20d0c1930891 0x4dc00341a381ae 0x6140c541a7826a) (w 0x6a606b81188317 0xa9a0e3c0d7063d 0x115c0d641cf8886 0x76614482a6835b))))) (q (q (q (q (w 0x5d20f7c42f0401 0xb407b416582ca 0x7ee0cd819483e3 0x6ba0fec2f10659) (w 0x12140d94205830a 0x70c1d5420783a6 0x89e0f68306843f 0x2aa11ac1ed0275)) (q (w 0x7041cc40ab8512 0x8ee02383ae8473 0x12c4070809100fd 0x46c08e80c50182) (w 0xed41c883af014e 0x472048c4470476 0x2b408e42458152 0x95e02581e2848f))) (q (q (w 0x1fa12cc0e10239 0x4ac08d425f876a 0x73e14481ce84c7 0x104132c06900c1) (w 0x9e6010817684eb 0xdea13ec457093d 0xa361c2828b8302 0x2d4070c0e10259)) (q (w 0xa46079811c851f 0x29c08d4293818a 0xa8e0248060852f 0x6ec0db814f0295) (w 0xaae05380da854f 0x3e2160c01b0881 0x3c0f042c38112 0x64c0ce81e0859b)))) (q (q (q (w 0xcd4152419d82da 0xb4e01f8060859f 0x5ae124816b049d 0x47216ac3c300fd) (w 0x5e420742d78096 0xb7600580c085b3 0x46a16fc17b0775 0xb7408d42e1808e)) (q (w 0xdfc03f809f05c7 0x3bc16e811c85cb 0xb9403f80b1017e 0xdcc084810506de) (w 0xdd2174c37f06e2 0x11ac1b942f582fa 0x1fa17cc36f06e2 0x2d417c42fb86fe))) (q (q (w 0x42408282e905f6 0x11a417a42e986e2 0xbfe254829885f3 0x94c11882cf0531) (w 0x31c05080be8533 0x7be0f7829a8143 0x4720a4c1430291 0xb3e077829b808e)) (q (w 0x2fa182c0e7022d 0xf6a183c0970126 0x4fc0d6430982f6 0xc2e0bd83c0835b) (w 0xc3e04f84b10235 0xe6a18ec47905d1 0xc7e0f281e903c2 0x17c191c06b09c1)))))))) (q (q (q (q (q (q (q (w 0xc74174801d072e 0x18218ec2e900ca 0xb401a832f888e 0xc1201ac2e9063a) (w 0x8ec174430581be 0x24c05e423b806a 0x11c16f431d812e 0xcd602383c08663)) (q (w 0x10f2035c06b00c5 0x31c0358335008e 0x8ec01680350182 0x1ae174801b05d2) (w 0x1ac19bc0470725 0xb52035c2e9006a 0x41401a806b008e 0x44174823b0212))) (q (q (w 0x7fc0364035806a 0xaf4067406b806a 0xaec087807905ba 0x4401a806b066a) (w 0x24c0058063007e 0xd5a031c0330726 0xe4a035c3fb038a 0x2c0088063018a)) (q (w 0x461d783930582 0x43406f80e70229 0x4f40af4063863a 0x29c008410583a6) (w 0x6c22080628213 0xd40088109008e 0x42602d811a80c7 0x42086c17b0765)))) (q (q (q (w 0x57e0318391059e 0x3ac09382bb00d9 0x8ee1c880350216 0xe740e284ed0155) (w 0xd3c1d6839b0752 0x47c01a80fd0756 0x2ae01a806d0256 0x1cc055808f09b1)) (q (w 0x37c262823b021e 0x3ec008811300be 0x18c1c88033006a 0x43c03984d88157) (w 0x3ec06f808f0576 0xb32047c391006a 0x2ac047806d00a6 0x3ec089806500be))) (q (q (w 0xe4400880350066 0x440af810900c6 0x18c1c8803304b6 0x11c220408f8022) (w 0xe44008808f0157 0x12c08d408f80c6 0x42600680aa81bf 0x57e019800d00c9)) (q (w 0x18c1c88109011d 0x15c0b840118022 0x18e0bd83d280af 0xcba047c2ed0409) (w 0xbea084c371008e 0xb920b8c0c9018e 0x2e405b807300f2 0x47405a82dc8477))))) (q (q (q (q (w 0xb3e06b825b822e 0x24c183800d0185 0x55c0eb42d5812e 0xbb602281de85d3) (w 0xe12145c2b70515 0xaf41bd431d82fa 0x614103432f870a 0xcd624b839c840f)) (q (w 0xce60df81c306b1 0xce41af81c10811 0xf7c0e283548673 0xa9219cc33907d6) (w 0x3405f42a5864a 0x7f413b43258186 0x38a0fec185040a 0x56413f40e38036))) (q (q (w 0x52c0dc415982ba 0xcee00a81748297 0x50e11581430331 0x4fc118827d0361) (w 0x9ee13d82108333 0x1ba13ec02d00bd 0x5ac0d2406f85a2 0x524117416b8492)) (q (w 0xfa414483ec8293 0x8be0ab8242834b 0x7ba168c01101ed 0x2cc0bb433f838a) (w 0xc407b40b38186 0xd0610a807e82ef 0x9a21a2c0d300fd 0x82c1188273093a)))) (q (q (q (w 0x46c093834484d3 0x34c08a434b823a 0x35c08b41238246 0x844007848886af) (w 0x8ec23e8249059e 0x119a11dc3730152 0xdba167c2f5013e 0x29c1b742f582e2)) (q (w 0x2c08e435986e6 0xdcc1b7809f06e6 0x2d425880bf01de 0xdcc07382fb013e) (w 0xb3c1c2435f86de 0xb9408b82f501de 0xdbc1b98079013e 0x29c08b409f86be))) (q (q (w 0x812167c36f06e6 0xd1416742e58386 0xdcc1bf835f013e 0xb3e09482fa813f) (w 0x25c0498359017d 0x25e1b8809f06de 0x27e15d82b90519 0xc74146c171017d)) (q (w 0x48e0218122863b 0x1660f5805903b1 0xb3e1c58125059d 0xdca02cc18500b1) (w 0x944164435f8086 0x83c0c1847d03aa 0x4c20eac27f0502 0x5dc163834d0206)))))) (q (q (q (q (q (w 0x1640ec83770692 0xbec26b81d5070e 0x27c1c481eb04b6 0xd7c1b1803b023e) (w 0x47402683790026 0xdbc044808506e6 0xb3c04b837101ea 0xdcc07a836f010a)) (q (w 0xbe202cc371012e 0xa341c28371010a 0xdfc0948345010a 0xdcc02c837101a6) (w 0x164069831c812f 0x7c1ba837306e2 0xe0c129826883ab 0x754244843b0702))) (q (q (w 0x3441c4828d070a 0x25c193838b01a6 0xdc402c80d7070e 0xcba0eac09f06e6) (w 0x8840ec823103da 0xcac24d82c5067a 0x8ec1b1849104e6 0x2241a2834b0702)) (q (w 0xc9c0ea8081010a 0xe241bf80970716 0x44c068811f013e 0xdc402c80d7070e) (w 0xb8a02cc36f06e6 0xdbc02c837302e2 0xdc424a8372812f 0xe1404bc09700b2)))) (q (q (q (w 0x44e04f83890462 0x5c61b98059022d 0x2de0b580b70491 0x1641b984ab0235) (w 0xc038806e83ab 0x9a411081dd04aa 0xcac07f8101058a 0xe0c248827305fe)) (q (w 0xe140b880d103aa 0x8741088113012e 0x27c1c4837d06da 0xdc402c8357070e) (w 0x2c244400386e6 0xe0408d836f06e2 0xe1b980590006 0xc9a037c0990285))) (q (q (w 0xd5c1c380030516 0xdcc1b88059013e 0xbd416e836e8007 0x46c0698003070a) (w 0xdc41b98059022e 0x16604480f48007 0xd12001c3590005 0x1c607b80f9010e)) (q (w 0xb0a04bc1cf0401 0xa9413940998066 0xc141838340813f 0x41c085834081ff) (w 0x44e09281188203 0xaa208bc26109b5 0x2ca092c2530242 0x102c03f40b38042))))) (q (q (q (q (w 0x93c13d811c8287 0x5b60b6804d015a 0x2de124826b016d 0x12fa0b8c0d70501) (w 0x6041ef41cf80f2 0x75615c83e70576 0x2a410ec0b701c5 0xad400183bd0732)) (q (w 0x8861f2820907ce 0x5ac05b80b905c5 0x99c1cc80a90492 0xabc17040b7877a) (w 0xc1cc80a90492 0xf9411083bd016e 0x3c06040b78412 0x464025819082d7))) (q (q (w 0xab407681588443 0x35c267815d0442 0xef400183b109b6 0x2dc10583e90443) (w 0xc9205bc1d50412 0x22403741d58112 0xc3a037c1d50642 0x3d41a2801b008e)) (q (w 0xe641908089053e 0xf841d88003046e 0xef405b83e30412 0xec403783988477) (w 0x8ec05b83e30412 0x2cc0a4424f84ce 0xe64190808904da 0x93c1f383b10006)))) (q (q (q (w 0x82405b83e30476 0x2de0b3816c8167 0x3f408181f106a9 0x9120b6c3b10006) (w 0xc1de80d7008e 0x20a11dc3990762 0xec400182458112 0x84410e424f8732)) (q (w 0xef4054823b049e 0x3fa10ec3990006 0x68c01681cf014e 0x8841078089098a) (w 0xe641d88003077a 0x73e01a81f081ff 0x9cc10080d10672 0xcf41a3849b0896))) (q (q (w 0x5aa0f8c1ff03b2 0x90c04e834b0192 0x554138832b03f2 0x11417681e10306) (w 0x79c0f683dd06d2 0xfa40d281f103ca 0xf8415c83eb01fe 0xe641d880030166)) (q (w 0xef4150821d07ca 0x55425e83d082d7 0xcf4189823f02f2 0xe6400180b3096e) (w 0xf9c150821d07ca 0x29c08e41f182d6 0xe641d880d70443 0xef40f383dd008a))))))) (q (q (q (q (q (q (w 0x88211dc1ed06d2 0xca41f4827701a2 0x55411f83150476 0x11417681e10306) (w 0x79c0f683dd06d2 0x5ac1f381f103ca 0xf941cc83bd0166 0xa620b5c2a1043a)) (q (w 0x27c1f180d102da 0xfa410981a500de 0xf9c1f580ff04a6 0x5ac1ef82bd0576) (w 0xec41cc821d07ca 0xa6a04fc2a10166 0xc1de80b3814e 0x29c1cc40ff8732))) (q (q (w 0x6c062416b877a 0xb820d2c08502db 0x5ac0d283450252 0xec4001839901fe) (w 0xa5a07fc3bd07c2 0xc09083690082 0xfb404f811f077a 0x64204fc39901fe)) (q (w 0x9da07fc28502ba 0x10c1a5415d8416 0x474058812c8087 0x79c031416b8232) (w 0x62c1d140638402 0x62e1cd83970752 0x44e03f83450225 0x600082cb0079)))) (q (q (q (w 0xf609f820b0619 0x5da0d2c0b90491 0x1fa018c0310282 0x7141ec4141881e) (w 0x1fa0bbc17b06a6 0x5dc10041f187e2 0xd840e2842482ef 0x8040f38308843b)) (q (w 0x5dc0f3821c8477 0x1ac03141778476 0xc2031c17707fa 0x7041de40318312) (w 0x740b2406b86a2 0x62601982d082ef 0x67208bc0d3022d 0x16c055421d801e))) (q (q (w 0x8ee10581fc80b7 0xd9a121c0d10229 0x23a127c3bf03d6 0x6fc1e0425583ce) (w 0x7c0b2425b877a 0x2ae00d80aa803f 0x83a0b2c25b0799 0x45c0ac425b82ce)) (q (w 0x35c273820f022f 0x35c25d84c482b3 0x99e0ff82be84c3 0xc134c02d08f5) (w 0x3fc15881e084d7 0x474107801509b6 0x44a08cc4e70232 0x1b2136c11b0252))))) (q (q (q (q (w 0x6c14b80610256 0x9a419c4273808e 0x9ca13dc0ab03fe 0xf241d3800304d6) (w 0x60613381ff0302 0x44a08cc0d70231 0x1b2089c26d0146 0x19402f800d04c6)) (q (w 0x60c0f2815084c7 0x562133c1e303c2 0xb403641198232 0x74030806504d7) (w 0x11740c5426d83fe 0x7fc19a83990402 0x9ac236426d84da 0x7a41b2426b88f6))) (q (q (w 0x9ac08c826d0736 0x13b412141e983fe 0xe64105808f03fa 0xce41d183a9074a) (w 0x19400a8067004e 0x7fc00e817505a6 0x19e033827c8487 0x9ae03280150525)) (q (w 0x7a400e81750486 0x6c14941758232 0x5d427580a708f6 0xfcc09f83d682eb) (w 0x115c0d781b1040a 0x18c0138301013e 0x12b406e84af00ca 0xce41088175015a)))) (q (q (q (w 0x60408c81e900ce 0x31c0f8406383fe 0x6c07184b30246 0x7a4031839b014e) (w 0x52a031c0030302 0xa9c0ca81350336 0xcc00e826101bb 0x18c00184410582)) (q (w 0x38e00a842880c7 0x572063c0c700fd 0x9ec0014119830a 0x83c15a81168247) (w 0x45e06b811d0152 0x5440f382b5079d 0x5940328185004e 0xc160801b013e))) (q (q (w 0x6040ff83930796 0x18c1c9414b80c6 0x284064807e82bb 0xa0c06a80f30186) (w 0x40c19f8183050e 0x594013835102a2 0x6c23c802d013e 0xf0c0ff80030582)) (q (w 0x83c1e781e70187 0x18c0c0815d056a 0x7c16f414b8296 0x52e031814b02ba) (w 0x2fa097c12f03dd 0xefa0aec0c9010a 0x672031c0630296 0x6720a5c0df002a)))))) (q (q (q (q (q (w 0x40c253416782ce 0x60c1a7827102eb 0xd940f282ed00ce 0x82c14482350276) (w 0xea41d283ad0746 0x3c135413b8006 0x47c09d8195833a 0x59c03180030296)) (q (w 0x34271419b80c6 0xc05584410276 0x18c05b819b00c6 0x19c018802e816f) (w 0xdbc1a783350022 0x71403181bd03fe 0xa24066402f816e 0x2dc091802e8063))) (q (q (w 0xe4c017c181056a 0xa240978096816f 0x9c40ba8350812f 0x77c1b3818300ce) (w 0x82c04b81e503da 0xf3c1e380030512 0xb7a066c3c50796 0x25c0f281e102c2)) (q (w 0xbc06683cb079e 0xb04001402f80c6 0x2dc01781bf013e 0xeea017c181056a) (w 0x80425e8301035a 0x60c1e281e503b6 0xe60a78038812f 0x7840ac816305bd)))) (q (q (q (w 0xe4a05bc063005e 0x30a066c02f02b2 0x5640f281e304b6 0x59404b809e8187) (w 0x7fc00180c3031e 0x33403181590302 0x60415a802f016e 0x18e0238002805f)) (q (w 0xcc204bc03301b9 0xbe01780030872 0xeaa05bc2b50849 0x79c05b40c3805e) (w 0x45c1e640b7811e 0xce405b8421019b 0x11e41f58027005a 0x6040ff80c30582))) (q (q (w 0x37a05bc02f07f6 0xf3206ec14b02be 0x30c06682c1032a 0xe2405b802f0302) (w 0x1340ce40b7805e 0x12416680648187 0x40c07240498066 0x3960b180c2819b)) (q (w 0x412028c05105f9 0x4160db81b90306 0x12da08bc15503a5 0x112c100412383ca) (w 0x116022834a825f 0x91a09dc04704c5 0x12c0f0414f808e 0x57e0c1817082b3))))) (q (q (q (q (w 0x1302091c11f0245 0x7d4096416188b2 0x2f614780bc825b 0x586172828902c1) (w 0x29c259830f00fd 0x5d6025821c82cb 0x13020c7c15700ad 0x5406141958512)) (q (w 0x11c08940af815e 0x66e0c281b28227 0xacc15b81810809 0x50407380f68303) (w 0x216042840f068a 0x63a0cec0470709 0xfdc09f81eb030a 0x11fc1f3817507aa))) (q (q (w 0x106c00180ab00ca 0x131c20e82110492 0x2c4093836b033a 0x22420b80850172) (w 0x18c14b8181083e 0x50205cc0f9010b 0x39c05f8307016a 0x2e605c80a7010a)) (q (w 0x2e4062800b052d 0xe12005c085014e 0x6c1c240858166 0x2c04280f3018a) (w 0x4ac0cf400b814e 0x2ce05682e0810b 0x34c0ae80c7017d 0x2fe20184008173)))) (q (q (q (w 0x101c1ef81fd07dd 0x57609f819a8283 0xe6a052c0a50495 0xe641d283a30476) (w 0x8e41ce41758752 0x2fc0a04181869e 0x7424640bf880e 0x50401981748283)) (q (w 0x34406b802701e6 0xe640e084fe831f 0xb4019818f069e 0x2ea0c7c0f30282) (w 0x240ad82250196 0x6403640098146 0x11c03680608033 0x44c09380088177))) (q (q (w 0x18400c8017042e 0x2ec051801d008e 0x8dc10b807f0576 0x740a0818f0456) (w 0xb415c80f301a6 0x5d2004c0d70426 0x9c10981490302 0x3cc004802d0066)) (q (w 0x5b2004c0d101ae 0xaec0798009014e 0x604276808e8013 0xaec00bc399073a) (w 0x20c05983a90736 0x3cc01380d70012 0x362004c02d0066 0x87407282bb018a))))))))) (q (q (q (q (q (q (q (w 0x11c004814b0222 0xae407980d70066 0x2a412440098006 0x24c250807e8033) (w 0x2ee15c83c88153 0xcdc08d801d0675 0x12d2065c3970726 0x13da00bc017004e)) (q (w 0x13bc09d40d9805a 0xea406c80170277 0x5e1c9812b03fe 0x3641c9813b01c9) (w 0xcdc0ff80170736 0x5e07483970196 0x5440c182ad0501 0xb40c08015063e))) (q (q (w 0x131c1cc8065004e 0xd940c482b7073a 0xe4c0d480d7010a 0x11c00b8397003a) (w 0xcdc00140178726 0xe740c08254810b 0xbdc0b981d28197 0x614013820505d6)) (q (w 0x70c28440e983d6 0x32c034836501d2 0xe4c13780e50736 0xe64013834f075a) (w 0xe4400e80610066 0xea407184c6803b 0x13dc1c88393003a 0xe5c00b808501b2)))) (q (q (q (w 0x33a00bc0030722 0xa00ec1150962 0x81c1e540858122 0x33c04f8285061e) (w 0x64410782bd01e6 0x51423084b3018a 0x4c24580e3026a 0x55401080270066)) (q (w 0x74413c813d097a 0x33e15e83c88197 0x49406782bd0015 0xec0eb844f067a) (w 0x12f40aa80cb08fe 0x10e423f40d9847a 0x31414883be81cb 0x39400980e3006e))) (q (q (w 0x36625e802101b2 0x38e0bb803707e9 0x11fc01d805103ad 0x55409081770196) (w 0xee06c80e3097a 0x50425980f30039 0x11ec2498047014e 0xc01d8084803b)) (q (w 0x8400e403b802e 0xdc1df801d857a 0x7ac00b8003010a 0x11c1b340378076) (w 0xee010844505a6 0xec034801d06cd 0x5c04280370006 0x7415b83ce806f))))) (q (q (q (q (w 0x5c0018085006e 0x29c1488140803b 0x5c0018085008e 0xf2c12a83ce806f) (w 0x83c05b80ff0566 0x31424483bf01e6 0x12f4009801502c6 0xdc1e0809f00d6)) (q (w 0x9c019802d003e 0x5c0018021010a 0x5c00180e5003a 0x5c23d80028027) (w 0xeea00ec0130776 0xc00b8477091a 0x11c05382910026 0x21400983bb003a))) (q (q (w 0x3e2009c003002e 0xd0423740178012 0x35c26380b10152 0x3ec0d480e70126) (w 0x3d200ec0d701ee 0x5ec0094017802e 0xde02b8012803f 0x4a01dc04b02cd)) (q (w 0x664009405182fa 0x1ae02380dc80af 0xba049c04702c9 0x13410e402f852a) (w 0x24e00d80928153 0x88204dc09b0459 0xadc1ff404d809a 0xd4408183cc8163)))) (q (q (q (w 0xd9c09083ce818b 0x31e06480c68197 0x772064c0110005 0x68a06cc13f0416) (w 0x36a04dc0870136 0x35c07f40db84de 0x47c0c680ca81bb 0x24c05382588197)) (q (w 0x3341d54093852e 0xeaa066c365069e 0x8cc19e80e383b2 0x1740e983a7089e) (w 0xd94247815703d6 0x522072c2a1074a 0x2ec06240e78112 0xb1c19e8131024a))) (q (q (w 0x93c117831b0626 0x27405383c706ce 0xb400d80cb0912 0x84c104801303a2) (w 0xf0205dc2a10006 0x28415d83c902f2 0xb5406a807f021e 0xb0c22d84c5006a)) (q (w 0x85400982130176 0xc04480830112 0x57c18b40a1810a 0x131c0b5809d01da) (w 0x35c001818d008e 0x8341d2801302ae 0xd941c983a903d6 0x21415082090142)))))) (q (q (q (q (q (w 0x35c0c480dc8143 0x52205dc3930752 0x224062c01302de 0x26606480988197) (w 0x2ec06ec0890292 0xc0e880850142 0x372050c01302de 0x33206ec01302de)) (q (w 0xe9c15c82bd0672 0xe640c283a500ba 0xa84247836503d6 0x314077814f00bb) (w 0x28406e8393006a 0xd12074c0130006 0x53c05980ad034a 0xe207fc3a1010e))) (q (q (w 0xb40e78135004a 0x39402e817f0452 0x61407480c501fe 0xe4c009816f0732) (w 0x9600180a101ba 0x6f40e481cb0199 0x55c00f8105073a 0x1761b281eb0026)) (q (w 0x3e402e80ff0749 0xe4c01280c90066 0x96050800301ba 0x13440dc81fb0375) (w 0x176064803301f2 0xcb424c814d022d 0x1c406882770166 0x3bc0a740b381ee)))) (q (q (q (w 0x402066c3930006 0x5541d58251014a 0xcf40e981950552 0xcb424d814d0666) (w 0x33407d80d104ee 0x2cc07e8035069e 0x7ac24782150412 0xe640c2821306ca)) (q (w 0x9bc012839300ba 0x2840e882a10006 0x2410f81fc814b 0xb41a7814f01a2) (w 0x1741cc80a5004e 0x82400181d10726 0x28413780250426 0xc0128213048a))) (q (q (w 0xc04880a104de 0x424034810c804b 0xc00983af00bb 0x84c06e40a1804a) (w 0x35c2388092814b 0x2240208083014a 0xba409980008127 0x61c18c82e7029a)) (q (w 0x122404e84d5045e 0x55c06582090036 0xee41c78013078e 0x24c0418099013e) (w 0x204cc04f0112 0x23c22880290056 0x6040974001830a 0x8bc13a8319073a))))) (q (q (q (q (w 0x62404e8209001a 0x9bc27a84c70176 0x104033801303a2 0xe72014c3a50726) (w 0x28c021402b803e 0x324019807100e6 0xe740c080008087 0x17c1d480690003)) (q (w 0xe341ca804f003a 0xe4c0208067069e 0xe54000408f8732 0x61cc834f071a) (w 0xaec1d5810302c1 0x61cc834f0002 0x41d484e70051 0x19c021808f004e))) (q (q (w 0x2641d083930082 0x284012804f0006 0x19c00280228003 0x10403481a704ea) (w 0x11b2002c393073a 0x24c1e08069007e 0x40f281e7000a 0x600180250142)) (q (w 0xf02011c03f0005 0x6c132801f803e 0x2fa011c0030046 0x240418339016e) (w 0x47401380d101e6 0x9d4263806708f2 0x2ac020801b014e 0x8c02e8012804b)))) (q (q (q (w 0x74401180250006 0x81a011c0010006 0x3cc05e4025827e 0x29c0238297023a) (w 0x8c15080030036 0xc048800308f6 0x8c02880ce8047 0x8e01180130616)) (q (w 0xe4c1c8825d0005 0xc00983230046 0x94412640298046 0xe9422f80ad0552) (w 0x6cc0aa815705d6 0xe6409f8185006e 0xe8c009802709de 0x7ac150848f0726))) (q (q (w 0x9bc108802306ca 0x141403640378002 0xc009803700be 0x83a014c0230052) (w 0xea405d84c7015a 0xa401bc3930722 0x8c000800303a2 0x8c1c98003008e)) (q (w 0x5bc04b83988053 0xdc13783910026 0x7940f38004807f 0xa401183910006) (w 0x47c00480e2800b 0x117c1d28169029e 0x6cc01282eb02ae 0xe8c09f8391004e))))))) (q (q (q (q (q (q (w 0xdc01f81850026 0x8c1c980290082 0x140e880030002 0xfc0d58005011e) (w 0xe441c980290082 0xc0e880010046 0x40c0e180568003 0x47405383a8800b)) (q (w 0xa5c1d440238796 0x141ae40258796 0xb400484190842 0x6c0328489004e) (w 0x4441db80ab07d2 0x8c1e580250752 0x18c1e540238006 0xfe2011c023004b))) (q (q (w 0xea42118001009a 0x8c20e82b50796 0xa5c08880c08053 0x1044069801b018e) (w 0x9401480030796 0xea41db8023083a 0x75406a80c68047 0x48c08d402580b2)) (q (w 0x9040aa809d03c2 0x77a014c253047e 0x9bc109404183e6 0x13613781928087) (w 0x8a027c26f032d 0x9bc108405781ae 0x17e27a802280bb 0x682031c4e70045)))) (q (q (q (w 0x71c011406584de 0x1a613782aa80cf 0x8a047c4db0045 0x5c401140938346) (w 0x266137818a812f 0x1aa050c26f0151 0x9bc061406b84de 0x2ce0c680228153)) (q (w 0x8a01dc26f0075 0x9bc05740b7898e 0x2ee0d48022815f 0x8a00ec01d0045) (w 0x984011409b8136 0x29613780a4817b 0x242011c0250045 0xe6a012c0470582))) (q (q (w 0x1a205fc3ad0002 0x10ec0214069808e 0x1bc04180428183 0x1a415a80890566) (w 0x29c244406f836a 0x39a010c0690042 0x6c04880890182 0x9d40a3401b8042)) (q (w 0xd1427480e1074e 0x37c16b80a101b6 0x12c1d08043015e 0xec037801b017e) (w 0x6e037801b017e 0xa5a010c1ff0161 0xb62034c065025a 0x10541ff8013056a))))) (q (q (q (q (w 0xa2037c3f10002 0x1194207831308be 0xacc15c83010606 0xd6c20981c10402) (w 0x194134802f03ca 0x4e41ff806f0096 0x103410580ab08c6 0x86c04782190032)) (q (w 0x85c19081430786 0x1f403b807b042a 0x8402580688033 0x2ac10d808f0272) (w 0x3ac00c83c3042a 0x1ec03e807704be 0x2c420a40218006 0x7fc01083f10002))) (q (q (w 0x97c07580030032 0x603d807d00ee 0x403f401983ee 0xa600080708043) (w 0x44a022c0010089 0x405c404b8002 0x6000802280cb 0x2e1d3800b0791)) (q (w 0xaf400f402382fa 0x1a6028800a803f 0x99a00fc3af003e 0x784101839d0302) (w 0xe6402580bf0546 0x21c013800d002a 0x7405b8059039e 0x7c02380570126)))) (q (q (q (w 0x125c11340598006 0xd941ce800904a6 0x1c1d28475075a 0x3c08f816b03aa) (w 0x2d409a81370076 0x1ac03c8129024e 0x6c026804f0152 0x7c001804700b2)) (q (w 0xb6c0818194800f 0x241a1834f0756 0xd9423a8125005a 0x11405083a503ca) (w 0x2fc1d6803b0892 0x1cc00380a30096 0xe6400f80030036 0x12c16b80be8013))) (q (q (w 0x6c03980090146 0x292004c01f0006 0x2404480458106 0x28c01040098006) (w 0x2cc02380ed0522 0x15c04980f7010e 0xc0038009012e 0xa4423a4007803e)) (q (w 0x16400d80a10146 0x11c043804b017e 0x2fa004c003003e 0x31402182b50076) (w 0x7c00180090126 0x2004c0070016 0x2c0048089008a 0xeaa000c003000e)))))) (q (q (q (q (q (w 0x5f400582b90062 0x56408f818303ca 0xeb4007806b04ae 0x16c0258441017e) (w 0xa4068805f00e6 0xcc2408189004a 0x7c00180130002 0x73401c81528003)) (q (w 0x3840f9801900da 0x1cc04a805500a6 0xfc046804900d6 0x9407c80bd00b6) (w 0x6ac01984810312 0x1e000801f0006 0x7c00180a108e9 0x2b425780688013))) (q (q (w 0xe6c0c2803d074a 0xe8c00383990012 0x34400f805d0026 0x2fa007c0010986) (w 0x26003800f0012 0x5741cd80af05ad 0x82c111831105e2 0x9c079814f074a)) (q (w 0xc04680730012 0x1c1cc813f003e 0x20400980010746 0x7c23a80028013) (w 0x6605684ae801f 0x60c020802f0739 0x82c08c82770736 0x6541d68019074a)))) (q (q (q (w 0xbac22b84a50666 0x40c0e1800b0362 0x11c068834f000a 0x3d41d58027005a) (w 0x174004801701f2 0xe6409f801f0006 0x4c00083a3000e 0x78402984c8800f)) (q (w 0x3400a808f00c2 0x18c01b80b7041e 0x19c0598073008e 0x6000801f0006) (w 0xbbc1cd81f9045d 0x600380008013 0x1e001801f08f6 0x3cc0008221003d))) (q (q (w 0xc00f8047000e 0x29c0328022800f 0x7c009800701ea 0x11c00f40018002) (w 0x4404f40078006 0x7a00ac0030002 0x1d41794017814e 0x8404d813d0362)) (q (w 0x2ec2508027023e 0x4407e801b003a 0x400a80070006 0x362008c01f0146) (w 0xa7400e8333084e 0x4c0028231004e 0x1c00080fd003e 0x22002c0150386))))) (q (q (q (w 0x7400780990416 0x1c00f801302de 0x22a004c3a3002a 0x1304143808f056a) (w 0x9c0d884570666 0x4fc002800b0012 0x70c00883a3041e 0x27400a80fd0026)) (q (w 0xe940008035069e 0x1600b801f015a 0xeac08581070041 0x400f80a3000a) (w 0xaa002c00d002e 0x26028800b057a 0xc08e80f108f5 0x1c00f80050002))) (w 0x850012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871561 : (runProg 5 (evenMask 217) (s1871561,get4 s1871561 0) p1871561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h69 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1871561 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4135,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z917,(R (R Z2961 u123 123) u125 125),Z917,Z917⟩,⟨(R u32 Z1412 32),Z3758,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u40 (R u8 Z2031 8) 40),(R Z3975 u15 15),(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩⟩,⟨⟨Z346,(R (R Z2616 u55 55) u59 59),Z4165,Z346⟩,⟨(R u69 Z1052 69),Z3177,(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R u32 Z1516 32),Z3828,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u98 Z2152 98),(R Z4027 u23 23),(R u98 Z2152 98),(R u98 Z2152 98)⟩⟩,⟨⟨Z647,(R (R Z2722 u55 55) u61 61),Z647,Z647⟩,⟨(R (R Z1179 u95 95) u119 119),Z3321,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1764,Z3875,Z1764,Z1764⟩,⟨Z2230,(R Z4056 u29 29),Z2230,Z2230⟩⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z2789,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1319 82),Z3639,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1892,Z3939,Z1892,Z1892⟩,⟨(R (R Z2326 u111 111) u125 125),Z4117,(R (R Z2326 u111 111) u125 125),(R (R Z2326 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z2488,Z4139,(R u69 (R u65 Z227 65) 69)⟩,⟨Z961,Z2966,Z961,Z961⟩,⟨Z1428,Z3763,Z1428,Z1428⟩,⟨Z2091,(R Z3979 u15 15),Z2091,Z2091⟩⟩,⟨⟨Z516,(R (R Z2641 u119 119) u123 123),Z516,Z516⟩,⟨Z1064,(R (R Z3201 u61 61) u64 64),Z1064,Z1064⟩,⟨Z1535,Z3837,Z1535,Z1535⟩,⟨(R u98 Z2161 98),(R Z4031 u23 23),(R u98 Z2161 98),(R u98 Z2161 98)⟩⟩,⟨⟨(R u69 Z659 69),(R (R Z2748 u119 119) u125 125),(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1215,Z3341,Z1215,Z1215⟩,⟨(R (R Z1794 u67 67) u97 97),Z3879,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,⟨Z2255,(R Z4061 u29 29),Z2255,Z2255⟩⟩,⟨⟨Z807,(R (R (R Z2881 u24 24) u55 55) u64 64),Z807,Z807⟩,⟨(R u82 Z1329 82),Z3716,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1936 98),Z3950,(R u98 Z1936 98),(R u98 Z1936 98)⟩,⟨Z2333,Z4121,Z2333,Z2333⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z2538 u81 81) u97 97),Z4148,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u82 Z997 82),Z3001,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1478,Z3791,Z1478,Z1478⟩,⟨(R (R Z2112 u73 73) u97 97),(R (R Z4017 u23 23) u27 27),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩,⟨⟨Z548,Z2652,Z548,Z548⟩,⟨(R u82 Z1107 82),Z3222,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z3854,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64)⟩,⟨(R (R Z2195 u47 47) u59 59),(R Z4039 u27 27),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z2753,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1235,Z3500,Z1235,Z1235⟩,⟨(R u98 Z1828 98),(R Z3924 u29 29),(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨Z2276,Z4103,Z2276,Z2276⟩⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R (R Z2933 u59 59) u61 61),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1370,Z3722,Z1370,Z1370⟩,⟨(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R Z3964 u15 15) u27 27),(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R (R Z1984 u7 7) u47 47) u55 55)⟩,⟨Z2357,Z4126,Z2357,Z2357⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),(R u98 (R u82 Z2586 82) 98),Z4155,(R u69 Z281 69)⟩,⟨(R u82 Z1009 82),(R (R Z3093 u59 59) u64 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3808,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2117,(R Z4023 u23 23),Z2117,Z2117⟩⟩,⟨⟨(R Z615 u68 68),Z2697,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u82 Z1120 82),(R u128 (R u127 Z3295 127) 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1742 98),Z3861,(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨(R (R Z2221 u111 111) u123 123),(R Z4051 u29 29),(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨Z721,Z2781,Z721,Z721⟩,⟨(R (R Z1282 u73 73) u81 81),Z3616,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1881,Z3931,Z1881,Z1881⟩,⟨(R (R Z2302 u47 47) u61 61),Z4112,(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨(R u82 Z910 82),Z2947,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3738,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u40 Z2019 40),(R Z3971 u15 15),(R u40 Z2019 40),(R u40 Z2019 40)⟩,⟨Z2363,Z4130,Z2363,Z2363⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u128 Z2477 128),Z4136,(R u1 Z104 1)⟩,⟨(R (R Z938 u23 23) u27 27),(R Z2962 u123 123),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u32 Z1413 32),Z3759,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2064,(R Z3976 u15 15),Z2064,Z2064⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z2620 u55 55) u59 59),Z4166,(R (R Z509 u66 66) u73 73)⟩,⟨(R u69 Z1057 69),(R (R Z3198 u61 61) u64 64),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨Z1532,Z3830,Z1532,Z1532⟩,⟨(R u98 Z2154 98),(R Z4028 u23 23),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R u69 Z652 69),(R (R Z2726 u55 55) u61 61),(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3333,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1766,Z3876,Z1766,Z1766⟩,⟨Z2233,(R Z4058 u29 29),Z2233,Z2233⟩⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z2800,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1322 82),Z3682,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u69 Z1893 69),(R Z3940 u15 15),(R u69 Z1893 69),(R u69 Z1893 69)⟩,⟨(R (R Z2328 u111 111) u125 125),Z4118,(R (R Z2328 u111 111) u125 125),(R (R Z2328 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z2499,Z4142,(R u69 (R u65 Z231 65) 69)⟩,⟨(R (R Z964 u67 67) u81 81),Z2989,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1429,Z3784,Z1429,Z1429⟩,⟨Z2093,(R Z3980 u15 15),Z2093,Z2093⟩⟩,⟨⟨Z521,(R (R Z2642 u119 119) u123 123),Z521,Z521⟩,⟨(R u69 Z1065 69),(R Z3203 u64 64),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1536,Z3839,Z1536,Z1536⟩,⟨Z2170,(R Z4032 u23 23),Z2170,Z2170⟩⟩,⟨⟨Z660,(R (R Z2750 u119 119) u125 125),Z660,Z660⟩,⟨(R (R Z1232 u72 72) u96 96),Z3445,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3881,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,⟨Z2256,(R Z4062 u29 29),Z2256,Z2256⟩⟩,⟨⟨Z810,(R u128 Z2900 128),Z810,Z810⟩,⟨(R u82 Z1331 82),Z3718,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1937 98),Z3957,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨Z2339,Z4122,Z2339,Z2339⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z2539 u81 81) u97 97),Z4150,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u82 Z998 82),Z3017,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1479,Z3801,Z1479,Z1479⟩,⟨(R (R Z2114 u73 73) u97 97),(R (R Z4018 u23 23) u29 29),(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩,⟨⟨Z557,Z2678,Z557,Z557⟩,⟨(R u82 Z1109 82),(R u128 (R u127 Z3291 127) 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3858,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩,⟨(R (R Z2196 u47 47) u59 59),(R Z4041 u27 27),(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨Z713,Z2755,Z713,Z713⟩,⟨Z1262,Z3505,Z1262,Z1262⟩,⟨(R (R Z1850 u68 68) u104 104),Z3928,(R (R Z1850 u68 68) u104 104),(R (R Z1850 u68 68) u104 104)⟩,⟨(R (R Z2297 u47 47) u61 61),Z4104,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z2934 u59 59) u61 61),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1381,Z3724,Z1381,Z1381⟩,⟨(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3965 u15 15) u29 29),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z2005 u104 104) u111 111) u119 119)⟩,⟨Z2358,Z4127,Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),(R u98 (R u82 Z2587 82) 98),Z4158,(R u69 Z340 69)⟩,⟨(R u82 Z1011 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3809,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z2145 98),(R Z4024 u23 23),(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨Z618,Z2699,Z618,Z618⟩,⟨Z1126,(R u128 (R u127 Z3296 127) 128),Z1126,Z1126⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3868,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,⟨(R (R Z2222 u111 111) u123 123),(R Z4053 u29 29),(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨Z752,Z2782,Z752,Z752⟩,⟨(R (R Z1285 u73 73) u81 81),Z3619,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u69 Z1882 69),Z3933,(R u69 Z1882 69),(R u69 Z1882 69)⟩,⟨Z2307,Z4113,Z2307,Z2307⟩⟩,⟨⟨(R u82 Z912 82),Z2958,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3739,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u40 (R u8 Z2020 8) 40),(R Z3972 u15 15),(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩,⟨Z2367,Z4131,Z2367,Z2367⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u128 Z2480 128),Z4137,(R u69 (R u65 Z221 65) 69)⟩,⟨Z948,(R (R Z2964 u123 123) u125 125),Z948,Z948⟩,⟨Z1423,Z3760,Z1423,Z1423⟩,⟨Z2076,(R Z3977 u15 15),Z2076,Z2076⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2630,Z4167,(R (R Z510 u66 66) u73 73)⟩,⟨Z1058,(R (R Z3199 u61 61) u64 64),Z1058,Z1058⟩,⟨Z1533,Z3833,Z1533,Z1533⟩,⟨(R u98 Z2157 98),(R Z4029 u23 23),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨Z654,Z2732,Z654,Z654⟩,⟨(R (R Z1181 u95 95) u119 119),Z3335,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1778,Z3877,Z1778,Z1778⟩,⟨Z2242,(R Z4059 u29 29),Z2242,Z2242⟩⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z2805,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1323 82),Z3684,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u69 Z1894 69),(R Z3943 u23 23),(R u69 Z1894 69),(R u69 Z1894 69)⟩,⟨Z2329,Z4119,Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z2525,Z4144,(R u69 (R u65 Z232 65) 69)⟩,⟨(R (R Z966 u67 67) u81 81),Z2994,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1441 u96 96),Z3786,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2096,(R Z3981 u23 23),Z2096,Z2096⟩⟩,⟨⟨Z544,(R (R Z2645 u119 119) u123 123),Z544,Z544⟩,⟨(R u69 Z1069 69),(R u128 Z3216 128),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨(R Z1552 u96 96),Z3840,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R (R Z2191 u47 47) u59 59),(R Z4033 u23 23),(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u69 Z664 69),(R Z2751 u125 125),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R (R Z1233 u72 72) u96 96),Z3458,(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨(R (R Z1796 u67 67) u97 97),(R Z3919 u15 15),(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,⟨Z2258,(R Z4063 u29 29),Z2258,Z2258⟩⟩,⟨⟨(R (R Z829 u72 72) u96 96),(R u128 Z2903 128),(R (R Z829 u72 72) u96 96),(R (R Z829 u72 72) u96 96)⟩,⟨(R u82 Z1332 82),Z3719,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1948 98),(R Z3961 u15 15),(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨Z2345,Z4123,Z2345,Z2345⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u98 (R u82 Z2577 82) 98),Z4152,(R u69 (R u65 Z239 65) 69)⟩,⟨(R u82 Z1000 82),Z3071,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1494 u95 95),Z3805,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2115 u73 73) u97 97),(R Z4020 u23 23),(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩,⟨⟨Z597,Z2680,Z597,Z597⟩,⟨(R u82 Z1113 82),(R u128 (R u127 Z3292 127) 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u98 Z1736 98),Z3859,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R Z2217 u111 111) u123 123),(R Z4043 u27 27),(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨Z716,Z2757,Z716,Z716⟩,⟨Z1265,Z3614,Z1265,Z1265⟩,⟨Z1852,Z3929,Z1852,Z1852⟩,⟨(R (R Z2299 u47 47) u61 61),Z4110,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨(R u82 Z907 82),(R (R Z2935 u59 59) u61 61),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3733,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3969 u15 15),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2008 u104 104) u111 111) u119 119)⟩,⟨Z2359,Z4128,Z2359,Z2359⟩⟩⟩,⟨⟨⟨(R u69 Z341 69),Z2594,Z4162,(R u69 Z341 69)⟩,⟨Z1023,(R (R Z3096 u59 59) u64 64),Z1023,Z1023⟩,⟨(R (R Z1499 u95 95) u125 125),Z3823,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z2148 98),(R Z4025 u23 23),(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u15 15) u29 29),Z2700,(R (R (R Z639 u5 5) u15 15) u29 29),(R (R (R Z639 u5 5) u15 15) u29 29)⟩,⟨(R Z1176 u95 95),(R u128 (R u127 Z3298 127) 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1746,Z3873,Z1746,Z1746⟩,⟨Z2223,(R Z4054 u29 29),Z2223,Z2223⟩⟩,⟨⟨Z755,Z2783,Z755,Z755⟩,⟨(R u18 Z1306 18),Z3620,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1886,Z3937,Z1886,Z1886⟩,⟨(R (R Z2323 u111 111) u125 125),Z4114,(R (R Z2323 u111 111) u125 125),(R (R Z2323 u111 111) u125 125)⟩⟩,⟨⟨(R u82 Z914 82),(R (R Z2959 u123 123) u125 125),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1394,Z3741,Z1394,Z1394⟩,⟨(R u40 (R u8 Z2021 8) 40),(R Z3973 u15 15),(R u40 (R u8 Z2021 8) 40),(R u40 (R u8 Z2021 8) 40)⟩,⟨Z2368,Z4132,Z2368,Z2368⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z2483 u104 104) u111 111),Z4138,(R u69 (R u65 Z226 65) 69)⟩,⟨Z952,Z2965,Z952,Z952⟩,⟨Z1424,Z3762,Z1424,Z1424⟩,⟨Z2077,(R Z3978 u15 15),Z2077,Z2077⟩⟩,⟨⟨Z512,Z2636,Z512,Z512⟩,⟨(R u69 Z1063 69),(R (R Z3200 u61 61) u64 64),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨Z1534,Z3835,Z1534,Z1534⟩,⟨(R u98 Z2160 98),(R Z4030 u23 23),(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R u69 Z658 69),(R (R Z2747 u119 119) u125 125),(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1212,Z3339,Z1212,Z1212⟩,⟨Z1789,Z3878,Z1789,Z1789⟩,⟨Z2250,(R Z4060 u29 29),Z2250,Z2250⟩⟩,⟨⟨Z804,Z2859,Z804,Z804⟩,⟨(R u82 Z1325 82),Z3686,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u69 Z1898 69),(R Z3945 u29 29),(R u69 Z1898 69),(R u69 Z1898 69)⟩,⟨Z2332,Z4120,Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z2537 u81 81) u97 97),Z4146,(R u69 (R u65 Z233 65) 69)⟩,⟨Z970,Z2997,Z970,Z970⟩,⟨(R Z1446 u96 96),Z3789,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2102,(R Z3985 u29 29),Z2102,Z2102⟩⟩,⟨⟨Z545,(R (R Z2646 u119 119) u123 123),Z545,Z545⟩,⟨(R Z1071 u81 81),(R u128 Z3218 128),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3847,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨(R (R Z2193 u47 47) u59 59),(R (R Z4034 u27 27) u29 29),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨Z671,(R (R Z2752 u119 119) u125 125),Z671,Z671⟩,⟨(R (R Z1234 u72 72) u96 96),Z3489,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u98 Z1827 98),(R Z3922 u23 23),(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2262,(R Z4064 u29 29),Z2262,Z2262⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z2912,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1369,Z3721,Z1369,Z1369⟩,⟨Z1958,(R (R Z3963 u15 15) u23 23),Z1958,Z1958⟩,⟨Z2356,Z4124,Z2356,Z2356⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R u98 (R u82 Z2583 82) 98),Z4154,(R u69 Z244 69)⟩,⟨(R u82 Z1007 82),(R (R Z3092 u59 59) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3806,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z2116 u73 73) u97 97),(R Z4022 u23 23),(R (R Z2116 u73 73) u97 97),(R (R Z2116 u73 73) u97 97)⟩⟩,⟨⟨Z614,Z2682,Z614,Z614⟩,⟨(R u82 Z1115 82),(R u128 (R u127 Z3293 127) 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 Z1739 98),Z3860,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2219 u111 111) u123 123),(R Z4047 u27 27),(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨Z719,Z2767,Z719,Z719⟩,⟨Z1274,Z3615,Z1274,Z1274⟩,⟨Z1866,Z3930,Z1866,Z1866⟩,⟨(R (R Z2300 u47 47) u61 61),Z4111,(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨(R u82 Z909 82),(R (R Z2938 u59 59) u61 61),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3735,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3970 u15 15),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z2009 u104 104) u111 111) u119 119)⟩,⟨Z2361,Z4129,Z2361,Z2361⟩⟩⟩,⟨⟨⟨(R u69 Z342 69),(R (R Z2615 u55 55) u59 59),Z4164,(R u69 Z342 69)⟩,⟨Z1051,(R u128 Z3115 128),Z1051,Z1051⟩,⟨Z1500,Z3826,Z1500,Z1500⟩,⟨(R u98 Z2151 98),(R Z4026 u23 23),(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u69 Z646 69),(R (R Z2721 u55 55) u61 61),(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u128 (R Z3316 u96 96) 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1763,Z3874,Z1763,Z1763⟩,⟨Z2229,(R Z4055 u29 29),Z2229,Z2229⟩⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z2787,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1316 82),Z3637,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u69 Z1887 69),Z3938,(R u69 Z1887 69),(R u69 Z1887 69)⟩,⟨(R (R Z2325 u111 111) u125 125),Z4115,(R (R Z2325 u111 111) u125 125),(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2960 u123 123) u125 125),(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u32 Z1407 32),Z3756,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u40 Z2025 40),(R Z3974 u15 15),(R u40 Z2025 40),(R u40 Z2025 40)⟩,⟨Z2435,Z4134,Z2435,Z2435⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871561 ok1871561)
