import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2567521 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 15638012103) (lf 1711436585662906428) (lf 17314234378)) (node (lf 8117414155484147122316) (lf 16443416787) (lf 3359063) (lf 8117414155484147122316)) (node (lf 1417261) (lf 123709890977949) (lf 117657945423896) (lf 1417261)) (node (lf 66524279136309) (lf 1941613) (lf 136353804124246) (lf 66524279136309))) (node (node (lf 3422740499) (lf 128657491869899) (lf 3293443) (lf 3422740499)) (node (lf 123705863954585) (lf 118761685827734) (lf 3490145) (lf 123705863954585)) (node (lf 792729753094504590) (lf 123709890961569) (lf 113260301500446) (lf 792729753094504590)) (node (lf 1531963) (lf 202317723697256) (lf 136355146301546) (lf 1531963))) (node (node (lf 10671562903) (lf 6510207053) (lf 3227941) (lf 10671562903)) (node (lf 127005338443943) (lf 119311441666201) (lf 3375473) (lf 127005338443943)) (node (lf 133603213631667) (lf 1612345848116068390) (lf 119858981978166) (lf 133603213631667)) (node (lf 68723570860077) (lf 1099011914909499570) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 17044376608779) (lf 12470512451469814947858) (lf 3350935) (lf 17044376608779)) (node (lf 1044936280432255142) (lf 53332555817045) (lf 3187075) (lf 1044936280432255142)) (node (lf 1499191) (lf 136904835915945) (lf 1966192) (lf 1499191)) (node (lf 1679561) (lf 2039929) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1368215) (lf 50033081294923) (lf 25636356158) (lf 1368215)) (node (lf 10551960982613777399830) (lf 48934106587207) (lf 3490135) (lf 10551960982613777399830)) (node (lf 12684992683) (lf 6510338139) (lf 138548666662936) (lf 12684992683)) (node (lf 66524279021593) (lf 68727060930637) (lf 128657491050586) (lf 66524279021593))) (node (node (lf 5570453523) (lf 7315628109) (lf 3449251) (lf 5570453523)) (node (lf 1417385) (lf 66526963769431) (lf 3342691) (lf 1417385)) (node (lf 96218677297294) (lf 63229100089443) (lf 126454441230366) (lf 96218677297294)) (node (lf 11584834534455804051482) (lf 1990771) (lf 138555109113976) (lf 11584834534455804051482))) (node (node (lf 14429659287) (lf 925775) (lf 3359023) (lf 14429659287)) (node (lf 127005875364007) (lf 1794139) (lf 3359091) (lf 127005875364007)) (node (lf 4094074931) (lf 127558852821190) (lf 131953610063926) (lf 4094074931)) (node (lf 139100906021045) (lf 66528306159701) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 32437673615379) (lf 133605361361107) (lf 3227973) (lf 32437673615379)) (node (lf 58827831877675) (lf 68725718605909) (lf 3416479) (lf 58827831877675)) (node (lf 11437260579666835947542) (lf 1925227) (lf 117661569302606) (lf 11437260579666835947542)) (node (lf 1630279) (lf 1693419988130136120) (lf 1630279) (lf 1630279)))) (node (node (node (lf 2885902347) (lf 58829979607051) (lf 2040049) (lf 2885902347)) (node (lf 88521357615255) (lf 12617996333166656897094) (lf 3440987) (lf 88521357615255)) (node (lf 15906250925) (lf 6376087639) (lf 119857237147676) (lf 15906250925)) (node (lf 136901614297257) (lf 132507057873101) (lf 126458870415456) (lf 136901614297257))) (node (node (lf 1237015) (lf 5302214727) (lf 3383707) (lf 1237015)) (node (lf 1368103) (lf 66526426865689) (lf 3178857) (lf 1368103)) (node (lf 1466419) (lf 133606435250403) (lf 136350046027806) (lf 1466419)) (node (lf 103916399648923) (lf 1666395641519685682) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 118209782210711) (lf 1513271053890732108) (lf 3277107) (lf 118209782210711)) (node (lf 7046766631) (lf 12765570287955624935450) (lf 3506547) (lf 7046766631)) (node (lf 12416622771) (lf 1908841) (lf 123157785346106) (lf 12416622771)) (node (lf 1135011022027194524) (lf 68727597867061) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 50031738740763) (lf 133055538430163) (lf 3342663) (lf 50031738740763)) (node (lf 58827831861259) (lf 53332555767837) (lf 3441023) (lf 58827831861259)) (node (lf 101717107957911) (lf 1630362445917274154) (lf 128656685744206) (lf 101717107957911)) (node (lf 118211393167559) (lf 16712016089) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 13892837519) (lf 129207314784459) (lf 3162371) (lf 13892837519)) (node (lf 87971601760398) (lf 118211661586583) (lf 3318163) (lf 87971601760398)) (node (lf 166030416928810) (lf 6376054815) (lf 95668115193886) (lf 166030416928810)) (node (lf 1116994424628740264) (lf 132507057627309) (lf 138553498501216) (lf 1116994424628740264))) (node (node (lf 30238650327059) (lf 113813011087502) (lf 3473695) (lf 30238650327059)) (node (lf 56628540203047) (lf 123709622509769) (lf 3457387) (lf 56628540203047)) (node (lf 11289668611578937106450) (lf 1892455) (lf 1425454) (lf 11289668611578937106450)) (node (lf 103366643761306) (lf 133605898215603) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 972878685320454294) (lf 63228026216531) (lf 3522871) (lf 972878685320454294)) (node (lf 15637749927) (lf 120960977617050) (lf 3408249) (lf 15637749927)) (node (lf 12685090997) (lf 1621357445551800360) (lf 1785946) (lf 12685090997)) (node (lf 4228309039) (lf 139104664576181) (lf 4228309039) (lf 4228309039))) (node (node (lf 120409073901723) (lf 7852466261) (lf 3457359) (lf 120409073901723)) (node (lf 129205167055019) (lf 105181121517887267174711324) (lf 86871619387416) (lf 129205167055019)) (node (lf 101167352135830) (lf 129758144512202) (lf 138552290541646) (lf 101167352135830)) (node (lf 14430101703) (lf 68727329366109) (lf 14430101703) (lf 14430101703))))) (node (node (node (node (lf 1237135) (lf 15638143177) (lf 1711436585126035516) (lf 1237135)) (node (lf 1302559) (lf 14832836821) (lf 3408215) (lf 1302559)) (node (lf 4094009387) (lf 121510733455517) (lf 119856968712216) (lf 4094009387)) (node (lf 66524279136297) (lf 68727060930667) (lf 138552827412566) (lf 66524279136297))) (node (node (lf 5570224147) (lf 630859) (lf 3326211) (lf 5570224147)) (node (lf 123705863938201) (lf 118211594469526) (lf 3514795) (lf 123705863938201)) (node (lf 96768768688294) (lf 15101272225) (lf 117658348077086) (lf 96768768688294)) (node (lf 33539064487963) (lf 16175177961) (lf 138554169589866) (lf 33539064487963))) (node (node (lf 100615985504407) (lf 7583948877) (lf 3309861) (lf 100615985504407)) (node (lf 12282306727) (lf 136903762043033) (lf 3441009) (lf 12282306727)) (node (lf 102266796671155) (lf 1612345298024710182) (lf 123157516910646) (lf 102266796671155)) (node (lf 68723570860061) (lf 133605831098546) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 32437673631771) (lf 12470512453668838203410) (lf 3547567) (lf 32437673631771)) (node (lf 1400875) (lf 53332555817037) (lf 3219847) (lf 1400875)) (node (lf 31339772698647) (lf 132506789159081) (lf 1982578) (lf 31339772698647)) (node (lf 1745097) (lf 66528306077785) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1630359) (lf 58829174317131) (lf 2072825) (lf 1630359)) (node (lf 1288081174635470874) (lf 48934106587159) (lf 3539287) (lf 1288081174635470874)) (node (lf 11611234445) (lf 6510338135) (lf 86871887822876) (lf 11611234445)) (node (lf 101717107974297) (lf 68727060930605) (lf 131956025983066) (lf 101717107974297))) (node (node (lf 117108525703317) (lf 14832738507) (lf 3482023) (lf 117108525703317)) (node (lf 1482921) (lf 53332287348761) (lf 3408231) (lf 1482921)) (node (lf 132503030849709) (lf 194620672491619) (lf 128653464518686) (lf 132503030849709)) (node (lf 11584834534455803985946) (lf 63228563054643) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 118209782161559) (lf 7584096333) (lf 3408175) (lf 118209782161559)) (node (lf 15503581351) (lf 51133398278171) (lf 3391859) (lf 15503581351)) (node (lf 7852171315) (lf 127558852821158) (lf 136351656640566) (lf 7852171315)) (node (lf 103916399599773) (lf 66528306159669) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 50029859659795) (lf 133605361377491) (lf 3293509) (lf 50029859659795)) (node (lf 32438747488267) (lf 68725718605901) (lf 3359103) (lf 32438747488267)) (node (lf 11437260579666835849238) (lf 59930564976683) (lf 119860592590926) (lf 11437260579666835849238)) (node (lf 56630687948871) (lf 1693419987324829752) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 5033385995) (lf 12175328519691929477130) (lf 2040033) (lf 5033385995)) (node (lf 88521357615247) (lf 12617996333166656897046) (lf 3473755) (lf 88521357615247)) (node (lf 15906349229) (lf 6376087631) (lf 123155772080156) (lf 15906349229)) (node (lf 136901614297241) (lf 132507057873069) (lf 128657893703776) (lf 136901614297241))) (node (node (lf 30238650343447) (lf 1504253957890457670) (lf 3326231) (lf 30238650343447)) (node (lf 30239724216359) (lf 66526963769369) (lf 3309929) (lf 30239724216359)) (node (lf 32439284441139) (lf 15705358563) (lf 138549069316126) (lf 32439284441139)) (node (lf 102816351084699) (lf 1666395090623021106) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14429905047) (lf 1728595) (lf 3359031) (lf 14429905047)) (node (lf 7046897705) (lf 12765570287405265141786) (lf 3309941) (lf 7046897705)) (node (lf 12685058227) (lf 66528037642343) (lf 131953878499386) (lf 12685058227)) (node (lf 4228341815) (lf 13724918087124272185396) (lf 4228341815) (lf 4228341815))) (node (node (lf 102815008792731) (lf 1744981) (lf 3244363) (lf 102815008792731)) (node (lf 102816082665643) (lf 68725987057741) (lf 3473791) (lf 102816082665643)) (node (lf 101717107859607) (lf 1630361895557480490) (lf 131955220676686) (lf 101717107859607)) (node (lf 13893181639) (lf 16712016057) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 13892968591) (lf 129207314800843) (lf 3187075) (lf 13892968591)) (node (lf 87421510402190) (lf 118761685926086) (lf 3375457) (lf 87421510402190)) (node (lf 166030416928806) (lf 6375989279) (lf 100066161770526) (lf 166030416928806)) (node (lf 1116994424628740248) (lf 1135037413930401964) (lf 131956831289446) (lf 1116994424628740248))) (node (node (lf 47830836371475) (lf 13893189774) (lf 3490079) (lf 47830836371475)) (node (lf 1324114368627277863) (lf 136904298930391) (lf 3244397) (lf 1324114368627277863)) (node (lf 102816619602099) (lf 57731273482279) (lf 1490998) (lf 102816619602099)) (node (lf 102816283967642) (lf 134156727894226) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 972878685320454292) (lf 63227757748243) (lf 3359035) (lf 972878685320454292)) (node (lf 12416589993) (lf 120960977551514) (lf 3424633) (lf 12416589993)) (node (lf 16443187381) (lf 132506789404873) (lf 1835104) (lf 16443187381)) (node (lf 4228309023) (lf 134706483601589) (lf 4228309023) (lf 4228309023))) (node (node (lf 102265185861787) (lf 7852499029) (lf 3490127) (lf 102265185861787)) (node (lf 102266259734699) (lf 123709890978005) (lf 100065759117336) (lf 102266259734699)) (node (lf 101167352037526) (lf 129758144512170) (lf 119861129461846) (lf 101167352037526)) (node (lf 15503843527) (lf 68727329235005) (lf 15503843527) (lf 15503843527))))) (node (node (node (node (lf 1368207) (lf 127557845983430) (lf 1139544861982818492) (lf 1368207)) (node (lf 34636696870935) (lf 16443449557) (lf 3424599) (lf 34636696870935)) (node (lf 7315365933) (lf 121510733389981) (lf 123155503644696) (lf 7315365933)) (node (lf 66524279136281) (lf 68726792478797) (lf 123159932829786) (lf 66524279136281))) (node (node (lf 3422773267) (lf 761933) (lf 3350935) (lf 3422773267)) (node (lf 123156108116120) (lf 1777753) (lf 3162467) (lf 123156108116120)) (node (lf 96768768688270) (lf 123709823844512) (lf 119857371365406) (lf 96768768688270)) (node (lf 32439015923739) (lf 16175145137) (lf 136355548954736) (lf 32439015923739))) (node (node (lf 118208171548823) (lf 7584096335) (lf 3326245) (lf 118208171548823)) (node (lf 127005875314855) (lf 123709622395033) (lf 3457393) (lf 127005875314855)) (node (lf 133053122248883) (lf 128108608413863) (lf 126456051843126) (lf 133053122248883)) (node (lf 68723570810909) (lf 2007157) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 50029859676187) (lf 120410953392339) (lf 3178821) (lf 50029859676187)) (node (lf 32438747504683) (lf 68725987057755) (lf 3375485) (lf 32438747504683)) (node (lf 30239992635415) (lf 1117020816129196200) (lf 2031736) (lf 30239992635415)) (node (lf 1745101) (lf 1693419988130267224) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1630375) (lf 58829979639883) (lf 2072817) (lf 1630375)) (node (lf 1288081174635470870) (lf 48934106488855) (lf 3359067) (lf 1288081174635470870)) (node (lf 15906218155) (lf 6510338127) (lf 1277980) (lf 15906218155)) (node (lf 136901614297269) (lf 13429734148749316948012) (lf 136354072559706) (lf 136901614297269))) (node (node (lf 116560313385109) (lf 15906480331) (lf 3514795) (lf 116560313385109)) (node (lf 1482925) (lf 66526426882073) (lf 3424615) (lf 1482925)) (node (lf 132503030849705) (lf 194621209362531) (lf 131951999451166) (lf 132503030849705)) (node (lf 11584834533905444192282) (lf 1666395641519816786) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 12282224791) (lf 794701) (lf 3457327) (lf 12282224791)) (node (lf 15503646887) (lf 12765570287955625001034) (lf 3424627) (lf 15503646887)) (node (lf 4094107701) (lf 127558852591782) (lf 138550679928886) (lf 4094107701)) (node (lf 139100906021037) (lf 68727329415221) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 32437673615371) (lf 119861130461395) (lf 3342661) (lf 32437673615371)) (node (lf 58827831894059) (lf 68725718605853) (lf 3383707) (lf 58827831894059)) (node (lf 11437260579116744491030) (lf 1630362445917470794) (lf 123159127523406) (lf 11437260579116744491030)) (node (lf 179227241070663) (lf 16712114361) (lf 179227241070663) (lf 179227241070663)))) (node (node (node (lf 13691617421) (lf 120410416455883) (lf 1974497) (lf 13691617421)) (node (lf 87971601793174) (lf 12617996333166656798742) (lf 3490139) (lf 87971601793174)) (node (lf 1433647) (lf 6376087583) (lf 136349911810076) (lf 1433647)) (node (lf 136901614280857) (lf 139104127639757) (lf 131956428636256) (lf 136901614280857))) (node (node (lf 47830836387863) (lf 113813078204559) (lf 3359007) (lf 47830836387863)) (node (lf 56628003282983) (lf 123709622509781) (lf 3342697) (lf 56628003282983)) (node (lf 63225878454323) (lf 16242229475) (lf 100067235512366) (lf 63225878454323)) (node (lf 103366643826858) (lf 134706483716275) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 119309428072601) (lf 63227757764691) (lf 3424567) (lf 119309428072601)) (node (lf 11879653543) (lf 120410684874907) (lf 3252619) (lf 11879653543)) (node (lf 12148170901) (lf 62129454243881) (lf 1687630) (lf 12148170901)) (node (lf 4228341807) (lf 136905641320661) (lf 4228341807) (lf 4228341807))) (node (node (lf 120407194837147) (lf 5973385299) (lf 3408207) (lf 120407194837147)) (node (lf 129204361732267) (lf 68725987057693) (lf 3506559) (lf 129204361732267)) (node (lf 828762948696850582) (lf 130307900137643) (lf 133054732320846) (lf 828762948696850582)) (node (lf 127008023060679) (lf 16711884985) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 113811198828687) (lf 119860593524939) (lf 3227907) (lf 113811198828687)) (node (lf 88521357631641) (lf 118761685926038) (lf 3408225) (lf 88521357631641)) (node (lf 1360121175480811558) (lf 1843297) (lf 102265185058846) (lf 1360121175480811558)) (node (lf 1116994424628641944) (lf 1135039063399170220) (lf 136354877866086) (lf 1116994424628641944))) (node (node (lf 47832447049751) (lf 13893157006) (lf 3522847) (lf 47832447049751)) (node (lf 100617059377319) (lf 123709622509721) (lf 3309933) (lf 100617059377319)) (node (lf 133602945179827) (lf 1612345848116297798) (lf 113261912113206) (lf 133602945179827)) (node (lf 1548349) (lf 134156727894194) (lf 1548349) (lf 1548349))) (node (node (lf 1269787) (lf 63228026183699) (lf 3391803) (lf 1269787)) (node (lf 15637815465) (lf 120410617757850) (lf 3449251) (lf 15637815465)) (node (lf 16443220149) (lf 132506789404841) (lf 1884262) (lf 16443220149)) (node (lf 4228243487) (lf 1117027414004367540) (lf 4228243487) (lf 4228243487))) (node (node (lf 119857371906203) (lf 14564368595) (lf 3211601) (lf 119857371906203)) (node (lf 128654538801323) (lf 123709890977997) (lf 1245208) (lf 128654538801323)) (node (lf 100617260679318) (lf 129758144315562) (lf 123159664394326) (lf 100617260679318)) (node (lf 15503909063) (lf 1711436585663037532) (lf 15503909063) (lf 15503909063))))) (node (node (node (node (lf 1630351) (lf 1663051) (lf 778303) (lf 1630351)) (node (lf 1288081172555055126) (lf 1761367) (lf 3473751) (lf 1288081172555055126)) (node (lf 11879686315) (lf 139103053766813) (lf 136349643374616) (lf 11879686315)) (node (lf 66524279119897) (lf 68726792478765) (lf 126458467762266) (lf 66524279119897))) (node (node (lf 5570256915) (lf 893005) (lf 3416479) (lf 5570256915)) (node (lf 160532187676712) (lf 66526426882133) (lf 3309923) (lf 160532187676712)) (node (lf 96768768655502) (lf 1859683) (lf 123155906297886) (lf 96768768655502)) (node (lf 11584834534455804051498) (lf 132506990739632) (lf 138554572243056) (lf 11584834534455804051498))) (node (node (lf 12282175639) (lf 794703) (lf 3326247) (lf 12282175639)) (node (lf 12282355879) (lf 9150593986187708924056) (lf 3482023) (lf 12282355879)) (node (lf 133053390684339) (lf 127008828350631) (lf 128655075131446) (lf 133053390684339)) (node (lf 103916399665309) (lf 68727597867123) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 50031738724379) (lf 133605092925651) (lf 3195205) (lf 50031738724379)) (node (lf 58827026571307) (lf 53332555816989) (lf 3391869) (lf 58827026571307)) (node (lf 11437260579666835947558) (lf 1117024664621220008) (lf 2064508) (lf 11437260579666835947558)) (node (lf 14228750536) (lf 1693419988130267192) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 108862792450190) (lf 50033081278475) (lf 2072801) (lf 108862792450190)) (node (lf 10551960982613777399830) (lf 47834326425623) (lf 3391835) (lf 10551960982613777399830)) (node (lf 12685025453) (lf 6510338079) (lf 113260167282716) (lf 12685025453)) (node (lf 101717107875993) (lf 139104396091627) (lf 138553095848026) (lf 101717107875993))) (node (node (lf 116560313417877) (lf 1695823) (lf 3547567) (lf 116560313417877)) (node (lf 12081004712) (lf 66526963769429) (lf 3457383) (lf 12081004712)) (node (lf 131953275011240) (lf 194621209395299) (lf 133051511095326) (lf 131953275011240)) (node (lf 103916399648939) (lf 1666395641519816754) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14429708439) (lf 925793) (lf 3522863) (lf 14429708439)) (node (lf 3825541159) (lf 12765570287955625000986) (lf 3473779) (lf 3825541159)) (node (lf 7852236853) (lf 127008761233574) (lf 1523770) (lf 7852236853)) (node (lf 139100906021021) (lf 68727597867093) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 50029859659787) (lf 133055269994707) (lf 3162439) (lf 50029859659787)) (node (lf 58827026554891) (lf 68725987057749) (lf 3408255) (lf 58827026554891)) (node (lf 101717107957927) (lf 1630362445917470762) (lf 126457662455886) (lf 101717107957927)) (node (lf 179227241136199) (lf 136905641238745) (lf 179227241136199) (lf 179227241136199)))) (node (node (node (lf 11745353871) (lf 129206509478091) (lf 138555110064352) (lf 11745353871)) (node (lf 87971601793166) (lf 12617996332616565440534) (lf 3244381) (lf 87971601793166)) (node (lf 1360121175480811558) (lf 6376054863) (lf 138548935098396) (lf 1360121175480811558)) (node (lf 833265998702641304) (lf 139104127639725) (lf 136354475212896) (lf 833265998702641304))) (node (node (lf 47832447000599) (lf 13893189830) (lf 3440927) (lf 47832447000599)) (node (lf 56628540153895) (lf 119311441764505) (lf 3391851) (lf 56628540153895)) (node (lf 63225878470707) (lf 16242262243) (lf 102266258800686) (lf 63225878470707)) (node (lf 103366643826842) (lf 134706483585203) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 972878684850667668) (lf 63228026200147) (lf 3473719) (lf 972878684850667668)) (node (lf 12416524455) (lf 120960977617098) (lf 3375481) (lf 12416524455)) (node (lf 16443154611) (lf 66527500754985) (lf 1753174) (lf 16443154611)) (node (lf 4228341791) (lf 136905641320629) (lf 4228341791) (lf 4228341791))) (node (node (lf 120409073885339) (lf 6241820755) (lf 3440975) (lf 120409073885339)) (node (lf 129205167038635) (lf 105180088500219139439820828) (lf 3539327) (lf 129205167038635)) (node (lf 101167352135846) (lf 129207851638955) (lf 136353267253326) (lf 101167352135846)) (node (lf 127008023109831) (lf 2072701) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 1812127763) (lf 128656686547147) (lf 3260675) (lf 1812127763)) (node (lf 123705863954589) (lf 972895731106496662) (lf 3440993) (lf 123705863954589)) (node (lf 97318524510375) (lf 1585320401457348696) (lf 1294366) (lf 97318524510375)) (node (lf 1116994424494424216) (lf 1974385) (lf 138553901154406) (lf 1116994424494424216))) (node (node (lf 10256777044238889312274) (lf 113813011087502) (lf 3178789) (lf 10256777044238889312274)) (node (lf 11745435815) (lf 136903762043081) (lf 3285391) (lf 11745435815)) (node (lf 133603213615283) (lf 1612345848116297766) (lf 117659958689846) (lf 133603213615283)) (node (lf 68723570860085) (lf 134156727763122) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 17044376608787) (lf 12470404365078758055954) (lf 3522875) (lf 17044376608787)) (node (lf 15637881001) (lf 1810525) (lf 3539321) (lf 15637881001)) (node (lf 16443154581) (lf 136904835915977) (lf 1917034) (lf 16443154581)) (node (lf 21743960140) (lf 1135043461982617780) (lf 21743960140) (lf 21743960140))) (node (node (lf 119859250954395) (lf 14832804051) (lf 3162451) (lf 119859250954395)) (node (lf 128655344107691) (lf 139103322218715) (lf 113259898847256) (lf 128655344107691)) (node (lf 1515577) (lf 129207784521898) (lf 126458199326806) (lf 1515577)) (node (lf 14564270279) (lf 1711436585663037500) (lf 14564270279) (lf 14564270279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10d22d5c26b0535 0x137426d443589da 0x136c26e84c28b5b 0x16be001823c8987) (w 0xa942d8c1f90542 0x16d619883488b67 0x1122160c2c103cd 0x137424f45b789da)) (q (w 0xd4c1f244db89b6 0x16ee21a849a8b73 0x10b42dec4f50811 0x10222dfc08d0876) (w 0x135c2e0c43109d6 0x171627684d68b87 0x126c275c4ed09d5 0x13b422d45c78812))) (q (q (w 0x12be21584ae88b7 0x1411e45c98686 0x13ae27584d68b97 0x114a2e6c5c30b71) (w 0x86c16b44538b8a 0x173e0f482368b8b 0xd9a2e8c1f7046d 0x10bc21e45d381b2)) (q (w 0x175607c8128887b 0x2e408b45d7818e 0x176e063817a8bb3 0x13022ebc01b0bad) (w 0x7a411f45b78b6e 0x177e0f4823c8bbb 0x15462a8824f0aa5 0x15822a9c5c307d1)))) (q (q (q (w 0x178620685c3849e 0x75429c45e38ab6 0x14ec0ed851e8bcb 0x17a6038808a8bcf) (w 0xd922f5c0510135 0xf7a1a2c201068a 0x6fc1ff45ed82b6 0x130c1d045ef87a2)) (q (w 0x130e1c1835307d6 0x17c60ed80330119 0x159a2f9c0a30ab5 0x17d62ac855b05fe) (w 0x77c24b84d508d1 0x3241a542f785ee 0x159c0e7854e8bef 0x139c274849c8bf3))) (q (q (w 0x128625184a08bf7 0x11ea2fec4c708f1 0x10a422a447b8946 0x17fe0e9851c88ab) (w 0x126c246c4ed0919 0x77c212846c8c03 0x13c42044603888a 0xb0615b82c089e3)) (q (w 0x155a302c42b0899 0x155a303c55b0616 0x1212304c51f0632 0x182e21b848589ba) (w 0x13b4240460d852a 0x147a307c4d70903 0x131c279461183ae 0x46c226c409089a))))) (q (q (q (q (w 0x113e217844e8c27 0x152a30ac0c902f9 0x185e2a1853f0552 0x10ea30cc4e909cd) (w 0x1834043442d885a 0x187623281de8c37 0x109605384250889 0x48a222c0790135)) (q (w 0x76429c461f81f2 0x155429d801d0c43 0x189607c837c8c47 0xdea313c01d0135) (w 0x13a424746298662 0xb3c241c483091f 0x18b60fb823c8c57 0x10e2317c4ad0681))) (q (q (w 0x10a431746318bfa 0x3041ae834c8853 0x14640eb85368c5f 0x7740ea851c8a6f) (w 0x3241a645378a6e 0x18d606481288c67 0x10542b283530ac1 0x9642b146378826)) (q (w 0x77429c46398ab2 0xd4c1a0463b8a3e 0x14bc194852a8c7b 0xbe0aa802e8c7f) (w 0x13d21ccc399074d 0x10ac26244f58946 0x166417685848857 0x44c1be44c58a26)))) (q (q (q (w 0x7ec11e45138212 0x674055819a8c83 0x6762db83a08337 0x1322266c4dd0999) (w 0x7e411e44c989da 0x16de00d823c89db 0x27404a464383f2 0x191e0fc800e8c8b)) (q (w 0x8f2324c4d707d5 0x5640db464b8016 0x186426c464d82a2 0x193e27084188c33) (w 0x19460538001087e 0x14c2329c2b307d1 0x13a42654655878e 0x132c27484aa8caf))) (q (q (w 0x132e32a85328957 0x106620d84190001 0xec220dc00d0479 0x192c04d4655878e) (w 0x196e08380fe8cb3 0xb6232ec41b0251 0x10bc22f465f80f2 0x117e0c28652885f)) (q (w 0x26222dc45b09c9 0xe041bd46538032 0x93c2b9466181c6 0x19961a983ea8cc7) (w 0x12e2333c0d50c8d 0x43c09244b9898e 0x35409246698212 0x19b627484b68cd7)))))) (q (q (q (q (q (w 0x11fa337c42f034d 0x19c6232847f89c2 0x14e2339c3c70af1 0x8da33ac609003a) (w 0xc5c2aa821b001a 0x19de2ab83110ab2 0x155c18b82370aa9 0x157233dc00d0cf3)) (q (w 0xd4431b83270692 0x130425b83a106da 0x11242258431084e 0x101c33a82350236) (w 0x81c2ab83170aaa 0x159c20a85610706 0x2c420d8607081e 0x155433d86770abe))) (q (q (w 0x1592225c557062e 0x8f42aa44b7830a 0x19de004809a8ceb 0xa740f882b503cd) (w 0x7c4150467b8546 0x172e00685ca83e3 0x147c2ac82d50135 0x155233ec31b0626)) (q (w 0x34151867d0b96 0x8e422580050012 0x158233ec00d000a 0xc8c04c467f8492) (w 0xc6c186851f0ab6 0x34150867d0aaa 0x112e22580050012 0x12b233ec26b05b9)))) (q (q (q (w 0x67408d44ad89ba 0x13761918094833b 0x79a340c2fd05b5 0x70c286468385fa) (w 0x2400682a28d0b 0x1a2614181e68d0f 0x1552345c01d0475 0x103c2b3468d8032)) (q (w 0x156a348c3c70d1f 0xc6c33a467b8cf6 0x1a4e056812e8ceb 0x79a34ac2a30aad) (w 0x14ea15ac2b50572 0x1a5e0bf818502f6 0x182434cc1f90545 0x155a34dc2d500f2))) (q (q (w 0x1a6c2ac831109da 0x26404f807e8d37 0xc2418a855b0a3e 0x130c2ae469d8ab2) (w 0x13f40fd82ad0d2e 0x15942b08567047a 0x104c20a840f0142 0x26434c85570c0e)) (q (w 0xc3c33d44c38896 0x157c261851f0c12 0x1a7416a821b042a 0xb5414e44c38d36) (w 0x15642ab80990646 0xc4c18b851f0ab6 0x130c2aa831b061a 0x19ee1a7855c8987))))) (q (q (q (q (w 0x130c18d809b0a3d 0x155422586468d37 0x26c304469b8d36 0x1822261c4c30d36) (w 0x1a6e261822f0d1a 0x156418a80190a3d 0x1a6c15082b5042a 0x147a11ac4c3046a)) (q (w 0x8d42ad830f0d1a 0x67a11ac4c3045e 0xb5426e469b8152 0xc6c28f82a30542) (w 0xc4c2ac830d0ab6 0x8d42aa83170aae 0x157a11ac4c3000e 0x38c076838106fa))) (q (q (w 0x14e40e1811907fe 0x153c286844909ce 0x1d42188427002e 0x135c26c809900f2) (w 0xf1c18d83e90a3e 0x8dc34b85670aaa 0x1594207832305b6 0xa9415e82bb09fa)) (q (w 0x101c13585630542 0x19e415182350896 0x1a3411c4427846a 0xc3418785550a3e) (w 0x109e11a84270ab6 0x10c62aa8235046d 0x109e21385590626 0x156417e82b50541)))) (q (q (q (w 0x10c418683130ab6 0x109e11a8679084e 0x109c11a80070475 0x10c620a867e846b) (w 0x8d611a84498aaa 0x1592225c2fb0d05 0x13661e384c38826 0x155226ec2ad07d1)) (q (w 0x109c2ad830d03f2 0x147a11ac2350c0e 0x156c187830d809e 0xca42af4427846a) (w 0x85411c46078aba 0xc005829b056a 0x13c28f831b0aaa 0x19d211cc427046a))) (q (q (w 0xa64027851f0006 0xc3211cc2350472 0x8e42ac8235062a 0xa6625c83708473) (w 0x182411a868d0c95 0x8e42ab83170aaa 0x8e63028118846b 0x77c000864f08c9)) (q (w 0x109e0a0817c861b 0x29a232c1410375 0x9ac14e46038c06 0x193e10d82368c13) (w 0xb622ddc5bb063d 0x22233ac2dd0456 0x154a33cc319006a 0x171c18f4697878e))))))) (q (q (q (q (q (q (w 0x1a7624784ee8b8f 0xb9434fc409059a 0x83c18646a18612 0xedc1ee42098412) (w 0x1e40db420f82ae 0xdcc0d283b2876f 0xf761c1836c834b 0x4a2351c1f70545)) (q (w 0x103c0e8466b8cd6 0x1806300831e8d4b 0x128c26846a7859e 0xde2354c495075a) (w 0xef21cac217072a 0x182c04646ab8282 0x183404446ad8526 0x23a306c1db007a))) (q (q (w 0x77a047c4a30876 0x13d4244443b88da 0x127418f446d8812 0x102224ec4e709d2) (w 0xbd42e344f589de 0x30c0c7817a8d5f 0x1ace17285c68d63 0x102427384e909dd)) (q (w 0xffa277c3fd09cf 0x76c29a46b589ca 0x1ade006834a8a6b 0x122235cc4f30811) (w 0x10bc27b44898946 0x8ca0d6c409035a 0x11e627984c708f2 0x1162263c4e507f9)))) (q (q (q (w 0x5a427b845988c6 0xdc0c284638812 0xa6c005829c89e7 0x8ec00382368537) (w 0x1af60e181a88d77 0x5e223cc4790811 0x22235fc1770012 0xd4c19e46c1807a)) (q (w 0x1b1606d817a8d87 0x127e24f84850525 0x77a363c0c50695 0x1804166446988d2) (w 0x1b260fd834e8c03 0x174e1a485d3069d 0x117622e84e909e9 0x7a414f44e98356))) (q (q (w 0x11ae23581de8d97 0xfaa366c3150811 0x76c0c286cd09d6 0xf0c0ab83de89d7) (w 0x1a1c0bd46cd8776 0x19c633881de8d9f 0x5a224ac4a30929 0x8741bc44a3807a)) (q (w 0x1b4e00280988da3 0x146222ec45d0351 0x86c35d45358a6a 0x102434e82ce8dab) (w 0x1b5e00c823c8d3b 0x17c236cc60f0521 0x11c358430f861e 0x1ac60ed86c08be3))))) (q (q (q (q (w 0x1a9a359c3090d65 0x108400046a78612 0x108e21180008843 0x220ec41d0001) (w 0x10fc0534001883e 0x10fe22080a6883f 0x77a053c443014d 0x13dc20441df88ce)) (q (w 0x110627084a48813 0x77a221c4e108dd 0x135420e41df89c6 0x10fe26a843e883b) (w 0x2233c4d508d1 0x12642104001897e 0x11a624c846a8843 0x111a219c4610865))) (q (q (w 0x1184211444788c2 0xd1606c83448847 0x1ac2107c281041d 0x6411d44618632) (w 0x11be36c85b888d7 0x9b224cc0cd0285 0x123c23a44a583fa 0x12fe03386bc88eb)) (q (w 0x5f2215c42b0741 0xd5c30144d5800a 0x6dc08480fc89c3 0x6427644e38376) (w 0x16e610a86ba89ef 0xf0a1e0c2530781 0x22a358c3bd0502 0x8ea318c2330c62)))) (q (q (q (w 0x6432046bd840e 0x1b6600c862c8d83 0xb62047c08f0b79 0xa8a36dc05d04a6) (w 0x11d416646dd83fa 0xb3c241829288eb 0x134424a82ce8907 0xdfc086839c8dbf)) (q (w 0x1b8e01b82928dc3 0x1ab615680350d59 0x4141c684690979 0x186e0f5861a897b) (w 0x262372c04f0131 0x94c14e46e78c96 0x1bae26684908dd3 0xa8a354c6a90599))) (q (q (w 0x27c31d46ed800e 0x98633882608ddf 0xd6234fc20d0d3d 0x11414e46f181a6) (w 0x1bd61c183fc8de7 0x1b321c6c4bb0719 0xcc41bc44bb8662 0x1be602582a08def)) (q (w 0x98a37dc3d90779 0x98e14882950046 0x1bc61f286f107d1 0xbe6233849705f1) (w 0x119e1c8821906f1 0x100224bc0530db9 0xf1c37a449d893a 0xd3c100834a8deb)))))) (q (q (q (q (q (w 0x1bfe01e808c8dfb 0xf7a24fc49f063d 0xbd418f470182ba 0x1c160fe82a08e07) (w 0x6ec0dc81530289 0x1c1e0f58290828b 0xb6a384c0310dd1 0x87c16d470b840e)) (q (w 0xc1418181e68e1b 0x5ec0a881468607 0x134066814782fa 0x1c3e1c88378860b) (w 0x1c4627884cd0759 0x11b623682590e0d 0x1afa383c141036d 0x85c11b46bf8282))) (q (q (w 0x1c4e10385ce846f 0x171238ac1f70691 0x8542e845c584fa 0x1c6608680fa8e2f) (w 0xa42371c2ab0dc5 0xa0c2e241ed83da 0x1c6e10d85d08b8b 0x1002387c2170e1d)) (q (w 0xf1c20045fb8bf6 0x136e26d831e8e3b 0x2de1ab80b7067d 0xf4a38fc0190135) (w 0xd321e9c46909a6 0x9e41e944d386a2 0x9e620183fd029e 0x4e21e9c5bb0bd1)))) (q (q (q (w 0x334364413988a2 0x16ee10386ba88a3 0x174a390c27d04e1 0x8f2391c3490406) (w 0x96414941f383e6 0x1c9e12c82908e4b 0x174a24ec2f50939 0x32c19945d38662)) (q (w 0x14f2394c0f9024e 0xa82395c543048e 0x93c2a4472d83f2 0x1cc615e82a08e5f) (w 0x1cba399c2490a79 0x3e40dd472f8822 0x1cde33285448e6b 0x1ce6034806d0845))) (q (q (w 0x1086035806f0841 0x1cee0dc81530375 0xeea39ec2e70d4d 0x6e2142c28504fa) (w 0xcc4142473f81f2 0x1c9c12c862a8e83 0x1d0e00681288c57 0x4a2341c2830d05)) (q (w 0x17ea32dc1270cb6 0x3041a545fb878e 0x1cc04f80968e8b 0x1d2600e823c8e8f) (w 0x872240c4810c91 0x1d2e1bf837b045a 0x1b8637b83310dc1 0xf5e09f83d70779))))) (q (q (q (q (w 0x48a3a6c0070541 0xfd4150474f8182 0x1034296475182f6 0x1d5612785268ea7) (w 0x12ae1a184ab0759 0xb623abc0090541 0x113c08e42838506 0xa0e14181e68eb3)) (q (w 0xa823adc15303a1 0x55c0a1475d8e42 0xffa3afc3c30776 0x9ac1e14761870e) (w 0xeec0ab83c28ec7 0x50c1e1476584d6 0xa0a3b2c26b0eca 0x3240bd42838cea))) (q (q (w 0x1da600e86588ecf 0xa823b5c01d09d9 0x1db60fc869904fa 0x1c661bf871906f1) (w 0x79a3b7c1f7069d 0x94c1d9477183ea 0x2d605a86508ee7 0x1dd6103838106f9)) (q (w 0x59a3bbc6570761 0x8041504779826e 0x1c1a742018406 0xa0a3bec0050ef7) (w 0xa0e151829d03ea 0x5ea3bfc04d0135 0x18641ff4781809a 0x1e0e13f826e8c33)))) (q (q (q (w 0x69a3c2c0b90b21 0x4ce0e98133037e 0x6fe0ef847d04a1 0x77e09481b302f9) (w 0xdfa128c329075d 0x1552116c37b045a 0x14ea23ec55b048a 0x76428d46218c42)) (q (w 0x1e142a1478783ba 0x1e2601e82928f0b 0x252340c2190d01 0xe4c1bd478b80e6) (w 0x148412285268f1b 0x11f42b0478f8a5a 0x1e46127855a88fb 0x91429047938ac2))) (q (q (w 0x10223cbc52d0f2b 0x5c04c466f8cde 0x17fc28d47998082 0x134625084d08bff) (w 0x1e6e09280050245 0x1e6a29ac7870a69 0x18641f3478781e6 0x1e7607980ae8c33)) (q (w 0x6c3cfc2490aa9 0x1e8e095879a8f43 0x15843d0c7a10251 0x1e740da816f0f46) (w 0x2bc31d86110a9e 0x1e8e2f3818b031e 0x18661c183530c31 0x17b61de86b10bd9)))))))) (q (q (q (q (q (q (q (w 0x43c3cd47a58ac6 0x153c3ce80af0f46 0x18ec2f3818b031e 0x91c2ad47a38c22) (w 0x188a3d4c0a10f4f 0x48c094812b0cfe 0x153c31080af0f3a 0x49a3d5c53b03a6)) (q (w 0x18843d187ad802e 0x10404c47af81b6 0x158a3d9c7a30f63 0xaa431586a70782) (w 0x91c2aa86470aae 0x2842ad800f03d2 0x156428682ed0f66 0x101c02e807900e6))) (q (q (w 0x1040ad83690666 0x1eac0a881950aca 0x74c2a787a30f5e 0x1e8c020809b0a76) (w 0xf063d18621002e 0x5f2315c4150ab5 0x4ac3d646478086 0x1ebe12385548f57)) (q (w 0x1ea404a47b38ab6 0x1ea6021809b0d1a 0x14341d882ed0dbd 0x1e403985630ab2) (w 0x1b7e02e8407084e 0x15842468383098d 0x15643d582e5059e 0x51c0ea826b0a72)))) (q (q (q (w 0x1bcc12986df0a9e 0x101c15282a90aae 0x1a12263c05d0086 0x158404c8619013a) (w 0x75429c87ab002e 0x109c12885628c33 0x135c26486190a9e 0x1ea402184c707d2)) (q (w 0x14e43d585c284a3 0x158c213854f03aa 0x9460218251078e 0xbb41d786eb05a1) (w 0x14341e38329041a 0x1e403985630ab2 0x14e40ea854f084e 0x174203868d002e))) (q (q (w 0x1bcc02a8098898f 0x156412982590aae 0x109c03c86df0ac6 0x156a30cc7a30086) (w 0x131c12880990142 0x159432381310f52 0x64c0c78043015e 0x1e8c0bf83c10316)) (q (w 0x5bc2f642518aba 0xf1c2b183e107ee 0x6640a885ec8783 0xfdc1e385630782) (w 0x94406b83690666 0x8f43d743c187c2 0x5c3cc80a10ab6 0x1e8c263c621001a))))) (q (q (q (q (w 0x964255464784a2 0xf742b044ab83d6 0x133c2ad84b9082a 0x101c35483ad05ca) (w 0x133c1298686899f 0x157419484ab0aae 0xf843d2820d0162 0xf04128864702de)) (q (w 0x12ae1fb83690666 0x155c15484db07d1 0x14342ad86f305da 0x101c04e80a100aa) (w 0x180a267c7a302fe 0x10041ab824d038a 0xabc2d684e507ce 0xb3c3538491091a))) (q (q (w 0xbb4002809b00ba 0x133c286855b04a6 0x1554329809d0142 0x10c0bf84070956) (w 0x62c05781010f46 0xf04128864701ae 0x31c29c41c58aba 0x1e42a781d5049b)) (q (w 0x155a1abc0430136 0xd5a1e0c49d0552 0x191c0e28559000a 0x131a0e2c2510f46) (w 0x9440e285650326 0x5bc0cc41c58f46 0x1882128c0d702a2 0x7141abc0cd0196)))) (q (q (q (w 0x12ae2f2854e893b 0x156c12386c10aa9 0x131e0e287a30142 0xda421383370ef5) (w 0x18820e2c1c5093a 0x153c0e2849d802e 0x5c29c41c58f46 0x1e8c0e281d5099f)) (q (w 0x714021849c838b 0x1e8c26387b10f46 0x5f40988618838b 0x109c2b183c70136) (w 0x159429c81d50a9e 0x131e3d186210326 0xf441e7822709c1 0x139419f84010806))) (q (q (w 0xb44249848d095e 0x144c1bd8207064e 0x6f40808565080e 0x1e42080c55d0226) (w 0xbb408041138142 0x1e403985590a1a 0x6ec0da805d06ae 0x1e8c26380b102de)) (q (w 0x62c05780f70326 0x14e40ea854f031e 0x4060e2855f0c42 0x1c12982590d29) (w 0x158c03c86df0ab2 0xd5e0be8131084e 0x1542ad82a10781 0x101c00380950142)))))) (q (q (q (q (q (w 0x6e40e5850d037a 0x109c2b183c706ae 0x40400281930aca 0x7142af80f70f46) (w 0x18840c7818b015e 0x40629c81d50a9e 0x155a0eac331069d 0xd2a1abc55d03d6)) (q (w 0x62c29d43c18662 0xf3e2a780af03a6 0x49c07c80f501b6 0x31c08043d18252) (w 0x5640da854e898f 0x131c29d819903a6 0x94406b8101023e 0x3e407a83ce8333))) (q (q (w 0x1584089879884a3 0x6640ca80af0256 0x35c12881250f46 0x4040e2855f07a2) (w 0x1043d18101002e 0x5640da41018f46 0x65620685608227 0x35c09141998f3e)) (q (w 0x103c2f141c581b6 0xd3a080c1010ace 0x743cf425183d2 0x4a407a865a879f) (w 0xf46123857881eb 0x26a263c39706f5 0x19a40dc44db802e 0x544089451381e6)))) (q (q (q (w 0x36c06b81208227 0x16b612386628243 0x145e17282e70a2d 0x26230cc0c70251) (w 0x5c30c46478142 0x29415d819e8ca7 0x19a6176868e8cc7 0x1a562b582450b15)) (q (w 0x1a9e2c682b30a05 0x67c063815102f9 0x12aa354c1010956 0x1b7e06d80d70f5a) (w 0x2ba375c0510d52 0x12ac063801701ea 0x1b7e36f86eb031a 0x153c0e9c1d30a75))) (q (q (w 0x343ae46df8dbe 0x19d410f46eb8d0e 0x13c26d421f85ba 0x1e46063817c8ef7) (w 0x2943c884130335 0x1dec0d980910202 0x1cc3bd40918dbe 0x24636f80910337)) (q (w 0x244372c0170dc9 0x48408981968123 0x40436f8091002e 0x6e2048c0910ca6) (w 0x1cf428641218126 0xaec0cbc5590ab6 0x3412982a1054a 0x17403c80730d0e))))) (q (q (q (q (w 0x5bc08981bb033e 0x14408086df01ae 0x1a92329c0910c42 0x1bbc209819f0152) (w 0x1884080817d02a2 0x1e8e123868c8ddf 0x13441d847a58ab6 0x25437787a489a3)) (q (w 0x1440be81b10136 0x1bbe04886210dbe 0x1bb23d2c67f0d19 0x4823aec0070eba) (w 0x48636f86530dde 0x48404a80790eb9 0x18840288653084e 0x1122090c6df0122))) (q (q (w 0x144090800f03f2 0x48632980910c42 0x2642f580730149 0x188402881010dbe) (w 0x6e2090c1210122 0x1bbc090875d00f2 0x14436f8653084e 0x5f2090c0910c42)) (q (w 0x1c2f581b30d0e 0x202329c0510546 0x198c15f810b0606 0x42e080819f015e) (w 0x159418f83c709a1 0x101c2ad85630ace 0x5404082df060e 0xa9404f82c703c2)))) (q (q (q (w 0x29434082b4802b 0x2a40c880fd002a 0x4c40a8802d0216 0x109c0be86ef04e2) (w 0x1c150800504fa 0x94c02880950136 0x24431081210ca6 0x65a00ac1010dbe)) (q (w 0xa8404c82a50646 0x6cc0be800d000a 0x5402e807900e6 0x144090865304a6) (w 0x5604886df0c42 0xb620384750465 0x15da040c2470ad5 0xbd42c74091848e))) (q (q (w 0x15d207ec5170a22 0x101c241410b8ce6 0x65e0f5853c8243 0x13f213ec3290a89) (w 0xafe2f386210f32 0x179a04bc017012d 0x25c3104303893a 0x1d2a23ac073012f)) (q (w 0xab4261448381f2 0xf0c2b1449d857e 0x101c090872504a6 0xaac24e855a8243) (w 0x12141b983270242 0xb4424984910972 0x38c02e82bf080e 0x83431081290366))))))) (q (q (q (q (q (q (w 0x159c207855a8243 0x155409082ed05ce 0x2640058009047a 0x1e42ac82bf006e) (w 0x188429d86e50aae 0x175400480988243 0x5c28681210abe 0x25e04b84750c42)) (q (w 0x1312090c4150ac1 0x91c2b840fd81fa 0x25e04b85e6857f 0x49a23ac3830a55) (w 0x49a248c77d0196 0x2ba24ec0030012 0x131609684c38256 0xe82268c1110f0d))) (q (q (w 0x834168451186a6 0x15d603b82d88a2f 0x80e10181ff0b69 0x149a329c40f0ea9) (w 0x924123852d082a 0x5ea331c1fb0a42 0xd6c0f3467387e6 0x78437046818722)) (q (w 0x1a061ec868106ce 0xf5c36fc0cb01f5 0xef409f86de8ddf 0x1b7c1ed86808dbf) (w 0x4341ba80af0dde 0x16d4198834f01b2 0x1d6426f46818cc6 0x146429a818507ce)))) (q (q (q (w 0x2c406680cb0a36 0x1132392c53101c6 0x1c3c290811d0626 0x13e21adc35b03ce) (w 0xd6c391872500ae 0x14d40db82d50a4a 0x16d41a8851901f6 0x1a0437b80e30162)) (q (w 0x5e40af815d078a 0xf641ed86cd0012 0x1bbc36f815702b6 0xcc4331834f015a) (w 0x198c198834f0196 0x1d5c140826c82af 0xd7c1f781e70432 0x12641de86b107be))) (q (q (w 0xfdc07b86810dee 0xd3c06c8157015e 0x57e33185b50662 0x14b2140c499069d) (w 0x57c299840d0ca6 0x2bc07b82810786 0xcc41a780d902ae 0x115a0abc6630b6a)) (q (w 0x13e40c281670856 0xd3c058800900ae 0x5440aa85ff0a36 0xef4098813d027e) (w 0x14b439180af07b2 0x102c1c783970a62 0x16d41a780d906a2 0x55c1bd83810cc6))))) (q (q (q (q (w 0x13440a141558662 0x6720a1c0ad0192 0x2c42da83510a6e 0xdec1c08663069e) (w 0x57e28c833102ae 0x57c0a085350339 0xf7c1de81430a32 0x2c41a8836703c6)) (q (w 0x198c2da834f01b2 0xe74056852d0702 0x55c1bd8155045a 0x1a84293415f8662) (w 0xdfc10385350826 0xeec134852504a6 0x16d41af81e707aa 0xcc40ab822d0cc6))) (q (q (w 0x6740a08280833b 0xd7c0f386b10286 0x16d41ce80ad02be 0x8b41bd8663069e) (w 0x554299833102ae 0xdec33185b50746 0x1ae20a1c33102ae 0x13ea0aac3290b92)) (q (w 0x14120abc54b055a 0x165a0afc2a9055a 0x57e0af85070556 0x16042be82b30a01) (w 0x12402c415f82be 0x50e0a1852e80b3 0x67606e80d9024d 0x179a140c2b90d05)))) (q (q (q (w 0xc643c442b98c46 0xd7e029879086b7 0x1bfa1bfc3150bd1 0xc4c236438f8632) (w 0xf5600186ec8747 0x186a1f7c3190d59 0xc2c3714317862e 0x75e0eb837e8857)) (q (w 0xe3a188c3110e4d 0xc4c34f437f83b6 0x1ac41ef83bc871f 0x113616f82d887bf) (w 0x115e2da83310d6d 0x8ea236c329067d 0x91c28744998436 0xdd408680fe89a3))) (q (q (w 0x1ebc00e868b024a 0xd143a487ae81ff 0x49c00e87ae821b 0x156c07f83a7021a) (w 0x12ac30884150822 0xe0c1b740ff8342 0xf3c308410d8ace 0x68425580ff0ac2)) (q (w 0x12ac06381d281ff 0x12ac07f81270342 0x1bf41b340ff8342 0x120414a43458696) (w 0xf3e20381eb06a6 0xdea021c0430129 0x134354440781f6 0x120630881d30342)))))) (q (q (q (q (q (w 0x1fc063821b0cb5 0x13404c8627013e 0x15542ad801d0d16 0x17940e981a10492) (w 0x6c3254249849e 0x92612486108957 0xe7227dc1c30e39 0x156a280c37b045a)) (q (w 0x83416945078826 0x1e040c684808a1f 0x4b409580af03a6 0x3fc2f282490ac2) (w 0x926106837281ff 0x159a240c01502f1 0x31c07f4519881a 0x3fe30885e503a6))) (q (q (w 0x5e20c4c1890c05 0x5042f641d38096 0x14de09d80ae8a6b 0x14fa2e4c3c70a95) (w 0xd4c1f3415782ae 0xe0c31285468a7f 0x3e43cd45e58702 0x17b600d865c8bd3)) (q (w 0x14da2ffc26b0535 0x180e0dd81b90396 0x6d2308c23d0f29 0x2c0bd461b8282) (w 0x30c29b81788c47 0x6c09446258012 0x179c063863a8ca7 0xa8c0ff86888cc7)))) (q (q (q (w 0x90c21d4681853a 0x14001817a8487 0x1a2632b83ae8d07 0x1406280811106f5) (w 0x5da345c20705b9 0x94c226469f8192 0x5ec0628536889b 0x139c38e46a982f2)) (q (w 0x17ee2fd831e89cf 0x1482356c05302f5 0x4dc0b446b783d6 0x44c0e280ae82d3) (w 0x6340c880ae838b 0x1b8e0e481b68dbf 0xa72376c3290b0d 0x3fc3bc46ef8062))) (q (q (w 0x2e43ac84088dff 0x19d434082d88e4b 0xc6c318467584d6 0x117607f845c8c63) (w 0x131a37dc13f0df5 0xfb435544c781ee 0x3dc30d43ed8a6a 0x1896312817a8d57)) (q (w 0x147a11cc2390871 0x5041df443983ba 0x1a6e056869a8e4f 0x75a3a5c0bf024d) (w 0xbbc23441d7887a 0x1b4e369817a88d3 0x10ea3aac0c70245 0x5f23acc2f305de))))) (q (q (q (q (w 0x14d435f475d809a 0x11a617984688ef3 0x1d9a364c0cb0d91 0xd743a24789893a) (w 0x37406f87888f2b 0x1ea62fb80c9068a 0x6761a5819d0689 0x1eb60c181810849)) (q (w 0x196a3d8c4b906dd 0x4b43aa47b58036 0x1ede00284268eab 0xe323dcc06d0831) (w 0x85c1be438d887e 0x8641be443f8722 0x7424c47bb8722 0x1efe00687488f7b))) (q (q (w 0xf0e1e186b104d9 0xdae201836b05a1 0x4623e0c21b0e31 0x2cc0b347c381fe) (w 0x3b43e141838306 0x1ee603487b88f87 0x4740e080b3083e 0x113c0d681a70266)) (q (w 0x47607f8409085e 0x19ba01cc0390831 0xcaa20cc0ff01da 0x184a337c41f0882) (w 0x39408b46138172 0x4441be411781fe 0xca41d947c5820e 0x1b1e06f86c68f8f)))) (q (q (q (w 0xca427a866d06e5 0x3fc17283d28f93 0x159c359855887a7 0x24615480908f97) (w 0x1f362d482e50b19 0xd323e7c43d06fd 0x24418f47d183d2 0x1f4e17284008123)) (q (w 0xf423eac5bf0a3d 0x24604884d105ea 0x2023ebc3610699 0x13f23ecc31f05ca) (w 0xb2c14944b7896e 0x16f42e3808f0912 0x182e305837e8fb7 0xc323eec67f0aa9))) (q (q (w 0x89c25e47df80d6 0x1aaa200c3fd0802 0x4f40e944bd839a 0xe0428841d38316) (w 0x8e611c808a8fc3 0xcca3f1c13708b9 0xe0c2b947e5819a 0x17e428647e78ae2)) (q (w 0x1fa6173850c8bf3 0x1fae037821105a5 0x14723f6c107015d 0xd43ed451d86fe) (w 0xacc2bb47db8556 0x1fbe18f824709fe 0x1fc628482b30b51 0xf4618f82e507a1))))))))) (q (q (q (q (q (q (q (q (w 0xf443f782e50fe1 0x1f9e3f3857887a3 0x1b323f7c003084d 0x1a9c3ec4285850a) (w 0xa8a1e8c3d10b1e 0x1c8c1504347868e 0x1f660f282c68d4f 0xd12353c1f70d4d)) (q (w 0x170432447f18012 0xd2a3f9c3530c93 0x1b4a3fac0c501ba 0x9ac1ea46d380a2) (w 0x120602884808fef 0x6aa0d4c0ff0351 0x3fc0d341ab81fe 0x12fe07f84be834f))) (q (q (w 0x170218ac3150fd5 0xc241e947eb81fe 0xc6618c860c8613 0x6b21e9c1d90c25) (w 0xc6c2df41ad81fe 0x13a607f84e88637 0x24223cc31308f1 0xcc41dd40918616)) (q (w 0x5a607f81688617 0x128a0c1c1d90305 0xc4c28b41db83b6 0xc6e0ee831a8627) (w 0x9bc13f81e50e19 0x1a0c2f5426f843e 0x14403c86ea84ff 0x164a1ddc17b04fe)))) (q (q (q (w 0x18143e144a38706 0x183635b85288a2f 0x4e205ec0bd0c3d 0xca42d140018002) (w 0x1a9c06c87f08273 0xb5a309c7150ede 0xa94374461f84d6 0x13ee17684fa8d6f)) (q (w 0x1b4a1f7c25307dd 0xb7c24f46d3802a 0x127e16e82db04a6 0xaa4374c29d0aad) (w 0x1fa42ac46eb854a 0x1fa618382d88e1b 0x157c2ac850f0aa9 0x1bbe15286ee8a1f))) (q (q (w 0x1f1a021c09d0085 0xd5c2aa47f184b2 0x5660ac81748ff3 0x1e723dac0c70f69) (w 0x1fee093812901b6 0x9c63b682710d31 0x19523b6c7570df9 0x85415a47fd84a6)) (q (w 0x16c410b82b48fff 0x1ccc2a442b58ba2 0x200615684fe8e67 0x1962373c0190dcd) (w 0x1dc42d546598032 0x1dc602086468b57 0xa8225bc4b70a75 0x16fa401c0070006))))) (q (q (q (q (w 0x9142d345bf846a 0x1c9611a87248b4f 0x14b2402c41308f9 0x128c2ca447588ea) (w 0x165611a85c68947 0x14ea1eec20d07b9 0x171e11a84b708c6 0x26218fc235063d)) (q (w 0x4fc3ce48078f6e 0x202602487048f3b 0x6da007c1fd001d 0x1b2a3cec1b90f3a) (w 0x3043eb46cb84a6 0x128e25185988faf 0x16662cd80b90a91 0x1a72379c6f309f9))) (q (q (w 0x42c2bb469d846a 0x13ec22d84be8217 0x22611a808888b7 0xa42046c2350119) (w 0x8d40454291846a 0x21e11a80868117 0xb3a168c23505a1 0x8d416642cf846a)) (q (w 0xa5611a8294859b 0xa4a14bc235052d 0x8d41694293846a 0x8ce11a823285a7) (w 0x118a25fc2350d2d 0x8d42794463846a 0x13ee11a85c089e7 0x154a237c23508dd)))) (q (q (q (w 0x8d42044553846a 0x13c611a84f08813 0x16f227ac23509e9 0x8d435c45bd846a) (w 0x6b611a81ac8b83 0x23a131c23504c5 0x8d43f5408f846a 0x7b611a81ec8d2f)) (q (w 0x1c420aac23502a9 0x8d42e646b9846a 0x13be11a84ee8b9b 0x1172273c23509cd) (w 0x8d41b5445d846a 0x106611a841886d7 0x1f2208ec2350239 0x8d41e94711846a))) (q (q (w 0x1f2611a87d487a7 0x1f6a274c23509d1 0x8d43f147d5846a 0x8e611a82388fb7) (w 0x1c0a3f1c2350fe5 0x8d41e84703846a 0x192611a864887a3 0x17ea357c2350d5d)) (q (w 0x8d428745fb846a 0x127e11a849e8a1f 0x186211ac2350c01 0x12542de46018006) (w 0x1fae24482948c33 0x8ca3f9c09f0a19 0x121e24385fd8bfa 0x232311c00d0c45)))))) (q (q (q (q (q (w 0x2036245880b887a 0xa5a249c5fd0925 0x2f419b480f83d6 0x1a6c29b80db0d8e) (w 0x1b1e064876702fa 0x180a396c0530e59 0x9c186407780ee 0x2034149460384ee)) (q (w 0x137c21e830e8ecf 0x7fc327430f87d2 0x20c21c811883ff 0x93c2088560901b) (w 0x214249850e9023 0x121c14b4085845e 0x121a042c085090f 0x1e2a243c1eb041a))) (q (q (w 0x153c334850d013e 0xb24042851f01fe 0xda410687a70062 0x834016848703d6) (w 0x1e416d402d83d6 0xaac2838564810b 0x10f40434487855a 0x177c14a40878916)) (q (w 0x17418b8555010e 0x3fc2a7855d0c9a 0x147c08084fd006a 0x18ec07f854f0ff6) (w 0x15940c687fa810f 0x3fc2a78087055a 0x40427e85e70c76 0x636032850c810f)))) (q (q (q (w 0x159218bc1b304dd 0x964016448b8822 0x17542af83370cf6 0x3fc2a780030016) (w 0x14c2ab85630c76 0x3fc2a786bf0cc6 0x198c0bd402d8bce 0xb62f3802d0927)) (q (w 0x1802249c4930bcd 0x31c00185d5062e 0x153c31d85e7045e 0x14c063817701fe) (w 0xb42ac84930d7e 0x179c31d80ff0a9e 0xb42558554805b 0x179c31d85db0c76))) (q (q (w 0x179c3c8863a805b 0x124e0038632862f 0x141e36387fb0ce6 0x13722edc4110cfd) (w 0xab41e382950c1e 0x158c0bf85db0aca 0x3fc2a785e70282 0xb408084fd006a)) (q (w 0xf3c0ca44dd8a3e 0x13f401a817f055a 0x65601681010a3e 0x159c0ca840b0ac9) (w 0x6c2aa87f909ba 0x18ec283855d010e 0xc5c0b7813b0282 0xa1c07f854f0bce))))) (q (q (q (q (w 0x15820cac02d0202 0xfa41a983c70a32 0xf3e016817f07d6 0x1fea26ec3c70acd) (w 0xb418b813b02de 0x3fc2a7863b0bce 0xfd61fa802c8bb7 0x2f426487c70abd)) (q (w 0x67c1e780db09ae 0xa9412983f50aca 0x155c2ed880307aa 0x158c283855d032a) (w 0x4c40a0813b02de 0x18ec07f854f062e 0x2f601681010bce 0x179c05e86010c75))) (q (q (w 0x65600180bc82df 0x2c1a683a5025d 0x654093808701b6 0x5bc079835f0aae) (w 0x5cc31d80ff0a9e 0xb42f380bd02e2 0x156c17687f2805b 0x12ac310408785ca)) (q (w 0x91c218855a817b 0x2f40b9c55502df 0xd3205ec02d009a 0x2bc06280df000e) (w 0x1e404d86a90c9a 0x3fc2a780bd005a 0x1a6c1f9834c832b 0x1434180070202)))) (q (q (q (w 0x153c03c809b032a 0x40601680bd01fe 0x9bc07b878d0cfd 0x26c14380190d1a) (w 0x3fc2a78079017a 0x6560808335005a 0x1e8c2ad809f0d49 0x65404a81bb0276)) (q (w 0x153c03c80bd0136 0x5f218bc02d01fe 0x26c0028317035e 0x3fc2a78079017a) (w 0x121c1484317805a 0x94c1198477090a 0x153c042865f040e 0x19fa042c02d01fe))) (q (q (w 0xc84225820506c6 0x156c05084fd010a 0xc5c0db85370f46 0x64003868d0ff2) (w 0x2f404a809b050e 0xb407f854f00f2 0x26c3db81950202 0x2f407f854f00f2)) (q (w 0x1e404d8303005a 0xb407f854f0ab2 0x3241a74085817a 0x6560fd87488203) (w 0x11ba181c2a90e79 0x8f4156855d03d2 0x1a3432384fd0c82 0x15840168555017a))))))) (q (q (q (q (q (q (w 0x103c2b383c7082a 0xc5e0b7808504b2 0x17403983030a19 0x3fc2a780190136) (w 0x156c0168085017a 0x9640b78555062e 0x20442ad4303810a 0x104c1818565062f)) (q (w 0x1882181c3030aca 0xc8607f854f0f6e 0x3fc2a78807012d 0x6cc1e14363805a) (w 0x8f4199800d0ca6 0x158c1b18093050e 0x155431081950606 0x2f404282c902de))) (q (q (w 0x21607f854f005a 0x188404287bf0ba9 0x5bc2aa83630126 0x153c05e83030ac6) (w 0x109a042c02d01fe 0x24c04281958836 0x15541b180ff0a9e 0xc0c2b1802d02de)) (q (w 0xc8404d4085817a 0x5bc2aa80850c4e 0x2f401683030ac6 0xc0e26d8620810b) (w 0x24e0fc80930479 0x2142ab83218aaa 0x25a1b1c431005a 0x5413f40978da6)))) (q (q (q (w 0x2142ab809706c6 0x9fe07f854f005a 0x26c13f84310571 0x2142ab809706c6) (w 0x2f407f854f005a 0x5041dd427f8f4e 0xb40428557002a 0xc0c05e80ff0a9e)) (q (w 0xc8200ac02d017a 0x155c04b801504fe 0x3fc2a7802d010a 0x153c0498096802b) (w 0xb4042855701fe 0x24c05e809a8127 0x5424085550572 0x9fc01680850aae))) (q (q (w 0xb612c869c802b 0x21603880650bf1 0x1682049c60b052d 0x8ac10e40978652) (w 0x13f401b853a817b 0x8ae23d8232843b 0x13c213fc259059d 0xb3e1d782b9899a)) (q (w 0xd615680350525 0x22a181c489052d 0x13d2190c5bd085a 0xc543ef43638eee) (w 0x123c17582e905a6 0x96410684f5071e 0xeee045852285d3 0xc7a14cc2990b81))))) (q (q (q (q (w 0x12e42e043cf85ca 0xe0c27d86b487e7 0xeae1d582d287eb 0xa62218c0ab0d25) (w 0x18e42874299841a 0x11de031832088df 0x81c10d82d10ab1 0x12ae361855c8903)) (q (w 0x13404d819500fd 0x8ea0cac23b0436 0xc7c24d848d0902 0x21c2ad84fd0556) (w 0x2642ab809f013a 0x1d42ac804d09da 0x159c0ca877f00ba 0x65639b854a810f))) (q (q (w 0x7ac155c7eb0b79 0x12361e384ee8903 0x1ae2264c32f0679 0x1df431a44ef8652) (w 0x176e00a85be8a0f 0x13d22efc0310b7d 0xfcc1b945e7802a 0xfce28b85c086e7)) (q (w 0x1d3a28bc1370359 0x75c20445f9825a 0x49406a85d483af 0xf4049460181f2) (w 0x1d5426181228127 0xca416744c38276 0x182e308852c859f 0x12142ca844d0525)))) (q (q (q (w 0x176c305444d89e2 0x1a0c01884110ab6 0x104c026800b02e2 0x182e00a85bc82e3) (w 0x104c307c41108f9 0x18fc34485e68c23 0x2ba297c52f0a52 0xa5206bc0d70c9a)) (q (w 0x643bf4621806e 0x18e624284f08c4f 0x109a0b8c17102f5 0x16be2d7800d0016) (w 0x5042d785cb02f9 0x1fba2e5c5550b5f 0x42406b463b800a 0x5e40be870708ca))) (q (q (w 0x1fc42ac40d78282 0x157c2ae85570ac6 0x157416785628213 0xaa418f42cf8abe) (w 0x5c60b881768c7f 0xcca0bbc0c30322 0xd1e3b1826b068e 0x1e32323c80b09bd)) (q (w 0x774046465f81ee 0x17660ec85d88cc7 0xb3a0eec1dd0471 0x543e44239802a) (w 0x19a607f8476859f 0x1c92092c0f90249 0x10e41dd41d983b2 0x10e600a85c68777)))))) (q (q (q (q (q (w 0x24a2e3c2c30bfd 0x6c3a5467383d6 0x136e02084da8cf7 0x2ba322c0750c89) (w 0x16da0e4c1cd0392 0xf440741cd83f6 0x1a2613586dc8b6f 0x18b20eec0e303b9)) (q (w 0x7043b0462d8efa 0x140c01985408d27 0x1d1406e874e8d4b 0x1ad601986628d53) (w 0xa62361c0d50d89 0x16142b685930946 0x1b160eb854e8947 0x5428f86c78ab2))) (q (q (w 0x15e617285788da7 0x15aa36ec2b309f9 0xf54093456b8af2 0x4f420b84c5018e) (w 0x10341da8415077e 0x15e60f58290877f 0x1c9616d878305b9 0xbb419285f30a19)) (q (w 0x13f439bc55b05be 0xe3239ec2a5055a 0x34c082814d044e 0xf941f487d307fa) (w 0xb941e384d709ca 0xac40c3818881a7 0x155c0248680820b 0x13f4166825304b2)))) (q (q (q (w 0xde40828207042e 0x157c1c083890716 0x1bd424685cd0a7e 0x159c16f8565078e) (w 0xcd420783250826 0x139426b85590672 0xea427a848f09f6 0x63428f414d802a)) (q (w 0x284051873705a2 0x4141bc84fd040e 0xe0c1c4838b0abe 0x14fc1d0831d0702) (w 0xce419a83c70b9a 0x13ec26b84c10ab2 0x541d484f5091e 0x1a3c2b28353029a))) (q (q (w 0x7420d865a829b 0x7424c876900f2 0x2640058748830f 0x342ea4189803a) (w 0x151401e8528831b 0xa4c148835b032e 0xc7a0cbc2910c1a 0x8a417b42918eb2)) (q (w 0xac609b845a8527 0xc4a0cac1570329 0x17f42e042f78c32 0x11ba1c6c20d06b7) (w 0x22c28f43fd8c32 0x14c415684f88837 0x1344173808088b7 0x3ac0ec40818b2a))))) (q (q (q (q (w 0x88c113836c81d7 0x99c15b829c844f 0x7d4101876c856f 0x9f42a341f58662) (w 0x7600e865c84fb 0x79a1b6c0ed0bb1 0xc3a0ffc5c503fe 0xacc2068567078e)) (q (w 0x12dc29d85650b86 0x543e5430f89fa 0x5161d4814488df 0xd5e00a835706b5) (w 0x153a0b7c16f0d19 0x22429d8071084e 0x54204843d07a6 0x14ec21386c486b7))) (q (q (w 0x5429c835b007a 0x15640b7851f0006 0x1c0ea855d0aae 0x6c0b9435b800a) (w 0x18dc275435b86b6 0x54363863b0a76 0x15640b7851f0aba 0x159439884fd054a)) (q (w 0xd6c00182a10576 0x123e002800703aa 0x123c2ad85e10f95 0x541ad82a1054a) (w 0x193a1adc0070006 0x1ebc247c35b000e 0x13ae103835689a3 0x15e216ec7f705ba)))) (q (q (q (w 0x1ea27cc0150c72 0x14ec16b84270602 0x1743188319040e 0x5427c825305ba) (w 0x147c2ae80050006 0x1ee2ad87f70aae 0x18741a884410991 0xb5c111844b040a)) (q (w 0x10dc31884ad040e 0x9d416e808d00ba 0xda41d482530516 0x15742ab851f002a) (w 0x134403d82a50ab6 0x123c2aa87f70ff2 0x1c0ea816f06b6 0x54190407b800a))) (q (q (w 0xb6a102c51f011b 0xb5e102805d09d6 0xb5c18084770a19 0x24c29d84270a9e) (w 0x1fe4268855b00f6 0xc00a848f0aaa 0x1fdc2ab816f0a3e 0x1400381d506b6)) (q (w 0x24e1ab855480f7 0x95c12480110619 0xca4189822704ba 0x12542e084b9071e) (w 0xa340b5416f8b7a 0xcbc25487ad0c92 0x11642e084af067e 0xf4c29d42278812)))))))) (q (q (q (q (q (q (q (w 0x976162832484af 0xa361a483f10e45 0x80e3a0820303cd 0x157c00a83f30a9d) (w 0xb143da8538858b 0x1c4313851e85af 0xfe42e642dd80ba 0x15942b383a10e7a)) (q (w 0x104c207863705a2 0x93c35d855b040e 0x156416e80150aba 0x752190c5610a9e) (w 0xc8619080cd03f6 0x964197c5bb05a5 0x130424a83210ac6 0xb7400a84fb0b7a))) (q (q (w 0xcba190c54f0ab2 0xb7400a85bd092a 0xb762b182590a9e 0x156c28f82a90611) (w 0x146420a80870aca 0xc8416e840d0822 0x51a043c5590a9e 0xc00282dd80f6)) (q (w 0x21e16b86d5010e 0x158440686610a21 0x159c15480d285af 0xe7c20a840d0ab6) (w 0x130429c836905ae 0x13f43ea855a81a7 0x15940b881930826 0x13ec2e0860501a6)))) (q (q (q (w 0x172c2b1855d066a 0x34e002822f002a 0xc9c09882b90765 0x147c069877d02fa) (w 0x9643468003000a 0x21c00a85cb0ac6 0xa9418840d3845e 0x156c0f48413029a)) (q (w 0x15742ac824f047a 0x158400a85bd0912 0x8bc2e585630aae 0x1a8417581be829b) (w 0x10341038567059a 0x16f424a82590d76 0x9cc1cf822f002a 0x5340f9870f03ce))) (q (q (w 0x158c0698641066a 0x155c043822f0b96 0x21c2eb86d50ab2 0x1e420d40d38aae) (w 0xf342fa414d80ba 0xa2c0aa831f016a 0x13ec24d85bf051e 0x5428f82df04b6)) (q (w 0x3bc16c86270592 0x8e4388825301ce 0x1c9409882070766 0x182c216814d09c6) (w 0x157419484f50cae 0x172c2b1833708a2 0x155c04380150a72 0x2d6069855f045e))))) (q (q (q (q (w 0x189c02e86bd05a5 0x158c2ac82590d1a 0x2220a6c22f0b96 0x401281718076) (w 0x52c0a6851f062a 0x4242ac82590d72 0x11442ae8329016a 0x13d421684950cae)) (q (w 0x172c2b183370c16 0x6840b0822f002a 0x34c2af8557010e 0x842ee8296804b) (w 0x81c10884890002 0x11442ae87110b7a 0x58400a8563066e 0x15642af81a10aae))) (q (q (w 0x6c11785cb0296 0x2d6063865301c6 0xcdc22882b90211 0x2d600a80b50b5e) (w 0xcdc22884ef0ab9 0x2d42af80150ac6 0x15642d7856304b2 0x62c3fd40b58aae)) (q (w 0x2c33c817509fa 0x1c9411f805d0366 0x1c442de8207085a 0x158c19b84510aba) (w 0x2d40c385cb0a3e 0x6c063865301c6 0x21c069855f004a 0x9611780150aae)))) (q (q (q (w 0x192a043c3830b3d 0x37c29b40b58006 0x1d42069c17b02fa 0x14c0fc84ed000a) (w 0x14c34c414b804a 0x5d60a083c2829b 0x31c079812b0245 0x1cd43ad873e837f)) (q (w 0x96e14d85568423 0x1df409383a50695 0xa1414d42738196 0x1df4065819c850b) (w 0xa94154825a833b 0x31c0ef809a84b7 0xa2e02681df802e 0x40400581df0609))) (q (q (w 0x164c17b856c83bf 0x73e0e7861a8573 0xb3607c85010bd1 0x5aa169c2a90e05) (w 0xab431042d7830a 0x64e0c9817885d7 0x35606e80d50699 0x4ac34f8113015d)) (q (w 0x32409184c30bf2 0x158406487a08227 0xfaa089c0f90226 0x1b7c2b282ad0c8e) (w 0x147c27e855706a2 0x11c1af80f5069a 0x5fc005804d0006 0x5430a869f0062)))))) (q (q (q (q (q (w 0x177a184c1130192 0x3240a38311802a 0xc1428f41478226 0x44e29c8113028e) (w 0x1fb405781110c51 0xcc409e849101ba 0x44c18480c90782 0xcdc3be41138a72)) (q (w 0x44c064865b0226 0x1fd424e41478a72 0x51c079853701a6 0x44c19b85f70192) (w 0x2c30a40d38a72 0x44c19b810101a6 0xcdc28340d38a72 0x34e29c80d30226))) (q (q (w 0x10ea00dc01b0a71 0xdcc39c82a70416 0xefc2ab81ad0c92 0x124407183270772) (w 0x4c40a884c50246 0xc21386150a9e 0x44c2af801506a2 0x5c28f801b0aaa)) (q (w 0x159429c80c901a6 0x40629c849302fe 0x1a7c3c4813d0989 0x51c2088100828f) (w 0x155433f80d30a72 0x188c31941018036 0x41c09780dd01b6 0x32408081270c6a)))) (q (q (q (w 0xfbc2ab40dd8a72 0x1341af87270a3e 0x18542b284fd0cb6 0x4f4208815b0316) (w 0x3740a3812d015e 0x40431a8127020e 0x44c29c80c9002a 0x1f4414a40dd81a6)) (q (w 0x406156860b0912 0x37c08080530aad 0x159406284fd0062 0x41e216860a8203) (w 0x1e04089c3110a3d 0x382080c0c50202 0x314080819106c2 0x406033850c81c3))) (q (q (w 0x139a09ec2070349 0xf1c1fa41478386 0x56e19483dc82a3 0xd8a0c8c1c308b9) (w 0x4dc27387db0596 0x7542b141a5878e 0xb84171861c83ab 0x476076811c8417)) (q (w 0x17fa165c7630ac5 0xab42c643058406 0xa5414b82590a06 0x93e12785988613) (w 0xe9a18ac03309f9 0xdfc2ab43218736 0xd263438128865f 0x15821a5c03d0b7d))))) (q (q (q (q (w 0x5462b3855f02a2 0x16e1b380df00b5 0x158206fc06b02e1 0x71c05741718956) (w 0x12ec1ed830a86af 0xd86314856286b7 0x158a135c26b0ac5 0xf642b1413f827e)) (q (w 0xe6e1de856286cf 0xcda198c3310ac5 0xed42b143378752 0xe961dc85628743) (w 0x158a133c2670ac5 0x5042b1426984d2 0xed633e85628283 0x158a19ac3a90669))) (q (q (w 0x109c2b143b98d9a 0xefe25d8562877b 0x158a1ecc5b50ac5 0x1bdc2b143db8d62) (w 0xfbe35f856287bb 0x158a1fac5d30ac5 0x1b842b143f98eca 0xf5e1eb85628837)) (q (w 0x158a213c5350ac5 0x115c2b143df87be 0x110630d8562886f 0x158a225c7270ac5) (w 0x1aac2b144578ebe 0x11de304856288bb 0x158a247c6750ac5 0xfb42b144918df6)))) (q (q (q (w 0xf0e1e1856287db 0x158a0e9c1d30ac5 0xea4138430b8616 0x124e3bc856284e3) (w 0x158a255c61f0ac5 0x12f42b144bb8f3a 0x13262d58562897b 0x158a085c3a90215)) (q (w 0xea4137446588ca 0xf061e0856284df 0x158a268c7070ac5 0xea408444eb8b96) (w 0x8e61d482388213 0x1c8206bc0d70ac5 0xd1c2b144ef8752 0x13d62e38562868f))) (q (q (w 0x158a27cc3a90a5d 0xea439245018c76 0xff61d483fc8a07 0x158a0e7c1cf0ac5) (w 0x1a242b141f583ea 0x80e10185628a0f 0x77a03dc07b0ac5 0xadc2b141df8752)) (q (w 0xa161428562856f 0x34a0bac1750ac5 0xc142b140d38752 0xd6e1ad8562860b) (w 0x1a5414e82530d39 0x199c2518595054a 0x175407180f3025e 0x13c02e8129024e))))))) (q (q (q (q (q (q (w 0x104c0cd80fd0822 0x1e400b840b002a 0x1a742c2412f8ef6 0xb0c05243a98b2a) (w 0x104c097800d0eae 0x5c02780990336 0x3cc24880ae814b 0x496092879b0666)) (q (w 0xea2097c1c90369 0xa9402e8253002a 0x5c02780990646 0x1d5c3bd80790d0e) (w 0x44420243a9801a 0x6c409f820f015e 0x3f4092811f025e 0xc8c27783a905be))) (q (q (w 0x3405f87570d0e 0x1dec03c819b0196 0x29400b804f0132 0x446386855a817f) (w 0x165434e825304b5 0x4442ad85590aca 0x143a088c01500ba 0x444191829d04a6)) (q (w 0x17543b585bd092a 0x66c0528015017e 0x2643bd807900ba 0x922052c017009e) (w 0x15642aa80bf8652 0x1c3418941118aba 0x5417682f6823f 0x4be135821e824b)))) (q (q (q (w 0xbb40e1836b0355 0x32c007406780ce 0x1ec2007c04f002e 0x15c40cdc5c10652) (w 0xdba0d5c0150ade 0x170425c82990dda 0x151c14c853c8363 0x9261a9846c841f)) (q (w 0x8e207fc0ff07e5 0x1f6212dc53b026e 0xbd40a3429d83c2 0xc8e05084b685ef) (w 0xf1c38e829307fd 0x1be037808a8527 0xb321b5c3010e15 0x4042ac43a98662))) (q (q (w 0x2ee05d81668203 0x150a1f9c4b30de1 0x9640f6446d8e5e 0x2bc06587aa8947) (w 0x14462ea83368a1f 0x14be00b80cb0251 0x165a29ac2590855 0x3e429745378f9a)) (q (w 0x151c19b819c8a8f 0x158e29c840b081a 0x1b22181c3030b79 0xd8a2b8c547066e) (w 0x1cd4137459984b2 0x139c176855900f2 0x54c2b385650a1a 0x15c400a81bd038e))))) (q (q (q (q (w 0xcdc3ca879282a7 0x7443a380af0c02 0x5442b2415382a6 0x74612882aa82a3) (w 0x4c41db82510611 0x12dc0e8815708c6 0x1042ab84f1090a 0x55e2a38337002a)) (q (w 0x26c02e807907f9 0x744018815683a3 0x32c2a380150aae 0x158c00b857102a6) (w 0x54c2b8861082a7 0x32428881de82af 0x5e29c801702ae 0x9fa064c6850acd))) (q (q (w 0xfec1b1415785da 0x4dc12c87db005a 0x66e1c1819a83a3 0x9c20efc3010ae9) (w 0x1cc418a425180a6 0x326064854e8557 0xb5a127c24f0f09 0x119c1824037806e)) (q (w 0xaec2d842d78662 0x131c35480ae8577 0xcc41d480f90922 0xea61358496860b) (w 0x1ea21dbc12d024d 0x5dc05743fb8662 0x78c13683be82ef 0x104c14683f50eae)))) (q (q (q (w 0x103c0ea8331082a 0x2a4006834484db 0x1054006c331073a 0xcc4136822d06c2) (w 0xefa116c40f0826 0x103c1368413094a 0x7940fd86d086c3 0x9b6136833106c2)) (q (w 0x103c0f284150835 0xd84116826d06ea 0x8b606083b683cb 0xdca136c3570975) (w 0xd5e1b480150c0e 0xeec290845b0901 0x942de842d0112 0xef401880530aba))) (q (q (w 0x30c0c785390662 0x5dc05781c5084e 0xef2044c01507de 0x63c06d833301c2) (w 0x2bc04484270186 0x71c0e583ef02ee 0x1cc02e8441039e 0xcf436583b28113)) (q (w 0x38608a80dc8187 0x2ba0acc1590369 0x3e430085130e76 0x71610d83b482ef) (w 0x156411a82e50acd 0xe441ee82070ab6 0xfd420681e507ea 0xa8c129826b07e2)))))) (q (q (q (q (q (w 0x7d4152820307b2 0xa8a0e7c70503fa 0x1c140fe828d074a 0x8d611b82c083eb) (w 0x8de1ad83670615 0xa3609883c50735 0x11e21adc0150719 0x82600a82a70412)) (q (w 0x17ea153c0150695 0x82a0e1c2f50386 0x1654216806f0072 0x75217ac0150b7a) (w 0x260e7800903fa 0x46600a81190a71 0x540aa8165052d 0x46608a811882ab))) (q (q (w 0x5427d429781c6 0xb600a802c8697 0xd8600a80b9006d 0x46a1b3c0150aa5) (w 0x54045411b802a 0x5ae00a816a8117 0x5b20b3c01502cd 0x542ca416d802a)) (q (w 0xe3600a86a086eb 0x1aca1c8c015097d 0x54279439d802a 0xede00a8408876b) (w 0x17021ddc01509e1 0x541c743dd802a 0x23e00a808e871f 0x1ae21d1c0150745)))) (q (q (q (w 0x542e643f1802a 0xff600a84e687eb 0x1f8a204c0150e21 0x54324441b802a) (w 0x110600a86ae884f 0x123222dc0150d39 0x541744463802a 0xdce00a837285d3)) (q (w 0x113214cc0150531 0x541b1444d802a 0x20600a808086c7 0xae20ebc01503ad) (w 0x540b742b9802a 0x89e00a822682df 0x37a0d2c0150349 0x5417b40df802a))) (q (q (w 0x66e00a819a85ef 0xc0a0a3c015028d 0x540d84303802a 0x83e00a820e8363) (w 0x2ea0a8c01502a1 0x540e840bb802a 0x119e00a876683a3 0x1ba01bc015006d)) (q (w 0x542cc406f802a 0x2260448464802b 0x54a23cc6430a71 0x19a42864153814a) (w 0xd941cc44818a9e 0xf4e1e985288733 0xb62246c44f0235 0x113c08c449184d6))))) (q (q (q (q (w 0x1f141cc4119876e 0x174407d84110152 0x3ee10b81e1087e 0x7861ee86050235) (w 0xb7600180c705b9 0x1d542618159015d 0xcd20acc0c7037e 0x140420782cd01c2)) (q (w 0xb7407c800302b2 0x5ec06d80ae8007 0x10c409340e1824e 0xc2ea80f501c2) (w 0x44a001c415018e 0x13fa001c003009a 0x115a063c577030a 0x17404540e18662))) (q (q (w 0x7ac115860a81eb 0x49e19d83ae8227 0x153a035c06b0845 0x18720acc55900e2) (w 0x1bc01c82f5055e 0xd3a0bdc60b085a 0x79a0dfc0cd03fa 0x73429c402b8056)) (q (w 0x8ae158850c839b 0xac61c886ef02d1 0xeba16ec03102d5 0x11da17ac1830cde) (w 0x13bc151433b8582 0x10a41dd42a18542 0x1c2422d4227844e 0x11cc10942a3811e)))) (q (q (q (w 0x9040bd4213883a 0x44009837282f7 0xd3e09b816c8023 0x14e2079c0f30a71) (w 0x180429c43998a26 0x10a63eb8538883b 0xc3e2ad830f0a3d 0x14e20cec19d0a71)) (q (w 0x72c25d417782ee 0xc1429c41cb84da 0xc16129846684db 0x122425184430415) (w 0x98a218c60b06ea 0x121411282ef0ce2 0xeea112c3bb06ea 0xe742844263890a))) (q (q (w 0xfac22986fe887f 0xf41a7435186a2 0x4ae0958786869f 0xfae122863f0aed) (w 0x155a229c0e309d1 0x73e018803d039e 0xd4222bc5b30aad 0x1dbc38a82a50162)) (q (w 0xe420f43518b62 0xaa42d8855688cf 0x20c3694473854a 0x75e0eb8558892f) (w 0xf0437e802b00b5 0xfca015c2030662 0x174046405b88d2 0xabc1e384008407)))))))))) (q (q (q (q (q (w 0xb7c18383750ace 0x1a5c02e84e505b6 0x153c1b4808d0902 0xa9c2ab43c18aca) (w 0x156c1e0849687e7 0x9541f843c1873e 0x10ec19581ef0792 0x8cc39c84a908e2)) (q (w 0x234120860b08f6 0xce41e082070aaa 0x156c2b2854f06d2 0x1a4177830c83df) (w 0x234120837500da 0x155c15482558aaa 0x7bc20682d70ace 0x156c2b2854f092e))) (q (q (w 0x920f7c55b0b5a 0xb5e24b81ef0e36 0x127c02e85cf0631 0x1c6c2ab82a9007a) (w 0x156c2b282d70a76 0x7be24b81ef0436 0x2a420342d7882a 0x3340ea8345001a)) (q (w 0xfec19887190432 0x125c0f782d7081e 0x33613480e0801b 0x12a4195869107e1) (w 0xc0416c82530e72 0xce4046848100ba 0x153c0f7849706d2 0x32438e40e18aca)))) (q (q (q (w 0xb7c18082ff0bea 0x320f7c31d0592 0x73c167400d81c2 0x20c070800d0a76) (w 0x18fc1f585a4801b 0x113c3e180d281c3 0xabc14840d3876e 0x2ea0e7c2410876)) (q (w 0x1eb41f386ff01a2 0x1a4c08e81cf088e 0x14ec28c8137078e 0x13941dd845501a6) (w 0x15541a5849b09ae 0x342a785650abe 0x2ee2ad85ad0672 0xb02068c33708a1))) (q (q (w 0x16c41a884b70e2e 0x125c1db843d065e 0x153c05d800d066e 0x2ec068853b0aca) (w 0x14c35140bb801a 0x17424840d384d6 0xc41ba808f05be 0x16c413582a50d46)) (q (w 0x184178830c8523 0x2341ba824100be 0xdbc193839a80bf 0x3a43498387078a) (w 0x23c02e844c80c3 0xbc601e82a905af 0xbfe24b80bb0751 0xbe4258827b0de1))))) (q (q (w 0x9541ba84d70f72 0x17c1a58241011a 0xe7c17f85570552 0x153c24b82c90672) (w 0x16b42aa855b0aca 0x34c012405f8ab6 0x17e24b80bb00be 0x2ec14882f10aad)) (q (w 0x17c29d855b0aca 0x105402fc4970f66 0x34e207805e8177 0xbec17e82810991) (w 0x157c07f80dc84ab 0x13dc00d0a9e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520911015946),(1,129207717257391),(4,129208120172658),(6,1117021915707818015),(7,127008022847647),(8,58830448975883),(10,522480784801194034),(11,69823362131476081516896302),(13,13892706350),(14,113811198918815),(18,14362992823),(21,41210936229538909918150507829535121522),(22,517964540790104090),(23,116560246309013),(26,12618117929806504124441),(27,11437526309087280939033),(28,1751930493697449994),(33,824246153520562329),(44,972895729361354905),(45,7626495532557135616899764284268632),(47,1117019716214800415),(48,940943844211168035737010921517),(51,940939013525403961419945697309),(53,1842022277454192650),(55,157236269932555),(59,8080516178031825715357),(61,15771754610),(64,981897978934206552),(66,851248505401106459),(67,9298194903193631940710),(68,842273747042017394),(69,19193389082),(70,253978),(71,2080587798),(72,106394770402106484743479383),(73,126458200178762),(75,9150638968851158327395),(82,118210050777247),(83,222104838832168),(90,1695895),(91,13208413748962376736809),(93,1117025214242701343),(94,121510666289355),(95,109412029908202684592807978),(97,61484056442545548688442607980019204146),(99,9150512885651294593079),(100,138550948626493),(102,71032915284526946693070962),(104,1053969320290738291),(105,1139547060670251039),(106,127006882013353),(107,842273745968218226),(110,15503646766),(111,1288079527045750803),(112,106394622792125094088638551),(117,463903200903553035),(121,102815948431406),(122,19194404895),(125,72846451569883784362279086),(126,1135030266030686301),(127,7181131823),(128,119857236893723),(130,4464512927989814886425),(131,287),(132,111834272426527470155358258),(133,9298276019114752237646),(134,13356577678601401155626),(136,109416273159295822887477290),(137,56630687948874),(139,1360119526213394470),(140,385066),(141,20267261990),(142,37782879731931553494065183),(143,856720399398518237010145697818),(144,1843312),(146,4612167953620597448730),(147,111829918476949987696984103),(149,132503701938349),(151,8634062633025789968498),(153,11585118260682304167978),(156,9298212923639857995875),(158,7505387883296789250697935456788507),(159,102816485367922),(160,102816619585650),(161,1058472916629209118),(162,842273197286178931),(163,4612231017210392829981),(165,16711803063),(166,118211594543287),(168,9298276037814301646908),(169,5030609566527761580877169369702446),(170,6936868843000473018281953585455155),(171,104576695600647841765367834),(172,119859249930267),(173,896306371617738378730550288463),(175,1117015867252736089),(179,1396146674501828646),(180,11437499272096421175318),(181,1396146674501730326),(182,1396146124410372118),(183,4243233078744349106255),(184,13208949747138566045766),(185,206),(186,8338910223695779127410),(187,1058448727105191982),(189,36573585121563832679129111),(193,11437526291494759424041),(195,120410416210079),(196,113811198836895),(198,1058455326389821582),(200,562982392370012186),(201,1121496924475826326),(202,7626800098753644282063944331755574),(203,846820507706706249576388157522),(204,2072782),(205,4612203994514123972650),(206,1117024664487215150),(210,37783396492986988374745143),(211,1414163272303001642),(212,1414163272303001626),(213,70730646877534465519370282),(214,32438948806682),(216,69521277926230652866912298),(223,127008761372855),(225,37783396492990288788676637),(226,8670956121173276180594),(228,139100906021032),(229,6899870505871676227698),(230,15503843374),(231,15054128499943426236495),(232,37783175023969513712836634),(233,968374537346556018),(234,1058472919313989746),(235,14630215711),(236,56628540203050),(237,11437373169657520209951),(238,94011398545434),(239,1013430326775996573),(240,385062),(242,1058472921126355058),(246,103375185313602399407587406),(247,114856254893638867550675059),(248,972895730905194646),(249,13893181582),(250,8855477605104021061746),(255,1058466323519627468),(256,128107534688406),(257,1269791),(258,1294362),(260,36573363751632148567212050),(261,213311766110299),(263,70729761325728686972256298),(264,76170997447705630625464474),(265,3911115109379363454986),(270,100065759387671),(271,1053962723422486682),(274,37783138157504615271817286),(275,2454453844411180794473893188698150),(277,47152719195987748139262007),(278,1085494515534733454),(281,183623744045126),(282,8670947113974021800089),(283,9150643533480057020530),(284,1053968764427460658),(289,224307956056143),(292,108203325485551235583762470),(294,12282290222),(295,8855473106452396498983),(296,981902930159788147),(298,8523409193480704680050),(299,12214657071),(301,8634112154473709068347),(302,1013430875927609497),(304,4206245004558790656018),(305,343),(307,118211795902578),(308,120410819158130),(309,120410953375858),(310,8855495628299160141870),(311,8634062632476034154611),(312,981902930159517811),(313,132506655146159),(316,940872213216484013512659247180),(317,1117019713664639007),(318,8634112154473641828406),(319,12765664863547799822362),(320,1013431426891849943),(321,8523382168583801094294),(322,9298276030116445962354),(325,102816619552927),(326,124252666609715),(329,7707625170971705333043213889929244),(330,1540279456911376406),(331,20268277807),(332,486447589735653418),(333,14497276114),(334,1117015867454496920),(336,981902929555538035),(337,7969961764346052993050),(339,5838921759),(341,68010010345069779467100183),(344,6288079354822128305727094372368439),(346,1058472921126330575),(347,968391028141899890),(348,70730425516595134570651674),(349,136904298913999),(351,128656685744225),(352,119311441690777),(354,15704997935),(357,1017933926738837618),(358,9298240006267967332527),(359,1294358),(360,1558296054712582170),(361,12987070844371909402653),(363,8080110801832988893206),(366,1396198901371297830),(372,37783175096029308653264927),(373,12618117929805699014681),(378,4126059831970073725397927969633190445918314540),(379,4612231017210728374301),(385,47834259308566),(386,950307905725521942),(388,846825948315481241548315213846),(389,1099007517198532722),(391,9150593966942631166067),(392,1237023),(393,12765628834750780792858),(394,83566574952471),(395,2040032),(397,43433863667734),(399,193520556802136),(400,76171219020335035855536300),(401,9150598470542459920441),(408,129208120270962),(410,15436898419),(411,15705333875),(413,8080642290365123182706),(419,70730241089731879131857010),(420,968389380351017102),(421,413),(423,93695994163116321102151711),(427,1035891143395065898),(429,58829979639878),(431,118209782366383),(432,93696215596118192817561625),(433,63779392602162),(435,66528238829624),(437,1013430323218956363),(438,11142315362309506523183),(441,58830449360938),(442,6510313560),(447,157236001693727),(454,563003285842837578),(455,481935743771099215),(456,563016481593032760),(458,1139539913509298381),(460,842268248410013742),(461,134155586650226),(462,68725987041368),(464,134705409581170),(465,4243215057748501389391),(466,124808731189362),(469,104576326593708772664172570),(474,544983387359035417),(475,432),(476,9298276030116244635762),(477,420),(478,842273746773524594),(479,76171477279255118197964914),(481,1017933376915914866),(487,1585335794821455960),(488,106394770402113085169139809),(489,1035914779405180958),(490,14430126223),(491,1121520564580032626),(492,1058473471284658290),(493,124259109585010),(494,424),(495,9298276030114096889970),(502,9298176929482153582706),(503,102816686727282),(504,63779392733266),(505,14361747487),(506,544999334170386520),(508,8338914727845095194738),(510,563016481593065532),(512,114852565071887335525417044),(516,517972787932512298),(524,481918149437308975),(525,544997684231733304),(526,1058448728111824942),(527,213308745809960),(528,222657211785243),(529,27447672842),(530,224853617901608),(531,66527433523256),(532,1121523314097201198),(533,12618009843415447429145),(534,3514655),(535,3547451),(536,34760380886610823061626958),(537,3350807),(538,3383583),(539,129208187412594),(540,1116992773346967574),(541,27381104716),(542,3547423),(543,9297843613625395904536),(544,68725987016733),(545,3187015),(546,986391133402873998),(548,1843406),(549,1098993770350174322),(550,8080367511959618904086),(551,3547439),(553,94012271190042),(554,3449143),(555,13892264022),(556,3547447),(557,50583642456090),(558,8670816494190054449266),(559,13872496542762679066649),(560,1288077325875011610),(561,563016481593196636),(562,842273747041992818),(563,16624648679265192862998538),(564,222659494027357),(565,13893189791),(566,136904231534646),(567,138553095626840),(569,113807574442073),(570,8855491084563197567006),(571,986407080079573106),(572,14430101550),(573,3514703),(574,16107962574),(575,3187027),(577,8670987648019868377263),(578,3449175),(579,5973401625),(580,3514711),(581,1974392),(582,29058523174),(583,986406526230118514),(584,990912328974418034),(585,9298276030114566692978),(586,3514715),(587,14631256095),(588,129207314800782),(590,11812593815),(592,3514721),(597,990912328974811250),(598,3449191),(599,3481959),(603,136351656902713),(604,3481963),(605,6936818041063652671602),(606,9335110950026084720754),(610,132503232192687),(613,9298275992726473170974),(614,3449203),(615,10671480878),(616,846779546565034098),(617,127006881923177),(618,100617260548239),(620,123703447691379),(621,96217939001497),(622,138546586230899),(624,36573880323514957748928556),(625,1053945129088696474),(629,102816619053134),(630,14430101646),(634,1121516718168154226),(635,14430101663),(636,70730646661362233630933022),(641,986405979695562867),(643,1040451924875460722),(647,8892371074009718390943),(651,517946396431958042),(652,1974396),(654,10552375366559811977271),(663,127005338452127),(666,103367400765086945107173401),(667,9298276029017134923869),(671,13872496542763753201720),(680,131956429242426),(693,9298140911124588765262),(700,12618036865563303231567),(723,1135039055814991951),(726,16107815009),(728,14497276111),(731,103366957998188231465033759),(732,14698537165),(740,9150404784419448447030),(746,1058448728514674830),(749,253974),(753,2072800),(754,500184299868763656465291255862),(755,416),(757,968374535870169230),(758,13892968618),(759,14020088512500382261301),(760,12282306713),(761,88521223381088),(769,418880400178503690),(770,3481903),(771,128658296430691),(773,428),(775,16711942350),(776,2040014),(777,9150666051479267893455),(779,9150593984536427307062),(782,26038927436),(786,842274297670369430),(789,1974368),(790,127008761372879),(791,1085494517078286505),(798,13208413754460270542886),(799,1585333595798208599),(802,986375740105891990),(806,102816753819802),(807,129207314800838),(808,234211372563578890),(809,113811198918822),(810,13651153631026661179442),(812,13892837530),(815,1085496717980688557),(817,157233317142550),(818,13872496541113814548536),(821,96218677321870),(822,3416427),(825,3800421137437027655711),(827,91819892490382),(829,113811266068649),(831,1966159),(833,12349530255),(837,120410617364555),(841,14020088509751536082989),(842,1080983771161567322),(843,3383355),(845,136351858401432),(849,1040449725517127830),(850,8043600154838469697559),(851,74962256293718162583183510),(854,118209849516198),(858,1288059733152096281),(859,118207567044691),(864,15503843487),(865,100617193595030),(868,127008761307311),(871,968389380955103382),(874,15772377295),(875,13893157023),(876,127008023109791),(877,120960976576539),(878,83571004678233),(881,1139513522210095258),(882,118209245347999),(883,13892845727),(884,118761349890134),(885,945838393240854617),(888,113652309244507547402813528),(889,972895731106177048),(890,114852565094406983399596124),(892,972895730301067417),(894,127008761258150),(895,11437499272096421175334),(896,1135043461982617789),(902,119857237205085),(903,1085496717980852429),(905,13892149319),(908,1058470170803519662),(911,113810125045910),(916,8375664079363223412878),(917,123159128227894),(918,118761685901495),(920,1013428126947156118),(921,131955221250102),(922,1058448728716075162),(925,102816485294234),(927,1058449279075868826),(929,109413152407694),(933,96768768680078),(934,118761685434511),(937,139098825031710),(940,224308761469021),(942,100617260679327),(952,123705729687694),(953,1666447868322136114),(954,129204025663563),(958,15503999119),(967,1080987069696950302),(969,1966304),(971,1080977170870575134),(972,96218006151321),(973,11812593834),(975,1687665),(978,16107430031),(982,1842038771873669164),(983,1687649),(985,1835214),(988,213858971279387),(989,1085496717511073962),(990,1058466322848276639),(992,8670987648569691291822),(994,129206173704365),(999,238050106335263),(1005,517946946456313882),(1006,1966286),(1008,1657454963121332327),(1010,128658095661223),(1011,9298240005716868702286),(1012,1139531116342124698),(1016,111829881547431942942285874),(1020,126458200178759),(1022,13651540942794041221170),(1023,8302021240799134081227),(1024,7600743172038122463310),(1026,16712073422),(1028,127008090284185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567521,get4 s2567521 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567521 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da148c3150bb5 0xc5421c42f1857a 0x1eb412142f98a76 0xc415286e88487) (w 0x90c0b4839103b6 0x19540e0827704a6 0x103c2b381510dea 0x15942a7805f026e)) (q (w 0x139429d85550abe 0xeec26684550696 0x2ec2b0827b001a 0x90e148853a8177) (w 0xc401e82f10aad 0x14ec05d82430bb6 0x2ee13d805f092e 0x16c412a87ff0955))) (q (q (w 0x47436485388487 0xcdc09b80d30ace 0x342af854f0176 0xfca069c27b0a76) (w 0x2ec29d80d30486 0x17e13d805f092e 0x6aa05dc2b90b09 0x94c09e40d38362)) (q (w 0xe741578400823b 0x4f61a584e505ca 0x3a6074838706dd 0x6c602e82db02b1) (w 0x5c40f4864f03ad 0x15541dd84ad0aca 0x5641d581ac83af 0x81c10d80e30ab2)))) (q (q (q (w 0x12542a7837906f6 0x75c3f081ad8c16 0xcd42ad82450aaa 0x15742b285610a9e) (w 0x17c28c834b0982 0x6c20ebc567081e 0x143418387e9023a 0x153c02e815900c6)) (q (w 0x179c33683bb099a 0x75c303855f0116 0x17c2b3860b085a 0xb6416f83fc823b) (w 0xfc41d782530346 0x1741dd84cd078e 0x68c3fe82d88363 0xf1c23183ff05be))) (q (q (w 0x108c0e741d780ba 0xe040d685550487 0x1b403481b103ae 0x4742b2854f066a) (w 0x13341a584e50936 0x1be20d6c05f0776 0x33c29d834103d2 0x1d6427e80a70f5a)) (q (w 0xaa4159855708d2 0x13841f383e5054a 0x17bc17982ef0382 0xf1c2a7846307fe) (w 0x12b41a584e509ae 0x6b404540a78776 0x4741e3813d0ab2 0xda4305842d0aca))))) (q (q (q (q (w 0x2320d6c62b073e 0x92c157861d0f72 0x15742b083f50a9e 0x159408e83c700be) (w 0x13f42f983248363 0x75c1c4838b020a 0x56403181ef0a1a 0x13341a584e50a9e)) (q (w 0x22c2ad82a50776 0x15841fa853f0362 0x4741e3855d035a 0x10b41a584d70aca) (w 0xff2082c05f0c16 0x6b603681a30c06 0xc7c1f282ef09c1 0x6b404780310dd6))) (q (q (w 0x126c2ae80a7070a 0x13941e3869309ae 0x94c2a781350696 0xff413b8292814f) (w 0x22c03880630346 0x181c1f8855f014e 0x13941e381050472 0x153c2b2811d0696)) (q (w 0x1c602f860b085a 0x106a053c25d03cd 0x11dc36782a502fe 0x9ac0a6410584d6) (w 0xe0018538823b 0xb941ce82a50545 0x88c0098212826b 0xc4424740138466)))) (q (q (q (w 0xb040f881e6829b 0x6b612185668347 0x153c0368069081a 0x10b4045834b0936) (w 0x15542ad85650c16 0x12620d8c55b0b5a 0x1c40d881d780f6 0x75c3ee8415092e)) (q (w 0x15e20d8c49700e2 0x124412985570552 0x14340d683070fd2 0x174031806d00d2) (w 0xd2c24d855d0a9e 0x1594045860b0912 0x182c2168071092e 0x4741fc406980be))) (q (q (w 0x476012853a80db 0x155c15482d7007a 0x1594034855500da 0x17c1998071092e) (w 0xc0428640698362 0x6b602e806305b2 0xc420a81050ac1 0x9ac1fc81ad011e)) (q (w 0x1432082c55d0a9e 0x174031811306d6 0x155408285570116 0x182c216855d0a9e) (w 0x8542f980a6820b 0xc0401a82db09fa 0x6b4286825304d2 0xd62ad805d00c6)))))) (q (q (q (q (q (w 0x155c01a84610239 0x1a42ad810500da 0xccc305842d0912 0x153c2b284970362) (w 0x82201ac05f00e2 0x10b41d181eb01be 0x1dd420140638c16 0x181c0b8406985a2)) (q (w 0x11f4208803480db 0x29e1e7869480e3 0xb0c352843f0a09 0x94c0f640df854a) (w 0x2c42698426820b 0x47640085768227 0x19420d6c743047d 0x30c011814f06aa))) (q (q (w 0x12b40d483b3075e 0xedc21783bb099a 0x92c13c40c38062 0x2dc29b83748353) (w 0x30c20f82a501be 0x3c41d78039029e 0x4dc28b83290206 0xeec26684ad0fb6)) (q (w 0x1022019c08f0066 0x5341f94039840e 0x12ac1bb8348811f 0x11dc152837505be) (w 0x23a05bc3f904d6 0x68a047c08d00ba 0x1eec19d40b5816a 0x31c08e86648187)))) (q (q (q (w 0x31e2b9856f0aee 0x12841ba863f08ad 0xf1c09e40df8c16 0x40e15481c281e3) (w 0x14dc15480a70b4d 0xac2053c0e10ad6 0x155c19584a90f5a 0x541d781c104a6)) (q (w 0xce41e381a50caa 0x13341db8459026e 0x15ac31f40158776 0xcb41b940e18aee) (w 0x11a411881eb094e 0x1284154863f044a 0xe74112411d8c16 0x5360278476827b))) (q (q (w 0x128418f86d501f9 0x14d42c7414f8c16 0x1a2c1b941a38a12 0xeec26683b304a6) (w 0x1bfc09383e6834b 0x14e2093c137078e 0x32c29c40f981f2 0x48e09185388197)) (q (w 0x14e2096c12d0a71 0x30429c41298252 0x6c633585388183 0x14e20e1c62f0a71) (w 0x45438c41d78e52 0x7be3cc853883db 0x14e20f8c79b0a71 0x175429c42098906))))) (q (q (q (q (w 0x8561af85388427 0x14e2111c5e50a71 0x1d2c29c4225893a 0x8ce32985388463) (w 0x14e211fc1150f81 0x45427142438976 0x95639f85388497 0x14e212ec7350a71)) (q (w 0x19ec29c427789b6 0x61e0c3853884f3 0x14e20c4c1890a71 0x63429c427b898a) (w 0x7600e8538831b 0x14e2148c2cd0a71 0xa2c29c42118422 0x9ce13985388517))) (q (q (w 0x14e2149c5ed0a71 0x3c29c412b8256 0xa8e2878538801f 0x14e2158c52f0a71) (w 0x54c29c40a5814a 0x8b6116853882a7 0x3ea0e5c1cb0a71 0x1b9429c40fb822a)) (q (w 0xae63de8538822b 0x14e205bc0b70a71 0x7040d341ad835a 0x13340c082f501ca) (w 0xeec1c88459085e 0x10620c0c137076e 0x1860e080610262 0x147a089c1e90225)))) (q (q (q (w 0x113c08b41a7806a 0x2e41a983b7044e 0x2d615b80b48383 0x13f4235804f042e) (w 0x3c415482b30aae 0xda40c3855908de 0x1d40e242178ace 0x13f4159846f029e)) (q (w 0x5ac07d8031016a 0xd2c26b855b024e 0xeec26683b708b2 0x53e05c854f0ace) (w 0xcd4078823f0ab1 0x3ec05a41c586d2 0x5840a784b7008a 0xaa436a846e816b))) (q (q (w 0x85c0e280b50aae 0x15743c9839f034e 0x2d62f185670ab6 0x156425b80410c89) (w 0xbdc07881270a1a 0x15743c9839f06d2 0x11641a584d70ab6 0x159c1dd84cd076e)) (q (w 0x69c0b0854f0bc6 0x1fc04e86dc8083 0x2dc04d809908de 0x4f203fc04f099e) (w 0x2662ab87f90552 0x69c0b0804100fe 0x2d42f185670ab6 0x5ac01084228083))))))) (q (q (q (q (q (q (w 0x2e41db845902ce 0x3940ec407f81d6 0x73c020807f0f5a 0x2d42aa834b0936) (w 0x153c2ae855b0ace 0x103c020c5650bc6 0x1bfc146816680ff 0x11641a584d70a7e)) (q (w 0x2e419f8327076e 0x2d61dd84ad06a6 0x13f415681150aad 0x1a204fc09f03de) (w 0x156408082ed08a6 0x182c24a834b09ca 0x2840f740698a1a 0xab40a68556816f))) (q (q (w 0x32403480b709fa 0x106c09382a5013e 0xedc22c834b09ae 0x159c2a783bb099a) (w 0x12dc19181ee80d3 0x69c020855d00d2 0x105403f856102c2 0xa7c2ab40698082)) (q (w 0x94c018828f054a 0xf1c32a816d07ea 0x13341db8459026e 0xeec256863d03d2) (w 0x155c022873081cb 0x2d425b80e50382 0x159c05c863d03d2 0xda40b0854f0aba)))) (q (q (q (w 0x12b403f81a70082 0x102022c0690776 0x15940228561082a 0xedc21e851c8083) (w 0x1a623c8556808b 0x1fe02084130f25 0x2d62ac81590269 0x106020841100fd)) (q (w 0x147a03fc2a70a3d 0xae428f40e5830e 0x3ee36c851e81d7 0x156c2ac82a90861) (w 0x10419c81158aca 0x340758557045e 0x10400680fb0082 0x3ee04e81ee81d7))) (q (q (w 0x4d6286812789fa 0x147a075c0eb08f9 0x3c0a6c041001a 0x6243cf414f8082) (w 0x155c1da84fd0142 0x153c2b08565026e 0x3ae0a780eb029a 0x11640b480fb0439)) (q (w 0xf1c15483e909be 0x103400785670aae 0x3ec25b414f82c2 0x53e2b28161029e) (w 0x3c2b381030aad 0x156c0a7850d081a 0x153c07580410aca 0x3ae0758415029a))))) (q (q (q (q (w 0x37e38680df0b59 0x94c180807505b1 0x159c00a86550ab2 0x4dc28f8369081e) (w 0xeec26685650f26 0x56020800d0a9e 0x64416f86db0ab1 0x159c11581470caa)) (q (w 0x133400a850d081e 0x153c09b85650776 0xf1c0c040158f26 0xa9437941038ace) (w 0x19540c0845f04a6 0xda42068567078e 0x135c09b80410672 0xeec266854f0d2e))) (q (q (w 0xaa42068102828f 0xce41b481470aae 0x15942a7801501d6 0x156c020800d0a3e) (w 0x3ac20a801481d7 0x54198819c802b 0xc2a075c40d0082 0x12241e28443020a)) (q (w 0x182c1ba83670416 0xce4117823f0ab2 0x103423e82a90662 0x3ac00485570ab6) (w 0x1eb2081c041002a 0xac21d80b1022e 0xb84171844f013a 0x15641db80df06ea)))) (q (q (q (w 0xcc4206823f072a 0x3ac00485570552 0x10400a800d0286 0x40c23e8161096e) (w 0x15942a7840d0ab6 0xcc4139402b881e 0x113204ec331033a 0x1ec03a809b0062)) (q (w 0xaa4220846f0a1a 0x242ab855b0ace 0x10400a800d0286 0x1bf203ac5650056) (w 0x8643be81e70cee 0x3341df81ed05aa 0xac04e807503ca 0x104198800d0286))) (q (q (w 0x11f2006c01502c2 0x10ac09340158daa 0x15640e882590202 0x3c2ab855b0ace) (w 0x104c18b800c8057 0x1142ab400d801a 0x102c0d3404188f2 0xf34067841e808b)) (q (w 0x11841a781db0f72 0x157c303825b01d2 0x10f40b0856701ca 0x179c33683b708b2) (w 0x155c0208045026e 0x1e3a020c00d08f2 0x422020c04100e2 0x15840ac855f0066)))))) (q (q (q (q (q (w 0x13340b0855d0ab6 0x10409b800d0776 0xce28f80450aa2 0x145c02e800b0e3d) (w 0x6400e80e3047a 0xce019855108fa 0x136412d4041881e 0x340b080410ace)) (q (w 0x157a019c54f0066 0x15842aa855902b6 0x157a020c55d0ace 0x113c2a7855d06da) (w 0xcc022c00d076e 0x184c08a85568067 0x11f419c822f01ca 0xcc19b805f081e))) (q (q (w 0x1e7a02fc40b001a 0xdfc2ab87930576 0x10f42b0851f006a 0x3942d64071876e) (w 0xcc041855b0056 0x1c4305848900be 0x49c064402b8a9e 0x342b28151076a)) (q (w 0x3c2ab841300be 0x153c09b80710066 0x3fc2af402b8056 0x34162802a8067) (w 0x17e20787928057 0x1e4a038c3f90169 0x27c2864075816e 0x155c1fc855900ce)))) (q (q (q (w 0x13f425b841b055a 0xac199855d00ea 0x157c2b087930a9e 0xd428f85650ace) (w 0xedc217834b09ca 0x340b0860b092a 0x1d605b851e8057 0xab4041c11305d5)) (q (w 0x1d427e84b7006e 0xac007855700eb 0xedc30584590912 0x58401a85650a3e) (w 0x1e4c209805f0f26 0x153c00680328057 0xce206802b8056 0x17e2b284dd0471))) (q (q (w 0x34019854f026e 0xaa04fc02b0822 0x1fc2ab40b5882a 0x156c2b3851f00e2) (w 0xcc04f833302c2 0x4d2038c0b5001a 0x11bc2ac82b300ce 0xfe404c40678ace)) (q (w 0xccc0b08067030e 0x10bc1a584e5013e 0x153c3058495076e 0x159c006855f00e2) (w 0xac2ad848b0066 0x1eba022c045016a 0x13942ad8067030e 0x12541db842f0696))))) (q (q (q (q (w 0x155c03a85650c16 0x153c28f8565001e 0xedc22c8035008a 0xcc2af860b0912) (w 0x1bc2007c161001a 0x12d40e7855508e6 0xf1c0c18693084a 0xce4015839f026e)) (q (w 0x139426b849b008a 0x3b409984590696 0x159c2a783b7085e 0x1b0402240678066) (w 0x141c05982dc80e3 0x1842ab84250f5a 0x116427282c9023a 0x3b409985e70cda))) (q (q (w 0x126c0e783b7085e 0x9c18940618696 0xabc154838f04c2 0x1842ac846f05ca) (w 0x19c03885550482 0x153c3058495008a 0x159431580330ace 0xac2af80350a3e)) (q (w 0xda006c00f001a 0xedc22c81850106 0x32007c60b0912 0x180a006c02b0822) (w 0x3429d40278452 0x69c27b8024801b 0x1e4c208800d801a 0x1f74006c00d0826)))) (q (q (q (w 0x3600687b28057 0x113401884cf0135 0xd60f5835a8067 0x15942ad82d30acd) (w 0xac20a800c806f 0xd2c24d8090801b 0x1160d0800c8057 0x3e410d801b0359)) (q (w 0x1c4c0b84061801a 0x157c2b2860706ae 0x16a2033c3dd095e 0x1c62d2859d0336) (w 0x140a03ac1450019 0x14ca03fc59b0072 0xca42cf40838336 0x27e09d800c8133))) (q (q (w 0x3205ac13f0019 0x3dc00640c9838e 0x33e07c800c819b 0x3203cc0790019) (w 0x1cc00640df8366 0x3960da800c80e7 0x32074c1b90019 0x6ec00640eb836e)) (q (w 0x3de0a0800c81db 0x32079c0f30019 0xef400640f9835e 0x4061f7800c81ff) (w 0x32081c1d70019 0x824006410587ae 0x44e109800c8213 0x3208ac3990019)))))))) (q (q (q (q (q (q (q (w 0x88c00641178c9a 0x4ce225800c824f 0x3209ac6250019 0x117400641378dc6) (w 0x4fe1f6800c8277 0x320a0c4930019 0x92c00641458486 0x536232800c828f)) (q (w 0x320a7c2550019 0x1dc006415984ba 0x56e268800c80ef 0x320b3c41d0019) (w 0x724006416989d6 0x35e06b800c82d7 0x320b6c65f0019 0x1140004171831a))) (q (q (w 0x116148800c8003 0x320c0c2110019 0x5d400641838516 0x61639d800c82eb) (w 0x320c4c4bd0019 0x77c006412b8256 0x296052800c831b 0x320a9c1530019)) (q (w 0x9b40064017802e 0x6860e5800c8323 0x32044c0890019 0x5dc00641a7888a) (w 0x4540d880ae801b 0x5de3e78556822b 0x6b616580df025d 0x155c28f87cf0a75)))) (q (q (q (w 0x11e401241af876e 0x4b609682788363 0xde1a5849b006d 0x2bc064850d0aae) (w 0x6c20684ed025a 0x4ae07587930256 0x14c42ce85b70aed 0x155c0cb86170552)) (q (w 0x15342e483ac832f 0x4ac3d741b384fa 0x174102412b8ab6 0x79a095c12b036b) (w 0x6de00d81f30b72 0x103402fc13100bd 0x6e63c9812b019e 0x167a04bc0970b39))) (q (q (w 0x25e04b83c70272 0x149c2c886730ad9 0x155c13181970a86 0x4b410f81ad04a6) (w 0x37c07c81b9028a 0x1e4c06783330256 0xc5c2ad87af0526 0x392095c7b30362)) (q (w 0x6c08a412d837a 0x2fc2b94115830a 0x6aa09cc59b0b16 0x33c03a41978fce) (w 0x6b619a81088357 0x2161fb80850115 0x159423782a900d1 0x1e4c208812b0bc6))))) (q (q (q (q (w 0x1bc03540698ab6 0x15542ac81cf011a 0xedc21e85670aca 0x178c28f834b0936) (w 0x10442ad80690256 0x22403e40698f26 0x1e40d5406b829a 0x1f60c3806880df)) (q (w 0x294037807904de 0x5c436b406f80d2 0x4ae0d680198032 0x103407e802d0ab1) (w 0x74071855700ce 0x2c38f807300ba 0x294037812b0dae 0x103423e406780d2))) (q (q (w 0x168407885a282e3 0x3f407d81a2830f 0x61c106838f071a 0xe7c2ac82590366) (w 0x155c0b880e1014e 0x13341a5849b090a 0x29e052812b0776 0x7ac3f8825902a9)) (q (w 0x16442c285930ada 0x121426680a70a86 0x4ac2ab80670776 0x19e03480a500de) (w 0x57a037c4cf0019 0x29e03c80a504ee 0x38601884cf034d 0x2942ab80a70065)))) (q (q (q (w 0x1412019c06900f2 0xeec24282eb04ee 0x150c03480a50aae 0x16442b681eb0b2e) (w 0x2942ab807d0066 0x1a2019c06900f2 0x2f420240a78032 0xe8405783970f8a)) (q (w 0x2f60b580e5016a 0xa2425783430b39 0xe7422d83dd0552 0x3f42ad85590ace) (w 0x44c0b380b1017a 0x29c0848327099e 0x1bc02e807303e2 0x1a40528557019e))) (q (q (w 0xf0a037c03300ce 0x1c7c19980a781be 0x7436b80a50016 0x1a4033803300de) (w 0xc43fc829480cf 0x133c13b809b02be 0x29430584890aae 0x20205ec06900ce)) (q (w 0xb9c18940818552 0x16342d085770a2a 0x2f402e80730102 0x2942ab860b092a) (w 0x1a403780670066 0x164c01a856c8103 0x155c04085910b0a 0x19c0198069014a)))))) (q (q (q (q (q (w 0xf8c1f8403380de 0x12bc12c83a3067a 0x164c1ee81750652 0x16440f585850666) (w 0x60c03440358afa 0x19e30780338066 0x1964033406f80fa 0x102c019407d80d2)) (q (w 0x162401c846a8067 0x2942ab802d0b0e 0x3f41e1801d01c6 0xccc00e80df0066) (w 0x17403780a50032 0x19c034807d00e6 0xce08781f0805b 0xdc4204808700fd))) (q (q (w 0xf7425c84ed0abe 0x38c103840f082a 0x18400d80750476 0x195404c4039805a) (w 0x6f40758131034a 0x13342af807102a2 0x103c030c4150776 0x38c067821f04a6)) (q (w 0xe6016803900ea 0x19e17d826905b1 0xa6a034c02d036e 0xb413584910502) (w 0x1141d2818c80df 0x48c087827b0302 0x53c0c2840f000a 0xb4067800d02b2)))) (q (q (q (w 0x1f6380839a801b 0x147c03fc37f0e65 0x155c20a860b085a 0xb401c806900de) (w 0x103c20a80448073 0x4442af4045866a 0x266207802c8103 0x20e29480830a55)) (q (w 0x161c2c7819b0b11 0x157c0368070817b 0x12bc00d823d03d2 0x38c016804507ba) (w 0x1b601684150132 0x162a038c0bf010d 0x1c409c4087817a 0x65c043855f01a6))) (q (q (w 0x1141ee84b901c6 0xe404c806d082a 0x2142ac406d805a 0x6f4074407181d2) (w 0x1c428f408582a2 0x182c216806d010a 0x105401c802d008a 0x49c107406d805a)) (q (w 0x21605a813680e3 0x155c305842d00fd 0x8f40fc81ae80ff 0x1c42a6401b8036) (w 0x3e403e40718a82 0x176c00382aa810f 0x1c401682250462 0xa141338087028a))))) (q (q (q (q (w 0x6c11080e30ac2 0x1b406783330132 0xfcc03840bd8072 0x26407180bd0ac2) (w 0x33c01c801b0442 0x149423a829880e3 0x2f629585330a42 0x16402b80a3005d)) (q (w 0x4c417c82bd0092 0x21c0a280eb01b6 0x14ec0bb828504ce 0xedc00d80bd00e2) (w 0x1b401c802d0132 0x1054067833301c6 0x8cc3ee401b805a 0x6c08a87dc805f))) (q (q (w 0x14b200dc02d082a 0x6d400d40398106 0x116022802c8037 0x6a02bc07d01c9) (w 0x196200dc02d0826 0x94c030405980f2 0x16403a821f01c6 0xb403c8045081e)) (q (w 0x87418440458036 0x1b9c36b80a103d2 0x29430584890aae 0x103c1ee84b90082) (w 0xb4022812b082a 0x1fe418140458036 0x103c1dc825301c2 0x1a400680670666)))) (q (q (q (w 0x2942ab802d00f2 0x72006c0450036 0x196400c8333014e 0x34022801b014a) (w 0x660ca8548801b 0x7600d80b70059 0x12dc00c867f018d 0x155c1a584d7003a)) (q (w 0x105400d800d014a 0x360168413005a 0x156428681250acd 0xb200cc55f0aaa) (w 0x32001c00d0006 0x25c1b1401b8362 0x85412981310766 0x1334016840f043e))) (q (q (w 0x76006806f0776 0x3404c826f0281 0xc00d801d0666 0xf7425c8080803b) (w 0x38c00e80030036 0x56c1ed8086808b 0xccc006804501ee 0x102022c0990006)) (q (w 0x2640a683dd0972 0xc00d801d008a 0x10540168413001a 0xe407a801b805a) (w 0x182c21680e30132 0x3404c81410006 0xb420a80030666 0x2640968150803b))))))) (q (q (q (q (q (q (w 0x13e201cc01d0006 0x80c00d40418996 0x26401c81310082 0xf6c02b40398006) (w 0x3404c803901ee 0x105400e80030666 0xe0168413005a 0x6c12680df0eb9)) (q (w 0x4a200dc00d0006 0x34126801b099e 0x360e680038006 0x11f200dc10d0abd) (w 0x12e400d401d801a 0x15840ce832707ba 0xc207815901c6 0xa00ec0ed003a))) (q (q (w 0xb60678337033a 0x7d40fe80d50449 0x103c03f80bc8073 0xe9410f803908fa) (w 0xb40a281cd033a 0xc07180cf01f2 0xe603a802d803a 0x3a2020c0650ab1)) (q (w 0xba019c02d0066 0x2d401980af0182 0xc0168039003a 0x156c24d82d2803b) (w 0xdfc21a85670a1a 0xbe1538530805b 0x147c28680410031 0x156417485548067)))) (q (q (q (w 0x9ca01cc51f0abe 0x33c001801d066e 0xe42b3404180ea 0x103420a802c8073) (w 0x185c2208542805b 0x684286802d0a9a 0x155c28f840d082a 0x8b400381c2805b)) (q (w 0xb4017854a808b 0xc0978557008a 0x104067800d003a 0xbe02280ae805b) (w 0x3ac01680330192 0x33c00e8003081a 0x512006c00d01e6 0x3400180f9008a))) (q (q (w 0x48a006c01d0082 0x340c2827b0196 0x360da8003003a 0x762b381570ab1) (w 0xb62ac80fd04fd 0x3600180dd0019 0x2bc21481fb08f9 0x12e400d85608067)) (q (w 0x734402401b87ba 0x342088003001a 0x40c00580d4801b 0x2bc267819d0136) (w 0xac4006800301e6 0x6a005c00d0006 0x38c1cd801b864e 0x2d40a2818502ba))))) (q (q (q (q (w 0x2b40a98191010a 0x34001800b0156 0xc07982b08017 0x103c00c4041801a) (w 0x1cc03c805d08fa 0x1040a98191039a 0x2e00680030016 0x340528041002d)) (q (w 0x104c01940198006 0xce07980030016 0x38c019801b0209 0x640c8800b0816) (w 0x3400182b10006 0x2b405482a28017 0x340528003002e 0x3cc01740178016))) (q (q (w 0x34158800b0006 0x105401b40198006 0x2ac0a280c90a1a 0x104400c80a50aae) (w 0x2c0068017081a 0x73401580ba8033 0x1e4039841501fa 0x104404e801900ba)) (q (w 0x155c0058017081a 0x60c00680a50006 0x95c2ae4003801a 0x108412f400b8006) (w 0xd6425884b308fe 0xe441f3836304ea 0x135c059816302ca 0xffa006c3c70696)))) (q (q (q (w 0x40a483fd004e 0x10b404580110052 0x13341d784e50c16 0x119a000c34b0776) (w 0x176c07380ef0166 0xf7430281190236 0x5e0f080028023 0xf2c1d886b707d1)) (q (w 0x135c008840b0aca 0xf42ab80310696 0xc2ed83bb099a 0x176c00b816502c6) (w 0x4629d851f0abe 0xad42058235061d 0x2c2d881f70022 0x14ec28f83f30332))) (q (q (w 0xf4006848c8023 0x23416783b7003e 0xce400185650ace 0x443ee8411073e) (w 0x46a006c51f0016 0xc9c12983b302ca 0xf42ab862d0d46 0x176c22784cd0062)) (q (w 0x3400183b70776 0x3629d851f0016 0x45c06280cd015d 0x460bc817d01da) (w 0x234031803b0025 0x15942ab82cf0ff2 0x182c23d855d0aaa 0x600083f08027)))))) (q (q (q (q (q (w 0x4c432a82530505 0x16c31f40178022 0x156400b85570552 0x135c266803100ba) (w 0xc6c04680f10942 0xf1c305834b0776 0xce42ad85650ace 0xc206839f06d2)) (q (w 0x155c1378038802f 0x23402e8337037e 0x1f742068611002e 0x5e3ee8415001a) (w 0x66010802306c5 0xfa00bc0170aa9 0x5fc21983670566 0x10542ad8135039e))) (q (q (w 0xda40b68013050e 0xf1c00c833502c2 0x155418d80310aca 0x2009c60b0942) (w 0xf1c009855f0c0e 0x340b085650a32 0x184400b80030fba 0x340a580018a3e)) (q (w 0xc9c09887728027 0x9435380110d46 0x1334018808b00ba 0x182c1dd85db085a) (w 0x344000800d0026 0x942008c00d0002 0x1ab200bc0250daa 0x92420d80b102fe)))) (q (q (q (w 0x15942af855d0ac2 0x5c012872d054a 0x400883bb095a 0x942008c013001a) (w 0x3440fd80250c9e 0x94200bc001001a 0x1c3c012872d03fe 0x340008017066a)) (q (w 0x17c26a40198022 0x44206805309da 0x340008013002e 0x400680250032) (w 0x13c13840018a3e 0xc14b8074801b 0x42a008c3b7089e 0x94c0988363048e))) (q (q (w 0x103400283d502fa 0x420880510bd6 0x242009c0110f26 0x155c1bb835d00ee) (w 0x14003877d069a 0x178c30584a10126 0x134281809b040e 0x1e4c00084110026)) (q (w 0x10c04840058022 0x3c42c1401387a2 0x1034009857b0b02 0x1c150860b0942) (w 0xe7c002804d0136 0x1e4c000841106d2 0xc82002c55b0022 0x67c34d82010d86))))) (q (q (q (q (w 0x154208829d058e 0x1d34132809f0d06 0x9bc0a3809b012a 0xc2f1804d043e) (w 0x1400887930002 0x15b401a8596802f 0x15fc07e816e8033 0xafc02185690af6)) (q (w 0x182c25083d10026 0xa84208877d0032 0x1034026809b000e 0x440028337002e) (w 0x159a002c7930002 0x156c2b2855901e2 0x1432c8000800f 0x10442068006800b))) (q (q (w 0x1e4c0028079073e 0xb2003c3690002 0x1254039805d0bc6 0x157a009c5570c16) (w 0x156c2aa8559023e 0x1e4039860b092a 0x4002800700ba 0x1c27b8000800f)) (q (w 0x1403c8012800f 0x46a002c0070002 0x1e1db844f049e 0x1e92009c40f0009) (w 0x44026809b082a 0x1432008c001000a 0x11240024017803a 0x3400b8556800b)))) (q (q (q (w 0x1cc02e860b092a 0x14000801100f2 0x17406b40018026 0xc331808b0062) (w 0xd7421b40058002 0xcc40b68237015e 0x4fc080400d860a 0x222008c0010662)) (q (w 0x4080401381c6 0x147c08386b4802f 0x6600184fd0a76 0x2200dc7e501fd) (w 0x1e422640098002 0x8bc0b48018803b 0x2ba00cc00102e6 0xf640ea80b501b2))) (q (q (w 0x11ba00fc1fb0786 0x121c2ad821d003a 0x102c117816909fa 0x6436c85570826) (w 0x3a00ec00102e6 0x159436c8557090e 0x6429d801d09fa 0x40b9822f02d2)) (q (w 0x8bc0b48006801f 0x5cc00780030002 0x6a2003c4110826 0x1394000846f05ca) (w 0x157c1c185590696 0x13dc2ab401d8ace 0xedc22c83610043 0x8bc0b4853b0aca))))))))) (q (q (q (q (q (w 0x13f42ae80030002 0x5cc00780070032 0x3e00084f5000f 0x156c2b282a90019) (w 0xf42ab80010286 0x242ab80010286 0x50a00cc0150822 0x362ab8001001a)) (q (w 0x77200cc0190e55 0x12424780c300ba 0x8e00180070002 0x185c2a681eb0279) (w 0xfcc2a1853d0a8a 0x103400080230aae 0x147c00a84110032 0x11c0c940158daa))) (q (q (w 0x6600080f7000e 0x4042f8818b015d 0x400c84170312 0xd941d34023800e) (w 0xb54099870103c6 0xe4c09d837d021e 0x62c06b80af019a 0x4408080470be2)) (q (w 0x54011840d0822 0x14ea008c0070002 0x8e2ab8015854e 0x15b42bb82a90019) (w 0x242ab803d0636 0x14ec18b87930006 0x24316801e8013 0x44000833102da)))) (q (q (q (w 0x2628f800b0f26 0x62c05780cd00d5 0x440038017031e 0x1124004c0090002) (w 0x155c03d84ec8017 0x2e000800b002a 0x2c28d814307a5 0x5a2005c0010006)) (q (w 0x1054000800d8cfe 0xfca004c00b0012 0x1582005c46d001e 0xf84205855b003a) (w 0x147c20880090016 0x15540bd82ce8017 0x14ec000808e801f 0x159400785588023))) (q (q (w 0x2e008800b0ab6 0xa94007c46f0ab5 0x178c008800b0b62 0x1594154800e8017) (w 0x2c1f9400f8ab6 0x3fa005c51f0a76 0x3dc003804b068e 0x6c1ef40118002)) (q (w 0x3dc00381d30096 0x41c00240178002 0x4c28540058016 0x10342b382d3023a) (w 0x148c1a587970936 0x5a411782c90022 0x46298852b0002 0x40b482450ea5))))) (q (q (q (w 0xaa400b85228027 0x159c2928531073a 0x149c00c80110026 0x16004800b000a) (w 0xaf440440098826 0x2e0028023000e 0x1cc40f4863d0241 0x2e42ed85570062)) (q (w 0x14ec2ae8565002a 0xeec25680070006 0x147c002800b0012 0x1420a8001001a) (w 0x178c00780208003 0x1e4c3d9841100b2 0x1e943b840038002 0x105400380010006))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h32 h55 h59 h61 h67 h69 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2567521 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u98 Z1828 98),(R (R Z3200 u61 61) u64 64),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z722,(R u98 Z2151 98),Z3716,Z722⟩,⟨Z1076,Z2359,Z3929,Z1076⟩,⟨Z1398,Z2753,Z4122,Z1398⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1904 u69 69) u97 97),Z3325,(R u1 Z420 1)⟩,⟨Z810,(R (R Z2221 u111 111) u123 123),Z3762,Z810⟩,⟨(R Z1176 u95 95),Z2474,Z3969,(R Z1176 u95 95)⟩,⟨Z1447,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4160,Z1447⟩⟩,⟨⟨(R u67 Z543 67),(R u40 Z2013 40),Z3491,(R u67 Z543 67)⟩,⟨Z950,Z2258,Z3826,Z950⟩,⟨Z1274,(R (R Z2619 u55 55) u59 59),Z4040,Z1274⟩,⟨Z1509,(R Z2963 u125 125),Z1509,Z1509⟩⟩,⟨⟨Z620,(R Z2088 u33 33),Z3613,Z620⟩,⟨(R Z1021 u68 68),Z2330,Z3866,(R Z1021 u68 68)⟩,⟨Z1341,Z2682,(R (R Z4075 u32 32) u96 96),Z1341⟩,⟨(R u98 Z1735 98),Z3071,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1854,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z747 u16 16),Z2172,Z3722,(R Z747 u16 16)⟩,⟨(R u82 Z1107 82),(R u63 Z2385 63),Z3939,(R u82 Z1107 82)⟩,⟨Z1414,Z2767,Z4128,Z1414⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1922 34),Z3333,(R u1 Z426 1)⟩,⟨(R u82 Z906 82),Z2229,Z3774,(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2499,Z3975,(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1470 u61 61),Z2912,Z4167,(R Z1470 u61 61)⟩⟩,⟨⟨(R u67 Z547 67),(R u40 (R u8 Z2021 8) 40),Z3536,(R u67 Z547 67)⟩,⟨Z961,Z2276,Z3833,Z961⟩,⟨(R u18 Z1293 18),(R (R Z2641 u119 119) u123 123),Z4046,(R u18 Z1293 18)⟩,⟨Z1533,Z2968,Z1533,Z1533⟩⟩,⟨⟨Z630,Z2096,Z3635,Z630⟩,⟨Z1032,Z2335,Z3875,Z1032⟩,⟨(R Z1364 u59 59),Z2700,Z4103,(R Z1364 u59 59)⟩,⟨Z1746,(R (R Z3094 u59 59) u64 64),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1872,(R u128 (R u127 Z3295 127) 128),(R u1 Z211 1)⟩,⟨Z751,(R Z2191 u59 59),Z3737,Z751⟩,⟨(R u82 Z1115 82),(R u63 Z2394 63),Z3951,(R u82 Z1115 82)⟩,⟨Z1429,Z2782,Z4135,Z1429⟩⟩,⟨⟨Z512,(R u40 Z1959 40),Z3341,Z512⟩,⟨Z917,Z2239,Z3793,Z917⟩,⟨Z1235,Z2525,Z3979,Z1235⟩,⟨Z1479,(R (R Z2935 u59 59) u61 61),Z1479,Z1479⟩⟩,⟨⟨Z557,(R u40 (R Z2032 u36 36) 40),Z3559,Z557⟩,⟨(R u18 Z974 18),(R Z2300 u61 61),Z3840,(R u18 Z974 18)⟩,⟨(R u82 Z1316 82),Z2647,Z4056,(R u82 Z1316 82)⟩,⟨(R Z1552 u96 96),Z2978,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨Z634,(R (R Z2115 u73 73) u97 97),Z3651,Z634⟩,⟨Z1043,Z2342,Z3883,Z1043⟩,⟨Z1370,(R (R Z2724 u55 55) u61 61),Z4109,Z1370⟩,⟨Z1777,(R u128 Z3114 128),Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z1886,Z3317,(R u67 Z344 67)⟩,⟨(R (R Z775 u95 95) u111 111),Z2211,Z3756,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),(R u63 Z2401 63),Z3963,(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨(R Z1442 u96 96),Z2795,Z4140,(R Z1442 u96 96)⟩⟩,⟨⟨Z524,(R (R Z2006 u104 104) u111 111),Z3464,Z524⟩,⟨Z935,Z2254,Z3806,Z935⟩,⟨(R Z1256 u17 17),Z2594,(R (R Z4019 u32 32) u96 96),(R Z1256 u17 17)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2958,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z616 u68 68),Z2076,Z3579,(R Z616 u68 68)⟩,⟨(R u82 Z1000 82),(R (R Z2325 u111 111) u125 125),Z3859,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R (R Z2670 u36 36) u50 50),(R (R Z4069 u32 32) u96 96),(R u82 Z1325 82)⟩,⟨(R u63 Z1571 63),Z2998,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z660,(R u34 Z2131 34),Z3684,Z660⟩,⟨Z1064,Z2354,Z3919,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z4113,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u67 Z1790 67),Z3194,(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u98 Z1839 98),(R (R Z3201 u61 61) u64 64),(R u67 (R u65 Z125 65) 67)⟩,⟨Z724,(R u98 Z2154 98),Z3718,Z724⟩,⟨(R u18 Z1081 18),Z2362,Z3930,(R u18 Z1081 18)⟩,⟨Z1403,Z2755,Z4123,Z1403⟩⟩,⟨⟨(R u1 Z421 1),(R u40 (R u34 Z1906 34) 40),Z3327,(R u1 Z421 1)⟩,⟨Z816,(R (R Z2222 u111 111) u123 123),Z3763,Z816⟩,⟨(R (R Z1177 u95 95) u119 119),(R u128 Z2480 128),Z3970,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1453,(R u128 Z2896 128),Z4161,Z1453⟩⟩,⟨⟨Z544,(R u40 Z2014 40),Z3495,Z544⟩,⟨(R u67 Z951 67),Z2259,Z3828,(R u67 Z951 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2620 u55 55) u59 59),Z4041,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1510,(R (R Z2964 u123 123) u125 125),Z1510,Z1510⟩⟩,⟨⟨Z621,(R Z2089 u33 33),Z3620,Z621⟩,⟨Z1023,Z2331,Z3868,Z1023⟩,⟨Z1349,Z2692,(R (R Z4076 u32 32) u96 96),Z1349⟩,⟨(R u98 Z1736 98),Z3085,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1855,(R u128 (R u127 Z3291 127) 128),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R Z748 u7 7) u16 16),Z2174,Z3724,(R (R Z748 u7 7) u16 16)⟩,⟨(R u82 Z1108 82),(R u63 Z2388 63),Z3940,(R u82 Z1108 82)⟩,⟨Z1423,Z2768,Z4129,Z1423⟩⟩,⟨⟨Z498,(R u98 Z1936 98),Z3335,Z498⟩,⟨(R u82 Z907 82),Z2230,Z3786,(R u82 Z907 82)⟩,⟨Z1212,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3976,Z1212⟩,⟨(R Z1471 u61 61),Z2932,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z548,(R u40 Z2025 40),Z3538,Z548⟩,⟨(R u67 Z962 67),Z2283,Z3835,(R u67 Z962 67)⟩,⟨(R u18 Z1297 18),(R (R Z2642 u119 119) u123 123),Z4048,(R u18 Z1297 18)⟩,⟨Z1534,Z2969,Z1534,Z1534⟩⟩,⟨⟨Z631,Z2102,Z3639,Z631⟩,⟨Z1037,Z2337,Z3880,Z1037⟩,⟨(R Z1366 u59 59),Z2710,Z4104,(R Z1366 u59 59)⟩,⟨Z1763,(R (R Z3096 u59 59) u64 64),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z1877 u33 33),(R u128 (R u127 Z3296 127) 128),(R u1 Z212 1)⟩,⟨Z752,(R Z2193 u59 59),Z3738,Z752⟩,⟨(R u82 Z1120 82),(R u63 Z2396 63),Z3952,(R u82 Z1120 82)⟩,⟨Z1430,Z2783,Z4136,Z1430⟩⟩,⟨⟨Z518,(R (R Z1984 u7 7) u55 55),Z3430,Z518⟩,⟨Z922,Z2242,Z3799,Z922⟩,⟨Z1236,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3980,Z1236⟩,⟨Z1490,(R (R Z2938 u59 59) u61 61),Z1490,Z1490⟩⟩,⟨⟨(R u67 Z558 67),Z2064,Z3572,(R u67 Z558 67)⟩,⟨(R u18 Z985 18),(R Z2302 u61 61),Z3848,(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),Z2652,Z4061,(R u82 Z1319 82)⟩,⟨(R u63 Z1566 63),(R Z2989 u50 50),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z647,Z2117,Z3665,Z647⟩,⟨Z1051,Z2343,Z3884,Z1051⟩,⟨Z1375,(R (R Z2726 u55 55) u61 61),Z4110,Z1375⟩,⟨(R u67 Z1779 67),(R u128 Z3115 128),(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z1892,Z3318,(R u67 Z345 67)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),Z3758,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),(R u63 Z2402 63),Z3964,(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨(R Z1443 u96 96),(R Z2804 u114 114),Z4154,(R Z1443 u96 96)⟩⟩,⟨⟨Z525,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3465,Z525⟩,⟨(R (R Z940 u3 3) u17 17),Z2255,Z3813,(R (R Z940 u3 3) u17 17)⟩,⟨Z1262,Z2598,(R (R Z4035 u32 32) u96 96),Z1262⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z617 u68 68),Z2080,Z3589,(R Z617 u68 68)⟩,⟨(R u82 Z1007 82),(R (R Z2326 u111 111) u125 125),Z3860,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z2679,(R (R Z4070 u32 32) u96 96),(R u82 Z1329 82)⟩,⟨(R u63 Z1572 63),Z3001,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u34 Z2134 34),Z3686,(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2356,Z3923,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z4114,(R (R Z1392 u95 95) u123 123)⟩,⟨(R u67 Z1791 67),Z3196,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1850 u68 68) u104 104),(R Z3228 u125 125),(R u67 (R u65 Z126 65) 67)⟩,⟨Z736,(R u98 Z2157 98),Z3719,Z736⟩,⟨(R u18 Z1094 18),Z2364,Z3931,(R u18 Z1094 18)⟩,⟨Z1404,Z2761,Z4124,Z1404⟩⟩,⟨⟨(R u1 Z423 1),(R u40 (R u34 Z1916 34) 40),Z3328,(R u1 Z423 1)⟩,⟨(R (R Z829 u72 72) u96 96),Z2223,Z3765,(R (R Z829 u72 72) u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2483 u104 104) u111 111),Z3971,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1464,(R u128 Z2903 128),Z4163,Z1464⟩⟩,⟨⟨Z545,(R u40 Z2019 40),Z3496,Z545⟩,⟨Z952,Z2267,Z3829,Z952⟩,⟨(R (R Z1285 u73 73) u81 81),Z2630,Z4044,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1519,Z2965,Z1519,Z1519⟩⟩,⟨⟨Z622,Z2091,Z3632,Z622⟩,⟨Z1025,Z2332,Z3873,Z1025⟩,⟨Z1355,(R Z2697 u114 114),(R (R Z4077 u32 32) u96 96),Z1355⟩,⟨(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1866,(R u128 (R u127 Z3292 127) 128),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z749 u7 7) u16 16),Z2179,Z3733,(R (R Z749 u7 7) u16 16)⟩,⟨(R u82 Z1109 82),(R u63 Z2390 63),(R (R Z3946 u32 32) u96 96),(R u82 Z1109 82)⟩,⟨Z1424,(R Z2776 u50 50),Z4131,Z1424⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1937 98),Z3337,(R (R Z509 u66 66) u73 73)⟩,⟨(R u82 Z910 82),Z2233,Z3787,(R u82 Z910 82)⟩,⟨Z1215,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3977,Z1215⟩,⟨(R Z1473 u61 61),(R (R Z2933 u59 59) u61 61),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u67 Z555 67),(R u40 (R u8 Z2026 8) 40),Z3540,(R u67 Z555 67)⟩,⟨(R u67 Z963 67),(R Z2297 u61 61),Z3837,(R u67 Z963 67)⟩,⟨(R u18 Z1299 18),(R (R Z2645 u119 119) u123 123),Z4049,(R u18 Z1299 18)⟩,⟨Z1535,Z2972,Z1535,Z1535⟩⟩,⟨⟨Z632,(R (R Z2112 u73 73) u97 97),Z3641,Z632⟩,⟨Z1038,Z2339,Z3881,Z1038⟩,⟨(R Z1367 u59 59),(R (R Z2721 u55 55) u61 61),Z4105,(R Z1367 u59 59)⟩,⟨(R (R (R Z1769 u3 3) u33 33) u36 36),(R u128 Z3110 128),(R (R (R Z1769 u3 3) u33 33) u36 36),(R (R (R Z1769 u3 3) u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z1880,(R u128 (R u127 Z3298 127) 128),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2195 u59 59),Z3739,(R (R Z773 u95 95) u111 111)⟩,⟨Z1129,(R u63 Z2398 63),Z3959,Z1129⟩,⟨Z1436,Z2787,Z4137,Z1436⟩⟩,⟨⟨Z519,Z1997,Z3460,Z519⟩,⟨Z924,Z2250,Z3800,Z924⟩,⟨Z1242,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4017,Z1242⟩,⟨(R (R Z1495 u95 95) u125 125),Z2947,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z610,Z2067,Z3575,Z610⟩,⟨(R u82 Z997 82),Z2320,Z3854,(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),Z2654,(R (R Z4067 u32 32) u96 96),(R u82 Z1322 82)⟩,⟨(R u63 Z1568 63),Z2994,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z648,(R u34 Z2119 34),Z3682,Z648⟩,⟨Z1053,Z2345,Z3885,Z1053⟩,⟨(R Z1388 u95 95),Z2736,Z4111,(R Z1388 u95 95)⟩,⟨Z1780,(R u128 Z3116 128),Z1780,Z1780⟩⟩⟩,⟨⟨⟨Z346,(R (R Z1900 u69 69) u97 97),Z3321,Z346⟩,⟨Z804,(R (R Z2219 u111 111) u123 123),Z3759,Z804⟩,⟨(R (R Z1155 u7 7) u55 55),Z2435,Z3965,(R (R Z1155 u7 7) u55 55)⟩,⟨(R Z1445 u96 96),(R Z2805 u114 114),Z4156,(R Z1445 u96 96)⟩⟩,⟨⟨Z531,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3467,Z531⟩,⟨Z948,Z2256,Z3816,Z948⟩,⟨Z1265,(R (R Z2615 u55 55) u59 59),Z4038,Z1265⟩,⟨Z1500,(R (R Z2960 u123 123) u125 125),Z1500,Z1500⟩⟩,⟨⟨Z618,Z2083,Z3591,Z618⟩,⟨(R u82 Z1009 82),(R (R Z2328 u111 111) u125 125),Z3861,(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),Z2680,(R (R Z4073 u32 32) u96 96),(R u82 Z1332 82)⟩,⟨(R u63 Z1573 63),(R Z3015 u114 114),(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u98 Z2145 98),Z3690,(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2357,(R (R Z3925 u32 32) u96 96),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z4115,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u67 Z1792 67),(R (R Z3198 u61 61) u64 64),(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1852,(R u63 Z3246 63),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z746 u7 7) u16 16),Z2170,Z3721,(R (R Z746 u7 7) u16 16)⟩,⟨(R u82 Z1103 82),Z2365,Z3938,(R u82 Z1103 82)⟩,⟨Z1410,Z2762,Z4127,Z1410⟩⟩,⟨⟨(R u1 Z424 1),(R u40 (R u34 Z1917 34) 40),Z3331,(R u1 Z424 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2226,Z3773,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2488,Z3972,(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1469 u61 61),(R (R Z2908 u104 104) u119 119),Z4164,(R Z1469 u61 61)⟩⟩,⟨⟨(R u67 Z546 67),(R u40 (R u8 Z2020 8) 40),Z3506,(R u67 Z546 67)⟩,⟨(R u67 Z960 67),Z2275,Z3830,(R u67 Z960 67)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2636,Z4045,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1532,Z2966,Z1532,Z1532⟩⟩,⟨⟨Z628,Z2093,Z3633,Z628⟩,⟨Z1027,Z2333,Z3874,Z1027⟩,⟨(R Z1363 u59 59),(R Z2699 u114 114),(R (R Z4078 u32 32) u96 96),(R Z1363 u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3093 u59 59) u64 64),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z1867,(R u128 (R u127 Z3293 127) 128),(R (R u67 Z139 67) u68 68)⟩,⟨(R Z750 u7 7),Z2185,Z3735,(R Z750 u7 7)⟩,⟨(R u82 Z1113 82),(R u63 Z2392 63),Z3949,(R u82 Z1113 82)⟩,⟨Z1428,Z2781,Z4132,Z1428⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1958,Z3339,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2235,Z3789,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3978,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1478,(R (R Z2934 u59 59) u61 61),Z1478,Z1478⟩⟩,⟨⟨(R u67 Z556 67),(R u40 (R u8 Z2031 8) 40),Z3543,(R u67 Z556 67)⟩,⟨(R u18 Z972 18),(R Z2299 u61 61),Z3839,(R u18 Z972 18)⟩,⟨(R u18 Z1306 18),(R (R Z2646 u119 119) u123 123),(R (R Z4050 u32 32) u96 96),(R u18 Z1306 18)⟩,⟨Z1536,Z2977,Z1536,Z1536⟩⟩,⟨⟨Z633,(R (R Z2114 u73 73) u97 97),Z3642,Z633⟩,⟨Z1039,Z2341,Z3882,Z1039⟩,⟨Z1369,(R (R Z2722 u55 55) u61 61),Z4108,Z1369⟩,⟨(R (R (R Z1770 u3 3) u33 33) u36 36),Z3111,(R (R (R Z1770 u3 3) u33 33) u36 36),(R (R (R Z1770 u3 3) u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z1881,(R u128 (R Z3316 u96 96) 128),(R u67 Z343 67)⟩,⟨(R (R Z774 u95 95) u111 111),(R Z2196 u59 59),Z3745,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1151 u24 24) u55 55),(R u63 Z2399 63),Z3960,(R (R Z1151 u24 24) u55 55)⟩,⟨(R Z1441 u96 96),Z2788,Z4139,(R Z1441 u96 96)⟩⟩,⟨⟨Z522,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3463,Z522⟩,⟨Z926,Z2253,Z3803,Z926⟩,⟨Z1248,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4018,Z1248⟩,⟨(R (R Z1496 u95 95) u125 125),Z2948,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z615 u68 68),Z2070,Z3577,(R Z615 u68 68)⟩,⟨(R u82 Z998 82),(R (R Z2323 u111 111) u125 125),Z3858,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),Z2656,(R (R Z4068 u32 32) u96 96),(R u82 Z1323 82)⟩,⟨(R u63 Z1569 63),Z2995,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z654,(R u34 Z2122 34),Z3683,Z654⟩,⟨Z1058,Z2351,Z3886,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),Z2745,Z4112,(R (R Z1389 u95 95) u123 123)⟩,⟨Z1789,Z3177,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z1901 u69 69) u97 97),Z3323,(R u1 Z417 1)⟩,⟨Z807,(R Z2220 u123 123),Z3760,Z807⟩,⟨Z1156,(R (R Z2458 u16 16) u64 64),(R (R Z3966 u32 32) u96 96),Z1156⟩,⟨(R Z1446 u96 96),Z2859,Z4157,(R Z1446 u96 96)⟩⟩,⟨⟨(R Z536 u3 3),(R (R Z2010 u111 111) u119 119),Z3488,(R Z536 u3 3)⟩,⟨(R u67 Z949 67),Z2257,Z3823,(R u67 Z949 67)⟩,⟨Z1268,(R (R Z2616 u55 55) u59 59),Z4039,Z1268⟩,⟨Z1507,(R (R Z2961 u123 123) u125 125),Z1507,Z1507⟩⟩,⟨⟨Z619,(R Z2086 u33 33),Z3596,Z619⟩,⟨(R u82 Z1011 82),Z2329,Z3864,(R u82 Z1011 82)⟩,⟨(R u82 Z1334 82),Z2681,(R (R Z4074 u32 32) u96 96),(R u82 Z1334 82)⟩,⟨(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R Z3017 u114 114),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u98 Z2148 98),Z3697,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2358,Z3928,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1394,(R (R Z2752 u119 119) u125 125),Z4118,Z1394⟩,⟨(R u98 Z1827 98),(R (R Z3199 u61 61) u64 64),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
