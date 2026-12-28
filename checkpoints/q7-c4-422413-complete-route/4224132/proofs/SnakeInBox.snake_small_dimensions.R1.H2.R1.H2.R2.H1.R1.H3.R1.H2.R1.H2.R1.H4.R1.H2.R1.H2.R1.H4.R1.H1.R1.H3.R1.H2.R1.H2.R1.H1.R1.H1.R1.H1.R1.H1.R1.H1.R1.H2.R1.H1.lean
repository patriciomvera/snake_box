import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076535 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107044965) (lf 155655) (lf 155655)) (lf 4094074931) (lf 13208364209916567371814) (lf 3293529)) (node (lf 117108525703317) (lf 68723570860085) (lf 9298240007367613317292) (lf 10939924496)) (node (lf 1288047087694594062) (lf 15638143177) (lf 8389615723) (lf 827422)) (node (lf 129205167038635) (lf 66526426882073) (lf 3359007) (lf 12482797626))) (node (node (node (lf 1543626759) (lf 138554169589866) (lf 1543626759) (lf 1543626759)) (lf 101717107859607) (lf 108807751488355205353373736) (lf 3342691)) (node (lf 83573018345606) (lf 139101174472861) (lf 16175145137) (lf 10200793112)) (node (lf 4362346513) (lf 1679505) (lf 114852675792889672658419772) (lf 1597603)) (node (lf 12684992683) (lf 12765696388745191374874) (lf 3309867) (lf 12885729344))) (node (node (lf 5033385995) (lf 94300641436780481642561560) (lf 61030076604459) (lf 3359091)) (node (lf 50029859676187) (lf 106115489988768) (lf 133605831098546) (lf 133051108442136)) (node (lf 434221) (lf 102158438020455122562727954) (lf 8658067569) (lf 16644333688)) (node (lf 62126769446957) (lf 139103053652125) (lf 3440955) (lf 15436636262))) (node (node (lf 5570224147) (lf 11585104750433446281258) (lf 68727060930605) (lf 3219847)) (node (lf 1286173) (lf 1876169) (lf 1135043461982748884) (lf 126454307012636)) (node (lf 1035927981061849222) (lf 14564368533) (lf 3326211) (lf 16644423800)) (node (lf 32439284441139) (lf 827491) (lf 3342661) (lf 16107044950)))) (node (node (node (node (lf 1204359) (lf 16643981413) (lf 1204359) (lf 1204359)) (lf 4094074901) (lf 15571149026) (lf 3539291)) (node (lf 30238650343447) (lf 68723839311925) (lf 1648379043718709350) (lf 105562780467216)) (node (lf 35736342749213) (lf 58829979607051) (lf 8255332443) (lf 16107044894)) (node (lf 129205167022219) (lf 5973286937) (lf 3522847) (lf 12483076154))) (node (node (node (lf 4764917767) (lf 136355683172466) (lf 4764917767) (lf 4764917767)) (lf 101167352037526) (lf 136905372803273) (lf 3342697)) (node (lf 1253401) (lf 1135012671898615964) (lf 64329148424243) (lf 100065759117336)) (node (lf 106113677861009) (lf 16174915729) (lf 139104664395965) (lf 1335386)) (node (lf 11879686285) (lf 6241869909) (lf 3309875) (lf 131954281152576))) (node (node (lf 95118293082253) (lf 136902151184537) (lf 109412288176132714901618730) (lf 3539315)) (node (lf 32437673615371) (lf 680003) (lf 68727329415221) (lf 10469269532)) (node (lf 15302230178) (lf 7852433491) (lf 1056889) (lf 12483674170)) (node (lf 106114751783085) (lf 1585337443753328672) (lf 3350935) (lf 16107724912))) (node (node (lf 10403094675) (lf 103916399648939) (lf 139104396091627) (lf 3506557)) (node (lf 85837127663781805736280076) (lf 1026937276964864194) (lf 13872528070710125199448) (lf 136349911810076)) (node (lf 3288670217) (lf 48934106587159) (lf 3514795) (lf 12214362166)) (node (lf 92484965266054652776169490) (lf 1876195) (lf 3342663) (lf 827482)))) (node (node (node (node (lf 1335435) (lf 128658296356966) (lf 1335435) (lf 1335435)) (lf 31339772796951) (lf 1908841) (lf 3440993)) (node (lf 30238650327059) (lf 106115557187757) (lf 62129856913457) (lf 9664413712)) (node (lf 35736342749201) (lf 7315497035) (lf 8255135803) (lf 1425443)) (node (lf 3288703019) (lf 136903761928345) (lf 3260709) (lf 131953878499386))) (node (node (lf 84122371432583) (lf 35737953558569) (lf 1925227) (lf 3309933)) (node (lf 101715631349911) (lf 11806492703664571351088) (lf 13651140116928103333938) (lf 13087473688)) (node (lf 352291) (lf 63227757764691) (lf 139104597278908) (lf 15436374118)) (node (lf 8707709976289488486540) (lf 68725718605909) (lf 3424567) (lf 704579))) (node (node (lf 1215980696489771014) (lf 136352328261784) (lf 129758144512170) (lf 3252619)) (node (lf 50031738707979) (lf 630857) (lf 112434676557187076642734132) (lf 102265050841116)) (node (lf 10846928731713944436742) (lf 6241820693) (lf 1056833) (lf 1425494)) (node (lf 132504104607919) (lf 63229100089443) (lf 3473729) (lf 16644595832))) (node (node (lf 12013723795) (lf 103366643826842) (lf 139104127639725) (lf 3408255)) (node (lf 6936696433977169445004) (lf 1646665) (lf 136905641238745) (lf 1425438)) (node (lf 58827831877675) (lf 1540279456911376406) (lf 3178773) (lf 15369420854)) (node (lf 133603213631667) (lf 1892455) (lf 3277139) (lf 16107044954)))) (node (node (node (node (lf 873787397950750854) (lf 138553901154406) (lf 873787397950750854) (lf 873787397950750854)) (lf 1396146674501730326) (lf 66527500755017) (lf 3539297)) (node (lf 47832447049751) (lf 139100906021037) (lf 13577380161132323209264) (lf 133050571571216)) (node (lf 2214830097) (lf 1941709) (lf 68727732019293) (lf 12482723875)) (node (lf 7315267629) (lf 51133398212635) (lf 3211559) (lf 12885450816))) (node (node (lf 1812062219) (lf 35737953542169) (lf 59930565173323) (lf 3375473)) (node (lf 7969822190145161576584) (lf 106115557171377) (lf 133605898215603) (lf 15369175064)) (node (lf 1400995) (lf 63227757748243) (lf 1056879) (lf 16107462768)) (node (lf 11812593834) (lf 6241755165) (lf 3211577) (lf 827459))) (node (node (lf 1812111379) (lf 67624059232307) (lf 68727060930667) (lf 3449251)) (node (lf 85772310036618) (lf 1679555) (lf 139104933028053) (lf 10469687324)) (node (lf 127005338427527) (lf 16443416787) (lf 3227907) (lf 15436464230)) (node (lf 132504104607889) (lf 8634112179769926238370) (lf 3178821) (lf 827478))) (node (node (lf 14161436819) (lf 35738222026805) (lf 132507057627309) (lf 3539327)) (node (lf 8117414157133615890572) (lf 7047028745) (lf 136905574121656) (lf 548894)) (node (lf 102816082665643) (lf 5973401673) (lf 3522841) (lf 133053121708086)) (node (lf 1089973376620322978) (lf 57731273252903) (lf 3424599) (lf 15435874405))))) (node (node (node (node (node (lf 548875) (lf 16108003440) (lf 548875) (lf 548875)) (lf 7852171315) (lf 13208364209916567142438) (lf 3359067)) (node (lf 116558702747794) (lf 68723570860077) (lf 7584211051) (lf 11678122000)) (node (lf 1288047087694561294) (lf 14564270217) (lf 8389615707) (lf 1875998)) (node (lf 102816082649227) (lf 8120901717) (lf 3408159) (lf 13087752250))) (node (node (node (lf 2617368583) (lf 133057014022256) (lf 2617368583) (lf 2617368583)) (lf 100617327796375) (lf 136905372803303) (lf 3424615)) (node (lf 100065759912082) (lf 139100905906333) (lf 132506990739632) (lf 10200834072)) (node (lf 88521223381137) (lf 1974473) (lf 114852675792889672658288700) (lf 704547)) (node (lf 11611234445) (lf 12765696388745191309338) (lf 3326251) (lf 15369502784))) (node (node (lf 5033517067) (lf 106115288719513) (lf 109412288176133265261609034) (lf 3391859)) (node (lf 50031738724379) (lf 106115221553312) (lf 2007157) (lf 136349643374616)) (node (lf 10773348927599370633250) (lf 116562394103954) (lf 1056893) (lf 16912449571)) (node (lf 35737416572945) (lf 121510263619740) (lf 3506491) (lf 15704342595))) (node (node (lf 3422773267) (lf 11585104750433446281242) (lf 68726792233005) (lf 3375485)) (node (lf 33537051025429) (lf 1745101) (lf 2039929) (lf 128653330300956)) (node (lf 3288670247) (lf 16443482325) (lf 3350935) (lf 16912859260)) (node (lf 63225610018867) (lf 860261) (lf 3162439) (lf 16241279062)))) (node (node (node (node (lf 1335431) (lf 16644874360) (lf 1335431) (lf 1335431)) (lf 7852236853) (lf 127558852821158) (lf 3318163)) (node (lf 47830836387863) (lf 35738221912093) (lf 1974385) (lf 9664225296)) (node (lf 2214846493) (lf 12175328511995280900106) (lf 8255332411) (lf 16241279006)) (node (lf 8633859947400709554314) (lf 8120901657) (lf 3178789) (lf 15369453626))) (node (node (node (lf 4765048839) (lf 138554706460786) (lf 4765048839) (lf 4765048839)) (lf 100617260679318) (lf 1080992019110461640) (lf 3391851)) (node (lf 48932092846103) (lf 1581121) (lf 13651140117479000129618) (lf 102264782405656)) (node (lf 88521156264080) (lf 16174882961) (lf 139104127525053) (lf 1876003)) (node (lf 15906250925) (lf 6241869901) (lf 3326259) (lf 133053792796736))) (node (node (lf 918828891648401546) (lf 105565532897432) (lf 130307900334251) (lf 3277173)) (node (lf 50029859659787) (lf 811075) (lf 68727597867061) (lf 10940022812)) (node (lf 1368103) (lf 6241853525) (lf 8658034753) (lf 12886327360)) (node (lf 97318524526737) (lf 193522637176864) (lf 3375425) (lf 16241279043))) (node (node (lf 12013707411) (lf 102816351084699) (lf 132507057873101) (lf 3539325)) (node (lf 121506840682651) (lf 56630687899719) (lf 13872528070710125199416) (lf 138548935098396)) (node (lf 7046832169) (lf 48934106488855) (lf 3547567) (lf 13087719478)) (node (lf 92487031301390908245950482) (lf 1908965) (lf 3162443) (lf 1876058)))) (node (node (node (node (lf 1597579) (lf 131956831289446) (lf 1597579) (lf 1597579)) (lf 30239992635415) (lf 66528037642343) (lf 3473761)) (node (lf 47830836371475) (lf 106115557187741) (lf 13577380161132323242088) (lf 15369109520)) (node (lf 2214846481) (lf 7315628109) (lf 2072701) (lf 1425571)) (node (lf 4094009387) (lf 119311240331416) (lf 3309861) (lf 133053390143546))) (node (node (lf 109960827576454) (lf 35737953558553) (lf 61030211084387) (lf 3162479)) (node (lf 6789122479188201341064) (lf 11806492703664571351072) (lf 134706483716307) (lf 10201251864)) (node (lf 417827) (lf 63228026200147) (lf 139104060407996) (lf 15704342563)) (node (lf 97318524510375) (lf 68725718605853) (lf 3473719) (lf 1597526))) (node (node (lf 11879456909) (lf 1531963) (lf 15839617194) (lf 3375481)) (node (lf 85232590957988797898440714) (lf 696393) (lf 139104933028083) (lf 105563585773596)) (node (lf 10847144904496058220550) (lf 7852433429) (lf 3162371) (lf 1425498)) (node (lf 132503030849681) (lf 106993846205060452603936802) (lf 3506497) (lf 16912449603))) (node (node (lf 14161207443) (lf 103366643761306) (lf 130307900154029) (lf 3441023)) (node (lf 8117288054694580748428) (lf 5973286983) (lf 136905641238713) (lf 12214255646)) (node (lf 58827831861259) (lf 1540278906820018198) (lf 3277077) (lf 126456051843126)) (node (lf 133602945163411) (lf 61029942616163) (lf 3342675) (lf 16241279066)))) (node (node (node (node (lf 1006706695) (lf 131957099724906) (lf 1006706695) (lf 1006706695)) (lf 1396146124410372118) (lf 66527500754985) (lf 3162467)) (node (lf 47832446984199) (lf 139100906021021) (lf 13577380161132188991536) (lf 136349106503696)) (node (lf 4362346525) (lf 15906611405) (lf 68727731888189) (lf 12483584058)) (node (lf 7315365933) (lf 67626206978075) (lf 3309863) (lf 13087801408))) (node (node (lf 2885804043) (lf 66524816023605) (lf 59930564976683) (lf 3457393)) (node (lf 7969822190145161560200) (lf 106115557105825) (lf 134156727894226) (lf 126454038577176)) (node (lf 1466531) (lf 63228026183699) (lf 1007727) (lf 16241279011)) (node (lf 11812593830) (lf 8389369885) (lf 3277113) (lf 1876035))) (node (node (lf 3422724115) (lf 67624059232283) (lf 62129722712109) (lf 3506553)) (node (lf 102265051635858) (lf 1745091) (lf 1135043461982863588) (lf 10469720092)) (node (lf 127005875298439) (lf 14295916693) (lf 3260675) (lf 15704899690)) (node (lf 864788446912544912) (lf 8929260084949279064226) (lf 3227973) (lf 1876054))) (node (node (lf 10182981059645284720658) (lf 35738222026797) (lf 139104127393965) (lf 83572547584016)) (node (lf 18144022454295) (lf 1777865) (lf 136905573990584) (lf 1597470)) (node (lf 96218878664843) (lf 8120901719) (lf 3244315) (lf 136351656640566)) (node (lf 1089971177395601554) (lf 61029808365639) (lf 3473751) (lf 15436914790))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279077) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094107701) (lf 13208364209366475784230) (lf 3391835)) (node (lf 1237015) (lf 68723570860061) (lf 7584211047) (lf 100065222246416)) (node (lf 1318945) (lf 15638012041) (lf 8389615675) (lf 15435874334)) (node (lf 129205167055019) (lf 5973385241) (lf 3440927) (lf 12482953274))) (node (node (node (lf 4764852231) (lf 136355548954736) (lf 4764852231) (lf 4764852231)) (lf 101167352135846) (lf 132506789404873) (lf 3457383)) (node (lf 100065759912070) (lf 864795044787617948) (lf 1990771) (lf 10939990040)) (node (lf 106113677893785) (lf 1646737) (lf 114852675792889672121417788) (lf 1335382)) (node (lf 15906218155) (lf 12765696388194831515674) (lf 3162419) (lf 126456722931776))) (node (node (lf 11476885643) (lf 136902151184567) (lf 109412288176133265261609002) (lf 3424627)) (node (lf 32437673615379) (lf 581699) (lf 68727597867123) (lf 138548666662936)) (node (lf 1417379) (lf 133055068520594) (lf 8658067521) (lf 16912769148)) (node (lf 62126769446953) (lf 6241853473) (lf 3522875) (lf 15705071722))) (node (node (lf 5570256915) (lf 11585104750433446215706) (lf 110016382146554406048989228) (lf 3391869)) (node (lf 51131384569883) (lf 1876173) (lf 66528305946681) (lf 131951865233436)) (node (lf 3825541159) (lf 14832803989) (lf 3449251) (lf 102266795671606)) (node (lf 63225878470707) (lf 893029) (lf 3211591) (lf 16643981398)))) (node (node (node (node (lf 1597575) (lf 16912449637) (lf 1597575) (lf 1597575)) (lf 1499191) (lf 15571148966) (lf 3375457)) (node (lf 30238247673863) (lf 68723839311901) (lf 62129856946281) (lf 13087408144)) (node (lf 35736342749209) (lf 1679437) (lf 8255266907) (lf 16643981342)) (node (lf 8633913990596238000266) (lf 103972048106303450790821912) (lf 3195173) (lf 126456320278586))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 1515577) (lf 1117020816129425608) (lf 3457387)) (node (lf 84628054252200188107210772) (lf 35738222010417) (lf 13651140117479000129586) (lf 105563317338136)) (node (lf 105563922071696) (lf 131955087179920) (lf 139104597410012) (lf 1876131)) (node (lf 15906349229) (lf 8389369947) (lf 3359031) (lf 136352327729216))) (node (node (lf 17043571204107) (lf 136352328261814) (lf 15839617250) (lf 3309941)) (node (lf 50031738740763) (lf 1728707) (lf 112434528969722038816768052) (lf 11678220316)) (node (lf 56628540153895) (lf 7852466261) (lf 1056881) (lf 1425475)) (node (lf 132503030849709) (lf 193522637144096) (lf 3408193) (lf 16241942642))) (node (node (lf 14161191059) (lf 846779546229620890) (lf 132507057873069) (lf 3359103)) (node (lf 121506572230805) (lf 56630687883271) (lf 13872528070710125068344) (lf 286750)) (node (lf 7046897705) (lf 1540279456911474758) (lf 3383707) (lf 12214517814)) (node (lf 92487031319405306755432466) (lf 1941733) (lf 3342667) (lf 15435874394)))) (node (node (node (node (lf 1335443) (lf 133056342933606) (lf 1335443) (lf 1335443)) (lf 1396146674501828646) (lf 62129454243913) (lf 3490145)) (node (lf 30238650327047) (lf 139101174472891) (lf 111225898279995991999184944) (lf 128652524994576)) (node (lf 4362346527) (lf 7315496973) (lf 68727732084829) (lf 12214255651)) (node (lf 3020251149) (lf 67626206978131) (lf 3326245) (lf 136351925076026))) (node (node (lf 109961364447366) (lf 66524816023607) (lf 61030211084363) (lf 3211631)) (node (lf 7969714099905612644488) (lf 11806492703664571285536) (lf 134706483716275) (lf 10201284632)) (node (lf 811043) (lf 63228026216531) (lf 1139544861982818492) (lf 15704809578)) (node (lf 96768768688294) (lf 8389369941) (lf 3506487) (lf 737347))) (node (node (lf 11879587985) (lf 33539064487979) (lf 15772434602) (lf 3408249)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 136905641320661) (lf 10469531676)) (node (lf 100617059360903) (lf 14564368595) (lf 3187075) (lf 1425509)) (node (lf 106114751766673) (lf 106994141370980030466244642) (lf 3522881) (lf 16913031292))) (node (node (lf 12013756563) (lf 102816283967642) (lf 139104396091597) (lf 3473791)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 136905641107641) (lf 12482723870)) (node (lf 10994520700901422022666) (lf 1777753) (lf 3293461) (lf 128655075131446)) (node (lf 133603213598867) (lf 57731273482311) (lf 3359063) (lf 16643981402)))) (node (node (node (node (lf 2617319431) (lf 133056611369066) (lf 2617319431) (lf 2617319431)) (lf 101717107957927) (lf 66528037642313) (lf 3195235)) (node (lf 100615582834835) (lf 106115557073053) (lf 16175177961) (lf 138548129792016)) (node (lf 2214797329) (lf 15906480269) (lf 68727329235005) (lf 12885426211)) (node (lf 7315234829) (lf 67626072694811) (lf 3162411) (lf 12885606464))) (node (node (lf 5033287691) (lf 66524816023593) (lf 61030076801099) (lf 3482023)) (node (lf 1269787) (lf 106115490054320) (lf 134156727894194) (lf 128653061865496)) (node (lf 1859747) (lf 102157552558725185994768402) (lf 210015311839342) (lf 16241680498)) (node (lf 11745444006) (lf 68725718556701) (lf 3359035) (lf 1876163))) (node (node (lf 1812127763) (lf 67623924949019) (lf 68726792478797) (lf 3539321)) (node (lf 102265051635850) (lf 1679561) (lf 1117027414004498644) (lf 10469810204)) (node (lf 819750800901554310) (lf 14832836821) (lf 3285391) (lf 16107552880)) (node (lf 1080969475564863632) (lf 8929278099347788546210) (lf 3260741) (lf 15435874390))) (node (node (lf 10182981059645553156114) (lf 35738222026781) (lf 8855504637150434525356) (lf 85771570872336)) (node (lf 17044242358287) (lf 1908937) (lf 136904768684216) (lf 704542)) (node (lf 129204361732267) (lf 5973401625) (lf 3326235) (lf 138550679928886)) (node (lf 1089973376418857106) (lf 61029808136231) (lf 3490135) (lf 15704342629))))) (node (node (node (node (node (lf 1138823) (lf 16242221170) (lf 1138823) (lf 1138823)) (lf 7852204085) (lf 128108608643239) (lf 3490139)) (node (lf 17044108140563) (lf 35738221977629) (lf 7449960551) (lf 102264245534736)) (node (lf 18144022470681) (lf 58829979623499) (lf 8255332459) (lf 15704342558)) (node (lf 129204361715851) (lf 8120901705) (lf 3490079) (lf 12482986042))) (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 101167352135830) (lf 136904835915977) (lf 3309929)) (node (lf 100065692762246) (lf 1135011022429847708) (lf 67627817787443) (lf 11678187544)) (node (lf 106113677893777) (lf 1974417) (lf 139104664527069) (lf 737315)) (node (lf 12685025453) (lf 1810525) (lf 3277107) (lf 128655746220096))) (node (node (lf 93468824273035) (lf 136901614297241) (lf 109412288176133265261412394) (lf 3506547)) (node (lf 50029859659795) (lf 614467) (lf 68727329415253) (lf 10469228572)) (node (lf 1876141) (lf 6241820755) (lf 8658034801) (lf 12215238710)) (node (lf 62126769446929) (lf 193522637176920) (lf 3277117) (lf 16107044931))) (node (node (lf 5570453523) (lf 11585104749883086422042) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 85835946946058649289785356) (lf 1876181) (lf 66527500640313) (lf 133051376877596)) (node (lf 3825606697) (lf 16443416725) (lf 3482023) (lf 105565330604086)) (node (lf 63225610002451) (lf 958565) (lf 3293511) (lf 16912449622)))) (node (node (node (node (lf 1204363) (lf 16913309820) (lf 1204363) (lf 1204363)) (lf 31339772796967) (lf 15503999142) (lf 3408225)) (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 62129856946225) (lf 9664380944)) (node (lf 2214846489) (lf 6241755211) (lf 8255266875) (lf 16912449566)) (node (lf 1417261) (lf 136903762026649) (lf 3227941) (lf 128655343566906))) (node (node (lf 91269532549255) (lf 35737953558581) (lf 1117024664621449416) (lf 3244397)) (node (lf 84628054252200188107210760) (lf 35738222010401) (lf 13651140117478999998514) (lf 10201096216)) (node (lf 319523) (lf 1728595) (lf 139104597409980) (lf 15435874339)) (node (lf 15906218125) (lf 6241869853) (lf 3408183) (lf 138551351017536))) (node (node (lf 17043571204103) (lf 136351858475160) (lf 129758144512170) (lf 3342709)) (node (lf 50031738707987) (lf 1859779) (lf 112434676543674628493180980) (lf 100066027552796)) (node (lf 56628540137479) (lf 7852499029) (lf 8657969217) (lf 1597614)) (node (lf 106114751783057) (lf 1859683) (lf 3440961) (lf 16643981379))) (node (node (lf 10403111059) (lf 103366643826858) (lf 139104127639757) (lf 3383707)) (node (lf 121506572230797) (lf 12027736542807803314182) (lf 13872528070709319761976) (lf 1335326)) (node (lf 1400875) (lf 1540279456911474710) (lf 3244303) (lf 12214550582)) (node (lf 102816619585683) (lf 2007269) (lf 3162451) (lf 15704342618)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 1396146674501828630) (lf 62129454243881) (lf 3514795)) (node (lf 47830836371463) (lf 103916399599773) (lf 13577380161132323242032) (lf 131951059927056)) (node (lf 2214830105) (lf 1810637) (lf 68727732084797) (lf 12215148598)) (node (lf 4094042157) (lf 51133398278171) (lf 3162407) (lf 138550948364346))) (node (node (lf 1138699) (lf 66524279136281) (lf 61030211084331) (lf 3285391)) (node (lf 7969822190145161576596) (lf 11806492703664302850080) (lf 134706483585203) (lf 10201374744)) (node (lf 1368227) (lf 50033618214931) (lf 1056891) (lf 16107044899)) (node (lf 96768768688294) (lf 8389369933) (lf 3522871) (lf 1597530))) (node (node (lf 792721505079361672) (lf 33539064487963) (lf 1941613) (lf 3424633)) (node (lf 102814874558603) (lf 1646787) (lf 139104664576213) (lf 13087506460)) (node (lf 127005875364007) (lf 14832804051) (lf 3195139) (lf 1876142)) (node (lf 132504104607917) (lf 133606435250403) (lf 3547567) (lf 737366))) (node (node (lf 14161240211) (lf 1548349) (lf 139104396091565) (lf 3506559)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 136905574121688) (lf 12885426206)) (node (lf 10994736873683535806474) (lf 5973401685) (lf 3490073) (lf 131953610063926)) (node (lf 837769598262853778) (lf 61029942616135) (lf 3408215) (lf 16912449626)))) (node (node (node (node (lf 4764803079) (lf 136355146301546) (lf 4764803079) (lf 4764803079)) (lf 101717107957911) (lf 108807751456828358694338600) (lf 3309923)) (node (lf 100615582834823) (lf 139101174472877) (lf 16175177905) (lf 85772107743256)) (node (lf 4362346521) (lf 1974477) (lf 114852675792889672658419804) (lf 12886237248)) (node (lf 11879686315) (lf 12765696388745191374922) (lf 3244331) (lf 12885639232))) (node (node (lf 2885902347) (lf 66524816023577) (lf 61030076801067) (lf 3506545)) (node (lf 32437673631771) (lf 106115490054304) (lf 134156727763122) (lf 131951596797976)) (node (lf 368681) (lf 102158438002440724053245970) (lf 8658067577) (lf 16643981347)) (node (lf 1450033) (lf 139103053717661) (lf 3391803) (lf 15435874371))) (node (node (lf 3422740499) (lf 11584825526706189451290) (lf 68726792478765) (lf 3187075)) (node (lf 102264984453258) (lf 1745097) (lf 1135041812513980628) (lf 15369207836)) (node (lf 1035923583015338118) (lf 16443449557) (lf 3293443) (lf 16241770610)) (node (lf 1466419) (lf 1876069) (lf 3293509) (lf 15704342614))) (node (node (lf 86321931657363) (lf 68723839311931) (lf 9298226494919463764140) (lf 9663922192)) (node (lf 1288047087694594070) (lf 1646729) (lf 8389615731) (lf 737310)) (node (lf 102815948431499) (lf 66526426882121) (lf 3391773) (lf 105565599039546)) (node (lf 3825639475) (lf 13208364209916567371846) (lf 3539287) (lf 15705350250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d72417c2fb05d1 0x1602418c759090a 0x20d62e588338cde 0x19bc2e5483781fe) (w 0x20941c586be9073 0x20f606680fe9077 0x1fd43868795022a 0x17562b585d4907f)) (q (w 0x161c15b85690ba5 0x210e05e82709083 0x173c422c6590cad 0x2126259844c908f) (w 0x1842425c3d70811 0x213e32b884d8cb2 0x214e2768851879a 0x13a242ac1150799))) (q (q (w 0x20cc30648578826 0x15b4336853c90b3 0x2176337865290b7 0x19b242fc66f0c19) (w 0x218e30688618cde 0x219e1e688658a7a 0x18342dec66f0b79 0x18962b3862490d3)) (q (w 0x2184329486b880a 0x217642e85ac90c3 0x89a436c2cf0899 0x19bc31c486f845a) (w 0xc9417448718cda 0xe7429e43258642 0x21d62b5858890e7 0x119c2ed86510c5d)))) (q (q (q (w 0x6140de446785aa 0x21de0f882268bb7 0x21e604f81550451 0x21ee3f883af0dc9) (w 0x14f243ec3d70899 0x15ac33c487f8cee 0x20f2440c5890a7a 0x221608a88838132)) (q (w 0x1bd2443c27d0dc9 0x89a444c6f1030a 0x52c115488b810a 0x143c3c3488d880a) (w 0x121c409488f8a1a 0x33408048918906 0xf3427384989127 0x172c3068639056e))) (q (q (w 0x4ec0fa801889cf 0x169632f85a4912b 0x225e0a181eb0b16 0xac244cc2350429) (w 0xa0429042b184fe 0x6e2265c53f0996 0x22760be889b839a 0x14ba44fc2771085)) (q (w 0x172a450c1a1034a 0xacc13088a38b7a 0x22962a1811504fe 0x102a453c4230945) (w 0x134c25f48a982ae 0x22b6234844c9157 0x22be33286670c1d 0x62458c29b04e1))))) (q (q (q (q (w 0x198a459c7b30e4a 0x185c30a456d8ada 0xf2c45bc5d3116b 0x22ee2b285b09173) (w 0xf2a45ec56d0b01 0x199c2e648bf90b2 0x19bc30148c18cca 0x1e5a461c60d0c07)) (q (w 0x170a462c7870a06 0x199c2df48c78ad2 0x181a464c5830b7f 0x1ca400c48c7918e) (w 0x35406b87298f6e 0x180c33148cb8f0e 0x233e45c82b4919b 0x23463a287d50031))) (q (q (w 0x1c7e3cd871f0031 0x1c6e3c1871b0031 0xafc16181a7054d 0xb542b185e091a7) (w 0x19cc29e48d58b2a 0x235e0d582c08ce7 0x6da46cc29f0a66 0x3c06d48db82ae)) (q (w 0x1cb400c40db81ba 0x1cb633785ac81bb 0x172a46ec84709d9 0x77c13148df8e5a) (w 0x238e2b485b491c3 0x14b2472c5870432 0x17e2473c3ed07de 0x23ae2c288e98cb2)))) (q (q (q (w 0x19bc2fa48ed86e2 0x1612478c65311df 0x1bc05348f39176 0x1dac38b801891eb) (w 0x23de0e482c08e2f 0x8d43f248f9853e 0x8aa47dc79d0eda 0xdec38648fd82ae)) (q (w 0x1db41bd877a91ff 0x240e477860c9203 0x161a482c6670cc9 0x19842c649078ad2) (w 0xf2a2dcc1430b72 0x148a2b4c5690c2a 0x15742d3490989fe 0x5222aec59103da))) (q (q (w 0xb52392c7db0e4a 0x4ec137490b8bb2 0xfbc297490d8272 0x24340a4890f87da) (w 0x203c3a28148921b 0x50c2b185948e8b 0x16560c181bc8ac7 0x5e4137821d0379)) (q (w 0x244e2fa83709223 0x9ba48ac4d309f5 0x245e14882bd033e 0xfa448cc3ef0979) (w 0x9c4022826e9237 0x247e45b82b4923b 0xaf2490c18508a5 0x16fc2d7492383a2)))))) (q (q (q (q (q (w 0x249e26984bc924b 0x1812494c3d7089d 0x24b62fb892b8cce 0x1f72497c4d309ed) (w 0x522498c7e10846 0x75c1604933834e 0x14443f74935853e 0x1f22447c88f0f1e)) (q (w 0x1c1a49bc7c1090a 0x6f249cc7090906 0xcd43f6493b82ae 0x19b249fc815127b) (w 0x20e629e82b51072 0x624a0c4ff051a 0x250e37d86f50b2a 0x2516366828d0ec5))) (q (q (w 0x62420c8410205 0x1c1a4a3c7130e9e 0xfbc25d494987a2 0x4dc0af494b87d2) (w 0x128c17e842c82bf 0x121c242881a929b 0x254630b8676929f 0x20924a9c8810205)) (q (w 0x13e24aac54d0a92 0x89a4abc3eb07de 0x18ea4acc09d03de 0x120c3ad495b8ace) (w 0xdec3b0495d8eba 0x6b4229495f8ea2 0xc6424049618342 0xb8c196496387da)))) (q (q (q (w 0x1964322496585be 0x259e33786408c8b 0x16ba4b4c8c10565 0x9ba4b5c6430cce) (w 0x15b4320496d83be 0x190632984ee8adb 0xc7c23fc3ed08fd 0x5e40dc496f8946)) (q (w 0x25ce2e582b292e3 0x25d615988a304c5 0x162c4bbc65f0aa5 0x13b24bcc143000a) (w 0x1314386497b8716 0x25fe13b827092fb 0x20a321c6670c85 0xc0c019498186c2))) (q (q (w 0x25f64be870e9307 0x154e2aa85530009 0x155613089250435 0x261610c885d09dd) (w 0x1b0a4c3c19f0319 0x9924c4c233046a 0x8d43a548a39146 0x8cc3b2498b8e8e)) (q (w 0x263e19182e8931b 0x13b22b5c56b0b89 0x8dc4bd45c5846e 0x4f41f483da92f7) (w 0x26462de866287b7 0x13ba4c9c04508a9 0x11a42274995909e 0x159e2b385d0932f))))) (q (q (q (q (w 0x6f24ccc4c30a59 0x6e24cdc14b02de 0x159c31d499d830a 0x130c13b85308acf) (w 0x249649282148c77 0x1bda4cfc4690a59 0x79425849a1846a 0xacc46f82169347)) (q (w 0x18b631e862c934b 0x6e231ec1ab0371 0x26a60d089a7834e 0x18aa4d5c1e504c5) (w 0x115c299462b8cce 0x26be2b58260935b 0x15962b285b10429 0x17ba2d8c3630a65))) (q (q (w 0x13b22f7c5d90cbe 0x197c2f549b18986 0x26ce0df81ba8bd7 0x8624dac2950a61) (w 0x116429249b78296 0x26ee11b87ac9373 0x188a4dec459092d 0xd7417446238cb2)) (q (w 0x270602281b8937f 0xba24e1c1a70549 0x137c27b49c586ae 0x27261c084ec938f) (w 0x13da4e5c41109f9 0x57c11549cd8856 0x1ac43528018939f 0x144bb85d88d4b)))) (q (q (q (w 0x14a427045d985aa 0x25de1e784bc8a53 0x9d24e8c1f10455 0x23540a149d383e2) (w 0x27561af852c91ab 0x1eba1ecc3e907b1 0xf224ebc5430aa2 0x185c31f491f923e)) (q (w 0x27661b184ba8c7f 0xada4d2c5371349 0x14c43b148df91be 0x15762ae814293b7) (w 0xdba4eec203094e 0xf224efc0ff11d6 0x278e07f89e190b2 0x13024f2c08b01fd))) (q (q (w 0x199c2c149e783e2 0x27ae0ab840e93d3 0x218629e886109d9 0x21941e449ed898a) (w 0x27be495867090cb 0x150c1d6853d073e 0x27ce1eb84ba93e3 0x14b2464c8c904c9)) (q (w 0x23cc08149f5835a 0x6b40a449f7842e 0xa3415949f98a5a 0x237415949fb8a8a) (w 0x240c1e648dd8a96 0x49415f49fd86e2 0x18164f4860493ff 0x56400c817b0291))))))) (q (q (q (q (q (q (w 0x128c23c82e893d3 0x21641e6447985f6 0x280e05f80fe9403 0x104c1c5885109dd) (w 0x22c1be88ec90a3 0xeb41d14a0593ca 0x230c1e44a078a06 0x17242f64a098742)) (q (w 0x282e002830b0ac2 0x1852506c1f10e91 0x7c425e463f8c7e 0x105620a8492941f) (w 0x13540a4846d085d 0x284e1eb84549423 0xafc50ac9610291 0x238e47185fc942f))) (q (q (w 0x235e0a4896111ad 0x85a50cc2710e91 0x286e07f88f391e6 0x52250ec4690ec5) (w 0x1d7250fc9cd08da 0x21341e44a21943a 0xff443945f98bf2 0x17d410d80ff06de)) (q (w 0x19bc33b85b50b12 0x186430686170bae 0x1d2a2c4c0990c2a 0x17d6082811511ae) (w 0x21362a685431441 0x3fa439ca0101fd 0x1d8a46bc09911da 0x90c50b48ed8a06)))) (q (q (q (w 0x43c08a86a70e96 0x42c3664a17820a 0x14f44a885fc9443 0x2874418495186e2) (w 0x19dc1e4853d075a 0x161c33786170c1a 0x1606288883d0b02 0x1bc404c895f0bea)) (q (w 0x1d443ab87130ea6 0x19de338853c8b0f 0x160637885810e91 0x1d8c50ec29b0d99) (w 0x244a511c3ad075e 0x162630685890cde 0x244e1d68a2313b5 0x7c43a385890792))) (q (q (w 0x1bc4045810f0b02 0x1a9c3ac81df0ea6 0x287c1ba838f06ba 0x1c4c26a84bf0ea2) (w 0x285413745818eae 0x1c4c4f381f10896 0x21405b49db8eae 0x41408783710d4e)) (q (w 0x14f41e4822d07ee 0x183c2fb84e909da 0x199433386550ce2 0xd9c3b183ad0a3e) (w 0x1956261835f09ae 0x1d8c50fc3ad10c9 0x52423684711062 0x1d2428887570e26))))) (q (q (q (q (w 0x1d5c38989db142e 0x19524edc6f10ea6 0x244a32ac4d711da 0x16241e448ed874e) (w 0x23b42fa85898132 0x1d2432a84bf03be 0x257c4ed87470b0e 0x1c4c3a887530de2)) (q (w 0x1d843ac84570eae 0x199433386708b0f 0x147c32ac53d0beb 0x17862f082d48ccb) (w 0x27fa338ca210791 0x16042c348ed8542 0x12ec50884088b03 0x21342c0458787ae))) (q (q (w 0x16063ab87130b0e 0x16b22c3c503143d 0x16b610b83c910be 0x1492426c089021e) (w 0x4542d6485f9182 0x16b63a3874b1316 0x1622489c49d09ed 0x144429e498b8226)) (q (w 0x12040d2845493b7 0x17f630b85fc9423 0x285e29e85f50a49 0x19e24a8c09912a1) (w 0x14f41338a1f8ad6 0x18642ea89fa9443 0x16de2eb85b6944b 0x289e29e82170cf2)))) (q (q (q (w 0x1482514c11f10c9 0xba22fac53d0bea 0x1d3c2c08a2b8632 0x7c43a345818eae) (w 0x28be04c80fe945b 0x1b32438c8710a79 0x3ce082810b01e6 0xdd44af84c31399)) (q (w 0x3cc33188650a3e 0x1b429e866d0cde 0x1bc41d6850300ee 0x1d3c3ab87530686) (w 0x1534418858108ae 0xc7418d82e30eba 0x1d2a036c46f0ec6 0x3ce08281150582))) (q (q (w 0x12040d581ad10ca 0x1d5c28983ad0a06 0x28c6378875d0a9a 0x133c2ef860b0c99) (w 0x11c40a44a3385aa 0x27344af8a310ec6 0xba41aa83590ea6 0x1d3c3ab871300da)) (q (w 0xffa036c8310b02 0x1c4c0a44a318826 0x28de2368a358eae 0xb8c508406d80da) (w 0x27e42984a118686 0x11bc26982e906ae 0x16041ac8a2a88df 0x28424fcc7570e9e)))))) (q (q (q (q (q (w 0xf5c4fc84bd00f2 0x1d3c2c0846f00da 0x1022237c7130eae 0xf5c3ab846f085e) (w 0x108c27b406d80da 0x1b651b806c88df 0x99a2c0c4d30a59 0xb0a4fcc749019a)) (q (w 0x1d2c12489ff1266 0x42c08a86a70d9a 0x18341e58105021e 0x140c29e866d0cde) (w 0x20c43ab8713075a 0x24ce3ae854d0de2 0x1d4a508c0cd0745 0xc5c2c049339266))) (q (q (w 0xba403689330ec6 0xb52499c7570e9e 0x140c29e45df8bbe 0x28de27084ba9457) (w 0xf1c42b83a71331 0x26662a3860d0ca6 0x13a2233c19908cd 0xc843414a39909e)) (q (w 0x140c2a388650226 0x28ee3b086f1075a 0x2666336866f1331 0x28f625f82690a5d) (w 0x28fe1d383c10ce1 0x14cc14d8a230ce1 0x195c32c8611147e 0x19c651e84c309d2)))) (q (q (q (w 0x266433889db0e91 0x104c2a386f108a6 0x1d644af8a3b0ec6 0x24cc3b088310eba) (w 0x1b43ab874f05d2 0x1d3c174831f0ea6 0x91c43b46718eae 0x30450e87489267)) (q (w 0x17bc16a4999819a 0x1d2c0ec86828bdf 0x181a0ecc1150226 0x285429746078c2e) (w 0x285650f853c93b7 0x99a50ec83d0e91 0x1d2406683cb10d2 0x25840cf818101e6))) (q (q (w 0x1bc40a4845302de 0x1b43ab8713075a 0x19c426a84bf03be 0x276c3b14a1f8a06) (w 0x1b43ab8713143e 0x1d2a4edc67109aa 0x14bc0a48551053e 0x1d5c38985430ec6)) (q (w 0x26410b4a1f89aa 0x287c4ed87529447 0x16224edc67100da 0x21a41314a1f822a) (w 0x45406683c910d3 0x1d1c0f8874904fe 0xeb428181df143e 0x289651283c8943f))))) (q (q (q (q (w 0x52250aca1504c5 0x13bc11682c303aa 0x1d2c33786830ca6 0x287c33681050226) (w 0x1d5c3898a2b0b0e 0x1d1c2888a0c8cdb 0x1b34085858910ca 0x14b40ef83a7077e)) (q (w 0x20c4209866d0ec6 0x16262a487590eba 0x262c3a381f113f1 0x19b60ef8503075a) (w 0x9dc4cc825f0e91 0x19b43b1852f147a 0xf3430a86170b86 0x114c341816f0226))) (q (q (w 0x1bc44af8589064e 0x1d6425f81df0ea6 0x19c44ed87610a92 0xf1a2c4c75100da) (w 0x215c32b86590c22 0x195e1d687590eba 0x1044251819f0291 0x185430b865b09d2)) (q (w 0xeb432b83c708a6 0x135c3b1895f0ea6 0x1d5c38985890986 0x19c44ed87610a92) (w 0x218c1e5458980da 0xaf230ac3ad1456 0x27bc1d0465784ee 0x104425146598a7a)))) (q (q (q (w 0x1b443e85888cdb 0x19be11f88dc8b13 0x19c6113802d0449 0xf621edc2cf07b5) (w 0x4ec0fe43d9827a 0x57609b815c83fb 0x13721a1c2cd0685 0xfbc26f44dd87de)) (q (w 0xf7609e83dc89bf 0x6320fdc13b03f5 0x4e40c5418d8272 0xd1616683448317) (w 0x136a0b0c13702c1 0x4ec0fc44db87de 0x7de09d81f683f3 0x11f2270c3ef09c1))) (q (q (w 0xfac215447d87da 0x10be1f5842e8e27 0x10b2240c3ed0901 0x4e44c3442d87d6) (w 0x14a61b1852890c7 0x215a0bbc13102ed 0xf9c26748578a8e 0x21562a88854899f)) (q (w 0xc2a265c5050995 0xf8c20f430b858e 0x10861f18420883f 0x1332268c3e709a1) (w 0x4cc0f644cd87ce 0x7ae09981ea83db 0x5420f4c13303d1 0xf942324151825e)))))))) (q (q (q (q (q (q (q (w 0xd06164834088cb 0xcfa19ec2c90679 0x4c40ba433f8592 0x4be097815282eb) (w 0xf4a0a9c2c505dd 0x4d41ea42ef826a 0xf562a4897a87a7 0x225a4bdc54d0799)) (q (w 0x140c4f848978266 0x262e1f389dc930f 0x282a4edc13913d1 0x1bbc4a149dd858e) (w 0x247e2a8891e9287 0x21424a0c5451281 0x152c27348518a92 0x157e2af800489cf))) (q (q (w 0x122b0c5610009 0x156400245578aae 0x162ad80048ab3 0x50a2adc58b0285) (w 0x163c0a1458b8b1a 0x163e2c881428b1b 0xb520a1c5930285 0x18d424442d58bba)) (q (w 0x122631984888b23 0x14f22c9c6790a79 0x199c2bf453d8cea 0x15de30b85768aff) (w 0x186a2bcc5d70af1 0x197c2f145d78cbe 0x165e32f85968bbb 0x12222cec65f0b39)))) (q (q (q (w 0x198430e44898cbe 0x155e33085568bc7 0x15622c5c6610b15 0x19442c645598ca2) (w 0x1631b80048b1b 0xb522c7c6370b1d 0x182c2ba42d58c6e 0x179e30585e68aeb)) (q (w 0x157a300c60b0c01 0x182c2ef455f8c16 0x15f62e4857c8bbf 0x16aa2d1c5c90b45) (w 0x17242b045ab8b92 0x4de09b80188ac3 0x6209ec13d0031 0x4ec00c41398272))) (q (q (w 0x5160a280188277 0x622e4c6ef0031 0x1cf400c460b8e62 0x186e39c80188c2f) (w 0x6230ec6cb0031 0x1cd400c46338e82 0x6634080188c6b 0x522005c00b0291)) (q (w 0x540a440118022 0x5263908148802b 0xf4a177c2cb05dd 0xf8417743d38596) (w 0xf4e1f083d285df 0xf6206ec7bd01b9 0xfa41ee4637859e 0x14a61f7852887bb))))) (q (q (q (q (w 0x52209ec2cf0279 0x1bec2e441498f7a 0x182e3e0860a8b93 0x186a30bc7cd0c2d) (w 0x1b5c30e461b8f92 0x18ce3e886328c3b 0x6231ac7c50c69 0x151415840198d1a)) (q (w 0x194614a890c8563 0x229232fc1331315 0x150c2c346618a0a 0x199e0878a048b0f) (w 0x16b230ac5430c29 0x2c09d45ad8a92 0x9f415946758022 0x106420d88d48cf3))) (q (q (w 0x106e42d85ca8833 0x125a340c5d50569 0x157c2d4468d90e2 0x13b4478836e8d97) (w 0x1c862db82168ddf 0x1bc4398c0c1145d 0xd5c4ec47358d9a 0x12f41ac84c08e73)) (q (w 0x1d0626a846e8e7b 0xd0a452c29d0581 0x9dc292490d80f2 0x276620d82b69317) (w 0x27924f4c32f097d 0x77c4bb49ef8182 0x21be0ef886e92ef 0x195a4f8c2950a65)))) (q (q (q (w 0x11643464657845a 0x21fc48380fe8d1b 0x281632a852293f3 0xaca377c08f0ddd) (w 0x18141d0441b8836 0x12ac21c851e9417 0x286a21cc905073e 0xa6c2984a1f83ca)) (q (w 0x11540d284809457 0x23c1b74a3b889a 0x222e0ef888a947b 0x12aa377c2370ddd) (w 0x18ec2764a3f8986 0x1754520c6530566 0x18c2521c5ff11de 0x12aa522c4650bbe))) (q (q (w 0x29261b68a4787f6 0x292e0eb82910581 0x54a438c8710925 0x13ea526c5610bd2) (w 0x159c24c4a4f8986 0xecc1d04567856e 0x90c4ff4a518182 0x29561518a3494a7)) (q (w 0xe9c23a8a578a66 0x247a52cc3af0d9a 0xc5c2964a5b8236 0xc5c4cf4a5d88ea) (w 0xba2259c4b314bf 0x2752530c3bf0782 0x47c15949d586ba 0x299622c851e94c7)))))) (q (q (q (q (q (w 0x1022317c62f08c9 0xa743664425884a 0xcbc1d04a678e96 0x29ae150874a94d3) (w 0xcf2536c2fd0945 0x29be25684ab00ce 0x119a538c46b0899 0x104c24984990626)) (q (w 0x29ce2b1862888cf 0x29d629188af0791 0x29de15988b70791 0x11322f7c5ef14dd) (w 0x13145324a6f87b6 0x69416e848094cb 0xf5c43e845500da 0x296e13e8a5a94f3))) (q (q (w 0x21262348849133d 0x85a53dc8bf01fd 0x8dc10b4a7d83be 0x29fe0ef81f10e8e) (w 0x624540c0d704e5 0x2a1620487589507 0x148a543c27f1071 0x9dc29144e589ca)) (q (w 0xa440c082729513 0x2a3617784aa9517 0x892547c50b10b5 0x8b443b4a9183e2) (w 0x2a4e14c8a3490ef 0x2a56430863b0565 0x193a505ca0b01fd 0x5ac20f4a978ac6)))) (q (q (q (w 0x2a6e26184f89533 0x24141598523045a 0xf2c30c860f0baa 0x15a443f4a9d8846) (w 0x2a8612282bc953f 0x22be1e588af0a49 0x1022551c1fd0455 0xdd427d4aa58846)) (q (w 0x2194554c22d154f 0x10a41744aab8566 0x2abe2138408955b 0x2ac61c8838f05d1) (w 0x27fc559c29d1469 0x9241614ab58492 0xd7418b882e956f 0xb7c21489c6905f))) (q (q (w 0x2aee13f82b29573 0x14ca55ec27f0569 0x7ea55fc4710532 0x7ee137827300ea) (w 0x2b06087808b13f9 0x271e16f82fd138d 0x5d62ad859d02e9 0x167633986450955)) (q (w 0x14ca561c1ef0455 0x2b1e2388ac58546 0x76a51fc2ef147d 0x7bc4a341db833e) (w 0x2b2613f891e928f 0xe9c1d78ac70d99 0x2b3632286729597 0x9ba4b4c9690a45))))) (q (q (q (q (w 0x2b460f88acf8302 0xebc2988a550d99 0x115c2974ad3874e 0xa7c08d874a95ab) (w 0x2b5e52a8a350d9a 0x13ea56cc08901fd 0x7c41384adb848e 0xeb430683c695bb)) (q (w 0x2b86024805695bf 0xf2c2498ad715a9 0x14ba56ac60d0c72 0x243425e4ad788ee) (w 0xa4415e490d8976 0x2574211875895c7 0xba2572c75b090e 0x121c5424ae788d6))) (q (q (w 0x2ba6417852c950b 0x2a12575c4751561 0xb440a94a8595ca 0x1742b089dd0bd2) (w 0xe84014804100bb 0xb461b7836d073e 0x27322f4c4c31211 0xc2a4e6c2df09b2)) (q (w 0xffa2f5c90b0bd6 0x13dc2a9841105da 0x12ac25884c300c6 0x80c2684aed87a2) (w 0xba2577c4ab0962 0x2bb44854af189b2 0x11bc2f18a3e95db 0x28fe1f8875d0b22)))) (q (q (q (w 0x172579c4710a5d 0x1041b6836f0052 0x48c02480f080bb 0x28d43a589450102) (w 0x130c13b84fb0492 0xba4196851f0a4a 0x17ac353830d0622 0x1741bc837706fa)) (q (w 0x28fc05e80410916 0x259c482839f0742 0x183430788ef0c06 0x1d343aa87570e9e) (w 0xfc419a85090e22 0xdf451e40418ec6 0x28f61be8864928b 0x1cd256ac85b15a9))) (q (q (w 0x18fc24b473593fe 0xdb4014815295eb 0x123428f4af786de 0xb42246c4c509d2) (w 0x259c52442d1866a 0x14242628adf11de 0x178c5464a49866a 0x292456f859112ce)) (q (w 0xcd42458509098a 0x178e1f88a6e8b23 0x216c48288450919 0xf1c306860f0c22) (w 0x13bc24882b6891b 0xb4628482d08923 0xf22484c4c51211 0x75451a484f909e))))))) (q (q (q (q (q (q (w 0x2a3614f8a349493 0x158a57cc2df0785 0x85a57dc1c1038a 0x2640814afd8952) (w 0x10c42f182d095ff 0x1b322f1c60311de 0x1b443e4b0194d6 0x7fe0ff889680db)) (q (w 0x1332581c127057d 0x3fa582c5df0c9a 0x12fa583c36f073a 0x212a584c83d141a) (w 0x2c2e26184e90822 0x1332586c8751079 0x135425d4a97952e 0x13dc2088ad4961f))) (q (q (w 0x26dc2064ad586ea 0x23c26a84f9045a 0x2c463a886a70726 0x263a544c4c31511) (w 0x2c4e3a0898f863e 0x11a417d89d505d1 0x99c26581ea962b 0x1422084350b4e)) (q (w 0x33404b804d0746 0x18450444cb9126 0x220c066883d0996 0x70c44b44cb8a02) (w 0x28365068746962f 0x9d2212c3d70849 0x180c1684b1983ea 0xb461e4860d11de)))) (q (q (q (w 0x257c1e589c70081 0x20c424282d106ea 0x1c443a687570c2a 0x1d443af87630ea6) (w 0x12324e3c4310eba 0x1236281876112be 0x271c58dc95d0c29 0x1b324e3c7530ec6)) (q (w 0x42c353874b156a 0x12344e3810f022a 0x1d8c3a986f10eba 0x169c0f4448d8ebe) (w 0x26426480050962 0x115c28f802907f6 0x178c482836d06de 0x183430788ef12ce))) (q (q (w 0xb4406380cb019a 0x140c50483c90b0e 0x28d2002c431066a 0xa622a844d034a) (w 0x18541e5804107b6 0x10c400283751572 0x1bc4388874d0eae 0x1d443a9875f0ec6)) (q (w 0x2a142c34005891a 0x2bb41d040418eb6 0x190c31183070612 0x19dc33989870c0e) (w 0x2a943ac848710fe 0x1041ba837906ee 0x1d3c002875b07ba 0x140c388874d0eaa))))) (q (q (q (q (w 0x1d4c3af83350ec6 0x12aa002c48d0ea2 0x180c4b3839f087a 0x13142c38adf0b22) (w 0x140c002876112be 0x1d4c3af83350ec6 0x3ca002c48d0ea2 0x45451a810b14ce)) (q (w 0x1bc4246800503b2 0x29e44188614800b 0x1d8c58d87530ec6 0x109403640418ea6) (w 0x766191858880db 0x7a63a389330d4d 0x21404c808b0e92 0xcbc504836f019a))) (q (q (w 0xf2430688ef03b2 0x262a1fdc7630a06 0x17ac3a482710622 0x2f406580cd0972) (w 0xcbc1cf83a10052 0x183c0ec8603120a 0x140c3a687550c1a 0xde41bb83cb0862)) (q (w 0x1d1a014c76307f6 0x2c4404584d51612 0xfee3a886a70726 0x1d5c3a7838f131d) (w 0xe4c1aa83fa884b 0x16dc43a82fb084a 0x1d6457283c90c32 0x1d8c2818865090e)))) (q (q (q (w 0x1402080290eb6 0x2c4c3a886f10ea6 0x1d3c43284870eb2 0x1d6c3b185030eae) (w 0x1d4c00280410052 0x263a1fdc7510de2 0x2b9427b842589aa 0xdd430a87570e9e)) (q (w 0x1bc43a8802907f6 0x1402087530ec6 0x76619781d88053 0x1d243a3887709dd) (w 0x334042809907ee 0x764504836f06da 0x140c432806d0eb2 0x1844422860d11de))) (q (q (w 0xa4c39a406d8792 0x26410b85ad045a 0x1d2436681f10e8e 0x7660ef80cd0182) (w 0xfee1388a89097d 0x764353808b14fd 0x2f4066874907f6 0x132c3a443fb8a06)) (q (w 0x15bc25f805103e2 0x25c28f85590986 0x3fc18484350e8e 0xfec1d18a2f0202) (w 0x1c443a6832f066e 0x21d42818865094a 0x180c30c856b0b6e 0xf2430789050c1a)))))) (q (q (q (q (q (w 0x14940f8897e866f 0x26421a87490e8e 0xdbc1cf80bd019a 0x1b43ad83371412) (w 0x183c4778603120a 0x257c43283c90c1a 0x1d4402080290ec2 0x1d4c3b185030de2)) (q (w 0x29240794005800a 0x4543a581130d06 0x1d2c3668ab30053 0x1bc400281150216) (w 0x9cc0c08a34800b 0x2f44cc80cd0e92 0x10628486030742 0x104036c60d0795))) (q (q (w 0x257454f4041866a 0x1063a880410a12 0x3ce1e485e30c19 0x259c42d8a3f14dd) (w 0x1b4218875f0a12 0xdd44af84690916 0x1c443a6846901e6 0x3ce3a8875f066a)) (q (w 0x9c421e81df0961 0x180c4b38749073e 0x183405e8999019a 0x14241e488651412) (w 0xc1c2ef864c866f 0x181c321839f15de 0xf44243887f0cee 0xde41bb8aa50eb2)))) (q (q (q (w 0xf7419b837b12be 0xcd402080f30eb6 0x1d543a7875f0a12 0x1d4c37887510e9a) (w 0x1741cf40418a26 0xf5c25d832f1412 0x10c44328831090a 0xf24306860311de)) (q (w 0x12fc5178a2c80bb 0x14443a4832f073a 0x26404581e881e7 0x1d24079836f010a) (w 0x1d34269805d0a22 0x186443a875d0e22 0x7a61e4860d11de 0x219402e8b0b1061))) (q (q (w 0x21143ae87110e9a 0x13b202ec3c90c22 0x130c3a3808510ee 0xe740798a2f01fe) (w 0x14443a486f10ea2 0x2b3c51a40f38ea6 0x2643a381f11526 0x14443a480f306de)) (q (w 0x21140f4876100ba 0x1834308887511de 0x1bc43a883c90c32 0x114a02ec0410ea6) (w 0x134c51a84711142 0x14020805d12be 0x3ce286886480bb 0x3cc4af84d315a9))))) (q (q (q (q (w 0x1743ad895d0a1a 0x1402087530eba 0x212425989c480bb 0x1d3c1918589089a) (w 0x10402e84690eae 0x20f450641e9800a 0xcde0ef808b109a 0x22c19b89e906dd)) (q (w 0x29741168ab10d4e 0x21d447784f709f2 0x3cc30c860d15ca 0x1d6c3ab874f0792) (w 0x22ec511433789a6 0x12f4339874703be 0xf641168ae5048e 0x11bc27d84f70d4e))) (q (q (w 0x134c19b837506fa 0xcde3ad850d0e9e 0xe760458a7f1439 0x11040f882670e91) (w 0x76451783a30e8e 0x14340ef839d0d4e 0x26640668a1883b3 0x8b44d8439d817a)) (q (w 0x2141978227097e 0x28bc07f83a10e8e 0x180c42281d9073a 0x184443a85b70ad6) (w 0xf2407986190c1a 0x143419b876112be 0x10402e81e90eb6 0x143a986f10ea2)))) (q (q (q (w 0x42c58080288083 0x1bc40028041022a 0x1060ad840c800b 0x143b183ad0ea5) (w 0x3ce51c83cc80bb 0x177457b41d9883a 0x130c25741e99216 0x91c11381df15a6)) (q (w 0x22c04c86a70e8e 0x23bc4b3836f010a 0xcd428483cd0c1a 0x7642618ad2866f) (w 0x1d5430688ef03d2 0xfc41d483ab0e9a 0x1bc419b8761079a 0x1d4419a80050eba))) (q (q (w 0x76602e87530ebe 0xe9c0ec846914ad 0x1d4c00283af0d9a 0x20c443341d980ba) (w 0x1740ec83db115a 0x7663a9875f0a12 0x28d20f4c95d10cd 0x2954299833788ee)) (q (w 0x7a41d786cd074e 0x1d7c002850900ba 0x28d20ecc1d90ea6 0x26b4249439d9596) (w 0x1d744ae885b0c72 0x10440028509074e 0xe741ee84090846 0x1b343af874f14aa))))))))) (q (q (q (q (q (q (q (q (w 0x1721ecc005075e 0x2bba1fdc005073a 0x121c1e886770c86 0xf643ac83fb0eb6) (w 0x257c1bc85df0c9a 0x1d4419a81d906f6 0x1d4c1d583a90a12 0x144c002874d0eaa)) (q (w 0x1d4a0ecc75f00ba 0xe76002805d073a 0x7a21ecc04d0aa5 0x2b4a0f4c75b0a1a) (w 0x1d3c19182e909ae 0x7640f48a590eae 0x1d4c1ce800500ba 0x257c2698ad283d3))) (q (q (w 0x1402e81d90ea6 0x18fc24c41d983d2 0x6b415241e992f6 0xfee19a836e873b) (w 0x1bc408a8a6b0051 0x143a983af0d9a 0xdb2002c1d900ba 0x131446e4029866a)) (q (w 0x76644a827080bb 0x10761cf892d06e5 0x14cc298847515e1 0x1d5c3a78429151a) (w 0x12360eb8a348853 0xc5c297836305d1 0xbf424e8429151a 0x128a214c7570e9e)))) (q (q (q (w 0x15ac132448d891a 0xcde19b848c8967 0x14ba246c54d0009 0x150c00244b98356) (w 0x10a419b44cb8ec6 0xcdc2a8874a866f 0x14246875d0996 0xcdc2a48760866f)) (q (w 0xd7c26f4005800a 0x10a657a897a866f 0x148a246c0c30741 0x1cc09b44cb949e) (w 0xa6c3674589805a 0x16461d683af0efa 0x2b222d3c50d0ee9 0x61c22945ad875a))) (q (q (w 0x178e0c182728bbb 0x1dea2f5c3bb1449 0x61413a4683847e 0x1bc61c585868d9b) (w 0x1c461d688b91579 0x6e239ac2850a49 0x1d3e132874982de 0x2af23a9c4831379)) (q (w 0x14044dc475590be 0xe2c11f8a768eb3 0x31406485608eb7 0xacc10385228ec3) (w 0x228c55e47638512 0x2842424c27f0a0a 0xa84367484d8a22 0x217e08a810b0ece))))) (q (q (q (q (w 0xaca43bc3af14b5 0x1c5a11cc2790472 0x228e3b880150022 0x2822499c1d1036d) (w 0x2c451495f875e 0xd7c1aa84ba92ff 0x262e0c28272930f 0x6e24ccc3db08a9)) (q (w 0x127e0c28921093e 0xa0c0ef817704cd 0x1de42d08525097e 0x277419a855f0622) (w 0xe84026804f0126 0x334449883d109a 0x180c482849f0eca 0x183430788750ad6))) (q (q (w 0x44c1d683cd0c32 0xc9c4cf86850efa 0x1da424287770e8e 0x10c429d85390e2a) (w 0x26e61eb89869363 0x11540ac81a51145 0x1d9a4dec40f089a 0x6fc0e786190d02)) (q (w 0x9dc42f81b9079a 0xdd44ea85310896 0x1dac3b8882f0a72 0x230c1d0468186be) (w 0x217e29d8539078e 0x1df458a86810659 0x3344de885f075a 0x1de419a82e305f6)))) (q (q (q (w 0xd544d887731372 0x1dc441786f306be 0x217e3b683750ed6 0xcb40e586810901) (w 0x248424f81b908aa 0xbec42f8765030a 0xcb63a382e30de6 0x24c19a89dd0749)) (q (w 0x13c43e876d0ef2 0x224c41e80cd009a 0x248443a86030eca 0x1dcc3a386190c1a) (w 0x1a14242811312f6 0xc7c18c83210eee 0x1dc43b582e9061a 0xbec29d83750e2a))) (q (q (w 0x1dbc19686f30862 0x10340ac88a28643 0x1d1c4ea849d08ee 0xc7c17484870ee6) (w 0x1ddc3b5877105f6 0xcb619087750906 0x108c3bd84c509d1 0x1de41ee84090822)) (q (w 0x120c3bb85390ed6 0x12063ba84870ee6 0x334426844104cd 0x12840dd44e98a76) (w 0x226c4514681880e 0x1a04206815913b6 0x1d940fa87710ed6 0x261c25f81df09d2)))))) (q (q (q (q (q (w 0x121c3b987470902 0xc7c174835506be 0x15ac3b5877105f6 0x2114196877d075a) (w 0x186430686030c22 0x1a140898539079a 0x1dd42418777064e 0x1dbc37983750642)) (q (w 0xc861aa834283eb 0xf1a196c1610379 0x2152240c539075a 0xf44ee44e99206) (w 0x6ec43181bc8d03 0x217e461839e8d0b 0x24b41b648638792 0x141454348a3874a))) (q (q (w 0x25fe3b8897e9363 0x21fa452c1d51149 0x1d413749b98aa2 0x30408049c584e6) (w 0x7b428284ce938f 0x16a610185a90c9a 0x1b1a4eec14b0379 0x7942564a0d8232)) (q (w 0x12ac4b582189423 0x13dc27e84c3045a 0x10440a5898492d7 0x6e250cc409081e) (w 0x7344a64a1d834a 0x28b6038813a944b 0x148251cc1f70981 0x554342445f88be)))) (q (q (q (w 0x29260ab8228947f 0x295609c81370379 0x103a52bc1a50945 0x24941314a5982ba) (w 0x14bc18d83c2924b 0x7942574a5b8a62 0x299e4ab880a94bb 0x852535c643095d)) (q (w 0x10243fd4a6f83ca 0x29e61f483eb14ef 0x29fe16583e112f1 0x2a160d281af008d) (w 0x12ea543c6430961 0x6ac23e4a8989a6 0x2a4e211840a951b 0x7860f0828104c1))) (q (q (w 0x2b9a140c47b0a65 0xf443f742fb85f6 0x2ace1e884ac88f7 0x261c55ac4d31219) (w 0x11c414c852e9573 0x13dc0fb83eb0cea 0x12ec16680791572 0x103a55cc4d3097a)) (q (w 0x2641b74ac982b2 0x1bdc08986889597 0x2b4e1f6844c959f 0x113a56ac3bb0791) (w 0x2644fb4adf88da 0x9fc4d7859293ef 0x2c30b49af8a0a 0x2a572c8070022))))) (q (q (q (q (w 0x72433a4ae78392 0x44005871a95db 0x4dc0db4af18f16 0x440058af58272) (w 0x545784b018292 0x2c0600a8b0095e3 0x5540de4b099352 0x2c00885c89617)) (q (w 0x2c4638180150e06 0x2c4e297836309b9 0x5438f4b1b8a66 0x2c763d1800b0022) (w 0x2c7e0aa809f0455 0x138625e873d09c1 0x13b218cc31908fd 0x684138484f909e))) (q (q (w 0x8741264b2184ea 0xc16182840c9647 0x102a592c3d7081d 0x6ac2294b2787ae) (w 0x11c45898abe9653 0xa640fd4abf8532 0x13762d884dc9627 0x1a122d8c8a1034a)) (q (w 0x2892595c1bd02fa 0x11c42274b2d88ee 0x26a41394b2f82fa 0x137426d4b3182f2) (w 0xeb41d786ea89b7 0x2cce0aa81ba89bb 0x1b42428c11d10a1 0xeec3fb4b35875e)))) (q (q (q (w 0x14ba59bc4dd0db6 0x17e41fd4b3989a6 0x2cee1e887728bf3 0x2e605c89810165) (w 0x2c424c0c31b08f9 0x61422a4b3d8392 0x27a626189e8967f 0x14c25a0c4590e0d)) (q (w 0x10a24c0c52f1302 0x6ea214c38b023a 0xb40dd4b4382b2 0x2d1e0d28b10968b) (w 0x8a41128b451459 0x2d2e0e68b109693 0x29845a6c3170785 0x55c3824b4f86c6))) (q (q (w 0x2b7a5a8c487000a 0x541ed8adf82fa 0xc042154b5383e6 0x13f25aac4f909f6) (w 0x137c1af82df0856 0x6cc112442b96aa 0x6940d581b696af 0x2d6e14a82bc96b3)) (q (w 0x2d3e2978b4f0a65 0x12c2246c5110919 0x2b342564b5d8c8a 0x2d7e234852e959b) (w 0x6ea5b0c32b05d1 0x11644384b6382ae 0xeb437f48718a82 0x2d9e282853c96cb))))))) (q (q (q (q (q (q (w 0x21f2377c3810ddd 0xe9c2994b47968e 0xf5c5a3845496d3 0x150c2a4882c968f) (w 0x2984151853496d7 0xf44435853c8a6b 0xcd420e486b8a0e 0xbf617e842e96db)) (q (w 0x2dbe1bd837d0d85 0x1a825b8c38b0d65 0x1e40fe4b738716 0x2dc43f244b7896e) (w 0x15b42904b6f96de 0x2dd61be86bc8adb 0x248a5bbc37d0d81 0xa7c15e4b099612))) (q (q (w 0x26a415e4b798392 0x89403881fc96f7 0x61c0dc41fd8452 0x12e18e804a96fb) (w 0xbea18ecb470e15 0x13f44b784f906be 0x2b660838ad885f7 0xb9c1f5839309ed)) (q (w 0x17b2170c2e107de 0xa4c15f45ed8b46 0x48433f4b7f8492 0x26b424b4b81822a) (w 0x9f408d88ce935b 0xf7616783dc919f 0x2b3a2c4c2cd0b11 0xdec5b84acf9702)))) (q (q (q (w 0x2dfe0928b7e96e3 0x1d4a55ec5451579 0x5433a47538a82 0x129e25385a88ceb) (w 0x24220f0c50503c1 0x15043ac45a98a7e 0x24260a38b2c8eb3 0x27ba20ac4850829)) (q (w 0x4d453f4107820e 0x298e2a88a6293df 0x299251bc94b146d 0xb9c4e64a658a0e) (w 0x29fe1f38b04939b 0x2d52560c37d1581 0x51c29a4b0592ae 0x27b629f89ec8a6b))) (q (q (w 0x25a223cc14708f1 0x15243ad49698a8a 0x1d8e2a287628eb7 0x21c220cc3e30831) (w 0x121c43548718906 0x2cb62848b6c90d7 0x10a2079c54901e5 0x154451444298a92)) (q (w 0x290e2a58a429453 0x292233c48508cd 0x19d2051c0a30012 0x153420a40a58292) (w 0x19d62818a50882b 0x2122528c54714c9 0x51c51248498a8a 0x27b627f89ec944b))))) (q (q (q (q (w 0x1d6a388c5510e21 0x15144d8475b823e 0x26be2a289ae9363 0x119a438c50110e1) (w 0x154454e44678a8e 0x143c13e883894cb 0x11f60d2847c953b 0x1462ac856f00a1)) (q (w 0x25a22b7c78b15e1 0xf442004af1851a 0x2db612782bc96ab 0x11fa015c02b02a1) (w 0x5c38f415185ba 0x52c0dd447f8026 0x2e160be81b89707 0x2e1e1f583ed0945))) (q (q (w 0x10b25c4c1571299 0x5ec0a2415182a2 0x11fe23f81f3163a 0x20b25c5c9a90581) (w 0x24325c6c8190826 0x29cc20f4b8f8e72 0x20542098828883f 0x295600a8a5494e7)) (q (w 0x7240a48ae70022 0x4400a863295cf 0x114a5c8c80b0016 0xf742074b9388ae) (w 0x2e5e26287e6972b 0x5e444d4b998fc6 0x233646685229737 0x2c025cec3270255)))) (q (q (q (w 0x2e1c5804b9f8522 0x9c25d1c1d11743 0x7c42704ba580de 0x2ea623b8532974f) (w 0x2b5a5d5c3350955 0xb0226dc47709b6 0x13144074bad95ce 0x2b925d7c80b100e)) (q (w 0x5431988d1098a 0x2ec65d7800b0022 0x6d45d9c21d04dd 0x4400a813c976b) (w 0x4da5dbc3e90016 0x7245714bb9802a 0x2eee0c9817495c7 0x1dea2e3c58f0b8d))) (q (q (w 0x22c1fd4bbd898a 0x2f0649d83da977f 0xb025e1c1f104dd 0xb41134bc5824e) (w 0x89a5e3c1f11522 0x5e40db4bc9814a 0x2f361c083fa9797 0x9ba26fc1f109bd)) (q (w 0x1bc13a4bcf9352 0x2f4e0f7822717a3 0x7bc136806f044d 0x56e0ad840e84db) (w 0x8920a8c15112dd 0x23bc1fd4bd582ae 0xe844f4852297af 0x216c303866313d3)))))) (q (q (q (q (q (w 0x2c425ecc50310fe 0x12143824bdb8522 0x28162818a0497bb 0x2f7e3858b470e0d) (w 0xcde27c833709f9 0x8dc1c0808f1309 0x2f860f28216930b 0x15b627f856d0959)) (q (w 0x230615a88c10b51 0x1ae400880150d49 0x14c25f1c6b90016 0x2c31a49f593ea) (w 0x2f963ff80150022 0x4e25f3c1791389 0x1b6a5f4c0150016 0x248c51a4beb817e))) (q (q (w 0x2a6a5f6c2bd03ae 0x24cc51a4a9b8822 0x4400581370272 0x138c53380151267) (w 0x2fb65f6829f0292 0x9925f7c4d309f1 0x3345f54bf18a1e 0x540a4893297d7)) (q (w 0x9ba499c3ed08ee 0xa542974bf3852a 0x2e8e5d18a3497eb 0x2fde0a5816f036d) (w 0x2fb425184f315ad 0x24cc5d1829f03ae 0x142c283878e9267 0x26404486b295af)))) (q (q (q (w 0x2fe62a48a9e97db 0x187630e83af0e51 0x46608c81170cf5 0x1b1a5fdc54910cd) (w 0x1b425fec0c3019a 0x22c3c24bff8182 0x1db2600c6ab0dea 0x2fb65f686a90116)) (q (w 0x182a00cc0110031 0x1fec00880150016 0x2b9600a8ae49807 0x8625b3c54116cd) (w 0x130c4bb4c058132 0x188c27588990802 0xaca4bbc8451176 0x5da603c233021a))) (q (q (w 0x30261308263007e 0x193a52ec33514b9 0x80c0f584cd0b56 0x16ae2618aa683d7) (w 0x13da553c5230792 0x2762605c3ef07d6 0x73c1604c0d846a 0x304610e81b6981f)) (q (w 0xb3c16682db146d 0x304e0f884be946f 0x287a60ac1d50581 0x1f8250fc76d17da) (w 0x119260bc7df0906 0xed42ef44658c62 0x298e11f8a628c63 0xe0c1c384670795))))) (q (q (q (q (w 0x306657d864e88cf 0x13ac1c1820b099e 0x1c92105c2b309de 0x81c53f4c1b8396) (w 0x148415983b7076a 0x29fe22c85010eb2 0x30761db83b50bc1 0x29fc1448afb153e)) (q (w 0x172c31c8663082a 0x1164280848510b6 0x81c60c84cc8513 0x29fe0c38a2c882b) (w 0x18c260fc3ad0fad 0x12940fe4631876e 0x308e0a5840e9843 0x4ba612c8fb0565))) (q (q (w 0x29bc0138c09027e 0x16f43968be103ca 0x4fe0be8724825f 0x176a613c0d51165) (w 0x2e645084c2982ae 0x28463f385050fc6 0x1002615c3d70fb9 0xae2098a310056)) (q (w 0x1112616c17d1251 0xeb41e54c2f8c5a 0x1404241868c9863 0x1d641dd86d88d1b) (w 0x2192619c2770526 0x25cc42d866309ca 0x259c2f744e590b6 0xe0c1c383ad076e)))) (q (q (q (w 0xacc02e89690b96 0x15a42e145ef89fe 0x33461bc265186b 0x9fc2a28505075a) (w 0x3242a94c39822a 0x30f606687d69877 0x13e261fc5bd04ca 0xdd442a4c418846)) (q (w 0x5bc61c87d69887 0x16343174c458f3a 0x311662286fc8c5f 0x24c445381a512dd) (w 0x2d9a623c3f10fc2 0x14142418459185e 0x312e0e687249893 0x1e12259c4b30b25))) (q (q (w 0x263c3f04c45988a 0x1f7424389b10512 0x1c8c3ed87d90f62 0xa2608a85450f66) (w 0x1492626c1150835 0x114c22b8c4f983e 0x45415985cd120a 0x314613f85450a0a)) (q (w 0x314e3ce88fb0dfa 0x2ab2235c46b08a5 0x2ac427d84fd09aa 0x8b411986b308d6) (w 0x1f6c24287e118a2 0x3132556c7dd0f66 0x314613f85450a0a 0x114a235c46b1561)))))))) (q (q (q (q (q (q (q (w 0x1bf262ac72508da 0x4544334c5798a2 0xffa62cc54506ea 0x307442a83d305e6) (w 0x26c42918afb0c42 0x45430686630c4a 0x1f643d8885b0a7a 0x9fc2a285050e46)) (q (w 0x13ec27e84c30822 0x315c116822f18b2 0x1f745568c550fc2 0x12943ef86fd0a0a) (w 0x1e743b68c531426 0x1d8431043d38fbe 0x98c508802705de 0x16f44b3889917c2))) (q (q (w 0x144c39187b10e5a 0x1f8c0f2827f0a0a 0xc4c2478a448c43 0x14840cc834b05ee) (w 0xac427684eb0b52 0x18842e586530cc6 0x1ec43f288fb1732 0x151428285130fb2)) (q (w 0x1db43f1879d04fe 0x166c2d0812e8563 0x9c048803f0abe 0x16f410a8be104c6) (w 0x198415985cb0e5a 0x9fc2a28505022a 0x1f8c39187b103ca 0x9e3ef899907e2)))) (q (q (q (w 0x1f6c211846b09f9 0x30f4131403f8f66 0x1414235c5bd025f 0x21542d585208b37) (w 0x183433182b5091e 0xfc3f0859b0b96 0x9fc2a28505022a 0x9c11682330d66)) (q (w 0x1e744cc83f10562 0x1db43f181e50fbe 0x1bf4628879c804f 0x16342cf8c08807f) (w 0x4542b589b10322 0x1c8c3ec8593135e 0x8bc13f85450a0a 0x1e74013803f0462))) (q (q (w 0x1db43f181e50dfa 0x10dc61f402787a6 0x1414627827f0a0a 0x1734482827f0a8a) (w 0x9fc2a281150566 0x307c53241918f3a 0xacc0c885ca8563 0x1e7408a827f0a8a)) (q (w 0x23ec2128c408323 0x1f843ee8191045a 0x1ecc3ed8483090e 0x8d439e82888323) (w 0x1e743b6863718ae 0x1bf40c884a50862 0x21541ba87408513 0xf4e3d987db131e))))) (q (q (q (q (w 0x14841da864f0999 0x1f8422c8a9f15f6 0x26c445a866307a6 0x1c8c3ec89b910b6) (w 0x129413f85450a0a 0x101c0de43b5822a 0x8bc11a83b487a7 0x6441448c5711f6)) (q (w 0x9c37e879d0eda 0x131c2f8833c8323 0x33425684b10b1e 0x28543218171018a) (w 0x15142828677135e 0x8c4117828984fe 0x1f7424383d118a2 0x1bf43ce87230fb2))) (q (q (w 0xed63b687e303ca 0x12c42f984c70679 0x10fc0668761095a 0x9841318091012a) (w 0x1cb42de896717c2 0x151428282b30b96 0x23ea19ec1e504fe 0x1f8408a833d0562)) (q (w 0x141439187b10906 0x1db43f1879d04fe 0x172c07d82b28563 0x3ee42d8a15144e) (w 0x25410d802312a5 0x5cc0b880c513de 0x285414481150b6e 0x1c8c3ec8593135e)))) (q (q (q (w 0x79413f85450a0a 0xac401f8231045e 0x9c0c887e3076a 0x1e143ce876d188a) (w 0xec419f40278dfa 0x15841d183a50be6 0x24404a803b0882 0x180c41e889317e2)) (q (w 0x33428288330b7a 0x1f5c0668a14807f 0x1cf41a141718dfa 0x6fc0dc41918982) (w 0x149421d83a28513 0x6e40b78c368563 0x1f840e883ad067b 0x14e428287dd090a))) (q (q (w 0x23341d0433f819a 0x130425e832f0986 0xfc03643b18a72 0xeb41d883d70fbe) (w 0x129428287230f62 0x1f5c19f80cd0a72 0x9c3b687850dfa 0x4945f68a7a807f)) (q (w 0x1f840e883ad0582 0x33429c87dd090a 0x27fc12484e080db 0x182443a883d17da) (w 0x144c260832f0742 0x93a19fc0cd0a0a 0xb040dc8125188e 0x120c3f081d11246)))))) (q (q (q (q (q (w 0xeb419f83d70fbe 0x1bf43eb806d0a26 0xfc13b82850db2 0x2eb201fc0270f0a) (w 0x22fa036cbed024a 0x2f6219fc3ad0a86 0xed60668543075a 0x1096482892b13d1)) (q (w 0x20f221bc29d0e49 0x30c2036c7db00da 0x150c03688330c1a 0xed413b82850db2) (w 0xb021dac6fd0fae 0x6da21dc125086e 0xfc1da443f8296 0x1d3a01fc0270f0a))) (q (q (w 0x30d413143b58ad6 0x33429c85050883 0x22fc03644c7875a 0x131c13b82850db2) (w 0x14e43b681e5075a 0xa9e4d482a680db 0x1f8c3eb806d0f09 0x13360e4872480db)) (q (w 0x168c0bb443b8876 0xedc17b84610bc2 0x126424b82610696 0x15ac4338a9f0ea6) (w 0x2d9c2c980c912b6 0x14143ec87b1142a 0x6fc0e887e10a82 0x1db437e806d03ca)))) (q (q (q (w 0x86a17bc7850fc6 0x10ec0b78bed087e 0x16dc2b586d904c2 0x150c50a8593017e) (w 0x1db43f181e50a0a 0x1e1437e806d05ee 0x8b42a18a2685ef 0x10ec5f684cd057a)) (q (w 0xbdc13b82850db2 0x79437e850500da 0x1b63c2876d0fc6 0x6ec0b7814b0aa9) (w 0xfc03642f78372 0x10ec359403f804e 0x1b6085810f0db2 0x9e01386fd007e))) (q (q (w 0x2a7a01fc5411861 0x15562a084618776 0x9c0ef84c70fad 0x131e3c2879d04fe) (w 0x1bf426381150f39 0xad423585ca898f 0x77c282817088d7 0x1e7413f8545004e)) (q (w 0x1102263c785098e 0x141414280bf0776 0xeb453d458d8a86 0x1b42a187d7019a) (w 0x166e37e843b17da 0x1b622cfc1cf1789 0x1bf4036858d0b36 0xcfe19f883c8b37))))) (q (q (q (q (w 0x9c0ef859b098d 0xa8c39240278f0a 0x14cc1d383ca898f 0x22d426387250356) (w 0x15440df82b50ba6 0x14ec2de874e8b37 0x16ae2e58c3d0b47 0x13ec59c8aeb0fc1)) (q (w 0x8b447d81c709a6 0x1ecc3ed82b3056a 0x1a3c26385ab0f3a 0x166c3ce85510246) (w 0x22e415b459b8f3a 0x2ce429988fb074e 0x15440df87250356 0x29b453045ab8f3a))) (q (q (w 0x30b22f8c4770a66 0x12143ef87dd08e2 0x1f6c2f887e10906 0x16ac310c7250f66) (w 0x1f9c3c2859b04ee 0x131c3f3459b804e 0xf2c22b8b688b57 0x256c45a8661892e)) (q (w 0x2ac23a7c5d10ba6 0x13ec59c85310636 0xadc11688fb09a6 0x312c3f087618e9e) (w 0x1ecc3ed81bf0b56 0x1e742a880270fce 0x27a601385aa919b 0x11a43ef850f0b25)))) (q (q (q (w 0x17c439249ef8a66 0x1f9c3d987db1423 0x166c46689e9004e 0x71c3b04a458dfa) (w 0x166c4f48a450fc2 0x1f6c091868f0aa2 0x1f9c37e879d0f66 0x29a425f459b804e)) (q (w 0x1fc0d480f08ec3 0x13040c880770e4a 0x12143ef87dd07ae 0x131c62587e10906) (w 0x6a426386208353 0x1f5a0d4c0270fce 0x28743924a458a22 0x299601387e70a66))) (q (q (w 0x2ab659c8bf90fc9 0x6e23b0c92b0ec1 0x2ab429387251142 0x29941d387d70a22) (w 0x166c0d488cd13d2 0x6a601387e70f0a 0x9f42a7874f0569 0x1f5a293cc4b0fc2)) (q (w 0x14e4467859b875e 0x6a44e148cd837e 0x1f9c0df88cd0a4e 0x6a436c879d004e) (w 0x310c27d45278f0a 0xacc11688fb09a6 0xa964d482a4919b 0x164a467c4070375))))))) (q (q (q (q (q (q (w 0x6a415249e9876a 0x17542698c24854b 0x1e742a889ef0a62 0x299652289e893df) (w 0x143c3ef84710e49 0x14cc26988fb189a 0x2ab63ce85510a62 0x9f42a880bf14c9)) (q (w 0x2ac2532c79d0db2 0x108c27d863714be 0x23ec5f784d3124e 0x297e3d987db045a) (w 0xacc1eb892711f5 0x12142e587df0fba 0x2bae3ce85a30906 0x168e29c85a312e5))) (q (q (w 0x27bc2e983a70ad1 0x9f452f85a30566 0x168e3ce8551017e 0x168c3f08aeb14c9) (w 0x2fc3ce827d0aa2 0x6a429382a50db2 0x1bf401387e70f0a 0xa9641e87d68353)) (q (w 0xadc293c5cb1066 0x1db40df82330aa2 0x149c15945a38dfa 0x15443c282770a4f) (w 0x2fb429349738f3a 0x15443b686b30466 0x96439045278f3a 0x2dbc1ea88610cba)))) (q (q (q (w 0x1db426184d30fca 0x1d842c147218d66 0x1f5c28880cd107a 0x149c3908531074e) (w 0x1e142a889730c42 0x8cc5f680270fce 0x149e3b6879d0d66 0x20cc07f825d10b5)) (q (w 0x2fb42d1852684bb 0x1e740d486b30dfa 0x2fdc10c45278f0a 0x172c603853704ca) (w 0x161441985bf1176 0x2fc56c82330b06 0x168c29386d904fa 0x1e140d486b317da))) (q (q (w 0x6a637e879d0eda 0x1f7a246c3af0919 0x149e24184851856 0x11aa3b0cc4b0fc1) (w 0x794285879d0aa2 0x1bf40df876d0fc6 0x25ce1a484d088d7 0x1f7a2cbc5970ab5)) (q (w 0x27be3928483158e 0x1c940e68ac7182d 0x14cc0d5872494bf 0x11ae23582770fce) (w 0x2842532c4c70a61 0x28463d987db098e 0x1f8256cc4870fb9 0x9c3f389ef1422))))) (q (q (q (q (w 0x794285817093df 0x1e742a8876d0fc6 0x1d2451041718f0a 0x142c0f287d7019a) (w 0x1e742a8876d0fc6 0x1e1423589ef0f0a 0x28460d486fd004e 0x6fc575c5510569)) (q (w 0x6942994b678f3a 0x1f9c0dc87250342 0x11dc3924b69804e 0x172c5b38b68975b) (w 0x79428582630b7a 0x9f405f876d0fc6 0x2d9e3c2879d0db2 0x142c37e80bf1429))) (q (q (w 0x9f43b687e303ca 0x28445b34b698f3a 0x1b62508c1a90dfa 0x16f413180bf14be) (w 0x1f9c0df82b50b96 0x14ec29c86fd0f3a 0x22d42e588cc94bf 0x2fc13185c30b7a)) (q (w 0x297c4f786d916ce 0x1f9c3c285390a76 0x77c37e879d004e 0x16ac55648cd9422) (w 0x11ae37e846b0fce 0x3a4073835100f5 0x16840bb8141032a 0xec2a9855f0ae2)))) (q (q (q (w 0x280c0808091012a 0x2fc131825f0a1e 0x16f42bf846b0db2 0xad42e585cd1066) (w 0x1e743b687230f62 0x1ee0df80a90dfa 0x1e7403d854f0ec1 0x291407d407b83be)) (q (w 0x1e743b6878511f6 0x134c53240e783be 0x1bf43f3817101ce 0x39e0138a11119a) (w 0x16f444c8bf704bd 0x23ec15985cb0e5a 0x2fc3ce876d0fca 0x16041ce853081f7))) (q (q (w 0x1b645b480fb09a6 0x77c37e87e701ce 0x9c50888cd00f6 0x1ee3ce85510f0a) (w 0x3dc09181af0095 0x3c03a806b01ea 0x14cc25a84b71472 0x9f436c81f90a62)) (q (w 0x1e14508807b04ee 0x12e3ce80270fce 0x77c0f281a90fc5 0x168a035c76d0f0a) (w 0x1ee35986fd17da 0x2fb411989a505ee 0x39e359876d0dfa 0x1c8203dc07b0f39)))))) (q (q (q (q (q (w 0x14c426987e50a96 0x1bf45f687e70c42 0x9dc3b686b30466 0x1e74073827d0db2) (w 0x9c035804b00f6 0x241c152407b8f0a 0x1ec3f18be10b6a 0x12c3598bed0466)) (q (w 0x1bf43ce876d0f0a 0x3342a884408097 0xe9c37e87d70a22 0x231c426407b8f3a) (w 0x154c01d803d04ce 0x3fc0808091012a 0xe32073c0cd0a22 0x18341d083c90666))) (q (q (w 0x39c2c188331256 0x50c30089150fc6 0x8d411883910ab6 0x1f643d8822d11f6) (w 0xbc4054876d0e46 0x1e742a880cd0a22 0x1a3c19587e081eb 0x39c2ad81c3038a)) (q (w 0x22fc39187d90f62 0x154445c80f5056e 0x9e436c8a610fae 0x1f6c03d827b04fa) (w 0x1bf43ce876d0f66 0x154453d407b874e 0x2fb41d387d7019a 0x1e14035804b00f6)))) (q (q (q (w 0x1bf43ce80270fce 0x12e3ce86fd022a 0x26aa035c4c3133d 0x134c298407b8a16) (w 0x3d62438a8e81cf 0x1f9c150843b16d9 0xcf207dc04b004e 0x1e1405f8511075e)) (q (w 0x4041ec890a8247 0x241c04880950772 0x27e45fc83870706 0x143c2418bfb10fe) (w 0x11c409487df0d1e 0x1f643d88725049e 0x1f942a4876d0e46 0x2eb43f08141817e))) (q (q (w 0x1b407d86d90a66 0xb043c280270fce 0xa920b8c04b057a 0x2dbc1e4861910ea) (w 0x1f942a483a717da 0x11dc5368b4e832b 0x1f5a0d4c7b30fb6 0x1b42a481238246)) (q (w 0x3ec0b886d904ee 0x1bf43f2804b099a 0x1b413b812281f7 0x242a091c43b0db2) (w 0x1342a983c3061a 0x21d41c383830202 0x1864048809510a6 0xf2c53d84c306c6))))) (q (q (q (q (w 0x6a43f081410a5e 0x4a4116868f0e4a 0x2fc09182c1057a 0x1b40ca843b0db2) (w 0x1db439187d90f62 0x12c07d84cd074e 0x15243c280270fce 0x1c92026c6fd0fca)) (q (w 0x12c01387e7053e 0x1f8c61e8a1e8123 0xaf4073822d0492 0x133437e806d0122) (w 0x9c3f3804d0f0a 0xebc54f40958096 0x29ea091c51101f7 0x1bf41d387d7019a))) (q (q (w 0xaf41248bed0a9a 0x1e1403684cd0122 0x12c02689330fc2 0x9c3f380950dfa) (w 0x130c1ba846e804f 0x229c22b852110aa 0x12e3ee85450fc2 0xbec27e835f08f1)) (q (w 0x1f8449888a71882 0x1363ee87b30fb6 0x1b62c985d51555 0x100420282f50841) (w 0x2560628c3a8123 0x12c2013c0270ea1 0xbbc0a0c4ad12e6 0x156c2b185d70c9e)))) (q (q (q (w 0x6561eb8ab882e3 0x14c203cc07903ed 0x2fb437e41a989ae 0xeb4066842483ef) (w 0x1e143eb81f98a0a 0x93c0ef812e849f 0xacc2e585bd0b9a 0x14142a8827f022a)) (q (w 0x5bc49d412f8f0a 0x6fc0b78848849f 0x1f9c09786fc84bf 0x10cc1f982ee825f) (w 0x18c429084eb0c3e 0x173c1c38905108a 0x25a402e85ef0b9a 0x154408a8c4d0566))) (q (w 0x141413f87e30dfa 0x2e643d887d90f0a 0x4be3f287e7025e 0x55c49d825f0375) (w 0x5bc62581b884bf 0xa963c287e11872 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,174),(5,15302230151),(8,15302230155),(10,15302230163),(12,8412489997021476864016),(19,12483739734),(20,12618090910408166268998),(21,7261830583424573318330537975660584),(31,1585335795895197728),(32,127558852468871),(37,4237620746669234460665978332749463954133581855),(38,76171513943029441339637846),(40,19948530483311984024567814),(46,309521584070535900715876286496),(53,1139543212648267893),(54,5050924144738564929805675972231200),(60,116010960470195),(61,11585073225236054728730),(72,7302553858654636839461814853238822),(74,117570471193471488694116358),(81,12215058583),(82,15302287532),(92,55616491363022193669849224),(109,12483526811),(110,125903880405126),(115,1139547611231649980),(121,544999333566283808),(122,15237587128865493147707),(125,4722915982503431110685),(131,10551947485558790660121),(140,83572547657757),(145,4722861928860394717213),(151,9298276008117555175480),(155,873790146729820294),(156,873792345753075846),(157,873796743799586950),(158,124804368777350),(159,129204361715798),(160,7545972485668694533214476156960818),(161,14905419600110310195234),(162,873793445264703622),(164,1597612),(168,623996742093045890855978008748),(169,1468229558448218118),(173,127008761110663),(174,100067236438150),(175,126455515504774),(176,126456052375686),(184,33798608175557174692189309418885897135233647837218),(186,247605539200120032794440384522),(187,1342130966025822218),(197,1053937981860438154),(198,1053944578930204810),(200,133605830836370),(202,9335174031210683621558),(212,1139544311153205436),(236,73449401725068866288173190),(237,864788446912536720),(240,11585118260682304167978),(244,38689795687281931470635040),(245,36272091640008663909163026),(246,11289920815357093109778),(250,119309226336310),(251,100065759379479),(252,8458366497383761163933457907671071),(253,1089974476467519658),(254,1089973376754573478),(255,282280554205729115229634494482),(261,281385834666009893514430425496248713141091064214732832),(284,96718788228419618550841369),(295,127005875363883),(302,1022577162134501211834077667350),(303,571983612963016467777990164506),(310,6936818046012461760659),(320,1139531665762648237),(324,11745443889),(338,460566589730960073908071964703),(339,1135011022429872284),(344,517286689427102113229253168144778948599834),(360,174243681666147887022663628668531462389792),(362,14794739153262386675778),(368,16711983256),(375,194620672491619),(381,41875732783974895613087122125630079148),(382,16644964585),(386,127007083249801),(389,1486246156249423882),(396,138554371817644),(398,129208119345182),(400,14564352146),(402,125358554235025),(406,1035927981598785670),(411,1135044011537268920),(414,3570137407946571525297204667613210),(415,4612095878431219376150),(416,12470512453668838203410),(417,14228807826),(418,16242073746),(472,40379884637281682335932790688014893082),(474,130872714015394562950258714),(489,1049465722005479594),(490,1693419988129865753),(493,16242229475),(494,16242262243),(509,12618090910408166268950),(522,19940793260981850140194676532354359330),(524,2454431560583041301546289728946210),(525,38690127728653815886839840),(526,302085178237183203214067548182),(527,2434149150677748454006948261855266),(530,69290938346567771455082516362423664666),(532,36574175502958526753611793),(533,76171514204273412019093688),(534,136355080093896),(535,136355549880520),(539,106115556941910),(540,4650209049288385189584888310176015798659407954),(541,869290945887281238),(543,96768768688167),(559,940873120095352198417707663405),(560,4722929499900658057245),(562,14905473674646081077292),(563,4103816255372422590364280939847854039759339552),(567,1121530463808970968),(572,72846340898429289400500397),(573,1053905541636317274),(574,1080994218401956011),(575,601696894284350887331099623488),(576,1585335795760980056),(580,1751961835148230758),(582,1558295504352665629),(584,62480206489913438793579396460169330720),(591,132506923262127),(595,14905523218638552064018),(601,38690127728651067040546842),(604,1139544858761240749),(611,139100905775190),(613,7707932208815982118015435769872444),(615,13724936101522781667380),(616,13724936103172250435636),(621,9335169527061702738093),(622,138548934844507),(623,9298262511619103187123),(624,1135043461848514738),(626,2596457951153937265092541393895456),(627,124523824041339878101090336),(628,188572150276127),(659,1094499511604994134),(660,136355885326525),(666,76473561164692741804105885),(670,233105056022638),(681,14351864145614343323654),(682,4612235519711716311069),(683,14499438098204019736582),(684,14647012050793696149510),(685,14315123789751604543522),(686,2312442300355490579888528234397714),(687,14942159955973048975366),(688,15089733908562725388294),(689,15089887040847405711394),(690,1896046233139953702),(691,316946806270213569963595530272),(692,235853834846240),(693,3547451),(694,316950433269082905973854011442),(695,12483657786),(698,3318037),(699,3514649),(700,3547417),(702,3350811),(703,3416349),(704,1139547611231781084),(707,563010432668467232),(708,116009685147786),(709,14499591230488700059682),(710,4611951758295341195293),(711,14794739135668052885538),(712,6973711533054328791094),(713,237503102533742),(714,102816082608267),(715,10884029392041627942946),(717,6241828893),(718,38690127755702904797544530),(719,869298093920854161),(722,3186995),(723,1053942376617959478),(724,14020088512500852293692),(726,37782289566731082144284704),(728,9335169527058145845419),(731,3547447),(732,11548112178695171801122),(734,3383611),(735,3416379),(738,113643749955257344559865881),(739,11695686131284848214050),(740,80273610948638),(746,3547457),(748,2028448957264014187361744988487686),(749,129205167055014),(750,129758144094347),(751,14942313105852063088706),(752,15052993570294320398402),(753,846779546028163211),(755,3318087),(756,114856992344515368775811132),(757,38690238310039066073366557),(758,2711851),(760,626470506071623299811903905949),(762,38690238463189494574972988),(764,316947410068982056475947171862),(766,3514711),(769,3383643),(770,2842911),(771,3514715),(773,1035908187906162790),(778,68726859456544),(779,1089951383434608754),(781,1080944184179867760),(782,702641815480746077),(785,3449191),(786,3481959),(789,3416427),(790,3481963),(791,2271899778577775211286597128749090),(792,14942425704639981224002),(793,1116972981198831736),(794,1053922586415644778),(795,15705358563),(797,139102985822269),(798,130303873360042),(799,3023201),(800,15200693644016407478328),(801,3416435),(802,3449203),(808,139101174456492),(810,209465556025454),(811,106114683740217),(812,38690127728668661374402586),(815,37178785752499914044407826),(816,7464798320402966266646009641041952),(818,38690238463189494574973020),(819,391851652568793113),(822,132506990280809),(823,36574286084320138514137113),(824,101167352135815),(825,230906032767086),(826,12765709898993713274909),(827,228707009511534),(828,96718788228419618752167965),(832,32039338462675541940101126),(833,9150404751430072582169),(834,1053944579131490442),(838,576529479364337712),(850,684627416971264024),(869,11326598117525976858630),(870,1058448728716075162),(887,38690090862199362336251929),(888,4612231014461546430489),(904,4612095881731566338080),(905,131957033582792),(907,819735405792378934),(909,837749804301860922),(911,864771402066083904),(914,1409110),(916,80273610948698),(918,3383607),(920,86441553801710807428620317),(922,940873120095352194018654511133),(924,133605831188693),(926,133605831123122),(928,9187573055923462799573),(930,16912842876),(932,11812593707),(935,794833976715857056377422086176),(937,1657393389933256752),(938,21270183535849124402519964961644871712),(940,14020088508102268911676),(941,544986136809275417),(944,97318524026966),(945,940931148534693687421135396896),(1047,125359158403266),(1048,131956831797359),(1049,3383583),(1050,2629919),(1051,1445673074652561430),(1052,38690127728653815886774304),(1053,1117024659184681049),(1054,10551947470165694996502),(1055,10552654605132086386710),(1056,316932297167877614730114940942),(1057,103366643826715),(1058,3449209),(1059,3088705),(1061,133606435258599),(1063,38690090862202111517982752),(1064,4464621029224211488785),(1065,4722911482202137493536),(1066,193519952601119),(1067,13872496542763753201752),(1068,2892063),(1069,227057742069870),(1070,3088695),(1071,13023950805777125097546),(1072,38690127778221452690128952),(1073,316949525689166382076667707424),(1074,4722915982503498678304),(1075,576527829895413792),(1076,13023950788182791307290),(1077,4722884455657577693222),(1078,15839617219),(1079,100615380738099),(1080,68727060914280),(1081,4722762817231120449558),(1082,3547423),(1083,3357703773920434716701),(1084,828762948495417479),(1085,131951865233501),(1086,133606502392039),(1087,235304079278190),(1088,157788509519982),(1089,86441553801713007995387935),(1090,86441553801716306798895135),(1091,8855139778499468304443),(1092,129204092354590),(1093,101167351095319),(1094,886420383052296136777274245190),(1095,15704998011),(1096,131956831281259),(1097,10551947470165694996494),(1098,8965991420966902775942),(1099,282280554095039643588122443794),(1100,11437526296992653131814),(1101,132502896615594),(1102,132506923163821),(1103,102816283074587),(1104,139104596893867),(1105,302084875895047835114516561946),(1106,869289846577012881),(1107,1121528814205984944),(1108,1044962122311065775),(1109,1139547611231568050),(1110,139104396075234),(1111,38690238463185095320109088),(1112,1139513522008596634),(1113,80273610948694),(1114,3514721),(1115,2892097),(1116,176480206946336),(1117,3449143),(1118,3121439),(1119,157788509274144),(1120,2596457950851484368180362550312992),(1121,2892123),(1122,138550948356154),(1124,10588980570453130428442),(1125,707150362641645626),(1127,1049465722005487791),(1128,1134987379708313724),(1129,9298028310144627245212),(1130,2028448957264014187371642338213922),(1131,26599578080272879938953242),(1132,1139531664957218976),(1133,1040432131049119914),(1134,36574286084320138514333728),(1135,11474451310337530920992),(1136,11585361489697134043162),(1137,2810167),(1138,1292563883072208918),(1139,16980418780),(1140,3449175),(1141,2810143),(1142,1139516820946133145),(1143,3383639),(1144,3088727),(1145,1292563883072307222),(1146,100065961238662),(1147,869298093920985248),(1148,1139516820342284448),(1149,1116998272918667321),(1150,1040432131183337622),(1151,136345415245854),(1152,136351656386614),(1153,2892119),(1154,3416445),(1155,3514655),(1156,9335169526511208620205),(1157,14315123807345938333762),(1158,134156727894228),(1159,16980418748),(1160,6936818046562217615533),(1161,1121530463809020120),(1162,1139547611231617208),(1163,869297544769192109),(1164,133606032556210),(1165,16309330098),(1166,103366643826827),(1167,3394597262067920928800),(1168,129758144192687),(1169,1085473625686343855),(1170,302075505649895039029792260122),(1171,1139547611231699122),(1172,1094504467595583658),(1173,3416411),(1174,2842967),(1175,1139547611231748312),(1177,139104932995265),(1178,1139543209829310624),(1179,131956831969391),(1180,131957099716638),(1181,127005875364010),(1182,1035891143059628115),(1183,1089997560506671187),(1184,37783175109525811266584605),(1185,6457108103609828458526),(1186,1540278906819895321),(1187,6899906540717149864070),(1188,1053905541636317214),(1189,16309330130),(1190,9150670557827942875312),(1191,131957099716711),(1192,316949526353235657380768178207),(1193,38690127728635671998545934),(1194,16644964481),(1195,16711983288),(1196,842274297670213779),(1197,3481969),(1198,131957100232815),(1199,316949525652259379828475797530),(1200,15772131501),(1201,138554573168812),(1202,16107872400),(1203,3383667),(1205,41376927422660527183644410260121501718),(1206,103366643761203),(1207,9298244509318241452204),(1208,102816149790893),(1210,2596450506284257890822060482232346),(1211,573075883791680383298180594422460832997414),(1212,2028404384168011861222355525255174),(1213,193521630511136),(1214,1135043453391888414),(1215,12215222326),(1216,9335151511563211866284),(1217,119306676412550),(1218,38690090808156164995727385),(1219,133605831155925),(1220,1116976274834137143),(1221,1058449279075868826),(1222,6863008486290155315225),(1223,132506453704898),(1224,3121467),(1225,129207784136843),(1226,13023977843318680387640),(1227,1139543212648317098),(1228,133056679428266),(1229,11744403495),(1230,129205167063215),(1232,864757652734271518),(1233,111830139837875022511693879),(1235,103915594293418),(1236,12685009069),(1238,911200341589544647159532339248),(1239,4612181450124486393898),(1240,4612181450124486377504),(1241,11745411121),(1242,1139544860908855483),(1243,1396207697464320022),(1244,235303676526657),(1245,9150449786876590481433),(1246,8671010170414441029686),(1247,8412710712439907877058),(1248,96768768565387),(1249,864795044787658908),(1250,103366643761299),(1251,10551947455322220896270),(1252,113643749955257344492765209),(1253,136903694680169),(1254,9335174029561080512725),(1255,8486326530506415587462),(1256,1094477526070509718),(1257,1094477526070542490),(1258,139104060383445),(1259,16913006721),(1260,38690127728653815618338848),(1261,69823878671836992849109138),(1262,11745443879),(1263,26599578134303431016529942),(1264,1292603467974246432),(1265,38689020824912057623330838),(1266,10551929440923711389721),(1267,1094498968359362743),(1268,435807789055977979292236079130),(1269,127008761110703),(1270,4612231017211601027128),(1272,1139540462862344379),(1273,1099011915513651410),(1274,139104597278893),(1275,26296202859679909463449614),(1276,38690127728635671998578710),(1277,11806479192865420607517),(1278,4722762847470307508246),(1279,869298094524833945),(1280,157788509241376),(1281,10551803340134145040406),(1282,38690238436164597067767868),(1283,1558314196654440474),(1284,316949525689166382076667363354),(1285,302085178237160657725253959702),(1286,85764121804817),(1287,1099011914909311159),(1289,133606435250346),(1290,38690127728651067040612378),(1291,38690238463186195905740860),(1292,571996607181565380358593503254),(1293,16926990841650492131721238),(1294,130303940485293),(1296,38690127728650516680753178),(1297,11437373169657520209951),(1298,9150670557827942441133),(1299,38690127728648867748921366),(1300,4501501000527582339097),(1301,1139544860908806301),(1302,873796744135131270),(1303,10551929453568162258970),(1304,108203325476542386793103430),(1305,2515308503280075497729613917339700),(1306,1425580),(1307,138555110088899),(1308,8966135548799832473746),(1309,1135039063265132748),(1310,38690127728668661105557529),(1311,8633913996643820191879),(1312,68461732780460491510474417235846168608),(1313,849303339624973870246088081440),(1314,8255094843),(1315,916112505588842249702752272455),(1316,1040432681274695830),(1317,1085473625619144864),(1318,252561531298705554139634548742),(1319,136903694680181),(1320,114852565094406983399596124),(1321,869298094457725081),(1322,8412589092158076698758),(1323,1085495065357689003),(1324,1040455770951762054),(1325,1139544860371943580),(1326,916112505588842238706562064439),(1328,9335079443521531822237),(1329,1441218405574606873),(1331,15369437304),(1332,12766097225604768948250),(1333,15385134060407697850418),(1334,132506990485680),(1335,11437499272096421175334),(1336,132506923581645),(1337,9150675058121249792105),(1338,316950433490448329661231890464),(1339,127558718603366),(1340,1876070),(1341,4722780831629629931542),(1342,1396214294534086678),(1343,71031550045300615363616902),(1344,846779545692643467),(1345,1058449279075721355),(1346,130303738986635),(1347,15385134059856801185842),(1348,1139547611231699154),(1349,1058452027854921882),(1350,1080994218401956017),(1351,1860057022566613051),(1352,1094477526137757862),(1353,1121528813870399654),(1354,435603470956614993527726736786083560226848),(1355,2434178864865468816020628893401122),(1356,13282196222757367775281),(1357,136901546647657),(1358,316945899464992750864917856285),(1359,576527829895446560),(1360,1121502422705299632),(1361,8929061901822569136274),(1362,136905372786914),(1363,63145469824513744225671214537019719712),(1364,136905572950073),(1367,136904701657289),(1368,9187505488733100589209),(1369,111830139842387969665982514),(1370,1139547611231699156),(1371,1121502421899804825),(1373,96718788498638895130804256),(1374,11806479192865622065184),(1375,9335169527061300076717),(1376,576508585757106201),(1377,842273746773524627),(1378,1139540462862180509),(1379,1139539913106366621),(1380,127008761045127),(1381,12617969311018801094687),(1382,38690127755702904797544498),(1383,12886081569),(1384,8966176069101918019757),(1385,15772459234),(1386,12987084357369210339357),(1387,128655343706227),(1388,126451287154774),(1389,1121530462130856089),(1390,1094478076094898330),(1391,1085496717980590253),(1392,6494033124652764766344),(1393,869297544769167533),(1394,133056209191026),(1395,125357279027375),(1396,9335151509363786195138),(1397,1441187618913386528),(1398,68915929924027608517173394),(1399,7545972485668694533214476157222994),(1400,309521886338902306918829916189),(1401,1139544861915447469),(1402,7158129430350789689478),(1403,103375185313602399407587400),(1404,121509726724252),(1405,123616834470152191827386402),(1406,93696068076206599713513494),(1407,10551929453568162258958),(1408,125356138160300),(1409,869298094524833937),(1410,1121530463741853880),(1411,6937292223329169179443062611632150),(1412,8892357570358265905327),(1413,100617059385479),(1414,15975290227836303171606),(1415,1121529913046376658),(1416,1409054),(1417,9335142475223409205418),(1418,76473450479740094625972418),(1419,18943527341843943880276972752645275665),(1420,1094477525197996179),(1421,1139547061408858300),(1422,12886310976),(1423,824256600088977543),(1424,102816283992218),(1425,1116998273120755879),(1426,133606435250342),(1427,1094503917638443174),(1428,129204495949994),(1429,837765749569536138),(1430,34760011924705551143452694),(1431,1139539913509036205),(1432,102816082665626),(1433,100617126535303),(1434,837755298839748666),(1435,16912711773),(1436,1139547611231781052),(1437,8486321992267675230262),(1438,106114751782942),(1439,129207784399023),(1440,1053911039865626654),(1441,127005405601927),(1442,96768768532615),(1443,133606435250206),(1444,58639691477384140665700490),(1445,132503030849566),(1446,14832795804),(1447,9335115476166841483452),(1448,824250548479680542),(1449,596758131813984847204153942163),(1450,108203104102101054196080678),(1451,6789226075725338370219),(1452,130303873360038),(1453,1139516821147680944),(1454,15532708012446477598770),(1455,1139544862318485692),(1456,8892357580804968693905),(1457,127005875372207),(1458,8389369886),(1461,16913465473),(1462,9150454358654328373400),(1463,16644243545),(1464,10201538649),(1465,83571004612638),(1466,1053925882802675799),(1467,1089954680358510679),(1468,1139516820946280621),(1469,869295894964854957),(1470,129204428857483),(1471,1121502422637977753),(1472,9664208929),(1473,11812593703),(1474,129204428857517),(1475,16175112368),(1476,614091105974070521880817033383),(1477,869291496851218592),(1478,9298276032309361516649),(1479,134156727894237),(1480,16644407416),(1481,15771975789),(1482,133056612327590),(1483,1134973634403524694),(1485,132503701938349),(1486,132501956952216),(1487,8412584596256037666991),(1488,132502963740844),(1489,16174817452),(1490,846779546229465235),(1491,9298276039463032807607),(1492,1139543211641372845),(1493,111830139842387969061904471),(1494,139104396091478),(1495,1135043461781430389),(1496,1135043461780963445),(1497,6936818046562217574567),(1498,56826413437437686773571754),(1499,1859756),(1500,8412589090508473712774),(1501,247606446115881701447854997514),(1502,9150404784419448447030),(1503,103367400738063698075312153),(1504,1089995916675768490),(1505,1094478076094898346),(1507,1094477526137757831),(1508,1026921882392559766),(1509,842269899086995622),(1510,103367622207080622914215958),(1511,842270998598623402),(1512,842270998262898835),(1513,842274297670353043),(1514,1040432681274720431),(1515,15237528568874922598422),(1516,4929066279031579917530149782257690),(1517,106115557187614),(1518,126451421405214),(1519,127001244287006),(1520,11437499272096421175318),(1521,11543969816),(1522,15704883306),(1523,846779546028318867),(1524,1026927379212492938),(1525,85765866643483),(1526,100065758928919),(1527,1139547611231748280),(1529,1139516821147631786),(1530,1139544861982597307),(1533,549505682375376928),(1534,85768014356507),(1535,6862891406993494630427),(1536,102264782405655),(1537,15436447846),(1538,11437373169657520111647),(1539,96718788228420168440864793),(1541,16711983320),(1542,316949526759163094098545868832),(1543,869298093920878737),(1544,6826119564422446178474),(1545,1099011913835569335),(1546,869298093786661009),(1548,112736502093620529255030818),(1549,97318524297302),(1551,8389369942),(1552,837770698042949747),(1553,15503999015),(1555,6899789433930282745942),(1556,1058472918575931567),(1559,128452869835063674763231274),(1560,1585337445967945760),(1561,940892767501396916500603691094),(1564,4612095881731566288927),(1566,47282959671323),(1568,1121530463808970936),(1572,4612194984015730008106),(1573,132503030849622),(1575,114852675792889672121368636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076535,get4 s2076535 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076535 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292449d809f14fd 0x149c24283b10fba 0x9fc28287b3054a 0x1e1406683ad004e) (w 0x121c12f87dc854b 0x1f5c06682a50fbe 0x9c37e81150f0a 0x97c60f84e484bf)) (q (w 0x1e1413f85050aa2 0x1f9411f86b3045a 0x1f9c3a886fd022a 0x6fc1da412f825e) (w 0x3342d488c10cd6 0x9fc2828551075a 0x1f8c3c287d7022a 0x4bc37e87510fca))) (q (q (w 0x23840fc412f8fce 0x16f40fcc505019a 0xcf212fc5cb0b9a 0x33412f8abd037e) (w 0x14142a887d7075a 0x4543c287e704fe 0xa960be845284bf 0x2ca212fc25f0df9)) (q (w 0xca45b042f1833e 0x97e12f875085ef 0x994130806303fd 0x6fc38887d683ff) (w 0x1492186c7850fce 0xed40b7866b1726 0x1f5c1d680cd1872 0xca613f85050aa2)))) (q (q (q (w 0x1b62a885e900d9 0x1e143f3830d0651 0x3d4025430d8ea2 0x17342e98905116a) (w 0x9fc28285510b96 0xbd431886268097 0x121c43584010122 0x188c0368b8307a2)) (q (w 0x121c54786730cc6 0x2af41168167009a 0x1f7c625804b0566 0x15443ec87b1061a) (w 0x1e143f3827f0a0a 0x97c3f1812f09c6 0x12e37e848b0ea2 0x174c45a803f0fad))) (q (q (w 0x9fc2a8822d0566 0x12c3f087850fce 0x1f5c042883c809b 0x1e1424287dd1492) (w 0x20cc547806d804e 0x154415a85cb01eb 0x1f8c3c287e704fe 0x3d43c2412f84be)) (q (w 0xc362478c4e81eb 0x14142a88c3d13d1 0xc340df875104fe 0x13409780f50cc6) (w 0x1f9c13f85050aa2 0x1d4412f87e30f0a 0x12e37e804b0fc2 0x1e72026c4111151))))) (q (q (q (q (w 0x45437e404b8096 0x12e3ce804b01eb 0x312c5b189090e49 0x97e1e884b0825f) (w 0x12c3f0812f004d 0xf2c1d389f4825f 0x9f415985d3116a 0x29b427985350db2)) (q (w 0x1c946258bad0946 0x15443c287b3045a 0x2142cd8a7a861b 0x1b645a980bf044e) (w 0x2d3c0aa84c71166 0x2d8c5be8a6d1692 0x1ecc3ed84691896 0xc3401385510f0a))) (q (q (w 0x261c0f983428653 0x134c25e89150976 0x100423b866c8657 0x19cc0a586230e4a) (w 0xcac3f181fd07a2 0x121c31b87850a1e 0x1f7c0138b630fba 0xc342a883290ec2)) (q (w 0x1e7409786fd0fc2 0x149c3a7412f8096 0x11c40cf81a7089e 0x8b40df82b70e4a) (w 0x4fc0de430d8aa2 0x216c24287dd02ae 0x172c18687e30a16 0x1e1411681bf056e)))) (q (q (q (w 0x6da186c0270aa2 0x1f7409fc157027e 0xada194c027090a 0x15442e586530416) (w 0x1e14522885a8417 0x194c23384ee8657 0x104c195860d0c72 0x15443ec87b10fba)) (q (w 0xca4218822d0a26 0xc3409f87e5061a 0x6fc4ec413f804e 0xca61168551061b) (w 0xaa195cb63004d 0x7140e082790b2e 0x188c15b82b307a2 0x216c33985cb0416))) (q (q (w 0x1c8c3ec87dd0826 0x1f942a88027041a 0x82e24187850a1e 0x120c10583290655) (w 0x8b409f87df0a1e 0x12c289879d0f0a 0x99a09fc751025e 0x3342c185bf049e)) (q (w 0x1bf43eb81df00da 0x14ec24287dd17aa 0x139a036c0270f0a 0x219a127c55110b6) (w 0x10c43ec87b108ce 0x154442d86390c1a 0x1e1452287dd0fca 0x1f8c285824e8653)))))) (q (q (q (q (q (w 0x2d8c0df89eb07ae 0x1d443c2806d0652 0x1b628987e5004e 0x120c42d81bf09cd) (w 0x7fa194c5510a1e 0x166401583d10e92 0x1f640e082ad0b16 0x9c3a8820d0e46)) (q (w 0x164c2b5823b047a 0x143c24186730c46 0xca412785510f0a 0x1f9428987dd0416) (w 0xae24187850a1e 0x14c429783c11519 0x2a7441c86d904ee 0x12d40df87df0a1e))) (q (q (w 0x2d8c11289eb07ba 0x120c24585510f0a 0xac01381570fbe 0x1e7409f806d0fbe) (w 0xae3a8812f0096 0x1c94036c4710549 0x2fbc1808712827f 0xc0453041c1922a)) (q (w 0x7fe48a8bef01ce 0x134c49388a11821 0x14cc1d38a9e8417 0x50412a844508ae) (w 0x8e457d82770c9e 0x18ac32182b70566 0xf4454786770b96 0x1c8c3ec820b0fc6)))) (q (q (q (w 0x91c35984e30a26 0x8b40138725061a 0x1e142a8850f0906 0x82e3ef87dd0c6e) (w 0xf744ad804d0931 0x69c15b8b390ba2 0x9c2a881bf0356 0x55c0dd87df0906)) (q (w 0x9c11687250416 0x10041ba89ca809b 0x188c0fe814b12f6 0xf4454786730c1a) (w 0x9c24581c10fc6 0x1f7424187850a1e 0xdd420881e88383 0x2e540df891517de))) (q (q (w 0x1340e0815716c6 0xac09f87df0906 0x15440138751025e 0x133a015c04b0f3a) (w 0x12e27584ef069a 0x13633b862b0891 0x3d4015412f87a2 0xbec251402b8f3a)) (q (w 0x10dc60a8724827f 0x253c40841c18056 0x140c3f741e99122 0x161c3cf41fd8a02) (w 0x13fc3f9420b8f5e 0x95636581ec849f 0xa9641683ad0fe9 0x25ba17dc29712fd))))) (q (q (q (q (w 0xcd4257430d82f2 0xcae0bc80a48653 0x8aa199c1831501 0x540058011026e) (w 0x34a19ec0a50292 0x9ca1a6c5590af6 0xd7e0d68351834a 0x17ca1c1c5030849)) (q (w 0x1941a080d30afa 0x160c4828aa681a7 0xdca1a0c8330c1a 0x121c3c2c50592) (w 0x6fc0a5838d8376 0x4cc03182548723 0x8c40e182b680c7 0x1c245a38bdc84ab))) (q (q (w 0x23cc517439d9272 0x171c14743b18132 0xe561ca89de851f 0x93a1dcc47308a5) (w 0x69c453424f8a06 0x120c3f843d9835a 0x1fdc284882a87e7 0x3044f1424f849e)) (q (w 0x10961be86ac8843 0x13e41ae83010725 0xeb4502439389f6 0x10de0e581b88867) (w 0x1a0c354444182f2 0x26ec35644499312 0x23c35044679312 0x445f4446b97da)))) (q (q (q (w 0xebc4f044738292 0xda41d044b78e62 0x2edc49344c78c0e 0x5400880d8899b) (w 0x1424286881c899f 0x149e284870a89cb 0x153e0c0847108a5 0x15664128469103d)) (q (w 0x18a2bdc00914b1 0x624229457d8406 0x21fc26389f88313 0xebc21044c790ca) (w 0x17f41cb836e8843 0x162e43f886513f2 0x2b922cbc94b100d 0x11cc2274599900e))) (q (q (w 0xa641a845a1976e 0x168e14c8ba886a3 0x442d5c1370449 0xd4458d45c78016) (w 0x243c13880a503e2 0xb9c1e188e686a3 0xd9c04145d785ca 0xeb4348406980d2)) (q (w 0x2d9438743678d3a 0x1b9414688268bd3 0x1b9406087f08bdf 0x29423982748be7) (w 0x188627f87e28c03 0x18ae23984cf04e9 0x18c60668511098d 0x19ae066851113f1))))))) (q (q (q (q (q (q (w 0xca232fc0670cbd 0x77c50a43298a76 0x1a7628287f68d07 0x13f2266c0a50999) (w 0x2643b746cb8846 0x241c4e347218fae 0x1d8616784088e9f 0x23721cac39b0729)) (q (w 0x2c1a28ac51b0a2a 0x1864306887511de 0x146c1ca83c88a37 0x146e1d58a9e872b) (w 0x13943f785070fe5 0x5fe0bf82729093 0x18aa426c0d7184d 0xa5c0bf462b814a))) (q (q (w 0x2c00a801882ff 0x180614c86008033 0x37e003800901bd 0x224641883d712b9) (w 0xa02460c0cd0ec9 0x171a140c2a30782 0x4ec2d543c1814a 0x171e288869c8b57)) (q (w 0x1a7623882a31671 0x9bc48e86710271 0x89c04e8190918f 0x137e26f84fa919b) (w 0x2e3a470c1e51429 0x112e29785310896 0xcf2479c09d0b91 0x1434410493195a2)))) (q (q (q (w 0x13ba0fec1fd0fee 0x252e2a8823506f6 0x253e41385030fe1 0x186a4b4c2971621) (w 0x25ce008800b002a 0x26260f283350961 0x1fa439387b511a9 0x128c0d6896e91ab)) (q (w 0x20841d687ee933f 0x12ec03c84bc934b 0x26ee068855e9357 0x26ea4f0c1ad089d) (w 0x16e412049bb819e 0xcc619885d88b73 0x1b4a2ecc10b0da5 0x6b425149e3875e))) (q (q (w 0x32c18483a493d3 0x35c38f49ef8a1a 0x28460cf8472940b 0x207250fc10b0da1) (w 0x291656b87930a1e 0x297e3f185070fbd 0x11ca532c29f09b5 0x29fe13882750522)) (q (w 0x208440d8933103d 0x2a360eb8bb69503 0x19f2547c29f176d 0x1fd254ec10b0226) (w 0xb02553c81f0a1a 0x2940c84aab8252 0x15342a18826955b 0x1c1c280870e9573))))) (q (q (q (q (w 0x52400a83c095af 0x2a74506867e8783 0x238628588e0941b 0x1bfa2e3c5c71189) (w 0x1d12462c6f50a22 0x20aa54ec56f0a0a 0x1e4a572c50b0a0a 0x2b96572879709fe)) (q (w 0x894338809d026d 0x42c25b4afb844e 0x2c1e1488c14896f 0x14c2293c5270dfd) (w 0x14443c94b298726 0x43c3564b478a12 0x142c3f94b49822a 0x1a825a3cb470f0e))) (q (q (w 0x1d925a9c115023e 0xe525b0c76f0a22 0xdf4045858b06fa 0x545db8aac872b) (w 0x4400587288b17 0x7545f14aad802a 0x2d9e089810f0cf6 0x2da6087810b0d3d)) (q (w 0x2da435081170d8d 0x25ce4018972822f 0x62556c7eb1559 0x47433e40198d26) (w 0x21f208cc1190d3e 0x20b25b4ca13034a 0x1f9a5c1c6c50716 0x1a825c9c6c506fa)))) (q (q (q (w 0x19ea5cac113023a 0x19ee5ca867f021e 0x2925cac37d0d75 0xa845814b9994ce) (w 0xfec475883c9607 0x70609381c09753 0x2eb63cb80cd0fed 0x1ba2093c1271149)) (q (w 0x16363ca882d0b1a 0x209441389ed1045 0x5240058bb8914b 0x216c3204bb98022) (w 0x12e625c89808c83 0x19024c0c29f15e5 0x2cd43c34af38826 0x2f760898018978b))) (q (q (w 0x1632215c9570855 0x1b6a5f4c6e90216 0x19925f7ca03107a 0x13fc3a24bf188b2) (w 0xdf43f04bf78b32 0x2dd43ef4bf98d7e 0x1aac1be87849813 0x1a7c1be86d89823)) (q (w 0x75c4f482c0982b 0x15c17f803493d3 0x15e106846a806b 0xaa0bfc0d702fd) (w 0x24cc53241c18382 0x1c60388ba485ff 0x1cd2235cb671691 0x2e1c4a647358a0a)))))) (q (q (q (q (q (w 0x107e1f1841e929b 0x2eea0bac13102e9 0x142452e4a658262 0xf961f2862e94bb) (w 0x214a317c5091311 0x51c17b48538a92 0x10ce2a1843285ef 0x17c22f5c5430bd5)) (q (w 0x2e1c09f45f1828e 0xac628082b0827f 0xd02097c487025d 0x121451843418a86) (w 0x28c62a58c0c9313 0x1082346c5410d19 0x46c2f544218216 0x17c615185f08bd7))) (q (q (w 0x7e2097c507025d 0xa43d841f98a86 0x11ca5b3c2c50f96 0x30c4af4ba5834a) (w 0x62e0cf818a92bf 0x13fc49586430871 0x1af428786aa8873 0x12ee16684ba9777)) (q (w 0x303632089ed1719 0x1ec260bc2911721 0x30c3f64c1d870e 0x7bc09d4c1f8dc2) (w 0x2d5e5ab826e8277 0x29ca3c2c37b0f09 0x1c1a320c641181a 0x121c40a4b5196a2)))) (q (q (q (w 0x121c40c4c0d903a 0x2b643ef4c259042 0x5460a8894c95b3 0x2292613c48512e5) (w 0x121457946418c82 0x2bce1bd87e6914b 0x1e3247bc29d11ed 0x1b8a615c78f090e)) (q (w 0x1fba616c6e1090e 0x138261ac7ed090e 0xf442b64c378c6e 0x7245c2456d898a) (w 0x30ee0e482bc9873 0x14443f64c3d853a 0x29425e4c3f8f1a 0x26042978bb707da))) (q (q (w 0x1e44242878c9303 0x1c941bd8b909887 0x311e1b583fe988b 0x3136412837b0fc1) (w 0x1bfa627c7850f29 0x25ea628cbfd17d6 0x5e42394c538226 0x315e0528b5698ab)) (q (w 0xd2613cc271805 0x1bda01ac1b90346 0x1a220d1cb4916a6 0x1214305411d823a) (w 0x57c56146898c36 0x2d261d785f882bf 0x2f0c13a8299099d 0x1e7a267c1f10306))))) (q (q (q (q (w 0x3545024c598a1a 0x281637b810b0da6 0x9cc13881ef0271 0x31760f8819098b7) (w 0x317e38d85110e51 0x7a22ecc5d90ded 0x30640254c6188aa 0x133c4cc88489833)) (q (w 0x1392267c04501ae 0xfbc3f58455141e 0x133e02284cf07d2 0x13960c281ef04e9) (w 0x18442ea88450921 0x1eaa248c3cd0c32 0x1e7a4ccc7a70a0e 0x1e7a631c77f0a22))) (q (q (w 0x124443349e393c6 0x46c08a86c68923 0x45438245d98bb2 0xa6c62d4c658f4a) (w 0x2dc4c180b298cf 0x31a608a85c89307 0x28162ec8a0501aa 0x318a634cc690e3d)) (q (w 0xed430c4c6b822a 0x14443f843b5837e 0x4d42584c6d8f22 0x121c3d341358266) (w 0xcd412f4c6f8f4a 0x182c243863484bf 0x31ce2368a2498e3 0x2a5642d85cb1529)))) (q (q (q (w 0x1f9a2f1c5e318b5 0x121c38346218c42 0x1dc2604c758e0a 0x45458e4c7780ea) (w 0x176406b8a0498f3 0x31ae63588c4940b 0x31ee38181150f45 0x98a198c3390661)) (q (w 0x174c2e182b310de 0x21be62a81bc8673 0x7da569c3e915a5 0xa343ac405780ae) (w 0x1b643ef87e10fce 0x31f60c1832c83ef 0xb3c16680171471 0x20e04180b498ff))) (q (q (w 0x19f2233c4670ecd 0xe8233ec1110212 0x20f43028c81819a 0x321608a87a69907) (w 0x321e37f81150f3d 0x2af2644cc850e0d 0x42436d4c8b8baa 0x8dc50c4c8d8dfe)) (q (w 0x1a0e3418bd8991f 0x301e6038089106d 0x1a0a265c22d0995 0x7e2341c2850186) (w 0x2d0438441f98b7e 0x32460e981ba9683 0x29b2472c8e501fd 0xb7457c4c9388d2)))))))) (q (q (q (q (q (q (q (w 0x2be62888c8085bb 0x32562a685510f51 0x2e42641c5111905 0x303c33d4c978a92) (w 0x221c3d44c99820a 0x326e22482b6910f 0x9c20ecc33303b1 0x2bd2195c2730656)) (q (w 0x4e257ac0d701aa 0x2f0c56e804501aa 0x327e06a813c993b 0x225406a813904dd) (w 0x327a0ecc33303b2 0x5fc0084c9f81ae 0x25de11a89769943 0x1c32144c289056d))) (q (q (w 0x4543794ca3822a 0x1af428686b4994b 0x169e2d3876e994f 0x32a656e80451785) (w 0x16a2655c29915a1 0x10fa4c8c2631322 0x16dc15b8219037e 0x16343864cad8baa)) (q (w 0x8b40ef89748b1b 0x25d60ab8a490456 0x21fa657c2230379 0x24cc415474f8e9e) (w 0x15342a188231963 0x32d611387789967 0x12ea65bc1b90009 0x15c37944bb859e)))) (q (q (q (w 0x744002405797da 0x20f45ff4cb9970e 0xa540fd4bff81fe 0x32ec4878c549977) (w 0x5e40d84cbb852a 0x6fc5b180048363 0xf2c1898496997b 0x282189c60d0c72)) (q (w 0x11ba65fc007001e 0x11b44534cc189b2 0x2b402c80fe9987 0x14c07c4059810e) (w 0x21e11a877880a7 0x290629b85cb1481 0x1eac4118cb11051 0x21542a685490a86))) (q (q (w 0x3fc419860d10e6 0x1524659882890ab 0x32ce1fd879e9963 0x4da5e8c1ef17a1) (w 0x8a4113815503de 0x131447889c8998b 0x240c1b84bcd979a 0x332626289c8998f)) (q (w 0x332e28483350cb1 0x308e45d8c230435 0x2c74666c1cd0009 0x1e6c3d18b4f14da) (w 0x12667c9d7192a 0x334e0d08cd19136 0x333e58e8ccf192a 0x333a668c8a119a1))))) (q (q (q (q (w 0x11dc58e4ccf8aa2 0x275c6678c950aa2 0x325619a83a493af 0x2952302c6050749) (w 0x227452ac0110016 0x73452b889a999f 0x33560d0847294af 0x1d8266bc1e50f21)) (q (w 0x11242334cd98846 0x24960f2892488cf 0x1266dc8a90009 0x21b43e24cdd8bb6) (w 0x2b1623b8ac499bf 0x108c3b083ef131d 0x1872237c46f1982 0x52454f83a7158a))) (q (q (w 0x341678ab51092 0x10c400b801305b6 0x1672660ccdf090e 0x1ecc3db84c3066a) (w 0x1f341e885071226 0x12743e28c71125e 0x5c3e08cc108d2 0x2b3c4eb800d0026)) (q (w 0x22e4159449d864e 0x26a400248b984ee 0x2b3c4eb88b9163a 0x2d3c29683a7064e) (w 0x136427d8913045a 0x14b61918c0b131e 0x14b245ccbff0f0d 0x2fbc45c449d893a)))) (q (q (q (w 0x11be237849c8a5b 0x1276234886d169d 0x265c18b81a10a65 0x434603431788ee) (w 0xe04045836e90db 0x1a0e1d986829173 0x5da489c1df0761 0x10c187830b0bda)) (q (w 0x98c64083a50326 0x191c2b5860704ce 0x10e06684b10c92 0x10da0bbc3b30705) (w 0x2b9c0dd419382fa 0xc3e08689e48617 0xe0e0a583cf0815 0x21d4159889f061d))) (q (q (w 0xdca21bc10d0baa 0x29ac33b45ed8bfa 0x227e0be89e08c93 0x27865718c570579) (w 0x6da2cfc2930b3d 0x12862508a6b880e 0x70437e810b0db1 0x70458387248383)) (q (w 0x3d43ce41c1820a 0x44c37e40f58382 0xf2207ac0f50d1e 0xa5c39241c1875a) (w 0x9c2208724960f 0xa6459c4bef8ea2 0x2ffe22b84590fce 0x1c92603c3750799)))))) (q (q (q (q (q (w 0x7240dc4bff97fe 0x32063928c5782f2 0x1c92660c2910e49 0xef454b4ce19736) (w 0x27ec0fb8521045e 0x20e42ea8663038a 0x1f9c280859310b6 0x2ffc0c782990db2)) (q (w 0x1c8c3ec8725160e 0x138c24584a501ea 0x275c3ef848304ee 0x2cfa0fbcc810f3a) (w 0x9c3b681f707ae 0x11642a085f483ef 0x7dc3a843bd8a02 0x1f7c34687e683ef))) (q (q (w 0x6ac49485f59672 0x1d440bc81b9037e 0x7de01381f70e4a 0x2a5e3a88c81004d) (w 0x71c583cbef0d1d 0x1f5c2868a3117ff 0x120c3f2876d01ea 0x7dc54b879d0fbe)) (q (w 0x2a5e0d5899c83ef 0x1d440c289290e4a 0x159a0fbc02703ee 0x3d43f288fb0826) (w 0x71c3ce89d7090a 0x10fc4bb45678f3a 0xa2434785cf1836 0x1f9447d85670826)))) (q (q (q (w 0x1f74242876d01ea 0x1e744eb817903ee 0x10fe013872518ae 0x69c0d5844f0be9) (w 0x5e421f81b9037e 0x18da21fc0270e4a 0x7dc21f872505e2 0x10fc31b81850372)) (q (w 0x24520fbc1f7004e 0x614144443f9562 0x1d440fb87e28acf 0x61458987248beb) (w 0x25de01384a50ea2 0x297c60dc48310b5 0x12944bb8c818fbe 0x9dc0fd497793ae))) (q (q (w 0x248448284570a4a 0x3d41ba81c10c1e 0x1d44013818513ae 0x69c5354921875a) (w 0x13f40fd8725113e 0x12143ee87d71242 0x25dc3f3862110b6 0x9c3a88c81030a)) (q (w 0x23ec11684a513ae 0x1c944d381fa913f 0x24860138751030a 0x148415689cb0929) (w 0x120c22c84fb0986 0x8b44eb89210fbe 0x198c31c879d11f6 0x129431087e7113e))))) (q (q (q (q (w 0x7043eb44958bea 0x3d43f3849506ea 0x17d444f860d13ae 0x148607a8c06892b) (w 0x3d42cdc59b0795 0x17d444f860d13ae 0x272c24d49218db2 0x71c15a828f0336)) (q (w 0x24840708bef0d1e 0x18e424a85130a42 0x8bc44f85cb0c1a 0x1f6411688fb0462) (w 0x94c3b680f50e46 0x17d43ce89d7004e 0x8540c2896c8337 0x159224ac72d1902))) (q (q (w 0xa3c24186730402 0x65c0e287df14be 0x172c15982b70ace 0x1f64070829b092a) (w 0x144c12980f50e46 0x3d4306859a838b 0x12940cd81c50db2 0x1d444eb879d0bea)) (q (w 0x1c920e2c0270eda 0x1db40e284950532 0x12944eb80270ea2 0x6f20e2c19b0bea) (w 0x12a41d0449582b2 0x213436c83b315e2 0x1b3405e87d7092a 0x85424281df0fba)))) (q (q (q (w 0x172c396860310b6 0x126e07a81850ace 0x1f7c2418bff13b1 0x7143f386210936) (w 0x1e742fa84a50336 0x1d443b680f513ae 0x10ec02b419b804e 0x120c07a8554838b)) (q (w 0x2fcc0bc86508877 0x71436c843b0fce 0x9c10a821903be 0x22ec0cd87510eda) (w 0x1f7c28384830ce6 0x8b45718724838b 0x66c0138751038a 0x1d420e2c5f50a9a))) (q (q (w 0x33040fd443b83ee 0x66c0e281850876 0x1d420cdc0270ea2 0x66c0a580270bb6) (w 0x5e43ed8472838b 0x1d44013826f0877 0x1d457681b48937 0x1f6c3d9849b04d6)) (q (w 0x66c0a580270ea2 0x1d43ed832a80eb 0x1f9a03ac0270ea2 0x7143ef82951866) (w 0x120c32a802700ea 0xa543f385010a82 0x7143ef802700ea 0x9dc5ff82b480eb))))))) (q (q (q (q (q (q (w 0x275c2e5879d01ea 0x71c33041b580ea 0x275c07a8bef0d1e 0x183424180750f3a) (w 0x1d4a0dac1b50c72 0x6d43f38b07038e 0x6d631c80750f3a 0x10c40da81f71901)) (q (w 0x1d63a8807513ae 0x52c03a85db0fbd 0x1d601387510336 0x6e20cdc185132d) (w 0x1f8462580270876 0x7440dc402780ea 0x246107809080eb 0xd0a013c0270ea1))) (q (q (w 0x6e20dac35700ee 0x5bc22941c5861a 0xa1439a826508ae 0xddc1bc85e083ef) (w 0xd5e1fd876e841f 0xfea21dca110581 0x126e1be83cd1206 0x25e2230c54308c1)) (q (w 0x5a400d81970412 0x2bc15b8059015a 0x141450b41698206 0x1314332420984fe) (w 0x14243a744ff89fe 0x14862cf80048a0f 0x6e22aac1090cf1 0x191425684c30972)))) (q (q (q (w 0x275c40d867307a2 0x31842678b7908aa 0x874052882307b6 0x9bc5e1861b03be) (w 0x55c4098803138a 0x31540aa87c90bc6 0xa644b944cf9006 0x25ca267c4cf0acb)) (q (w 0x1f242f1459b9352 0x186a2fac59b02aa 0x2eca30dc0d501ae 0x19f44a0462182f2) (w 0x6e422087a9037e 0x1b944018c6113c2 0x5e45e183db1046 0x1c2430d862102ae))) (q (q (w 0x209c2cd81550bea 0x21ba267c973099e 0xaca267c4cf1006 0x20dc159416982d2) (w 0x162431b89e68b37 0x60c0c28a9102ae 0x18864eb86768beb 0x21fa32acc8d0f3d)) (q (w 0x8d43bf46618906 0x30437146658f2a 0x1fc406687908cfb 0x1cd623b894c8d1f) (w 0x2ed23a7c1e51441 0x2b8c0e481790522 0x1db64718be08ea3 0x1f0a3edcb1508dd))))) (q (q (q (q (w 0x110e16382cb0886 0x1b044148ab10d95 0x201c1168233046a 0x291460d46cb8f9a) (w 0x265c4114837903a 0x20541ed8c0d090a 0x16642848aac913f 0x8d446f889891c7)) (q (w 0x2cbc5e08b129133 0x93c5a388e3030a 0x12127c0051092 0x2262424c1bf133a) (w 0xc0c4df48998a6e 0x2512059c0b3016e 0x15402940b791de 0xb7c18084de80a7))) (q (q (w 0xc060f883370e26 0x337a181c1cd0149 0x24dc638848708d2 0xf4456643378c16) (w 0x6f450881ba89bf 0x7bc06e8223128e 0x7be16e853281bb 0x237e5998a111615)) (q (w 0x37610f895701ba 0x1aea471c54d0e11 0x1aea47dc705021e 0x1fb438287dd072a) (w 0x37606e80049207 0x1c2c350849b0df9 0x2506659879c9243 0x251e3f98ab30fdd)))) (q (q (q (w 0x124bbcab30dc5 0x37611180dd0b2a 0x251a0bac45b02e9 0x116e12784af066a) (w 0x12be3d485ef0569 0xc0206bc0d7166d 0x60c49d81bd043a 0x255c52a4301800a)) (q (w 0x60c0de889b043a 0xc0618080050026 0x251e4ab824705c1 0x2924bcc7510009) (w 0x269e4bc8295121e 0x1fec2098c4501e5 0xfa44058baf13d6 0x7c400289e1099e))) (q (q (w 0xafc08289a712f2 0x3cc0e88a3481e7 0x2e7a079c979057a 0x26fe00281d1170e) (w 0x1fec5f284590ad9 0x2edc5cc89eb08aa 0x77c05287450b32 0x26fc00281f1099e)) (q (w 0x25e4079827704d2 0x1142079c9a716d6 0x15b63ff8451830a 0x194c4b384ad07a2) (w 0xe2c3fd8a3509da 0x2f8c1f583ed0816 0x2edc5fb8b911762 0x87412180a50b32)))))) (q (q (q (q (q (w 0x77c5b580f3045a 0x3ce4d3897903e2 0x3cc27182451731 0x245c1e040f392f2) (w 0x3cc2718a67095b 0x3cc2564979848a 0x7a45f88802895b 0x13940d9815117ca)) (q (w 0x203c5d8806f17a6 0xfbc1f48a0f17ee 0x42c01f880282a3 0x270438181d10fd6) (w 0x54409b818304ea 0xeec2d48669116a 0x89413b82930dbe 0x16643de8671044e))) (q (q (w 0x203c48b83e9141e 0x2f541f783ed17ea 0x54640585490eae 0x1d5c0a88b570579) (w 0x5464bc80f3095a 0x200a0d9c1d1170d 0x22a43fd81b3114a 0x15241c58bf7146a)) (q (w 0x202c35c8a0f17ea 0xfbc0a383eb07da 0x90c116897907d2 0xae413744ad82a2) (w 0x143a88b0108e6 0x3ce0798151095a 0x213a0a8cb790781 0x8b426184ad8a92)))) (q (q (q (w 0x90c5b78c9902a2 0x14bc29983a702a2 0xae41e04151921e 0xa842eb82b99602) (w 0x10a20a8c151053e 0x25cc00c8be30d12 0x73c1218137081e 0x5245db81bf03a2)) (q (w 0x5458083c10022 0x5441f684570016 0x10a60e48a1c8033 0x20f200cc1510032) (w 0x21d438687f50116 0x25540a8c3c90c32 0x23e408280f30f2a 0x643f283a70d86))) (q (q (w 0xa7c214853316de 0x2d32272cb790486 0x14cc1b184e50be2 0x72414f84290a5e) (w 0x1c32214c0190fa2 0x10a45c844e581fe 0x23dc5c840198032 0x1f945b781508853)) (q (w 0x10a408281250d86 0x3cc3ca87f5075a 0x54600c882d16d6 0x90c113808514f5) (w 0xeb45f4812b03be 0x1fd40a886e90186 0x1e5400c8b6b105a 0x4ae386810501e6))))) (q (q (q (q (w 0x19c1a484a903d5 0xeb4282895f14ea 0x16345b781eb850a 0x834082812b0252) (w 0x20b43fa81510dd2 0x3cc3ca801916d6 0x4ae12188d28253 0x21a21a4c0f316de)) (q (w 0x8341a48ad503d6 0x20b4142850516d6 0x3cc3ca86e90186 0x7ac085870c83d7) (w 0x1fd40a886e90252 0x41409541298032 0x4641538c0e8257 0x2c4208cc1050256))) (q (q (w 0x24345d7412b821e 0xae421983ef05ce 0x4ac5f18a5304ee 0x23dc6018485176e) (w 0x25cc4f58745020a 0x46447b8ba3176e 0x1c9208cc005020a 0x546242886506f6)) (q (w 0x2c4406689e50e49 0xe2c1e4861910ea 0x54460141eb97c6 0xfac0d988031152) (w 0xeb40f582430782 0x171c2b78745176e 0x645b581290232 0x30da08cc0f3000a)))) (q (q (q (w 0x6e40ab821d02fa 0x5460e481470616 0xeb43608a510d79 0x2e0c1c5883b0cc6) (w 0x2e240f4864110b6 0x5f4116824302a2 0x6e415e8157034a 0x4a45b589a90616)) (q (w 0x51c00c80f30b8e 0x46600281190392 0x6ea0d9c1c916c5 0x13843f941eb8392) (w 0x115c61a863709fe 0x22943f88b8918e6 0x8b4121821d16de 0x1fb43fb81c9028e))) (q (q (w 0x171c0f58b7b0366 0x640948b6b0392 0x26a455041eb81e6 0x30f459b42a78392) (w 0x1ad404581028573 0x19021a4c6ff0fae 0x5f45728b8903d2 0xc2c0dc8151034a)) (q (w 0xae4116824316de 0x4645b581eb0366 0x3cc15380190252 0x224a00cc1c9028e) (w 0x251c1e040f39102 0x2ab2094c019048a 0x1409480190232 0x4662a1870e8033))))))))) (q (q (q (q (q (q (q (q (w 0x92a094c3ad0c61 0x13543a08c41071e 0x23f4002415185ee 0x7ae66c87c88367) (w 0x12e2121c2f50925 0x222c50a424589a6 0x37411442a793f2 0xae60aa800481bb)) (q (w 0x684038442999ba 0x2edc48c443397a2 0x274c0d084ff88e6 0xb344f3458d83e2) (w 0x2f0c0388139027a 0x16362c68adc80e3 0x1e943d5899909bd 0x11ba26fc9d70f4e))) (q (q (w 0xdec42b45a99266 0x173c422894a8baf 0x19a61bd83c88c83 0x8923a8c37b0799) (w 0xa640fe40dd81ba 0x5e45f2422597ca 0x1412782251786 0x1c66548070844b)) (q (w 0x1bfc3cf86550b35 0xfb45d2459b8a6e 0x2f0c14c8aac8cab 0x93c0bc84fe8eaf) (w 0x8942868757000a 0xd32112c1fd049e 0x6c07187190f02 0x2bc056825b0072)))) (q (q (q (w 0x15e4159810300b2 0xdbc2ff85d510ea 0x22c086853713be 0x4360bd81bc81c7) (w 0x3222112c225111d 0x10ea3abcc870a1a 0x1d5c14a8bf3121e 0x9ba3abc88f020a)) (q (w 0x1d5c0fe47bd8876 0x20ee65889d68eaf 0x2b52427c09f11e5 0x151455d48578a86) (w 0x22062a683ca90d3 0xcda0e0c5430381 0x240af4337801a 0x222e29f8cc882bf))) (q (q (w 0x1142189c54d0625 0x2e1c4174893952e 0x23ce4878b4e91a7 0x264247cc51112bd) (w 0x302c26649178a16 0x14fe29f8bcc9233 0x32ba4afc14914a9 0x24cc3ed426b84d6)) (q (w 0x54666c81508fb7 0xe5212fc50d04bd 0x15045f84395821e 0xcc616483308a83) (w 0x1242257c9d7095d 0x140c34144918aa2 0x25e62a58a008d07 0x48a481c8fb1205))))) (q (q (q (q (w 0x152c54a41238236 0xcde00983368a97 0x33522a3c5471149 0x151410448a59816) (w 0xef624183bc8413 0x137a2a0c4830a81 0x72c01a44df98de 0x48e2a88122806b)) (q (w 0x14dc1b7865f09d9 0x13b4011857c8a8b 0x154601c8c051446 0x15f61a6803915fd) (w 0xc6209fc423027d 0x17120a8c8a702a2 0x31643d343198a6e 0x1f0c28787808b8b))) (q (q (w 0x2646521836e8cbf 0x9c44da81b5097d 0xdec2564999852a 0x8b41d38aa7134f) (w 0x134c261875716b6 0x26660fe824f1332 0x27c20c5cae70315 0x243c0c589990caa)) (q (w 0x2fcc14a8271008a 0x14343e2404583fa 0x114447418b8f6e 0x38e1c080e2808b) (w 0x9c24ccc299176d 0x223c2698531036a 0x249c4cc824f03fa 0x223c0fe824f154e)))) (q (q (q (w 0x6d44558aa6836b 0x1bca0dac24f03fa 0x22dc33449a19342 0x14c24dac6f70566) (w 0xfe40a949bf9332 0xfe4033837287f3 0xe4011806280cf 0x28bc6028a23050e)) (q (w 0x21d42db82b315fe 0x403340638baa 0x193c2d2804b03da 0x50c2b1855b0bce) (w 0xadc0b182010516 0x172c6028a230566 0x2642c288331176 0x143437f4001846a))) (q (q (w 0x58c2a2404b8e0e 0xadc1bf828b00cf 0x19742e580010566 0xec447288330bfe) (w 0x14dc060873100c6 0xa3a143c099046a 0x58e100819702c6 0x20cc2e582b3056e)) (q (w 0x2641d888e5145e 0x1b8c0cbc29b1086 0x93c2528537050e 0x94c0fe85130eae) (w 0x8942d38235111e 0x12c0da80450b8a 0x14343e187fd0e66 0x14220862a850f)))))) (q (q (q (q (q (w 0x171444781c30d22 0x70e14387eb008a 0x1d5c29b81970db5 0x223c12981fd0a26) (w 0x6d402285c5046a 0x1c9c11285a70096 0x15420cbc2870fd2 0xacc2e5872d06f6)) (q (w 0x18c32e827104ee 0x8d414387b5032e 0x171411285a7036a 0x223c129804b008a) (w 0x14dc12784a50eae 0xa2c2a24271817a 0x70c2e5837f0566 0x21044fb88330002))) (q (q (w 0x7f4289827115fe 0x3843f487270132 0x65c031865d0bfe 0x6d411a82870f6a) (w 0x1142e282250b4e 0x1d5c44782530096 0x70e29b824f094a 0x172c1bf8067056d)) (q (w 0x28bc14588330002 0x70c2cd83b111ca 0x38403185ff0cba 0x1c9c3da87e9032e) (w 0x8d40258099050e 0x94c0da85a70b8a 0x89429b8045111e 0x144c3ab824f094a)))) (q (q (q (w 0x6112802703fa 0x223a022c28308bd 0x2e2a025c22503e2 0xf6409f40638392) (w 0x116c49f406799b2 0x1ad209fc6490c86 0xf2c1be8b93075a 0x26540e04197879a)) (q (w 0x1c3c378870c836b 0x289a0e1c6a10dfe 0x49447b4225846a 0xa1e11b886084e3) (w 0x1bda145c29b03b1 0x1bfc37a870f0e22 0x4360868684851f 0x1c321bfcca30f59))) (q (q (w 0x19943b243f99342 0x3ce28880f288b7 0x1c2433f823710a1 0x1c14379870d0d42) (w 0x14de14887bc88bf 0x14dc56784410009 0x101c27e4537820a 0x41447b80048a8b)) (q (w 0x39c0d685808aa3 0x166e11a88688b03 0x1bdc38481c70cfd 0x4b405c428f851e) (w 0x169e05e8a688173 0x179e37f85030e1d 0x193e3f5850d0ffd 0x1152332c27f0ea9))))) (q (q (q (q (w 0x1e92226c44d0caa 0x206233fc7a9090a 0x1c12342c827090a 0x9a378c7730132) (w 0x1e2a015c02b0032 0x6e2399c7eb0a22 0x1d5e0be875585e2 0x1ef623889611671)) (q (w 0x12ec5c783e9105d 0x114a3fec24f09a6 0x1ff4447852b114a 0x2ce423889188a57) (w 0x93c44787fd0a56 0x1604266452b8b8e 0x93c2e3852b11ce 0x1e5428887f48a57))) (q (q (w 0x6642ad47fd8a56 0xacc0b385250ec6 0x8fc3864841856a 0x11d429948438d42) (w 0x3272174ca6105d2 0x2c4223ac29b178e 0x24fe4ce88a58396 0x265608282c10345)) (q (w 0x26540d18293022d 0x26540e781a2932b 0x73c5ed82c0932b 0x2b824d0c1050bb2) (w 0x2f9c2e489df8062 0x25a419988a51622 0xcce08289951342 0x12377c3350ddd)))) (q (q (q (w 0x120c3c7445188a2 0x2ff436849958f22 0x26865f587870182 0x1ea475c8eb1171) (w 0x160c2df8be10cae 0x297232bc5851176 0x190c2df807b0c76 0x1ad4119879e8c77)) (q (w 0x2306460876e93c3 0x1c5c0ef80990449 0x1f440c589e70982 0x5c3d9879b0df6) (w 0xb3c00682cd0026 0x2bfc367418b93ae 0x4243724225938e 0x97c40947178e12))) (q (q (w 0x1f8441187f11036 0x125c28c83ca9037 0x17442e9895b116a 0x113a28cc2b713b2) (w 0x257a250c4a30942 0x15a419c45d19352 0x30c45f852d010a 0x1fd41d7827d0a22)) (q (w 0x1e5400c87ad13ae 0x28bc01545698dd2 0x1e5405f85690ef6 0x10ec13940bf8dd2) (w 0x5b40b284008ad3 0x6a61df81a882db 0x22fe3c783d10f19 0x219a4e3cb3b0ee9))))))) (q (q (q (q (q (q (w 0x160448c49f186f6 0x134c21f83929233 0x1e8c46f8004887f 0x1c7e00c871f0032) (w 0xe9246fc0190345 0x1e8c50843a5819a 0x55443749f78376 0x283e1aa80b49403)) (q (w 0x1f7c383830f0d79 0x1f8c18786c0942b 0x239c0524a178e16 0x20145d587d8943b) (w 0x93c1f383e10fd2 0xf9e1bd836c87c3 0x2ebc09083ad134d 0x1a4c3f5880f1016))) (q (q (w 0x290e00c8ace946b 0x4fe127813f0ced 0x205a522c24f10cd 0xe323a8c7dd0ea2) (w 0x251c11580a5199a 0x12e025824e871b 0x121c6c2b90719 0x251c1c6802d10de)) (q (w 0x6ec0bc81dc871b 0x1400c8155037a 0x275c52241dd871a 0xd44407438d8032) (w 0x2b6418185f9075a 0xe340f48c0d186a 0x2f1c338826b04d2 0x2145b7801913ae)))) (q (q (q (w 0x2b645eb85ca84d7 0xadc0c88c0d186a 0x9ac116821f13b2 0x2400c89d7010a) (w 0x2dbc31b81bf0096 0x87c1288cc4843f 0x6ec00680070032 0x243c51a421f82aa)) (q (w 0xcf4134822d0e4a 0x27c58f887913a2 0x87e0bc8155043e 0x87c02083eb1401) (w 0x7740028155037a 0x290c00380090e3e 0xfac052822a83bb 0x8ae42a870a843f))) (q (q (w 0x1c320eec42903b9 0x20a43fa86c3177e 0x8fc5f142698fca 0x237c5b789d904d2) (w 0x110400380090e3e 0x21fc2fe81bb037e 0x12c00c89d703d2 0x176c64882fd0082)) (q (w 0x31740ee800502aa 0xbf402086370012 0x5540ee85db1922 0xc4017426b800a) (w 0x140aa826b013e 0x3314002426b83ba 0x1c006809f048e 0x7a44ec42fd84d6))))) (q (q (q (q (w 0x237c5db822d02b6 0x324406e804b037e 0x5542ed81bb0882 0x77413582fd000a) (w 0x2438f801913ae 0x251c005415b800e 0x554003815b1656 0xbf62fe836e83bb)) (q (w 0x14a0eec1dd0009 0xc9404080b506ba 0x31ec0058ae1034e 0x41452180310bb2) (w 0xc604f8019001a 0x1cd2029c35b141d 0x114c43e85a1033e 0x7740ad85c708d2))) (q (q (w 0x12c0ad8733049e 0x2d659980048103 0x2d21a8c007147d 0x184c4ad8499037e) (w 0x2d600c89d7079a 0x10442098041187d 0x1063fe808118da 0x2d2018c03111bd)) (q (w 0x31b43fe804106f6 0xc401580810a76 0x1632020c1dd04d6 0x7c44f3819100ee) (w 0x6144b0826e80ef 0x1bc06a815f0c56 0x1dc1eb81f11236 0x1ad428186c480df)))) (q (q (q (w 0x2d65b8866e8103 0x403786cd0009 0x6b45db406f83e2 0x1bc09e891d0312) (w 0x1040f8800100ee 0x5f400a406f849e 0x140f980011236 0x1bc0208c5f049e)) (q (w 0x143c22a863482bf 0x520c4c13d0e36 0x171c22984711236 0x57c0c481f30002) (w 0x106127804100de 0x6e422981ab0021 0x12c3998005030e 0x2a02020c06f0082))) (q (q (w 0x12e4eb85490a86 0x1982037c00718f9 0x130c4d3415f8a02 0x150c24788ae830f) (w 0x6b645b88688313 0x9ae5dc8bb71525 0x521c6c0891079 0xf5c4f54429853a)) (q (w 0x143e1be8862891f 0x267215dc2bb173d 0x6840dc461395ce 0x19be5cf82c08cc3) (w 0x6d2338cb9b1741 0x292c58041b58716 0x2e1c584471f970e 0x248419f8c2a8e67)))))) (q (q (q (q (q (w 0x140c2a183ad153e 0x92433880571356 0x10ec082863709e6 0x6421181b90cc2) (w 0x10ee3998b871602 0x40c07f804f0129 0x25659f875e809f 0x702330c1850929)) (q (w 0xdec42b4733916a 0xe9c31c89ac8e6b 0x71c41d8a9f10b6 0x21561c58490901f) (w 0x104c11a8c191461 0x194c3d588050e76 0x306242bc9d710b6 0xab6402873b055a))) (q (q (w 0x2244fc8257042d 0x1eaa43ec5930b6e 0x74433848af856a 0x22de51787e28ce3) (w 0x22be0df81d1115d 0x1fca48ec1c90b31 0x22dc3854921875a 0xf2c30c887512b7)) (q (w 0x643bc883b1242 0x55c04388289243 0x5f40d28c0d114e 0x30c43f940878ebe) (w 0x9fc13285c3116a 0x141441d89210f56 0x6e404385989243 0x21e3af82b30376)))) (q (q (q (w 0x256a4d6c37b0fc5 0x1eac00c8779120e 0x22bc3af4087810e 0x170c2de85cb010e) (w 0x26b4414408784ca 0x1272457c3750b52 0x22bc1e649ad9926 0x55c4ad8778915f)) (q (w 0x201c4d68c0d0376 0x1834457495b8ebe 0x22be13b895b1066 0x256e3af81cd0b31) (w 0x24844158087115e 0x1b2c5ea8778810f 0x32d2365c22d0ebe 0x8b40ef80850422))) (q (q (w 0x13c627885a88423 0x1f34457ca6d11e5 0xc2458b80508f9b 0x3cc5178093012e) (w 0x1c2c3f187f313f2 0x241c40287cb0e76 0x11a440e844710fe 0x256c13d87cd08ae)) (q (w 0x288425982770402 0x14f431689211056 0x3fc3854201810e 0x241c10089d90422) (w 0x8060438a2110fe 0x8043d582ff0b31 0x93c41d89211056 0x120c127880e8403))))) (q (q (q (q (w 0x272c4144211903a 0x25ec273849906ea 0x276411686390c1a 0x120c223c9d70f56) (w 0x94c127881d106e 0x275c0df82011046 0x16640cf81ab08a6 0x6e224cc75f123a)) (q (w 0xaf412485990b62 0x1d7c24c84b304ee 0x121412789211056 0x139e1008823102a) (w 0xaf4116887d0e15 0x1b0412784b304ee 0x126400c877909ce 0x8044118815090a))) (q (q (w 0x1eac0548a1689cf 0x2054242887f120e 0x91c11345b19046 0x1cec45b87788e77) (w 0x27623e5c0ff010a 0x215c1568897047a 0x17c3e5882914e6 0x16c4360870b01fe)) (q (w 0x9e442281df120e 0x19cc510887f04f6 0x121449088050966 0x1eac1008823102a) (w 0x55c41d824f09ce 0x1d7c51787790376 0x93c43f405f8932 0x1e4c41d805f120e)))) (q (q (q (w 0xcf43bc405f8fc6 0x27e404287e30132 0x5bc02f8179049e 0x17e41d875f100e) (w 0x185c10880d71101 0x2f9c41181550d32 0x6f43d584411662 0x6419e85d11136)) (q (w 0x183404280990ef2 0x201c127885b13f2 0xab602f883b0ebe 0xcf449d83db1125) (w 0x27e404280990ef2 0x17c41d875f100e 0xab63f1824f055a 0x111c2cc8ac51045))) (q (q (w 0x1de40dc8019037e 0x26437383a71056 0x27e407d86310252 0x1f8c12787f310b6) (w 0x1d7c02f82ad0f26 0x9c42cc405f9076 0x42c36087ab0dce 0xab63af810f022a)) (q (w 0x111e3c980cd0fe5 0x1d7a069c03901a5 0x111a24cc5991352 0x1d7c2cc84e792e2) (w 0x8422d8c2ad00be 0x1e4c4d8882b05e2 0x208c3d582730d32 0x7340e4819f0396)))))))) (q (q (q (q (q (q (q (w 0x166424c85b1037e 0x1d7c156805f017a 0x69c139844680bf 0x1282108c0bd033e) (w 0x844273444788da 0x3032108c5990ebe 0x2561ed805f012a 0x115c41583ad0cc9)) (q (w 0x8040b7844f113e 0x7443d580950f26 0x14ec29c875f037e 0x208c60683db0422) (w 0x205415687f3090a 0x21c3c9409580be 0x2540dc816f030a 0x30342428823055a))) (q (q (w 0x14ec29c875f102a 0x1662043c21100be 0x1d7c0dc875f02fa 0x20ac47686e6812b) (w 0xeb41d78b770f56 0xc7c53d822b0d96 0x8b445d821b03be 0x26451788e50b0a)) (q (w 0x52c0ab88230ef2 0x25440e81bb0906 0x1d7c3f987e3055a 0x21c108805f0a72) (w 0x166204ac95b010f 0x208c241881d05e2 0x17e02f8087012a 0x1c2a043c11b01f5)))) (q (q (q (w 0x55c053405f80be 0x2565a1800f0376 0x27e420d8257144d 0x87a08dc2ab13ae) (w 0x8060ab88a91796 0x84611f83810a95 0x87e5ea830316c5 0x1d2c0ab89f71275)) (q (w 0x72c58e422b8032 0xe062be80fe855b 0x640e8899f16d9 0x71c08889b088db) (w 0x9fc2658868838f 0x12860ab80dc8933 0x242a265cb2500bd 0x1afa273c3a90756))) (q (q (w 0x15242a686c31266 0x1a9a2bec5430d8a 0x49c5f14599981e 0x7e60fc805e8b63) (w 0x11ca2e8cc990d4d 0x315c0dc8295121e 0xa540e48650852b 0x185e2a68776852b)) (q (w 0x1a8214ac2950009 0x1fc2328c9f9147a 0x15241e646658a9a 0x12e2a6804a8d33) (w 0x2ae2353c5430e89 0x2062360c9d7052a 0x15f44eb46cb8a86 0x642a1877c8afb))))) (q (q (q (q (w 0xfbc05246e793ae 0x150e2a187968e17 0x3fa260c4c100bd 0x15243e8474b8cae) (w 0x1d7e2a687908a93 0x25ca122c24500bd 0x195c1c6454d8a9a 0x195e4eb8089019a)) (q (w 0xbf23b0c7610f81 0x22ac02f4779865e 0x7442a488ae8f27 0x15264eb800512aa) (w 0x25542a48477192d 0x140e4854c8a93 0x1eae4eb85491266 0x129432b8cbb0ebd))) (q (q (w 0x644998617000a 0x29f4455465793ae 0x320c2c2832f1176 0xe9c360875f071a) (w 0x22432b805f01ce 0x24cc00c86170afa 0x152415e8249045a 0x275c3d582c1020a)) (q (w 0x275c2a489330cca 0x275c2a4893311c6 0xa7c499854c8a93 0xa7c64b89d70a92) (w 0x17a2a4c9d70a92 0x15245b5454d9356 0x275c03a80048c2f 0x195e2a48ab880eb)))) (q (q (q (w 0x644d5407580ea 0x248c25184f302f2 0x69445386370342 0x185c32b89d703a2) (w 0x13ce03a800502fa 0x18945aa814b1655 0x5ec29c8be10b66 0x5f402581790a86)) (q (w 0x1b2c2518411045a 0x2240e881a5114e 0x68449182490afa 0x1b9c4eb800500ea) (w 0x17a025c5490c2e 0x12e32b804b09e6 0x46402585490d4d 0x19c4412404b8a92))) (q (q (w 0x305c15a87ac80eb 0x86c0ef826f04ee 0x161441988bb0b96 0x26a45c841198096) (w 0x207c6678824856b 0x1f444058487090a 0x262a279c93b102e 0x35c54f45399326)) (q (w 0x111422b8b1b0bc6 0x207c1e8816d14ca 0x9b431980370a72 0x8b410286250c5a) (w 0x13cc4ec88390a7a 0x6fc0aa881707b6 0x20240dc81bd1276 0x1eb402082530fa2)))))) (q (q (q (q (q (w 0xad45e1805f0032 0xad4139416d8096 0x52c08c84e484db 0x6fc05e816d0ef6) (w 0x4660de826d0372 0x5b60dc81a71721 0xad608c80990fc9 0x17c58d80d71995)) (q (w 0x1fd45e18cc509e6 0xad4042877b0fca 0x2c8c34d81110232 0x315c0e581ab0f5a) (w 0x5b413781bd1722 0x1f4413681b9017a 0x17a06bc70d0096 0x9dc5ec41119632))) (q (q (w 0x2643b381f11262 0x1a0c4fc877f010a 0x304281879d0f46 0x131a08cc04b0766) (w 0x12c1d780c10a1a 0x1b4c37b85d90f3e 0x29ea0b6c7a70f3a 0x278c3b380c10132)) (q (w 0x5b4637822b0f3e 0x1e7436986f70bb2 0x5f4509416d8096 0x12dc3cf426d963a) (w 0x9b4667867e856b 0x9b63d1879b000a 0x12c02089e310c9 0x11160b685d904da)))) (q (q (q (w 0x1b4c22282b50ecd 0xad602586f70f3a 0x4643d787bd0999 0xad41bd87ad0f3e) (w 0x1bdc2ec816d04da 0x4663ce87a30da6 0x2ad45c789871231 0x1b120b6c1fd09a6)) (q (w 0x12136c6bd0a02 0x14bc0d582b592e2 0x7f4222cbb71332 0x4295816d096a) (w 0x138c1248b9882db 0x13365f18b1d098f 0x133462b8441159d 0x1336002810f022a))) (q (q (w 0x2ee2272cb530d59 0xb840d1830b00c6 0x315c2634063820a 0xb841998ace85c3) (w 0x18e266800500c6 0x2b3c29b8c790665 0x2832031c0631236 0x18c55b8b7f039e)) (q (w 0x167c33d4063820a 0x1403181a3022e 0x154409585b080c7 0x68c095c1170cf6) (w 0xc2e4528b6285c3 0x1bdc0ef8749135d 0x270402344c78032 0x131c023cafb02f6))))) (q (q (q (q (w 0x31d44528b010092 0x1bec38786f50616 0x6400280630bb2 0xc2e1708247128e) (w 0x11c00c847f0371 0x21e44a38b010092 0x643cd85d9048e 0x141858115055a)) (q (w 0x64567801905c2 0x15445ee8b10808f 0xc2e56782ad941a 0x229223fc1cf156d) (w 0x11fc263c1cb18f2 0x41400282e10616 0x2d045b28208899b 0x18c37a870f073a))) (q (q (w 0xb84185847f0dee 0x2c02104c105000a 0x26bc0ef873d05ee 0x31d431b81b902de) (w 0x1c3c37a820902a2 0x18c0238c7f0dee 0xb84185847f18f6 0x8262668105000a)) (q (w 0x26ac26a82f71639 0x54663f81510c6e 0x5ac1fa8243083d 0xf14346887112a2) (w 0x26ac26180450a82 0x1d240f08c49079e 0x216c2df89050c72 0x1ea424184590c42)))) (q (q (q (w 0x1c743d7877f02a2 0x82408a8c850ece 0x3d40b684e3099a 0xc2c23f804700c6) (w 0x12c082800505c2 0x11e0e5895e808b 0x7ea031c14b0219 0x9a0a8c9610302)) (q (w 0x17a0b5c02b00ee 0x2dcc38641e19252 0x90e25e805e8413 0x17a170c4bf00bd) (w 0x225402f42f787ae 0xf5e25283dc8617 0xada1eec4b500bd 0x12c1e642b78096))) (q (q (w 0xf2602583c8879b 0x17a1fac4d300bd 0x12c276441f89ae 0x12d602584ee88ff) (w 0xd1225ec04b09d5 0x12c24b4345894a 0x124e0258492892f 0x149225fc04b0a3d)) (q (w 0x12c1e544cd8096 0xf1e02583c68797 0x17a269c04b0a45 0x135402f41f183e2) (w 0x7ce0f9805e89ab 0x254a159c04b0565 0x12941ed44d78096 0x13ae02589fc87b7))))))) (q (q (q (q (q (q (w 0x289a276c04b10c9 0x12c43944ef8096 0x14060258a0889e7 0x17a28fc74100bd) (w 0x12c42d45239096 0x14de02588608a4b 0x19ca29cc04b0b25 0x12c33b45438096)) (q (w 0x1546025887e8a93 0x288229ec04b0a79 0x1ce402f457d8096 0x167e39e805e8b27) (w 0x2b022d8c04b13f1 0x243402f45b38096 0x185e4c3805e8bc7 0xb4211cc04b0471))) (q (q (w 0x129455142d18096 0x199602588668caf 0x21aa339c04b1431 0x129421546778096) (w 0x1a0e2528abe8857 0x17a2cec04b0b39 0x2e9c02f468d924e 0x1386270805e8d4f)) (q (w 0x29ea360c04b153d 0x129426d46cb8096 0x1b9e5e3805e89b7 0x17a39cc4a51761) (w 0x2ce402f473d9786 0x1d2651b805e8e83 0x2c6a3afc04b1309 0x12c4e447ab894a)))) (q (q (q (w 0x1f2e609805e8f7b 0x17a3e6ca3900bd 0x17a3e8c04b17b2 0x12c15847e395a2) (w 0x1fce02588388563 0x17a073c0e700bd 0x7fc02f4805922a 0x6460c8805e83ff)) (q (w 0x9720cac19500bd 0x12c097425d8096 0xe761ce805e825f 0x12da318c04b0c61) (w 0x12c21044b78096 0x146e025851a8843 0x952259c04b0965 0x224402f42558096))) (q (q (w 0x17e602585f8900f 0x7ea1cac04b0729 0x129429341fb894a 0x202e466805e8a4f) (w 0x17a225c44b00bd 0x12c470480f96d2 0x20764f9805e902b 0xbfa411c04b11f1)) (q (w 0x12945b342ff894a 0x10e602584389053 0x19aa19cc04b0671 0x12c5a4466b8096) (w 0x20de02588629057 0x17a41cc98100bd 0x12c436483b98ee 0x215e02589749097))))) (q (q (q (q (w 0x326a0ecc1d900bd 0x327402f485b8096 0xa26025828890c3 0x17a431c04b1959) (w 0x32ac02f469d8d3a 0x219e0258c8e90cb 0x17a32cc04b0cb1 0x12c665486b98fe)) (q (w 0x21c64e9805e90db 0x17a2c5c58b00bd 0x2a2402f4873956a 0x12ee25d805e90f3) (w 0x155243ec92f00bd 0x17d402f45558096 0x1d3e025874e8beb 0x5a233cc04b0cf1))) (q (q (w 0x2c9c02f41698096 0x126e025849a90ff 0x141a21bc04b086d 0x12c0fb45078096) (w 0x136025804c83ef 0x159a448cadd00bd 0x12c07d45678096 0x19a6025866881f7)) (q (w 0x65a094c04b0251 0x2e3c02f41978096 0x227e02589b4912b 0x137a153c04b054d) (w 0x12c0bb44df894a 0x13fc02f417780be 0x16362c6805e89ff 0x93a038c07100bd)))) (q (q (q (w 0x12c481424f894a 0x192602586489153 0x2c4a455c91b00bd 0x2c3c02f48b7894a) (w 0x206e252881a919b 0x17a2c0c58100bd 0x12c28c428b8516 0x106e025841a8a33)) (q (w 0x3ca143c04b050d 0x62c02f40f38096 0x1bbe02586ee8317 0x210223ac47500bd) (w 0x6a402f48418096 0x10fe21f805e8353 0x1d42247c48f00bd 0x12c09f47518096))) (q (q (w 0x12941f0413f894a 0x6d602581b487c3 0x17a134c4a504d1 0x12c28748e19232) (w 0x1de03b805e8a1f 0x29120afc04b02bd 0x21a471c04b094a 0x12c4f840878096)) (q (w 0x1266025849891f3 0x17a025c04b0ca1 0x5b402f41198232 0x116022805e82db) (w 0x17a0a8c4a502a1 0x8d43fe405f82d6 0xfac205416b96c2 0x1e42205c0a5176e)))))) (q (q (q (q (q (w 0x11340f444a5910e 0x47608f811c8ca3 0x24cc0e880671245 0x1c7e0e8871e80cf) (w 0xecc14282b104c9 0x42132c5050186 0xed41e442b18396 0xf4461743b5923e)) (q (w 0xdec3fa45058a7a 0xfce1f987ee910f 0x240e3ba84830eed 0x137e3b381e509bd) (w 0x1c1a486cbc509d9 0x23aa48ac6e30216 0x22da475c9e5066a 0x150a48cc97f02f2))) (q (q (w 0x325248dc3fb11d2 0xa543be491d807a 0x1b3c08586f29243 0x24a60d08cb6924f) (w 0xb8e17183650165 0x25fa0eac1d51555 0x32943b3836591ee 0x23de4938105000a)) (q (w 0xd96493810506c9 0x262a493c1df05c1 0x262c3a342fb85f6 0x2cfc17b8772925f) (w 0x1ddc48184850e8e 0x24c617b8b3e8e8f 0x125a2b4c2930ad1 0x263a49dc5250c72)))) (q (q (q (w 0x107c1f785a310d6 0x14a466688ae8b47 0x3bc195494787ea 0x29641e183030362) (w 0x29400682d910d6 0x168c294841f128e 0x13041fa83ef014a 0x3be27884a2814b)) (q (w 0x12f20d8c9090009 0xa8c26d43038986 0x13c614c87aa883f 0x2b3a294ccd309b5) (w 0x168e0828935064e 0x5c0f583370d81 0x2b142d483a7105e 0x51c2458741049e))) (q (q (w 0x7ae15185a308ee 0x7ac0d84337883e 0xb3c16680a48363 0xa8c19b852f041a) (w 0x33342f840a588ee 0xf0a052c1b1014a 0xb7447941b185b2 0x14cc29783630362)) (q (w 0x7ae14f84770363 0x1e1c3c284b70de9 0xb6610680270da2 0x243216ec0a503d5) (w 0x1bd219bc7950f0a 0x12d21b1cc0514de 0x5ec0dc441f8822 0x18a4048814082f7))))) (q (q (w 0x8c42c785630c96 0x9dc4574091845e 0x1c640488ccd0836 0x144c24587830f12) (w 0x188c2d18477031e 0x50612785430c8a 0x50415acccd0569 0xc5c66f87da8283)) (w 0xc5e23b81470862 0x138c0a082b5117d 0xa0c3db062e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932475),(2,174),(5,15302230151),(8,15302230155),(10,15302230163),(12,1581239),(19,1491030),(20,12618090910408166268998),(21,1523798),(24,12282028065),(26,6457139636505010118790),(31,1585335795895197728),(32,1499259),(33,2474738729894689620683561684582431),(34,1135044010999431201),(35,125356205269137),(37,376370648238951924971885248534),(38,4501501008774590709802),(39,7890565457472423925014783756255249),(40,19948530483311984024567814),(41,7859263322892843270280),(43,12215058455),(44,708186330525489717430808944659),(46,309521584070535900715876286496),(47,15167537238),(49,1053944579131547687),(51,9187564043224099520687),(52,134700644655253),(53,1139543212648267893),(54,139103992930477),(55,1035930730847658123),(56,6936818045460558168178),(58,9150454358104102338672),(59,124257364795506),(60,116010960470195),(61,11585073225236054728730),(64,138548666654744),(65,534854175943384603354314457224),(67,549499633786167325),(72,18582415763158056252849378863348698867189759371536697364152354),(74,1040428282691117195),(81,12215058583),(82,1139543208487002167),(89,4624936620792319960538468557439124),(90,45943645779875041280000025),(91,1860034480363200537),(92,475424591429361582716839133320),(95,86447346525261846580297759),(105,282277532887434866873424109583),(107,1116995523670524024),(109,12483526811),(110,1121499123901980838),(111,12483518599),(113,30907045937989236748581815078237757465),(115,1139547609687883890),(119,9335174032310597943472),(121,4058693556219932827662),(122,704545),(125,549499633785896989),(131,10551947485558790660121),(134,1053944579131547814),(136,842266599142613106),(139,10470228001),(140,105563586183232),(141,2474726338101368112152282130538518),(142,105562780213273),(145,495445991152377885),(147,106114483200145),(148,37782990556528776617132063),(149,12953255969),(151,517972787932512298),(154,1666398940054568995),(155,873790146729820294),(156,873792345753075846),(157,7158178974346951868550),(158,124804368777350),(159,70730646472210499190317106),(160,344407132433988749719888025735695037841463),(161,14905419600110310195234),(162,873793445264703622),(164,1597612),(168,1058448728984494195),(169,1468229558448218118),(173,12550856839),(174,100067236438150),(175,235303877877867),(176,126456052375686),(177,2515266397298923009770605854867484),(180,239478555724302879372056982676053456799775627191435274),(181,837769594503962681),(182,136904902140018),(184,33798608175557174692189309418885897135233647837218),(186,2292182188483658255549408313933834),(187,1032495794575179479080858001434),(189,96768768712843),(191,102815948316811),(195,9039449582255965929504),(196,309521886228307425713168195616),(197,74962034770640997905743982),(198,1053944578930204810),(200,124256760512626),(201,129204361732241),(202,9335174026812368273522),(203,1585405617500774432),(205,9335137998015013806255),(209,12886147105),(212,1139527816330846322),(214,13023964301730452537376),(216,139104060145820),(217,127005875388566),(218,37783396443447392205013017),(224,1585335794418778144),(225,9298275989427467845662),(226,76171219020335034714685615),(227,37783101322549517166567441),(234,869298093786603665),(236,58639839069350577887559794),(237,864788446912536720),(238,16711606407),(240,1062978720179241074),(244,131957100691567),(245,1139543209829310620),(246,11289920815357093109778),(247,1139540461587234972),(248,102816619585650),(249,100617327632498),(250,119309226336310),(251,7708093146761310117780219574329370),(252,126035128894303908177338399),(253,846779546498056307),(254,16913350779),(255,626472923923262529070790058098),(256,69823804853339899001430166),(260,136349643120670),(261,9298023764757114781728),(263,15052993573043837698114),(264,5131994360217860290335429858951193),(271,8892371100398601560239),(274,708156714351824009264122552334),(277,15503646784),(284,11806208973589042167833),(289,134155586650226),(290,76473745650166568704155762),(295,1007731),(298,11806208971389213605905),(302,124825649424647096098873366),(303,111829881547431942942285874),(306,940939013525403961419945697309),(308,12618689922695858905176),(309,1121528813870416044),(310,1135035759159369752),(312,869290946961055897),(320,139101979648157),(323,36876702132790063360565273),(324,11806704430571753766944),(325,76471716269595242729095282),(327,76171181937670411291721758),(330,16980123835),(338,138555109081181),(339,3732416490002581859377728628973594),(342,12953190433),(344,1026918033564770443),(345,1441187618913452064),(346,16174768301),(347,1441187618644951072),(348,12282290311),(349,8412584596256037658785),(360,19109802627393729415829663466138124320),(362,14794739153262386675778),(364,837755300718526519),(366,1139543209829310519),(368,134154512908402),(369,564567458924853888509690454166),(372,626470506071704371203474423965),(375,194620672491619),(376,15772033197),(379,129208120270962),(381,71031291804394381372506166),(382,1932092624492707862),(383,1139543209829310579),(384,9298280512273448853643),(385,1693488158186733624),(386,127007083249801),(389,7158178972145177116786),(390,623994626214584604382704558251),(391,10551929459065653248025),(393,15200626083972870701088),(395,9335174030111171952813),(396,113643565487816607464349721),(398,129208119345182),(400,14564352146),(402,125358554235025),(404,111829918476953285426864178),(405,1026924081684275354),(406,1035927981598785670),(408,2332724718724998253256490438705158),(409,842269347316768798),(411,74960263707531048246525984),(412,8681324441756512924499580899557402),(414,125356607897750),(415,4612095878431219376150),(416,710652844971044124613142872096),(417,14228807826),(418,14161166451),(420,1288113062351732750),(422,1825580289944514897476308764278790),(424,1053944579668435079),(427,103369872709855966212309014),(431,130304678666394),(433,93698613726890970654892070),(434,869294795385126945),(435,138548129538064),(447,136352327729185),(448,26125345419253054536899987026500122338348176130054),(449,127558851780647),(451,188022327369750),(454,86441553675610017862246425),(456,401447),(457,1121530462466408600),(458,495445992628543513),(462,131949046652958),(466,104576584812092059776671775),(472,26296202859679909463449626),(474,3549723765817168727838253348290586),(476,129206374998186),(478,563013732679901244),(480,125356675096748),(483,23623073880),(484,193520221224992),(485,23623073824),(486,23623041056),(489,1049465722005479594),(490,1693419988129865753),(491,15705333875),(492,1121528813870096557),(493,15436898419),(494,134705409581170),(496,24831221861),(498,277331515939561726010775109666),(499,1540297598853333062),(505,131957099716698),(506,139104933027954),(508,1116998272918429726),(509,12618090910408166268950),(517,127005606903974),(522,19940793260981850140194676532354359330),(524,2454431560583041301546289728946210),(525,4501500985682296242208),(526,302085178237183203214067548182),(527,1693481561116835896),(528,409875946682949654),(530,864774697312247872),(532,1026926830597415059),(533,9298280541413661147251),(534,136355080093896),(535,136355549880520),(537,842273747243294867),(539,1072112597870639041122626953241),(540,1032479775976032704315389599826),(541,5050916749138958988341019170283611),(543,626472923923384135057493393522),(544,102816082665617),(545,13356496618756112220227),(546,139104597336251),(547,72846451641924333956604074),(548,1116992773347090489),(549,9335151508811345649778),(550,1925346),(552,129758144512187),(557,9150449853955188408377),(559,74962256289190369471627294),(560,563017031012843549),(562,14905473674646081077292),(563,1116998272919207993),(565,97316979875871),(566,623996742093032378955101233304),(567,1139547611097399488),(569,15302230187),(570,76471716269600192276439154),(572,72846340898429289400500397),(573,1053905541636317274),(574,1080994218401956011),(575,1693419988130136120),(576,1585335795760980056),(580,1751961835148230758),(582,1558295504352665629),(583,1058472918307430514),(584,36876702119267168307052576),(585,1657386792662171752),(586,127005338452103),(587,1657386792662171696),(588,63144820787416098668080573522750431264),(589,4243161012350191083542),(590,9335137998015148130492),(591,132506923262127),(592,9187518983037966016687),(594,8855301948774091194429),(595,14905523218638552064018),(598,4464634533977927385120),(599,792357796324581029851909455904),(601,4501500982933449949210),(602,1693419987324829752),(603,3357703786014794047517),(604,9335151511563211866289),(605,16376160370),(606,1693419988130267192),(607,14020088513050675347548),(608,124258908258418),(611,864788446979432481),(613,129208119771250),(614,14020088513050138345532),(615,1080966727188471920),(616,13724936103172250435636),(617,14020088513050675216444),(618,136905641074802),(619,4501500967538407948302),(621,9335169526508390031475),(622,138548934844507),(623,579425458704555253046377447483),(624,1135043460707270770),(626,105563317084184),(627,14315123812294747291714),(628,188572150276127),(629,396364600662294550),(630,549499633853464608),(631,4501500980734158323734),(632,9335169523759543853171),(633,396334361475235862),(639,97868078997618),(640,36875632109031702491562010),(642,36876480744838482845556778),(643,34760676007461965231529998),(647,302085178237183203214067236889),(650,309522188754829167557834375200),(652,37783101322549516965380128),(653,549499633786265632),(655,9187564043225643262066),(656,106115422724241),(657,129208187412594),(658,27716960366),(659,8255332382),(660,1139547061341233267),(661,16711630971),(662,10552375365456609140758),(666,76473561164692741804105885),(667,4501550553319099531320),(668,28992028782),(670,28455157870),(671,309521584070549423609117614102),(672,4612235521361185693788),(673,28186722414),(674,9187519005030346064039),(675,4501550551669362327608),(676,27918286958),(677,5131994360217860290335979614961696),(678,1099002566376079474),(679,139103993028781),(680,28723593326),(681,14351864145614343323654),(682,11806208973589243486237),(683,14499438098204019736582),(684,9335169524304802873450),(685,14315123789751604543522),(686,2312442300355490579888528234397714),(687,14942159955973048975366),(688,15089733908562725388294),(690,1139542659805175920),(691,96722736381154319414001696),(692,8412584595154713944218),(693,3547451),(694,8707894651362940936298),(695,12483657786),(698,3318037),(699,3514649),(700,3547417),(701,1040455770951762067),(702,4501500982383090155546),(703,3416349),(704,1139547609687761010),(707,563010432668467232),(708,116009685147786),(709,15302230130),(710,102816619380850),(712,6973711533054328791094),(713,124259646742642),(714,102816082608267),(715,15369650290),(716,7121289977152964534296),(717,96718677800160054364004384),(718,4501528034771206946898),(719,124259109585010),(720,129758144528556),(721,139104395567137),(722,3186995),(723,12766097243748724080731),(724,139104932995288),(725,7158165463545855164550),(726,37782289566731082144284704),(728,4501500967538407981078),(729,47833453682713),(731,3547447),(732,2434136759790973803798492227059736),(734,3383611),(735,3416379),(738,128655746359360),(739,16912957563),(740,80273610948638),(744,869298092376334360),(746,3547457),(747,13872496542763753201751),(748,12886179873),(749,129205167055014),(750,129758144094347),(751,14942313105852063088706),(752,15052993570294320398402),(753,134155586928754),(755,16912441374),(756,16912195614),(757,562998336295469085),(758,1932092074401251350),(759,9298239962829606625341),(760,9335137975471669878941),(761,1080949679992332315),(762,56524071293057989585592434),(764,34760011924706101771370518),(766,3514711),(768,1139536062735409306),(769,3383643),(770,10588980587497104424986),(771,3514715),(773,1035908187906162790),(777,1058471269711175855),(778,68726859456544),(779,124259378307186),(781,8855279414832968810608),(782,702641815480746077),(784,228711304478830),(785,3449191),(786,3481959),(789,125356876333212),(790,3481963),(791,111829881506892948957519927),(792,33248854650187263668125727),(793,1116972981198831736),(794,1053922586415644778),(795,15705358563),(797,8458391268877788209022059355234330),(798,130303873360042),(799,3023201),(800,11843354688056887615543),(801,3416435),(802,3449203),(804,4501528034771206815794),(807,15705350267),(808,131956832223343),(810,1941675),(811,6863013045421294633075),(812,4501501000527783804954),(815,128655343706179),(816,1058472918575865991),(818,67077591990304),(819,391851652568793113),(820,1585333595462623264),(821,4058693556219932827670),(822,132506990280809),(823,8412584595155787833504),(824,132504104689839),(825,69823804556050088738611222),(826,12765709898993713274909),(827,517972787932479526),(828,11806208973589243494429),(829,10201727009),(830,8633778846318163386395),(831,1080990367291924544),(832,32039338462675541940101126),(833,9335169523209788039283),(834,1135039062928752751),(836,8855473063568490938479),(838,1139547610090455154),(839,1080966172666748955),(844,193522167382048),(846,9335174026808475754610),(850,684627416971264024),(851,9298276030114566692978),(864,67077592023072),(869,414348759984717846),(870,1058448728716075162),(883,842274297670066290),(887,36574286205931623916429337),(888,1035927976699158551),(901,16443138220),(904,4612095881731566338080),(905,131957033582792),(907,1080949679992610849),(909,837749804301860922),(911,1085473625619161248),(912,100061598179351),(914,1409110),(916,80273610948698),(918,3383607),(920,86441553801710807428620317),(921,1932112965726306336),(922,12987070844371237863453),(924,1135043457082892403),(925,1121496924475826326),(926,846779546565165170),(928,1139547610761625714),(930,16912842876),(931,8855279428574112505910),(932,138555109695602),(933,3914940843157395123115444261830678),(935,36876480744811541320515610),(936,1585403423712133152),(937,1657393389933256752),(938,129204361732266),(939,15772016813),(940,14020088508102268911676),(941,544986136809275417),(943,4464580488031405129753),(944,15570853990),(945,940931148534693687421135396896),(950,12654984380961251581974),(956,1932160244524965910),(969,1139547609016713330),(990,13872496542762007986201),(997,1098993770350174322),(998,8338874179505261527154),(1000,440744437123811430374228590618),(1005,76473745654670720771915970),(1009,8670816494190054449266),(1017,4501500985682296176672),(1022,12483256440),(1026,1139547609419415666),(1027,1080988716816547951),(1029,8338757084265414074482),(1031,129208119828594),(1034,4243246565901516333082),(1037,111834493805477343605424178),(1038,1099007517198532722),(1041,3357703783266283421725),(1044,1540294300586934339),(1045,34759975017706602023329814),(1048,131956831797359),(1049,3383583),(1050,2629919),(1051,36875632109031702491906080),(1052,9335151508811681333362),(1053,124255217016946),(1054,10551947470165694996502),(1055,10552654605132086386710),(1056,528181378281776873853403463729148384788512),(1057,1116976274834137118),(1058,3449209),(1059,3088705),(1060,15772114993),(1061,2398346975798534291481),(1062,842259452384034902),(1063,824242854582894622),(1064,4464621029224211488785),(1065,544999332492279840),(1066,36876702119254523319156761),(1067,38385170492571267055201976971543445530),(1068,2892063),(1069,96723215973969593341706272),(1070,3088695),(1071,13023950805777125097546),(1072,58639839069354975934070898),(1073,1072108970797933207916078432278),(1074,9335110950026084720754),(1075,69823804556050088671256598),(1076,11806479192865622130720),(1077,107214867447922),(1078,4243246583495850123290),(1079,125356876357798),(1080,842273747041992818),(1081,1139547610090733682),(1082,3547423),(1083,3357703773920434716701),(1084,1139547610090717298),(1085,131951865233501),(1086,1139547610493419634),(1087,1058473471284396146),(1088,193521630543904),(1089,86441553801713007995387935),(1090,86441553801716306798895135),(1091,136345482371159),(1092,129204092354590),(1093,113643639274792352479641625),(1094,886420383052296136777274245190),(1095,15704998011),(1096,846779546565034098),(1097,1058470169796796589),(1098,134155587002482),(1099,282280554095039643588122443794),(1100,304569822068571345210478739488),(1101,132502896615594),(1102,132506923163821),(1103,475405548486222123813044486174),(1104,139104596893867),(1105,302084875895047835114516561946),(1106,97318524297246),(1107,1121528814205984944),(1108,126454038642790),(1109,15369388146),(1110,139104396075234),(1111,9335137998562622144688),(1112,1139513522008596634),(1113,80273610948694),(1114,3514721),(1115,9334894774494520754291),(1116,12618117929806504124441),(1117,3449143),(1118,3121439),(1119,8634112156672665083962),(1120,837769589873172507),(1121,2892123),(1122,12483256350),(1123,58639839069355527435075730),(1124,10588980570453130428442),(1125,707150362641645626),(1126,1121520566325100658),(1127,1049465722005487791),(1128,1134987379708313724),(1129,1085489020795371696),(1130,27203930336646697224339496),(1131,26599578080272879938953242),(1132,1139531664957218976),(1133,1040432131049119914),(1134,36574286084320138514333728),(1135,12282167329),(1136,1139547609688113266),(1137,63229301293088),(1138,16926990787607296603275286),(1139,16980418780),(1140,3449175),(1141,299616249482075199291347124249),(1142,1139516820946133145),(1143,3383639),(1144,3088727),(1146,100065961238662),(1147,12214255649),(1148,549505682375368736),(1149,126454038577185),(1150,1040432131183337622),(1151,136345415245854),(1152,136351656386614),(1153,1080992565644091446),(1154,3416445),(1155,3514655),(1156,9335169526511208620205),(1157,14315123807345938333762),(1159,16980418748),(1160,6936818046562217615533),(1161,54102640413455298880331802),(1162,128653330300961),(1163,309521584070553912365539541018),(1164,9334894774494654521398),(1165,36876480744829135721521174),(1166,856691383666142408769810849803),(1167,3394597262067920928800),(1168,869297544634531894),(1169,1085473625686343855),(1170,302092128416821739677337042970),(1171,134154512384051),(1172,12685017261),(1173,3416411),(1174,2842967),(1175,8670816494189987184694),(1176,1058472918575865970),(1177,139104932995265),(1179,131956831969391),(1180,131957099716638),(1181,549501284329029680),(1182,1035891143059628115),(1183,1058448728514502686),(1184,12618437700773613142038),(1185,6457108103609828458526),(1186,1540278906819895321),(1188,1053905541636317214),(1189,13872496536164938293303),(1190,1117025214578606256),(1191,138554572234864),(1195,16711983288),(1196,842274297670213779),(1198,131957100232815),(1199,15302254764),(1200,15772131501),(1201,138554573168812),(1202,16107872400),(1203,3383667),(1204,103916399468574),(1205,41376927422660527183644410260121501718),(1206,103366643761203),(1207,9298244509318241452204),(1208,102816149790893),(1209,16107536496),(1211,7505070956442112107834444316295196),(1212,1292599619414925344),(1214,1135043453391888414),(1215,12215222326),(1217,55616491349509745386061958),(1220,13208413754460270772294),(1222,6863008486290155315225),(1223,132506453704898),(1224,42041297796418856933272514776873041942),(1226,1080992565912526906),(1227,1139543212648317098),(1229,11744403495),(1230,129205167063215),(1232,102265050619931),(1233,111830139837875022511693879),(1234,138554169442397),(1235,4464634533977860276256),(1236,12685009069),(1238,9335137998015148032176),(1241,11745411121),(1243,1396207697464320022),(1244,235303676526657),(1245,122407096840672632358789126),(1246,8671010170414441029686),(1247,1139544861378838715),(1249,864795044787658908),(1250,103366643761299),(1251,8634112154473641828406),(1254,9335174029561080512725),(1255,8486326530506415587462),(1258,139104060383445),(1261,69823878671836992849109138),(1262,11745443879),(1263,53199119357155449502834823),(1264,864774697379110967),(1266,10551929440923711389721),(1268,1085495066498539680),(1269,127008761110703),(1270,4612231017211601027128),(1271,12765628834200420605963),(1274,139104597278893),(1277,11806479192865420607517),(1279,869298094524833945),(1281,10551803340134145040406),(1282,864793943195303969),(1283,1558314196654440474),(1285,302085178237160657725253959702),(1286,10470162465),(1288,15302271147),(1290,10552591536044666003482),(1293,16926990841650492131721238),(1294,139102986330284),(1295,837755296490463263),(1297,11437373169657520209951),(1298,9150670557827942441133),(1300,4501501000527582339097),(1301,1139544860908806301),(1302,873796744135131270),(1303,10551929453568162258970),(1305,2515308503280075497729613917339700),(1309,1135039063265132748),(1312,8356979220859825139916041431220256),(1315,916112505588842249702752272455),(1316,1040432681274695830),(1318,252561531298705554139634548742),(1319,136903694680181),(1323,132506721837229),(1325,1139544860371943580),(1326,111829918476942290041921591),(1328,9335079443521531822237),(1329,1441218405574606873),(1335,11437499272096421175334),(1336,132506923581645),(1339,127558718603366),(1340,1876070),(1342,1396214294534086678),(1343,1026926830463369370),(1345,1058449279075721355),(1346,130303738986635),(1347,15385134059856801185842),(1349,1058452027854921882),(1350,132506386440369),(1351,139103456207037),(1356,13282196222757367775281),(1357,136901546647657),(1358,138550948757627),(1362,136905372786914),(1364,136905572950073),(1366,1409114),(1367,136904701657289),(1368,9187505488733100589209),(1374,11806479192865622065184),(1377,842273746773524627),(1378,1139543211641249949),(1379,1139539913106366621),(1380,127008761045127),(1381,12617969311018801094687),(1383,12886081569),(1385,1925349),(1387,138554169581598),(1388,128658296397910),(1389,1121530462130856089),(1391,1085496717980590253),(1393,869297544769167533),(1396,9335151509363786195138),(1397,1441187618913386528),(1399,7545972485668694533214476157222994),(1401,138546787590233),(1402,58639802126322834567553158),(1403,103375185313602399407587400),(1404,12765561280206010277919),(1405,7158165463548002771082),(1406,93696068076206599713513494),(1407,10551929453568162258958),(1408,125356138160300),(1409,1139516820946133137),(1410,1121530463741853880),(1414,15975290227836303171606),(1416,1409054),(1422,12886310976),(1424,102816283992218),(1428,9335174031757284933784),(1429,837765749569536138),(1430,34760011924705551143452694),(1432,102816082665626),(1434,837755298839748666),(1435,16912711773),(1438,106114751782942),(1439,129207784399023),(1440,1080992561818869790),(1441,127005405601927),(1442,96768768532615),(1445,132503030849566),(1448,1053942929326727198),(1449,10201079841),(1450,108203104102101054196080678),(1452,130303873360038),(1454,15532708012446477598770),(1455,1139544862318485692),(1456,102266796204086),(1457,127005875372207),(1463,16644243545),(1464,10201538649),(1466,1053925882802675799),(1468,1139516820946280621),(1470,129204428857483),(1471,1121502422637977753),(1472,9664208929),(1473,1135043455740772441),(1474,129204428857517),(1475,16175112368),(1478,9298276032309361516649),(1480,16644407416),(1481,138548666663001),(1482,1035911484024758359),(1483,1134973634403524694),(1485,132503701938349),(1486,132501956952216),(1487,8412584596256037666991),(1488,132502963740844),(1492,284753715345052498618726211606),(1493,111830139842387969061904471),(1494,1135009369000501275),(1499,1859756),(1500,15302230183),(1501,1053944577587634200),(1502,9150404784419448447030),(1506,102265051127866),(1508,1026921882392559766),(1511,842270998598623402),(1514,1040432681274720431),(1518,94567663935519),(1519,127001244287006),(1520,11437499272096421175318),(1521,11543969816),(1522,15704883306),(1523,846779546028318867),(1524,76171477058537498595442719),(1526,100065758928919),(1532,131951596798041),(1533,549505682375376928),(1536,102264782405655),(1537,15436447846),(1538,11437373169657520111647),(1540,128653061865561),(1541,16711983320),(1543,869298093920878737),(1544,102264782659642),(1546,85772108242972),(1550,22951780374),(1551,1035913683047768091),(1552,837770698042949747),(1553,15533198965825870381078),(1554,1135035764393869423),(1555,131956831780975),(1556,1058472918575931567),(1557,1053968769125048378),(1558,1053968767111782428),(1562,128658296397914),(1564,129205569708205),(1565,869298094524981421),(1568,1121530463808970936),(1569,1080990366889271354),(1570,16644407385),(1571,886398317425758371105326424087),(1574,136355548889177),(1575,136351924822074),(1576,10469466139),(1577,1585329197147217937),(1579,106115422871725),(1581,58639839069354975732777094),(1583,837749804301860987),(1585,105565599522880),(1586,126456722931745),(1587,626456299680560257235109888134),(1588,864771402066083873),(1589,105565599522849),(1590,131953878589552),(1591,1053968769527701568),(1592,8634112134683976319087),(1594,128658296397854),(1597,15369502753),(1601,27808651527885493341773846),(1603,12885639201),(1604,128655746220065),(1605,15975443353523980730400),(1610,104576584920183399508426778),(1612,869298093920813089),(1615,1022419930287661190),(1616,125356876210315),(1619,128653062004760),(1627,1441962),(1628,16175112385),(1630,15503646769),(1631,10201784459),(1633,9187564045425672847533),(1635,1589819052812451862),(1638,16174686381),(1639,1085496718114963631),(1640,139104597450925),(1643,8855274888140710928435),(1644,136905372786883),(1645,127558852821175),(1647,15839289450),(1648,132503701938262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076535 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5042b1c2b50efd 0x106c3bf414185ba 0x136c278845b04ee 0xad43c6458f88ee) (w 0x168c106858f0282 0x30aa0a0c24f05ba 0x140e68adf12e2 0x16a20a0c3db0282)) (q (w 0x73451280ef15d2 0x51c2438cdf000a 0x27544c740ef88ee 0x19e411a88170b52) (w 0x9f403d85bd0b96 0x307c37087a50f82 0x168c23b814701de 0x3be0a082dd014a))) (q (q (w 0x1b843d2827d1029 0x11ec048458f983e 0x4c40b787e9132e 0x1ec13082350186) (w 0x144c245827d0cf2 0x7941ed85a3031e 0x188c29c856b0baa 0x163c12785430c8a)) (q (w 0x29416e814101de 0x14bc26184de8263 0x20540b78277132e 0x4c43cf80c30e9e) (w 0x93c16e8477041a 0x30e077814107b6 0x25da098c3d10dc5 0x14bc26d84c3062e)))) (q (q (q (w 0x242130c24f08ee 0x106c4cb82350262 0x1b7413082770342 0x163c06186c90da6) (w 0x3bc2a186230c8a 0x122c1ed814103ca 0x2942d1818f0a26 0x1272048c24f05ba)) (q (w 0x2a941ec83d703de 0xaca061c477028e 0x14a2077c4bd108e 0x24605280910186) (w 0x16a2061c23501dd 0x3be2c0886b11a6 0x8344358929115d 0x3334048847704a6))) (q (q (w 0x30c666866c8263 0x168c23b82b50f2a 0x4c416e85630262 0xa640d380ee8187) (w 0x11dc10680c30e82 0x130c66840918122 0x9dc0d840918122 0x24623b80a50122)) (q (w 0x22b2061c4630999 0x2ee2077cb5f151e 0x136446981bb13ea 0x143fd87c1131e) (w 0x73460141318b52 0x4c600281e90262 0x36006801318d1 0x4e381810b0dbd))))) (q (q (q (q (w 0x5061508c990009 0x151a0d8c42710f9 0xc9408e41ef86f6 0xefc272879b0f46) (w 0x45c0a084e5023e 0x47e2618926823b 0x2bda0a0c3d70811 0xdd4332420d866a)) (q (w 0x7d612781f511ee 0xabc0b789dd0429 0x150c45d807b0e9e 0x9860f285490b7e) (w 0x1fdc3fa823713d9 0xb76127808f1236 0x1d82231c6450a85 0x12c2217c2d7085e))) (q (q (w 0x17544b382b304ae 0x20dc30c860d087a 0x13b4334850105a2 0xf5a12bc37b066a) (w 0x9ec0b84477830a 0x9545758abd06f6 0x22d432185cb079a 0x7942da85af0e5a)) (q (w 0x95646183ca82e3 0xebc59b863b0d9d 0x152443683a7166a 0x734135447b849e) (w 0x12f611a82b284d7 0x11de24a84771591 0x30245fc85411725 0x136e19a864889b3)))) (q (q (q (w 0x120c3ac89050a91 0x14a6127891a89bf 0x1ffa22cc4590a09 0xfb41f4848708a2) (w 0xa9e11682a688a3 0x1ffa282ccdb0ca1 0x2b4c32745479476 0x1b042288a788ac7)) (q (w 0x51c58e86930242 0x1fac1d683270ac6 0x165a228c1470e8a 0x1faa03cc8ab00f2) (w 0x74c34981210e22 0x1d1458e8b87037e 0x14228878b028e 0x1a4c09087f288a3))) (q (q (w 0x145c381bf03a6 0x4862b18147163a 0x11440908277121d 0x1ffc2438a768243) (w 0x4841f583e915a6 0xfac1f485048243 0xdec24841218242 0x4843b841d3846a)) (q (w 0xeb43f541218132 0x51c1d388e70e8a 0xdd46058c4487d7 0x13b2282c14708a3) (w 0x14142f185f90242 0xfbc1f48c7b1622 0x51c392856305ce 0xf0a090c7eb07d6)))))) (q (q (q (q (q (w 0xb9448788e70542 0x157a173c12105ce 0x5cc258814300c2 0x11641e884c90506) (w 0x1cac1ef854109be 0x643b881e50f76 0x50e2a186450242 0xf0e0a3845109d9)) (q (w 0xf0c09085210025 0x51c1738745075a 0x1a4c08987028027 0x1d141d683c30026) (w 0x255a009c14705ce 0x1faa1e1c1210492 0x120c2b640138026 0xf7e1f683e9000a))) (q (q (w 0x200c1ef85630025 0x2340a681428027 0x1ae453c8be114de 0x1ce44ab83c3045a) (w 0x1d143b883ad0a82 0x14e42db80790f16 0x200c1738a9d0906 0x48400c81470026)) (q (w 0xfa417285470fd6 0x4e0908cb905ce 0x1c3c2f4827f0eb5 0xdbc47884b480f3) (w 0x1c344218854811b 0x50e42f83ca8243 0x51e41e80cd0c09 0x56c0028b2b0015)))) (q (q (q (w 0x4c03985890142 0x4f45168190829b 0xb341a2814d013e 0x4c158409f80e6) (w 0x6e40bd8472829b 0x5360098005029a 0x21bc2c58ccf0219 0x259401980bb0442)) (q (w 0xc8400382cd029a 0xd141a1835b05be 0x27c65f800500e6 0x295c00840bb8026) (w 0xb7c4b2821f085a 0x18dc0c8414d8026 0x6ec5be8b630446 0x2c427d814d00aa))) (q (q (w 0xd0c1ac83210176 0x32fc0028073068a 0x4c1924055813e 0x2c62f68550813f) (w 0x24ea05dc1150f51 0x1c243878ad71682 0x886579882c829b 0x1fb2111c0130ad1)) (q (w 0xb7e3f882b1890a 0x6f2172c83f0f59 0xb40028b451422 0x1cc02a80a70026) (w 0x1ce274836e80ab 0x1fa43c3804f1215 0xeb41db87b50e4e 0xd2c1b38907175a))))) (q (q (q (q (w 0x1b042a885b10cca 0x51c3b2404f8b8e 0x7945ae42e78ede 0x182c38d83d10a86) (w 0xfa190c63518e2 0x2c0201fc7530c7e 0x276a192c01304e2 0x4c00a43438026)) (q (w 0x460098010802b 0x2ac2005c0130015 0x4c53043458026 0xd66009898e8697) (w 0x2e7a1adc0131601 0x4c5e443678026 0x7fe00981fe8787 0x168219ec0130679))) (q (q (w 0x4c30043df8026 0xfae009862a87d3 0xf021f6c01308e5 0x4c53f43c18026) (w 0xcae009832a87df 0x333a216c0131941 0x4c4af44518026 0x11ce009858a88b3)) (q (w 0x284224ec0130939 0x4c05944c98026 0x13a600987da8167 0xba2282c0131771) (w 0x4c21f42e98026 0x1486009866e887f 0x10a215dc0130575 0x4c30944298026)))) (q (q (q (w 0x11e00980468a8f 0x87a2b1c0131359 0x4c171421f8026 0x4e009826a85c7) (w 0x13fa135c4c305c1 0x288c0ef827502f2 0x6fc5a181d884eb 0x172c15982b704ee)) (q (w 0x105213ac2750e5a 0x137c20d87f3069e 0x280a1a7c483077a 0x42404c8555106a) (w 0xef619787928213 0x13bc2fe81df06de 0x153220ac08f0aa2 0xa5446244ff8c6e))) (q (q (w 0x9c458845558bce 0x1bd462b8b108ad3 0x16261998b808adb 0x162e5528a8d114d) (w 0x163e3d880991839 0x228a2cbc6710e99 0x3340a3841d078a 0x1be43da87b10132)) (q (w 0x197c16482c7058a 0x165e2cb87810862 0xcaa2d0c50d0f69 0x21d414d8a2f017a) (w 0x143c087d30daa 0x51c1d683af0bfe 0x26420e8115070e 0x168437c87b50f62))))))) (q (q (q (q (q (q (w 0xb1c16285970f32 0x2cc428245978592 0x16be00285a38bb6 0x220c5178781017a) (w 0x21d43da85970f86 0x1ec404c83870bfe 0x44c193868a870f 0x330c1ad4387870e)) (q (w 0x9dc2b1459783a2 0x8d415b84bd037e 0xb2c28589a28ac7 0xb1c1d245e78592) (w 0xe1c37c43a58592 0x1be428883a4870f 0xc0e2088302874b 0x17b60dc817d06b5))) (q (q (w 0x118a300c6230a85 0xf9a231c5e70a16 0xe921f3c2c9058a 0x142e28885510c0e) (w 0x52c29585db02d9 0x18944c484050f9e 0x163c04c85fb0162 0xb2c16287b10df2)) (q (w 0x1efc242874d0592 0x132202c3870f8e 0x2cfc3e1844302ea 0xffc258841703c6) (w 0x14f431186450c5a 0xb14129824f0a86 0xc3dc82cb058e 0x1f1c242874d0592)))) (q (q (q (w 0x118c3c04003870e 0x121420283db0006 0xe1c387c70f7e 0x24c43c085110f69) (w 0x16843e1404d8e9a 0x136001824f009a 0xe920bac58f0df1 0x163c3da85f71256)) (q (w 0x24b464a41e38df2 0x1be43da87b10b1e 0x77c36680bd058e 0x191c00189310962) (w 0x120c3e182c90596 0xe1c3e3804d0aa2 0xe3a681e30f02 0xe00185fd02e9))) (q (q (w 0x50a026c0850e75 0x11ca0a1c2c9058e 0xebc3e986d5158a 0x5d63da83a7075a) (w 0x5d40a181150df1 0xc3b480190f32 0x1043b441438f6a 0x50e0a181758006)) (q (w 0x1aba0f1cbb70d4d 0x1da41ba837d15b6 0x185c2f143878006 0x1016285878087ff) (w 0xe1c41b83a7137d 0x1ed416482c707ea 0x45402080770f62 0x1da400c87990df2))))) (q (q (q (q (w 0x13435744178006 0x1f4c1d6850f083a 0x10437c8115082e 0xb2416382c50f62) (w 0x7c43da80190f32 0x228a026c0030ed2 0x2f402087b106f6 0xb1402687cf0b1a)) (q (w 0xc3b482c9058e 0x1363da84050f6a 0x1efc3a6848f0f85 0xc3b484850906) (w 0x13602681430f8e 0xb241658a870a91 0x29243a64143809a 0xdf43e786af048e))) (q (q (w 0x30741b683e7010a 0x1da416482c50f62 0x1c2c39d436d8006 0x22c3e786af070e) (w 0x1ec460e882907ce 0xf6c37c8adf0f6a 0x1f0c24287c7009a 0x1da43df874d090e)) (q (w 0x159c3c043878006 0x89c3da822d074a 0x643cc86f9022a 0x12c40ef80030ed2) (w 0x17dc2ea892b0c86 0xb2416583870bfe 0x121c3e1853b009a 0x1f4a1c3c7bf0e9a)))) (q (q (q (w 0x2cb41d687810336 0x2143da87b1028e 0x1f1c3e1874d070e 0xb1429d8485090e) (w 0x1be408a82c9058e 0xc3b480190f32 0x51e02683db0f7e 0xb1402080b10f61)) (q (w 0x51c00187690592 0x77c311888c858f 0x2140ba81430a86 0x1da416582c5058e) (w 0x50e0a387bf0006 0x27aa0a3ca8318b5 0x17f41b6417587ae 0xb2c0ef84b10c8e))) (q (q (w 0x1360a1804d0592 0xb162ea89b3056d 0x8b416285ff06d9 0x1be408a804d17aa) (w 0x1da40ab80190f32 0x1040a1874d0006 0x4da001c0030ed2 0x13616d859f03e6)) (q (w 0x3343ce837d09e5 0x130c55441378f3e 0x50e32484ef1236 0xb1e07f88350565) (w 0x7c406a8c9f0321 0x64639e82970016 0xf7a164c4cf0f21 0xb2e23488a709e2)))))) (q (q (q (q (q (w 0x1bca16dcb3108b1 0x47400c897d07aa 0x149427686f70ca6 0x1c3435082091452) (w 0x23242964209874e 0x13a1b6c25318a2 0xf321c3c66506f2 0x5c00643a58c32)) (q (w 0xf7e30683cc801b 0x209a1f3c09909e5 0x16b43424405890a 0x14ac332867f1886) (w 0x2141148056882f 0x10761ca80808453 0x1c3a221c61710e5 0x123e6128463872a))) (q (q (w 0x16b415b898d0d55 0x13c60e086190baa 0x2082285c4d506b1 0x121424188191262) (w 0x209c002870f072a 0x24c4002450f804e 0x14f635f84850d76 0x159a287c50f0d89)) (q (w 0x1df45c682350c82 0x163e281894f0f5e 0x167e33f837b0415 0x174c4138c4d0e65) (w 0x167c11a856703a6 0x26ca2cfc0270b1e 0xea451945a18296 0x1f9a2d6c0030756)))) (q (q (q (w 0x178e29d87f708c6 0x138c0548b830799 0x21fc18182428bcf 0x77c0a5800105ee) (w 0x22ec42282170432 0xc0e28484da8487 0x2d0c24a819f08b1 0x9dc3e4800503b2)) (q (w 0x31c0128a4c89b7 0x16c405883790072 0xcd4284852909ae 0xa8c4b945098006) (w 0xb243ae45fb8a5e 0x10fc1dc86368c0b 0xfd42c088951142 0x6fc4b887868773))) (q (q (w 0x14e42ea82b710d2 0x11741db84be887f 0x8bc27d88d50986 0x11421f822d0462) (w 0x24143f7818f0fee 0x1fc221fc16d0a92 0x30d42428b85039a 0x6ac0f0445d8fda)) (q (w 0xd620f0c5ed02fa 0x11740f083f30a3e 0x22841e9460b8f6e 0x21f447083f5112a) (w 0x21ca1e9c1e1087e 0x18dc2378613939a 0x13ea21fc79f087e 0x13c116826f07ba))))) (q (q (q (q (w 0x1fc43a087f70a32 0x6ac0e681a7089e 0x5f45c281bf0396 0x2ab430583d3087e) (w 0x1bfc3cf8c870e42 0xde41bb80050ede 0x11ca027c375004e 0x2af21e9c861052e)) (q (w 0x10d450a443f997a 0x186443a80bd140e 0xb1221ac60d0c06 0x140ab821f045a) (w 0x169c3e54519932a 0x9fc26185191122 0x140c26684bf04ee 0x241430686030c32))) (q (q (w 0x10d42c644bf8c1e 0xeb41158b53097e 0x10d421f8518886b 0x18642ea822b16a6) (w 0xf2c281860d0a4a 0x10d61d6822b16a6 0x14e448285d50931 0xdf424386ad0a92)) (q (w 0x1dc02f8c11172a 0xdd400c86371812 0x2f43e8405f96de 0x7c43f18b2104ee) (w 0x24142ea84991822 0xeb428185490a72 0x10fe5b7837508e6 0x2fe225fcb950fb9)))) (q (q (q (w 0x14662428005113a 0x146421f84250f39 0x140c239805f097e 0x19fa02fc3ad0032) (w 0x18042004425913a 0xa9e153841a8803 0x168a28cc37d0799 0x122d3ca2f017a)) (q (w 0x22f4266460b8ace 0x1c2438b85ef0202 0xc541f24617904e 0x1cdc30b80e90ec6) (w 0x160c482857f0bde 0x1b9441389fb02ce 0x40441985cb095e 0x185c0cc82ab0e12))) (q (q (w 0x40441985cb095e 0x11920b3c7090556 0xc4401e819d0abe 0x3a426680610042) (w 0x241407f86750746 0x173441986030afe 0xf600183b30b96 0x59c01e8849095d)) (q (w 0x209c2f7894f0766 0x1c2421882ab0e6e 0x19a201ec7f10dca 0x217423f406190b2) (w 0x59e4f5800481d3 0x66633b821306e5 0xce20cec42913fd 0x1e42109c3c9116a)))))))) (q (q (q (q (q (q (q (w 0x2413b827f10c2 0xc4600c87a9002e 0x5c00480d518cd 0x80c20c40d5801e) (w 0x11fc25a83ab0752 0x313402082630cd2 0x204c4e782c90fc2 0x16f441287f10e6e)) (q (w 0x22d42e788450b96 0x89c11682b30ba6 0x1c2400c87a9022a 0x25cc0c781b30006) (w 0x2604e81f30012 0x6ce04e81f30e75 0x1ea441383110bdd 0x3c57d43118032))) (q (q (w 0x61a007c01703e6 0x8b429985fb074e 0x5c32a863c802f 0x1ea408a87e1000a) (w 0xc4441287090032 0x25cc0d9800904ee 0x133c002400f801e 0x6cc004800f094a)) (q (w 0x22c21040098032 0x1b9435f87e117f2 0x3e00487090fe2 0x199c25a82f50b59) (w 0x2004412823f0f7a 0x7041e48585108a 0x1f8418788330c1a 0x2edc3464017822a)))) (q (q (q (w 0x1e4411c80170b02 0x7041d3882701aa 0x20cc2e5860d0792 0x3c3f08bf9061e) (w 0x1ea408a80090d7e 0x1c243f8801903e6 0x2b2c0ef83bc8013 0xdd43c88c6d04c6)) (q (w 0x39c4708a2b04ee 0x21ec1d6882707ea 0x160c2df87f1074e 0x28bc365858511d2) (w 0x672007c7e10132 0x1ea435f86e50492 0x3c08a810f0216 0x5e38480090eee))) (q (q (w 0xf9c08981d50d2d 0x12dc37289730852 0x1ddc3f88017189a 0x35638487e10012) (w 0x1ddc3d4811507cd 0x1afc08783e6830f 0x5c626818701aa 0x243bb87090fc2)) (q (w 0x3560018560802f 0x177a0cec00305a9 0xc48541b38006 0x8e600185e083ab) (w 0x155a131c0030aa5 0xc16842d58006 0xbd6001834c85a3 0x5a2187c0031375))))) (q (q (q (q (w 0xc10741698006 0x1460018050841f 0x139a188c0030701 0xc12b43158006) (w 0x296c22285928007 0x95e2b280e707ea 0x1ea42b3847d0511 0x8b4002831b052a)) (q (w 0x18642ea825703fe 0x14bc07383a70792 0x1f2441383f50aca 0x94131884081cf) (w 0xdc406580c709b6 0x2645178aff0dca 0x140c39b8801096e 0x186443a85d5075a))) (q (q (w 0x183c482860d11de 0xcaa0ffc7e10382 0x2f43d482578526 0x12dc51781ff0dca) (w 0x186443a87e11272 0x24c43bb80e70382 0x39c2c38005099e 0x1f842d3870883ff)) (q (w 0x21d40ff858703d2 0x1ddc07381c10c32 0x184a073c005099e 0x7fe31b80450886) (w 0xf20c8c19110e1 0x13ba01ec7090be6 0x3ea08fc537023e 0x94c01540fb8a22)))) (q (q (q (w 0xd36426802a8637 0x3ea1c0c5050815 0x227c38640fb8216 0x264481410b87f2) (w 0x120c37143b39272 0xf964408776877b 0x102e38784990e19 0x104420cc14b16a9)) (q (w 0x5b2214c4fd1842 0x18045aa4465849e 0x126608a87ae88fb 0x130c46e44a58032) (w 0x1c457987cb04ee 0x1ebc47e815b00aa 0x18dc0f8882d0032 0x1e5c353822d000a))) (q (q (w 0x9bc4d481e280ab 0x1e5c0f88005030a 0x1c4113405580aa 0x1baa0f1c1f10dce) (w 0x2e4c1e9808b0842 0x1f5402a82470d8a 0x56c3f387f704a6 0x21c405e85b080ab)) (q (w 0x15411380850bea 0x12be00281f10082 0x30941e989610551 0x12bc37381e317aa) (w 0x643ea800500aa 0x1c3a02ac70f03e2 0x209a02ac055094a 0x3094241800500ce)))))) (q (q (q (q (q (w 0x12a417e42a99042 0x23c14384ef0aa2 0x43c28c4287846e 0x11fa17ec5250c1a) (w 0x1162252c23515fa 0x12be00381551656 0x1641b8801f0621 0x15dc48385fd015e)) (q (w 0x7e0448a230b6a 0x2bc02c801b05e9 0x22d41e6401b8072 0x43c10b85b500b3) (w 0x43c02c42f58112 0xeac254850080b3 0x67425381ed0196 0x15cc2ba85a504c6))) (q (q (w 0x16c1a9807d0ae2 0x2bc05682f9003a 0xe9200ec203021e 0x12d410c801d0af2) (w 0x16432d85b507aa 0xe2c087808905ea 0x1c240668604803b 0xe2c384810f09e6)) (q (w 0x1f60e781ba80b7 0x2a40ac803506b5 0xc9c3844035839e 0x1f401a88fb090a) (w 0x2a408281a30cf6 0xc9201ac005021e 0xbdc3e6407d83a2 0x2b605d87088113)))) (q (q (q (w 0x2be3bf81150de9 0x86205dc4990e1d 0x150c25988bb055e 0x80e1d685f883db) (w 0x15f20a4c1790291 0x52438d8c5f019a 0x5bc260872903be 0x4e42e482cd027a)) (q (w 0x335c3bb4139800a 0xe9c29985e88293 0x67c0d38272855f 0x8b40a58214833f) (w 0x9dc0b782bd036e 0x16d42e1807b04ce 0xc2406a407b83ca 0xe8c010833b0472))) (q (q (w 0x141c2d886590a36 0x862a886070182 0x270a10ac1cd0be1 0x14d429788db0532) (w 0x55c5ac80191142 0xaf61d3854a8473 0x1dfa17cc1790511 0x2b3a184c79f019a)) (q (w 0x2a0e5c1cb0392 0x2b3c63484c713be 0xc4600281050bb2 0x72c5068bdd0ad1) (w 0x41416081cb839e 0xcee50f86f4864b 0x52c19d8c511249 0x8b414e81a1036e))))) (q (q (q (q (w 0x9dc29082c306b6 0x72c00c8365020a 0x43c38641cb800a 0xeb448b429d8d86) (w 0x1aac36280cd03ca 0xcee13b82930542 0xd4e0dd84c90379 0xd42028c14f00a1)) (q (w 0x49c5f2436582b6 0x1c1c48a81130d2a 0xa540fe41139912 0x28bc05e82228717) (w 0x20840e0861910ea 0x1b8c0928113052a 0x1f7c04c87ef0842 0x49638380190eea))) (q (q (w 0x1e3c111c0cd09e5 0x1f7c04c8113024a 0x1fbc38380190eea 0xe9604c833e8747) (w 0xe943c78ae30009 0x9244028be51042 0xe8c1ba837b103e 0x1c1c00c87750226)) (q (w 0x1b2a1d1c7ef0fbe 0x207c5bf86e30182 0xa5409289a506f6 0x1dd43ef80990226) (w 0x4963f787070032 0x1b8a1c5c38b111d 0x26941d7822d11da 0x7940668c830762)))) (q (q (q (w 0xe8c19a81250f1e 0x1f7c04c81130fde 0x49638380190eea 0x16ec14180c30339) (w 0x134a061c2410b72 0xde40618205040e 0x19a41e4816506ee 0x22ec3068be10436)) (q (w 0x160c2c28833120a 0x83c1e640c383ca 0x22d428c4165876e 0x16dc53e82e0833b) (w 0xf244d386190986 0x81e32a81b8840b 0x1e3c37180bd04ad 0x1c1c1c68107145e))) (q (q (w 0x44c0e0861910ea 0x49435e80190eea 0x88a083c7df0fde 0x1af404787ef0226) (w 0x1c1c00c8775024a 0x41c41082950f1e 0x23c27541078fbe 0x49460481068483)) (q (w 0x14c413b84bc820f 0x214c30c84c30baa 0x31c2d84257879a 0x8c01286768507) (w 0xe360f2821a8047 0x10f41e7844d1811 0xcd41cf86c10956 0x180c35986b5049e))))))) (q (q (q (q (q (q (w 0xe8e1e5860d12ce 0x2dbc1fa83a7023a 0x2364272411d8986 0x2a6424943a5820a) (w 0x167431c83d1092e 0x14cc24184570a4a 0x2b1c151862716ea 0xebc1d5869f0366)) (q (w 0x1ad412783350746 0xde41bb86b716e2 0x130c5b783f50d66 0x4765c9811d074a) (w 0x2fe41ba85a916dd 0x4765f18b93023a 0x1acc19a8af90d41 0x14bc32a82728547))) (q (q (w 0x181c1518c1107d2 0x2e4c4368551017a 0x1acc35a824f023a 0x1a8412a8af88547) (w 0x282a12ac4e50d6a 0x33400c812b00ae 0xe9635086b504aa 0x109c125823917c5)) (q (w 0xa542428005097e 0xe942d48c1117f2 0x13dc5c986b10546 0xdd45b7811d09f6) (w 0x1acc35a8335049e 0xa8e4fa8be28473 0x47415183a70471 0x18c435042399726)))) (q (q (q (w 0x2e4c08e82a3074e 0x9121dbc6b30d56 0x24cc54782c11072 0xa8c44a810509ca) (w 0xb062228894848b 0x201c10e8b590a5d 0xb1c2d4879304ee 0x954066832f06d2)) (q (w 0xe9c11686b30d42 0x91416083b70d56 0x8e444a8bb70d6a 0x47427d8b930546) (w 0x64356837516de 0x286c0ef879284ab 0x15c1d280cd065e 0x14ac1d3822d0d42))) (q (q (w 0x13ec15182c10d56 0x2e4c08e8239048a 0x1aa435a837516de 0x21419c411d84aa) (w 0x2be413f8c830c0e 0xc0409d4239819a 0x180c30681968277 0x2f8c59080bd0742)) (q (w 0x139404086b50d66 0x1ac40ee813b0032 0x139435682391822 0x144c0408b6f0032) (w 0x1acc19a811d075a 0x120cbc6a10d6a 0x2f8c125824598ae 0x9565b7837509f6))))) (q (q (q (q (w 0x304412a84c30745 0xeb435983351906 0x1ad40cb8057023a 0x4ac27241978d42) (w 0x17a0cbc19704ab 0x64356843f086a 0x11cc59880048547 0xa8c02b804b017a)) (q (w 0x1acc35081291822 0x1ad41d685130102 0x10d2025c197023a 0x1ad402f8473101e) (w 0xcfa151c197023a 0x1ad415186a100ae 0xbdc21a42a3823a 0x136202fc07700be))) (q (q (w 0x130c26a83590a7a 0x17c358824b09f6 0xeb41518c110096 0x1ad408e85130102) (w 0x9140cb8b6f06ea 0x65c1518c1108e6 0x2444250404b84aa 0xaa02fc02b004e)) (q (w 0x10b4633411d8a9e 0xa8e02f8004832f 0xac013834d032d 0xebc01041978f66) (w 0x4746048197182a 0xe141c486fd03ba 0x93c3ec8723004e 0x12c1be87250fae)))) (q (q (q (w 0x3052010cb9316de 0x4ec590834d08c2 0x144c01387b30056 0x9c392802103ba) (w 0x12c1be824f16de 0x3d41be804a8043 0xfd416040218042 0xac39285810603)) (q (w 0xacc05580fe870b 0xa340bb85cd0b06 0x1bf40ee83d3182a 0x643ce87b301ea) (w 0x7c43928b21017a 0xe145c9802b004e 0x12c1be87d716de 0xc0447040218042))) (q (q (w 0x1402f8ad88157 0x17e0158299023a 0xac3928179179d 0x77402f813b000a) (w 0x9c01587b30e4a 0x840258b6f06fa 0x842025c8e30043 0x9a437b81c30412)) (q (w 0x93c2a885fd0042 0xa1c1ab405f8116 0x15442fe826900ae 0xfec3fa4209849e) (w 0x23dc04782870423 0xac02581a30032 0x93c2a885fd0042 0x8fc15e87e6850f)))))) (q (q (q (q (q (w 0x1f5c3ce858709da 0xe40b4428d8fca 0x1fd41a4823f13ca 0xfec4a087270dfe) (w 0x190c1f0805f0042 0x17f429285cb0a92 0xa342a88577120e 0x17e010824f0032)) (q (w 0x8402f8209004d 0xa5416e88f680bf 0x17c07a81a30032 0x13b202fc021050e) (w 0xeb42564209857a 0x1b62143c7e7172e 0x1bf40ad8421032e 0x1215ec7d70056))) (q (q (w 0x2b641eb81bf0402 0x130c2ea8b5f056e 0xf2425682770c32 0x65c36c83af0eb6) (w 0xa1c15e815b010a 0x12443f0802b0fae 0x14ec00c879d047e 0x130c19441978fca)) (q (w 0x1ba44588a2b03be 0xb9405e83a7054a 0x279432185f91056 0x17fc2fb808b10ea) (w 0x643fa82690e1a 0x806010805f032e 0xcd42fc83a71321 0x21d42bc8168850f)))) (q (q (q (w 0x13cc30c80c90baa 0xf5c0b342bd8a32 0x1bfc15e878682cf 0xa1c16ec7270fd2) (w 0x4dc3bf4301847e 0x6418081378dee 0x17613f805c8603 0x8fc24d87870fee)) (q (w 0xc0409b83298042 0x2c42180c0190042 0xfc400183a7158a 0x6437b86ed0a76) (w 0x1bfc19a88230d8e 0xf6c4568c748007 0x17438740038006 0x48411f87090006))) (q (q (w 0x6429d8c010dee 0x65c10083010116 0x114a001c02100be 0x11a4193849f03b6) (w 0x640b3805d8596 0xf6c4568c3482cf 0x124414387f102ce 0x59e29d8021047e)) (q (w 0x141ed819b0cfd 0x640b3822b18de 0x804010805f032e 0x6c4f241678006) (w 0x197443a85790692 0x1bfc3fb888b0bd6 0x8411f849b0e4e 0x1e7c10187ae8337))))) (q (q (q (q (w 0x65c00c81670336 0x94c100802100be 0x2b0c4a141678006 0x56c1298b51000a) (w 0x1741ed88ac83b7 0x25f42f484ac80bb 0x1c2411f81db00ba 0x21404586f70242)) (q (w 0x65c00c853b02ce 0xc100802100be 0x77c23382f48007 0x2f43ca88b1052a) (w 0x1ba41528a2f107a 0x17fc25b85f910ea 0x1dec134870d011e 0xc01380210fea))) (q (q (w 0xf5c3398c348243 0x1fc415e878700ba 0x1c9c3f486ff0ede 0x12441558027050e) (w 0x94c0cd41678a76 0x8422481670652 0x1d920b3c057004e 0x17e406683ad1242)) (q (w 0x119c379876f11d6 0x65e02b8027046e 0xf8c17387190039 0x23ac0468399019a) (w 0x23619a85f91056 0x1e1c5f0819d0b69 0xfea046c08d0ede 0x1bcc37f86f50eda)))) (q (q (q (w 0x20ac00e408d811a 0x1e7c38e87670f42 0x203400e419b8dee 0x14fc3be82018e86) (w 0x6c57f42699056 0x21d42bc83bb145e 0x222c262865d095a 0x9a4393876f0fee)) (q (w 0x1bfc4be86ee8037 0x66c14a801b0de6 0x59c0cb808d04a6 0x17c29d802100ae) (w 0xe0908003004e 0x174a00dc2ff12fd 0xa046c563033a 0x2182001c05f006a))) (q (q (w 0x104146405f8536 0x5a2090c0190042 0x8fc1044167847e 0x8438686f70386) (w 0x1fd40b3879e832f 0x172c01c87270fd2 0x16c41ca8577120e 0x22c2a8852509ae)) (q (w 0x640108041032e 0x6b40e041218242 0x22c111879482cf 0x16320cdc70d0fea) (w 0x67603b815b193e 0x22c21086e90336 0x66e3fa87e50e1a 0x6437b808b026d))))))))) (q (q (q (q (q (q (q (q (w 0x94410f41ad8056 0x9a6002821f8032 0x16e384808b00b5 0x84248802b04d2) (w 0x1fc2146c53b047e 0x84248828d04d2 0x298a146c53b047e 0x146413b86190baa)) (q (w 0x88a15ec323093a 0xaf463a8c2b0116 0x8fc248802b00b6 0xaf461a42cb8a76) (w 0xac14682cb0fe2 0x14ec11f80210922 0x6d42088522851b 0xfdc66342cb847e))) (q (q (w 0x1e5c0da81c105cf 0x88c03c42f58f1a 0xbd611f802b05ea 0xac04580791801) (w 0x16c13482f480f3 0x14ec11f84910056 0x66c0d6828d00f2 0xb7401080030242)) (q (w 0x6b411f828d00f2 0x84090819b0056 0xcbc3e5405b8006 0x12b428080798986) (w 0x1d6a060c3af0182 0x21843f38277075a 0x8fc06086d900be 0x643ce87d70dfa)))) (q (q (q (w 0x1ef2060c077059e 0x17fc32e88b900f2 0x1e611f81f1086e 0x76c3ad827700e1) (w 0x17c36382bd075e 0x1c603c839d02b6 0x17ac13b88610d8d 0x1c42f4870f0eb6)) (q (w 0xb3c11f80790dfe 0x14ec0ad80c100ee 0x6440c28c6e80e3 0x1c408c822b000a) (w 0x4840cd801900b6 0x34a02dc0210006 0x2794081825b01ca 0x12b432e834710ea))) (q (q (w 0x2074261847f016a 0x22c11f80e3065e 0x1d6c28b89a680e3 0x106a03cc23f0a2a) (w 0x1e427685370a3a 0x107c2914079847e 0x22c41e8585108a 0xfdc42284b4816b)) (q (w 0x16e46f805a8183 0x1fda069c7fd0cc9 0xc741ca80710412 0x16c2038c02100f2) (w 0xaac1048197175a 0x8401380790892 0x142071c05b00ae 0x2bfc3af80c9018a))))) (q (q (q (q (w 0x25e42098851145e 0xe543f887270f0e 0x171c5b088c5011a 0xc03888a901c6) (w 0x16c013844901a6 0xe5438640518042 0x16c01380718fea 0x3160108664811b)) (q (w 0x34e04782f710cd 0x194c2db825d042d 0x104c63640e38cba 0xc6425a84c301de) (w 0x1e1c06988a901c6 0x171c0108555072a 0x19ca069c237011e 0x34c5b040e385ee))) (q (q (w 0x14404680c518c6 0x14602d80270006 0x146028888f0189 0x52c1fe84cb102d) (w 0x23606688d711ca 0x174c47285a110b5 0x143868059019a 0x1fd43bd8795011e)) (q (w 0x16c22480270042 0x76070801c81a7 0x1c643c482d90dea 0x1a3c0c340e18eca) (w 0x24423940e58e12 0x88c379870f0123 0xaac07080e502ce 0x8401380d30922)))) (q (q (q (w 0xc028853b0892 0x15c16e805b00ae 0x16c22480270042 0x183419780b681a7) (w 0x156205bc3c9040a 0xa8434d853318a6 0xf241d382a51606 0x20cc374822d0c1a)) (q (w 0x10c441e8421011a 0x1e54047870d0fea 0x236013877b0f5a 0x1dbc3b282230de5) (w 0x1dca090c23701df 0x2d42c286670182 0x1d94379883d019a 0x253205ac1210ede))) (q (q (w 0xff43af40c188d2 0x1c14120819187ee 0x4840708223063a 0x1fb20cbc027016a) (w 0x1bfc2d980e30322 0x15c09080b5032e 0x8404680270042 0x34c028805b0006)) (q (w 0x1e54111870c811b 0x2b145db40b58fea 0x31d42f486c70ce6 0x38411183af1272) (w 0x3861d3812101de 0x19cc04888cf08d9 0xfcc61a800503a2 0x3bc05b80e10f3e)))))) (q (q (q (q (q (w 0x8402b80b50242 0x14402d80270006 0x1bca028c08d01a6 0x12046c76f072a) (w 0x12048c45f127e 0x2444bc80b58b4e 0x2342f182bd01c6 0x15c038807911f2)) (q (w 0x14401380030042 0x182a048c05b0892 0x112438680590ba6 0x704173877281a7) (w 0xaf43be82cb036a 0x1244013876f0eee 0x7042f340e18a76 0xe72077c5d3116a))) (q (q (w 0x3bc41982bd0b4e 0x9c00285670b96 0xf54197826a8243 0x10dc2ff865d128a) (w 0x1fdc2f5801f03be 0x1c9c37f87f1057a 0x34c24880e10242 0x9c001802100ae)) (q (w 0x16c224805104a6 0x85a048c0910a76 0xe9c0ef8a410e5a 0x23e405b85e30002) (w 0x15c038808d00f2 0x112401380030042 0x862000c09100b6 0x174c2da885b0b42)))) (q (q (q (w 0x1dec386800500b2 0x16602b84490042 0x564017830505d1 0xbe14d828b0352) (w 0xa2420881bf0619 0x1df407781b510b6 0x143678773005e 0x1dd44818421090e)) (q (w 0x843b5876f0de6 0x28c02b80030892 0x144048800100b2 0x804387407180b6) (w 0xeb41d7825700f3 0x9c05b83a704a6 0x34e1d38256811b 0x2cdc13a80bd09e5))) (q (q (w 0x1bfc61a800501a6 0x1c405b808d0f6e 0xc010805700b2 0x16c2248051004e) (w 0x70a000c0010122 0x1202cc6f7052a 0xe543cf80718a8e 0x14402d802700b2)) (q (w 0x24843b3408d8002 0x41ca80588123 0x16602d802700a2 0xe2c14a82fd0385) (w 0x9c04680590f3e 0x166000805100b6 0x70430c88750169 0x1eb414a882d0e1a))))) (q (q (q (q (w 0x24ba046c0270ef6 0x1b3c4f28293017a 0x1bcc30c842110ea 0x1d9c04881c100ae) (w 0x14402d80270042 0x7437b40918002 0x8dc38e87a10232 0x94c0028547003b)) (q (w 0xc010808d0122 0x236000805100b6 0x1d9c48186710009 0x120c03a80048123) (w 0x1e203ac7ad103e 0xeb41d7801d052a 0x23c03a8237016e 0xc010808d0122))) (q (q (w 0x144129805b004e 0x2bd200ec0590002 0x74415d832b1686 0x2dc0028b370e3e) (w 0xa5403883f3186a 0x1dbc3cf8237011e 0x16400e87b70fea 0xc01080510002)) (q (w 0x47a000c05b004e 0x200ec5510ef2 0x15540d14051853a 0x840288237003a) (w 0x9c47b808f0006 0x4087803500b6 0xe1c585c48003 0x1aac14d815b028d)))) (q (q (q (w 0x21d407f883d017a 0xa1c1fd84490bfe 0x1a7c35986c30d62 0xd600080210842) (w 0x3a2028c15b00bd 0x77c22582170986 0x13cc05e88b104e6 0xa6c02886a908ce)) (q (w 0x1ac401a82230d56 0x108434f86ad0d86 0xd600080210d6a 0x9dc11681e30891) (w 0x1aac13188410c16 0xdc406580c7004a 0x241407f8103107a 0x183c2ea887511de))) (q (q (w 0x7042fc86190c1a 0xd43628081075a 0x1acc35186b70042 0xd600086b50d5a) (w 0x1a7c1d38ac71439 0x1aac06688230a02 0x435983350042 0x14434183c280a3)) (q (w 0x1a84042822d044e 0x14602b80410002 0x1a7c42983bf00d5 0x174355882306b2) (w 0xcd402884910d7e 0x1acc36186b10042 0x15c02080010d5a 0xebc13e821280a3))))))) (q (q (q (q (q (q (w 0x156c0c78be280b3 0x1a9202dc6a30d6e 0x16c13180370572 0x8ec114822703e6) (w 0x1b0c351822d047a 0x25c0498057010a 0xde00086b30d42 0x186413b85d50565)) (q (w 0x1afc1918699093a 0x8402880370922 0x10400086ad0d86 0x291c014405180ae) (w 0x161c19a84c505a2 0x18344b388ef075a 0x67434f405b8382 0xdc0b385eb0d56))) (q (q (w 0x10402886c500b6 0x845a9803500ae 0x10c436186b30d46 0x435a86a10d5a) (w 0x23a4252836e806b 0x161401bc8451176 0x1a8402b822280a3 0x1aac00c80210d6a)) (q (w 0x401a805d852a 0x19ec150859880bf 0xd402f8105022e 0xcec2e8405f8002) (w 0x10c436186a300b6 0x1a7c02f80810d8a 0x1acc3508021096e 0xd400c86a90d6a)))) (q (q (q (w 0x16bc355406b8002 0x21d407f883d017a 0xb0a038c1c10c32 0x120203ac10508d6) (w 0xa4c35581f90c1e 0x8b400e859904ee 0x1c4082867b00ea 0x15c25b869f00d6)) (q (w 0x1b1435a80810d42 0xd400c86a900be 0x435986c30042 0x2f545628a1c806b) (w 0x121c00286bf0d76 0x112434f83a70906 0x10842fc8529045a 0x1acc3618021050e))) (q (q (w 0x2d4c35080350d7a 0x292202fc0010d6a 0x121c00286bb04a2 0x17c042805717f6) (w 0x1af4361802116a6 0x401a824f0d5a 0x70421c860e80bf 0x1ad419a806b875a)) (q (w 0xd435e86b30042 0x2d4c00086c3098a 0x4356805f0d8a 0x15f40b9826280bf) (w 0x25c13d88970ab6 0x33441e82a70126 0xebc34f84750d56 0x112411e823b120e))))) (q (q (q (q (w 0x26e4276822d046a 0x1a8c35b80210412 0x1af435986c30d62 0x1ad43568b5300be) (w 0x43508035194e 0x88c01786aa80eb 0x108434f821f0146 0x2d4c02f86b10042)) (q (w 0x1435086b50d5a 0x121c35d84830d7e 0x401a86bd00ea 0xbc10f8056805f) (w 0x121c00286bf0d76 0xd435e80750906 0xe44602402f8002 0x10d4354846710b6))) (q (q (w 0x121c2ea85b70d76 0x1a840e085870c32 0x1af435980210d6a 0x1b1402f86ad006a) (w 0x42728001005e 0x8429486b4805f 0x6400080570d66 0xcec491405f805e)) (q (w 0x12dc339869f045a 0x1435f86bb0d6a 0x1acc0108483090e 0xf5c35486bd0d86) (w 0x402b86a1006a 0x17e02f802f0032 0x17f4565839709d9 0x8428685510b62)))) (q (q (q (w 0x1aa401a86bd0d66 0xbc00c8bed0002 0x9b414a8bba80eb 0x403a86b480f3) (w 0xba03ac0010d42 0x1aaa02ec00100ba 0x7043388619161a 0x1a8402b805d0d8a)) (q (w 0x120c00286bf0d6a 0xd435e802100ea 0x17601780190002 0xb0c15f81a717c5) (w 0x1b0c010801d045a 0x1e402f86a90d66 0x1740828001006a 0xbe017801917da))) (q (q (w 0x120c35f83270cf5 0x401a86bd005e 0x600086a100ba 0xbe01582990546) (w 0xd3411685eb0db1 0x77409d8b21044e 0xac01380010042 0x1b6201ac7e70f66)) (q (w 0x1f5c21081dd07a6 0xac01380010042 0xbc31b405d8f66 0x1c9403b8035023a) (w 0x9c015805d010a 0x32da017c04b0f3a 0x22842ea82b7037e 0xd430c83c8806b)))))) (q (q (q (q (q (w 0x16041d38393045a 0xd6000802107ea 0x13b202ec50b1881 0x59202fc581074e) (w 0xe5c39387e901aa 0xe445a84ed175a 0x942d8836f00ca 0x135c2a885fd06e2)) (q (w 0x1940f88b2080cb 0x1042d880bd00be 0x22c000802108e6 0x160202fc04b005e) (w 0x13b40328075874e 0xa6459440658a56 0x25b203cc00107ea 0x17ac36d801f052e))) (q (q (w 0x1e7c3b787f713c2 0x5b420e81810e4e 0x1941298079018a 0x11cc017808b0042) (w 0x4025805f0496 0x540508656803f 0x80c3cb402f8a0a 0xeb4641405f8f0e)) (q (w 0x7740174081866a 0x55c1a9402f8002 0x17a047c005011b 0xf6c6158c43062e) (w 0x2b7c24287f08123 0x14051cc350fda 0x23c1ed80911752 0x22c00f80010042)))) (q (q (q (w 0x310a017c02f0056 0x101205acc2b113a 0x16042478819113a 0x840e083c9074e) (w 0x22c41e88590002 0x23c23980b508ba 0x7c01780050056 0x27940658168805f)) (q (w 0x175443a85790466 0x1d943bf87190f12 0x22c1fd8ba90bfe 0x241c2e58168816f) (w 0x16d439680c90aee 0x8cc0f28be11436 0x1fa43cf876f0f0e 0x2de04580b70e4e))) (q (q (w 0x2652062c9b70589 0x70441040c7901e 0x3c24187a7006a 0x20f406688330c1a) (w 0x401083f31206 0x21ac02e80c7101e 0xd6000824b08e6 0x13c400281bf1709)) (q (w 0x32661587870f2e 0x34e0df81cd082d 0x34c5c281c11849 0x117441e88330c1a) (w 0x32400280010042 0x22c01a81370772 0x2dc125847310d6 0x8400f802b005e))))) (q (q (q (q (w 0x28419e402f8002 0xd600081dd002a 0x330a045c4330141 0x28620483d705e2) (w 0x5e4449889b03d1 0x23c01a800507b6 0x2cfa01ac02f003e 0x116400240b7976e)) (q (w 0x5e44d481fa8193 0xd401780c9000a 0x23f40458472806b 0x22e00081f103ba) (w 0x6dc18581a704dd 0x462070c1790b2a 0x2f464f82771096 0x13e41ee8b2104de))) (q (q (w 0x5e416780e1080e 0x3be611858481d3 0x9bc05e81df13ca 0x62448f41038656) (w 0x46459b80e7021f 0x3a40818277052e 0x240c1f984950a1e 0x2e6c0bc81e100f2)) (q (w 0x9c5f684730496 0x7c29d80210116 0x140008035005e 0x154087803c80f3) (w 0x109444e8b3704ee 0x11cc1e987e310ca 0x1dc0ee82cf0c6e 0xf6000853b0042)))) (q (q (q (w 0x2f413782331225 0x67c0d3867f0e8e 0x11cc0bc81b9039a 0xbc00f803d004e) (w 0x7e0028079006a 0x2f8410b81630431 0x17542db82b3056e 0x17e441585ff075a)) (q (w 0x1bcc02b8233128a 0x1bdc37f8335011e 0x8437e87010dda 0x2b1c588402f803e) (w 0x19345778949006b 0xa436382eb0366 0xe9c1d483ab075e 0x13b438785fd0c86))) (q (q (w 0x842c385510a92 0x1c14380800109c6 0x2c42014c6fd066a 0x1214002870915be) (w 0x149c382802918ea 0x7c01783db0dfe 0xb0429584ec8053 0x841fa8581074e)) (q (w 0x236c002402f8002 0x18642ea82b7037e 0xe9c1c983c9045a 0x1c3c1fa85811142) (w 0xc740008021086a 0x8cc20a870e807b 0x11cc01e86f30b0e 0xc7423286fd0042)))))))) (q (q (q (q (q (w 0x92c02e40558002 0x1541ce8473007a 0x1bec00080290dfe 0x11ca01ec01f0dee) (w 0x842c3870f005e 0xbe00f80290dfe 0xe74002889d08e5 0xa401e802f18ea)) (q (w 0x118a00fc1a3003e 0x160423940298b0e 0xa5429584ed074e 0x40258021005f) (w 0x2ab4122852a807b 0x8401486ff05fa 0xf40008019004e 0x2ea42b74029803e))) (q (q (w 0x640138021052a 0xf600c80571622 0x1e440938c530d0d 0x17fc43a8ba90a5a) (w 0x9c1fd88ef0c1a 0x11c4157404b8032 0xa7c02589390bf2 0x15c0138021007a)) (q (w 0xa5400089330032 0x12e0e48aac807b 0xf41f980050bda 0xfba01ec0011266) (w 0x279405e805f0702 0x21d4014803d1752 0x15c01083fb0bfe 0x15600f8019004e)))) (q (q (q (w 0x257203cc5e90bf1 0x2cc41af8a8b0b16 0x279402a805f017a 0x17fc43a80791752) (w 0x9c000802107f6 0xa401e801900ae 0x330c0a0403d803e 0x1202ac42303ae)) (q (w 0x2ab402a83f31872 0x7c0148001007a 0x120c00b813c807b 0x7245a1817b019a) (w 0x25744ca8473020e 0xa540ca839d0a9a 0x400c893307ea 0x3dc06f815c802f))) (q (q (w 0x295c28f835d06c2 0xd645ce81af081a 0xf640eb89e90946 0x6443580010846) (w 0x7842bd80888117 0x120c007408985ee 0x2244ae8903020e 0x1614474836f065e)) (q (w 0x22c06380cd107a 0x15c01380010042 0x120c073400f8032 0xad4407895d020e) (w 0xe72044c0010042 0x11cc044808b001e 0x3e01e8029003e 0x22a044c80f07e5))))) (q (q (q (q (w 0x3c2398089056a 0x3e014801f007a 0x2440518ba900f1 0x7440dc835b02f2) (w 0x40108933000a 0x6402b83db004e 0x20c461c8c27007b 0xa400f803d03d2)) (q (w 0x10ec251403d801e 0x6e45c281a5184a 0x1e60eb893308ba 0xa40078473000a) (w 0x22e01e8001003e 0x2460f48c391061 0xa400f84730116 0x7a007c03d001e))) (q (q (w 0x2f8a007c00f0256 0x3c00084230142 0x1a7c5638be2803f 0xe9c1d683af0d8a) (w 0x1afc24186bd05a2 0x1ad41278665003e 0x1acc27286a30042 0x1aaa00fc3f1001e)) (q (w 0xa628080cd167e 0x199201ec9ef04c5 0x3c010824f09ca 0xeb427486c48117) (w 0x1435e802914e2 0x1ac4000808b090e 0x1ad419a824f0d42 0x1aec1ed80210d66)))) (q (q (w 0xa600784e5003e 0xa435f84850cc9 0x1aec2728021049e 0xb8200fc00f003e) (w 0x135428f8355043a 0x1741258359081a 0x4211800f0d62 0x18c43554029803e)) (q (w 0xfd42c083a70582 0x3c35a84e50d66 0x1b1202ec001003e 0x1394010805d0b0e) (w 0x1af202ec00f0d6a 0x174241800503c2 0x1afc00f86a117c6 0xfc00f0052)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031768),(1,15704481856),(2,174),(4,8855261394934149546010),(5,1409159),(6,13087801377),(7,1245209),(8,1409163),(9,1121528813869998255),(10,1409171),(11,76473081355665647730548827),(12,1581239),(13,9335137974922316242998),(14,2474753587593455392825837548396566),(15,15503720600),(16,1245273),(17,517972787932028935),(19,1491030),(21,1523798),(23,76473745438431410284855328),(24,12282028065),(26,1139539913106235422),(27,1042382087327481035551121268758),(30,7890714022669808629492319728582662),(31,4612194984015260155936),(32,1499259),(33,2474738729894689620683561684582431),(34,1135044010999431201),(35,11879702673),(37,106114751783002),(38,68312167945452498931728498),(39,9187343339899021115481),(40,710614156798999121878155976726),(41,7859263322892843270280),(42,9187564043224099430515),(43,12215058455),(44,30409133067105374238186921867117568026),(45,20771662187727206053409273572764172320),(46,864786246412386335),(47,623977999093591240358836305942),(48,1292599619683541024),(49,1053944579131547687),(50,41375994325353497792110501800754536470),(51,9187564043224099520687),(52,134700644655253),(53,309520072913346965117858365472),(54,139103992930477),(55,1035930730847658123),(56,4766742628412374871944111709159446),(57,3247018815224801386518),(58,1139547606533161053),(59,124257364795506),(60,75264524637588223042101359),(61,8681349208417272071207397060173850),(62,1085473624813707417),(64,309519769796358256334014242838),(65,534854175943384603354314457224),(67,549499633786167325),(68,8855477582009914482778),(70,15503646895),(71,1892535),(72,1080990367359541359),(74,1040428282691117195),(79,14228668561),(81,8486520183641057648730),(82,1139543208487002167),(85,1139547609419440242),(86,131954281152545),(87,105565598990369),(88,4501500997778400657430),(89,547231159739103878495264227476),(90,8486340039655962828858),(91,129205167055020),(92,475424591429361582716839133320),(93,138551351017505),(95,86447346525261846580297759),(96,9335169526511544615088),(97,214770315937995849707938518089185245662491749753487382),(98,1072149772228812642387820281878),(99,72544072410404450393251898),(100,172),(105,343046002743104410714177066526801100734496),(106,1841990940500246534),(107,1116995523670524024),(109,12483526811),(110,1121499123901980838),(112,58639802121818136032362610),(113,581901638394836998614929563670),(114,72542633564371648716144727),(119,10589471554071710547990),(121,4058693556219932827662),(122,704545),(125,495445990749495325),(132,26296534919090934823247901),(133,614076294639919340379128987678),(134,1053944579131547814),(136,842266599142613106),(137,15704342561),(140,105563586183232),(141,2474726338101368112152282130538518),(145,495445991152377885),(146,128655813714026),(148,37782990556528776617132063),(149,12953255969),(151,517972787932512298),(152,9335174026262544769126),(154,1666398940054568995),(156,6309444074629558583406),(159,70730646472210499190317106),(161,41374696107536609901298861511373373462),(162,873793445264703622),(164,8855274924974552252467),(166,9298240005710425751582),(168,1058448728984494195),(169,1468229558448218118),(173,12550856839),(175,235303877877867),(176,126456052375686),(179,37782289566731082144350240),(181,837769594503962681),(182,136904902140018),(184,1906515754581165073980876042780651640496764940125842178065),(186,1053969318680060019),(187,1032495794575179479080858001434),(189,96768768712843),(191,102815948316811),(195,594269254011443328524858155034),(196,309521886228307425713168195616),(197,74962034770640997905743982),(198,1053944578930204810),(201,129204361732241),(204,6936868843000473018281953585455155),(207,102816216883354),(216,9335174024612338540658),(217,1824012830304206920),(224,1585335794418778144),(226,76171219020335034714685615),(227,37783101322549517166567441),(229,7121294476902287695905),(233,36876702119266618551230496),(234,1747451636638908488),(236,58639839069350577887559794),(238,16711606407),(240,1058472917770543218),(244,131957100691567),(245,1139543209829310620),(246,20272958161726407537799463569465753622),(247,4501550551669362319416),(249,100617327632498),(250,119309226369078),(251,7708093146761310117780219574329370),(252,126035128894303908177338399),(253,846779546498056307),(254,16913350779),(255,9187559541276222046241),(259,15906242735),(261,9298023764757114781728),(262,846849518568709254457613541448),(263,1837523629521952844),(264,103372307702606537484328982),(266,9335137975471602770077),(272,138555109113945),(273,3357703770620087754774),(274,708156714351824009264122552334),(277,15503646784),(284,30408626006865585288638255779398549535),(289,1042415333082816976663284736022),(295,1007731),(298,10200817688),(303,111829881547431942942285874),(304,3549723772769303847361064298881050),(305,1751918947952836614),(306,940939013525403961419945697309),(312,869290946961055897),(320,139101979648157),(321,36876296191787566287208467),(323,42039289823013721677756697817643221014),(324,11806704430571753766944),(327,76171181937670411291721758),(330,16980123835),(339,3711983048085699706749722300768282),(340,76171514168218773389017199),(342,12953190433),(343,129754989305886),(344,126451421405274),(347,1441187618644951072),(354,15975668589031089176608),(355,19647258430245742634549270),(356,1080964527627829306),(360,2332739578539273610330769465819168),(362,1769933346462318598),(364,837755300718526519),(365,12550791322),(367,131956831281242),(369,66801010720483155689808022),(370,10552654608435050905622),(375,194620672491619),(376,15772033197),(379,129208120270962),(380,96720965439678948256972832),(381,71031291804394381372506166),(383,1139543209829310579),(385,4280162599537010729010),(388,864793387331739675),(391,14942272559708702466054),(392,864775250893684769),(393,15200626083972870701088),(394,1747451637243011144),(397,704571),(400,38884584291475454665116174380178227255),(402,869298093920821281),(405,103366643802266),(406,1035927981598785670),(408,2332724718724998253256490438705158),(409,842269347316768798),(411,74960263707531048246525984),(412,8681324441756512924499580899557402),(414,12282331286),(415,4612095878431219376150),(416,710652844971044124613142872096),(417,8523269556600267137170),(418,1121515617918664857),(421,1139532215182966941),(423,170161456621576388622009062090649456885792),(424,1053944579668435079),(429,11812593836),(433,93698613726890970654892070),(434,128655142805639),(435,869298644482130095),(438,386274166708411916273408270358),(447,136352327729185),(449,127558851780647),(451,5111627777340666115421395132604438),(454,11437499272096353927190),(456,401447),(462,131949046652958),(472,26296202859679909463449626),(473,8855491097756397395991),(474,3549723765817168727838253348290586),(476,76473745605108581929427058),(478,1053928082295873564),(480,12349530284),(483,23623073880),(484,193520221224992),(491,15705333875),(493,15436898419),(494,134705409581170),(495,27649572896),(496,24831221861),(498,12987588791863825842208),(499,3247018800379179819034),(501,12550766748),(502,1409195),(505,131957099716698),(506,139104933027954),(508,1116998272918429726),(509,12618090910408166268950),(511,134155586969714),(512,4501501007125659009062),(517,517282371951359908193102917882946567536670),(524,108205022586004367595077735),(532,59488003666212613389503328912386383975),(533,9298280541413661147251),(534,12550643851),(535,136355549569126),(544,102816082665617),(545,1139547610090774642),(546,139104597336251),(547,72846451641924333956604074),(550,1925346),(552,132506923319471),(556,1433772),(557,9150449853955188408377),(558,1035924133173387354),(567,1139547611097399488),(569,1409138),(571,1040434330004938867),(572,72846340898429289400500397),(573,460568706494856053323698200602),(574,36876480744837932888416294),(580,1751961835148230758),(582,1558295504352665629),(584,36876702119267168307052576),(586,127005338452103),(592,9187518983037966016687),(599,102266863739015),(602,1693419987324829752),(603,3357703786014794047517),(604,9335151511563211866289),(605,16376160370),(612,1450155),(616,13724936103172250435636),(622,138548934844507),(623,4612235519711515476028),(624,1135043460707270770),(630,549499633853464608),(633,396334361475235862),(639,9003065076739386818674),(640,36875632109031702491562010),(642,1409191),(644,2332749482059550981840732225265686),(645,1121531013564481650),(653,549499633786265632),(658,27716960366),(660,4243246582945892982806),(661,16711630971),(667,4501550553319099531320),(668,28992028782),(672,4612235521361185693788),(673,28186722414),(674,9187519005030346064039),(676,27918286958),(678,1099002566376079474),(680,28723593326),(682,12953018398),(685,14315123789751604543522),(686,2312442300355490579888528234397714),(689,792358098593123057195991621664),(691,96722736381154319414001696),(692,869290945887281182),(693,3547451),(694,106114616606750),(695,12483657786),(702,4501500982383090155546),(704,1139547609687761010),(707,563010432668467232),(708,842269341948059678),(711,188591443206770374581324412616054308708655324314918944),(712,6973711533054328791094),(714,102816082608267),(715,9187564045425672986799),(717,96718677800160054364004384),(718,4501528034771206946898),(719,23021416407076461740884327711920691979935501705248),(721,129205167055002),(723,708172733763010338040922243103),(724,139104932995288),(725,7158165463545855164550),(728,4501500967538407981078),(731,3547447),(735,3416379),(746,3547457),(747,13872496542763753201751),(748,12886179873),(749,129205167055014),(750,129758144094347),(756,16912195614),(760,9335137975471669878941),(764,34760011924706101771370518),(766,3514711),(769,3383643),(771,3514715),(778,68726859456544),(781,8855279414832968810608),(782,702641815480746077),(784,228711304478830),(785,3449191),(791,111829881506892948957519927),(792,33248854650187263668125727),(793,1116972981198831736),(794,1053922586415644778),(795,15705358563),(801,3416435),(810,1941675),(816,1058472918575865991),(818,67077591990304),(820,1585333595462623264),(821,4058693556219932827670),(824,132504104689839),(825,69823804556050088738611222),(830,8633778846318163386395),(831,1080990367291924544),(832,32039338462675541940101126),(836,8855473063568490938479),(839,1080966172666748955),(844,193522167382048),(846,9335174026808475754610),(864,67077592023072),(869,414348759984717846),(870,1058448728716075162),(888,1035927976699158551),(905,131957033582792),(909,837749804301860922),(912,100061598179351),(914,1409110),(916,80273610948698),(918,3383607),(920,86441553801710807428620317),(922,12987070844371237863453),(925,1121496924475826326),(926,846779546565165170),(931,8855279428574112505910),(932,138555109695602),(933,3914940843157395123115444261830678),(936,1585403423712133152),(938,129204361732266),(939,15772016813),(940,14020088508102268911676),(1022,12483256440),(1029,8338757084265414074482),(1037,111834493805477343605424178),(1041,3357703783266283421725),(1045,34759975017706602023329814),(1049,3383583),(1053,124255217016946),(1063,824242854582894622),(1067,38385170492571267055201976971543445530),(1068,2892063),(1070,3088695),(1073,1072108970797933207916078432278),(1077,107214867447922),(1078,4243246583495850123290),(1082,3547423),(1083,3357703773920434716701),(1084,1139547610090717298),(1085,131951865233501),(1088,193521630543904),(1089,86441553801713007995387935),(1090,86441553801716306798895135),(1091,136345482371159),(1092,129204092354590),(1095,15704998011),(1100,304569822068571345210478739488),(1101,132502896615594),(1102,132506923163821),(1104,139104596893867),(1106,97318524297246),(1113,80273610948694),(1114,3514721),(1115,9334894774494520754291),(1117,3449143),(1119,8634112156672665083962),(1120,837769589873172507),(1122,12483256350),(1123,58639839069355527435075730),(1125,707150362641645626),(1126,1121520566325100658),(1128,1134987379708313724),(1137,63229301293088),(1140,3449175),(1143,3383639),(1146,100065961238662),(1147,12214255649),(1148,549505682375368736),(1151,136345415245854),(1152,136351656386614),(1153,1080992565644091446),(1154,3416445),(1155,3514655),(1156,9335169526511208620205),(1164,9334894774494654521398),(1166,856691383666142408769810849803),(1176,1058472918575865970),(1179,131956831969391),(1180,131957099716638),(1182,1035891143059628115),(1184,12618437700773613142038),(1188,1053905541636317214),(1189,13872496536164938293303),(1190,1117025214578606256),(1196,842274297670213779),(1200,15772131501),(1201,138554573168812),(1204,103916399468574),(1205,41376927422660527183644410260121501718),(1207,9298244509318241452204),(1215,12215222326),(1217,55616491349509745386061958),(1226,1080992565912526906),(1229,11744403495),(1230,129205167063215),(1232,102265050619931),(1234,138554169442397),(1236,12685009069),(1246,8671010170414441029686),(1250,103366643761299),(1251,8634112154473641828406),(1263,53199119357155449502834823),(1271,12765628834200420605963),(1282,864793943195303969),(1285,302085178237160657725253959702),(1298,9150670557827942441133),(1303,10551929453568162258970),(1319,136903694680181),(1323,132506721837229),(1326,111829918476942290041921591),(1335,11437499272096421175334),(1346,130303738986635),(1357,136901546647657),(1362,136905372786914),(1366,1409114),(1367,136904701657289),(1378,1139543211641249949),(1379,1139539913106366621),(1380,127008761045127),(1381,12617969311018801094687),(1383,12886081569),(1389,1121530462130856089),(1397,1441187618913386528),(1401,138546787590233),(1404,12765561280206010277919),(1405,7158165463548002771082),(1407,10551929453568162258958),(1410,1121530463741853880),(1416,1409054),(1434,837755298839748666),(1435,16912711773),(1438,106114751782942),(1439,129207784399023),(1441,127005405601927),(1445,132503030849566),(1448,1053942929326727198),(1450,108203104102101054196080678),(1456,102266796204086),(1468,1139516820946280621),(1474,129204428857517),(1480,16644407416),(1485,132503701938349),(1488,132502963740844),(1492,284753715345052498618726211606),(1493,111830139842387969061904471),(1499,1859756),(1502,9150404784419448447030),(1506,102265051127866),(1511,842270998598623402),(1519,127001244287006),(1521,11543969816),(1522,15704883306),(1523,846779546028318867),(1524,76171477058537498595442719),(1533,549505682375376928),(1537,15436447846),(1543,869298093920878737),(1552,837770698042949747),(1553,15533198965825870381078),(1554,1135035764393869423),(1555,131956831780975),(1556,1058472918575931567),(1557,1053968769125048378),(1558,1053968767111782428),(1562,128658296397914),(1565,869298094524981421),(1569,1080990366889271354),(1571,886398317425758371105326424087),(1574,136355548889177),(1575,136351924822074),(1576,10469466139),(1579,106115422871725),(1586,126456722931745),(1589,105565599522849),(1591,1053968769527701568),(1592,8634112134683976319087),(1594,128658296397854),(1603,12885639201),(1604,128655746220065),(1605,15975443353523980730400),(1610,104576584920183399508426778),(1627,1441962),(1644,136905372786883),(1648,132503701938262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076535 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1435f84510d79 0x2f8c02e8485090e 0x7c35d86b10d42 0xa54362401f801e) (w 0x17e45d483ad0d56 0x4ac02b86b50d66 0x6400780210d42 0xbc3624029803e)) (q (w 0x1ad400f80210b0e 0xbe0008029001e 0x220c35f86710d55 0x1af443a815f000a) (w 0x7040388619116a 0x1a8402b80170d8a 0x7c00c86a90042 0x3c35a80290d66))) (q (q (w 0x1e435f4017805e 0xbc2428be3000a 0x7c00780170d76 0x600782550002) (w 0x8b42ca89590b55 0x56c0ab8001058a 0x9c01587b30f3a 0xb540998c22801f)) (q (w 0x54c2d185e507ae 0x2f462782f3004a 0x220c05882830072 0x240404c8aff145e) (w 0x150c1f88005011e 0x23fc19a8551120e 0x93c29c800f110e 0x169a007c8e3000a)))) (q (q (q (w 0x374610401780a2 0x1400fc24702ae 0x9600780218002 0x113a014ccd908a1) (w 0x218c0d5822d0a8a 0x11640be81bd0372 0x14e42d183091182 0x25ba017c5b1017a)) (q (w 0x108c00985a914ae 0x794284878680a3 0x4340a5821b0266 0x14e42db88c108b2) (w 0xba02bc0270b62 0x2f416d805706ea 0x941f880050b62 0x1a04080402f801e))) (q (q (w 0x181c483851b192a 0xbec112405d8aa2 0x17405e80fd1182 0x24c2a889070862) (w 0x17604c8715012e 0xc54038c307073d 0x27bc06a8263041e 0x1c541bc805d0eea)) (q (w 0x26404980970e42 0x141f0802f06d2 0x152432185510c0e 0x964718025004e) (w 0x25a414c84dd10d9 0x1b341378b11017a 0xbe37a86fd1112 0xbbc30f851b0365))))) (q (q (q (q (w 0x22e2a486430c5e 0x77c1168a4f0605 0x22c37a802f0ace 0x1bf438083f10862) (w 0x2c42017c5250b96 0x13ec116836300c6 0x1bf437a8a5d0986 0x14e42db85490c86)) (q (w 0x16a40e240638dfe 0x1c3a009c4230026 0x22dc13b85e90eb2 0x1c24588817903f6) (w 0xbc38380630026 0xddc1bc80210de6 0x198c37f866506ea 0x9437b86fd0a4a))) (q (q (w 0x3e127800f000a 0x454565822b0ecd 0x17f41bf80f506f6 0x3d464383350aa2) (w 0x4541154021801e 0xb6c23b8a04804b 0x2640a181e5015e 0x14010802511ee)) (q (w 0x3c07a8c87066a 0x29bc20883828043 0x23dc1fc894b0c5e 0x321c07a837f011a) (w 0x1437b8589015e 0x91c0ab8c20804b 0x1c4107402f8002 0x8bc2684063878a)))) (q (q (q (w 0xf1c0a583ad06c6 0x18c10682d3081e 0x187c32685e505de 0x26c18782d501aa) (w 0x33c06883cf0286 0x9843178a5d03ca 0x94271802f11ee 0x1bb437b8589015e)) (q (w 0xf8464383350042 0x17f430386430b6e 0x152429c860d0ca6 0xfc400285250aa2) (w 0x3e127800f01ea 0x860e6817d088d 0x9644e85db0add 0x1e54610822d0921))) (q (q (w 0xb24614853b189e 0x140ab822b004a 0x1e5a012c00502ea 0x1d9402d8099050e) (w 0x1e543bf871908b6 0x9c29d8787189e 0x5e04c8016805f 0x5c2c288e91281)) (q (w 0x7ea00bc0990b4e 0x1dbc38a82d10b22 0x35c1bd801700e3 0x14218802f030a) (w 0x3c012802707e2 0x264143805e802f 0x1e543bf845b0eca 0xbe0138787189e)))))) (q (q (q (q (q (w 0xdec06b81791721 0x1aa02fc027000a 0x24643be406b977a 0x1dbc3ba833500d6) (w 0x5c017805f004e 0x5e0078025000a 0x250447480370421 0x2f416d403791d2)) (q (w 0xdc2c2808b81fe 0x9c02f80170132 0x3c012802f000a 0xdec241881e802f) (w 0xc545054025989a 0x26419a80cd1012 0x2404443837b06f2 0x158c3fb402f8636))) (q (q (w 0x1fd43cf85cf0b36 0xc6c04c8ba9006e 0x1df4562897e806f 0xb4402d86cf074e) (w 0x1dec38a83351046 0x122401780370ede 0xc6c29d83f10862 0x122c0078017011e)) (q (w 0x7940778882805f 0x24044438099006f 0x17c43be405f8636 0x208c0e6806b0d9e) (w 0x1dac3ba897f066a 0x19ca035c31b0ede 0x2ea43fa879f046a 0xf5c02f806b0132)))) (q (q (q (w 0x23c18d8005005e 0xf3c021402f802e 0x221c02f81e5066a 0x25fa02fc31b1202) (w 0x1b3c1d3877d158e 0xcd441182d100b6 0xfc43b7877b0e2a 0x1fc202dc4310636)) (q (w 0x2ea43fa879f03a6 0x10c402f805b0132 0x5c047831b0a76 0xfca02dc02f001e) (w 0x16c01283b31752 0x5c18d808f005e 0x7c0004017801e 0x52c203896a803f))) (q (q (w 0x5f40de402f879e 0x16c017845480b7 0xcd404c856f02fa 0xdd401387870eca) (w 0x7ec4b080b6805f 0x1ca017c02f030a 0x1e1c3b283350132 0x1c4013405f8efe)) (q (w 0xf7a035c1850862 0x17c03585a71066 0x9c29d83f1005e 0x140078017003e) (w 0x6246458608805f 0x1df41d6827f15f2 0x1ddc19a897f00da 0x9c29d876f0ece))))) (q (q (q (q (w 0x308a02fc029003e 0x220c0218585079e 0x1ae0f28099066a 0x6fc575827902e1) (w 0x172c0c981b90d22 0x16c0a5821b0e5a 0x1c9c3f48aad02fa 0x2640f2806b0f3e)) (q (w 0x9c29d83f100be 0x5c0178431003e 0x240a017c005001e 0x4e3b281f50026) (w 0x269414b867d1415 0x2f940bc88b703f6 0x282a02fc027066a 0xb6c05e861b10f6))) (q (q (w 0x1444ca805f0906 0x2641eb8ac90a76 0x9c19a802f0026 0x140078017003e) (w 0xfec47783de80a3 0x4c04c805106ea 0x5c00f8027005e 0xfca009c005001e)) (q (w 0xbc1eb8013154a 0xfca009c00f002e 0x9c48183b3006e 0x4c552803787ae) (w 0x5c00f802f07ae 0x1b1a009c00f000a 0xe9c2f483af006a 0x1bb41f8843105a2)))) (q (q (q (w 0x4c37e837b0dfe 0x1bd45cd8b10802f 0x2174537401f9272 0xfe43798411096a) (w 0x6ec0a58b510812 0xf5c49c801f1696 0x14386837b002e 0x5e00986fd001e)) (q (w 0x2c4200fc2470941 0x437a801f02a2 0x64c147402f800a 0x140148b1100da) (w 0x4c00b802f04a6 0xf5c55289388053 0x3c00980170052 0x198450285a28027))) (q (q (w 0x99a00bc013000a 0x1154611816f0b82 0x2640f28043079e 0x321c47b8335019a) (w 0x10c400b80af011a 0x3d4007853b000a 0xc9c05640178026 0x5c64484830053)) (q (w 0x5e0098acf001e 0x2b3c017c19308b1 0x10e0098035800a 0x5c02183271271) (w 0x3e0078013159e 0xf02009c0990719 0x2640404017848e 0x24041bd82210e1a))))))) (q (q (q (q (q (q (w 0x1460be84548087 0x205c24280990cd5 0x24041bd8c4d0e1a 0xfe4248870880db) (w 0x1132038c6f70e1a 0x2202039c00f07b6 0xbb40658263062a 0x238c2d8828305e6)) (q (w 0x26430685fd06e6 0x1c643b285250aa2 0x1e44621878d0f12 0x26e19a824f0dea) (w 0x286049809704c5 0x83c049809701a9 0x2b633285090a36 0x8e2058c3ad0471))) (q (q (w 0x2de61a8c25134a 0x1544056860713dd 0x20640988908819f 0x20443c680cf0162) (w 0x1fe439787ed127a 0x3c00287050f4a 0x3240158073049e 0x28940d2889a8163)) (q (w 0x2bea068c00f000a 0x1e3c3c1825f03be 0x269206ec02b0002 0x1f1437186310be2) (w 0x2a6c25540df8e0e 0x123406f83d116aa 0x181c015833501ba 0x188c2a486430aa2)))) (q (q (q (w 0x30840a5824f0a86 0x11e206ec001048e 0x2d542148411071e 0x52c06e87b70fde) (w 0x188c06882471842 0x5ec039824f0a86 0x400280c9039a 0xc7c1a240d18162)) (q (w 0xcd405b890908de 0x28c6378c750f8a 0x2c40688487016a 0xf6c00080050192) (w 0xac039824f001e 0x18cc0c180d68147 0x27400bc37b002e 0x30b2058c001067a))) (q (q (w 0x30d4638882b085a 0x21404e80b111c6 0x146708365067a 0x28c0028b9b0002) (w 0xcb2051c073001e 0x1c002800f07da 0xcb400240078146 0x2c039818d001e)) (q (w 0x207a003c0070146 0x1dd2058c817090e 0x31d43788099090e 0x309423780b0816f) (w 0x2ea4040837506f6 0x30ac61a8c75016e 0x10643784081804e 0xabc4d28387021a))))) (q (q (q (q (w 0x1b041d38533064e 0x6940d084a30822 0x1c31181cd196e 0x3c00280810a86) (w 0x28c0138073049e 0x1544483808a800f 0x1fb437885088103 0x752045c7050e5e)) (q (w 0xa0c131812f060e 0xcd44f7816f0046 0x207c39f809915fe 0x9c480888701ae) (w 0xf842a88607120e 0x8e12785490c86 0x14040809912fd 0x2e6c588824f004e))) (q (q (w 0x2c600380a3000a 0x93c02f84871805 0x31d400380051736 0x2c40398c35016e) (w 0x1e0518027001e 0x1fb449e80cf1021 0x17e12787050e5e 0xc5404980970079)) (q (w 0x207c39f83350c62 0x313c44382e50e1a 0xf6015837906f6 0x22fc3f7836b0cd5) (w 0x100423e84031292 0x13f461084110296 0x41ba803d048e 0x188c2a88607120e)))) (q (q (q (w 0xf84015805f0a86 0x7a412785490c86 0x238c0078073000e 0x3c039800703d2) (w 0x5fc04386d8807b 0xa2411689591166 0x1e743eb872502f2 0x17e29285cb0002)) (q (w 0xcf404e801711c5 0x5e000800506ca 0x4fc16b81df118d 0x10ac26187130532) (w 0x91c56d84fd12b2 0x41ba837b01ae 0x5c332817903d2 0x141b2803d00be))) (q (q (w 0x93c007800703d2 0xc4c198401780e6 0x53c25883910072 0x79457f8a2f0026) (w 0x190c0a4881a8073 0xf612781e90a92 0x1dd43d388850f1d 0x1c54050405f8fde)) (q (w 0x18c4335831513de 0xf8419a809b0c5e 0x21e013808b07a2 0x1c9c3c380390edd) (w 0x149402f83d1010e 0x16dc2a88607120e 0x152432183e10a72 0x7a4013808b049e)))))) (q (q (q (q (q (w 0x1cc0038017007a 0x18bc37a4039801e 0x9c37f86f31292 0xe41bc8664807b) (w 0x1524321808b007a 0x93c007800703d2 0xe600b802700e6 0x20201ec0990101)) (q (w 0x188c27b8411188e 0x2eaa02fc3750a86 0x271c02f876f0986 0x190c0028023007a) (w 0x8e013824f0a92 0x13ec11682f91621 0x1c3419a859d0986 0x8c37f86f71292))) (q (q (w 0xdd41bd837706f2 0x93c29285cb000a 0x7a4013808b0072 0x3c00b8073000e) (w 0x3c00381e90cca 0xdfa003c073049e 0x41ba837b15b6 0x7bc014401781ea)) (q (w 0x1cec113837f045a 0x130c00b8529010a 0x97c1e8859d03be 0x321c6328acf066a) (w 0x152432180731912 0x1c07a800f0002 0x121c2268112802f 0x1c00783db18ca)))) (q (q (q (w 0x18a00bc24f002e 0xccc56589ef01aa 0x79c0cc80af05da 0xcd412f862f0266) (w 0x2b3c1e88c8707c2 0x23dc07a800518ca 0x1c0398c89002e 0x190c2a886070bfa)) (q (w 0x5e127800f0a92 0x322400b848718c9 0x1e003800f00e6 0x1fdc34881c70f0d) (w 0x220c3cb400f8dfe 0x140200bc7f70efa 0x93c480801b166e 0x1c00c8027066a))) (q (q (w 0x8e59a8a0a8037 0xcd400d80990e96 0x26840038019004e 0x1d2c3c3401b849e) (w 0x268400d876f0e42 0x1f42cb81d1133a 0x6e00380190002 0x2304056891d01e5)) (q (w 0x4d42a886070eca 0x93c19a85490c86 0xa404c85088053 0x152432183e1026a) (w 0xa60138335049e 0x1234301860d07c9 0x640138335075e 0x9c44bf4039800e))))) (q (q (q (q (w 0x43b280390d9e 0x8a01cc0070032 0x9c42b740239342 0xe404c806b0046) (w 0x9c19a824f0002 0x114a011c0070032 0xa540c28c5712c6 0x12c3a54039800e)) (q (w 0x1dbc3c387211342 0x2ab201ec0070032 0xe4011803d04e2 0x6c21880070002) (w 0x6c01782ac8037 0x10c627401b800e 0x8e01383350a02 0x1e1c3fb80c3145d))) (q (q (w 0x1c9c3f4876f0e42 0x15417f8b370046 0xaac05489a106b6 0x1f41278019004e) (w 0x8e00381d10002 0x2e84017c17903f5 0x640e8802306ce 0xdc4ca4023800e)) (q (w 0x15a01bc0070032 0x6401b80290e42 0x1c00d824f07e2 0xa44017401b8046) (w 0x7ea011c0070032 0x641f5829307da 0x6c011c023000e 0x6c0e583248037)))) (q (q (q (w 0x1412780070002 0x25341248c3a8037 0x32dc1ad86550342 0xa6000800503a2) (w 0x1c82017c0070036 0x6401385b108f6 0xde4d0824f000e 0xe63bb84850ee5)) (q (w 0x22ec133899b0025 0x7942c185850b7e 0xdc6218039145e 0x1c00c80271342) (w 0x93c01780050036 0x19ac02e83208027 0x54005897f066a 0x309c55680110ade))) (q (q (w 0x9c127801304e2 0x1400d80070032 0xd6a005c02f0002 0x73c6078cb70342) (w 0x460028105055a 0x4400580230009 0x2cf403d400b800e 0xcd4628848d0c0e)) (q (w 0x1bcc2b486f50d8e 0x1c00c80270dfe 0x93c00080050016 0x14005856c8027) (w 0x1e003801304a6 0x1c843b280fb0d9d 0x268401585b10132 0x9f41d783b48017)))))))) (q (q (q (q (q (q (q (w 0x268400286cf1202 0x1ba41bd82228027 0xebc36540158132 0x4c04c80150037) (w 0x422009c9a10056 0x1dbc36d87f5046a 0x1e52009c02b0026 0x4c00ac76505b2)) (q (w 0x4e04780070232 0x1b92011c42314ad 0xecc00d802f877a 0x11cc0f080230112) (w 0x14047800b0026 0x4e4d080070056 0x1419b80b50add 0x13840f98144806f))) (q (q (w 0x18dc1a8874902f6 0x11cc44e8909039a 0x121447c403d800e 0x10e37086e50dd2) (w 0x164483837b017d 0xac00d80850672 0x9f415382df04fa 0xf44d0802b0086)) (q (w 0x1ca200dc005006e 0x1c6c30e8c710c62 0x18dc0bd880b03e6 0x14003889d039a) (w 0x1b0201bc02b0002 0x1baa025cbc51886 0x1b6c36b81290772 0x9f41534055800e)))) (q (q (q (w 0x156000824700aa 0xf7457d8a850bb9 0x24dc0f48051160a 0x1540008247000e) (w 0x77423980370096 0x14003801b048e 0x6e4d0802b0002 0x2dc616827d06d9)) (q (w 0x1465b8b8502de 0x6ac22981e8806f 0x2d401b81cd0992 0x4c00d800b08e6) (w 0x1c08c802b000a 0x964163401381b6 0x2d841d8809905b2 0x4c3fe804102d6))) (q (q (w 0x1c01581191342 0x11cc02d810c8027 0x6e0028157000e 0x1e546278c4317f5) (w 0x14cc1108664806f 0x14cc270404b8356 0x5f432a81f30c6e 0x12c0bd81b90272)) (q (w 0x11cc0208631074e 0x9fc2578007000a 0xac06682a704ee 0x104002803d006e) (w 0x15447c87f480ab 0x15600d80410056 0x15e34482f102f5 0x16c0aa8001013a))))) (q (q (q (q (w 0x7cc02b405983d2 0x16c0aa8007044e 0x1d4202bc05903d2 0x1a2445a8009090a) (w 0x6ac15b85dd0ba6 0x16c0aa8007037e 0x1402b822d03d2 0x140f4817d0372)) (q (w 0x1a3c06682b08013 0xdc02a84730012 0x10400d8005007a 0x19fc47c4009800e) (w 0x1401e80090f5a 0x2600d80410056 0xee401bc6150f2d 0x143c38783016a))) (q (q (w 0x1c2398001048e 0xb3443c87d480ab 0x7cc39481450252 0x73431b817b1016) (w 0x41238005113a 0x166003847303ba 0x5ec06a820f01a5 0x7cc2be81450076)) (q (w 0x24c04b873b03be 0x2034079866b010a 0xeac2c087d50e86 0x140948631074e) (w 0x774020802b0002 0x2402a80cd08e6 0x269201dc0070036 0x64c13f86c1069e)))) (q (q (q (w 0x1fc41dc800f0fee 0xec39387e90f6e 0x104015800500b2 0x11cc000824709c6) (w 0x1c00d800900aa 0x202c0f98c70801f 0x22740e6863702f6 0x106003800100ae)) (q (w 0x104007803b0f3d 0x2412381dd08e6 0x1c00080050036 0xe6c30886688013) (w 0x2641f3801d0486 0x1d943ca845b189e 0x81a007c02b000e 0x25fc4d485330096))) (q (q (w 0x4a4318877d074e 0x3c288866b0132 0x223a007c02b000a 0x221c11a811b01c6) (w 0x1dbc39087870fea 0xac003800f0f3e 0x762db80c4801f 0x2943cb81c10c32)) (q (w 0x2640e980e50ade 0x1dfc3ca845b189e 0x14ec01580050eca 0xee0098009001e) (w 0x21d400b827f03f1 0xac00386190c1e 0xeb40308882802f 0x12e3d787670f5a)))))) (q (q (q (q (q (w 0x221413f81f90b05 0x15600389010442 0x1540e083e70ef9 0x12c066802b002e) (w 0x85423940178056 0xbdc4de404b800e 0x11ca02ac0071206 0x14600382f700a2)) (q (w 0x120c40f81d30f4d 0x1540288025030e 0xac00280170096 0x3c29d800710d6) (w 0x4c004803b019a 0x174c45a86988077 0x12c3fb40578b36 0x221c0e987f100ae))) (q (q (w 0x1e7c3b787870fea 0x14007853b0076 0xac003886b0026 0xe5c334400f8012) (w 0x742ff86191596 0x116c627809907ce 0x143b2877f0f2a 0x2424239403b8056)) (q (w 0xe45fd4057800e 0x74c40b40398ef6 0x264335867f090a 0x15c03681870072) (w 0x3c0158005002e 0x2401d80cd0a22 0x7430c8698801f 0x1c843fa8887046a)))) (q (q (q (w 0x14007879f0ede 0x15ba007c0090056 0x157410d40178046 0x43411782310296) (w 0xa0c29c85b7003a 0x11cc028818f018e 0x1c2958005002e 0x26438c87890f0e)) (q (w 0x2d401b40178056 0x1e1c0038473014a 0x53c13140378eca 0x63c2ae855b0436) (w 0x32c117823108e6 0x14e42d885b7003a 0x1e3401b8c430506 0x1e2438c8099002e))) (q (q (w 0x143c387650efe 0x5e003852b0056 0x76003802308e5 0x4a431880750ef9) (w 0xd140d840239206 0x42c082810696 0x120c4104037800e 0x264335833f104e)) (q (w 0xd3a011c0070046 0x1fc43fb87ef04fe 0x8c3cf87270fd2 0x742398051006e) (w 0x138c435802b000a 0x2400780170a56 0x153201dc0070026 0x7345c286370a16))))) (q (q (q (q (w 0x166003886b000a 0x1c1fa869d09fd 0x8e3ab802280b7 0x1c8422e804f00c9) (w 0x11cc02c805b0046 0x2400780170076 0x1c01580050026 0x18dc026809e8013)) (q (w 0x64c0bd81bb001f 0xc400d8473008e 0x2b3c0068007000a 0x23d4171809e8027) (w 0x1244d480f101f2 0xd0c282807f049a 0x11c5a181b90376 0x342ec8105000a))) (q (q (w 0x240098001159e 0x194c2eb87a8802f 0x153429281ed0986 0x52c01a863703d2) (w 0x11c0dc81bb02de 0x26400b8c65064e 0x141bf801311ee 0x2b3c63580070056)) (q (w 0x240578c87019a 0x6e13f84de802f 0x14423980370089 0x2400685d9000a) (w 0x58200bc007002e 0x277c0c9817b001e 0x5c02384730376 0x4142ec8acf001a)))) (q (q (q (w 0x1c00080050012 0x9f41d7810a8013 0x254427400d8dee 0x21dc0068857037e) (w 0x143638c5104fa 0xdec37f86f70002 0x12c387400d8e1a 0x23c1fc807102ce)) (q (w 0x1bec37b8005001a 0xdec46286f50dfe 0x36004802b0e1a 0xf4007c39d17f5) (w 0x2314386802b06f6 0x15c3874017800e 0x3c00b83f902ce 0x1bdc0038005001a))) (q (q (w 0xdec46286f50dfe 0x36004802b0e1a 0x2ec007c5e90035 0x22845db40178dee) (w 0x5c452854d0372 0x14dc63284c317be 0xc9c384839d03de 0x34567801307f2)) (q (w 0xac002870d06f6 0x2446286f5000e 0xdc007870e801b 0xe7458881230d8e) (w 0x1400e8bdf0e12 0x1bd437f86fb0dee 0x1c0068009118a 0x24141ba840a801f))))))) (q (q (q (q (q (q (w 0x14e431085870baa 0xee4020870f0bd2 0x1bfc37d824703ba 0x1437b8b1109c6) (w 0x1b02009c0070002 0x48c363805b0bd2 0x2c440098059073a 0x1bd437f86f7001e)) (q (w 0x1c0068009118a 0xc9c0c981fe8027 0x4c567800f1622 0x1c0028009001a) (w 0x20b457984b68013 0x5da006c77d0dd6 0x2fa42c1828503be 0x24041bd88830dd2))) (q (q (w 0x3e015800d000e 0x241451782650d9d 0x183c43a856b0c06 0x3c0e086190c1a) (w 0x1cd2006c02b001a 0x1fd43fb8a2f10b2 0x494006876f0db6 0x268400c802b0002)) (q (w 0xd6c0f58021002a 0x4002807d03a2 0xfca006c0090032 0x1540178025096e) (w 0x64015800b001f 0x3402882ab0006 0x11ca001c009000a 0x1c001800d84e2)))) (q (q (q (w 0xe0048001000a 0x4e00480110052 0x1b402184b70071 0x221c27940178a22) (w 0xc01580170e42 0x544d080130022 0x1c00680090032 0xe0048001000a)) (q (w 0x99458881eb0e1d 0x1bd437f800717be 0x4e00085690d8e 0x31d406081f70e1d) (w 0x180c48281d10026 0x1834307839d0ad6 0xebc1e484ed0c32 0x1c343638c5106f6))) (q (q (w 0x155437f86f50ad2 0xac00080050006 0xe0048011000e 0x4e0038b7908e5) (w 0xaa451782770681 0x11cc02880551876 0xac4d0800b166e 0x4c29580110032)) (q (w 0xc1248007003a 0x4e00080050012 0x36003800d0001 0x2c009807908e5) (w 0x14003800d0032 0xc29580090022 0x540488472802b 0x4400c80130016))))) (q (q (q (q (w 0x1c001800d0a56 0x1b02005c0050012 0x19c0144013873a 0x1b1c37f83af0026) (w 0x14ac124800d0016 0x1c00480110006 0x1ba2001c001000a 0xdec43a870d0e62)) (q (w 0x13b429c88871202 0x2e6c1f54009804e 0x260a005c003000a 0x110425c8069025a) (w 0x27140dc832b014e 0xfac0bc8299092a 0xc0468931049a 0x360008005000e))) (q (q (w 0x234498800f004d 0xe7400280070006 0x3459b81fd0012 0x2342ec800b1262) (w 0x260028003000e 0xc0038b9b08e5 0x12540ec400b800a 0x10bc2398179052e)) (q (w 0x2400583f1000e 0x110a004c003000a 0x1c05583f5088a 0x361ee8bce8017) (w 0x3e0bc800709ee 0xa24116800d09f1 0xdd41e486190baa 0xb3c0708407001e)))) (q (q (q (w 0x5e424a81190bb2 0x2c59b800708e6 0x360018009000a 0x29c04180531199) (w 0x442007c0070002 0xffa008c0071076 0xcc00780b909ea 0x5e400880a7025a)) (q (w 0x4002800708e6 0x3455784410006 0x7c2398179092a 0x240008003000a) (w 0x130c2a0400d800e 0x234431a84bb075a 0x12540ec861b1196 0x94c00e893102da))) (q (q (w 0xcac0bc800b085a 0x11cc002829717ce 0x1c0048003001a 0x1cf44b086368013) (w 0x360bc800700ee 0x67c0d38be701b1 0x5e4006806f0372 0xc002800708e6)) (q (w 0x167c22e400f8012 0xc5cd80070e8e 0x163c3b74011800a 0x441058bfb1132) (w 0xf740de852f0296 0x77c5cd80070c6e 0xdec007829704de 0x34013817901ae)))))) (q (q (q (w 0x4600280030012 0x14cc07680eb0165 0x4e14b80010502 0xb400981fd17f5) (w 0x7a40c58145037a 0x9341bd8011167e 0x2e6c013832b01ae 0x10b414b8be70622)) (q (w 0x340dc81ab037e 0x24007847302f2 0x1c00080050006 0x5e43aa86368023) (w 0xc002800908e6 0xfc3bb4013800e 0x28bc39087750efa 0x15440a689070b62))) (q (q (w 0x4c59f816d03d2 0xc440df80110016 0x9c5cd81b9017a 0xa5c006832b17ce) (w 0x3c216847302f2 0x400280030012 0x315c2394001800e 0xc0008007000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h31 h48 h59 h71 h84 h90 h95 h99 h101 h103 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R (R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103) u119 119)
  have u111 := (R (R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103) u119 119)
  have u40 := (R u104 Z2011 104)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076535 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4145,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1293 18),(R Z2616 u59 59),Z3730⟩,⟨Z498,Z1507,Z2805,Z3899⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1839 98),(R u63 Z3126 63),(R Z3973 u79 79)⟩,⟨Z1058,Z2233,Z3460,Z4051⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4161,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1375,Z2673,Z3774⟩,⟨(R (R Z560 u79 79) u107 107),Z1542,(R u104 Z2904 104),(R Z3919 u79 79)⟩,⟨(R u48 Z797 48),(R u104 (R u103 Z2041 103) 104),Z3199,Z3992⟩,⟨(R u82 Z1107 82),(R Z2299 u47 47),Z3524,Z4071⟩⟩,⟨⟨(R u1 Z212 1),Z1420,Z2716,Z3833⟩,⟨Z622,(R (R Z1656 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z3937⟩,⟨(R u18 Z894 18),Z2089,(R u63 Z3266 63),Z4014⟩,⟨Z1197,Z2375,Z3593,Z4092⟩⟩,⟨⟨(R u1 Z421 1),(R Z1469 u31 31),Z2768,Z3868⟩,⟨Z671,(R u98 Z1737 98),(R Z3017 u90 90),Z3955⟩,⟨(R Z967 u84 84),(R u98 Z2158 98),Z3327,(R Z4032 u23 23)⟩,⟨Z1236,(R u34 (R u18 Z2551 18) 34),Z3641,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1305 18),(R (R (R Z2641 u99 99) u119 119) u123 123),Z3741⟩,⟨Z518,Z1513,(R (R Z2829 u23 23) u39 39),Z3903⟩,⟨Z780,Z1872,(R u63 Z3136 63),(R Z3977 u79 79)⟩,⟨Z1069,(R u48 Z2241 48),Z3467,Z4057⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1392 u95 95) u123 123),Z2690,Z3800⟩,⟨Z565,(R Z1552 u90 90),Z2922,Z3923⟩,⟨Z820,(R u104 Z2053 104),Z3222,(R Z3998 u109 109)⟩,⟨(R u82 Z1114 82),(R u48 Z2330 48),Z3560,Z4075⟩⟩,⟨⟨Z287,Z1439,Z2726,Z3841⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),Z2972,Z3941⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u34 Z2125 34),(R u63 (R u48 Z3270 48) 63),(R Z4018 u23 23)⟩,⟨Z1210,(R u48 (R Z2458 u47 47) 48),Z3613,Z4096⟩⟩,⟨⟨(R u65 Z437 65),Z1478,Z2781,Z3878⟩,⟨Z695,(R u98 (R Z1745 u66 66) 98),(R Z3092 u59 59),Z3959⟩,⟨(R u18 Z982 18),Z2174,Z3337,Z4036⟩,⟨Z1256,(R u98 (R u82 Z2577 82) 98),Z3651,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4153,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1344,Z2647,Z3760⟩,⟨Z524,Z1528,Z2866,(R Z3908 u109 109)⟩,⟨Z785,(R u34 Z1911 34),(R u63 Z3140 63),(R Z3981 u23 23)⟩,⟨(R u18 Z1077 18),Z2269,Z3493,Z4061⟩⟩,⟨⟨Z172,Z1399,Z2700,Z3816⟩,⟨Z597,(R Z1628 u31 31),(R Z2938 u59 59),Z3927⟩,⟨(R u18 (R u1 Z836 1) 18),Z2067,(R (R Z3226 u125 125) u128 128),Z4006⟩,⟨Z1126,Z2335,Z3575,(R Z4081 u107 107)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R (R Z1446 u84 84) u90 90),(R (R Z2749 u101 101) u119 119),Z3854⟩,⟨Z638,(R u34 Z1719 34),Z2991,Z3945⟩,⟨(R Z938 u23 23),(R u34 Z2135 34),(R u63 (R u48 Z3274 48) 63),(R (R Z4023 u23 23) u107 107)⟩,⟨Z1217,Z2499,Z3617,Z4100⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),Z2788,Z3882⟩,⟨Z718,Z1799,Z3111,(R (R Z3963 u23 23) u79 79)⟩,⟨Z1032,(R (R Z2195 u47 47) u59 59),Z3412,Z4043⟩,⟨Z1274,Z2594,Z3703,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4157,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1366 u31 31) u59 59),Z2655,Z3764⟩,⟨Z531,Z1535,(R Z2884 u40 40),Z3915⟩,⟨(R u48 Z792 48),(R u104 (R u98 Z1943 98) 104),Z3185,Z3985⟩,⟨(R u18 Z1089 18),Z2285,Z3500,Z4065⟩⟩,⟨⟨(R u1 Z205 1),Z1406,Z2706,Z3826⟩,⟨Z616,Z1643,Z2958,Z3933⟩,⟨(R u82 (R u65 Z862 65) 82),Z2080,(R u63 Z3234 63),Z4010⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u48 Z2344 48),Z3582,Z4087⟩⟩,⟨⟨(R u1 Z411 1),Z1454,Z2755,Z3861⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1731 98),Z3003,(R Z3950 u107 107)⟩,⟨Z962,(R u98 Z2151 98),Z3321,(R Z4028 u23 23)⟩,⟨Z1228,Z2537,Z3632,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z452 65),Z1501,Z2795,Z3886⟩,⟨Z723,(R u34 Z1815 34),(R (R Z3119 u123 123) u128 128),(R Z3967 u79 79)⟩,⟨Z1051,(R u48 Z2228 48),Z3439,Z4047⟩,⟨(R Z1283 u90 90),Z2604,Z3719,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4146,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1297 18),(R Z2619 u59 59),Z3733⟩,⟨(R (R Z510 u66 66) u90 90),Z1509,(R u63 Z2808 63),(R Z3900 u23 23)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1840 98),(R u63 Z3127 63),(R Z3974 u79 79)⟩,⟨Z1063,(R u48 Z2235 48),Z3462,Z4052⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4162,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1381,Z2678,Z3787⟩,⟨(R (R Z561 u79 79) u107 107),Z1546,(R (R Z2907 u119 119) u128 128),Z3920⟩,⟨Z814,(R u104 (R u103 Z2043 103) 104),Z3200,(R Z3995 u107 107)⟩,⟨(R u82 Z1108 82),(R Z2300 u47 47),Z3525,Z4072⟩⟩,⟨⟨(R u1 Z213 1),Z1426,Z2721,Z3835⟩,⟨Z628,(R (R Z1657 u95 95) u128 128),Z2965,Z3938⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2112 u107 107) u109 109),(R u63 (R u48 Z3267 48) 63),Z4015⟩,⟨Z1199,(R (R Z2377 u109 109) u112 112),Z3595,Z4093⟩⟩,⟨⟨(R u1 Z423 1),(R Z1470 u31 31),Z2773,Z3873⟩,⟨Z677,(R u98 Z1739 98),Z3071,Z3956⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3328,(R Z4033 u23 23)⟩,⟨Z1239,(R u34 (R u18 Z2557 18) 34),Z3642,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1306 18),(R (R Z2642 u119 119) u123 123),Z3756⟩,⟨Z519,Z1514,Z2859,Z3904⟩,⟨(R u48 Z781 48),(R Z1875 u39 39),(R u63 Z3137 63),(R Z3978 u79 79)⟩,⟨Z1072,(R u48 Z2242 48),Z3488,Z4058⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4166,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1393 u95 95) u123 123),(R Z2696 u84 84),Z3803⟩,⟨Z575,Z1606,(R Z2933 u59 59),Z3924⟩,⟨(R (R Z825 u79 79) u112 112),(R u104 Z2056 104),Z3223,Z4002⟩,⟨(R u82 Z1115 82),(R u48 Z2331 48),Z3561,Z4076⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1441 u84 84) u90 90),Z2733,Z3847⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),Z2978,Z3942⟩,⟨Z917,(R u34 Z2128 34),(R u63 Z3271 63),(R Z4019 u23 23)⟩,⟨Z1211,(R u48 (R (R Z2459 u40 40) u47 47) 48),Z3614,Z4097⟩⟩,⟨⟨(R u65 Z440 65),Z1490,Z2782,Z3879⟩,⟨Z701,Z1754,(R Z3093 u59 59),Z3960⟩,⟨(R u18 Z983 18),Z2179,Z3339,Z4037⟩,⟨Z1259,(R u98 (R u82 Z2583 82) 98),Z3661,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4154,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1355,Z2652,Z3761⟩,⟨Z525,Z1529,(R Z2880 u40 40),Z3911⟩,⟨(R u48 Z786 48),(R u34 Z1922 34),Z3177,(R Z3982 u23 23)⟩,⟨(R u18 Z1081 18),(R (R Z2271 u107 107) u112 112),Z3495,Z4062⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1400,Z2701,Z3818⟩,⟨Z612,(R Z1629 u31 31),Z2946,(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2070,(R (R Z3227 u125 125) u128 128),Z4007⟩,⟨Z1156,Z2339,Z3577,(R Z4082 u107 107)⟩⟩,⟨⟨(R u104 Z395 104),Z1447,(R (R (R Z2750 u101 101) u119 119) u125 125),Z3858⟩,⟨Z643,(R u34 Z1720 34),Z2992,Z3946⟩,⟨(R Z940 u23 23),(R u34 Z2137 34),Z3317,(R (R Z4024 u23 23) u109 109)⟩,⟨Z1218,Z2511,Z3618,Z4101⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z2789,Z3883⟩,⟨Z719,(R u34 Z1801 34),Z3112,(R Z3964 u79 79)⟩,⟨Z1043,(R (R Z2196 u47 47) u59 59),Z3417,Z4044⟩,⟨Z1277,Z2595,Z3706,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4158,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1367 u31 31) u59 59),Z2656,Z3765⟩,⟨Z532,Z1536,(R Z2885 u40 40),Z3916⟩,⟨(R u48 Z793 48),(R u98 Z1948 98),Z3187,Z3986⟩,⟨(R u18 Z1094 18),Z2286,Z3505,Z4066⟩⟩,⟨⟨(R u1 Z206 1),Z1407,Z2710,Z3829⟩,⟨Z617,Z1646,(R (R Z2959 u123 123) u125 125),Z3934⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,(R u63 Z3238 63),Z4011⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u48 Z2345 48),Z3585,Z4088⟩⟩,⟨⟨(R u1 Z414 1),Z1457,Z2757,Z3863⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1732 98),(R Z3013 u90 90),(R Z3951 u109 109)⟩,⟨Z963,(R u98 Z2152 98),Z3323,(R Z4029 u23 23)⟩,⟨(R Z1229 u84 84),Z2538,Z3635,(R Z4117 u107 107)⟩⟩,⟨⟨(R Z483 u2 2),Z1502,Z2799,Z3895⟩,⟨Z725,(R u104 (R u98 Z1836 98) 104),(R (R Z3120 u123 123) u128 128),(R Z3968 u79 79)⟩,⟨Z1052,(R u48 Z2229 48),Z3445,Z4048⟩,⟨(R Z1285 u90 90),Z2606,Z3721,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4147,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1299 18),(R Z2620 u59 59),Z3735⟩,⟨Z512,Z1510,(R u63 Z2811 63),Z3901⟩,⟨Z777,(R u98 Z1841 98),(R u63 Z3128 63),(R Z3975 u79 79)⟩,⟨Z1064,(R u48 Z2236 48),Z3463,(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1389 u95 95) u123 123),Z2679,Z3789⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1547 u90 90),Z2912,Z3921⟩,⟨Z815,(R u104 (R u103 Z2044 103) 104),Z3201,(R Z3996 u107 107)⟩,⟨(R u82 Z1109 82),(R Z2302 u47 47),Z3553,Z4073⟩⟩,⟨⟨(R u65 Z237 65),Z1427,Z2722,Z3837⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z2966,Z3939⟩,⟨(R u82 Z902 82),(R (R Z2116 u107 107) u109 109),(R u63 Z3268 63),Z4016⟩,⟨Z1200,(R u48 Z2448 48),Z3596,Z4094⟩⟩,⟨⟨(R u1 Z424 1),(R Z1471 u31 31),Z2776,Z3874⟩,⟨Z681,(R u98 Z1740 98),Z3087,Z3957⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z3333,Z4034⟩,⟨Z1248,(R u34 (R u18 Z2560 18) 34),Z3644,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1341,(R (R (R Z2645 u99 99) u119 119) u123 123),Z3758⟩,⟨Z520,Z1516,Z2860,Z3905⟩,⟨Z783,Z1905,(R u63 Z3138 63),(R Z3979 u79 79)⟩,⟨Z1074,Z2247,Z3489,Z4059⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1394,(R Z2697 u84 84),Z3806⟩,⟨Z588,Z1617,(R Z2934 u59 59),Z3925⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u104 Z2063 104) u112 112),(R (R Z3224 u125 125) u128 128),Z4004⟩,⟨(R u82 Z1120 82),(R u48 Z2332 48),Z3572,Z4077⟩⟩,⟨⟨Z302,(R (R Z1442 u84 84) u90 90),(R (R (R Z2747 u101 101) u119 119) u125 125),Z3848⟩,⟨Z634,(R u98 (R u65 Z1694 65) 98),Z2989,(R Z3943 u23 23)⟩,⟨Z926,(R u34 Z2131 34),(R u63 (R u48 Z3272 48) 63),(R Z4020 u23 23)⟩,⟨Z1212,(R u48 (R (R Z2460 u40 40) u47 47) 48),Z3615,Z4098⟩⟩,⟨⟨(R u65 Z441 65),(R Z1494 u95 95),Z2783,Z3880⟩,⟨Z704,Z1766,(R Z3094 u59 59),(R Z3961 u79 79)⟩,⟨(R u18 Z985 18),(R (R Z2191 u47 47) u59 59),Z3341,(R Z4039 u107 107)⟩,⟨Z1260,(R u98 (R u82 Z2586 82) 98),Z3670,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1363 u31 31) u59 59),Z2653,Z3762⟩,⟨Z529,Z1530,Z2881,Z3913⟩,⟨(R u48 Z787 48),(R u34 Z1924 34),Z3183,Z3983⟩,⟨(R u18 Z1082 18),Z2282,Z3496,Z4063⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1401,Z2703,Z3820⟩,⟨Z613,(R Z1630 u31 31),Z2947,(R Z3930 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2076,(R Z3229 u128 128),Z4008⟩,⟨(R (R Z1176 u71 71) u95 95),(R u48 Z2341 48),Z3578,(R Z4083 u109 109)⟩⟩,⟨⟨(R u104 Z399 104),Z1452,(R (R (R Z2752 u101 101) u119 119) u125 125),Z3859⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2994,Z3947⟩,⟨Z960,(R u98 Z2145 98),Z3318,(R Z4026 u23 23)⟩,⟨Z1222,Z2513,Z3619,Z4102⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2793,Z3884⟩,⟨Z720,(R u34 Z1802 34),Z3113,(R Z3965 u79 79)⟩,⟨(R Z1044 u23 23),Z2223,Z3418,Z4045⟩,⟨Z1280,Z2597,Z3716,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4159,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1369,Z2664,Z3767⟩,⟨Z541,Z1540,(R u104 Z2897 104),Z3917⟩,⟨(R u48 Z795 48),(R u98 Z1950 98),Z3196,Z3987⟩,⟨(R u18 Z1095 18),Z2295,Z3517,(R Z4068 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),Z1412,Z2712,Z3830⟩,⟨Z618,(R (R Z1654 u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z3935⟩,⟨(R u82 (R u65 Z866 65) 82),Z2086,(R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63),Z4012⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2348,Z3589,Z4090⟩⟩,⟨⟨(R u1 Z417 1),Z1466,Z2761,Z3864⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1735 98),(R Z3015 u90 90),Z3953⟩,⟨(R Z964 u84 84),(R u98 Z2154 98),Z3324,(R Z4030 u23 23)⟩,⟨(R Z1234 u84 84),Z2539,Z3637,(R Z4118 u107 107)⟩⟩,⟨⟨(R Z484 u2 2),Z1503,Z2802,Z3896⟩,⟨Z735,(R u104 (R u98 Z1837 98) 104),(R (R Z3122 u123 123) u128 128),(R (R Z3970 u79 79) u107 107)⟩,⟨Z1053,(R u48 Z2230 48),Z3449,Z4049⟩,⟨(R Z1286 u90 90),Z2613,Z3722,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1303 18),Z2624,Z3739⟩,⟨Z513,Z1512,(R u63 Z2817 63),Z3902⟩,⟨Z778,Z1860,(R u63 Z3135 63),(R Z3976 u79 79)⟩,⟨Z1065,(R u48 Z2240 48),Z3465,(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1390 u95 95) u123 123),Z2681,Z3799⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1551 u90 90),Z2919,(R Z3922 u23 23)⟩,⟨Z817,(R u104 (R u103 Z2047 103) 104),Z3220,(R Z3997 u109 109)⟩,⟨(R u82 Z1113 82),Z2329,Z3559,Z4074⟩⟩,⟨⟨(R (R Z244 u71 71) u101 101),Z1430,Z2724,Z3840⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),Z2971,(R Z3940 u79 79)⟩,⟨(R u82 Z912 82),(R u34 Z2122 34),(R u63 Z3269 63),(R Z4017 u23 23)⟩,⟨Z1202,(R u48 (R (R Z2456 u40 40) u47 47) 48),Z3602,Z4095⟩⟩,⟨⟨(R u1 Z426 1),(R Z1473 u31 31),Z2778,Z3875⟩,⟨Z692,(R u98 Z1742 98),Z3091,Z3958⟩,⟨(R u18 Z981 18),(R u98 Z2163 98),Z3335,Z4035⟩,⟨Z1251,(R u34 (R u18 Z2561 18) 34),Z3649,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1343,(R (R (R Z2646 u99 99) u119 119) u123 123),Z3759⟩,⟨Z522,Z1525,Z2863,(R Z3907 u107 107)⟩,⟨(R u48 Z784 48),(R u34 Z1910 34),(R u63 Z3139 63),(R Z3980 u79 79)⟩,⟨Z1076,Z2265,Z3491,Z4060⟩⟩,⟨⟨(R (R Z139 u71 71) u99 99),Z1395,(R Z2699 u84 84),Z3813⟩,⟨Z590,Z1618,(R Z2935 u59 59),Z3926⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,(R (R Z3225 u125 125) u128 128),Z4005⟩,⟨(R u82 Z1121 82),(R u48 Z2333 48),Z3574,Z4078⟩⟩,⟨⟨Z305,(R (R Z1444 u84 84) u90 90),(R (R Z2748 u119 119) u125 125),Z3849⟩,⟨Z637,(R u98 (R u65 Z1695 65) 98),Z2990,Z3944⟩,⟨Z937,(R u34 Z2134 34),(R u63 Z3273 63),(R Z4021 u23 23)⟩,⟨Z1216,Z2488,Z3616,Z4099⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),Z2787,Z3881⟩,⟨Z706,(R Z1769 u39 39),(R Z3096 u59 59),(R Z3962 u79 79)⟩,⟨Z1023,(R (R Z2193 u47 47) u59 59),Z3385,(R Z4040 u109 109)⟩,⟨Z1273,(R u98 (R u82 Z2587 82) 98),Z3697,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1364 u31 31) u59 59),Z2654,Z3763⟩,⟨Z530,Z1534,(R Z2883 u40 40),Z3914⟩,⟨(R u48 Z790 48),(R u104 (R u98 Z1942 98) 104),Z3184,Z3984⟩,⟨(R u18 Z1087 18),Z2283,Z3498,Z4064⟩⟩,⟨⟨Z194,Z1404,Z2704,Z3823⟩,⟨Z614,(R Z1631 u31 31),Z2948,Z3932⟩,⟨(R u82 (R u65 Z859 65) 82),Z2077,(R u63 Z3232 63),Z4009⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2343 48),Z3579,(R Z4084 u109 109)⟩⟩,⟨⟨(R Z400 u71 71),Z1453,Z2753,Z3860⟩,⟨Z652,(R u98 Z1730 98),Z2997,Z3948⟩,⟨Z961,(R u98 Z2148 98),Z3319,(R Z4027 u23 23)⟩,⟨Z1223,Z2525,Z3620,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u65 Z450 65),Z1500,Z2794,Z3885⟩,⟨Z722,(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),(R Z3966 u79 79)⟩,⟨(R Z1046 u23 23),(R u48 Z2224 48),Z3437,Z4046⟩,⟨(R Z1282 u90 90),Z2600,Z3718,(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1370,Z2671,Z3773⟩,⟨Z546,Z1541,(R u104 Z2901 104),Z3918⟩,⟨(R u48 Z796 48),(R u104 (R u103 Z2040 103) 104),Z3198,Z3988⟩,⟨(R u82 Z1103 82),(R Z2297 u47 47),Z3521,(R Z4069 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),Z1413,Z2713,Z3831⟩,⟨Z621,(R (R Z1655 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z3936⟩,⟨(R u18 Z890 18),Z2088,(R u63 Z3265 63),Z4013⟩,⟨Z1182,Z2374,Z3591,Z4091⟩⟩,⟨⟨(R u1 Z420 1),(R Z1468 u31 31),Z2762,Z3866⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1736 98),(R Z3016 u90 90),Z3954⟩,⟨(R Z966 u84 84),(R u98 Z2157 98),Z3325,(R Z4031 u23 23)⟩,⟨Z1235,Z2541,Z3639,(R Z4119 u107 107)⟩⟩,⟨⟨Z486,Z1504,Z2804,(R Z3897 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),(R u104 (R u98 Z1838 98) 104),(R u63 Z3125 63),(R (R Z3971 u79 79) u109 109)⟩,⟨Z1057,Z2231,Z3452,Z4050⟩,⟨(R u18 Z1290 18),(R Z2615 u59 59),Z3724,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
