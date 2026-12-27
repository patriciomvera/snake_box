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
private def s2076580 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953526455) (lf 62129856913457) (lf 136349106503696)) (node (lf 1237015) (lf 1728707) (lf 8255266907) (lf 12886327360)) (node (lf 35736342749213) (lf 1540279456911474758) (lf 3195173) (lf 16913031292)) (node (lf 97318524510375) (lf 61029942616135) (lf 3490145) (lf 97318524510375))) (node (node (lf 2617434119) (lf 11585104750433446281258) (lf 13651140117478999998514) (lf 131951596797976)) (node (lf 100065759912082) (lf 7047028807) (lf 139104597410012) (lf 12214517814)) (node (lf 106113677893777) (lf 136903761928345) (lf 3408183) (lf 15704342629)) (node (lf 16174817457) (lf 62129454243913) (lf 3285391) (lf 16174817457))) (node (node (lf 10403029131) (lf 68723570860085) (lf 68727597867061) (lf 136349911810076)) (node (lf 50031738724379) (lf 1679501) (lf 8657969217) (lf 131953878499386)) (node (lf 12282290311) (lf 8389369947) (lf 3506497) (lf 136355683172466)) (node (lf 133053390676114) (lf 61030076604459) (lf 3408249) (lf 133053390676114))) (node (node (lf 5570256915) (lf 1581121) (lf 13872528070710125199416) (lf 16643981342)) (node (lf 121506840682645) (lf 102158438020455122562727954) (lf 3244303) (lf 1597526)) (node (lf 58827831877675) (lf 1585337443753328672) (lf 3359063) (lf 58827831877675)) (node (lf 101717107957911) (lf 110016824868412175078228012) (lf 3473791) (lf 101717107957911)))) (node (node (node (lf 1204359) (lf 136901614297241) (lf 13577380161132323209264) (lf 10200834072)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 68727732084829) (lf 1425498)) (node (lf 2214846489) (lf 1777753) (lf 3326245) (lf 15704342614)) (node (lf 11812593834) (lf 61029808136231) (lf 3195235) (lf 11812593834))) (node (node (lf 91269532549255) (lf 103916399648939) (lf 134706483585203) (lf 10469228572)) (node (lf 84628054252200188107210772) (lf 1908937) (lf 1056891) (lf 131953610063926)) (node (lf 319523) (lf 51133398278171) (lf 3359035) (lf 128658296356966)) (node (lf 63225878470707) (lf 16175145191) (lf 3506545) (lf 63225878470707))) (node (node (lf 112159850864778) (lf 68723839311925) (lf 139104933028083) (lf 12214255646)) (node (lf 50029859659787) (lf 1679505) (lf 3195139) (lf 12885450816)) (node (lf 127005875364007) (lf 68725718605853) (lf 3227973) (lf 127005875364007)) (node (lf 7852204085) (lf 130307900334251) (lf 3506553) (lf 7852204085))) (node (node (lf 14161191059) (lf 11806492703664571351072) (lf 136904835801273) (lf 12482723875)) (node (lf 8117414157133615939732) (lf 6241853525) (lf 3375385) (lf 1597541)) (node (lf 102816082649227) (lf 63229100089443) (lf 3490135) (lf 102816082649227)) (node (lf 101167352135846) (lf 139104396091597) (lf 85771570872336) (lf 101167352135846)))) (node (node (node (lf 1597587) (lf 16711622809) (lf 16175177905) (lf 105563317338136)) (node (lf 47830836371475) (lf 1679561) (lf 68727329366109) (lf 16107552880)) (node (lf 2214830105) (lf 5973401625) (lf 3162411) (lf 16912449622)) (node (lf 62126769446957) (lf 128108608643239) (lf 3424615) (lf 62126769446957))) (node (node (lf 13490135177) (lf 103366643826842) (lf 134156727763122) (lf 105563585773596)) (node (lf 7969714099905612644488) (lf 58829979607051) (lf 8658067577) (lf 105565599039546)) (node (lf 1315106070263595042) (lf 67626072694811) (lf 3506491) (lf 138553901154406)) (node (lf 92487031319405306755432466) (lf 16712081641) (lf 3473779) (lf 92487031319405306755432466))) (node (node (lf 11879456905) (lf 95509714816837451367415836) (lf 136355885498580) (lf 1597470)) (node (lf 85232590957988797898440714) (lf 16174915729) (lf 3293443) (lf 12885729344)) (node (lf 1515687) (lf 6241755165) (lf 3162439) (lf 1515687)) (node (lf 1499191) (lf 15839617194) (lf 3375485) (lf 1499191))) (node (node (lf 12013756563) (lf 106115490054304) (lf 136904768684216) (lf 737315)) (node (lf 18144022454295) (lf 14832804051) (lf 3244315) (lf 15705071722)) (node (lf 102266259726474) (lf 128658297348290) (lf 3490139) (lf 102266259726474)) (node (lf 1515577) (lf 138554573168844) (lf 105562780467216) (lf 1515577)))) (node (node (node (lf 2617319431) (lf 67624059232283) (lf 64329148555315) (lf 10201284632)) (node (lf 47832446984199) (lf 56630687899719) (lf 114852675792889672658288700) (lf 102266795671606)) (node (lf 4362346521) (lf 8120901705) (lf 3162419) (lf 16107044954)) (node (lf 16174686383) (lf 15571148966) (lf 3539307) (lf 16174686383))) (node (node (lf 5033287691) (lf 35738222026805) (lf 68727597867123) (lf 126454307012636)) (node (lf 7969822190145161560200) (lf 7315497035) (lf 8658034801) (lf 12482986042)) (node (lf 1324114368157466630) (lf 12765696388194831515674) (lf 3375425) (lf 138554169589866)) (node (lf 133603213598867) (lf 61030211084331) (lf 3309941) (lf 133603213598867))) (node (node (lf 1812127763) (lf 139101174472861) (lf 70926621122617) (lf 15435874334)) (node (lf 102264984453258) (lf 50033618214931) (lf 3482023) (lf 133053792796736)) (node (lf 1908913) (lf 139103053652125) (lf 3162443) (lf 1908913)) (node (lf 1396146674501828646) (lf 62129722712109) (lf 3359103) (lf 1396146674501828646))) (node (node (lf 86321931657363) (lf 581699) (lf 8389615675) (lf 16643981347)) (node (lf 1288047087694594062) (lf 14564368533) (lf 3440927) (lf 16241942642)) (node (lf 4094009387) (lf 860261) (lf 3375457) (lf 4094009387)) (node (lf 66524279136281) (lf 1648379043718709350) (lf 126453501706256) (lf 66524279136281))))) (node (node (node (node (lf 548875) (lf 106115288719513) (lf 13577380161132323242088) (lf 138548129792016)) (node (lf 17044108140563) (lf 1859779) (lf 8255266875) (lf 1425475)) (node (lf 2214846493) (lf 1540279456911474710) (lf 3227941) (lf 737366)) (node (lf 96768768688294) (lf 57731273252903) (lf 3514795) (lf 96768768688294))) (node (node (lf 4764917767) (lf 11585104750433446281242) (lf 13651140116928103333938) (lf 133051108442136)) (node (lf 100065759912070) (lf 7047159881) (lf 139104597409980) (lf 12214550582)) (node (lf 106113677861009) (lf 136354006204616) (lf 3424567) (lf 16107044965)) (node (lf 132504104607889) (lf 66528037642313) (lf 3375473) (lf 132504104607889))) (node (node (lf 11476885643) (lf 68723570860077) (lf 112434528969722038816768052) (lf 138548935098396)) (node (lf 32437673615379) (lf 15906611405) (lf 1056833) (lf 133053390143546)) (node (lf 15503646887) (lf 6241869853) (lf 3522881) (lf 138554706460786)) (node (lf 3825639475) (lf 109412288176133265261609034) (lf 3424633) (lf 3825639475))) (node (node (lf 5570453523) (lf 35738222010417) (lf 13872528070710125068344) (lf 16912449566)) (node (lf 121508719763613) (lf 116562394103954) (lf 3178773) (lf 737347)) (node (lf 58827831861259) (lf 193522637176864) (lf 3408215) (lf 58827831861259)) (node (lf 101717107859607) (lf 139104396091627) (lf 3506559) (lf 101717107859607)))) (node (node (node (lf 1597575) (lf 12953526425) (lf 13577380161132188991536) (lf 11678187544)) (node (lf 47830433718279) (lf 1646787) (lf 68727732084797) (lf 1425509)) (node (lf 2214846481) (lf 5973401685) (lf 3162407) (lf 16107044950)) (node (lf 11812593830) (lf 13208364209916567371846) (lf 3309923) (lf 11812593830))) (node (node (lf 84122371432583) (lf 102816351084699) (lf 133605898215603) (lf 11678220316)) (node (lf 84628054252200188107210760) (lf 15638143177) (lf 1056879) (lf 133053121708086)) (node (lf 352291) (lf 51133398212635) (lf 3391803) (lf 131956831289446)) (node (lf 63225610002451) (lf 136904835915977) (lf 3359091) (lf 63225610002451))) (node (node (lf 17043571204107) (lf 35738221912093) (lf 136905641320661) (lf 12482723870)) (node (lf 50031738740763) (lf 1974473) (lf 3227907) (lf 13087801408)) (node (lf 127005338427527) (lf 8389369941) (lf 3260741) (lf 127005338427527)) (node (lf 4094074901) (lf 15839617250) (lf 3539321) (lf 4094074901))) (node (node (lf 10403111059) (lf 11806492703664571285536) (lf 136905574121688) (lf 12885426211)) (node (lf 8117414157133615939724) (lf 7852466261) (lf 3424537) (lf 15435874371)) (node (lf 129205167055019) (lf 106993846205060452603936802) (lf 3539287) (lf 129205167055019)) (node (lf 101167352135830) (lf 138554573168874) (lf 9663922192) (lf 101167352135830)))) (node (node (node (lf 106662426919046) (lf 1531963) (lf 132506990739632) (lf 10201096216)) (node (lf 30238650327047) (lf 1745097) (lf 68727329235005) (lf 16241770610)) (node (lf 2214830097) (lf 66526426882121) (lf 3244331) (lf 827482)) (node (lf 62126769446929) (lf 15571149026) (lf 3457383) (lf 62126769446929))) (node (node (lf 1138699) (lf 103366643761306) (lf 1099011914909499570) (lf 10469531676)) (node (lf 7969822190145161576596) (lf 12175328511995280900106) (lf 8658067569) (lf 12482797626)) (node (lf 1368103) (lf 12765696388745191374922) (lf 3522875) (lf 131957099724906)) (node (lf 102816619585683) (lf 16712016073) (lf 3506547) (lf 102816619585683))) (node (node (lf 792721505079361672) (lf 106115557187741) (lf 138554908754132) (lf 704542)) (node (lf 102814874558611) (lf 131955087179920) (lf 3326211) (lf 126456722931776)) (node (lf 1368201) (lf 8389369885) (lf 3211591) (lf 1368201)) (node (lf 31339772796967) (lf 15772434602) (lf 3391869) (lf 31339772796967))) (node (node (lf 14161240211) (lf 106115489988768) (lf 8389615731) (lf 15435874339)) (node (lf 18144022454287) (lf 16443416787) (lf 3326235) (lf 16107044931)) (node (lf 128654538793098) (lf 133056343859394) (lf 3539291) (lf 128654538793098)) (node (lf 35737953558581) (lf 7584211051) (lf 9664225296) (lf 35737953558581)))) (node (node (node (lf 4764803079) (lf 32439015923739) (lf 64329148424243) (lf 10201374744)) (node (lf 100615582834835) (lf 56630687883271) (lf 114852675792889672121417788) (lf 105565330604086)) (node (lf 4362346513) (lf 5973286937) (lf 3277107) (lf 16241279066)) (node (lf 106114751783057) (lf 15503999142) (lf 3244397) (lf 106114751783057))) (node (node (lf 2885902347) (lf 35738222026797) (lf 68727329415253) (lf 128653330300956)) (node (lf 1269787) (lf 7315628109) (lf 1056889) (lf 12483076154)) (node (lf 12282355879) (lf 1810525) (lf 3408193) (lf 133057014022256)) (node (lf 102266796662930) (lf 59930565173323) (lf 3342709) (lf 102266796662930))) (node (node (lf 3422740499) (lf 105565801365660) (lf 70926621024313) (lf 15704342558)) (node (lf 1286173) (lf 63228026183699) (lf 3514795) (lf 136352327729216)) (node (lf 1908921) (lf 121510263619740) (lf 3342667) (lf 1908921)) (node (lf 1396146674501828630) (lf 68727060930637) (lf 3383707) (lf 1396146674501828630))) (node (node (lf 117108525703317) (lf 614467) (lf 8255332459) (lf 16912449571)) (node (lf 1288047087694561294) (lf 16443482325) (lf 3490079) (lf 16643981379)) (node (lf 4094042157) (lf 893029) (lf 3408225) (lf 4094042157)) (node (lf 35737953542169) (lf 1974385) (lf 128652524994576) (lf 35737953542169))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416639129) (lf 111225898279995991999184944) (lf 85772107743256)) (node (lf 47830433718291) (lf 630857) (lf 8255135803) (lf 1597614)) (node (lf 18144022437905) (lf 1540279456911376406) (lf 3260709) (lf 827478)) (node (lf 96768768688294) (lf 61029808365639) (lf 3539297) (lf 96768768688294))) (node (node (lf 4765048839) (lf 11585104750433446215706) (lf 134706483716307) (lf 136349643374616)) (node (lf 100065692762246) (lf 7047028745) (lf 139104597278908) (lf 126456051843126)) (node (lf 105563922071696) (lf 119311240331416) (lf 3506487) (lf 16241279077)) (node (lf 1466419) (lf 136905372803303) (lf 3457393) (lf 1466419))) (node (node (lf 86321394720907) (lf 68723570860061) (lf 112434676543674628493180980) (lf 286750)) (node (lf 50029859659795) (lf 15906480269) (lf 3162371) (lf 136351925076026)) (node (lf 15503515783) (lf 68725718605909) (lf 3547567) (lf 138555109113976)) (node (lf 4094074931) (lf 109412288176133265261609002) (lf 3449251) (lf 4094074931))) (node (node (lf 10403094675) (lf 35738222010401) (lf 13872528070709319761976) (lf 1425443)) (node (lf 6936696433977169445004) (lf 6241820755) (lf 3277077) (lf 1597530)) (node (lf 10994520700901422022666) (lf 193522637144096) (lf 3424599) (lf 10994520700901422022666)) (node (lf 100617327796375) (lf 132507057873101) (lf 3539327) (lf 100617327796375)))) (node (node (node (lf 1204363) (lf 16711688377) (lf 16175177961) (lf 100065759117336)) (node (lf 47832447000599) (lf 1679555) (lf 68727732019293) (lf 15436464230)) (node (lf 4362346527) (lf 5973401673) (lf 3211559) (lf 16241279062)) (node (lf 11745444006) (lf 13208364209916567371814) (lf 3342691) (lf 11745444006))) (node (node (lf 10268778631) (lf 846779546229620890) (lf 134156727894226) (lf 100066027552796)) (node (lf 101715094462613) (lf 15638012041) (lf 1007727) (lf 136351656640566)) (node (lf 417827) (lf 67626206978075) (lf 3440955) (lf 133056342933606)) (node (lf 92484965266054652776169490) (lf 16712016103) (lf 3391859) (lf 92484965266054652776169490))) (node (node (lf 17043571204103) (lf 68723839311917) (lf 139104664576213) (lf 12885426206)) (node (lf 50031738707987) (lf 1646737) (lf 3260675) (lf 12885606464)) (node (lf 127005875298439) (lf 6241820701) (lf 3293509) (lf 127005875298439)) (node (lf 7852236853) (lf 129758144512170) (lf 3187075) (lf 7852236853))) (node (node (lf 12013723795) (lf 11806492703664302850080) (lf 136905574121656) (lf 1597475)) (node (lf 8117414155484147122316) (lf 7852433429) (lf 3490073) (lf 15436636262)) (node (lf 129204361715851) (lf 106994141370980030466244642) (lf 3359067) (lf 129204361715851)) (node (lf 101167352037526) (lf 131957302051020) (lf 11678122000) (lf 101167352037526)))) (node (node (node (lf 1105927) (lf 33539064487963) (lf 1990771) (lf 13087473688)) (node (lf 47830836371463) (lf 1745101) (lf 114852675792889672658419804) (lf 16644423800)) (node (lf 4362346525) (lf 66526426882073) (lf 3309867) (lf 15435874394)) (node (lf 12953460911) (lf 127558852821158) (lf 3391851) (lf 12953460911))) (node (node (lf 1812062219) (lf 102816283967642) (lf 133605831098546) (lf 10469687324)) (node (lf 7969822186296669536392) (lf 1679437) (lf 1056893) (lf 13087752250)) (node (lf 56628540137479) (lf 12765696388745191374874) (lf 3277117) (lf 133056611369066)) (node (lf 133603213631667) (lf 1925227) (lf 3539315) (lf 133603213631667))) (node (node (lf 1812111379) (lf 139101174472891) (lf 138555110105300) (lf 737310)) (node (lf 102814874558603) (lf 1728595) (lf 3350935) (lf 128655746220096)) (node (lf 1908903) (lf 105181121517887267174711324) (lf 3293511) (lf 1908903)) (node (lf 31339772698647) (lf 1941613) (lf 3416479) (lf 31339772698647))) (node (node (lf 14161436819) (lf 106115221553312) (lf 8389615723) (lf 15704342563)) (node (lf 18144022421519) (lf 14832836821) (lf 3359007) (lf 16107724912)) (node (lf 128655344099466) (lf 133056612294850) (lf 3244381) (lf 128655344099466)) (node (lf 35737953558553) (lf 7584211047) (lf 9664380944) (lf 35737953558553)))) (node (node (node (lf 2617368583) (lf 67623924949019) (lf 13651140117479000129618) (lf 126454038577176)) (node (lf 100615582834823) (lf 12027736542807803314182) (lf 139104664527069) (lf 12214362166)) (node (lf 88521223381137) (lf 8120901657) (lf 3309875) (lf 16643981402)) (node (lf 132504104607919) (lf 1908841) (lf 3309933) (lf 132504104607919))) (node (node (lf 5033385995) (lf 35738222026781) (lf 68727329415221) (lf 131951865233436)) (node (lf 32437673631771) (lf 1810637) (lf 8658034753) (lf 126456320278586)) (node (lf 11745419399) (lf 6241869909) (lf 3440961) (lf 136355548954736)) (node (lf 133053390700723) (lf 61030076801099) (lf 3252619) (lf 133053390700723))) (node (node (lf 5570224147) (lf 138551351550138) (lf 66527500640313) (lf 16107044894)) (node (lf 33537051025429) (lf 102157552558725185994768402) (lf 3547567) (lf 138551351017536)) (node (lf 1044936280432230536) (lf 6241853473) (lf 3277139) (lf 1044936280432230536)) (node (lf 1396146674501730326) (lf 68727060930605) (lf 3408255) (lf 1396146674501730326))) (node (node (lf 116558434312338) (lf 680003) (lf 8255332443) (lf 12215238710)) (node (lf 1318945) (lf 14832803989) (lf 3522847) (lf 16644595832)) (node (lf 7315267629) (lf 958565) (lf 3440993) (lf 7315267629)) (node (lf 66524816023605) (lf 62129856946281) (lf 131951059927056) (lf 66524816023605))))) (node (node (node (node (lf 1138823) (lf 16711622839) (lf 13577380161132323242032) (lf 10200793112)) (node (lf 30238650343447) (lf 696393) (lf 2072701) (lf 1425494)) (node (lf 35736342749209) (lf 1540278906820018198) (lf 3309861) (lf 15435874390)) (node (lf 96768768688294) (lf 61029808365607) (lf 3162467) (lf 96768768688294))) (node (node (lf 11208417415) (lf 11585104749883086422042) (lf 134706483716275) (lf 138548666662936)) (node (lf 1253401) (lf 1777865) (lf 139104060407996) (lf 128655075131446)) (node (lf 105563922038928) (lf 67626206978131) (lf 3522871) (lf 16912449637)) (node (lf 63225610018867) (lf 132506789404873) (lf 3482023) (lf 63225610018867))) (node (node (lf 112710479126669) (lf 35738221977629) (lf 112434676557187076642734132) (lf 1425438)) (node (lf 32437673615371) (lf 1974477) (lf 3187075) (lf 138550948364346)) (node (lf 100617059360903) (lf 68725718605901) (lf 3178821) (lf 100617059360903)) (node (lf 7852171315) (lf 109412288176132714901618730) (lf 3473785) (lf 7852171315))) (node (node (lf 12013707411) (lf 11806492703664571351088) (lf 136905641107641) (lf 12214255651)) (node (lf 8117288054694580748428) (lf 7852433491) (lf 3293461) (lf 827459)) (node (lf 10994736873683535806474) (lf 1859683) (lf 3473751) (lf 10994736873683535806474)) (node (lf 828762948696850582) (lf 139104127639757) (lf 83572547584016) (lf 828762948696850582)))) (node (node (node (lf 1597579) (lf 136902151184537) (lf 132507057856689) (lf 102264782405656)) (node (lf 30238650327059) (lf 1745091) (lf 68727731888189) (lf 15704899690)) (node (lf 35736342732825) (lf 8120901719) (lf 3309863) (lf 16643981398)) (node (lf 1450033) (lf 13208364209366475784230) (lf 3359079) (lf 1450033))) (node (node (lf 10268844169) (lf 103366643826858) (lf 134156727894194) (lf 102265050841116)) (node (lf 6789122479188201341064) (lf 58829979623499) (lf 210015311839342) (lf 138550679928886)) (node (lf 811043) (lf 50033349713947) (lf 3473723) (lf 136354877866086)) (node (lf 92487031301390908245950482) (lf 136905372803273) (lf 3424627) (lf 92487031301390908245950482))) (node (node (lf 1215980696489771014) (lf 68723839311901) (lf 139104933028053) (lf 548894)) (node (lf 50031738707979) (lf 1974417) (lf 3285391) (lf 12885639232)) (node (lf 1450151) (lf 8389369933) (lf 3342661) (lf 1450151)) (node (lf 7852171285) (lf 129758144512170) (lf 3219847) (lf 7852171285))) (node (node (lf 14161207443) (lf 106115490054320) (lf 136905573990584) (lf 704547)) (node (lf 8117414157133615890572) (lf 14564368595) (lf 3522841) (lf 15704342595)) (node (lf 129205167022219) (lf 133606435250403) (lf 3391835) (lf 129205167022219)) (node (lf 100617260679318) (lf 138554371817676) (lf 100065222246416) (lf 100617260679318)))) (node (node (node (lf 1006706695) (lf 67624059232307) (lf 67627817787443) (lf 10201251864)) (node (lf 47832447049751) (lf 116561924391106) (lf 114852675792889672658419772) (lf 16912859260)) (node (lf 2214797329) (lf 8120901717) (lf 3326251) (lf 15704342618)) (node (lf 11879702673) (lf 127558852821158) (lf 3457387) (lf 11879702673))) (node (node (lf 2885804043) (lf 1548349) (lf 2007157) (lf 10469720092)) (node (lf 7969822190145161576584) (lf 6241755211) (lf 8658067521) (lf 12482953274)) (node (lf 1324087979878400006) (lf 12765696388745191309338) (lf 3350935) (lf 136355146301546)) (node (lf 133602945163411) (lf 61030211084363) (lf 3277173) (lf 133602945163411))) (node (node (lf 3422724115) (lf 139100906021021) (lf 2039929) (lf 827422)) (node (lf 85772310036618) (lf 63228026216531) (lf 3449251) (lf 131954281152576)) (node (lf 1515697) (lf 139103053717661) (lf 3342663) (lf 1515697)) (node (lf 30239992635415) (lf 68727060930667) (lf 3506557) (lf 30239992635415))) (node (node (lf 10182981059645553156114) (lf 1597507) (lf 8389615707) (lf 16107044899)) (node (lf 1288047087694594070) (lf 16443449557) (lf 3408159) (lf 16241279043)) (node (lf 3288703019) (lf 827491) (lf 3318163) (lf 3288703019)) (node (lf 66524816023607) (lf 7449960551) (lf 9664413712) (lf 66524816023607)))) (node (node (node (lf 4764852231) (lf 11584825526706189451290) (lf 13651140117479000129586) (lf 128653061865496)) (node (lf 83573018345606) (lf 5973286983) (lf 139104664527037) (lf 13087719478)) (node (lf 106113677893785) (lf 136903762026649) (lf 3359031) (lf 16912449626)) (node (lf 12953460881) (lf 66528037642343) (lf 3211631) (lf 12953460881))) (node (node (lf 5033517067) (lf 68723839311931) (lf 68727597867093) (lf 133051376877596)) (node (lf 50029859676187) (lf 1941709) (lf 1056881) (lf 128655343566906)) (node (lf 15503581351) (lf 6241869901) (lf 3473729) (lf 138554572243056)) (node (lf 133053122240658) (lf 61030076801067) (lf 3375481) (lf 133053122240658))) (node (node (lf 3422773267) (lf 138551150198940) (lf 13872528070710125199448) (lf 16241279006)) (node (lf 51131384569883) (lf 102158438002440724053245970) (lf 3383707) (lf 704579)) (node (lf 1400875) (lf 193522637176920) (lf 3342675) (lf 1400875)) (node (lf 1396146124410372118) (lf 110016382146554406048989228) (lf 3441023) (lf 1396146124410372118))) (node (node (lf 116558702747794) (lf 811075) (lf 8255332411) (lf 12483674170)) (node (lf 18144022470681) (lf 16443416725) (lf 3178789) (lf 16912449603)) (node (lf 7315365933) (lf 1892455) (lf 3473761) (lf 7315365933)) (node (lf 66524816023577) (lf 62129856946225) (lf 133050571571216) (lf 66524816023577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a423a3c2a7052d 0x13d23a4c68d07ea 0x3dc29c874b8bb6 0x1d3e2ed85388e9b) (w 0x4343a8c0cb01ed 0x1d4e38e86610d8a 0x8c22a1c4dd0a85 0x17142e147558176)) (q (w 0xf2a3acc53d0eaf 0x13742e5475b884a 0xe4a3aec4fd08c6 0x17142be475f86de) (w 0xd943b1c5c30ec3 0xd923b3c4630ecb 0xe7c22f4769821a 0x1db63a585788ed7))) (q (q (w 0x137e26f85d9095d 0x15e23b7c5db0b7d 0x176c2ec47718bb6 0x12bc3bac5790ee7) (w 0x14a23bcc3650eef 0x1dee2bc85298bb6 0x164a3bec11b06c9 0x1dfe1c7859389b2)) (q (w 0x1e060f7815103d5 0x11823b9c7730b7d 0x1dbc28f47838b7e 0x1e1614183ca8edf) (w 0x168a3c3c1f103d5 0x1e2e2ec87898bb6 0xb3616482cd052d 0x13f23c6c331095d)))) (q (q (q (w 0x16f42cd478f89ba 0xf8614483e10a92 0x7aa2cdc16b0319 0xd0c31e4791836a) (w 0xdbc1e547938e32 0x1e5e2f184ae8f2b 0x13f425784dd0bc9 0x1e6e04b87508f33)) (q (w 0x5ac325479d821a 0x2040f5479f8c8e 0xe3c09981ee8f43 0x120424186b88f47) (w 0xfcc1fb872a8f4b 0x1ea606580f88f4f 0x9b41b2845d0811 0x117629c85790b46))) (q (q (w 0x14623d5c1b90025 0x6bc27f85198b9a 0x7dc0ec47ad8262 0x1ec611f82668f5f) (w 0x12c42208241092d 0x163e3c4858e8483 0x14e23c4c2370ea9 0x8fc13482210a52)) (q (w 0xe523d9c4b5021a 0x112421847b58292 0x1ee61f183ca8f6f 0x1eee2e985d50af5) (w 0x4a3dec2570461 0x160c2c047bf8dc2 0xd8c3e1c5410f83 0x1f1e26b85228f8b))))) (q (q (q (q (w 0x14ea3e4c76d06c5 0x4a3e5c5d30baa 0x15b23e6c0d301aa 0x1f3e2bc856d8bb6) (w 0x1f4635c84770d8d 0x14aa3e9c4db0a61 0x1f5627b852b8baa 0x4a3e9c7d30ae1)) (q (w 0x15b42e847d78dca 0x1f6e3e2826a8fb3 0x4a3eec7010025 0x1ad400947df8d96) (w 0x177e2ef84ae8d6b 0x118a3f0c5db0a3d 0x1f8429c47598eb2 0x1f960d282228fc7))) (q (q (w 0x7743f3c4db0a49 0x17142b247e989f6 0xc143f6c4f90fd7 0x1fc62ed85608fdf) (w 0x1f1c27c47f38b7e 0x1fde03580a48feb 0x1c3a3fcc69f0025 0x1fee36686a103ee)) (q (w 0x1ab23fec30f0cc1 0x15e23ffc6a1061e 0x17542e948018fe2 0x201626d84fa9007) (w 0x136e26d858106c5 0x146a403c4730931 0x133e28281b1099e 0x14222a3c5470511)))) (q (q (q (w 0x63226ac13109aa 0x1584182450982d2 0x202e224846e9013 0x9aa406c15508e1) (w 0x5ac0c2480f8f86 0x204e0b583d09023 0x148240ac19d04dd 0x77c11188178a56)) (q (w 0x206e224842e9033 0x158c40ec5d50add 0x2086224846a903f 0x208e26184bb0db5) (w 0x209609f83a90731 0x11c2413c4bb0d59 0x121438b482982b2 0x1bd23d2c7a50d7e))) (q (q (w 0x196a415c6ed07ea 0xe62416c65d07e6 0x5240c6482f8292 0x8fc11e86429063) (w 0x9ac3a785d89067 0x1424009474f895e 0xe6a41ac6510c96 0x1a1400948378506)) (q (w 0x20ee1b4865a9073 0x12ec397483d8cbe 0x21060b48188907f 0x210e1fb83f50e65) (w 0x4ec422c1950315 0x1e663cc80fa908f 0x212625f84bb0e79 0x212e04d81b303d5)))))) (q (q (q (q (q (w 0x1a3a426c4d90b49 0x1a52427c69107e6 0xfc2428c687061e 0xa541694853857e) (w 0x17142d748558526 0x16ae2ed85aa8b5f 0x148242bc7cb04d1 0x8ba290c5ad0baa)) (q (w 0x16fc2324859834a 0x104c16383ee90b7 0x217629c826887df 0x1427f85cd0989) (w 0xe74230485f8262 0x218e18e846290c3 0x8c2432c4390cc1 0x17542d64867846e))) (q (q (w 0xbe617c807e8b5b 0x12432c8650cc5 0x77a262c4c7098a 0x1192263c221102e) (w 0x1a1a434c1dd0ede 0x7dc312486b8316 0x97c137486d83ea 0x1a02438c1a110df)) (q (w 0x1a62439c67d03ee 0xb2c14b487583ea 0x137626e853290ef 0x1742299c1f910c5) (w 0x7dc13648638a52 0x21ee3b1846490f3 0x14fa43ec3e30799 0x10dc25044d989b2)))) (q (q (q (w 0x4cc0af818c90ff 0x220e0b581889103 0x129226cc4d90b49 0x7622d2c437046e) (w 0xf8c2504817902e 0x221e0fb864c910b 0x76a444c1a90845 0x165a3f1c2690fc6)) (q (w 0x53c0c445978b4e 0x222e0d482228b4f 0x129a2cac5d50b29 0x1374110488d87aa) (w 0x135c29181d8911f 0x148e21b846289af 0x62a2acc5cd0ab1 0xe741cb4891831e))) (q (q (w 0x224e09981dc872f 0x1b6a44ac3d70935 0xf5c203489783f2 0x16462e285909133) (w 0x118a44dc2f1052d 0xe74238489d862a 0x11ac0ad846e913f 0x228e0b6818c9143)) (q (w 0x7ba452c2a9052d 0x6d411a48a7836a 0x22ae17b84a09153 0x22b625a84c30db9) (w 0x16a2407c80f06c1 0x6d43c045a98b06 0x22be17d842c8f03 0x1a5a3f1c4a90fc5))))) (q (q (q (q (w 0x133c09848b1894a 0x22ce0e38417099f 0x22d607b87ed0605 0x3dc45bc76d06c1) (w 0x22ee04480f69173 0x13da45ec1b50869 0x5241cd48bf8baa 0x12bc3b984629183)) (q (w 0xd82461c4390ee7 0x20742ee47778eee 0xd042578333118b 0xdbc21648c7896a) (w 0x1f563ea82249193 0x3ea465c0bd1176 0x9a2466c1db0fea 0x9a2467c4b7049e))) (q (q (w 0x108a3acc4bd0eb2 0x104a10dc3c70436 0x20041b248d18342 0x47c13848d3860a) (w 0x15be45f856e91ab 0x119245fc76d06c9 0x1d961cf831d0eca 0x22ec04483110fdd)) (q (w 0x11dc1a0833691af 0x169e2d3818c91b3 0x236e19a87cf06c1 0xacc26985370ab5) (w 0x6d433f48dd800a 0x23862d4858091bf 0xf4a1d0c3a10805 0x5bc0dd48e386de)))) (q (q (q (w 0x341b788e3086a 0x1f9e3f3856891cb 0x76a473c2310cfd 0x23a607b87f58fea) (w 0x1a44475c3e30d2d 0x23be25c84b111db 0x15962b2876106c1 0x1e323b0c8d30d0d)) (q (w 0x77c07b83030712 0x178c29284fd0ac2 0x15e42c185450bb6 0x1e3604b85810b0a) (w 0x4243b088f186ca 0x2284184831f0c16 0x1a342258431034a 0x1a1c32380970d12))) (q (q (w 0x10c421b853291e7 0x1e342c181a50b92 0x4243b083650b02 0x1a1c32380970d12) (w 0xe7c2d4840291eb 0xd9434887490b02 0x19fa2d4c68d059e 0x10d43a883c9046a)) (q (w 0x1e342a281a509fa 0x1a343b083650b0a 0x1a1c32380970d12 0x1ec02880ae8ec3) (w 0x1a04315820b04ea 0x42c08681030bda 0x23d4305876101fa 0x1a34479869510a2))))))) (q (q (q (q (q (q (w 0x12d447640518c8e 0x2940288761897e 0x146472867d001a 0x182c08488f111ad) (w 0x6944508309063e 0x23b6346844b0862 0x214a478c8bf01ed 0x82c429c27104b2)) (q (w 0x17b4340862b059e 0x3f4085810d0206 0x214447a860b11e2 0x1a2434688ed0d2a) (w 0x1d843438647012e 0x14405d88e50cfa 0x25c3f780f680a3 0x239608486468fdf))) (q (q (w 0x22a2479c4770d2d 0xea41ca48f582de 0xfc447cc14311ef 0xa541b7842d089a) (w 0x22408488f091f7 0x2284184831f0c16 0x23fe32388fd8896 0x6bc1218167044d)) (q (w 0x14c42eb82410936 0xd041b085810b06 0x1de43a483e30d2e 0x13442bb85150a3a) (w 0x1a0c04a8091000a 0x12141ea83b50cca 0x32c01988f10196 0x9d2019c6890c8e)))) (q (q (q (w 0x1a041018901833e 0x42c086860b0bda 0x214401980fd0212 0x191c06588ff0d2a) (w 0x1a1c0e884150d12 0x18aa47ac8f50cfe 0x23ec47a48ff8206 0x2ec47e48f580a2)) (q (w 0xcc33f48fd8c8e 0x125421b8431036a 0x1a5c2eb834108ee 0xb4c2c083e30b06) (w 0xf5420a85a906ca 0xce34481d1052a 0x18ac167820310a5 0x40c30585ed0d02))) (q (q (w 0x3f4472810b021a 0x23f434a88510066 0x23ec47a86870c8e 0x23b2019c76100a2) (w 0x10b41b786470196 0x19fc34486870896 0xcc22584310f56 0xf2411a40518d0a)) (q (w 0x1d22101c7ab086a 0xd84257834111d6 0x176c2c185790bc6 0x12143a884f509f6) (w 0x13ee105890089eb 0x43430585ed0d02 0x13d407e81090216 0x1a24323809710a2))))) (q (q (q (q (w 0x80c33f85a98d0e 0x15ec1b042038d0a 0x18ac2e981030baa 0x21441a087cd092a) (w 0x1a24323867f08ee 0x175e1ea86850b52 0x1a5a2f1c5dd095d 0x10c421b844d0bae)) (q (w 0xcc009820300e2 0x5c2028c0510d0a 0x80e21a83d30f56 0x174c2ea857b06bd) (w 0x1a2423b8341092a 0x112c226869710a2 0x19f40db8431086e 0x80c1b7876100a2))) (q (q (w 0x1a14019801307aa 0x191c27a867e8067 0x80e12b862a80a3 0x13d61a083430d2e) (w 0x15e43c685db1011 0xd0427a88b08baf 0x19f42eb83610f1b 0x2240848051036a)) (q (w 0x1a340d286890c8e 0xc2418f82f50c16 0x112c21886871142 0x4340f887588f9b) (w 0x94c0a0868103d2 0x8d421b823701ae 0x6d41e48431045e 0x191c0048007117a)))) (q (q (q (w 0x182c04080b29013 0xe0407e8109060a 0x118c257836103e2 0x17742bd856308be) (w 0x12542e985d50b82 0x113417f86970682 0x7b2059c43705ee 0x1dda2e0c141040a)) (q (w 0x170430548538682 0x191c02880810112 0x170604e85c080a3 0x202402881090c16) (w 0x2ca028c6470d12 0x1e32059c44d11e6 0x175c1b0478d8676 0x94c46a45d7812e))) (q (q (w 0x1a0431588098416 0x42408681030c16 0x10c40d2878d0bae 0x19f42d4867f0166) (w 0x1a24323885100a2 0x1a5434683d50d0e 0x174c2ea85dc80a3 0x12542d4c4af0167)) (q (w 0x153e2a782888ba7 0x1422eac8ff06c1 0x23da028c0330f9a 0x10b422683f1028a) (w 0x1420a2c29506de 0xce01981450ec2 0x147a028c47710a5 0x5160ed83610ee2)))))) (q (q (q (q (q (w 0x126a28fc0870212 0x4340a245dd8f96 0x51633e868110e6 0x175a3b0c40d08d5) (w 0x121425747718216 0x15a62c185688f1b 0x1f3625780b30935 0x89c429c4dd0bc9)) (q (w 0x82c13a48b1895e 0x16142a188ce91cb 0x149e2a2852691d7 0x23b625781db0bca) (w 0x125a479c1190eed 0xa5a059c4af0166 0xce3428033057e 0x3da47ac1b50cf9))) (q (q (w 0x1e2c25748f7812e 0x23ee3c0867c8f17 0x3f408180e70c55 0x23f621b88a081cf) (w 0x1ddc24a830910a2 0x17642ed80e70ba2 0x11dc0398069095e 0x1a2417186470682)) (q (w 0x1d2401983d50d0a 0xb0c14a8691097e 0x39e1f38697058a 0x3f408682730d01) (w 0x12fc2d1840291ff 0x1e0433f4903873e 0x25c33e84af090a 0x15842ec83030102)))) (q (q (q (w 0x214432389030bb6 0xbcc34488a10d2a 0x1a1c073829705de 0xb541ea8685097e) (w 0x1d24348868d0066 0x240e1cf838a81cf 0x2392482c15703d9 0x1a042f6860b0346)) (q (w 0x3f4086810b0212 0xbcc17788a08347 0x1a1407383e5052e 0x25c47d49078066) (w 0x242618188fb8102 0x15e433f85db0ac2 0x214446d83610196 0x191c0d18341120e))) (q (q (w 0x1a5c344847705aa 0xcc073868707c6 0x23bc45086948ac3 0xa5c17782f30ac2) (w 0xcc34280e707ca 0xe540a884708067 0x152414440e7875a 0xe4c0aa839a8a93)) (q (w 0xcc477c36f0ac3 0x241e1d2846a8067 0x89a485c4490941 0x9d2486c67f0196) (w 0x182c340820f1052 0xc2407e8109021a 0x176c2bc835f06c6 0xd0423b84af0bb2))))) (q (q (q (q (w 0x243e08d85ec9053 0x12fc32387491051 0x32c19b48298d22 0x20a641486889223) (w 0x20a434b82bd1215 0x20a634282970066 0x12ba2a6c54d0511 0x1154216491388ee)) (q (w 0x1dac19d887e922b 0x12e42bc85bf06be 0xf860be83e090ff 0x1ddc08582c90bd9) (w 0x191c1a084770972 0x176c43f49178d2a 0x8a4251487f8bb2 0xd642ea49198862))) (q (q (w 0x13d42ea491b8676 0x15f448d84a704ae 0x10dc22f85c30b8a 0x1e3433f45d59232) (w 0x191c1e8887f0baa 0x245c34b839f0972 0x1d24348868d10a2 0x1a1414b88290d2a)) (q (w 0xa5c16386890066 0x8243c845d58d0a 0x2fc101867e8f1b 0x160c2b842038196) (w 0x242c17a88a08ae3 0x214e42984ae9053 0x13f443fc7510cfd 0x161433e8545036a)))) (q (q (q (w 0x22408483610bae 0x694184831f0c16 0x1a341a086471142 0x1a1c2ea844b0862) (w 0x20a6414869689fb 0x1754225803309fa 0x112c25a882889fb 0x245e04b81da9053)) (q (w 0xcc41484fd0d11 0x4342eb44fd8baa 0xd843bd82229053 0x19fc11f810d0196) (w 0x694414867d036a 0xd823bdc34108ee 0x214c111482991d6 0x11940f8890090a7))) (q (q (w 0x1a042ed85ed0b7e 0x1dec2ec80fd0216 0x237a2ecc91300a2 0x175c3bb867d090a) (w 0xcec1ab862b0206 0x176434b84a1034a 0x1a343488749073e 0x6d448645d78976)) (q (w 0x11dc1a087710cfa 0x87c33f45d9834a 0x128c48c82370406 0x160c29885d90d2e) (w 0x57c08583650b02 0x175c16783d10bda 0x694344864710a2 0x1a5425d868d0862)))))))) (q (q (q (q (q (q (q (w 0x1a1c01985d509fa 0x17142be835e843f 0x1a34348876b0b86 0x7a443945c38682) (w 0xe7420988d1029e 0x1724231845f03e2 0xf2c2c084270b06 0x1a241a085c306be)) (q (w 0x10dc226869710a2 0x13f434a84bb043e 0xd8a10fc0330baa 0x13f61a089130eea) (w 0xcd22c0c23704dd 0x87a2e1c4af118a 0x1d6210fc0330f2a 0xa0c1b945d583fe))) (q (q (w 0x175e033807e86e7 0x59a171c28105c5 0x12e43b541678256 0x11161be84448bb3) (w 0x9022edc4c30ed1 0x9ec159424188f2 0x111e1be84468567 0x6c2221c37d0885)) (q (w 0x4b40d741b1825a 0x6b609681ac835f 0xf7a09bc129026d 0x9f417043df86f6) (w 0xb7613e82dc85c3 0x59216fc27d05bd 0x4a409c41658256 0x4e613c829c8253)))) (q (q (q (w 0xdb214ec12f06d5 0x12ec299436b825e 0x14ce25f836486db 0x231a3b4c12d0f59) (w 0xdf4459476b88ee 0x1dd613d88dc8ee3 0x1d923bdc4c3101d 0x12f422e47658976)) (q (w 0x1346268800488bb 0x12269c4d30009 0x132c00244c98992 0x1626680048997) (w 0x4c2266c4ff0261 0x140c09844ff8a02 0x140e28281308a03 0xa22098c5070261))) (q (q (w 0x167c1fc42898a96 0x14162f284ae87f3 0x13aa257c5e1095d 0x160c27644eb8b8a) (w 0x13be2a284ee89db 0x1542283c5cd0b0d 0x173428545458b9a 0x14462e685108a17)) (q (w 0x13222a5c5cf0b11 0x173c27f44c98b9e 0x132e2de84ca89ff 0x1522280c5bd0a01) (w 0x168400245498b7a 0x140e2d08502800b 0x139a144c5a10511 0x15dc2aa44e78aee))))) (q (q (q (q (w 0x13462bb84d08aa3 0x13ca2a6c5770a99 0x14dc28b44f38a6e 0x134e29b84d28a2f) (w 0xdaa14ec27f0539 0xddc14e436b84fe 0xdae1bb836a853b 0x4a29bc28306e1)) (q (w 0x19b400945558506 0x160e37480128aef 0x4a2c3c6510025 0x1be400945898dda) (w 0x168637a80128b3f 0x4a2dec6fd0025 0x12dc3d845c58de2 0x173e09687708b9b))) (q (q (w 0x232a2f0c4790f65 0x12d402845e581fe 0x19b608488d680a3 0x51227ec4b509f9) (w 0x10c0b941458976 0x1dc626f85388dd3 0x101a3d6c54304d5 0x1364203478b8f16)) (q (w 0x1ece268851c8f63 0x203e23187f30605 0x23da439c52703b5 0x18ac32388b3817e) (w 0xbc617888ae918b 0xbce21782f30869 0x241a457c24d09a9 0x1bc17148c78896)))) (q (q (q (w 0x235e03a82e29197 0x9aa46ec2370935 0x1dc413647b18f62 0x243616a843091d7) (w 0x1a4442783d70f99 0x6943c347cd8d1e 0x244e12a84a68f0f 0x1e2a2c0c1f10b01)) (q (w 0x201407b491987ae 0x16a424c491b8f2e 0x24762a182688b53 0x9a2407c08d101d) (w 0x15bc19a47718ee2 0x10741dd8494923f 0x23a21ddc8030666 0x95c25249218352))) (q (q (w 0x249604683029247 0x203a3d0c1a50f41 0x10dc20e480f83f2 0x9a42d28462924f) (w 0x1fc42a189298b7e 0x15342ce492b8ad6 0xe1420e43df87be 0x22ea496c3010b3b)) (q (w 0x113c4504105820a 0x134c2ab8138925f 0x9b426c84089263 0x2ec0d2823089b3) (w 0xb44487826a9267 0x1df2487c413031e 0xb442a085ed0f82 0x96434083a9121e)))))) (q (q (q (q (q (w 0xcec1f484a7046e 0x1282168c3430c56 0x22123bec3e9057a 0x24d6212890f857a) (w 0x13d619d84f5094d 0x24de1ab8359052d 0xce2455c2f51155 0x464134421b8436)) (q (w 0xe9e1d383929273 0x1a0249dc2d50669 0xaa4209493d84b2 0x25060a181ec927f) (w 0xd562a4857506a9 0xf822a4c3e50795 0xf8620184090576 0x1eec1b04575873e))) (q (q (w 0xd824a2c4991287 0x16124a3c2690f86 0xdcc1e5491d923a 0xcc14883f09293) (w 0x1d6c442494b8f2a 0x1f2407b475b87c6 0x253e0d281da929b 0x6d433e81f903b5)) (q (w 0x3541194951834a 0x1a320b7c16f12a7 0x8fc3a749558726 0x256611b849892af) (w 0x7a24adc29d0839 0x7c43c8495d836a 0x257e2d282688f23 0x247c07b49618ee6)))) (q (q (q (w 0x258e21b846c923f 0x200c134849903e2 0xd8c2c2857b0a86 0x1404289816692cb) (w 0x25961d2896492cf 0x126a4b4c4db0f2d 0x7ba4b5c3630f76 0xe941c9496d8382)) (q (w 0x25c6184846e92df 0xebc14b497383e2 0x25de1d5839292eb 0xc86190831f052d) (w 0x1d1a4bcc20f1201 0x11c217ac2f5057a 0xf841ce897b8422 0xba4188830d0c16))) (q (q (w 0x1a0c345836306ca 0x83c23843e1890e 0x25fe11f826892fb 0x6fa4c0c23f04d5) (w 0x6fe117823300e2 0x260e084808911a5 0x596266851102c9 0x14462ef85af0839)) (q (w 0x249a0f7c1b303dd 0xd9c0734927853a 0x11c24c2c437083a 0x55c2384987840e) (w 0x26261f183b10826 0x86c0b182db09a5 0xcf427a854f0cfe 0x1994341868b067e))))) (q (q (q (q (w 0x11f41e183d5078e 0xb6e0d988388437 0x177a27ac23f0ef5 0x215c24c48398b5e) (w 0x262e04380f690af 0x8c24c6c20908dd 0x15e41af498f836a 0x10ba4c9c3411323)) (q (w 0x1a3246bc42d11ae 0x1a3c1fb884f074a 0x265e1f28296932b 0x25564ca83f712a9) (w 0x1dd42ab82850271 0xf402cc05909a6 0xc0419983350046 0x156415942858606))) (q (q (w 0xa6c1c545578a8e 0x17c23584c5073a 0xda420e8423086e 0x108c0e384468ab3) (w 0x15642a34999883a 0x241c2a589268ab3 0x249e1bf869107f2 0x16dc2c5829d1331)) (q (w 0x1622dbc2890a9a 0xf418083030046 0x266e47e849480b3 0xc3418585570572) (w 0xccc19a803d00b2 0x15ec3f8856d1006 0x1994341868b0af2 0x1a5c1bf82d708fa)))) (q (q (q (w 0x24961888924933b 0x101a462c8d51189 0x8c09c48e191c2 0x12524cfc3030602) (w 0xff621c845f07fa 0x24b2142c2d70509 0x10e44c987f10b56 0x256a496c2d708fa)) (q (w 0x264c1fc85ab0a96 0xfec23e8439125a 0xdfc4a443f985ae 0x200c3ab83fc8a97) (w 0x15e42bd857d09be 0x100413643fd86be 0x11f4142440188ca 0x24b621c8806850b))) (q (q (w 0xd6a3b1c76306c1 0x64426a495b8526 0x268e20d81da9343 0xa124d2c09701f5) (w 0x15b43f883b50a96 0x269e49e862a8a97 0x1da2019c0330f29 0x252c3a449a98386)) (q (w 0x26b609082709357 0x26be2a685b90885 0x3da4d8c20f11a9 0x10c24d9c3030662) (w 0x1d7a4dac75111be 0x26de21b845f073a 0x22824dcc39d0731 0x224c1cc49bb8612))))))) (q (q (q (q (q (q (w 0x234225846d03e2 0x26f6343860b064a 0x21da4acc43712b1 0x26fe4638877858e) (w 0x2706266805f0989 0xf8c15388ab052d 0xa4414a83229387 0x89c12081ae8647)) (q (w 0x141e083b70a36 0x32c04a804b066e 0x23dc33e41af8f52 0x6bc02e88da8483) (w 0x11d43cd80cb0ea2 0x237e46f867c835f 0xa121d3c36f074d 0xd842bc87f10ada))) (q (q (w 0x21444ce8362850b 0x1d241fa82850612 0x1a24332868309fa 0x1a4434386930d2e) (w 0x21441fe49c5876a 0x13f21fec4770d2a 0x1a5c4e289c7909e 0x25e434049c58d12)) (q (w 0x42c086860b0bda 0xff44e280fd0212 0x1a5c34486470d22 0x146c0d643fd8d26) (w 0x10f40028423035b 0x12540118385012e 0x200c180830307aa 0x15ec3f885ab0a96)))) (q (q (q (w 0x31406480cb0af2 0x236c1b08051050a 0xe161da82d708ee 0x200c1e583d51335) (w 0xdcc21ec4770af6 0xe141848363133a 0x191c3328683076a 0x1a1c34486930d2e)) (q (w 0x1a3c4aa8050870b 0xac42ac83348a37 0x15c42d68591055e 0x1e5c2f185df0ed6) (w 0xc2c4b7868d07ee 0xdd428d8309061a 0x1a2c34283850d1e 0x1a5c23b86650d06))) (q (q (w 0x1a1c344869305ae 0xef420e438587fa 0xfe42b685ab0666 0x214421c80511326) (w 0x1a5c23b83850d2a 0x1a1c344869305ae 0x191c1fe81a307fa 0x252c3a484fc870b)) (q (w 0x1a5c4e386890d2e 0xe9c01943f98d12 0xe9e165821e8067 0xff633e878d0c15) (w 0x20404b80890cfe 0xb5446d83030196 0xd842bc87f1074e 0x237228dc69708ee))))) (q (q (q (q (w 0x155c33f82310572 0x2ec06480cb0856 0xb541998335087a 0x15ec1d3856d1006) (w 0x11dc341868b0af2 0xc341858363076a 0x10f634b851b0612 0x22422589b50cf9)) (q (w 0x1a1c3058325137a 0x1a1418f88768a37 0xc94177851a8aaf 0x149c3c782a70aae) (w 0x1a344ca83610b0a 0x1a5c23b877707ee 0xe141fc843d0d1e 0x26fc34386470d12))) (q (q (w 0x1a143bb83f70d1a 0x10f4347869708ee 0x191c344838507f2 0x112c43b451b8d0e) (w 0x1a144ca846b0aaf 0x10f428d830909fa 0x1a2434b86470d0e 0xe9a21ec38507f2)) (q (w 0x1e44232451b85aa 0x25c1c0867f0cfa 0xc0c18080cb0102 0xcc346851b11b6) (w 0x15e43f884770eee 0xce1b0857d0eae 0x5140f882531189 0x6d433e809703b6)))) (q (q (q (w 0x32c05f867f0c56 0x25642184145834a 0x2244a8451b8462 0x19fc28d81450c16) (w 0x146e23b80bb0196 0x13c0da81af0cfd 0x132c21b84e10862 0xedc33e8095092a)) (q (w 0x23dc07c80f70562 0xb5416c851b066e 0x1ddc20a86650d06 0x1374293878f08ee) (w 0x200c2bc856d0b0a 0x219a0d7c3610af6 0x19fc33e849b036a 0x2ec0658097076e))) (q (q (w 0x6bc46d83030666 0x15b440180330d1e 0xd842bc857b0fe2 0x10f434a88510eee) (w 0x11dc323868707f2 0xce1c286890d2e 0x1a5c23b89ab09bd 0x67c47f41af9322)) (q (w 0x434340810b0bda 0x68c0d787cc87f3 0x25e442883f9046e 0x43430585ed0d02) (w 0xcc07e81090216 0x191c34b8477070a 0xfd43bb40338d12 0x11aa0d1c47d050a)))))) (q (q (q (q (q (w 0x24bc14b89850756 0x1d241fa85b7056a 0x1a2c34285ab09be 0x1a4423e84870d06) (w 0xd8a0d7c3b508ae 0xc2c0d783858af2 0xed40d18309061a 0x1a4416b86650d06)) (q (w 0x11f44278968835f 0x6bc42881a28757 0x1a0c34883ab076a 0x15e20d1c6870cca) (w 0x25220d7c3610a96 0x11f42d584df124e 0xfec1c283b50d26 0x6bc184885107c6))) (q (q (w 0xb5c332868307c6 0x108a0d7c6870d26 0xccc11883bd034a 0x32c2b685ab0cfe) (w 0x236c2bc80bb0406 0xeae23e83610eee 0x2664157854d0b71 0x178c2b885ad0666)) (q (w 0x1a341b483f70f2e 0x2144186830b12de 0x1a3c1ba83ab061e 0x11f416b81a3035e) (w 0x1a0c34586850d26 0x121c34486470d0e 0x236c02c83328347 0xfd41b7842d05aa)))) (q (q (q (w 0x1fc41da87770e92 0x1661b085790ada 0xcc421888f711e9 0x6be242867f05aa) (w 0x20404b808907f9 0x121433f81af0606 0x1994341844900b2 0x1fc42c2878f0d22)) (q (w 0x1d221d5c3610af2 0x1a0c3bb8059136e 0x15f43ab86910cca 0x1e44231405986c2) (w 0x3dc21b867d0102 0x1a1c19881af11ee 0x1a24242867f0c8e 0x164242867f1212))) (q (q (w 0x1fc43ab83ab0d2a 0x16142bc857d0f1e 0x1a24323868706c2 0x112445040598346) (w 0xcc61848851035f 0x16601981a300b2 0xcc41d5c4810eed 0x1a2402c868f109e)) (q (w 0x226a02cc0330346 0x87c1e5875b126a 0x1641f186850596 0x237a1fec0330346) (w 0x694044851f0ea2 0x10f44868302887b 0x7c4190860b0112 0x1fc4235846d0efa))))) (q (q (q (q (w 0x16142bc89950f1e 0x1a3c34283610756 0x1f1c48b443d8892 0x10bc2ef867d034a) (w 0xdc40f889950412 0x241c237846b0c16 0x112421e83090622 0xdc634784810d0a)) (q (w 0x10f6044895110fd 0xf040da82270cfd 0x51447b83370cfa 0x12040d2843d0c16) (w 0x80c06588e6828b 0x7c4291443d8176 0x20416a81eb0862 0x23dc07b83350cfa))) (q (q (w 0x15b43ab8145087a 0x15f43c7852709ba 0xd841d585850af2 0x12041b8869510a2) (w 0x68c02c83fd0d1e 0xcc34486470d0e 0x40c4d383f880b3 0x191c0198059021a)) (q (w 0x1660a683988067 0xcc34b83410d11 0x151c2a2899e828b 0x19f410489408347) (w 0x20404480970c16 0xd942bc87f10606 0x7c44a0437185ae 0x25c150867d08ca)))) (q (q (q (w 0xc0c18081a30102 0x15e42be87f10eae 0xcf419f86830d16 0xdc434a836506fe) (w 0x1a1c16b80330c8e 0x1de20d1c6890d26 0x68c1b987b90e92 0x1a24349847d028a)) (q (w 0xdc642787788543 0x153c10d82b109a5 0x108c011829900b6 0x16542d683030602) (w 0x1e5c2f185690ae2 0x68c34683f706d2 0x1a0c34582a10d1e 0xcf419f81450cca))) (q (q (w 0x1a1c16b847d0066 0x25ea02dc6890d26 0x168c1f041a3875a 0x1a443a484df0af2) (w 0x51423e83b50f72 0x178c2d689988437 0x86c34783f706d2 0x16e40d1868d06e6)) (q (w 0xc34188854d0c16 0x16c184830f10a2 0xcf423e868705ae 0x1a0c3458689067e) (w 0x1a4c0a284870066 0x221421283a680b7 0x16a10dc33b0f72 0x23ec33f42a191de))))))))) (q (q (q (q (q (q (q (q (w 0xc9c1968485116a 0x191c15087490ef2 0x16c344821b0d0e 0xd9210dc033028a) (w 0x12041b842a18f82 0x50c12043718d1e 0xe6422684a50406 0xcec34282cb052e)) (q (w 0x22fc1d486470d0e 0x51402d837105a2 0xfdc3bc42038066 0x1a3c24082030d1a) (w 0x16a101c6890436 0x16e10181450662 0xfe2101c2d70605 0x18ac323810d127a))) (q (q (w 0x51401986890686 0xb5c180403380b6 0x51621c875880b7 0xc1a10dc7ab0461) (w 0x9ba120c333103e 0x83423682d1893e 0x137411243318342 0xe9e106847086e3)) (q (w 0xca198c33111a1 0x12d401943ab897e 0xec419843e18d2e 0xcc426186808663) (w 0xcc1d5869107c2 0xeac25d86948757 0xbdc22940338066 0x14ca1f0c46d0757)))) (q (q (q (w 0x57c1e243f991c2 0x9c037801287fb 0x10f624086a6884b 0xf42235c34109e9) (w 0xd4c41444f582da 0x93c1a9877a8a37 0x148e0ff86ac8a3f 0x1422a2c16b0469)) (q (w 0x1f144c0454b863a 0x91424d45598682 0x17b60af81888b6f 0xfcc44c462b844a) (w 0x17762ee89808ccb 0x251a33fc4751129 0x134a345c31d03fe 0x1262346c0c3018e))) (q (q (w 0x1a3e12482690392 0x18b234ac4851221 0x434081869b04b2 0x8e40fd82688d2f) (w 0x1dae1a188da8eb7 0x1df617b82ef0859 0xf4a3c6c16b0465 0x10440c4479186e6)) (q (w 0x89a208c16b1026 0x10c412181a502ce 0xae435585150936 0x2443ba82d709a2) (w 0x1a5419a804b009a 0x1a6406587a90ea2 0x13742b688030822 0x16142bc857b0f1e))))) (q (q (q (q (w 0x1abc085834106ca 0x19f416788850bde 0x199c34e83f50d52 0x90e1da84ad0956) (w 0x1a6a15cc36f0ef9 0x63c0cd85850f5a 0x8dc34b818906ca 0xc2445584a50792)) (q (w 0xbdc34f82f50956 0xd7c3e783348a2b 0xb4a34bc4ad0956 0xd0435789c30a2a) (w 0xa9c06585610d2e 0xae435582d7052a 0xbdc17782430d4a 0xc2434f82f50c92))) (q (q (w 0x14541f842438d42 0x204c20883d305a6 0xa9c121869902d6 0x90e33e82950c92) (w 0x24416b87750671 0x1343ca86a10d56 0x1ea43a880cb0096 0x204c3c7856d0d32)) (q (w 0x1a9433e85850af2 0x17bc1fa810b0a66 0xb1c15f82c90d52 0x199c34f8297056a) (w 0xed415384ad0612 0x12e35182430c92 0xfdc35288250cf9 0x12c35383f30d52)))) (q (q (q (w 0x12ac1a0835e8097 0xad640085da8487 0x632164c0390ee9 0xd0424a43f182ea) (w 0x145609f83948823 0x17be1b087cf0665 0x1a5e19c881f0601 0x8c23bac47912ad)) (q (w 0x34c07447958372 0x130c3cb47ad84ae 0x1f3609f81848f8b 0x20a61198071045d) (w 0x16e40d884790889 0x63228ec1c70a3a 0x44c31448518266 0x21fe0d4841e90cf))) (q (q (w 0x21a22c7c58f0719 0xe4c1cd839d0266 0x22560368012910b 0xfc244cc1bb0869) (w 0x5240f643f1828e 0x231608c86189137 0x108240bc8170445 0x16b421048dd8352)) (q (w 0x23860d481d891bf 0x239e13f837710bd 0x10b247ac5ad0845 0xa9c4cb48fb8892) (w 0x241e22488d691ff 0x242622488a10efa 0xc0a488c14b0735 0x42c2f84927812e)))))) (q (q (q (q (q (w 0x1df446b49358c9a 0x25061a98360927b 0x2282466c0971199 0x223c282493d927a) (w 0x1b62447c479047e 0x244a4a3c5ff0336 0x632489c3d50676 0xbec2284949828e)) (q (w 0x1152228c4a70946 0x118a4a5c42f05e6 0xab41cc47638ec6 0x25461b7839a855b) (w 0x6124aac36f0729 0x190a4abc15702a2 0x62a321c3410686 0x45c3b24959828e))) (q (q (w 0x25e61a1862e8ecb 0x62a4c2c3e30825 0xd04357499182a2 0x18dc1a9871e9327) (w 0x112425146438c86 0x15962b28202932b 0x2be05b82f9015d 0x62a17cc2c307d9)) (q (w 0x5ac1e94997827a 0x243621b890c9333 0x9d24cdc16b12ad 0x1cc218499d841a) (w 0xbe425247958f2a 0x5ac1f742f98946 0x52c0c549a7830a 0x26d64cb80129357)))) (q (q (q (w 0x26de0c4865102d2 0xd6a4dec0270315 0xaf617d8937057a 0xfdc01981490cb1) (w 0x26fe0aa846c86b7 0x26fc22982f71019 0x271e0ab8990938b 0xdca4e4c39f0809)) (q (w 0x95413749cb884e 0x128c15e84a6939b 0x12740ab8412857b 0xbd41d888a108e2) (w 0x66432349cf8ca2 0xa86150854093a3 0x181c261811904d2 0x83410882370c9a))) (q (q (w 0xec423684a503e2 0x63c20949d38612 0x18a408a82a104d6 0x2756253823704ae) (w 0x107a3a3c6510e8d 0xfa43a349d79072 0x113c261830913aa 0x1d1e1d889cf13a6)) (q (w 0x1d1c32681a11399 0x1d1e4e789d308ce 0x273e450844f10ed 0x275a3a3c6510e8e) (w 0x19640d4883d07ee 0x54410383950c92 0x2624238865b06ea 0x11fc21b83b10ca2))))) (q (q (q (q (w 0x1d1c32584490cbe 0x68410682d08e8f 0x1d1c261864d11a2 0x128a168c8a10762) (w 0x271c323474787c6 0xfa414b844f08da 0xa9c32889d10826 0x62a168c3b105a2)) (q (w 0xd0432a483d8292 0xaae155875e91a3 0x12ba4e8c3ad0729 0xc5440749d388f2) (w 0x275619d84a6901f 0x275e25a84bb0e89 0x46426181f511d5 0xda43bf84ae93b3))) (q (q (w 0xb5c120477f88f6 0xc3c188862493b7 0x277e18e861693bb 0x7024f0c31d0c0d) (w 0x1c3a214c42900ea 0x187a4eec9dd13be 0xc4431149e38622 0x7a403681c093cb)) (q (w 0xb1402449e783da 0x27ae477865e93d3 0xfbc23682f711fd 0x5540c548ff88e2) (w 0xfba4f7c15913db 0x64c3c549f18762 0x3fc4c5478b8982 0xc2423889dc9317)))) (q (q (q (w 0x27d609f853693e7 0x17aa2adc5170ab5 0x101a4fbc10d0236 0x1f6a446c33b111a) (w 0xc923edc23d022a 0xdd24fcc291052a 0xa0421243758506 0x24d64fb8934884b)) (q (w 0x277a091c12309f5 0x12dc4c044fb861e 0x199625986649303 0x24b228ec4170a39) (w 0x12cc33f492d8962 0xe861fa83a08cff 0x24e2473c12f11cd 0xdf44d749398986))) (q (q (w 0x260e1888982935f 0x230a28fc1150a3d 0x12dc42b48c38962 0x1a2e25d868a90af) (w 0x1a3a1fcc4bf07f1 0xfdc3bf468f896e 0x276e23e89da8eff 0x24aa479c4c311e5)) (q (w 0xfd42ba492b897a 0x28400480a28aeb 0x28e25f83a08143 0x230a1d0c1b90f29) (w 0x130c2ac479588e6 0x1a2e08c868a8ab3 0x223a3bac4b70ee9 0x12e42ba488f896e))))))) (q (q (q (q (q (q (w 0x230e26189648aeb 0x2596241823d0e9d 0x13e26584e1009d 0x215a270c14712d9) (w 0xda41c6496d849e 0x96012813693bf 0x235a09bc1330315 0x56441742f185e2)) (q (w 0x27ee21c8710905f 0x1ac06b49fd8e1a 0x1f663ec849881af 0x8c24ffc9ef0825) (w 0x1ba41184a0180d6 0x280e1e484128dd3 0x9ca502c2d70839 0x6041374a07832a))) (q (q (w 0x14d628185349413 0x282e106819504dd 0x17aa506c0890405 0x193407e81131202) (w 0x6d41174113822a 0x257401381ea941f 0xc541014a11836a 0x28560cc81849427)) (q (w 0x7aa11ac06b0469 0x1ae0d9822d00d6 0x107a116c14d0735 0x4ec0c5496392c6) (w 0x28660a481e8942f 0x126250dc7f10405 0x1744486c335121a 0x11dc3cb84df0ae2)))) (q (q (q (w 0x287e0ca87cc943b 0x2886416879f0c8e 0x444089820b0c0d 0x1962089c2530c52) (w 0x19745108a2387ea 0x196c0b58a149443 0xea432c83f70c8e 0xf544b5464782aa)) (q (w 0x28840d086470826 0x8dc10984ad0226 0x9543318353096a 0x1952323c2530c52) (w 0xd8c3e0879708ee 0x9543318353096a 0x44c32382530c52 0x16a623b85a88227))) (q (q (w 0xeae23683ab08e1 0x287a323c20d075a 0x2344344a1582d6 0x11b2434c1f9062a) (w 0x6a40ed4a1f841a 0x81409d81ec9443 0x289e05e8636944b 0x892514c44908d9)) (q (w 0x32c5134a2b8906 0x28b612a822e944f 0x28be099815f0309 0x28c604b80870c2d) (w 0x122519c4bb12d1 0x10607780e90082 0x622077c4bb0ef1 0x18a20bac00702ea))))) (q (q (q (q (w 0x1ada51ac0c10196 0x28de307864b0112 0x28c430680890d41 0x1d763ae898a9463) (w 0x7724e9c4b313a5 0x41c1344a39812e 0xec0b34a3b83ea 0xe9a51ec2210446)) (q (w 0xb5c46e4a3f875a 0x25c621b897091bb 0x9ca520c1f711d5 0xa3c48a4a438336) (w 0x10c248ac2830502 0x6c42f4a45836a 0x13bc3f880ab060a 0xd8411d85850af2))) (q (q (w 0x15f2523c4bd0d16 0x1dc054836509d6 0x31c06184c509c6 0x1d2c2744a49817a) (w 0x6c00f80ab01f6 0xc0c18282e51492 0xcec25e871f1256 0x1b8c3388089148e)) (q (w 0x30c06380cb0e26 0x1a342af401b820e 0xc0c182801f05c2 0x14e43a587f101f6) (w 0xd2c11f814504d2 0x41c25e8a470036 0x1b8c38980c70186 0x6e04480cb0ce2)))) (q (q (q (w 0x14f40e784eb0151 0x6c11c875b0eb2 0x12f406587030112 0x6e05384fb020e) (w 0xe620e7c4bd0541 0x54443542a182a2 0x7c40e7826d031e 0x29c27d8107097a)) (q (w 0x73c04488f0839f 0x12f40f884fb0036 0x248200dc107014e 0x24e20e7c6a11462) (w 0x92445744e983fe 0xc642ba836289d7 0x26842dd4575862e 0x118418b81cd088a))) (q (q (w 0x26ba3adc26908ca 0x9a41a7834b0392 0xf5c23a867f092e 0xd3c1a5854e90d7) (w 0x9244d08969115f 0x168c2e880a310d6 0x11d41fa84df0a72 0xd04381486b87ae)) (q (w 0x26be04e81ec9243 0x10544f3414d829a 0x2926099839a948f 0x9a2525c3a30a9d) (w 0x840944a4d8ff6 0x4a63f08a2111c2 0x1efa527c16d07a5 0x27f443f4a5181a6)))))) (q (q (q (q (q (w 0x21fe38884790e1a 0xe7c48180250719 0x164c09b838c804b 0xe364cb87be826f) (w 0xd8a529c5bf0eb5 0xfcc48c4a558682 0xd4c31a491988ea 0x295e11b82530cfe)) (q (w 0x89452cc4db0a61 0x11e41a080cb14b7 0x2976086823f096e 0x89452fc0cb0e05) (w 0xe942364a618a52 0x57c52e870294c7 0x4fc4e84a658d9a 0x194a533c36f13a3))) (q (q (w 0xdc42824a6594ca 0x299653286b686e3 0x1dd443588770e15 0x1c1436f870707ee) (w 0x43425b86e10cde 0x29a6086877090d7 0xf54535c9210935 0x9a429d880307a2)) (q (w 0x8fc25b8479021a 0x1b343fd865314db 0xf961f283d094df 0x11bc238844b12e9) (w 0x7d430b83e50642 0xfd43858a6d03e2 0x29a24bac7070dc2 0x29b611f84b708f2)))) (q (q (q (w 0xc82538c65312ea 0x29d63708a7387ca 0x29d453bc3b108e1 0x29c40f881f50c2e) (w 0x29d6536865294e3 0x12dc184810d0ef1 0xdac14f838a94f3 0x26842c688af0bb6)) (q (w 0x17442c987750932 0x137c257810d0af2 0x11e433787050dbe 0x10dc1ce823f096e) (w 0x7cc53c846f08e2 0x29c43858a7503e2 0x194c23c870712ea 0x29bc47184150e12))) (q (q (w 0xdae38486cd0d42 0x8414e868d0b19 0x1ebc510822310fe 0x1b7c3f085290b56) (w 0x8fc23c84870cde 0xf7a2c6c70d0352 0xba415182bb07fe 0x1184496849702fa)) (q (w 0x16fc2e885cd08c6 0x1fec4fe858d0a72 0x121c38286df0e1e 0x1b3411f84b708f2) (w 0x4a21efc6a10e1a 0x23c01d84d10a1e 0x76451082230042 0x9a429c87e10a52))))) (q (q (q (q (w 0x12dc23c810d0bc2 0x19bc36f81a9047e 0x1c243c8837f0e1a 0xe9453984708043) (w 0x297c11141298dc2 0x163623c850f8a52 0xffc2ed8971092d 0x14e42bc85d104d6)) (q (w 0x434094870b0b1a 0x185c11f84b708f2 0xf7c01081f103ea 0x1c24366879106fe) (w 0x86350870d0352 0x4a63298a6d0d99 0x5dc28085131479 0x223c08684dd0eea))) (q (q (w 0x11e433787050a0a 0x4a40f9823f096e 0x6a432986cd0042 0x861b586a10e1a) (w 0x8fc23c83b914c1 0x8fc25b847914d6 0x434134853b1006 0xdae366823f096e)) (q (w 0x14e21dcc9211185 0x8fc25b826906d6 0x298a1b5c6cd021a 0xdac0f887fb0aae) (w 0xfcc1fb870b0e0e 0xbcc435436b8dc2 0x1a8429b8a7503ee 0xdac20a83b50d9a)))) (q (q (q (w 0xc2446343df8ca6 0x140637088770bb6 0x125c1a585bb0885 0x1c2c1eb89691342) (w 0x1dd43e085d10a02 0x19bc38287c509be 0x105411f84b708f2 0x1b8443b434b821a)) (q (w 0x7cc0fb834a8887 0xdac1ef8a750ff6 0x8432986cd0d42 0x10ec2ae82dc8697) (w 0x32c20f84230a06 0x214c2d681610186 0x12dc23c85e3111e 0x29b40f9836b847e))) (q (q (w 0x1c1438383f706d2 0x6a432986cd0cde 0xb721efc6a10e1a 0x107c211855f0876) (w 0x24c1df80cb0d1a 0x28841108223011e 0x14e43f085290b56 0x8fc25b847904d2)) (q (w 0xee43fd42dd8352 0xfcc385810d05ba 0x8fc23c866f0dbe 0xb76350870d0d9a) (w 0x23b429c80f104d1 0x1e62078c4df10a6 0x239c04981df003a 0x149c0b181610186)))))))) (q (q (q (q (q (q (q (w 0x223c429836b021a 0x11e433787050a0a 0x7cc0d4823f096e 0x1c341ef82dd0252) (w 0x1a8453280210696 0x8632986b70d9a 0xce42af834505bd 0xdc1e084d3066e)) (q (w 0x1ea4515808f0126 0x1d2c294856d0ea2 0x214a094c0cb08f2 0xb7632987030196) (w 0xb7e21a82f305c5 0x296a19bc18f0311 0xd041a2c18902be 0x1c1c1fa870b033a))) (q (q (w 0xd2e06584ab08f2 0xb5421b87d90669 0xdae2558435085e 0xdbc38481290709) (w 0x19bc36f834106d6 0x32c255841508f2 0x1adc32987030696 0x2532094c0210d42)) (q (w 0xd04139811f1462 0x1c1c1fa870b033a 0x252a1a5c0cb0956 0x1d4451888d5041e) (w 0xb5419a85730f1e 0x32c23c8487086a 0x62c1c883ee86d7 0x1c241f9870b033a)))) (q (q (q (w 0x121c1a0836b06de 0x18d432987030696 0x1adc0948237048a 0x47c50341298042) (w 0xd0450e434b9462 0x24321b5c0cb096a 0x1d421c2c803103a 0x15e452a434b8696)) (q (w 0x18d425a834b0e96 0x1c0c1b58237048a 0x47c472436b8ca6 0xee609f818a8723) (w 0xdaa1dfc1330309 0x4a601086b70252 0x88a1b5c4dd0c55 0x12ac23c83c194b2))) (q (q (w 0xd2a1efc3410196 0x8dc12286350f92 0x1a840d4834107be 0x1c3438186b70956) (w 0xe460ca83908697 0xf742a7851702cd 0x884174834f0546 0x25a43328409080e)) (q (w 0x31c42684dd0ef2 0x1b7c42989d30a0a 0x1c2c25984790e0a 0xd2c0d4818f033a) (w 0x1adc38686a10ca6 0x28c41df81de87bb 0x18d4110839102be 0x141405e852709ba))))) (q (q (q (q (w 0x6a423c84b510a6 0xd2c1ee86a10e1a 0x23b21dfc6b70ca6 0x65413781f1096a) (w 0x91431a83911462 0x11e41a583bf046e 0x1a8438681a90ca6 0x4cc263434b8d6e)) (q (w 0xefe0c4818b02be 0x4a601081290695 0x42431a83910c2d 0x194c094834b8206) (w 0x12cc52a40218042 0x12cc1a989688253 0x6941ef870287bb 0x1adc366823f0042))) (q (q (w 0xf7c08686cc87bf 0x143c29c43df8ca6 0x28bc110443b84d6 0x69423c82dc898f) (w 0x1b3411f84b70042 0xf021efc6b707be 0x11e412280bd06a6 0xd044a64501896a)) (q (w 0xd2c25a87030196 0x18d432983911462 0xf7c329834b0a02 0x8635b8021034a) (w 0xfd438489550e0d 0x5640a7870b07e6 0x14a431543df8332 0xec43854501895a)))) (q (q (q (w 0x7c43fd81931452 0x140e366826904d6 0x1402287c3a91309 0x130c281853914be) (w 0xf7c08e85f50d9a 0x129c49f89368a27 0xfdc09f87068a2f 0x155e1f187090316)) (q (w 0x1c1a28bc6e10a2e 0x157638583f50772 0x8dc1ef85178a2e 0x8438886b70a26) (w 0xaec24283548a27 0x101c52082e90632 0x1f0438783630a66 0x15043858a29109a))) (q (q (w 0x6640ac81570a7e 0x1c1436f823704d6 0x63c26180db0e22 0x16361ea89d48ae7) (w 0x178620385cd86c6 0x14fc2a0884d0f82 0x129416183208c57 0x1fec224846f132a)) (q (w 0xb0e315826d03e2 0x63c2b981990e16 0x1c4435086b70dc2 0x15ce36684c30042) (w 0x1c3c3fd843710c1 0x1a3648584a10826 0xf8c0c589f5085d 0x1c443468775893e)))))) (q (q (q (q (q (w 0x1214520468d8042 0xba448583550e1e 0xd8c1ea82bb0546 0x64c29984070812) (w 0x21343e0868d0e16 0x14f429f85410eae 0x1b7c11b80e30a06 0x1c4435086b70e0a)) (q (w 0x1b3426180db0042 0x1c24241850481c7 0x21da151c4a707c6 0x1b8425282bb889a) (w 0x2d2174c0210e22 0xc44e384331196 0x12741f1818b13ea 0x24dc07082a7127e))) (q (q (w 0x1c4437082e906ae 0x144c2b980e30042 0x38608e85f50ca6 0x38438581930585) (w 0x130c289857301c6 0x1b34370811d0bea 0x38601087110ca6 0x1282071c93b0861)) (q (w 0x155c49f89370576 0x1c441ef855d0dc2 0x1dd44ff42c38042 0x1c0a174c0210e22) (w 0x1fec5348355890a 0x28a2219c6cd0982 0x10cc281c21113da 0x8438882370d6e)))) (q (q (q (w 0xb0c2b982e90e16 0x1e405242e98ca6 0xc40ba80b70172 0xf8c14b89c7054e) (w 0x1294253844d07d2 0xc637080210e22 0x1c4401883570885 0x4fc4a840318042)) (q (w 0x213420144338e0e 0x10cc1cf84610b8e 0x1fdc05b444387aa 0xc8c0ba815301d6) (w 0xfb44e3818b058a 0x10dc224870f0886 0x1c44252870b094e 0x129422487fb0042))) (q (q (w 0x1c2c26080210e22 0x28cc38741758d9a 0x207407142c5932a 0xe7c29c8a5281c7) (w 0x1fec2198a4109be 0xb1428183ed0e1e 0xcec1ac8703090a 0xc438584c102ea)) (q (w 0x384161857305d2 0x1a8435b866f0e0a 0x105436680210e22 0x1304315826a8063) (w 0x3860cc870b047a 0x1f6c0bac3430e05 0x96a161c18f0956 0xb0c070825b8062))))) (q (q (q (q (w 0x1b340108711031e 0x38635b80310c6a 0x2932161c36b0a09 0xa8c25285430892) (w 0xb0a151c6cd0986 0x8f426180bd06aa 0xc82162c6cd0c6a 0xe942378537121e)) (q (w 0x1fec51484491036 0x1fea174c6e103e2 0x1c1c134836f1036 0xfcc1fa85390e12) (w 0x21721b5c6cd0a02 0x136a219c4ab0a02 0x9a415185410676 0x2f411e82e90866))) (q (q (w 0xb12151c6cd0986 0x130c151870b06d6 0x18d405e86cd047a 0x1adc01880e104b6) (w 0xc632980210e22 0x1d2c070c7510e05 0x130c136825b8a72 0x194c350818f03ea)) (q (w 0x96e12d82688547 0x1b3426186b7046e 0x7d4518825a858b 0x1b3426186a10c2e) (w 0x172c10b887284b7 0x1c3c4ee836d0ee6 0x185c35084370892 0x1d4407184f6842f)))) (q (q (q (w 0xcec38184850196 0x145c12d8217094a 0x1c4435b84c3058a 0x185c0fa8a310042) (w 0x137a071c6a10d9a 0x96e3a580f7043a 0x38a162c9f50315 0x185c3298a310546)) (q (w 0x38e35b86cd0062 0x12a41128a2f03b9 0x14ac3e385391476 0x7d427b84f90e96) (w 0x18d411e80bd1316 0x185c51882a301c6 0x1b3435086b70062 0xfdc38440318ca6))) (q (q (w 0x1c1c1fa870b130a 0x14da071c13f02aa 0x66438542e987ce 0x1b34261843a86d7) (w 0x1a8438681a908fe 0x111a219c653031e 0x1294388443b85ce 0x142c2664443846e)) (q (w 0x136e0ac83948983 0xd9c09983870e0e 0x89c01b80f8870f 0x23c04988e7018e) (w 0xe1e20f838703be 0x14a42d58443086e 0x11fc29c874b0fc2 0x8ec350870d0352))))))) (q (q (q (q (q (q (w 0xe1a221c6cd0472 0x1d2c3f085290b56 0xe1e38681a908fe 0x1c2c23883090a65) (w 0xe1c2bc819902b2 0x7c43fd84a5086e 0x1c44350844304da 0x8e411d8237031e)) (q (w 0x17d21c3c6cd0986 0x6640cb870b0f16 0x1c441c384a707aa 0x1b3411b870d08fe) (w 0x62a1c3c4330ca6 0xec420940e381c6 0x110e18481a28867 0x1c42280c3f70e0d))) (q (q (w 0xb72281c02101c6 0x1a8438681a908fe 0xb7635b86cd0986 0x1c0c06585ed1161) (w 0x1a84386847f0352 0x140c35b86cd0986 0x194c01086b7070e 0x130c135450b8062)) (q (w 0x140c1ef83868a27 0x3c21c3c0210d6e 0x1a8435b87fb06aa 0xba2078c1a50d9a) (w 0x28a4190842d075a 0x6ec10888a100ea 0xb7407884491216 0xe1c32987110dc2)))) (q (q (q (w 0x1b3426180210a16 0x3b408e89e881e3 0x34038806701d2 0x129c21384291132) (w 0x8f431a81bd094a 0x1adc28580f1046e 0x19e36680210e22 0x6940d480310e19)) (q (w 0xa8a018c6a10d6e 0x1c630b86531462 0x28c40fa87e3077e 0x3c630b86a10ca6) (w 0x85a038c0710d99 0x1294224870f097a 0x194c51887110a2e 0x8dc350861703ea))) (q (q (w 0x1b34078823d0c6a 0x84018806700e2 0x201407040718d6e 0x1c43868a210a4a) (w 0x19c30b8a3103ea 0x194c36686a10d6e 0x32c26183c080cf 0xcec3298703090a)) (q (w 0x1f4c34a40718d9a 0x131401b8039044e 0x3dc07c808f0126 0x1b7c26680cb090a) (w 0x130c3e4866f0e0a 0x1c411d82390e06 0xcec32986cd0d42 0x43435b803100ce))))) (q (q (q (q (w 0x222a018c6cd0ca6 0x1124252403788fe 0x19e4c8826e8073 0xc4010871104b2) (w 0x12141a1834480e3 0x1d72047c6b7017a 0x10dc105861713ba 0x1c3c25d86a1094a)) (q (w 0x1c440388635017a 0x9bc0f886b70042 0x1e3c07040938062 0x28c44ee83610b0a) (w 0x38638784bb0676 0x1c0a078c93f0579 0xd2c25d808f811e 0x1c40498635046e))) (q (q (w 0x194c3878031032a 0xd2c11b808e80e3 0x9ba047c3910c6a 0xd2c070808f0416) (w 0x1adc0188071032a 0x1c6329870f0976 0x1c0c24280e30585 0x1adc32980bd097e)) (q (w 0x1c2c11b82590c6a 0x1c4403881950662 0x73a047c0310042 0x7c4107870d14be) (w 0xd2c047826f0072 0x1c435b81950ca6 0xe601880210e22 0x2532049c34312d1)))) (q (q (q (w 0x194c19d87030196 0x9bc1078a31097e 0x1adc1a58195011e 0xc403883310e16) (w 0x8438880390ca6 0x10ec21140218d0e 0x16ec14e8031883e 0xe626684d50a0e)) (q (w 0x1292038c0750375 0x28c4329408f889a 0xd04065838481c3 0x57c41840e388f2) (w 0x83e0af85a6839f 0x194c38186b714ba 0x38a10bc7110d0e 0x38e23c80cb0fca))) (q (q (w 0x894110805f1351 0x1c0c0408750847b 0x1adc1fa87071136 0x85c36642a38042) (w 0xb0e0868652842f 0x108a16ec199142d 0xb7401042e986d2 0x81c01043458e16)) (q (w 0xe1609d89e68697 0x1adc00d82050c2d 0x1d6c136401b8042 0xe1e26185390b7e) (w 0x6e329801b0e1d 0x921dfc09b0f7d 0xda40c882390982 0xe1c2c8826d04d2)))))) (q (q (w 0xe7c26f85df0a72 0x74433787050e0e 0x120c38784c30042 0x1b3211cc3f30d6e) (w 0x73c113401b8036 0xa8c06584f70a56 0x28643298703034a 0x1adc25683f50e0e)) (w 0x137c22e41cf8042 0x2a38986 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(13,1116998273187913814),(16,12483739734),(18,886453928640694985147770748982),(24,7545972485668694533214476156960818),(25,174),(27,11585073225236054728730),(28,4125806662055319176292640309922594865140826146),(32,66498447197151379519078544),(37,119309226336310),(39,19948530483311984024567814),(40,563010432668467232),(44,127558852468871),(45,12618090910408166268998),(51,106115489988783),(53,6936818046012461760659),(56,116010960470195),(71,1139544311153205436),(73,4722915982503431110685),(80,12215058583),(81,1657386792527913033),(87,55616491363022193669849224),(89,38690238463189494574972988),(107,85772310077578),(112,100065759379479),(113,8458542304514384256670217672286239),(115,136904701657304),(119,549505682375376928),(120,9335137998562622144688),(130,10551929440373620023313),(137,106115557187614),(145,12953264273),(148,1585335795895197728),(152,1819509228529090594),(155,128454862376158710484230242),(156,1468229558448218118),(162,309521584070535900715876286496),(166,1040432681274515591),(178,30225285546889652440678410),(179,1342130966025822218),(183,1058449279075721355),(186,6241828893),(209,136904701575321),(214,14757656497436332810258),(215,139104933011672),(216,11289920815357093109778),(223,1089974476467519658),(231,56221839802091446385426464),(247,842273746773524627),(257,12618090910408166268950),(263,1433643),(267,138551351525462),(269,73449401725068866288173190),(271,1094503916161794222),(278,127008761110663),(282,842270998262898835),(284,41210733284092407428231135605226405920),(286,52174673570810147831698249649895079978),(288,302085178237183203214067548182),(289,1585335795760980056),(301,1022577162134501211834077667350),(322,174243681666147887022663628668531462389792),(324,14794739153262386675778),(334,194620672491619),(336,15571148985),(337,36876702119279262934892576),(341,1094503917571219657),(342,127007083249801),(345,1486246156249423882),(346,188572150276127),(348,1094503917571219669),(349,1139545412208566466),(350,1139540461520175292),(353,5771894817),(354,128658095603887),(356,32039338462675541940101126),(358,14228668561),(360,139104932995102),(365,6899906540717149864070),(366,16174735535),(367,133605830836370),(368,12470512453668838203410),(369,14228807826),(372,111830139837879971723493426),(376,134156727894237),(377,133605831123122),(378,14832836802),(380,1139544862251368636),(400,1121515617918664857),(401,16644776141),(408,139104932995265),(411,11745443889),(418,102266326351958),(421,136901681422422),(426,8255094843),(429,824250548479680542),(437,97318524026966),(438,1693419988129865753),(440,38690127728651067040546842),(441,16242229475),(442,16242262243),(450,1089973376754573487),(454,792729751483662422),(456,106114617417881),(459,127008760971369),(464,1099011912359174291),(467,136904768684225),(469,1135044011537268920),(476,15503589551),(477,4650209049288385189584888310176015798659407954),(479,6752197464743073595478),(494,4612235519711716311069),(496,9298280542513307263160),(498,132506923409578),(503,1135039612953886896),(504,8633913996643820191879),(508,4169459615996903292960),(510,109414096011096783904923746),(512,62480206489913438793579396460169330720),(520,114852675792889672658419803),(530,116009685147786),(537,136905372827824),(542,1053942376617959478),(545,136904701059161),(546,13724936101522781667380),(547,13724936103172250435636),(552,1139547061408858300),(558,124523824041339878101090336),(565,37782289566731082144284704),(599,233105056022638),(610,14351864145614343323654),(611,777479543864191754262528016423),(612,14499438098204019736582),(613,14647012050793696149510),(614,1747451634491162658),(615,282280554242613596177798807570),(616,14942159955973048975366),(617,15089733908562725388294),(618,1842027226665943074),(619,1896046233139953702),(620,316946806270213569963595530272),(621,127008761061542),(622,3547451),(623,227057742069870),(624,73146875099735434166681735),(627,3318037),(628,1441218405574606873),(629,15089999657227778498594),(630,3514649),(631,3547417),(633,3350811),(634,129758144094347),(637,10201538649),(638,68726859456544),(639,1769969632628015138),(640,126451287154774),(642,237503102533742),(644,102816082608267),(647,1139543212648358064),(648,38690127755702904797544530),(649,1441187618913386528),(650,127558852821167),(652,3186995),(653,38690238310039066073366557),(654,14905523218638552064018),(655,562998336295403549),(656,3039543),(657,9150404751430072582169),(659,3547447),(660,3383611),(661,3416379),(665,193521630511136),(666,1427696060947857442),(667,15705358563),(673,3547457),(674,1058448728716075162),(675,14315123807345938333762),(676,132506923581645),(677,4612231014461546430489),(678,14942313105852063088706),(679,15052993570294320398402),(680,3318087),(682,124804368777350),(684,4612095881731566338080),(685,2711851),(688,1892578),(690,316947410068982056475947171862),(692,3514711),(694,3383643),(695,2842911),(696,3514715),(698,4103816255372422590364280939847854039759339552),(699,80273610948643),(704,106114683740217),(705,80273610948709),(707,80273610948638),(708,1035908187906162790),(710,139100838273117),(711,13614192579538177507366),(712,3449191),(713,3481959),(714,3416427),(715,3481963),(717,129205167055014),(718,916112505588842249702752272455),(719,1089951383434608754),(720,1080944184179867760),(722,139102985822269),(723,1433770),(724,38690238436164597067767868),(725,3383667),(726,3416435),(727,3449203),(731,940873120095352194018654511133),(734,1116972981198831736),(736,12282175623),(737,38690127728668661374402586),(738,1053922586415644778),(742,12987647341959932911648),(743,4538425995178212163602),(745,38690238463189494574973020),(746,36574286084320138514137113),(747,116560246309013),(748,13872496542763753201752),(749,193519952601119),(750,21270183535849124402519964961644871712),(751,230906032767086),(752,7464798320402966266646009641041952),(753,228707009511534),(754,302083665936084429574922018841),(758,11812593707),(759,316949525689166382076667707424),(801,16912711773),(803,1135044011537260737),(818,1657393389933256752),(822,391851652568793113),(831,14020088508102268911676),(837,544986136809275417),(839,940931148534693687421135396896),(843,302084875895047835114516561946),(858,837749804301860922),(884,8633923006042299809963),(931,1139544862318485692),(932,131956831797359),(933,3383583),(934,1445673074652561430),(935,38690127728653815886774304),(936,10551947470165694996502),(937,10552654605132086386710),(938,103366643826715),(939,3449209),(940,36574286084320138514333728),(943,133606435258599),(944,1121530463809020120),(945,38690090862202111517982752),(946,4464621029224211488785),(947,4722911482202137493536),(948,34458075451054643992690706),(949,316949525652259379828475797530),(950,2892063),(951,3088695),(952,38690127728653815886839840),(953,38690127778221452690128952),(955,4722915982503498678304),(956,576527829895413792),(957,3394597262067920928800),(958,133605831155925),(959,4722884455657577693222),(960,133603213631638),(961,15200693644017212915768),(962,15839617219),(963,100615380738099),(964,102816283074587),(966,1058449279075868826),(967,3547423),(969,131951865233501),(970,4612231017211601027128),(971,235304079278190),(972,38690127728635671998545934),(973,86441553801713007995387935),(974,86441553801716306798895135),(975,129204092354590),(976,101167351095319),(977,886420383052296136777274245190),(978,15704998011),(979,131956831281259),(981,8965991420966902775942),(982,76472675500278829288685715),(983,11437526296992653131814),(984,316946806270231584362373447712),(985,11326598117525976858630),(986,1044962122311065775),(987,1139547611231568050),(988,139104396075234),(989,3121505),(990,1139513522008596634),(991,80273610948694),(992,3514721),(993,2892097),(994,235303676526657),(995,3449143),(997,3121473),(998,127005405601962),(999,2892123),(1000,138550948356154),(1002,10588980570453130428442),(1003,80273610948698),(1006,1134987379708313724),(1007,864771402066083904),(1008,3383607),(1009,304552896922633806013477945366),(1011,2810167),(1012,1292563883072208918),(1013,3449175),(1014,2810143),(1015,26599578080272879938953242),(1016,3383639),(1017,3088727),(1018,1292563883072307222),(1020,819735405792378934),(1021,1116998272918667321),(1022,136345415245854),(1023,136351656386614),(1024,2892119),(1025,3416445),(1026,3514655),(1027,114852675792886374056296508),(1028,106115422724249),(1029,1139547611231617208),(1030,136903694680231),(1031,38690090862199362336251929),(1032,1058448728581857446),(1033,129758144192687),(1034,1085473625686343855),(1035,302075505649895039029792260122),(1036,302075505649890532680580415510),(1037,1139547611231699122),(1038,3416411),(1039,2842967),(1040,1139547611231748312),(1041,16644571265),(1042,16175128751),(1043,136351656714294),(1044,103366643761299),(1045,131956831969391),(1046,131957099716638),(1047,127005875380399),(1049,1134992872366907451),(1050,6457108103609828458526),(1051,15503745190),(1052,203967997886574),(1053,1053905541636317214),(1054,127005875372207),(1055,136354877939814),(1056,102816149790859),(1057,131957099716711),(1058,12953444518),(1059,12953510063),(1060,16644964481),(1061,842274297670213779),(1062,3481969),(1063,131957100232815),(1064,11745443879),(1065,38690127728651067040612378),(1066,16107872400),(1067,309521886338902306919098548256),(1068,103366643761203),(1069,15200693644016407478328),(1071,247607957051759257103510880262),(1073,3121467),(1074,1135043453391888414),(1075,85764121804817),(1076,38690090808156164995727385),(1078,1116976274834137143),(1079,9298028310144627376284),(1080,9298244486775166140572),(1082,6863008486290155315225),(1083,16174973122),(1084,96718788480624496352821280),(1085,13023977843318680387640),(1086,1139543212648317098),(1088,11744403495),(1089,129205167063215),(1090,571996607181565380358593503254),(1091,864757652734271518),(1092,111830139837875022511693879),(1094,911200340408682802217940131888),(1096,11745411121),(1097,1396207697464320022),(1098,873796744135131270),(1099,9150449786876590481433),(1100,8966135548799832473746),(1101,1040432681274695830),(1102,113643749955257344492765209),(1103,136903694680169),(1104,16712106200),(1105,129204361674891),(1106,128107333386434),(1107,1094477526070509718),(1108,1094477526070542490),(1109,139104060383445),(1110,16913006721),(1111,15053106169082238533698),(1112,38690127728650516680753178),(1113,86441553801710807428620317),(1114,26599578134303431016529942),(1115,1292603467974246432),(1116,38689020824912057623330838),(1117,10551929440923711389721),(1118,1094498968359362743),(1119,157788509241376),(1120,127008761110703),(1122,83568924041249),(1124,1099011915513651410),(1126,26296202859679909463449614),(1127,11806479192865420607517),(1128,8389369886),(1129,4722762847470307508246),(1131,134156727894228),(1132,1558314196654440474),(1133,316949525689166382076667363354),(1134,916112505588842238706562064439),(1135,15385134060407697850418),(1136,11437499272096421175334),(1138,106114684551321),(1140,16926990841650492131721238),(1141,38690127728653815618338848),(1142,38690127728648867748921366),(1143,16309379303),(1144,4722762817231120449558),(1145,4501501000527582339097),(1146,15385134059856801185842),(1147,10551929453568162258970),(1148,132506655146167),(1149,1139547611231699154),(1150,16711876725),(1151,623997044324500793411344203952),(1152,106115221422225),(1153,108203325476542386793103430),(1154,100617193570454),(1155,1139547611231699156),(1156,139104933011682),(1157,1139547611231781084),(1160,127008761045127),(1161,1139516821147066461),(1162,138555110088899),(1163,11437373169657520209951),(1164,576529479364337712),(1165,38690127728635671998578710),(1166,13023977812529401757728),(1167,302085178237160657725253959702),(1169,1139544860908806301),(1170,1540278906819895321),(1171,12617969311018801094687),(1172,68461732780460491510474417235846168608),(1173,849303339624973870246088081440),(1174,14020088512500852293692),(1175,139104932790485),(1176,252561531298705554139634548742),(1177,103366642786331),(1178,12886081569),(1179,1139532215182966941),(1180,1441187618913452057),(1181,12766097225604768948250),(1182,136905574211810),(1183,132506990485680),(1184,12987084357369210339357),(1185,1715941832947073056),(1186,316950433490448329661231890464),(1187,8929021365024385925136),(1188,100617059385479),(1189,1135043461848514738),(1190,4722780831629629931542),(1191,1396214294534086678),(1192,133606435250342),(1193,846779545692643467),(1194,1094503917638443174),(1195,12416573610),(1196,100617126535303),(1197,121509726724252),(1198,1094477526137757862),(1199,792358097817877918741038563360),(1200,435603470956614993527726736786083560226848),(1201,916150893263570393702073122866),(1202,316945899464992750864917856285),(1203,32040223802813787805073418),(1204,576527829895446560),(1205,38690238463185095320109088),(1206,309521886338902306918829916189),(1207,136905372786914),(1209,136905572950073),(1211,136904701657289),(1212,837755298839748666),(1213,136904768684185),(1214,1121523865061171353),(1215,96718788498638895130804256),(1216,11806479192865622065184),(1217,576508585757106201),(1218,1139543212648366256),(1219,136904768684215),(1220,1139547611097555160),(1222,1121530462130856089),(1223,1094478076094898330),(1224,12416581807),(1225,1135007167897362486),(1227,11812593799),(1228,129207784399023),(1229,129205167136943),(1230,136902151110816),(1231,103375185313602399407587400),(1232,123616834470152191827386402),(1233,93696068076206599713513494),(1234,10551929453568162258958),(1235,76171219011303095710113958),(1237,127005405601927),(1238,869298094524833937),(1239,828762947891437703),(1240,1121502422705086617),(1241,6937292223329169179443062611632150),(1242,873795096478367882),(1243,842269899086774302),(1244,15503507561),(1245,16712106073),(1246,96768768532615),(1247,136905573728423),(1248,2028404384168270133653786572439558),(1249,9335137998014409965762),(1250,1135044011536875687),(1252,911162559004888583535338512432),(1253,134705611301043),(1254,1139516821147680944),(1255,1139547611097399490),(1256,136904701657263),(1259,16913465473),(1260,4501500985681960632345),(1261,34760011924705551143452694),(1262,16644243545),(1263,108203104102101054196080678),(1264,83571004612638),(1265,1053925882802675799),(1266,1089954680358510679),(1267,1089973376754573478),(1269,129208119345182),(1270,15637807279),(1271,1908911),(1272,1135044011470176432),(1273,127555698098265),(1274,128658095595687),(1275,9664208929),(1276,14564303000),(1277,1134973634403524694),(1278,1135040155125456982),(1280,846779546229465235),(1281,8892389116999019921579),(1282,111830139842387969061904471),(1284,7121289990348647784615),(1285,136902151209135),(1286,103367400738063698075312153),(1287,1094478076094898346),(1288,1094477526137757831),(1289,103367622207080622914215958),(1290,1058472918978617519),(1291,12282364079),(1292,1040432681274720431),(1293,15237528568874922598422),(1294,4929066279031579917530149782257690),(1295,136905574121665),(1296,11437499272096421175318),(1297,126451421405214),(1298,100617059246230),(1299,85765866643483),(1300,1139547611231748280),(1302,1139516821147631786),(1304,100065758928919),(1305,549505682375409696),(1306,85768014356507),(1307,102264782405655),(1308,11437373169657520111647),(1311,136904701575361),(1312,316949526759163094098545868832),(1313,869298093920878737),(1314,1099011913835569335),(1315,837770698042949747),(1316,15503999015),(1317,1010195646232350740450671951938),(1319,129207784300683),(1320,6899789433930282745942),(1322,1585337445967945760),(1323,940892767501396916500603691094),(1331,1121529913650503855),(1339,136905372663992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1436f85750ef1 0x137c2d18579076a 0xd54383870f0986 0x11fc15143558d6e) (w 0x63c460836f0e1a 0x1adc0e78355107a 0x121c38780210d0e 0x137c0c7845c86ab)) (q (w 0xe1e261848307e6 0x941b485ed0479 0x64413184ff0a1a 0x1a1c0e8866f0e0a) (w 0x141426e81fd0042 0x120c1f985df0b22 0xe1c15184c30d6e 0x1c3c24387070472))) (q (q (w 0x961f986b70906 0x1294251835907d9 0x25943a78635046e 0x109c0c787090906) (w 0x20f40f488c106ea 0xfcc1fd84c30d6e 0x9401081490e12 0x1b3400d83550e12)) (q (w 0x6e3438345042e 0x168c11b888d12d1 0x73c26184df0e9e 0x5645144025831e) (w 0x1c3423f8024839f 0x62a012c6b7039e 0x9450b4239937e 0xd1400d834b0042)))) (q (q (q (w 0x6e10b86cd0d0e 0x118423282eb0889 0x178c2ca83c6804b 0x6a11ec369042f) (w 0x104a00dc6cd0586 0x80400d42a391fe 0x80600d89010042 0xbae3d388430e51)) (q (w 0xd1623a84770e2d 0xd2e36e80510d9d 0x1c721aac7b30361 0x10821acc7450682) (w 0x5a44a9438785ae 0x132c27880d08783 0x344279855e878f 0xc1a030c06105c2))) (q (q (w 0xca068c27904fa 0x63c09982e18316 0x4b402f835487bf 0x19744778a2286ab) (w 0x1fd447b4421905a 0x14d41284429812e 0xc9e19388b484a3 0x10ee1a084770931)) (q (w 0x1c62222c3b10545 0x684222445d87e6 0x132e05f88b88983 0x1d22278c3ad0731) (w 0x16a2279c3b1075a 0x148c30644ff8682 0x225c308450390da 0x234303450790da))))) (q (q (q (q (w 0x65c50b450b9462 0x4ec482818a8a1b 0x22cc1a188b68a2f 0x11f424087348a47) (w 0x14fe23e865e8a6b 0x155e39e83e30e6d 0x7aa2aec1c706a9 0xd0c265455f840a)) (q (w 0x15a419483028997 0x15ce3cb87771236 0x17da2bac6e9045d 0x175a2cac6030682) (w 0x234433145a985fe 0x175e239870c8b8f 0xd361a8834d0a9d 0xd4606584851235))) (q (q (w 0xe1a2e7c0630b9d 0x6944294387895a 0x18ae23c871e8bdb 0x1a8a1d2c3a508e1) (w 0xc9a346c703012e 0x12243ac4327865a 0x1fc44d9432d891e 0x12262c285790f1e)) (q (w 0xc9e244832706c1 0x1c6a244c33f12d1 0x123e29a871708f6 0x36229ac0d514a1) (w 0x1aba06cc0070012 0x5544f3469580a2 0x18aa374c4711016 0x6d42af462b890a)))) (q (q (q (w 0x1d660e484968abf 0x128c25283c905e1 0x128e1088a7685e3 0xd1438f84810e71) (w 0x7dc1878464868b 0x120438c475b8986 0xb5c211475d8e66 0x1c421747758352)) (q (w 0x33c2684071885a 0xecc14b44d1819a 0x1e4608186308f17 0xce23d3c3430c61) (w 0x1ea624080c90562 0x1ece386847b0e11 0x1ce439983310e6d 0x1f4e10589cc8f93))) (q (q (w 0x1f66081810b0bd1 0x1f6e39b84810e39 0x1ca639484810e29 0x1f9625f84b50e7d) (w 0x1f663ec88670bd5 0x1952315c62b0fa1 0x148a3e8c64b090a 0x14fc32a45238206)) (q (w 0x11f424286c28a7f 0x43408486108feb 0x1ae423f871a8fef 0x46430347f58fea) (w 0x12143074831821a 0x121434c48438c32 0xc44193485d8d46 0xc9e18880890ae6)))))) (q (q (q (q (q (w 0x50c1d68a2913cd 0x42408186048ae7 0x181c088862890c3 0xc743a2486190c2) (w 0xc4438848678c4e 0x4844ce486b8c4e 0x48413a486d833e 0x45c3034873833e)) (q (w 0x4242f3487f8216 0x1f243fc87f0bd6 0x1f607280eb05fa 0xc92072c2591359) (w 0x28a4405877d0766 0x80c3f6875081d7 0x486090820085fb 0x80636380cb0e3d))) (q (q (w 0x216a1d9c23701d1 0x11244df485b89be 0x22361cf885a9117 0x684447c3a907dd) (w 0x22de1eb85d2912f 0x1c2a45cc14309b5 0x1c22461c6210622 0xc4435b48c793c6)) (q (w 0xc4431a48cb8c1e 0x74428548d18c0a 0x486090801a8a17 0x272246ac06d1401) (w 0x11e42db48e38972 0x59609581648b6f 0x1ba246ec47d11b9 0x81c2b946e9840e)))) (q (q (q (w 0x1dd623e87748ae7 0x13fa3b3c4bb0ecd 0x12d428d44ff896a 0x130619884c08a37) (w 0x240a11ec3f70479 0xfd447148e787ea 0x10ee25a843a91c7 0x2462477c4bd1481)) (q (w 0x40c26548ff8966 0x146e08a851a8997 0x38a11ec47b0479 0x16c36f40e3896a) (w 0x1daa480c2790dee 0x16b41dd476b8182 0x183a1ddc473103a 0x10b2239c61f0906))) (q (q (w 0x34436f49038502 0x60e1148182920b 0x4a486c13b1021 0xc3c35b490f8366) (w 0x1600281ac8d6f 0x1cb20d6c35b0cb5 0x1c221adc73507ee 0xfd444645018a02)) (q (w 0x24661878710911b 0x1af2490c9ed07dd 0x1c5a4a9c6bf07ee 0x1c524b2c71507ee) (w 0x1af24b8c6bd090a 0x1c2a4bac6c107ea 0x1b124c5c73d061e 0x65413a49958d6e))))) (q (q (q (q (w 0x26b61a1871c9353 0x26ce51a8a270ca9 0x19324e3c10b0a65 0x17c23fbc7f71062) (w 0xfd42c44117822e 0x250c21d49c98b42 0xd0c2b249438682 0x4ec4ab895c93a7)) (q (w 0x120436749d582d2 0x279e487823093c7 0x27a635a84850fad 0x10023c8c7910c99) (w 0x16142be85430eae 0x1214367440186ca 0x1e9c36749ff8d62 0x100620087788f4f))) (q (q (w 0x1e4408a810d0c51 0x1b4c0868658822b 0x1f7c08685868f23 0x281e08689fe9403) (w 0x288e36084850e31 0x153a3acc75904d1 0xfdc36a4a2b867e 0xb5c1744a2f8da6)) (q (w 0x16241fb85c485d3 0x137c29c89609477 0x175e2eb871092c3 0x28f632c83f70cb5) (w 0x1f42020c1270081 0x1e1c1114a07940e 0x1e1e2a0853104d2 0x382520c1570315)))) (q (q (q (w 0x93c33f40e18a16 0x18d4384870b0e22 0x29360b485a68a17 0xa0c14080111131) (w 0x141e283869a9133 0x15bc528c0cb0669 0x43436a4a538ea2 0x195408686ce94b3)) (q (w 0x296652c865a94b7 0x297632a81010c6d 0x18c430880ff0c99 0x297e083860481ff) (w 0x2212462c8c50d9d 0x17b450e4a6183f2 0x28761d889868bdb 0x17b612280c10bd9))) (q (q (w 0x38a2fcc1930bf1 0x40452f40e38a56 0x297e10589a88203 0x24fa3f4c7e901ed) (w 0xa444ad493f87c6 0x298e2428a5092b7 0x299625f84c30dad 0x1c72529c48514a5)) (q (w 0x290c43f4a698976 0x140c1364a6b81fa 0x14dc1d68a1e94db 0x29be0cf899c943f) (w 0x404303810f0c51 0xf0410d40ff81fe 0x43e06980128203 0x86e507898f0086))))))) (q (q (q (q (q (q (w 0x13c2538c0d30aa9 0x43c08044f1827e 0x35453841018782 0x43e19b826c81ab) (w 0x192219bc10d0cc1 0x120430c4a71821a 0x10f43514a738c3e 0x29d60ab81ce887b)) (q (w 0x283e4c78043141d 0x218e11188631259 0x1d0a496c1e50319 0x12d439d8a798662) (w 0xec41d34a7b897e 0xec410683e1074f 0xa0c48143e18662 0x28c407086489207))) (q (q (w 0x19642f2863881c3 0xca2f2c61d0d7a 0xe1253ec18f107a 0x13ac3ac4a7f82ae) (w 0x3da3acc8af09aa 0x15604180a900aa 0xc3c3cb87c106bd 0xbd405c40838976)) (q (w 0x14e44af889c915f 0x12a427c874b0eae 0x14e4494495f83fe 0xf9c1e849298952) (w 0x2a0e0a183989503 0x1b6439d8a790e81 0x176c25f84bb096a 0x3dc3a5857911e2)))) (q (q (q (w 0x12ec53d874094f3 0x7a449681ec94f7 0x5ac4ab816b0276 0xcca542c7f5091e) (w 0x80c3674a878682 0x8d60d982349513 0x7b40f58147121d 0x10e43f9889c921f)) (q (w 0x20041824a139426 0x2a3610381ea9517 0x170a547c4391139 0x77a548c47d05ae) (w 0xca524c7c71492 0x2a4e1d884130332 0x14da54aca651046 0xa5c3be8a978732))) (q (q (w 0x11240a888a1054e 0x1b2c1f183e91452 0x130c54a88ad0762 0x169a54cc82314ca) (w 0x159c340859707fa 0xda432680890406 0x1b641ba83930da6 0x12a418886cf1532)) (q (w 0xf8c36a83d50956 0x299454a88ad0762 0xe4e26186cd1046 0x18421fec3210945) (w 0xfa436583fd0726 0x22b454a8a650986 0xb5c19c43939046 0x15be2b783389047))))) (q (q (q (q (w 0xca283c5030a0d 0x1e1437848ad8b36 0x39c4c4837494cb 0xcd24c4c3b11042) (w 0xb5c2884a9585ae 0x1d8437086e5086e 0x208437c836908f6 0xf8c20686f11476)) (q (w 0x3c00886ed1526 0x26244e783930016 0xf8c3c282bc881b 0xc540448302857b) (w 0x17b61a485ec8ddb 0xadc159855b02cd 0x294419c8179007e 0x13742b882270446))) (q (q (w 0x32c21185b50b66 0x59e08388ba807f 0x5e609983670729 0x1e3c134878902cd) (w 0xc1a159c1070a86 0x237c2f142b78ad2 0x5ac0cc87cc872b 0x194c08186348ab7)) (q (w 0x44430b41218242 0x9d4129820b0c6a 0x3f4090819f04e6 0x44416186cc8223) (w 0x17d408586528223 0xd041b041118222 0xb0e0cb86868243 0xcc3b0c197132d)))) (q (q (q (w 0x5723c4c0210a6a 0xaa409e8029015a 0x1ec03c82970026 0x73420b83548553) (w 0x76c0ee8035003a 0x23c407d84010ece 0x84404082690e1e 0xaa405c80b103e2)) (q (w 0x44436f86e10066 0x150c1c982130d42 0x176c2c285270f1e 0xaa601088090d9a) (w 0x1fec03d83b304d1 0xbd41538321052e 0x176c2c285430552 0xb0c0298045008e))) (q (q (w 0xbc08e81110dc2 0x8440486cd0726 0x1c2a154c6530f12 0x2702154c2a9059e) (w 0x77400e8035038a 0x1e3c29380fb03b6 0xcec1b1894d0b0a 0x9a411b817b01d2)) (q (w 0x134c51543b384da 0x7401a805f078e 0x3dc0ed81dd06c6 0x1d2c3f087c101f6) (w 0xc5c1d985390a82 0x844040870f0632 0x1c1405c80b103e2 0x1a8408886df0cde)))))) (q (q (q (q (q (w 0xbc08e80db0426 0x8440486cd0726 0xaa418486530f12 0x1140148012862f) (w 0x2b40ab815100a6 0x11603c802f023a 0x14c0ae80471149 0x2dc05280270586)) (q (w 0xbc08e86e1008a 0x1e403d82a90612 0xc241b24045862e 0x1ee0888821008f) (w 0x12ba056c4f10065 0x12cc05940b78b2e 0x1a1a0aec47507ae 0x4fc42242a989e2))) (q (q (w 0xee218bc6870587 0x120447783b3831e 0x1a8408887030066 0x1b3438483f30e1e) (w 0x1f32154c2a9062e 0x1a1c0b5813f09b6 0xaa601082a906de 0x136218bc9990041)) (q (w 0x44438787fb073e 0x105e366839307ea 0x1c4418483d707f1 0x56420b81cf08e2) (w 0x4440c7819502ae 0x4020e7c70707ea 0x8dc1278635132e 0x8408886e10e9e)))) (q (q (q (w 0xfe625984750d9a 0x150c051875912d1 0x1744257884d0a0a 0x6441fa84b309be) (w 0x1b7c337870507f2 0xfd436683d70222 0x2112051c71108ea 0x21044da43f982a2)) (q (w 0x73c01086e10372 0x8dc05944178552 0x252c2178a0b086e 0xf5c25980a3082e) (w 0x1c1c1fa871108ea 0xaa418b8709039e 0x2ce1fc89cc8147 0x222c0c244178042))) (q (q (w 0xbe41148957085f 0xbe226cc4491036 0x118411b84db886e 0x177c2a1875704d2) (w 0xe7c38184810a0a 0x1b3426c870f0ff6 0x73c05184170726 0xfec08883170e12)) (q (w 0x84154870707ea 0x73e0a7859a8147 0x8415480a30a6e 0x28c29b816b0312) (w 0x43a051c2a90042 0x28c386441782d6 0x1e2a2edc68709b3 0x2a042378471089e))))) (q (q (q (q (w 0x8434386e102d6 0x1ecc1f984de8f13 0xc843c4478b8e12 0x1fec0f886e11502) (w 0x1b3435081f50c2e 0xe4c20a878b02d6 0x6fa3c4c6870042 0x200c1ea849b046e)) (q (w 0xc24090857b1026 0x840b583930222 0x1c0c0d183410d0e 0x175c26f83f50e0e) (w 0xe4c3c587890e22 0x7d430b87fb082a 0xdca3c4c6cd0d42 0x1a1c0b583d30346))) (q (q (w 0x7d430b87fb0042 0x1012409c6cd0d42 0x10dc24b8263113e 0x1c241f983d708de) (w 0x1fec0f883931026 0x1e242e885a30d9a 0x176c20a85d70e22 0xc240908702880b)) (q (w 0xe4c0888711080a 0x10162ed87890af2 0xd8a023c111008d 0x125e088817582ea) (w 0x176c3c485790726 0x227c20548138c6a 0x64c135825102fe 0x204c06d80450bea)))) (q (q (q (w 0x168c2028487008e 0x185c3c485390af2 0x7c43fd81f503e6 0x1a84088866f0e0a) (w 0x1b341c980210426 0x5ac42c44058bb6 0x102e3f0878b03b2 0xfcc2ef81c509ad)) (q (w 0x5ec38487b304a2 0x14e4134826d082e 0x1c1406d82570816 0x121c10981110cde) (w 0x4442bc81748817 0x1054202840b0c6a 0x1a1c1c986cd0bb6 0x6220bac0210d42))) (q (q (w 0x1e2c0e7c16b039e 0xe4c010868702ea 0x6320bac5db082a 0x106c19a440b8296) (w 0x14d431a834912da 0x151405d87030816 0x7641fa81a50e0e 0x14e43f0856d09be)) (q (w 0xcd6088816b082e 0x17d40ee804501c1 0x233c0c985270c6a 0xfcc29c88eb0a0a) (w 0x175c19a87090f16 0x105420281750e22 0x4441c986cd0bb6 0x5d601086870d42)))))))) (q (q (q (q (q (q (q (w 0xf7219ac39101c1 0x101a1a4c3f30222 0x27340c783631226 0x3841a487110416) (w 0x840ee83350c6a 0x5d434386a10222 0x12bc42685df0f8e 0x11ec1f987970f82)) (q (w 0x6544e643358e12 0x63c332434983e2 0xd243888a5704de 0x174419a81f10e12) (w 0x1a1c257878b109a 0x10541f981750042 0x176c25f870908f6 0xd260518686866b))) (q (q (w 0x5ac1e98a1506e5 0x1a1c0ba83350692 0x4cc42241758042 0x142a19ac68702ea) (w 0xd2631a871106a6 0x1c3438383690061 0x121c023880b0346 0x17d42dd80450692)) (q (w 0x74c0c989a10c2e 0x1fec0fa81f703e6 0x8dc134826b03e2 0x1a84088866f0e0a) (w 0xed4366817507f6 0x16bc2e885790a72 0xcd41c983f30bbe 0x74e26d841e8063)))) (q (q (q (w 0x1c341b4839b0e0d 0xf121eec3b506ea 0x4440df815f0b9a 0x841f984af0b2e) (w 0x4cc1ee83350726 0xe8417143dd82ea 0x112429b842d125e 0xe4c02383dd0552)) (q (w 0x11e01083b5066a 0x91c26a834d1465 0x100413481910632 0x1c1438787fb11de) (w 0x1a8408886df0cde 0xaa619a86cd0726 0xaa218cc31b06c9 0x15e429c83f3008e))) (q (q (w 0x38447640478062 0x9a40c88251038a 0x11430b81f513b2 0x19bc38280470c6a) (w 0x8410986a10222 0xfcc19a86cd0726 0x1782023c4870a72 0x44402385f50326)) (q (w 0xfcc19a86cd0726 0xc601885a30af2 0x1d62023c1930cc9 0x27640c883630632) (w 0x11c2fa80450c2e 0xc4388834907ae 0x44436f866f0e0a 0x1b341c983fb0d42))))) (q (q (q (q (w 0x14e41f983b5066a 0xc62e885a30af2 0x1a1c01880a30f65 0x28c3c54031876a) (w 0xcd41c983b50062 0x166c38440318d0e 0x1a1c0ba81330062 0x209438540318042)) (q (w 0x140447740458062 0x21f2023c1110f66 0x11402340a382d6 0xc438580a30d42) (w 0x2dc1e240458042 0x1c34383850106d2 0xf5441287b30e12 0x9540c4815f08a2))) (q (q (w 0x114366819d016f 0x84018870b0146 0x28c05b404588ae 0x115c01080310e16) (w 0x2de25d8045031e 0x5d625d83b30089 0x57c1e283d501e1 0x165c134810f046e)) (q (w 0xda426f84af0a72 0x1fec0ba87070a02 0x1140c780b70d9a 0x44437084570976) (w 0x28c3d987090e1a 0x11601080310e16 0x57c1e283d50865 0xe4c25785970312)))) (q (q (q (w 0x664018870b0662 0x1c24383850106d2 0x1c3c4b780310e16 0x1c3405187b3008a) (w 0x116018870b0042 0xc4385896f0e1d 0x3c6018836a816f 0xe5c230410f8312)) (q (w 0x1fec136853d0eae 0x63c0ce81810d9a 0x115c018870b0222 0x223c38541758962) (w 0x137c3c141818062 0x6020c8c4570ff6 0x27f418b810f02ea 0x2de0228711016e))) (q (q (w 0x43e0ce816b1241 0x84087819d0311 0x642087c0310e16 0x5ac28083ef073a) (w 0x12c4018870b0042 0x1c0a0bac1890e22 0x14ec1ea88030822 0x11c136816b079a)) (q (w 0x1b343fd8175031e 0x44422b84b1021e 0x175c38880210d42 0x4da023c0b7008a) (w 0xfbc1b484af073a 0x6240b587090a02 0x84386839306d6 0x1142eb80310e16)))))) (q (q (q (q (q (w 0x27c2087c0b70e0e 0x6740c4819d02d6 0x11c387810f026f 0x114018870b0042) (w 0x1c2c09b8020808f 0x12444b4410f8062 0xda42578597078a 0x57c0b587090a02)) (q (w 0x1c1c08880210312 0x10e4387810f0726 0x2dc02381990e22 0xc438580450bae) (w 0x156c1b940458e1a 0x1c2c010804506ea 0xbd44c440458062 0xdcc1f184a708a2))) (q (q (w 0x114343404786ea 0x19e0d08066808b 0x1c2c010868704aa 0x5a41c640b78062) (w 0x43e1d081990312 0x11408786e10575 0x43e018870b0042 0x28a40f8891d00f5)) (q (w 0x1b341c981110762 0x95c24b863480f7 0x9a42a087c10042 0x44411b83930ff6) (w 0x11403d80b70d9a 0x2dc11b80310e16 0x1a1a022c687021e 0x3c4343407b93de)))) (q (q (q (w 0x1ec44183ee816f 0x2dc018870b008a 0xf42010c0210d0e 0x16dc11283d502be) (w 0xc342a74031848a 0x80c35140458616 0x9cc0ab827080f7 0xd944008202816f)) (q (w 0x72c42f40f18622 0x154054801702f6 0x43e07d80ab04da 0x1aa09bc3690a21) (w 0x4ec284406b9412 0x5d437a890e82eb 0x9a20bac13b1482 0x201429c810f821e))) (q (q (w 0x137c48d803509da 0x197408387990f2e 0xe4c39186770de6 0x78c52041818dae) (w 0x9a20e5c1750323 0x72c0f441e38e9a 0x5d449682458276 0xaa609d81e884e3)) (q (w 0x91613882290489 0x52421285371179 0xaee0b4816b12ba 0xc5436b81ff0301) (w 0x188438582eb0303 0x22540ca809d1172 0x1cf4040818b03d2 0x11ec1ba86f502d2))))) (q (q (q (q (w 0x5d40e582bb0e76 0xc5e138816b0e66 0x1ac31081810e15 0x51c17585a10136) (w 0x20412283170292 0x1cec23d81690e7a 0x1ccc0ba81cb0576 0x1682035c27102d6)) (q (w 0x5d450882bb046a 0x74c1d541698396 0x8a439589ef06d2 0x9c0f4839b034a) (w 0x1ac0e581751292 0x11ec2ef85af06ea 0x1c620c0c7330e76 0x10dc1b4851105ae))) (q (q (w 0x7a40a489bf0e56 0x5d437a8181112a 0x1cec23d806b0396 0xbaa0c0c73302d2) (w 0x5a41ba81811182 0x25242d041698e16 0x6060ba816b046a 0x5a60c0839302d1)) (q (w 0x5d437a88950551 0x60c50541818396 0x60401381e9032a 0x5a403581cb02ea) (w 0x1ae1c985e2804f 0x9e09d8509004d 0x1ac20b4ca5d0d9d 0x1b020bac6c503ee)))) (q (q (q (w 0x22c20c0c7190196 0x1f9c51041838352 0x74e4e1840c8397 0x1bba122c2a705a5) (w 0x9c613d827f0786 0x188c3a083210749 0x1be40f881f503ee 0xaee04b870c8553)) (q (w 0x1cea154c2c70551 0xdcc1ad83f510fa 0x73c24743178e5a 0x2741df43198fea) (w 0xc6618c80328637 0x299219ac7f11249 0x20ac51d83f707c6 0x166c34243498b12))) (q (q (w 0x16bc4b1434d9476 0x11ec1b485df02b2 0x21140c585c50726 0x16241a682db1332) (w 0x7940f081a5106e 0x4c0da859f0aaa 0x256c25342db8366 0x1241f6812700fa)) (q (w 0xeac17b83250522 0x5640cc847108da 0x2524114822b0a1a 0x6d42cd8959108a) (w 0xb6c04e81e50366 0x12fc32e41b383c2 0x1964084861c8457 0x1c1c193861c8523))))))) (q (q (q (q (q (q (w 0xca16dc7150cb2 0x1f2c21d41b38366 0x2a24366434d84d6 0x6cc284803286d7) (w 0xf640b241b383ca 0x79616e803282cb 0xca1c6c16b079d 0xe860f483978276)) (q (w 0x1c621d2c4bb0ec5 0x211c01943b38aca 0x186404480fa877f 0x7b21e7c6550e06) (w 0x61401943d7872e 0x246c3d0885287b3 0x6ce0d981ec87bb 0xfb645681470065))) (q (q (w 0x4c2aa82811179 0xc4428f440591aa 0x17c42f386030bd2 0x10ce4ea80328823) (w 0x1b3436c82e90d9d 0x10ee18c86d50da6 0x1762206c3310819 0xc3c1b04451861e)) (q (w 0x6ce0d981e888c3 0x2740a0820503cd 0x50410381b283cf 0x1016507840483d3) (w 0x15540a481730469 0xc6421288bd0a6e 0x28444ae81eb0866 0x5a40f142358632)))) (q (q (q (w 0x5a625486550d9e 0x64601981910469 0x64411a8151114d 0x1acc1e341918632) (w 0xd400b80dd0cd2 0x15405580a90432 0x1e3c277826901f6 0x22d4181856b0a86)) (q (w 0x37604481070952 0x2962083c1910f49 0x2da0c8ca5b0902 0x1e9407e819104aa) (w 0x29ec1c940b7868a 0x78e25a89408323 0xd8a11ac4b712fd 0x12d40904425897e))) (q (q (w 0xd2600583488243 0x2a3a219c4b51285 0x834260447b8962 0x125e242876a891f) (w 0x218a25bc4b51289 0x12c450944c188fe 0x135e09589668963 0xba20e9c33103a5)) (q (w 0x42419342e98902 0x12ce25988b6864f 0x10021a6c4c30699 0x11dc2f644018986) (w 0x136e25e88be8987 0x258216dc29105b5 0x3c1a444bd897a 0x12e625c888c8693))))) (q (q (q (q (w 0x12ca0aec3f302b9 0x173c23144b387e6 0x1572285c4a90606 0x28e448b8463003a) (w 0x278c36a451f806a 0x153e1d685368a77 0x120e37784830d65 0xe922adc92b0605)) (q (w 0x6540b9455d861e 0x27341fc857482e7 0x954118804302e6 0x1bc2021c345145a) (w 0x1e920b9c6e50902 0xc5406e40438086 0xeb41508a2881bb 0xc643ed881b0a6e))) (q (q (w 0x221c32443f9868a 0xe0e1c181388aeb 0x18e1c18063060d 0x91c01a801d06a9) (w 0x269447b8a39122e 0x150c3c7852704d2 0x6c40008062848f 0x15442dd8519004a)) (q (w 0x92c09884d5099a 0x28e448b8269038a 0x13e43a587c70a72 0x1952000c1f7012e) (w 0x142a012c65b0902 0x413483130496 0x15ac2e580638a72 0x22cc12384290e96)))) (q (q (q (w 0x25c0fb84a9017e 0x7140bd82508263 0x14e4134826d02f7 0x1d5421488f70e96) (w 0x4c431d825184ae 0x2dc18c84150952 0x1e941098345090e 0x14ec083843d03ee)) (q (w 0x19d401283f90086 0x4c624086ef0e42 0x2dc25482510c6d 0x1e941098345090e) (w 0xfe4021853b03ee 0x19c4083843d004a 0x147a128c1310e26 0x9a429c87e1061e))) (q (q (w 0x91c2e58231046e 0x7dc09886e304a2 0x14ec083843d07f2 0x1e9410980250086) (w 0x12a418c8415016e 0x1d2c03143838176 0x121c1c189a5119a 0x1c4c3388097068a)) (q (w 0x94412385cb0ad6 0xfe40fb81310dc6 0x10c29d8107087a 0x2dc3d28213004a) (w 0x18e2548319082a 0x92c00083130a15 0x18c0b4842911ee 0x36c123856b0b96)))))) (q (q (q (q (q (w 0x19c4371871304a2 0x7dc01280970262 0x84c1fc843d0a76 0x41c25480430f4a) (w 0x121c05b8319082a 0x15c2674001868a 0x41c00080208087 0x41c0da87a48003)) (q (w 0x21ac1a0861880c7 0x2de1b283630622 0x1982083c87b0241 0x181c32a86630a96) (w 0x5a60fb88ec8263 0x402123c1f90ee5 0x1564326424b84ae 0x94632a864b0cc6))) (q (q (w 0xd52189c5c712d1 0x77c0ee81c38386 0xcde19b86da86ab 0x1a621c1c5750cc1) (w 0xbdc22a417582ea 0xfe60fb823485ef 0x193432e81930bd5 0x11dc189425184a2)) (q (w 0x1092189c6550cc6 0x1ec42a0848d0f82 0x64e0c9874f04d6 0x4ec486815712b9) (w 0x2be09280ae8853 0x24ea22ac1950589 0x93c363448d8176 0x198a127c8330c5e)))) (q (q (q (w 0x1f8a285c65508ee 0x8fc2ee451f83ee 0x52445188948a97 0x1b4a2acc89b1432) (w 0x1cc22c4c6d707ea 0x19622cfc73f07ea 0x822d0c6a5012e 0xbd200dc01b077e)) (q (w 0x228418c84491206 0x39a2dbc3190892 0x16dc31540e786de 0x3f452f89348b6f) (w 0xf661e483d88b8b 0x11a40ac815501d6 0x228448583e70642 0x18ac22489030b6e))) (q (q (w 0xf6448444698632 0x11a4514815702a2 0xc6431585b71216 0x121438e44698f4a) (w 0x13322dbc4690d8a 0x9ac24d868f02fa 0xec0bb84d682fb 0x198201dc2230442)) (q (w 0x129a0bbc60703fe 0x88e49b829707d2 0xfa612b8a110435 0x3fa26bc5c510fd) (w 0x220a07fc25504ae 0x943e885c5832e 0x3fc52187f68b9b 0xbd405840ff81fa))))) (q (q (q (q (w 0x95c03c88d50f5a 0x65c08a89b70ca2 0x1f4c07e80ff005e 0x216a058c19701fe) (w 0xd3c1ae89a11496 0x200c29c867f04ce 0x1ac26f8441087e 0x193c32d882d02ba)) (q (w 0x19341c986570c8a 0x1e7c0c3406b8cba 0x56c33089a700d6 0x84c0f8821102a2) (w 0xe0c25c406b8cc6 0xc8432c865d0cc2 0xc24160813f07de 0x1434029818b13de))) (q (q (w 0x19444db80790172 0x1ac2e28115005e 0x2c407e8a5f046e 0x3a2029c1970b9a) (w 0x34c03c8151115e 0xbc32889b70316 0x297c08a8053032e 0x9cc3fb402f81fa)) (q (w 0x94c430405381fa 0x1fda029c0530fee 0xbe01780530336 0xca029c2d7101d) (w 0xfd42fc406b9332 0x1b041f986be8163 0x1a9c43c873681d3 0x28d431740ff8daa)))) (q (q (q (w 0x57651386b9017e 0xda0c3c7ed0dd9 0x13dc2958a210b02 0x2372133c4f90f8e) (w 0x16b429580370b4a 0x18640fa86ce84e7 0x50e0a181b2869f 0x1fe40d2809702d1)) (q (w 0x1bf40b988bd086a 0x4437086cb0ca2 0xa0c0058281001e 0x24cc1ca41698726) (w 0x5320b9c2d71522 0xd5c047443f8412 0x11061878778811f 0xa5a2c0c209135d))) (q (q (w 0x20a155c2b90556 0x1eaa15cc4770682 0x220c0008319132e 0x143401945a59082) (w 0x16ee2dd84468b8b 0xce22e6c3bf0fed 0xfc401943398196 0x19322e7c3bf0fbe)) (q (w 0x79a2ebc3bf0196 0x4141138611034a 0x57c1df878f09ba 0x7044aa8588820b) (w 0x51c0c581590332 0x16220e0c3bf0fbe 0x7040ab81991432 0x17c41c981050a0a))))))))) (q (q (q (q (q (q (q (q (w 0x51c0c6818b0d62 0x19342e783bf0fbe 0x175c3674105877e 0x27fc08241c1877e) (w 0xcc1df86b10382 0x4141f687de820b 0x7061df86cd0b8a 0xcec24884a10db9)) (q (w 0xf1402f83d51522 0x12bc1588597000a 0x8b43698a2f047a 0x74436c83750832) (w 0x1b3433586c90726 0x1b3c36a8213002a 0x71c21b83bf0a76 0x565208a10800b))) (q (q (w 0x51c0c6815f000a 0x560a38014800b 0x8b451788390875 0xe4c002801506ea) (w 0x4da002c3bf0a76 0xdd411686d3145e 0xefc36a83930db2 0x5436c82d7000a)) (q (w 0xefc36686cf0a76 0x171408281c10066 0x161df86cd0fbe 0x1c2432d81670c3d) (w 0x1c94502870480bf 0xc641be83770e26 0x4de1878300820b 0x1de20b3c3bf1269)))) (q (q (q (w 0x18c18c41c18632 0xefc1c981c080c7 0x79c16e82ea83cf 0x14e20f3c9dd1422) (w 0xd6c4b285011436 0x784475826d05be 0xe4c04081e703e2 0x63c0318009077e)) (q (w 0x62c28b89dd0a6e 0xdd20f0c5c1028e 0xcc0f0822d002a 0x1c004800503d2) (w 0x56c0f6401582ce 0x79e53c865e83c3 0x198200ac3ed0029 0x1d0438e8625141a))) (q (q (w 0x143400a41e98e1e 0x93c3bd40158066 0xfd40c9422d8c86 0x8b42f288c310d6) (w 0x6c1c98411049e 0x1f41608048845b 0x49c12e80d9045a 0x29fc28680591452)) (q (w 0xefc0ac81570332 0x542348009000a 0x63c0c6815f000e 0x16042e681470316) (w 0x15a41814005828e 0x1f600484e08093 0xa2002c0050065 0x2740b3802b0282))))) (q (q (q (q (w 0xf4416e81708057 0x1c00a862b07c6 0x256401940d980c6 0x1e00383f0824f) (w 0x2134204818f024d 0xefc1c983650afe 0xe7c02c8970824f 0x16dc06c8a23073a)) (q (w 0xae01585cc80b3 0x16dc02c830f024d 0x6c06c84ad1446 0x1e02015c0150056) (w 0x6d445e82df00de 0x186423b862680b3 0x49e27d85d481b3 0xca0a0c5450065))) (q (q (w 0xc640da80010852 0x59e28b8032828f 0x63c099858f11c5 0x293c0c4818d06ce) (w 0x5c61cf84ad02da 0x8b635c82191175 0x1274193812712be 0x26c2188843086e)) (q (w 0x5c44f4806d00de 0x59c01584ad07aa 0x6c3e8862b0b6e 0x27fc50380330632) (w 0xefc1c9814700c6 0x49c26d822c80db 0x10c44218437064e 0x27a444a806f0136)))) (q (q (q (w 0xefc4ff84ad0726 0x16dc00d830f0632 0xac036878509ea 0x281c01987d102ce) (w 0xae1df814700c6 0xcc01582dd1445 0xca015c14712e2 0xac1b7806d9182)) (q (w 0x1f22015c0630632 0x18e1c984bb096a 0x25aa03ec09d00f9 0x8d204ec4b507fe) (w 0xdbc46041478f86 0x5c618885ee82cf 0x2482116c1951105 0xc740834235890e))) (q (q (w 0x4ac09783c4820f 0xac64cc8692825f 0x78a1bbc2bb0d55 0xc7420041e3861e) (w 0x9ae13586d887a3 0x8d21f6c1990315 0x21043494235833a 0xfcc412873a87e3)) (q (w 0x1046349816b0e6a 0x9aa20cc8f70e19 0x1aaa135c18f033a 0x1c6a154c83d0552) (w 0x106432f443b8682 0xd8c2c2878f0833 0xefc35581910876 0x1f0452a871a8877)))))) (q (q (q (q (q (w 0x1b6411f82250a62 0x10ee23c81910876 0xd6a23cc1551309 0x9a40c584790552) (w 0xc3c38642a98d26 0x1aac402841888f3 0xaa615486d9077e 0x14e4154826b0d25)) (q (w 0x1d0c11285310a52 0x11e43a0426b8876 0x1276184840d0553 0xd92270c93f0579) (w 0x1064355449d893a 0x13841ad818b0292 0x15e424e44198d26 0x106611b84190e96))) (q (q (w 0x106424ec1990d25 0x9ae21d874304d6 0x246c47b80910ed1 0x2014392865f0e1a) (w 0xdc40e2823b0f2e 0x1b620e2c26b1162 0xdc411b81c500ce 0xc640c8869304d6)) (q (w 0x106610481ea838b 0x25c3118a250d55 0x246c040870d0112 0x10ee0c886930632) (w 0x188c36c894711c9 0x3f4084810d0216 0x147c3a044f58d26 0x1b0c2348219043a)))) (q (q (q (w 0x1be454285a50d56 0x32c38d421d8d26 0x13d421d84fb8d86 0x8c412b89c48a2f) (w 0x7dc0d287410a2e 0x4cc05d81dd03be 0x177c3e386930316 0x47447286d9043a)) (q (w 0x4760c884f50876 0x1a4c08e850d0d55 0xddc2868692823b 0x17fc3498991023a) (w 0x18fc05f871a823b 0x47627a843b023a 0x1340c5813306a9 0x1a4c37b8799006a))) (q (q (w 0x10ec15d85df0f8e 0x4a026c19109ea 0x814425895907e2 0x1be4109804d0d56) (w 0x10ec27d811d0d26 0x1b62026c31909ea 0x11c44be81f111d6 0x63c204839d0552)) (q (w 0x1de418484df0b46 0x1cea08ec19109ea 0xc64349811d0332 0x2794386404d809a) (w 0x1340c884f50ef2 0xd4030404d8632 0x5ac208835a80c3 0x13434981890d26))))) (q (q (q (q (w 0x47638d80cb0d86 0x188c35582051135 0x1a4c0408089012e 0x47624e811c8323) (w 0x1c6c06581cf0d85 0x47439d83f30e6a 0xd6a08ec04d0d26 0x8761b9804d0562)) (q (w 0xf543a183410a95 0x7140af83cd062e 0x67436c821d0d86 0x12b42558693031e) (w 0x1cec1ad8373023a 0x1cb427a871b07ea 0x9ac36141c5809a 0x7140c4815f02d6))) (q (q (w 0xd6c1fa873b09ea 0x12b425586930e5a 0x79a026c11d009a 0x68c3a041918322) (w 0x644184847913ca 0x474026870d09ea 0x854476404d8cbe 0x9841c9891b0ee2)) (q (w 0x5240f087b4823b 0x71620781888323 0x7860ff83150979 0x62a0f3c1991079) (w 0x1a0410ec149105e 0xfec2c4826b877e 0x137426388e08553 0x132158c1a90a4e)))) (q (q (q (w 0xcfc2a342bb92a2 0x290c3054315867a 0x38e071804c862f 0x2ca1aaca6b0c15) (w 0xa0c4cc40b3832a 0xdde25f86a886b7 0x1c62059c0b30065 0x23435443cd897e)) (q (w 0x12ec1b243f18c42 0xfc43c983b28813 0x18e25f80628767 0xfc6514854f11f5) (w 0x23ea207c4bb0d89 0x6f403a8449143e 0x21243f282550376 0x13203ac393077e))) (q (q (w 0x99c07b41bb886a 0x99e25f86c0837b 0x1caa208c4bf0c79 0x3041e64435897e) (w 0x206c2248a1e8183 0x10ee16a8048879b 0x1c0223cc7b70099 0x8341c9449d896a)) (q (w 0xcc0338848896b 0x282c01940678726 0x2612033c39300ce 0xcc42484bb93de) (w 0xefc47b8020897f 0x3f4402822b0726 0x3041df8377133a 0x95413382590822))))))) (q (q (q (q (q (q (w 0x8ae1c9833100ce 0x894026815f085d 0x3041158531006e 0x8341bb82670822) (w 0xefc25484bf0662 0x19c12a8259046e 0xcc0ca80330726 0x65401942258726)) (q (w 0x72442f422b8726 0x8c0b1816100ba 0x9c4211841f06f2 0x277c1c783c5025e) (w 0x14b42c985970b5e 0xdc40b88190a5e 0xf5411b84ab0952 0x18c1b481a90266))) (q (q (w 0x104c0c5813f107e 0x8ac112884913da 0x1902011c0670066 0x277c22d8661017a) (w 0x19c12c84ab0b26 0x13542dd405d8726 0xb9c1be84590392 0x108c20f812b02c2)) (q (w 0x17429785b10442 0x19c11b84870952 0xcbc534405d86d2 0x16642da83c30846) (w 0xda4011805d0562 0x8dc25584a90352 0x20fc09983d500c6 0x27b4209818b027e)))) (q (q (q (w 0xcc11582251092 0x1c4026402380ce 0x27d424f802300bb 0x21244f684130316) (w 0x95411280330456 0x8e1c98067077e 0x16bc20f84370471 0xda40d484a90a5a)) (q (w 0x18c1ba89d1086a 0x1d41e6804d006e 0x12d40198237044a 0xe4c03380230662) (w 0xcc420880c10456 0xe4c03382590046 0x209c19883768047 0x8e0118393077e))) (q (q (w 0x954011833104cd 0x8c207839300ce 0x8e1c9806704aa 0x8c3f2406393ae) (w 0x127425a844480cf 0x8ac03380630046 0x18e11a873c8047 0x2400087ab0631)) (q (w 0x157c308400d801a 0x20404b80890d36 0x1b34261891b0d62 0x19e01180bf08ee) (w 0xc4436d81a30c21 0x1b3a038c6cd061e 0x8c31880758a46 0x1c42518588817b))))) (q (q (q (q (w 0xc4436d86110612 0x1b3434d80bd061e 0x1b6c251861080e3 0x1b34184830f0622) (w 0x2245128610817b 0x1b3c05e84cb0102 0x1c415480330dae 0x1c601186cd0c62)) (q (w 0x8c01587a70eed 0x2f608a864d00e2 0x844060c9ef08e1 0x2f403a869a8257) (w 0x8c32686cd0c62 0x19c0d786dc80eb 0xc2418786db0d9e 0x193408a807100ea))) (q (q (w 0xd12033c6cd0c62 0x11d431340719212 0xeb415040758c3e 0x1c4215834507e2) (w 0x14dc03840bd8002 0x20c43084071817a 0x2184436887e817b 0x58626b8032825f)) (q (w 0x8c1a383db0ba5 0x6a40f9803a8393 0x8964f086608077 0x132115c42d0099) (w 0xdbc02642398862 0x99e20a845284ab 0xdd2150c7ab0099 0x109c02642a9882a)))) (q (q (q (w 0x9b6011826c8563 0xd82173c02306c9 0x1124026432f8046 0xd86226804c868f) (w 0x11921b2c02308c5 0x8c22f436f8046 0xdde011840686eb 0x12521bec0230805)) (q (w 0x8c24d43938046 0xd8e0118362878b 0x12621afc02306bd 0x6d402643cd8046) (w 0xf6e225804c836b 0x1320dcc1b90099 0x8c13441b7836e 0xfc6011880684d3))) (q (q (w 0xdca201c0230f31 0x8c4694373882a 0x103e0118776880f 0x23c2208c02311d9) (w 0x8c46d441f8046 0x10ae3af804c884f 0x1dca216c02309bd 0x8c282442f8046)) (q (w 0x10d601185de8863 0x1e5a224c0230bc5 0x8c257444b8046 0x114e01188b0889b) (w 0x13210fc21f0099 0x8c48d42f385e6 0x116e011898288b3 0x13222fc8d70099)))))) (q (q (q (q (q (w 0x8c14244638efa 0x119649e804c850b 0x221223ac0230ef1 0x8c3bf44958046) (w 0x126e01185108933 0x25a224ec94b0099 0x2844026449f8046 0x12ae48a804c8953)) (q (w 0x2272257c02310d1 0x105432344b58046 0x130e522804c897f 0x132263ca290099) (w 0x8c12d42df85be 0x8f6011823c84b7 0x13226aca670099 0x8c29144218842))) (q (q (w 0x132e01184ca89bf 0xdc2244c0230911 0x8c2b243718046 0xc9e011832689eb) (w 0x14fa0dfc415037d 0xbc402644fb882a 0x1416464804c85e3 0x240224bc023092d)) (q (w 0x3ac0264511882a 0x145e445804c81d7 0xe121ddc0230775 0x8c3c34385882a) (w 0xd4601183508a3f 0x17ba291c02313a5 0x40402645298046 0x14be0118a6c8203)))) (q (q (q (w 0x298210dc21b0099 0x8c2e1453f8046 0x157e44c804c8a97 0xf822b2ca750099) (w 0x8c54843e1882a 0x1606454804c8aff 0x1322c7c9070099 0x208402645999206)) (q (w 0x60e01181828b4b 0x3c2087c023021d 0x8c15940f18046 0xc601180308567) (w 0x13210bc023042d 0x8c20b45b1931e 0x24e0118092882f 0x1182023c415008d))) (q (q (w 0x8c05b44618046 0xeae20a83aa816f 0x1321eec02307b9 0x101402645bb8f02) (w 0xc6620a8318880b 0xe5216dc02305b5 0x92c02643958046 0x39e073804c8497)) (q (w 0x1dc20c9c0230325 0x8c12345c38046 0x5a60b4804c848f 0x14a0d7c1af0099) (w 0x8c18940538046 0xfa61f4804c8627 0x5f2214c4290099 0x8c0b9417d8046))))) (q (q (q (q (w 0x3fe01180fe82e7 0x132047c08f0099 0xaac026416782ce 0x41620a81048557) (w 0x7a2083c023020d 0x105403e41e9882a 0x5c6011817080fb 0x70202cc0590099)) (q (w 0x11020e0c023082a 0x8c1d944158046 0x19e033804c8047 0x45a026c0710099) (w 0x10dc1f840718232 0xece187871c822f 0x1aa21f8c45d0e2d 0x61a220c6a707e6))) (q (q (w 0x10d20c3c8bb05ae 0x1aba22ec2030fd6 0x42432445cf8166 0x29c452f869a8ba7) (w 0x8e22eac0fd0066 0x174c30645d7834a 0x95435245d38baa 0x11041fa867d1332)) (q (w 0x9544cc45db8d52 0x1adc26f864a8bbb 0x744010862f0d72 0xb5c187849683a3) (w 0x28e4470864a8bbf 0x10544d686408bc3 0xe741b745e3893e 0x6860d089848bcf)))) (q (q (q (w 0x3e005800f1401 0x17a612c8a6b0065 0x1c225cc30f0971 0xd5c05e86cb059a) (w 0x21842f480bd0232 0x1fc03481ba80e3 0x175a034c2ff0b52 0xb5c4cf407f886e)) (q (w 0x16a618484748233 0x175e18c804b0ba6 0x9940af885103b1 0x10d43e380370306) (w 0xde0d484490a56 0x1c7c38e81f90f29 0x60e18c808d08ba 0x76647085210ee9))) (q (q (w 0x108a290c5af0869 0x150c2d58269042a 0x14a42c28579077a 0x103c2308427050a) (w 0xaa210ac30f05ae 0x8ec01c43bd82d6 0x17a63e783628073 0xd0c32182730c59)) (q (w 0x11242bf833b12f2 0x7dc13442738632 0x102c1de89108bd7 0x230c259886a877b) (w 0xb5c1ca440b918e 0x17be18c845c8bdb 0x10021eec1f107b9 0x1a2a2f8c1f7061e)))))))) (q (q (q (q (q (q (q (w 0x17d633185c7047e 0x17e618187f306dd 0xf46330817707a1 0x15be3a880cb0add) (w 0xb8c2e282dd10a9 0x112a2ffc03300de 0x43436b42b7856e 0x182e48c87448c07)) (q (w 0xb8e037885505c5 0x26f2311c7530db5 0x29417180330332 0xc0a171c06f0bfe) (w 0x65c4de42b5856a 0x1bc05282e30066 0x15bc34c406f8bfe 0x4cc1f640a58d46))) (q (q (w 0x26ac08042e39472 0x9a41368237031e 0x40617187e10a72 0x15d40bb807d0ab1) (w 0x7c422b86510c9a 0x194c07080f082ef 0xc240d742e38c0e 0x1f4420a84750cc2)) (q (w 0x19641fa83130166 0x1f42189c6530cba 0x14ca1f6c50b0166 0xb8a285c653061e) (w 0x142c33083131362 0x10b42bc865504b2 0x19641fa83bf07da 0x4a4331450b8cba)))) (q (q (q (w 0x10b42bc86550a16 0x197432c83f507da 0x192c0898a0a8253 0x142e01789f68227) (w 0x17fe36f80971209 0x18be1da80b3112d 0x15bc120835d0d2d 0x1b8c36f80970196)) (q (w 0x9f413d82790c9e 0x18bc35983b50906 0x18c624086e28c5f 0x92c31bc199132d) (w 0x16b44918437083a 0xcc35986ff0c66 0xcec1a083430ac6 0x90408680d10ade))) (q (q (w 0x193c37186df012e 0x9e431786c90c62 0x9f413f827704f6 0x18fe0e780328c5f) (w 0x18bc377879b0d66 0x3442b5878f0dc6 0x17ca068c6df012e 0x346068810b059e)) (q (w 0xea43e68a030a29 0x63c11b84e08a2b 0x13860fb826d0bd6 0x9f413f847f1111) (w 0x9f413d83388c5f 0x346068864e8673 0x191e13e827b150d 0x1b8c19cc4850671))))) (q (q (q (q (w 0x4cc327859b0d66 0x158c293881d1472 0x193c04b89050ad6 0xce4327465f8dbe) (w 0x197e32f86828673 0xf9413b832108e1 0xf6c237466582d6 0xebc1c6829706e6)) (q (w 0xc84332816b038a 0x7dc0fa86fb0c26 0xf94441819d0d92 0x34413b868302d6) (w 0x21c20e2c65f03e2 0x67413a811f0976 0x7c437d81f70d92 0x29da08fc1c50cbe))) (q (q (w 0x7c413b811f0642 0x9dc222411f8cbe 0x1bec36481d3033a 0x47c30981f903ea) (w 0xb1c32f81f104ee 0xe3c0ea8904823f 0x1bec23484350b22 0x1bac13f827903ee)) (q (w 0x47c34141c581a2 0xc6431b82a0823f 0x293408f82770002 0x57c428838e83ab) (w 0x75421a82170b22 0xfdc13f827b04f2 0x344375811f0dde 0x71408d826c83ab)))) (q (q (q (w 0x63c21885430fd6 0xe7416785f30826 0x9e421a85910716 0x11342cb83c307aa) (w 0xfdc0ea848304fe 0x344375811f0dde 0x67436441c584f6 0xe741ea8413038a)) (q (w 0x16442cb838b0786 0x7542418435089a 0xfdc13f827b04f2 0x344375811f0dde) (w 0x11fc29040d18d06 0x9e409b411f8c5e 0x15c419c413784fa 0x1320e2c4850896))) (q (q (w 0x1bec09984690b36 0xadc2c988e7071e 0x193c2ff80970ace 0x9f413f82790dbe) (w 0x1bcc37583f50d06 0x59410b41d581a2 0x69c4cc86ef04e2 0x11342d785970846)) (q (w 0x9ec1098319086a 0x9f400186e704fe 0x34437983f50d06 0xc08f86b28007) (w 0x1bac1fa81d506e6 0x1b8a001c0d10de6 0x1a0c2ee86b3090a 0x47c31886ee823f)))))) (q (q (q (q (q (w 0x193a08fc0030632 0x207419c41658bfe 0x193c2ff86e30ac6 0x17fc40f8822834f) (w 0x9ec32786e30dbe 0x108c0d285450176 0x9fc2d980030bba 0x112c1f986ef04fa)) (q (w 0x1acc06886f3023e 0x592001c683034e 0x1062001c0030ad2 0xb7434e40d18102) (w 0xea4541411f8006 0xc015869c82cb 0x191c40f8136834f 0x85e231845e83ab))) (q (q (w 0x16941a389c30a6e 0x7160e286b284e3 0x2a3208fc11f0d05 0x1a740da847900de) (w 0x34430942778006 0x1bfc1a081710482 0xac327810d04ee 0x9f413d82790dbe)) (q (w 0x6d437183bf0d92 0x1bea068c0030d3a 0x1b8c23b80d103aa 0x18ca0b8c6ff0dbe) (w 0xc3c20284cb04ae 0x1a7432786df002a 0x34437d86e30006 0x1a742dd808102e2)))) (q (q (q (w 0x34637181c50006 0x1bac34181670ddd 0xc34e83f507e6 0x346068811f0de6) (w 0x9f413f88f50891 0x226c341411f81a2 0xc4437d86130412 0x241418081370102)) (q (w 0x1a7413e82790dbe 0x287437d41678006 0x1b7c28881370612 0xfd437980d10dc6) (w 0x4de001869d0dd6 0x7c419c84170d65 0x193c08681eb0dc6 0xc34e83bf0d92))) (q (q (w 0x20742d68423034a 0x4dc2b585630a86 0x12b4068827d04fe 0x1bac34183f70dde) (w 0x1acc05186fe826f 0x1b7c2b789db0682 0x1a0c09b80810dc6 0xfd41fb86f30dde)) (q (w 0x9f413d8279095a 0xefc364864f021a 0xdcc37580030d3a 0xadc36f413781a2) (w 0x1a7413e82790056 0x1e8a0b8c1370006 0x47c21a81a50b22 0x9e40b88081034e))))) (q (q (q (q (w 0x1bac001869d04fe 0x5bc4f3411f826e 0x5be15488c0826f 0x108c2d9856902cd) (w 0x34413e827f034a 0x224413640d1823e 0x15ac0b341718a86 0x34450c81f102e2)) (q (w 0xefc364864f021a 0x1a0c001869d0292 0xc34e802b023e 0xaec0aa842a8007) (w 0x1b34188841e81a3 0x25ca08fc6cf0196 0xe54208845d086e 0x69e4f7839882cf))) (q (q (w 0x7161d682070755 0x75625489570065 0x6d406980d505bd 0x9c36040d383aa) (w 0x21941b68648804f 0x19342df8071077e 0x894479842d081e 0x1c619d86610c0e)) (q (w 0x8341378259097d 0x32c4d983f50e2a 0x35610981bd0302 0xca0dec7d501ed) (w 0xca0eac159142e 0xfd41f8871509aa 0x27bc26342258e32 0x8942d480c08483)))) (q (q (q (w 0xca137c03307f6 0x8340a886cf02e2 0x894218826f03e2 0x9be015822587f6) (w 0x5063f780bb0281 0x77c51c80350385 0x1e3c29388f7134a 0x161417341c38006)) (q (w 0x50414d81c304ef 0x13438186550d1a 0x4cc11284690426 0x1a8c0aa84710612) (w 0x1aa0a0c15104de 0x11a438a81411396 0x5542368225009a 0x89402680d102a2))) (q (q (w 0x17dc11b819280d7 0x6540cb822f0d9e 0x5ac4cc81850562 0x131c236871f0066) (w 0x1340358469095a 0x266c0194141844a 0x11a402681410327 0x20440194141844a)) (q (w 0x134035814102b2 0x10a035c22508d2 0x1c7c11f8249049a 0x9c449c80a903b6) (w 0x13c42a184ef0a4e 0xc4404682e70b0a 0xafc1fe8619069e 0x66450b84130d46))))))) (q (q (q (q (q (w 0x123c1d886cf0d12 0x1b94338806b0e32 0x296a021c7030e26 0x26a2035c0fd14be) (w 0x1ac4624141841a 0xcc02180fd0282 0x3f40a080328087 0x564170406b8fee)) (q (w 0x1ac108880d08e2 0x896008800e8387 0x8be01984d7059a 0x70c18f80330282) (w 0x902035c0fd00d6 0xbac23a41418422 0xc24026806b0387 0x664278815908e2))) (q (q (w 0xbac2d484708483 0x13c44f889ef009a 0xb32120c24100d6 0x504120424d863e) (w 0x21ba0a0c0330422 0x2c439f42418722 0x93c23a877b096e 0x107a058c0670c86)) (q (w 0x944025824f812e 0x1e407680bb08ea 0xbd4120825d0162 0xc8412682a30582) (w 0x157c18484370026 0x4ec09e84690036 0x5b4238846d098e 0x169c4f7818b039e)))) (q (q (q (w 0x50426a821100d6 0x11ac2cf40798066 0x11a423a858912ea 0x15942388309039e) (w 0x63c0cc819502b2 0xcc0a084d500f2 0x1e6108806b0086 0x2c604081ed01c1)) (q (w 0xa9c247828f0649 0x32c0de40ed874e 0x5064ba8474827b 0x27cc0a0820f0279) (w 0xc4c070884502aa 0x834035804308d2 0x1354505823701da 0x73c1df80790066))) (q (q (w 0x27cc0e141418066 0x65422a89ed13a2 0x1ac01980ed041a 0x1360a0804d00f2) (w 0x3ae075854f098d 0x3ac0a8815b0731 0x118c2c740eb80f2 0x50407585368283)) (q (w 0x255c10f40eb835e 0x3ac45583c90526 0x6f60d782ef0282 0x6f428b8185043d) (w 0xa4c17788ab0792 0x6bc07585650282 0x506153832481d7 0x3ae03c81af01d6))))) (q (q (q (w 0x25d4025879b0841 0x1d2c0108469085a 0x1ac02181930097 0x27e423385990556) (w 0xf64209418580f2 0x5440ad8465030a 0x56c54b846702ae 0x546233821702a2)) (q (w 0xb9a0adc4410d29 0xc240a8857900d6 0x5061ed814082a3 0x61617584f1109d) (w 0x13cc29b88110095 0xeb41d8815902aa 0x15e40a0821708da 0x544184812100a2))) (q (q (w 0x12e021806b00f2 0x5061d881990545 0x1cfa0c9c3270cc5 0x1c041fa80330282) (w 0x2b40a0c7310326 0x840a8804b0c4e 0x12e07580790086 0x81c0db809f07ad)) (q (w 0xe84025800500f2 0x11c2002c04b040e 0x12e002820703aa 0xfcc39884d50e71) (w 0x21ac23a803307ea 0x4fc4690e7e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932475),(1,67),(2,16711884914),(3,1053944579668435079),(6,1053948977983152251),(7,107215269806113),(10,12550856839),(13,1523798),(16,1491030),(17,4868228962204416073311884812148768),(18,15704481822),(19,1080964527627829306),(21,1499259),(23,842269347316768798),(24,7708093146761310117780219574329370),(25,174),(27,3549723772769303847361064298881050),(28,276878198174164375078414822759513748996727802574553122),(29,427414925912374008010874726707911331340337),(31,2474738729894689620683561684582431),(32,544755279586764154399802687632),(33,16711041114),(34,15052993573043837698114),(35,9335137993614819819635),(36,1932092624492707862),(37,16711606386),(38,16711688306),(39,19948530483311984024567814),(40,563010432668467232),(41,36574286205931623916429337),(42,708186330525489717430808944659),(44,124257364795506),(45,12618090910408166268998),(46,1099002566376079474),(47,10552591536044666003482),(48,282277532887434866873424109583),(49,74962034761624448641466480),(51,105563586183232),(52,1103506163989913714),(53,2039841),(54,15503999159),(55,1728663),(56,74961554961601809741627422),(58,1135035759159369752),(60,16711360626),(61,103369872709855966212309014),(62,6863013050369298194547),(63,115456573587507),(65,549505682375409751),(71,1139527816330846322),(73,549499633785896989),(78,309521886228307425713168195616),(79,623997044287377577697765900320),(80,12215058583),(81,9335137998015013806255),(82,3772978833328773674844591602524182),(87,475424591429361582716839133320),(88,101166211072023),(89,16980123835),(91,1585405617500774432),(94,105563317084184),(96,136903694680239),(104,15772475506),(105,6899906535768206827634),(106,338961118208069100245021825740002564497430),(107,85772310077578),(108,138548666654744),(110,30907045937989236748581815078237757465),(112,12215058455),(113,126035128894303908177338399),(114,1139516820946133137),(115,1121525515335434354),(116,1080992565912526906),(117,16980582514),(118,136905372475544),(119,549505682375376928),(120,4243161012350191083542),(127,792356587177400500631468638240),(128,22016444412457346477275998493331144574017646886943),(130,24831221861),(131,37783396443447392205013017),(135,239478555724302879372056982676053456799775627191435274),(136,704545),(137,1121502421831860254),(138,12886179873),(139,14020628946655160008764),(140,846849518568709254457613541448),(142,2474726338101368112152282130538518),(143,58030800790473607489986582),(144,1585335794418778144),(145,12953264273),(147,45943645779875041280000025),(148,8855473089408288423966),(149,136903694606489),(151,136902150914081),(152,9298275989427467845662),(155,581890458303198084178522620038),(156,1468229558448218118),(158,302084874861904044204163850262),(160,623997043918433673628942524441),(161,1121523313359126711),(162,309521584070535900715876286496),(163,13023964301730452537376),(166,1040432681274515591),(173,623994323982904467961577652256),(174,102265050619931),(176,1179681),(178,16175128759),(179,41374696107536609901298861511373373462),(180,74962034770640997905743982),(183,1053969318680060019),(184,15975668589031089176608),(185,3813556031937724432770622420639831),(186,9150449853955188408377),(187,4766938243191594713808690748006430),(188,127558851780647),(189,307039355139028687716138369052),(190,528181378281776873853403463729148384788512),(192,1080966172666748955),(193,623996737443894346854548561945),(194,136905305702511),(195,299616249482075199291347124249),(200,1040455771018879126),(201,9297717519982655103001),(208,1139543212648366273),(209,136904701575321),(211,15503581350),(214,1053942929326727198),(216,11289920815357093109778),(217,1121499123901980838),(218,102816619585650),(220,102816350888050),(221,124258908258418),(223,846779546498056307),(224,63229301293088),(226,1135044010798669939),(228,37783433390990833404829773),(229,12654984380961251581974),(231,15772115119),(232,837755300718526519),(233,9335174030111171772610),(236,284755831075917288663650066470),(240,5131994360217860290335429858951193),(241,12987070844371237863453),(242,1974455),(243,132506654793903),(244,12618689922695858905176),(247,842273746773524627),(256,1135009369000501275),(257,12618090910408166268950),(266,11145299336279484160788125550624454024887649189920),(269,58639839069354975934070898),(270,15503646895),(273,76473450376141908490027165),(274,13087801377),(277,134155586912370),(278,129205569806511),(279,14228652065),(282,1085496166010183805),(284,134154512908402),(286,517972787932512298),(289,1585335795760980056),(290,131955959627920),(291,36876702132790063360565273),(293,76471716269595242729095282),(294,1121515617247240337),(295,3247018800379179819034),(298,129208120270962),(301,124825649424647096098873366),(307,138554908508275),(308,1441187618913452064),(309,15503646784),(310,1441187618644951072),(313,460568706494856053323698200602),(315,28991750176),(322,19109802627393729415829663466138124320),(324,14794739153262386675778),(328,126454038577185),(334,194620672491619),(336,7158178972145177116786),(340,15705333875),(342,127007083249801),(345,1072112597870639041122626953241),(346,3247018815224801386518),(347,4501500997778400657430),(348,563016481257513047),(349,129208119771250),(350,1139543212648104124),(353,15503728815),(354,128658095603887),(356,32039338462675541940101126),(360,139104932995102),(365,126454038642790),(366,16174735535),(367,124256760512626),(369,6715299453201662869534),(371,23623041056),(372,111829881547431942942285874),(373,131957100691567),(376,9335151508811345649778),(377,124259109585010),(379,138555110105305),(380,1139544862251368636),(382,284753715345052498618726211606),(394,14315123812294747291714),(395,7121289977152964534296),(396,1007731),(397,824242854582894678),(400,1121515617918664857),(401,16644776141),(403,495445992628543513),(406,309522188754829167557834375200),(407,193520221224992),(408,139104932995265),(410,1860034480363200537),(411,136352327729185),(418,16913350779),(419,139104933027954),(420,1139537162649354351),(421,9298023764757114781728),(422,37783211917445566571085856),(424,4058693556219932827670),(426,869298092376334360),(428,138555109081181),(429,129205704024239),(431,23623073880),(432,139104664330354),(433,23623073824),(434,1693419988130136120),(437,12618437700773613142038),(438,1693419988129865753),(439,1693419987324829752),(440,4501500982933449949210),(441,15436898419),(442,1693419988130267224),(443,1657386792662171696),(446,1657386792662171752),(449,1116998272918429726),(450,837770698043023475),(451,111829918476953285426864178),(456,106114617417881),(457,14020088513050675347548),(459,1499303),(466,4464634533977927385120),(473,136345482371159),(476,15503589551),(477,1032479775976032704315389599826),(478,1040434330004938867),(479,1581239),(480,846779546028187787),(482,14020088513050138345532),(483,1825580289944514897476308764278790),(486,14020088513050675216444),(487,1288113062351732750),(488,614064203168208468737903542297),(493,136905641074802),(494,3711983048085515234804286066253850),(495,401447),(496,136905372475507),(500,76471716269600192276439154),(502,12953018398),(503,1135039612953886896),(504,131957099716698),(508,96718677800160054364004384),(510,1121528812058198169),(512,36876702119267168307052576),(513,4501500967538407948302),(514,6936818045460558168178),(515,396364600662294550),(516,193522167382048),(517,623994323982769377017066127449),(518,139104932995288),(519,549499633853464608),(520,4501500980734158323734),(522,549505682375368736),(523,96722736381154319414001696),(524,1121496924475826326),(527,396334361475235862),(528,131949046652958),(530,193521630543904),(531,36875632109031702491562010),(532,1058448729051619442),(533,129208187412594),(534,27716960366),(535,4501550553319099531320),(536,28992028782),(537,4612208486017848016928),(538,28186722414),(541,1932160244524965910),(542,128655075270710),(543,1121523313090437255),(544,1080992565644091446),(545,136904701059161),(547,13724936103172250435636),(548,27918286958),(549,28723593326),(552,13872496542763753201751),(553,4501500982383090155546),(556,4501500967538407981078),(557,47833453682713),(560,1585333595462623264),(564,16711630971),(565,37782289566731082144284704),(569,1053944577587634200),(570,67077591990304),(573,113643639274792352479641625),(580,549499633786265632),(582,12766097243748724080731),(583,136905372483777),(586,69823804556050088738611222),(587,3357703783266283421725),(588,517972787932479526),(589,4501528034771206946898),(590,1135043460707270770),(591,67077592023072),(593,136905372663961),(596,842274297670066290),(597,138555109695602),(599,4464580488031405129753),(600,309521584070549423609117614102),(601,4612235521361185693788),(602,13872496542762007986201),(603,37783433390979287056089120),(604,4501550551669362319416),(605,1139543212647907503),(606,5131994360217860290335979614961696),(607,1135044010798751859),(608,309521584070553912365539541018),(609,1098993770350174322),(610,14351864145614343323654),(612,14499438098204019736582),(613,409875946682949654),(614,1747451634491162658),(615,282280554242613596177798807570),(616,122407096840672632358789126),(617,15089733908562725388294),(618,1121525515335098482),(620,819751347100196950),(621,1292599619414925344),(622,3547451),(623,3357703786014794047517),(624,792358098593123057195991621664),(627,3318037),(628,1441218405574606873),(629,15089999657227778498594),(630,3514649),(631,3547417),(632,16711999663),(634,34760011924706101771370518),(637,8255332382),(638,68726859456544),(639,563013732478443580),(640,128658296397910),(641,1116992773347090489),(642,1099007517198532722),(643,1116998272919207993),(644,102816082608267),(645,842269341948059678),(646,12282355857),(647,1139543212648358064),(649,1441187618913386528),(650,1085496718316142767),(652,3186995),(653,562998336295469085),(654,14905523218638552064018),(655,8681324441756512924499580899557402),(657,34759975017706602023329814),(659,3547447),(660,36875632109031702491906080),(661,3416379),(663,96723215973969593341706272),(665,193521630511136),(666,842259452384034902),(667,15705358563),(669,128655746359360),(671,69823804556050088671256598),(673,3547457),(674,1058448728716075162),(675,14315123807345938333762),(676,132506923581645),(677,4501501000527783804954),(678,14942313105852063088706),(680,3318087),(682,124804368777350),(683,9335169524304802873450),(684,71032915171921012888821894),(685,42041297796418856933272514776873041942),(686,4464634533977860276256),(687,107214867447922),(688,1892578),(692,3514711),(694,3383643),(696,3514715),(697,1139547610426065079),(698,864791192133902366),(699,80273610948643),(703,4243246583495850123290),(704,842273747041992818),(705,80273610948709),(707,80273610948638),(708,1080990367291924544),(710,139100838273117),(714,138548129538064),(717,129205167055014),(718,916112505588842249702752272455),(720,1035927976699158551),(723,1433770),(725,3383667),(726,3416435),(727,3449203),(728,846779546565034098),(731,12483256440),(733,102816619348082),(734,1116972981198831736),(736,12282175623),(737,4501500985682296242208),(738,1499281),(739,16912195614),(742,12282167329),(743,869297544634531894),(745,12214255649),(746,100065826226209),(747,119309226369078),(748,13872496542763753201752),(749,8855279428574112505910),(750,1058472918575865970),(751,36574249204354884537942045),(752,93698613726890970654892070),(753,9150287689179399381024),(754,4665414769688213683634311258406954),(755,1693481561116835896),(756,23287529504),(757,11806461178467179749408),(758,36876517660845726839267378),(759,4243246582945892982806),(760,36876702119266618551230496),(762,9297703984442613415961),(764,36573843362474465589395478),(769,1080969471201648671),(773,138555109113945),(785,10552654608435050905622),(789,16912957563),(799,1925307),(801,16912711773),(822,391851652568793113),(837,544986136809275417),(838,100061598179351),(858,837749804301860922),(884,1139547609419432119),(886,12618117929806504124441),(916,128658296496230),(931,1139544862318485692),(932,131956831797359),(933,3383583),(936,10551947470165694996502),(939,3449209),(941,13872496536164938293303),(942,131957099815024),(944,11745239175),(946,4464621029224211488785),(947,544999332492279840),(948,34458075451054643992690706),(950,2892063),(951,3088695),(954,111829881506892948957519927),(966,1058449279075868826),(967,3547423),(968,126456722931745),(973,86441553801713007995387935),(974,86441553801716306798895135),(975,129204092354590),(978,15704998011),(980,12765628834200420605963),(983,11437526296992653131814),(988,139104396075234),(989,3121505),(990,1139513522008596634),(991,80273610948694),(992,3514721),(994,235303676526657),(995,3449143),(998,127005405601962),(1000,12483256350),(1003,80273610948698),(1004,10470162465),(1005,136355146326136),(1006,1134987379708313724),(1008,3383607),(1012,16926990787607296603275286),(1013,3449175),(1015,26599578080272879938953242),(1016,3383639),(1019,12886147105),(1022,136345415245854),(1023,136351656386614),(1025,3416445),(1026,3514655),(1028,106115422724249),(1032,1058448728581857446),(1034,1085473625686343855),(1041,104576584920183399508426778),(1042,16175128751),(1044,103366643761299),(1045,131956831969391),(1046,131957099716638),(1048,10201079841),(1050,6457108103609828458526),(1051,15503745190),(1053,1053905541636317214),(1061,842274297670213779),(1067,309521886338902306919098548256),(1070,102266796204086),(1072,10470228001),(1074,1135043453391888414),(1075,1135043455740772441),(1077,138548666663001),(1080,9298244486775166140572),(1081,106115221397649),(1082,6863008486290155315225),(1083,16174973122),(1087,10201727009),(1088,11744403495),(1096,11745411121),(1097,1396207697464320022),(1099,1135039612953878721),(1101,1040432681274695830),(1104,16712106200),(1117,10551929440923711389721),(1121,131951596798041),(1123,128653061865561),(1125,102264782659642),(1128,85772108242972),(1132,1558314196654440474),(1134,111829918476942290041921591),(1136,11437499272096421175334),(1140,16926990841650492131721238),(1143,36876702105743724370067488),(1147,10551929453568162258970),(1148,132506655146167),(1150,16711876725),(1151,68727060914224),(1167,302085178237160657725253959702),(1168,1135039612953428143),(1169,1139544860908806301),(1170,1540278906819895321),(1171,12617969311018801094687),(1172,8356979220859825139916041431220256),(1176,252561531298705554139634548742),(1178,12886081569),(1191,1396214294534086678),(1193,1053968769125048378),(1202,128658296397914),(1207,136905372786914),(1210,1080990366889271354),(1211,136904701657289),(1213,136904768684185),(1216,11806479192865622065184),(1219,136904768684215),(1221,136355548889177),(1222,1121530462130856089),(1225,1135007167897362486),(1226,136351924822074),(1227,11812593799),(1228,129207784399023),(1229,129205167136943),(1231,103375185313602399407587400),(1233,93696068076206599713513494),(1234,10551929453568162258958),(1241,10469466139),(1244,15503507561),(1245,16712106073),(1251,1585329197147217937),(1252,8855473063568490938479),(1256,136904701657263),(1262,16644243545),(1268,837749804301860987),(1269,129208119345182),(1273,127555698098265),(1277,1134973634403524694),(1279,105565599522880),(1280,864771402066083873),(1283,105565599522849),(1285,136902151209135),(1296,11437499272096421175318),(1297,131953878589552),(1298,100617059246230),(1303,1053968769527701568),(1304,100065758928919),(1307,102264782405655),(1308,11437373169657520111647),(1309,8634112134683976319087),(1310,128658296397854),(1311,136904701575361),(1312,12416573606),(1315,837770698042949747),(1316,15533198965825870381078),(1318,12550791307),(1319,129207784300683),(1321,27808651527885493341773846),(1324,128655746220065),(1325,12885639201),(1327,106114617442457),(1329,12765561280206010277919),(1335,136902150979729),(1337,128653062004760),(1342,15503646769),(1344,139103993176234),(1349,1589819052812451862),(1350,136901480038550),(1353,16712081644),(1354,104576584920183949532782618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac13688750c1d 0x2b609085850a86 0x2b436984d50da9 0x200c019839307fe) (w 0x144259857b07ea 0x2b623483410242 0x27a0a8c23f0865 0x27427f40ad815a)) (q (w 0xc44308823f069a 0x2b401083411196 0x1b0204ec09f08d2 0x27446186d702a2) (w 0x1eec1c9409d813e 0x2b61a08121013f 0x10dc2af88770139 0x21da04ec8a107b6))) (q (q (w 0x54638088a107b6 0xcc073899b0281 0x506010815107d6 0xfcc39885dd0e71) (w 0xcc331832707ea 0x50454980210e7e 0x14025809d0c4e 0x1ac03c804d01d6)) (q (w 0x4b426741418086 0x7d449281db05b2 0x176c2254151811a 0x5461248150835f) (w 0x6140a880e70b11 0x149c3f881af081e 0x5fc2c285790f82 0x2b4090843306f6)))) (q (q (q (w 0x8445084370622 0x2b61a084770426 0xfd430e85dd0065 0x72402240e78c42) (w 0x39c20784ff09d6 0x184431084b30c3e 0x10dc056861b0c12 0xd0423b80211142)) (q (w 0xf5404f40ad8006 0xd040568a93016e 0x27401088a1086e 0x13407580050096) (w 0x50423b806b00f2 0x100436e40058086 0x56c0fb873f0c16 0x84187834b0242))) (q (q (w 0x10e1a2844b0f82 0x10a025c1331121 0x10e00281cf05d6 0xbac02184fd0e89) (w 0x69a021c005039e 0x46c477404d827e 0x1cf436b86a90bfa 0x3fc47f860a80d7)) (q (w 0xd7a03cc11b0a66 0x1e43008595061e 0x10c42a1844b0f82 0xae436e4079868a) (w 0x136403c86db0d9e 0x1c7c0c9871080f3 0x219c173409d895a 0x17b204fc457014e))))) (q (q (q (q (w 0x7c49840ad88fa 0xadc1868035018a 0x11f42f7840308b2 0x1a4205bc00305ae) (w 0x29f44c04027804e 0x23641db805e81cf 0x15b42c2878f0176 0x594074405f8af2)) (q (w 0x16c424684c281d3 0x8dc11f843701d2 0x15b423b83c50726 0x3ae2bd88030af2) (w 0x3fe21b806f0985 0x16c42dd8237079a 0x15ec401847700be 0x17e1a0826b01d6))) (q (q (w 0x20c402f80e701d1 0x10b42c2854304d6 0x20c41b184770af2 0x170a02fc34104d6) (w 0xc4417340e787ba 0x261c0aa81b281d3 0x105c01940eb840e 0x5063b684608237)) (q (w 0xc1a0a8c76f06c9 0x93a0adc49903ae 0x5fe35486d7021a 0xa220c2c00309a5) (w 0xc2a641938006 0x6be0018546834f 0x13220dbc0030989 0xc14241bd8006)))) (q (q (q (w 0x72600183c68387 0x43a0eac00309a1 0xc022410f8006 0x13e001804e808b) (w 0x8520ebc0030629 0x34c2c040038006 0x10bc03f841081a7 0x24e242809280ff)) (q (w 0x6a0f6c2130035 0x40c049420f8a6a 0x20b404b84408127 0x8461f9863a8207) (w 0x7aa10ac10d0db9 0x85e0da84a9080a 0x1044225841b0091 0x1260fc808d048e))) (q (q (w 0x10b42bc810901d1 0x7dc4d18364843f 0x15400b81c88483 0xb9a00bc0350156) (w 0x76c29280558f82 0x1520e4c0870212 0x106c21340558212 0x14740d880c9067e)) (q (w 0x139c28c81b70326 0xbb403b84e309ca 0x2a4152801900ae 0x660e381090156) (w 0x77400c84ef04ed 0x1724292836d06de 0x42404381c900aa 0x32c0134019863a)))))) (q (q (q (q (q (w 0x1974084841f0cba 0x66c0c54027863a 0xfd4167865c80af 0x21fc02b813f0522) (w 0xcc08480a70fee 0x1de301865c80af 0x21e358810d0c95 0x1282053c2150cc5)) (q (w 0x9940ee40a98792 0x2ae21a83710f8e 0x15820c9c34109e9 0x2cc0b4419b8aaa) (w 0x6c61ad80050956 0x1ad44f480cb08a5 0x6ec3eb81a50362 0x161c140855502be))) (q (q (w 0x12aa0d8c0330026 0x66c0d88349000a 0x17a454a41b18026 0x1efc0b080cb0682) (w 0x1ad425682cf0fae 0x28ec4e487dd02d6 0x4c2c3819b0692 0x6120cdc1b10066)) (q (w 0x11404a80910192 0x11d420180f9067e 0x6ee2258805093e 0x6ec07e8a5f001d) (w 0xc643df83270c2a 0x161c2c185770fae 0x66c0d880330026 0x80c1ae857e801f)))) (q (q (q (w 0x25ea079c0f501e6 0xb4c0cb818b02aa 0x1c0418486fd081a 0x3cc27e8475082a) (w 0x112c19385690c2a 0x3c3eb83190f7e 0xa2c2c381b10336 0x3e0198013051a)) (q (w 0x3ce19d84a70b8d 0x95c0ab814f148d 0xd0c31485c701e6 0xcec25e40f58caa) (w 0x15cc103814282ab 0x7341344143838a 0x1ba20cdc44703f6 0x1d8450041b181d6))) (q (q (w 0x297a0e2c033126a 0x73601981c781fa 0x7ee31281090cc1 0x32c0d483410981) (w 0x94c12c860f0c4e 0x4d40274215846e 0x1e00a8006809f 0xdd4041849106f9)) (q (w 0xc3c21685a30b7e 0x17ec091861e8107 0x296432d810b0212 0x53c0ac83988217) (w 0x53e0598344826b 0x1e920acc0cb083d 0x7c0c2414f829e 0x9263e080e8848f))))) (q (q (q (q (w 0x10dc293894f0471 0x946197855d0b0a 0x17aa12ec08d080d 0x10dc2a184a5046e) (w 0x99617387670b0a 0x1262137c0c508b1 0x77a00ec01d003e 0x6a430741df8352)) (q (w 0x186430b80ad02e6 0x1e6c30341738632 0x185c46e85b50f1e 0xcc3c688c684e3) (w 0x103405d88c307e6 0x232c30380e1123e 0xc6416b817304e2 0x185c4ee83090c32))) (q (q (w 0x29bc0b041738c1a 0x9c413bc0fd017a 0x2342138c61913ba 0x38412b891f017e) (w 0x2cc05e81730c0e 0x6c430682711196 0xb5c18c830913ba 0xb8a0b9c6170c32)) (q (w 0x23742da878f0f36 0xadc01a824684e3 0x6ee0dd826f08b2 0xfcc019816b118d) (w 0x38420688c30376 0x232c12b81bf0c0e 0xd74302804504e2 0xb5c0b98343067e)))) (q (q (q (w 0x182430d86190632 0x27740d8860d0c2e 0x277421b83470612 0xc244ee88a110d6) (w 0xefc05e84fc82e7 0x22820d8c1730c32 0x6941188237022e 0x38406581671196)) (q (w 0x17440d8860d0c0e 0xc242bf842d0176 0xd0424380d913ba 0x186430b82d702e6) (w 0x15c4040851e822f 0x32c531823f14a6 0x6c407588ca8363 0xc241df80bd0c22))) (q (q (w 0xd0424380d913ba 0x186430b82d702e6 0x26ec4ee41b18c0e 0x8dc0f888568377) (w 0xb3c1d8804113e6 0x18fc205404193ba 0xa5421b86110082 0x6ec13382fb05fe)) (q (w 0x36448f80bf0c0a 0x38452988cb090e 0x185c16b81730682 0x1060d886070c32) (w 0x94c2478a0b0e91 0x2fc3028041097e 0x2774529891f1196 0xd0424380d90c2a))))))) (q (q (q (q (q (q (w 0x186430b82d702e6 0x45c0d880e10c0e 0x277400289dd04ee 0x84075801a8083) (w 0x1044ee83090622 0x782075c1c10083 0x7a4326813100e2 0xc6422585690082)) (q (w 0x12403d40718112 0x112c2b481e901c2 0x80c38e407b8632 0x174c0468049022f) (w 0x6c07587f7077e 0xc6422585690082 0x7fc0aa87108093 0x1c0c3668051081e))) (q (q (w 0xd408741738e1e 0x1c741e781ff1176 0x80c1b586710caa 0x16b408280710082) (w 0x15a421685390892 0x5cc22584ed100a 0x1c60208319077e 0x104038807b0041)) (q (w 0x2cc0c185d280e3 0x1c408887f7077e 0x103a024c0410092 0x23e4280407182aa) (w 0x1b8412b8047026e 0xe92023c01b041e 0x1ee38889fb0682 0x5426580470c69)))) (q (q (q (w 0x556381801b0ca6 0x140415481910065 0xe9411b84370e8e 0x11c31a83430d16) (w 0x1ec0aa80150102 0x1004385801b0e06 0x12b41df86cd03fe 0x10dc1c340478e1e)) (q (w 0x19043de8923034a 0x188c05d833b06b2 0x22ec2d684f50a46 0x15ac2b180890f1e) (w 0xefc38e81e90cc2 0x1ee0208049008e 0xb5c27a833b0ab5 0x1e3c277810e82ab))) (q (q (w 0x107c2c280c70a86 0xaa4036418381d2 0x19540c186b880db 0x5540c1c6710e26) (w 0x47c358419183fe 0xefc0c8811f8c9a 0x51611f81448323 0x7fc07886b90e3e)) (q (w 0x64408f81b18082 0x143a0c8c3bf0082 0xe6a07ac3e301ea 0xc07a82a9035a) (w 0x193432284ad06fe 0x28f2001c655077e 0xe00183730f72 0x197400181450cc5))))) (q (q (q (q (w 0x28dc32683d103fe 0x64404483bf095a 0x104024804700f6 0x3d609a850e8007) (w 0x1ee44b2406d80da 0x55438c806d06e6 0x12b402081ff0802 0xdcc051858880db)) (q (w 0x1b41358a2f0066 0x1040248047077e 0x22ea036c00300f6 0x1e3c27783cf002e) (w 0x1c7c23d851b0b96 0x7fc07886710caa 0x64c36e40a38082 0xefc03680a30d9e))) (q (q (w 0x1ec0208049008e 0x20d2036c0030426 0x84c0d6803303de 0xdcc3dc4145802a) (w 0xe9207ac0f50323 0x51407a88650b8e 0x19341e8865d03fe 0x12b403680810112)) (q (w 0x1040248047077e 0x722001c00300f6 0x1ef405981a50a0e 0x23dc3a880bb0d8a) (w 0x13d43c7864106b2 0x1984046856b09be 0x10438e86ad03d2 0x2592023c0030042)))) (q (q (q (w 0x1c6407a82a9092a 0x100401081550d46 0x84c051406d895a 0x104281806d0362) (w 0x1a62036c0e10042 0x13d406583410b9e 0x141c32486a3030e 0x1ee070802103f2)) (q (w 0xde405286690031 0x61c2fc832b0196 0x28e16b84f50a46 0x1ae451082490a49) (w 0x80a051c0a30d46 0x192432a864b0396 0x148c00c40a38146 0x1b3c335869b0da2))) (q (q (w 0x1c9c00c40a58c9a 0x12c435780f58cf6 0x5c4d241878a46 0x1e3c277835311ee) (w 0x11ec21c85cb074a 0x61c33886a30e3e 0x19544328052802f 0x29405980170c92)) (q (w 0x1b403d80a30426 0x124256804101c2 0xe02380030042 0x5e27082490a81) (w 0xe02480570005 0x5ca023c2570435 0x1261df80410056 0x1c2029c1ff021d)))))) (q (q (q (q (q (w 0x1984326813103fe 0x14c367406d8082 0xd433887130e3a 0xc9c27688050a72) (w 0x112c216840308b2 0x104015806d0112 0x482024c049077e 0x5643624053828e)) (q (w 0x1ee330871d0112 0x16ec11b80ff096d 0x11c10d874506b2 0x132c320807b002a) (w 0x1bf438786610112 0x47a03dc4ad0e3a 0x6c1df864d0112 0x197404480268147))) (q (q (w 0x100400d8165004f 0x29625681ff0082 0x100405281650e31 0x29625681ff0082) (w 0x8dc2c2854309d1 0x3a616582bd01d2 0x28f44a9808902b1 0x100400d802701d2)) (q (w 0x259207fc4ad03fe 0x29407f871901d2 0x7fc02084010036 0xe0454540a5895a) (w 0x1af436381070242 0x3fc0ac85f481ff 0x28da07fc1ff0036 0x47e00d80890bea)))) (q (q (q (w 0x6c013816501fd 0x47c25681ff0802 0x12403d80a3014a 0x47c0c180410006) (w 0x6c05181ff014a 0xc020804900f6 0x10dc16a84c2804f 0x2fc1d284270147)) (q (w 0xd0434540a58686 0x11c10d8711046e 0x194c0ff80a50c6a 0xa0c1df86cd0e06) (w 0x28c25a40a580b2 0xacc2b585cb0dda 0x1012051c1ff036a 0xd0c0a2868b046e))) (q (q (w 0x54023862901d2 0x18a205fc0a30842 0x1a2c28d82370436 0x195405f85c70cc6) (w 0x16414181ff0146 0x28e2568015014a 0xcc069816b145d 0x9c051806704d6)) (q (w 0xc024807b077e 0x37c03040278082 0x1e3c45d80fb0432 0x49c1d285cb05ca) (w 0xb54282843706ca 0x12604481ff01ba 0xcb4345848b0ab9 0x124c2e1406183fe))))) (q (q (q (q (w 0x7fc030840f085e 0x1d5c2f3842a80c3 0x1ee044875109f2 0x28e1c0875706dd) (w 0x11d2013c5cd004d 0x1c438f40a58b6e 0x1844f583270092 0x80422c40498082)) (q (w 0x140c130807100da 0x384020802100c2 0x30c027406d804e 0x23dc4d284af018e) (w 0x1ae426d839f0eca 0x5c19387190ce2 0x1b4315885d0fa2 0x294001804905b6))) (q (q (w 0x10401380210a06 0x1c741938660802f 0x13e01380210093 0x14fa036c04108e9) (w 0x76a052c08d04aa 0x172c2df852704b6 0x6841cf8a22817f 0xb6c05f836f073a)) (q (w 0xfb419386b9014a 0x7e4046862b0082 0x2fe12a8494814b 0x1b44ff80a510b9) (w 0x840018017009e 0x1e940364017804e 0xaec3974017802e 0x1fbc3f481330712)))) (q (q (q (w 0x12c297404f8196 0x15406585410fd2 0x1b1404680330cc2 0x84020871d0d5a) (w 0x62036c0270a06 0x744325801981b6 0x29634c86690d76 0x30e32e818102fd)) (q (w 0x30c07481590cc5 0x98401080a500a6 0x1b420080e10306 0x9c28180410042) (w 0x28f2069c017095a 0x56406dc033104a 0x100413080a50186 0x140c020802100da))) (q (q (w 0x3840698017095a 0x1040708183004e 0x1b601385030042 0x9442bc82d50669) (w 0x271c2ab40c3865e 0x39412c8601094e 0x15e4197833b06b2 0x13c3a5864103e2)) (q (w 0x1c741da87510996 0x1b6c362808d0cc2 0x1922027c0210d5a 0x7e4351869902b2) (w 0x19b405186a481a7 0x1d44065807b09f2 0x34c35186990c92 0xe041c484ae80f7)))))))) (q (q (q (q (q (q (q (w 0x27ac32c825d0147 0x1ec06980a502b2 0x28c38a40dd8042 0x37432a845b017e) (w 0x10407080d300f6 0xc020804f0042 0x13e0368017004e 0x1c7436281590cc1)) (q (w 0x56406d882c80db 0xca03dc0d3014a 0xfc44b280a3904a 0x104070806d00f6) (w 0x5e0278017004e 0x13e35183270c91 0x27a036c63f002d 0x1ee2a087c10242))) (q (q (w 0x69449487e103b5 0x30c04e80010676 0x1240278061082a 0x84001804101c2) (w 0x603680270a06 0x1494297804b03b9 0x198401980550a82 0x38428180410d5a)) (q (w 0xa415682228093 0x95c125808f0296 0xe740c783ee8053 0x1abc03d81070a5e) (w 0xcc31686a50052 0x1a9c22084cb07ee 0x10434f86a30c92 0x28407080030a06)))) (q (q (q (w 0x5c03680010092 0x3d4331404b804e 0xd041a18265009f 0x84061833b0426) (w 0x18619d826480ab 0xcc03081010c85 0x1b9432a83f112ca 0x12402580c300aa)) (q (w 0x84001804101c2 0x1b40138503002e 0x2cc09840018002 0x8b401940498c9a) (w 0x12419386cf0097 0x400b80270042 0x1862e7869a80ab 0x5c00083270091))) (q (q (w 0x4c2024c0270042 0x1b3c0a780b3043e 0x9c01080550092 0x1932024c001002e) (w 0x19ac36880670032 0x8d4019401983f2 0x15634d844100c2 0xfcc01980630e89)) (q (w 0x18636d87370166 0xd0c00c80b3009d 0x1840fc80c30682 0x1040368055011a) (w 0x84c01380210006 0x660248001002e 0x12c1f8889712c9 0x12400c86cf0166))))) (q (q (q (q (w 0x1fa000c0170002 0x200bc44b0876 0xfb43fb401983f6 0x10400c81f9002e) (w 0x842e9808d0006 0x40848057004e 0xe0a7853a8003 0x183c12b8015026d)) (q (w 0x1e3c07b87510176 0x55410185030ad6 0x181430b86250c2a 0x6600080410996) (w 0x542013c015008d 0x69417881db086e 0x107c05d87bd0466 0x95c013860d0a0e))) (q (q (w 0x185400c81590c1e 0x132c30286110c4a 0x6600080410c32 0x8dc0f882170a05) (w 0x183c0db817d0236 0xc1406480c5003e 0x200c07b80fb0ea2 0x15ec2a1878f0fe2)) (q (w 0x48427a85850af2 0x6431380d90682 0x185c304861b0082 0x6600086190c22) (w 0x2c2013c3850065 0x11e07081f1072e 0x161411b854304d1 0x18841658409057a)))) (q (q (q (w 0x189402080470802 0x38401580010c22 0x70c2ce805a8093 0xd0402882d70872) (w 0x4842bc85ab0fe2 0x14c2dd860e8097 0x124313804b008e 0x6404080e10056)) (q (w 0x185c30480411062 0x181c30883b50c4a 0xc0a00cc0010c32 0x1d5c3e387eb0482) (w 0x181c0708158808f 0x183c1df80410c32 0x400c80498166 0x21fc12c8316809f))) (q (q (w 0x6402780fd10c2 0x8541aa404f8002 0xed431286090096 0x181402780d90c4e) (w 0x185c303804109be 0x641df860d0c32 0x18fc30740558002 0x4842c2878f0ea2)) (q (w 0x38c2bd824280af 0xc5c11b82530c1e 0x21fc43981f1002e 0x181402a805701fa) (w 0x36430380e109be 0x183402786270c32 0x18940208019077e 0x187200cc0010c2e)))))) (q (q (q (q (q (w 0xfdc0198621104a 0x10441880ef07e6 0xc64308861f0c4a 0x6da027c0010032) (w 0x1da4266845302c6 0x39c04880950476 0xfa430780cb0ea2 0x7f440283430c0a)) (q (w 0x103c0f881f70a06 0x186c02080710f8a 0x185c31286150c12 0x1844418804f0c3e) (w 0x181c00c8a730c32 0xa430740558002 0x18140f380a102b2 0x13c30a80410996))) (q (q (w 0x181c30c86111062 0x18741f986210066 0x6430f805507ee 0x79c07040298002) (w 0xcc310861d0052 0x187c02a83f307ee 0x28e2014c0010032 0x1834283852f07be)) (q (w 0x150c293861d00be 0x484028858507ee 0x185c02086190c0e 0x13c30880190c3e) (w 0x2f400080290c4e 0x17bc30c40298002 0x407086170082 0x2052027c029077e)))) (q (q (q (w 0x125430281f1042a 0x188430e861909be 0x1041f983f70066 0x183430f86250c2e) (w 0x38430380190552 0x13c01483bf0002 0x249c194840e809f 0x120422584590ad2)) (q (w 0x6430f86170082 0xefc51880010c1a 0x2cc23940558052 0x15430c405780ea) (w 0x15600086070002 0x12600080490051 0x188402482350c4d 0x187c02a83f30066))) (q (q (w 0x12601480010032 0x7c413a819f10fd 0x185c3128041002e 0x6402b804f0c1a) (w 0x28c402480fd0002 0x21fa00bc029077e 0x5c1f98621059e 0x12400080190c3e)) (q (w 0x12000c0010c0e 0x1b1a00bc00101d6 0x294a00cc6b90326 0x9a014c2d70682) (w 0x2013c001040e 0x9e0138049800a 0x7d445d80c9021d 0x1aec2a1878f09de))))) (q (q (q (q (w 0x15ac34c86b10cd2 0x13e044820305fa 0x13b44028539021d 0x23a429287e1018e) (w 0x1ae40fa81a91442 0x19c438986cf0d46 0x5c2027c089009e 0x13c00240559126)) (q (w 0x4020801b004e 0x13e0a18000804f 0x81c02bc13b0365 0x17e01380330002) (w 0x2030c2a913a1 0x2592031c03309e2 0x9c00b899901e2 0xdcc02f8a310042))) (q (q (w 0x13e2013c03300c6 0x9c002405f9492 0x5ec0ed40278002 0x149c134826d1442) (w 0x148c2b583410a86 0x3840fa892509ea 0x195416b804f0c92 0x194c32b86450c9a)) (q (w 0x2a32027c0270082 0x16e40cd80ad034a 0xcfc02d8299034e 0x3842b48539067a) (w 0x112c216840f0102 0x115c02085ef00a2 0x194c32c86570002 0x192c11f817c80a3)))) (q (q (q (w 0x150c4018999036e 0x15ec042808b007a 0x13d429484270b0a 0xb4433185c70242) (w 0x28f41fa80330cba 0x193432c82d700a2 0x13ec32986570c8a 0x10402783730caa)) (q (w 0x400280270002 0xd9c4bb40278fee 0x10dc227841d064a 0x28fc10683ad08da) (w 0xb5c10185630b5a 0x12b401080010082 0x35201ec3bf01c2 0x1a8c35c8033032a))) (q (q (w 0xcc4059803d0caa 0x12fc1df80e10002 0x1401380170002 0x3b4000403d8002) (w 0x8c1fa85e4809f 0x3543514023895a 0x57c011812905fa 0x6545058189046e)) (q (w 0x4020899912ea 0xefc07083730042 0x9c027874905d6 0x5e024803d002e) (w 0x5c013812f0001 0x32c4cc860e802f 0x2f423a4023884e 0x9e00b80410632))))))) (q (q (q (q (q (q (w 0x15241a081d30c4d 0xfdc019861f0046 0x181c30a8001004e 0x185c30c82d70632) (w 0x18c30e83730082 0x11d2011c017017a 0xc64011862107ea 0x18c30e80bd0082)) (q (w 0x8e0008005002e 0xd0430780b30c4d 0x186430b84f505fa 0x104303812f01c2) (w 0x8c1df80170002 0x4a000c001000a 0x7c428480179096 0x540a4800102e2))) (q (q (w 0x8400d86e10d9a 0x14240a68016802b 0x5c43a881f1132a 0xcc0a4883704d6) (w 0x290444d40178002 0xcc0a480170102 0x6f40968a48802f 0x4e40e785530552)) (q (w 0xd44ca829f003e 0x23dc3cd82b704de 0x5c3ff8097134a 0x10d4218837f0066) (w 0x1ff416b844b100a 0xc6421880150766 0x291a00ac1c10066 0x5e10481490366)))) (q (q (q (w 0x122441182c901f1 0x7e2258571100a 0x2011c2af0665 0x70400a80278886) (w 0x2884131803a802b 0x249c135869a806b 0xcdc088830f021a 0x296c16b844b0ad2)) (q (w 0x9aa01dc0150222 0x110c493403d821a 0x15a401d803d0baa 0x296c16b80010896) (w 0x5e201dc0150222 0x1d6c3ba88e1073a 0xcdc28685d50706 0x21c52d89350222))) (q (q (w 0x4019864d0a16 0x8240a48a46807b 0x8c02240418002 0x7cc223402386ba) (w 0xd7c09983410bc2 0x8c08c82870736 0x162c2dc8553053a 0x2640ea81bd030a)) (q (w 0x334067836702ce 0xdc3ba88dd0352 0xf422b80410baa 0x1914326850b010e) (w 0x41452d82d70076 0x15a42b885ad0a4e 0x112421885790b7e 0x4019842d0896))))) (q (q (q (q (w 0xc6400a811106fe 0x418d8a24802b 0x41028a46806f 0xcc0a4859b0077) (w 0x1b1a01ec03302de 0x1a64025809702aa 0x1b14358866902ea 0x8425686b9132a)) (q (w 0xf401983b5039e 0x55400c403d802a 0x1ac40ba8699012e 0x8435c89950d8a) (w 0x1fac02381168033 0x1cda020c7eb06d6 0x1164c5830f07e6 0xaa4023c13f0735))) (q (q (w 0x156201ec033007a 0x5bc0a488371482 0x84c000803300fa 0xfe4270871e8093) (w 0x10438e86cf0a7a 0x1060f6809705fa 0x1e6a027c1990a29 0xecc04b81a900be)) (q (w 0xfa028c1ed0ffe 0x1440d482d706ce 0x1460f687ff0766 0x4d425083c90f99) (w 0xd9c2d7841d086e 0x17e2be853280b7 0x4fc02f805b0735 0x70c025833b0d5e)))) (q (q (q (w 0x1ab433386a905ae 0xed40f6837f0d46 0x1b3c2f8871880bf 0x17c04b82fd0e3a) (w 0x12b401983b500a2 0x5401e804903da 0xbf41f840518146 0x28c02880450206)) (q (w 0x5401e81ed0092 0x5e00b8000807b 0x1a6416b80970569 0x9c0e786b10d72) (w 0xcc01e80170042 0x1460d180008093 0xfc27c83671491 0x6a404b82d70f36))) (q (q (w 0x5c2eb805080bf 0x19e3e0853280c7 0x7cc4c080390a25 0x14c42d98a21006a) (w 0x1c6403385410a4a 0x17c36786710e26 0x9c03180970352 0x8422b84ad06fe)) (q (w 0x12402783b5002e 0x1840198015007a 0x161a00bc033007a 0xef412b83c11052) (w 0x1972013c64b0f3e 0x84c0bb8401009e 0x171c1a18629004e 0xdfc01983b50386)))))) (q (q (q (q (q (w 0x19343228015095a 0x5c329830f0caa 0x9c412882c804f 0x5c00a80330cc2) (w 0x70c54085c6804f 0x1e7c02883090642 0x1914328837f0002 0xd61da86550ca6)) (q (w 0x4104843f0ab1 0xf602880268073 0x8dc02d852d0441 0xf9c0af80f30796) (w 0x70c19d85c71502 0x6a401e83090642 0xed401a80390c92 0x12b41bf80010066))) (q (q (w 0xb5c3228651002a 0x9c00b86530caa 0xaa44b7882c806b 0x5400b8027006a) (w 0x57c2968226802f 0xfc1b383d31492 0xb5c06580970352 0x21c2868a5b0baa)) (q (w 0x401983b50c7e 0x24d40888015095a 0xb3c03b4027802e 0x9c52c83f3006b) (w 0x9e00b8935002a 0x4cc2df89b90eb5 0xe63ba81d90b56 0x16fc4cf83a30eb5)))) (q (q (q (w 0x1ebc29287e10ad2 0xe6c2c581330aa2 0x197401c8367053a 0x15d42ea81a9059e) (w 0xdfc19b850d061e 0xed4326850b010e 0xb5c49a80010066 0x5c08880270caa)) (q (w 0x20b201cc03309e2 0x24d40138039059e 0x8200ac015002e 0x4ec01d4017806e) (w 0xde04b81de804f 0x192a01cc0150321 0x25c01440198032 0x1ffc187860b0cc2))) (q (q (w 0x1044c984268053 0x198a01dc3190196 0xec32286610096 0xc641da82d70052) (w 0xecc02086a28053 0x5c00c80290caa 0xcc00a8373149e 0xf4a014c03903ca)) (q (w 0x2e0058011001e 0x293c00583fd0051 0xcc00a83730a92 0xdcc01989990002) (w 0x2664013400f802a 0xfd404b83508053 0xc3c4c586610e5e 0x100432e40398ffe))))) (q (q (q (q (w 0xee32686610706 0x199c35483f5003d 0x168404b8091012a 0xe401d80cb05fa) (w 0x1a8c0fb8400803f 0x1b3c1d9871d0e32 0xc641da8019003e 0x3c0148a4f002e)) (q (w 0x66019801506e6 0x3240db81d70849 0x1164137829f0536 0x15e42b483070382) (w 0x1a64216844b012e 0x25d435e86bb0cd2 0xb5c18c864b0d82 0xee0958000803f))) (q (q (w 0x25c17e403d8066 0x171c1fa849e807f 0xf9c01f86590cba 0xc242eb83210796) (w 0x2c18c801f007a 0x3c0148a4f002e 0x4019801506e6 0xc24060400b8032)) (q (w 0xfd408e81c103e2 0x1ae438c86a30d1a 0x2c36786550e2a 0x3c01483190032) (w 0x2664019801506e6 0x2e00a83730066 0x5a007c0270065 0x29342de4017949a)))) (q (q (q (w 0x6410480568033 0x4512809b061e 0x7045268a3a8033 0x1c512809b0032) (w 0x3c0008033002e 0x1cda003c00b002a 0x1a9a007c72f07ee 0x28f42d0809707ee)) (q (w 0x1c542d080b6802f 0x6ba00cc6590ce6 0x9bc0db823d055e 0xb5c3d4815f003a) (w 0x1cdc33c8097134a 0x843ff83b30b4e 0x4142258571100a 0x7618c84490b5a))) (q (q (w 0xc2400080330946 0x7c2518660803f 0xc24187830b061a 0x640e080210002) (w 0x2c00a80070042 0xc3c251800e803f 0x7c00580010612 0xad40038021002a)) (q (w 0x259451e801705ae 0x1c010801f145e 0x72007c00b002a 0x7618480330076) (w 0x198416b88fd0935 0xc3400e86551076 0xc64184830f0616 0x3c17580210032))))))))) (q (q (q (q (q (q (w 0x11d400a80070016 0xc6400a800f05d6 0xa401940078016 0xcda005c01506e6) (w 0x4184830f131a 0x12e401a400f8222 0x10640f5833703e2 0x10dc00785ef0102)) (q (w 0xba41b4849b034a 0x296c3c8893505ae 0x11242d6800b14b2 0x1c08880150002) (w 0xfdc014810a8017 0x541b980330f22 0x2e18c800b000e 0xc3c25c89270705))) (q (q (w 0x2372007c5d3066e 0x2664043401991fa 0x1dc007824d0032 0x89452d82d7059e) (w 0x40198791126a 0x2c2e9811106e6 0x16b42258569000e 0x3e18c80150892)) (q (w 0x5843c883f50069 0x3e0038015001e 0x249c3d481850045 0x56c043829b005e) (w 0xba43ba812d0356 0xda452d810505ae 0x4440198791126a 0x3c52c800b0ba6)))) (q (q (q (w 0x112c2b88569000e 0xc6400a84490b5a 0x2c1fb87908017 0x1c00a800f14b2) (w 0x1abc3cd86c6800f 0xb0c003400b8e3e 0x82c40a400f8066 0x6741c884bb04be)) (q (w 0x560008033000e 0x5c4b2815f0279 0x8dc2f185a712a6 0x541f0820b102a) (w 0x3c1df80210632 0x401980070722 0x5e0918000802b 0xe4400b87d90029))) (q (q (w 0x560008033000e 0x8422c82730d19 0x57418c8007077e 0x1aa41fa86a4802f) (w 0x89c44080368033 0x13dc27c852b0f8e 0x25d400c88f70352 0xefc010815d002e)) (q (w 0x54019800f000e 0xcc00383910632 0x73400040158002 0x6744cc8920802f) (w 0xcc00380b306e6 0x2664175849e803b 0x5400e803306e6 0x1c18c800f002e))))) (q (q (q (q (w 0x3c4048642801f 0x1c00b80150166 0x68c330400f8002 0xb5c24b8309061e) (w 0x19541c8864b0c52 0x3c00383bf0042 0x198200ac0010066 0x195432586290bbe)) (q (w 0x1c1df802107c2 0xfd42a5401d801e 0x197416b89b30686 0x195432586290cb2) (w 0x1c1df8021003a 0xe4400a8319001e 0x560008033000e 0x401981c7000d))) (q (q (w 0x12a00ac015003b 0x78c187857b0776 0x171c16b866110ca 0xe4431481130cc6) (w 0xefc01086450caa 0x84c0008033001e 0xc6400380150166 0x24c3164007803a)) (q (w 0x116404b868d0d32 0x1b12007c15d0036 0x18f200ac69903a2 0x204512401d8422) (w 0x19041fa8414803f 0xca011c6390c7a 0x25d40774027843a 0xd42014c6c5132a)))) (q (q (q (w 0xa40008033003e 0x7e015803305ba 0x6c00f84150e39 0x4a00fc0270056) (w 0x4ec04d818d02da 0xbac0008a250b82 0xcc16e801f1056 0x7e0038005004e)) (q (w 0x152013c04d0065 0x8fc07140298a4e 0x16142bd878f0016 0x1e6a005c01b000e) (w 0x1a6c36d83410282 0x38c27b402b8dba 0x1ffc305879d047e 0x93c357402f800e))) (q (q (w 0x6c005802f0242 0x2e00d802b0196 0xae00380d10881 0xbe0038255008d) (w 0x1614493832908c1 0x25c12780290ad6 0x1ac43628175132a 0xd600d80330d32)) (q (w 0xb1402e836110ed 0x1c2af81990976 0x1ab400c80ee806f 0xfd42f8872e8033) (w 0x6404b83510b12 0x2c01b803902fe 0x1214013801b0066 0x2e00f80350196)))))) (q (q (q (q (q (w 0x7dc01485850811 0x1a8c346871d0766 0x6c019800b0d9e 0x2e0038005003e) (w 0xee200fc5c51269 0x2c49a8033032e 0x16241cf8082806b 0x1e4419b810d00ee)) (q (w 0xd5c054805c8077 0x1c08a822f06c2 0x24d401981970312 0x16fc22886d6807b) (w 0x17421680ab086e 0x4cc01e853705d6 0x65c0c4818b02be 0x1e44167803b014e))) (q (q (w 0x7c2e98097006a 0x1c00d8033066e 0x296c0658935140e 0x1c002800b010e) (w 0xd621080ee8017 0x198400d830f05ba 0x198a01dc0070fa2 0xec1c18053006e)) (q (w 0x19340038033006a 0xc3c3e8864b0caa 0xd6005801b0cc2 0x27ac0cb82c500b9) (w 0x12e42178791086e 0xe0c167865d0842 0xc3c01a8935003e 0x1c00d80330cc2)))) (q (q (q (w 0x1c002800b0fa2 0x11426f83f08017 0x6c007802b003a 0xbc1308003077e) (w 0xe4400580330146 0x3e00580010066 0xe4401b820b10e1 0x2c1df80010066)) (q (w 0x8c26f8018803b 0x107a00cc4850072 0x6c00c868d0766 0x57400e8017001e) (w 0xe4400583bf002a 0x3e00580010066 0x28f425d80310cc5 0x1374401819d104a))) (q (q (w 0x103c2c2857b0842 0x26cc1878343065e 0x192c1c886610c52 0xcc00783ed0caa) (w 0x5c003801b0002 0x2e00380050016 0x1c02c84290a6d 0x560e78536801f)) (q (w 0x1c51d81690025 0x6e41798876802f 0x6644cb80170022 0x660038999149a) (w 0x1a405c83230489 0x494057806f0456 0x265c3b0802d02ae 0x401980070026))))) (q (q (q (w 0x6c00685e28037 0x266400c82eb02d2 0x3c0108a4d002a 0x2c0198007022a) (w 0x360038005004e 0x168c1b1858d06ed 0x66216806b0af2 0x7dc2ec80290b95)) (q (w 0xc3ed8097061e 0x94394875d087a 0x8417c84370032 0x1c62001c2eb031e) (w 0x8a4001804300f2 0x63c0cc85a705d6 0x71400b89970ec2 0x544cc800505be))) (q (q (w 0x2c013800f149a 0x1272001c033000e 0x2400881b90496 0x1c00280150006) (w 0xcc0058027001a 0x2640480008007 0x54c11c82f70169 0x204406b807300ca)) (q (w 0xa8424e85370a8a 0x65425589970026 0x9c52680050416 0xc00480b3000e) (w 0x80330016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u84 Z1425 84),Z2866,Z3916⟩,⟨Z512,(R u98 (R u65 Z1694 65) 98),(R u63 Z3138 63),(R Z4019 u23 23)⟩,⟨Z780,(R (R Z2191 u47 47) u59 59),Z3489,Z4102⟩,⟨Z1156,Z2600,Z3762,Z1156⟩⟩,⟨⟨(R u1 Z102 1),(R Z1469 u31 31),(R Z2935 u59 59),Z3936⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 Z1802 34),(R (R Z3224 u125 125) u128 128),(R Z4039 u107 107)⟩,⟨Z817,Z2269,Z3574,Z4143⟩,⟨(R u84 Z1226 84),Z2653,Z3823,(R u84 Z1226 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1507,Z2978,Z3959⟩,⟨Z628,(R u104 (R u98 Z1944 98) 104),(R u63 Z3273 63),Z4061⟩,⟨(R u84 Z951 84),(R u48 Z2332 48),Z3618,Z4165⟩,⟨(R (R Z1286 u81 81) u90 90),Z2716,Z3859,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z424 1),Z1606,(R Z3093 u59 59),(R Z3979 u79 79)⟩,⟨Z710,Z2089,Z3385,(R Z4082 u107 107)⟩,⟨Z1032,(R u48 (R Z2458 u47 47) 48),Z3716,Z1032⟩,⟨Z1370,Z2778,Z3884,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1430,(R Z2884 u40 40),Z3920⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),Z3183,(R (R Z4024 u23 23) u109 109)⟩,⟨(R u48 Z784 48),Z2223,Z3496,(R Z4119 u107 107)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2613,Z3767,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R (R Z139 u71 71) u99 99),Z1478,Z2948,(R Z3940 u79 79)⟩,⟨Z588,(R u104 (R u98 Z1837 98) 104),(R u63 Z3232 63),Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),Z2283,Z3589,Z4153⟩,⟨Z1248,(R u84 Z2680 84),Z3831,Z1248⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1513,Z2992,(R Z3964 u79 79)⟩,⟨Z633,(R u104 (R u103 Z2041 103) 104),Z3319,Z4065⟩,⟨Z961,Z2339,Z3635,Z961⟩,⟨(R u18 Z1303 18),Z2733,Z3863,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1629 u31 31),Z3117,Z3985⟩,⟨Z720,(R u34 Z2128 34),Z3432,Z4089⟩,⟨Z1063,Z2499,Z3722,Z1063⟩,⟨(R (R Z1389 u95 95) u123 123),Z2793,Z3896,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1440 84),(R u104 Z2901 104),Z3925⟩,⟨Z525,(R u98 Z1735 98),Z3194,(R Z4030 u23 23)⟩,⟨(R u48 Z790 48),(R u48 Z2230 48),Z3517,(R Z4123 u107 107)⟩,⟨Z1197,Z2624,Z3787,Z1197⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1496 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z3946⟩,⟨Z613,Z1872,(R u63 Z3265 63),Z4050⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2295,Z3595,Z4157⟩,⟨Z1260,(R u84 Z2691 84),Z3839,Z1260⟩⟩,⟨⟨(R u104 Z398 104),Z1525,(R (R Z3015 u90 90) u114 114),(R Z3968 u79 79)⟩,⟨Z643,(R u104 Z2053 104),Z3325,Z4071⟩,⟨(R u84 (R u82 Z998 82) 84),(R u48 Z2344 48),Z3642,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1341,(R (R (R Z2750 u101 101) u119 119) u125 125),Z3873,Z1341⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1655 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),(R Z3997 u109 109)⟩,⟨Z725,(R u98 Z2148 98),Z3445,Z4094⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2537 u81 81) u114 114),Z3739,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1394,(R (R Z2805 u86 86) u114 114),Z3903,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1457,Z2921,(R Z3930 u109 109)⟩,⟨Z532,Z1754,Z3200,Z4034⟩,⟨(R u48 Z796 48),(R u48 Z2240 48),Z3553,(R Z4129 u109 109)⟩,⟨(R u84 Z1215 84),(R (R (R Z2645 u99 99) u119 119) u123 123),Z3809,(R u84 Z1215 84)⟩⟩,⟨⟨(R u1 Z207 1),Z1501,Z2966,Z3955⟩,⟨Z617,(R u34 Z1911 34),(R u63 Z3269 63),(R Z4055 u109 109)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z2302 u47 47),Z3614,Z4161⟩,⟨Z1280,Z2704,Z3848,Z1280⟩⟩,⟨⟨(R u1 Z417 1),Z1542,Z3084,(R Z3975 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),Z2077,Z3335,Z4076⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2375,Z3661,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2757,Z3880,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z486,(R u34 (R u1 Z1663 1) 34),(R u63 Z3128 63),Z4013⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2158 98),Z3463,Z4098⟩,⟨(R u18 Z1081 18),(R u34 (R u18 Z2557 18) 34),Z3758,(R u18 Z1081 18)⟩,⟨Z1404,(R (R Z2829 u23 23) u39 39),Z3912,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1426,(R Z2880 u40 40),Z3917⟩,⟨Z513,(R u98 (R u65 Z1695 65) 98),(R u63 Z3139 63),(R Z4020 u23 23)⟩,⟨(R u48 Z781 48),(R (R Z2193 u47 47) u59 59),Z3491,(R (R Z4114 u107 107) u109 109)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2604,Z3763,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1470 u31 31),(R Z2938 u59 59),Z3937⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 Z1813 34),(R (R Z3225 u125 125) u128 128),(R Z4040 u109 109)⟩,⟨Z820,(R (R Z2270 u107 107) u112 112),Z3575,Z4145⟩,⟨Z1228,Z2664,Z3826,Z1228⟩⟩,⟨⟨(R u65 Z237 65),Z1509,Z2989,Z3960⟩,⟨Z630,(R u98 Z1948 98),(R u63 (R u48 Z3274 48) 63),Z4062⟩,⟨(R u84 Z952 84),(R u48 Z2333 48),Z3619,Z4166⟩,⟨(R u18 Z1290 18),Z2721,Z3860,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z426 1),Z1617,(R Z3094 u59 59),(R Z3980 u79 79)⟩,⟨Z713,(R (R Z2112 u107 107) u109 109),Z3412,(R Z4083 u109 109)⟩,⟨Z1043,(R u48 (R (R Z2459 u40 40) u47 47) 48),Z3718,Z1043⟩,⟨Z1375,Z2781,Z3885,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u84 Z1437 84),(R Z2885 u40 40),(R Z3922 u23 23)⟩,⟨Z521,(R u98 Z1730 98),Z3184,(R Z4026 u23 23)⟩,⟨(R u48 Z786 48),(R u48 Z2224 48),Z3498,(R Z4120 u107 107)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2615 u59 59),Z3773,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z172,Z1490,Z2958,(R Z3943 u23 23)⟩,⟨Z590,(R u98 Z1839 98),(R u63 Z3234 63),Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),Z2285,Z3591,Z4154⟩,⟨Z1251,Z2681,Z3833,Z1251⟩⟩,⟨⟨Z302,Z1514,Z2994,(R Z3965 u79 79)⟩,⟨Z634,(R u104 (R u103 Z2043 103) 104),Z3321,Z4066⟩,⟨Z962,(R u48 Z2341 48),Z3637,Z962⟩,⟨(R u18 Z1305 18),(R (R (R Z2747 u101 101) u119 119) u125 125),Z3864,(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1630 u31 31),(R (R Z3118 u123 123) u128 128),Z3987⟩,⟨Z721,(R u34 Z2131 34),Z3434,Z4091⟩,⟨Z1064,Z2511,Z3724,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2801 u86 86) u114 114),(R Z3897 u79 79),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1447,(R (R Z2907 u119 119) u128 128),Z3926⟩,⟨Z529,(R u98 Z1736 98),Z3196,(R Z4031 u23 23)⟩,⟨(R u48 Z792 48),Z2231,Z3521,(R Z4125 u109 109)⟩,⟨Z1202,(R (R (R Z2641 u99 99) u119 119) u123 123),Z3789,Z1202⟩⟩,⟨⟨Z194,(R (R Z1497 u95 95) u125 125),(R Z2963 u125 125),Z3947⟩,⟨Z614,(R Z1875 u39 39),(R u63 Z3266 63),Z4051⟩,⟨Z917,(R Z2297 u47 47),Z3596,Z4158⟩,⟨Z1273,(R u84 Z2693 84),Z3840,Z1273⟩⟩,⟨⟨(R Z400 u71 71),Z1529,(R (R Z3016 u90 90) u114 114),(R (R Z3970 u79 79) u107 107)⟩,⟨Z650,(R (R u104 Z2063 104) u112 112),Z3327,Z4073⟩,⟨(R u84 (R u82 Z999 82) 84),(R u48 Z2345 48),Z3644,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1343,(R (R (R Z2752 u101 101) u119 119) u125 125),Z3874,Z1343⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1656 u95 95) u128 128),(R u63 Z3125 63),Z4005⟩,⟨Z726,(R u98 Z2151 98),Z3449,Z4095⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2538 u81 81) u114 114),Z3741,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1395,(R u63 Z2808 63),Z3904,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1464,Z2922,Z3932⟩,⟨Z541,Z1766,Z3201,Z4035⟩,⟨(R u48 Z797 48),(R u48 Z2241 48),Z3559,(R Z4130 u109 109)⟩,⟨Z1216,(R (R (R Z2646 u99 99) u119 119) u123 123),Z3813,Z1216⟩⟩,⟨⟨(R u1 Z211 1),Z1502,Z2971,Z3956⟩,⟨Z618,(R u34 Z1922 34),(R u63 (R u48 Z3270 48) 63),Z4057⟩,⟨(R u84 Z948 84),Z2329,Z3615,Z4162⟩,⟨(R (R Z1282 u81 81) u90 90),Z2706,Z3849,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1547 u86 86) u90 90),Z3089,(R Z3976 u79 79)⟩,⟨Z671,Z2083,Z3337,Z4077⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2377 u109 109) u112 112),Z3670,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2767,Z3881,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z498,(R u34 (R u1 Z1666 1) 34),(R u63 Z3135 63),Z4015⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2160 98),Z3465,Z4099⟩,⟨(R u18 Z1087 18),(R u34 (R u18 Z2560 18) 34),Z3759,(R u18 Z1087 18)⟩,⟨Z1406,Z2859,Z3913,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 Z1428 84),Z2881,Z3918⟩,⟨Z516,(R u34 Z1719 34),(R u63 Z3140 63),(R Z4021 u23 23)⟩,⟨Z782,(R (R Z2195 u47 47) u59 59),Z3493,(R Z4116 u107 107)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2606,Z3764,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1471 u31 31),Z2946,Z3938⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1815 34),(R (R Z3226 u125 125) u128 128),Z4044⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2271 u107 107) u112 112),Z3578,Z4147⟩,⟨Z1235,Z2678,Z3829,Z1235⟩⟩,⟨⟨Z275,Z1510,Z2990,(R Z3961 u79 79)⟩,⟨Z631,(R u98 Z1950 98),Z3317,Z4063⟩,⟨(R u84 Z953 84),Z2335,Z3620,Z4167⟩,⟨(R u18 Z1293 18),Z2722,Z3861,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z437 65),Z1618,(R Z3096 u59 59),(R Z3981 u23 23)⟩,⟨Z718,(R u34 Z2122 34),Z3417,(R Z4084 u109 109)⟩,⟨(R Z1044 u23 23),(R u48 (R (R Z2460 u40 40) u47 47) 48),Z3719,(R Z1044 u23 23)⟩,⟨Z1381,Z2782,Z3886,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1438 84),(R u104 Z2897 104),Z3923⟩,⟨Z522,(R u98 Z1731 98),Z3185,(R Z4028 u23 23)⟩,⟨(R u48 Z787 48),(R u48 Z2228 48),Z3500,(R Z4121 u107 107)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2616 u59 59),Z3774,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u84 Z175 84),(R Z1494 u95 95),(R (R Z2959 u123 123) u125 125),Z3944⟩,⟨Z594,(R u98 Z1841 98),(R u63 Z3238 63),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),Z2286,Z3593,Z4155⟩,⟨Z1256,(R u84 Z2682 84),Z3835,Z1256⟩⟩,⟨⟨Z305,Z1515,Z2997,(R Z3966 u79 79)⟩,⟨Z637,(R u104 (R u103 Z2044 103) 104),Z3323,(R Z4068 u107 107)⟩,⟨Z963,(R u48 Z2342 48),Z3639,Z963⟩,⟨(R u18 Z1306 18),(R (R Z2748 u119 119) u125 125),Z3866,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1631 u31 31),(R (R Z3119 u123 123) u128 128),Z3990⟩,⟨Z722,(R u34 Z2137 34),Z3437,Z4092⟩,⟨Z1065,Z2513,Z3733,Z1065⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2802 u86 86) u114 114),(R Z3900 u23 23),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1453,Z2912,Z3927⟩,⟨Z530,(R u98 Z1739 98),Z3198,(R Z4032 u23 23)⟩,⟨(R u48 Z793 48),Z2233,Z3524,(R Z4127 u109 109)⟩,⟨(R u84 Z1213 84),(R (R Z2642 u119 119) u123 123),Z3803,(R u84 Z1213 84)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R Z3950 u107 107)⟩,⟨Z615,Z1905,(R u63 (R u48 Z3267 48) 63),Z4052⟩,⟨Z937,(R Z2299 u47 47),Z3602,Z4159⟩,⟨Z1274,Z2700,Z3841,Z1274⟩⟩,⟨⟨(R u1 Z411 1),Z1530,(R (R Z3017 u90 90) u114 114),(R (R Z3971 u79 79) u109 109)⟩,⟨Z652,Z2064,Z3328,Z4074⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2354,Z3649,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1349,Z2753,Z3875,Z1349⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3126 63),Z4007⟩,⟨Z729,(R u98 Z2154 98),Z3460,Z4096⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2539 u81 81) u114 114),Z3745,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1400,(R u63 Z2811 63),(R Z3907 u107 107),Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1466,(R Z2933 u59 59),Z3934⟩,⟨Z546,(R Z1769 u39 39),Z3220,Z4036⟩,⟨Z814,(R u48 Z2242 48),Z3560,(R Z4131 u109 109)⟩,⟨Z1217,Z2647,Z3816,Z1217⟩⟩,⟨⟨(R u1 Z212 1),Z1503,Z2972,Z3957⟩,⟨Z621,(R u104 (R u98 Z1942 98) 104),(R u63 Z3271 63),Z4059⟩,⟨(R u84 Z949 84),(R u48 Z2330 48),Z3616,Z4163⟩,⟨(R (R Z1283 u81 81) u90 90),Z2712,Z3854,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1548 u86 86) u90 90),Z3091,(R Z3977 u79 79)⟩,⟨Z677,Z2086,Z3339,Z4078⟩,⟨(R u84 Z1021 84),(R u48 Z2448 48),Z3703,(R u84 Z1021 84)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2768,Z3882,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1668 1) 34),(R u63 Z3136 63),(R Z4017 u23 23)⟩,⟨Z777,(R u98 Z2161 98),Z3467,Z4100⟩,⟨(R u18 Z1089 18),(R u34 (R u18 Z2561 18) 34),Z3760,(R u18 Z1089 18)⟩,⟨Z1407,Z2860,Z3914,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1429 84),(R Z2883 u40 40),(R Z3919 u79 79)⟩,⟨Z518,(R u34 Z1720 34),Z3177,(R (R Z4023 u23 23) u107 107)⟩,⟨Z783,(R (R Z2196 u47 47) u59 59),Z3495,(R Z4118 u107 107)⟩,⟨(R (R Z1178 u71 71) u119 119),Z2607,Z3765,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1473 u31 31),Z2947,Z3939⟩,⟨Z565,(R u104 (R u98 Z1836 98) 104),(R (R Z3227 u125 125) u128 128),Z4045⟩,⟨(R (R Z828 u79 79) u112 112),Z2282,Z3579,Z4151⟩,⟨Z1239,Z2679,Z3830,Z1239⟩⟩,⟨⟨Z288,Z1512,Z2991,(R (R Z3963 u23 23) u79 79)⟩,⟨Z632,(R u104 (R u103 Z2040 103) 104),Z3318,Z4064⟩,⟨Z960,Z2337,Z3632,Z960⟩,⟨(R u18 Z1297 18),Z2726,Z3862,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1628 u31 31),Z3113,Z3983⟩,⟨Z719,(R u34 Z2125 34),Z3418,Z4087⟩,⟨(R Z1046 u23 23),Z2488,Z3721,(R Z1046 u23 23)⟩,⟨(R Z1388 u95 95),Z2787,Z3895,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1439,Z2898,Z3924⟩,⟨Z524,(R u98 Z1732 98),Z3187,(R Z4029 u23 23)⟩,⟨Z789,(R u48 Z2229 48),Z3505,(R Z4122 u107 107)⟩,⟨Z1182,(R Z2620 u59 59),Z3784,Z1182⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1495 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z3945⟩,⟨Z612,Z1860,(R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63),Z4049⟩,⟨(R u18 (R u1 Z840 1) 18),Z2294,Z3594,Z4156⟩,⟨Z1259,Z2690,Z3837,Z1259⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1516,Z3003,(R Z3967 u79 79)⟩,⟨Z638,(R u104 (R u103 Z2047 103) 104),Z3324,(R Z4069 u109 109)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u48 Z2343 48),Z3641,(R u84 (R u82 Z997 82) 84)⟩,⟨(R u18 Z1308 18),(R (R Z2749 u101 101) u119 119),Z3868,(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1654 u95 95) u128 128),(R (R Z3120 u123 123) u128 128),(R Z3995 u107 107)⟩,⟨Z723,(R u98 Z2145 98),Z3439,Z4093⟩,⟨Z1069,Z2525,Z3735,Z1069⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2804 u86 86) u114 114),Z3901,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1454,Z2919,(R Z3929 u107 107)⟩,⟨Z531,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3199,(R Z4033 u23 23)⟩,⟨(R u48 Z795 48),(R u48 Z2235 48),Z3525,(R Z4128 u109 109)⟩,⟨(R u84 Z1214 84),(R (R Z2643 u99 99) u119 119),Z3806,(R u84 Z1214 84)⟩⟩,⟨⟨(R u1 Z206 1),Z1500,Z2965,(R Z3951 u109 109)⟩,⟨Z616,(R u34 Z1910 34),(R u63 Z3268 63),(R Z4054 u107 107)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z2300 u47 47),Z3613,Z4160⟩,⟨Z1277,Z2703,Z3847,Z1277⟩⟩,⟨⟨(R u1 Z414 1),Z1536,Z3071,(R Z3973 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z2076,Z3333,Z4075⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2374,Z3651,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1355,Z2755,Z3878,Z1355⟩⟩,⟨⟨(R Z484 u2 2),Z1659,(R u63 Z3127 63),Z4009⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2157 98),Z3462,Z4097⟩,⟨(R u18 Z1077 18),(R u34 (R u18 Z2551 18) 34),Z3756,(R u18 Z1077 18)⟩,⟨Z1401,(R u63 Z2817 63),(R Z3908 u109 109),Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1468 u31 31),(R Z2934 u59 59),Z3935⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1801 34),Z3221,Z4037⟩,⟨Z815,Z2265,Z3572,(R Z4132 u109 109)⟩,⟨(R u84 Z1225 84),Z2652,Z3820,(R u84 Z1225 84)⟩⟩,⟨⟨(R u1 Z213 1),Z1504,Z2977,Z3958⟩,⟨Z622,(R u104 (R u98 Z1943 98) 104),(R u63 (R u48 Z3272 48) 63),Z4060⟩,⟨(R u84 Z950 84),(R u48 Z2331 48),Z3617,Z4164⟩,⟨(R (R Z1285 u81 81) u90 90),Z2713,Z3858,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1551 u86 86) u90 90),(R Z3092 u59 59),(R Z3978 u79 79)⟩,⟨Z681,Z2088,Z3341,(R Z4081 u107 107)⟩,⟨Z1023,(R u48 (R (R Z2456 u40 40) u47 47) 48),Z3706,Z1023⟩,⟨(R (R Z1367 u31 31) u59 59),Z2776,Z3883,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1669 1) 34),(R u63 Z3137 63),(R Z4018 u23 23)⟩,⟨Z778,(R u98 Z2163 98),Z3488,Z4101⟩,⟨(R u18 Z1094 18),Z2594,Z3761,(R u18 Z1094 18)⟩,⟨Z1413,Z2863,Z3915,Z1413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
