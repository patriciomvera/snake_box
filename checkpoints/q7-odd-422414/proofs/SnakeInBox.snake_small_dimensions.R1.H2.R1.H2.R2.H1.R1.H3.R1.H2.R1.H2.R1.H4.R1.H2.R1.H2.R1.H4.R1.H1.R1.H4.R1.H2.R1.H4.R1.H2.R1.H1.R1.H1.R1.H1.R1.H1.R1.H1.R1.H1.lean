import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2546581 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133603213615283) (lf 66526963769417) (lf 3522881)) (node (lf 6493974569610265067656) (lf 1414163272302936090) (lf 53332555735073) (lf 3473791)) (node (lf 103914654638235) (lf 5839052807) (lf 16376553682) (lf 138554706460786)) (node (lf 1400875) (lf 15101206733) (lf 1056889) (lf 1400875))) (node (node (lf 10134610055) (lf 12416622771) (lf 12765570287405265141786) (lf 3539287)) (node (lf 10403111059) (lf 68723570860077) (lf 7047241767) (lf 1523770)) (node (lf 1288081172219478030) (lf 14564270279) (lf 136905641320629) (lf 1288081172219478030)) (node (lf 7315365933) (lf 133605361361107) (lf 3514795) (lf 7315365933))) (node (node (lf 2885804043) (lf 101717107859607) (lf 68725718605901) (lf 3457387)) (node (lf 10256777044238822162438) (lf 106115557138589) (lf 7315677227) (lf 138548935098396)) (node (lf 160532187676712) (lf 119860459298954) (lf 13872528070710125068344) (lf 160532187676712)) (node (lf 166029477363750) (lf 7852433429) (lf 3227941) (lf 166029477363750))) (node (node (lf 774704907479523466) (lf 106115288719529) (lf 139103322218701) (lf 3342709)) (node (lf 6107127819) (lf 106115557171377) (lf 8657936489) (lf 133053792796736)) (node (lf 2751782921) (lf 15906611405) (lf 14020102025498824769596) (lf 2751782921)) (node (lf 106114751733905) (lf 12617996332616565440534) (lf 3506487) (lf 106114751733905)))) (node (node (node (lf 9799024774) (lf 133603213598867) (lf 136904298930391) (lf 3227973)) (node (lf 7674638256168252850312) (lf 102816351084699) (lf 106390194929471084095471648) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 2007157) (lf 8117414157133615939732)) (node (lf 483371) (lf 15101206673) (lf 1056833) (lf 483371))) (node (node (lf 13355901063) (lf 12685090997) (lf 120410684874907) (lf 3490139)) (node (lf 14161240211) (lf 68723839311901) (lf 196819158614054) (lf 1835104)) (node (lf 6509830173) (lf 15638077641) (lf 139104933028021) (lf 6509830173)) (node (lf 15906218155) (lf 133605361344659) (lf 3326221) (lf 15906218155))) (node (node (lf 10403029131) (lf 101167352037526) (lf 68725987057693) (lf 3457393)) (node (lf 117657878806662) (lf 139101174472861) (lf 199018852991018) (lf 123157516910646)) (node (lf 12081004712) (lf 7315497035) (lf 136905641107641) (lf 12081004712)) (node (lf 1450033) (lf 14295916693) (lf 3424553) (lf 1450033))) (node (node (lf 139279) (lf 136902151184553) (lf 139103053652125) (lf 3449251)) (node (lf 120407060603019) (lf 869298094524989600) (lf 7047094321) (lf 123159664394326)) (node (lf 89464347826477860678582280) (lf 14027415751) (lf 139104664395965) (lf 89464347826477860678582280)) (node (lf 32439284441139) (lf 118211661586583) (lf 3473723) (lf 32439284441139)))) (node (node (node (lf 1543626759) (lf 1089973376486105234) (lf 1008925627905638600) (lf 3211591)) (node (lf 1812127763) (lf 102816283967642) (lf 123709622460577) (lf 117657408552976)) (node (lf 2214813719) (lf 5436416071) (lf 68727329415253) (lf 2214813719)) (node (lf 11544125578) (lf 63227757764691) (lf 3195139) (lf 11544125578))) (node (node (lf 1188989886728839174) (lf 1499191) (lf 120960977551514) (lf 3440993)) (node (lf 1237015) (lf 106115557187765) (lf 860201) (lf 100066027552796)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 1135041812513849524) (lf 35736342732817)) (node (lf 12684992653) (lf 1089990970954113170) (lf 3490077) (lf 12684992653))) (node (node (lf 11476787339) (lf 66524279136309) (lf 123709890977949) (lf 3359091)) (node (lf 1946378259) (lf 1581121) (lf 893005) (lf 117660227125306)) (node (lf 3691323431) (lf 7315628109) (lf 1121530463204868280) (lf 3691323431)) (node (lf 401449) (lf 16443482325) (lf 3457327) (lf 401449))) (node (node (lf 9731956871) (lf 1531963) (lf 9298167940976408625308) (lf 3375485)) (node (lf 837755303000948874) (lf 106115221553312) (lf 1657395038596497456) (lf 123159932829786)) (node (lf 15637749927) (lf 1663119) (lf 139104060407996) (lf 15637749927)) (node (lf 63225878470707) (lf 118761685827734) (lf 3277117) (lf 63225878470707)))) (node (node (node (lf 4765048839) (lf 7852171315) (lf 50033349713947) (lf 3244369)) (node (lf 5570256915) (lf 35738222026781) (lf 123709823778976) (lf 136349106503696)) (node (lf 1288047087359016974) (lf 7047094345) (lf 13724936101522781667380) (lf 1288047087359016974)) (node (lf 4094009387) (lf 63228026183699) (lf 3326211) (lf 4094009387))) (node (node (lf 109962438189190) (lf 1396146674501828630) (lf 53332555817037) (lf 3424615)) (node (lf 3691175943) (lf 139100906021045) (lf 8121032745) (lf 119857237147676)) (node (lf 123708011454609) (lf 14698520779) (lf 66528305946681) (lf 123708011454609)) (node (lf 3288686631) (lf 7852433491) (lf 3473695) (lf 3288686631))) (node (node (lf 7453250302387237781643) (lf 66524816023605) (lf 121510733389981) (lf 3506547)) (node (lf 50031738724379) (lf 11806492703664571351088) (lf 8389500973) (lf 138550948364346)) (node (lf 100616656707719) (lf 13758980237) (lf 68727329366109) (lf 100616656707719)) (node (lf 4362477613) (lf 47834326425623) (lf 3277107) (lf 4362477613))) (node (node (lf 82209907429036952849072140) (lf 32439015923739) (lf 778331) (lf 3359103)) (node (lf 51129237069837) (lf 1745101) (lf 1666395641519816754) (lf 133055940280416)) (node (lf 12416524425) (lf 6510223437) (lf 8658067577) (lf 12416524425)) (node (lf 11289920813158069854226) (lf 53332287348809) (lf 3408193) (lf 11289920813158069854226))))) (node (node (node (node (lf 1138823) (lf 102816619585683) (lf 123709622509781) (lf 3547567)) (node (lf 7674566190327676371080) (lf 1414162721943142426) (lf 53332287299617) (lf 3506559)) (node (lf 121506840682651) (lf 1468220762355195910) (lf 16376553650) (lf 138555109113976)) (node (lf 368683) (lf 14027432081) (lf 8658034785) (lf 368683))) (node (node (lf 11208351879) (lf 12685058227) (lf 121510733439179) (lf 3359067)) (node (lf 12013723795) (lf 68723570860061) (lf 196819561496646) (lf 1572928)) (node (lf 1318945) (lf 15638012103) (lf 139104664576213) (lf 1318945)) (node (lf 11879686315) (lf 133605361377491) (lf 3547567) (lf 11879686315))) (node (node (lf 5033287691) (lf 100617327796375) (lf 68725718605853) (lf 3285391)) (node (lf 118209782145171) (lf 139101174472885) (lf 6644391979) (lf 102266795671606)) (node (lf 1417385) (lf 1679437) (lf 13872528070709319761976) (lf 1417385)) (node (lf 166029477363726) (lf 14564368595) (lf 3260709) (lf 166029477363726))) (node (node (lf 918828891648401546) (lf 136902151184567) (lf 123709890863261) (lf 3252619)) (node (lf 6107389979) (lf 106115557171361) (lf 7315726417) (lf 136352327729216)) (node (lf 3825606697) (lf 14832738445) (lf 14020102025498287898684) (lf 3825606697)) (node (lf 105564995944616) (lf 119311441748167) (lf 3522871) (lf 105564995944616)))) (node (node (node (lf 1105927) (lf 837769598330101906) (lf 136903762043081) (lf 3293509)) (node (lf 7674638256168252833928) (lf 103366643826858) (lf 106390194929471083827036192) (lf 100065222246416)) (node (lf 8117414157133615939724) (lf 14430036103) (lf 68727597867123) (lf 8117414157133615939724)) (node (lf 352267) (lf 123709085556881) (lf 8657838145) (lf 352267))) (node (node (lf 13356032135) (lf 16443187381) (lf 120960977617098) (lf 3539291)) (node (lf 14161436819) (lf 95507501207548606221221916) (lf 1908841) (lf 1982578)) (node (lf 4362346513) (lf 14027399305) (lf 136905641074869) (lf 4362346513)) (node (lf 12685025453) (lf 981902380739747986) (lf 3490065) (lf 12685025453))) (node (node (lf 11476770955) (lf 100617260679318) (lf 123709890978005) (lf 3482023)) (node (lf 117659959222418) (lf 7084401006900703232156) (lf 199018181902378) (lf 136351656640566)) (node (lf 1368103) (lf 6241787981) (lf 136905574121688) (lf 1368103)) (node (lf 4362477613) (lf 14832836821) (lf 3359023) (lf 4362477613))) (node (node (lf 122891) (lf 864792845495992488) (lf 9298167940976811344076) (lf 3539321)) (node (lf 120409073885339) (lf 106115490054320) (lf 1657395038865129552) (lf 133055269191766)) (node (lf 11879653543) (lf 1712331) (lf 139104597410012) (lf 11879653543)) (node (lf 63225610018867) (lf 118761685926086) (lf 3506491) (lf 63225610018867)))) (node (node (node (lf 2617368583) (lf 1482805) (lf 1117012018962530504) (lf 3342663)) (node (lf 3422740499) (lf 1548349) (lf 123709823844560) (lf 119856431841296)) (node (lf 2214813711) (lf 5973286983) (lf 68727597867093) (lf 2214813711)) (node (lf 12483649674) (lf 63228026216531) (lf 3260675) (lf 12483649674))) (node (node (lf 110510650499207) (lf 31339772796951) (lf 120410617757850) (lf 3490145)) (node (lf 3691175955) (lf 106115557187757) (lf 8121032777) (lf 102265050841116)) (node (lf 106113677893777) (lf 1663051) (lf 1135043461982617780) (lf 106113677893777)) (node (lf 15906349229) (lf 1744981) (lf 3359007) (lf 15906349229))) (node (node (lf 11476885643) (lf 35737953558569) (lf 139103053766869) (lf 3391859)) (node (lf 1946378251) (lf 35738222010417) (lf 892973) (lf 119859250413626)) (node (lf 3691307015) (lf 14027432139) (lf 136904768684216) (lf 3691307015)) (node (lf 4362477585) (lf 14832803989) (lf 3506479) (lf 4362477585))) (node (node (lf 79174434898054) (lf 33539064487979) (lf 6510338139) (lf 3391869)) (node (lf 981870491076804746) (lf 178126521466952) (lf 1990771) (lf 133055537627226)) (node (lf 12416589993) (lf 1630351) (lf 1139544861982818492) (lf 12416589993)) (node (lf 63225610002451) (lf 118211594469526) (lf 3309885) (lf 63225610002451)))) (node (node (node (lf 9597689991) (lf 4094107701) (lf 12765570287955625001034) (lf 3408215)) (node (lf 10403094675) (lf 68723839311931) (lf 123709555343520) (lf 138548129792016)) (node (lf 1288081172622163990) (lf 7047159881) (lf 13724936103172250435636) (lf 1288081172622163990)) (node (lf 7315234859) (lf 120410953392339) (lf 3350935) (lf 7315234859))) (node (node (lf 1138699) (lf 1396146674501730326) (lf 68725987057755) (lf 3457383)) (node (lf 5838659591) (lf 103916399599773) (lf 136904835670185) (lf 123155772080156)) (node (lf 105563922071696) (lf 13758980235) (lf 66527500640313) (lf 105563922071696)) (node (lf 3288686607) (lf 6241853525) (lf 3490079) (lf 3288686607))) (node (node (lf 9887797121271134789642) (lf 66524816023593) (lf 139103053766813) (lf 3539315)) (node (lf 3959644179) (lf 11806492703664571351072) (lf 139104127393965) (lf 117660629778496)) (node (lf 11275657350) (lf 14832771277) (lf 68727329366077) (lf 11275657350)) (node (lf 4362477609) (lf 12617996333166656897094) (lf 3309875) (lf 4362477609))) (node (node (lf 82209907429036952849072136) (lf 11584825526706189451290) (lf 778327) (lf 3383707)) (node (lf 51131384569883) (lf 14228750536) (lf 1666395641519685682) (lf 136354475212896)) (node (lf 15637881001) (lf 6510223433) (lf 1056893) (lf 15637881001)) (node (lf 11289920815357093109778) (lf 66526963769431) (lf 3440961) (lf 11289920815357093109778))))) (node (node (node (node (lf 1204359) (lf 133603213631667) (lf 136903762043093) (lf 3178821)) (node (lf 7674638247921714299016) (lf 103916399648939) (lf 106390194929471084095537232) (lf 3539327)) (node (lf 6936696433977169445004) (lf 14430052551) (lf 134156727763122) (lf 6936696433977169445004)) (node (lf 3959791659) (lf 15101206729) (lf 8658034753) (lf 3959791659))) (node (node (lf 13355835527) (lf 12148170901) (lf 121510733439131) (lf 3391835)) (node (lf 14161207443) (lf 68723839311925) (lf 196819561496614) (lf 1753174)) (node (lf 2214830097) (lf 13490512009) (lf 139104664576181) (lf 2214830097)) (node (lf 12684992683) (lf 120410953375891) (lf 3383707) (lf 12684992683))) (node (node (lf 2885902347) (lf 101167352135846) (lf 68725987057749) (lf 3375473)) (node (lf 118209782145159) (lf 106115557073053) (lf 199018853187658) (lf 105565330604086)) (node (lf 1482921) (lf 5436448843) (lf 136905641238745) (lf 1482921)) (node (lf 166029477330958) (lf 14832804051) (lf 3309861) (lf 166029477330958))) (node (node (lf 918828892453707914) (lf 136901614297257) (lf 139103322218653) (lf 3375481)) (node (lf 120407060603027) (lf 106115557105825) (lf 7315726385) (lf 138551351017536)) (node (lf 7046832169) (lf 15906480269) (lf 139104664527069) (lf 7046832169)) (node (lf 97318323159184) (lf 119311441748119) (lf 3359035) (lf 97318323159184)))) (node (node (node (lf 1006706695) (lf 1089973376620331187) (lf 136904298930389) (lf 3342661)) (node (lf 1204243) (lf 103366643826842) (lf 123709890961569) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 117661167575174) (lf 66528306159701) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 123709085524113) (lf 3162371) (lf 102815948431499))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 990912328639266970) (lf 3318163)) (node (lf 116558702747794) (lf 95509714816837451367415836) (lf 991337) (lf 2031736)) (node (lf 6509830161) (lf 15638143177) (lf 1135043461982863540) (lf 6509830161)) (node (lf 11879686285) (lf 1089988771796639890) (lf 3522833) (lf 11879686285))) (node (node (lf 13624254603) (lf 1515577) (lf 123709890977997) (lf 3506545)) (node (lf 117659959222406) (lf 9298010295745849426076) (lf 1941613) (lf 138550679928886)) (node (lf 3691323431) (lf 7315529805) (lf 136905574121656) (lf 3691323431)) (node (lf 401453) (lf 16443449557) (lf 3408175) (lf 401453))) (node (node (lf 122887) (lf 1116994424628740264) (lf 8265136760400524181660) (lf 3187075)) (node (lf 120409073868947) (lf 106115490054304) (lf 1657395038865129520) (lf 136353804124246)) (node (lf 12416524455) (lf 1712327) (lf 139104597409980) (lf 12416524455)) (node (lf 63225878454323) (lf 118761685926038) (lf 3522875) (lf 63225878454323)))) (node (node (node (lf 4764852231) (lf 3825639475) (lf 1117015867454554312) (lf 3244363)) (node (lf 5570224147) (lf 35738222026805) (lf 1013430876934635680) (lf 123154966773776)) (node (lf 2214780943) (lf 7047028807) (lf 68727597867061) (lf 2214780943)) (node (lf 1417261) (lf 50033618214931) (lf 3285391) (lf 1417261))) (node (node (lf 110512261177481) (lf 30239992635415) (lf 1810525) (lf 3514795)) (node (lf 5838659603) (lf 106115557187741) (lf 8121032745) (lf 105563585773596)) (node (lf 123705863938193) (lf 6107521035) (lf 2039929) (lf 123705863938193)) (node (lf 15906218125) (lf 5973385299) (lf 3408159) (lf 15906218125))) (node (node (lf 13624369291) (lf 66524816023607) (lf 121510733455517) (lf 3424627)) (node (lf 3959660571) (lf 35738221944865) (lf 8389500973) (lf 123157785346106)) (node (lf 450599) (lf 14832738507) (lf 1121530463204868280) (lf 450599)) (node (lf 532529) (lf 1761367) (lf 3522863) (lf 532529))) (node (node (lf 1187857) (lf 33539064487963) (lf 794719) (lf 3416479)) (node (lf 981886983751221386) (lf 1679561) (lf 64329148424243) (lf 136354072559706)) (node (lf 11879653513) (lf 114362766901390) (lf 1056863) (lf 11879653513)) (node (lf 63225878437907) (lf 1777753) (lf 3350935) (lf 63225878437907)))) (node (node (node (lf 10134560903) (lf 7852204085) (lf 12765570287955625000986) (lf 3424599)) (node (lf 12013707411) (lf 33539064504349) (lf 1013430876934635680) (lf 1277980)) (node (lf 1288081172622163982) (lf 5973286921) (lf 139104933028083) (lf 1288081172622163982)) (node (lf 4094042157) (lf 133605092925651) (lf 3449251) (lf 4094042157))) (node (node (lf 1006739467) (lf 1396146124410372118) (lf 53332555816989) (lf 3359083)) (node (lf 5838921751) (lf 139100906021037) (lf 16644907176) (lf 133051376877596)) (node (lf 123156108116112) (lf 120410282221707) (lf 13872528070710125199448) (lf 123156108116112)) (node (lf 3288653839) (lf 7852466261) (lf 3522847) (lf 3288653839))) (node (node (lf 86321394720907) (lf 106115288719541) (lf 139103322218709) (lf 3277173)) (node (lf 6107127827) (lf 11806492703664571285536) (lf 16913375436) (lf 119859653066816)) (node (lf 1384489) (lf 15906513101) (lf 14020102025498824900700) (lf 1384489)) (node (lf 4362477585) (lf 12617996333166656897046) (lf 3408183) (lf 4362477585))) (node (node (lf 114910844559501) (lf 1414163272303001642) (lf 1843297) (lf 3408255)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 1666395090623021106) (lf 138553498501216)) (node (lf 15637749897) (lf 6510223377) (lf 8658067553) (lf 15637749897)) (node (lf 102816619602099) (lf 66526426882121) (lf 3473729) (lf 102816619602099))))) (node (node (node (node (lf 1204363) (lf 133602945163411) (lf 123709622509769) (lf 3195205)) (node (lf 7674638256168252850316) (lf 103916399648923) (lf 106390194929471084095537184) (lf 1179664)) (node (lf 8117288054694580748428) (lf 13490512007) (lf 16309174450) (lf 8117288054694580748428)) (node (lf 3959775243) (lf 14027399313) (lf 1056865) (lf 3959775243))) (node (node (lf 11208417415) (lf 16443154611) (lf 121510733373595) (lf 3440987)) (node (lf 12013756563) (lf 68723839311917) (lf 196819561267238) (lf 1785946)) (node (lf 4362346525) (lf 14564335817) (lf 139104933028053) (lf 4362346525)) (node (lf 11611234445) (lf 133605092909203) (lf 3211529) (lf 11611234445))) (node (node (lf 9597722763) (lf 101167352135830) (lf 68725987057741) (lf 3441009)) (node (lf 100065692762246) (lf 139101174472877) (lf 199018853187626) (lf 119858981978166)) (node (lf 1482925) (lf 6241755211) (lf 136905641238713) (lf 1482925)) (node (lf 166029074677774) (lf 16443416787) (lf 3326245) (lf 166029074677774))) (node (node (lf 1171471) (lf 136902151184565) (lf 139103053717661) (lf 3424633)) (node (lf 102814874558603) (lf 106115288670369) (lf 8657936433) (lf 119861129461846)) (node (lf 7046897705) (lf 8707854109071898132620) (lf 139104664527037) (lf 7046897705)) (node (lf 1466419) (lf 119311441649815) (lf 3391803) (lf 1466419)))) (node (node (node (lf 2617319431) (lf 1089971177462849682) (lf 136904298930377) (lf 3162439)) (node (lf 1543675923) (lf 103366643761306) (lf 123709890896033) (lf 105562780467216)) (node (lf 8117414157133615890572) (lf 1646665) (lf 66528306159669) (lf 8117414157133615890572)) (node (lf 12483657899) (lf 1728595) (lf 3187075) (lf 12483657899))) (node (node (lf 1188989885118226438) (lf 9002857885867424759956) (lf 120960977617050) (lf 3375457)) (node (lf 116560313360530) (lf 95509714830349899516968988) (lf 860233) (lf 2064508)) (node (lf 6510092321) (lf 14564270217) (lf 1117027414004367540) (lf 6510092321)) (node (lf 15906250925) (lf 1089990970819895442) (lf 3277079) (lf 15906250925))) (node (node (lf 10403045515) (lf 35737953558581) (lf 139103322218715) (lf 3539313)) (node (lf 1269787) (lf 9298023808193998979228) (lf 1024109) (lf 105565599039546)) (node (lf 335911) (lf 5436448781) (lf 136905573990584) (lf 335911)) (node (lf 4362477609) (lf 14564368533) (lf 3440943) (lf 4362477609))) (node (node (lf 9731956875) (lf 1116998273120764072) (lf 9298154428528259072156) (lf 3219847)) (node (lf 120409073868939) (lf 106115489988768) (lf 1657395038864932912) (lf 138552827412566)) (node (lf 11342766217) (lf 1712271) (lf 139104597278908) (lf 11342766217)) (node (lf 32439284424723) (lf 972895731106496662) (lf 3244349) (lf 32439284424723)))) (node (node (node (lf 2617434119) (lf 4094074931) (lf 1794139) (lf 3342667)) (node (lf 3422773267) (lf 35738222026797) (lf 123709823844512) (lf 133050571571216)) (node (lf 1812127759) (lf 5973352521) (lf 13724918087124272185396) (lf 1812127759)) (node (lf 3288703019) (lf 63227757748243) (lf 3293443) (lf 3288703019))) (node (node (lf 92368641532038) (lf 1396146674501828646) (lf 53332555817045) (lf 3359079)) (node (lf 47832446984211) (lf 139101174472891) (lf 8121032777) (lf 117658213859356)) (node (lf 123708011454621) (lf 1486237360156401674) (lf 66528306077785) (lf 123708011454621)) (node (lf 8707709976289488486540) (lf 6241820755) (lf 3440927) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 66524279136297) (lf 139103053766861) (lf 3473779)) (node (lf 6107144219) (lf 35737953509409) (lf 8389501005) (lf 136351925076026)) (node (lf 319495) (lf 15906480331) (lf 2072701) (lf 319495)) (node (lf 401425) (lf 48934106587159) (lf 3162419) (lf 401425))) (node (node (lf 44533509398543) (lf 33539064422427) (lf 6376087639) (lf 3473789)) (node (lf 1286173) (lf 1745097) (lf 1666395641519816786) (lf 138553095848026)) (node (lf 15637815465) (lf 1712209) (lf 25636634718) (lf 15637815465)) (node (lf 11289668611578937106450) (lf 66526426882133) (lf 3375425) (lf 11289668611578937106450)))) (node (node (node (lf 11208302727) (lf 7852236853) (lf 12765570287955624935450) (lf 3490135)) (node (lf 14161191059) (lf 68723570860085) (lf 942179) (lf 1490998)) (node (lf 1288081172622131214) (lf 14027399367) (lf 136905641320661) (lf 1288081172622131214)) (node (lf 7315267629) (lf 118211795902611) (lf 3482023) (lf 7315267629))) (node (node (lf 1812062219) (lf 101717107957911) (lf 68725718605909) (lf 3391851)) (node (lf 47832446984199) (lf 139100906021021) (lf 15638003880) (lf 136349911810076)) (node (lf 123158188531868) (lf 14698504331) (lf 13872528070710125199416) (lf 123158188531868)) (node (lf 2886000655) (lf 7852499029) (lf 3178789) (lf 2886000655))) (node (node (lf 112711552868493) (lf 136901614297269) (lf 123709890928797) (lf 3309941)) (node (lf 3959644171) (lf 11806492703664302850080) (lf 15906472108) (lf 123158187999296)) (node (lf 3825541159) (lf 14027432077) (lf 14020102025498824900668) (lf 3825541159)) (node (lf 106114751766673) (lf 12617996333166656798742) (lf 3424567) (lf 106114751766673))) (node (node (lf 114910844690577) (lf 1414163272303001626) (lf 53332555800609) (lf 3441023)) (node (lf 85837127663781805736280076) (lf 5839069255) (lf 134706483585203) (lf 136355683172466)) (node (lf 8560118009301034123400) (lf 12396644407632368042000) (lf 8658067521) (lf 8560118009301034123400)) (node (lf 133602945179827) (lf 66526963769429) (lf 3506497) (lf 133602945179827))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a3a382c1d70d29 0xbea383c1d703aa 0x1a40e14709864e 0x16ce33d85b28e17) (w 0x19a42e7470d8bee 0x1c4625686fa8e1f 0x46a389c67b0bed 0x11cc097871581c6)) (q (w 0x1ca38bc6f50dae 0x168c300471980a2 0xb7c2d085fe8c03 0x12b4356471b8b76) (w 0x1c7e33486668e3b 0x19a432345fb8bf6 0x19ec2e546478cce 0x1c8623a848a8ccf))) (q (q (w 0x22391c4ad0a79 0x16cc31747258042 0x169433c85768e4f 0x1cae33d86788e53) (w 0x1cbe2bb872d8c5e 0x19ec2f247318916 0x18ee2cf863a8bcb 0x1cac33247338952)) (q (w 0x1cd639185770e57 0x1c222e5c7130b95 0x19ec322473786a6 0xbea39dc6790e73) (w 0x2239ec383070e 0x168c2de473f80aa 0x16aa3a1c11d0e83 0x193632685ab8c6a)))) (q (q (q (w 0x19123a2c1550381 0x75416f47478cce 0x1d2e34185768e93 0x16f42bb85a30d09) (w 0x174432585b88b7b 0x1d3e05882468e9b 0x70a3a8c0e30239 0x4ac34a47538312)) (q (w 0x14ec2784755825e 0x18bc32282df0916 0x82400447578bee 0x16fc33685d68eb3) (w 0xb622ebc14103f2 0x8ac299475b8536 0x145414f855e8ebb 0x12e4276475f8af2))) (q (q (w 0x7c01c476183a2 0xc7c19383f08ec7 0x18de39c8636863f 0x1ce62a1864709d9) (w 0x1d962bc84cf095a 0x82a3b3c74d0239 0x6a42b647698442 0x170c0a0476b834a)) (q (w 0x173c0e2476d8b2a 0x12641e187368edf 0x1cde218842f092e 0x1412304c6630c11) (w 0x1c3408f47718a3a 0xad436c477385ba 0xafc36747758dca 0xa323bac7750592))))) (q (q (q (q (w 0x16943384777857e 0x1de631a86328b4b 0x177a3bdc2c30291 0x1c9c244459d8b3a) (w 0x19cc33a85f88e4f 0x188e33d86228efb 0x16d42f3c6750bcd 0x188e31186708eff)) (q (w 0xbb417881ab0599 0xbcc2cd860c8f03 0xe1417d47838b8e 0x126c230845d0f0b) (w 0x11343c24787892e 0x19fe33f85768f0b 0x1e26230845d05f5 0x1e2e22b83390861))) (q (q (w 0x1cda3c6c3a307d5 0x167c2e8478f889e 0x1e4e2fe81c50f23 0xbea3cac24d0475) (w 0x11ec37747978702 0x17ee2fd85408f33 0x17823cdc1e704fd 0x17862dd823b0b42)) (q (w 0x16dc30ec6690c39 0x192c340479d87be 0x7143cfc5770ba2 0x17562d185d48f43) (w 0x19ca3d1c45705f5 0x16842dd47a58cea 0x1e9e0b881488b77 0x1bea3d4c1770a99)))) (q (q (q (w 0x1eae36486df04aa 0x16862d086330911 0x170c0fd85950bb1 0x170e30282f28b2b) (w 0x166e0a0859b0b8d 0x153a2e3c33f0861 0x68c14546338a3a 0x1e9a3d6c2b305d6)) (q (w 0x1e9e2a785530a42 0x18ba3d7c2b70519 0xfb23d8c1c50cce 0xcfc00443a5874a) (w 0x1ed628e85028f67 0xb723dbc2030011 0x19d431247938f26 0x152a30dc61b0f73))) (q (q (w 0x161c37d47bb8a3a 0x1c3c2ef47bd8b02 0x1c3e2bd86ae8bbf 0x47a3dfc4090aa5) (w 0x17462e8859f0b72 0x1f0623d84790dcd 0x1b023e1c33f0855 0x19e23e2c29b0532)) (q (w 0x19e62bb82dd0e26 0x47a3e3c4ad094d 0x35c378471b8e36 0x17440e247c98d76) (w 0x1a0e31a86828ba3 0xa2a2dec5bd023d 0x19223e5c2b103fa 0x110c378459f8b3e)))))) (q (q (q (q (q (w 0xa02324c6bb0dfa 0x9b23e6c2a30312 0x83a3e7c143028e 0x1f46145828f014e) (w 0x4f232ac6690ca9 0x19ec32847d381d6 0x18f6389863c8cf7 0x1aa22d2c5a50ca1)) (q (w 0x19942a1465188ea 0x884114828c8e27 0x1f5e0d181488fab 0x6422efc5df038d) (w 0xa3414887d9834a 0x1f76336858c8fb7 0x1f7e0a080010b7e 0x194a3f0c1830316))) (q (q (w 0xccc26246538cea 0x70c2e582dc8fc7 0x163c2c680008fcb 0x163e28584fa8b1b) (w 0x1ab23f3c3c508e1 0x62436b47e984aa 0x1fb60c486a08fd7 0x223f7c223041d)) (q (w 0x168c2f647f18142 0x17b628585608b47 0x19c2254c1550951 0x75c27847f38bca) (w 0x12b42a147f586fa 0x1fe60b5815a8fef 0x10ac3d1c4530f45 0x1ff61e6852e8ff7)))) (q (q (q (w 0x10ba3ffc0690d29 0x192c320480181da 0x14ba325c5e90c83 0x200e2b8856b045a) (w 0x624264864b0501 0x18fe33a863e8c97 0x82a402c5090ad9 0xf1c1d648078446)) (q (w 0x202e2d1827c9013 0x8da3a3c7470385 0xf442b8480d82aa 0x1e162258784901f) (w 0x22a408c4970936 0xadc2b74813865e 0x205e0e484ee902b 0x158a3fbc5750fed))) (q (q (w 0x14cc2814819899e 0xc1420182fa9037 0xfc240ec3f307da 0x10ca40fc407060a) (w 0x133c27748218746 0x18e633486389047 0xbea412c211048d 0xa8c35a4827889a)) (q (w 0x20ae1e582fa9053 0x20b6011802b06e9 0xbea417c0a107d9 0x101c17d48318672) (w 0xc2c1f948338806 0x20de20782fa906b 0x1b3a41cc14304dd 0xf1417d483b8312))))) (q (q (q (q (w 0xc0618087e0907b 0x152c2a9822b0a61 0x209e2258826907f 0x152a1b4c36907d5) (w 0x1574420c4ab0a12 0x15d4322867109da 0x153c0bd84be9087 0x5dc2a948458a96)) (q (w 0x15bc0d984de908f 0x13b2425c56b1093 0xe143cb44a18942 0x91c0b6815a8f2f) (w 0xfaa427c24b109b 0x214624d836d86da 0x214e178822905dd 0x21560a2814703ca))) (q (q (w 0xbcc00087dd0c09 0x82c11182ec8c0b 0x7bc3ef47dd8ed2 0x8b4299485783d2) (w 0x9b242dc56910b3 0xbbc176885d82e6 0x2186102824a90bf 0x104c24d835b092d)) (q (w 0xbea431c2f505f2 0x8141484865871a 0x21a6159828e90cf 0x125a3c1c7830281) (w 0x15aa435c499064e 0x14742b5486d879a 0xd601a82fa90df 0x522438c37d0915)))) (q (q (q (w 0xe8c1f6487382da 0x21de1e8850090eb 0x15ba43cc3a1085e 0x5ec2a7487b889e) (w 0xc841f6417b8a96 0x1a4345487d87e6 0x16562ca814090ff 0x22061ad83630109)) (q (w 0x220e2198355085d 0x16d2442c2050a0d 0x1cac2a048878cea 0x2226285872b8aee) (w 0x19f2397c72f090d 0x10241f6488b8f72 0x89c27f852e911b 0x16142fd82da911f))) (q (q (w 0x132c13c84fc8bf7 0x224e26784c49123 0x1862312c8870c49 0xdfe1bf82f30c12) (w 0x46a304c40d106d 0x49434e461981aa 0x6c01c48378d0e 0x140a00dc08b010e)) (q (w 0xdec2754887840a 0xa4c1474895895e 0x22661348148912f 0xbc23cec79d0235) (w 0x1a0c30f489b83c2 0x15da341c3df0aee 0x10ec397489d8cfa 0x19cc33a867c913f))))))) (q (q (q (q (q (q (w 0x19d62ae86738aee 0x522306c60d05e5 0x19c42af467d84c2 0x187e31a861e9143) (w 0x1a12341c0bd0d05 0x15dc14188a38b46 0x178e30185e2914b 0x229e2bb82390d0a)) (q (w 0x22a61f5802907d9 0x8f2455c2a304fd 0x102442248ad8bc6 0x22c62048492915f) (w 0x914123802702b5 0x22d610e85189167 0x124a45bc0bd0235 0x15da45cc36106ba))) (q (q (w 0x12b4251473b8e76 0x18c430e83dc9177 0x22f613082448c63 0xfba45fc0e30505) (w 0x5c425f43ef85fa 0x230e071841e9183 0x15da305c60b05e5 0x89c29948c588f2)) (q (w 0x145a463c5010a0e 0x18d431448c98cbe 0x232e07784328c53 0x8e2451c8a30aed) (w 0x228c13f48cd817a 0x234622e856a919f 0x10ec462872d0911 0x15dc445841c8e5b)))) (q (q (q (w 0x12641e5849a9117 0x234e15a828c918b 0x91246ac7890ad5 0x153a46bc247004e) (w 0x5bc3b148d984c6 0x1d8e168870682df 0x1c8a42dc3d110b5 0x11e438a47238b02)) (q (w 0x1d862c087608e2b 0x227a438c58710e1 0x11d4396489f88e6 0x1d5e2c287568e5b) (w 0x22cbc5970001 0x164400045998b32 0x62c980008b23 0x5022c9c5bf0281))) (q (q (w 0x17140a045bf8b82 0x5a62e481688283 0x15da179c60705e5 0x1a042bb45c18d0a) (w 0x5a633481688aef 0x16b22d8c6350b61 0x19b430745ad8c06 0x164633785908b8b)) (q (w 0x16fa179c66f05e5 0x190c00045bf8cc6 0x165e31685968003 0x16a22e4c62d0c15) (w 0x17d42cc45a98bea 0x17d61e3888e8b33 0x1d6a301c35d09bd 0x11ec45b46078afe))))) (q (q (q (q (w 0x183e2be889e8c17 0x1cb2316c47b0d05 0xfdc2e446358afa 0x894057464387fa) (w 0x198e06c88aa844b 0x157a334c23f0ed1 0x8c125466d8fe6 0x1a060d581488cdf)) (q (w 0x1e0a341c29905b5 0x14c0c84685862e 0x14052884e8e5b 0xa3402980f28eb7) (w 0x1f663ec828c911f 0x227e00380a90fb5 0x13ba455c7290bed 0x165c2ed48b78e76))) (q (q (w 0xcf619e843091b7 0x21da46ec0d70c15 0xf1c2834877878a 0x212446848df8a06) (w 0x2346153859a9093 0x2272470c2c505dd 0x2941d548e38f72 0x239e05583aa91cb)) (q (w 0xe2c474c1350931 0x22ac16f48eb88c6 0x23b61c785049157 0x22da477c2b70ae1) (w 0x5ac12248f1899e 0x8143ec886691e7 0x1d2c2dd811a8fb3 0x188e311841c91eb)))) (q (q (q (w 0x226247bc24d05d9 0x188c2b0489984ce 0x522311c2a301b2 0x9740b988f983be) (w 0x205a47dc2ed05de 0xf1c2b74817899a 0x1d3e0f3874e91fb 0x522311c4430c45)) (q (w 0x135c3c148ff8582 0x6ac0f2490189b2 0x13aa481c2f105da 0x149c42549058e76) (w 0x24260678430920f 0x1d6a485c38f07d9 0x941f9475b8156 0x243e2cc8612921b))) (q (q (w 0x119e233846905f5 0x21b640183cb10d9 0xeba488c4cf0ab9 0x244e1f883eb014a) (w 0x140245ac8b50a85 0x14f248ac523073a 0x7fc0a448b5916a 0x24660528008922f)) (q (w 0x105248dc3590105 0xfcc1e684158642 0x131248ec0c30a0a 0x24421a3c351068e) (w 0xadc147491f8a16 0x18c631884869243 0x1fbe14887ef051d 0x46a491c30905f5)))))) (q (q (q (q (q (w 0x17dc16f47278e4e 0x10c405483ac924b 0x1414067879a924f 0x96c303479b885e) (w 0xa6c33c460783b6 0x227e055889e9253 0x24ae14681a30e59 0x240412d81db05b1)) (q (w 0x158c2b085150a26 0x135e26b84ea925b 0x21ca485c0b11215 0x81412248738452) (w 0x24c60108918925f 0x115622c845505f5 0xbaa2d0c5a10e95 0x884108493384c6))) (q (q (w 0xbea49ac24b0492 0x20fa202c40b080a 0xd6c384493787a2 0x14c42a747098796) (w 0x249e493842a9273 0x10ba49dc29b05b5 0xa6c16e40e581ca 0x14a412f854c927b)) (q (w 0x14a415c856e927f 0x19fc32a84f69283 0x251611685309287 0x3024a3c2650aa5) (w 0x22c2060c0010b5e 0x14c22d7c35306aa 0x5224a4c4bf028a 0x5ec0a4494b83fa)))) (q (q (q (w 0x253e1d48506929b 0x10aa4a8c1b30add 0x21ba4a9c36106ae 0x254c202495588ae) (w 0xd6c17d49538746 0x2566102828c92af 0x254e202895312a9 0x239e28088e70a05)) (q (w 0x22ca4aac2b305d5 0xc063495b840a 0x257e19c892692bb 0x258617b85271089) (w 0x258e038806f0011 0x257a4b2c90705f5 0x8b4146496785f2 0x25ae22a843092d3))) (q (q (w 0x25b617b83051225 0xbcc00c86110605 0xbcc308496f894a 0x1dee163877a8c23) (w 0x25c60ec81db0b35 0x54625a81510949 0x175a25ac0bd023d 0x4cc1764973842a)) (q (w 0x25de13182ec92eb 0x20aa464c5c91191 0xef4464497986aa 0x30c1f648c9843e) (w 0x147c280497b874e 0x158c464855c92fb 0x25fe11186809193 0x7da41ec3551079))))) (q (q (q (q (w 0x79c27e41f78bb2 0x26062e4865e8bb3 0xeba072c3a901c9 0xbe426f49838786) (w 0x150c27482de930b 0x1de438f85f70916 0x122e3a5867f0e52 0xf6a4c3c39307b9)) (q (w 0xe9c1f543db8726 0x11344934989860a 0x1e22493c6090812 0x262e24d8499081e) (w 0xeb24c6c5a30501 0xe04304498f8156 0x264e0d7856c9323 0x14c24cac2b10291))) (q (q (w 0x26662a68997879a 0x266e28a85131201 0x13c24cec0d90839 0xc2c1f8499f8956) (w 0x1b3415f86b09343 0x158a4d1c43b087a 0x12e448049a58546 0x25c2eb44b7896e)) (q (w 0x96415282da8973 0x118c22f82fa934f 0x72c0e781409353 0xa3c11182908397) (w 0x26ae075828e839f 0x26b61e683c30a01 0xb044d7c2c50291 0x26ce1e183aa9363)))) (q (q (q (w 0x10aa4dac2230add 0x23924dbc4310152 0x21ac20948e58786 0x22d64c088b49373) (w 0x23824c0c3890931 0x162c3a548e183be 0x6ac0d785709377 0x14de29b855c937b)) (q (w 0xa2a4cac2b31329 0x18a4dfc28f014e 0x270608381090362 0x270e06b84790239) (w 0xa8c3e687f31031 0xc2c0388374938b 0x27263d1842e938f 0x152a4e5c14b0389))) (q (q (w 0x25244224937926e 0x14443c14949907e 0x154628485508a23 0x18524e5c5d51395) (w 0x6e426346158b7e 0x18ec32084ed094a 0x1d1a0dcc5750b3e 0x19da3a3c8230312)) (q (w 0xd8c02c49cd8372 0xf144ab49cf8862 0x82a4abc4330862 0x27462838501044e) (w 0x157a4e9c1a90291 0xe8c28344d589aa 0x1404113850693ab 0x6643ef49d78746)))))))) (q (q (q (q (q (q (q (w 0x275c105850693b3 0xf0c1f849db8746 0x20924eec30b106a 0x24d40ad814502da) (w 0x55c0a787de904b 0x15b41b0846c82af 0x127c27b49df8ade 0x27860eb868c89ef)) (q (w 0xc0a4f1c1f109f5 0x194c27d46118c22 0x279e2ea81c093cb 0x7024f4c1f1046d) (w 0xc8c1f845cb8b96 0xb8c13549eb865a 0x9ae2a7817b0452 0x1624a2c5691289))) (q (q (w 0x24d20dac1a9036a 0x154a4f6c8250046 0x1e2c17d49ef93d6 0xeb41e2843093e3) (w 0xf141d649f39196 0xbec1d089c893eb 0x114c47e89c893ef 0xf342a648fd85ee)) (q (w 0x7a414f827c93f3 0x126c22f879693f7 0x27fe26d857093fb 0x125c500c9910931) (w 0xc8c1864a038ca2 0x281e267855e940b 0x13e2504c3210619 0x14744434a0b893e)))) (q (q (q (w 0x283e0ea86a2941b 0x1e823cfc79f038d 0x55436447a182aa 0x284e05e83dc9423) (w 0x1a1a3aac7550d45 0x202c2e04a1586fa 0x10941e283ae9017 0x140c46f875c942f)) (q (w 0x188e1c986228ebb 0x1f4250cc2290515 0x203c2974a1b857a 0x28763b58190901f) (w 0x28624a8c9510ad5 0x203c2964a198442 0x10ec21e86c0901f 0x288612e8148943f))) (q (q (w 0xa321cfc39f05f5 0x2882511c7d5041e 0x112437b4a2184c2 0x1a5a50fca1f0d72) (w 0x231a512c69b0a16 0x14742b64a27935a 0x28ae0b987d69453 0x137a516c2b105d9)) (q (w 0x14244764a2f86c2 0xbd417b846e91db 0x192650f864888df 0xbc2237c46f10d5) (w 0x28bc2b74a1f84d2 0xfd424b4a2f8ada 0x22a40634a31886a 0xe2c4324a3387da))))) (q (q (q (q (w 0x1e243d1846c8717 0xd6e1e8846706b6 0x15342a7832d1181 0xbdc4608552946b) (w 0x230651a8531079a 0x58c10d834b0d09 0x157c2ae84eb033a 0xc22aec57b09da)) (q (w 0x13b2007c31d001e 0x1a160ea8031895a 0x164a51bc2b705d5 0xd6c2b845c58b8a) (w 0x154078435b8ada 0x28ee1348a369473 0x241251ec0eb085d 0x26ca482c57b099e))) (q (q (w 0x6242634a3f880a 0x290e13189549483 0x1cce24f87330aed 0x1aa2522c2630aa5) (w 0x29263568a4787f6 0x842525c26105e1 0x293611384ff0156 0x912527ca490d49)) (q (w 0xb1c0a44a51844e 0x914051821094a7 0xddc2494a558492 0x1241b2806294af) (w 0x18e084810f0ae2 0x4261f583230aa5 0xd961fa8553149d 0x296621a842f0c91)))) (q (q (q (w 0x1e5a52dc0d50d61 0x126a52ec4990806 0x1ac2cc4a5f9066 0x6bc3014a618c1a) (w 0x23961f288e48c07 0x285a4a2c3d11289 0x291c3524a178152 0x3e0b0800e948f)) (q (w 0x230a0b0c57f1279 0x15ec41148c388f2 0x17b62bc85ec9047 0x284a40cc57b1031) (w 0x11dc4c3493d88f6 0x1d4623c8750930f 0x12d24d3c579134d 0x11d44dd44b588f6))) (q (q (w 0x1a162c086849377 0x2712084c40b0211 0x160439a49c58af6 0x22262bc88888e6b) (w 0x332493c40d124d 0x2252065c0cb000a 0x11dc1ed40cd8b0e 0x2256205896c87b7)) (q (w 0x24a248fc581123d 0x15ec3a349298afe 0x284e0d484de8e8f 0xd02531c7cf12a9) (w 0x206a532c055084e 0x84486481b91be 0xc00280f0921b 0x29a60d0878294cf)))))) (q (q (q (q (q (w 0x1e0a535c49f0949 0x1f3c1754a6d89a2 0x29c612e82ea94df 0x56a46cc60911b1) (w 0x922108c211000a 0x133c2634a738042 0xc0644a758dca 0x29e6256870294ef)) (q (w 0x126a53dc2c71441 0x29f643184991056 0xcf64fb87a30679 0xbba4fbc0430b2d) (w 0x153253dc2f114f6 0xa8c2f64a7f845a 0x2a0e25686fe9503 0x1ba2542c2cb0add))) (q (q (w 0x2a1e37c86f1130e 0xfb2544c50b0ddd 0x2841464a8b878e 0x1cb6396828c951b) (w 0x1f2e15881470f96 0x1d72547c44f11dd 0x4e41764a91840a 0x2a5601480c89527)) (q (w 0x256e4ad816b125d 0xbbc54bc2b31441 0x193403d4a9985e2 0x2a6e1e385308c9b) (w 0x206424f85a509f9 0x1afc22186f48b4b 0x16fc2f782aa953b 0x16fe3b685f08557)))) (q (q (q (w 0xce42f7c6090925 0xa3c02a80f28be3 0xf444a44a9f937e 0x2a8e256853e9543) (w 0x22a2552c3a30a01 0x3442cc4aa78746 0x3ac21840d381a6 0x2aae2cf88229553)) (q (w 0xa4414782bb1295 0x77c0f0894a955b 0x2ac6102828a955f 0x91a559c0290491) (w 0x2ad6102892f004e 0x9c0ac894b048d 0x2ae64b8860c956f 0x140a55dc4090191))) (q (q (w 0x203c2b64abd8456 0x17d450b856e901f 0xfcc190882a8beb 0x2614297432187da) (w 0x8ac415ca2f101e 0x109e2138a9e930b 0x154a539c02314e5 0xdd254fc329064e)) (q (w 0x7f42984abf860e 0x6bc4074531840a 0xccc2194ac19056 0x2b161f288849587) (w 0x19ce2bc86730bd9 0x23b620e88ed0ac1 0x1d2c39486290ce2 0x26664cc8a44958f))))) (q (q (q (q (w 0x154a564c0c50491 0x8e24cbc54d132e 0xae41464acb83e2 0x221e4b488868573) (w 0x297a4b4c47b0d49 0x2732566c651089a 0x133c24f891f095a 0x19ec28484f6939b)) (q (w 0x2734356884311b2 0x1bc343813b03ae 0xdd40108009018e 0xe3c0528423099e) (w 0x1aac566881f07d6 0x25a441983050f1a 0x113422782fb0d5e 0x194421a84510896))) (q (q (w 0x273623c86a69087 0x21443e048439086 0x123c3c28709078a 0x210e32888430f2e) (w 0x1d44428c0d50d71 0xa3c3504acd823a 0x2b460c4827c959f 0x14742a64ad38bce)) (q (w 0x2146071885095ab 0x15b256bc2b70515 0x2f43524ad9856e 0x2b760c486c295b7) (w 0x1aca56fc5830e61 0x2b6c34f4ae181ae 0x2b8e16182ec95b7 0x1702572c0690d0d)))) (q (q (q (w 0x55436549e793ce 0x220c190842e95cf 0x15ec2bb4ae98746 0x2bb605e823a95d7) (w 0x7140e0804113b1 0x2bc612682e895df 0x502579c1d505b9 0x91257ac15f043a)) (q (w 0x187c5434af784c6 0x278e1c989e2950f 0x290257cc17303c5 0x9544554afb899e) (w 0xacc0c68ab09157 0x2bfe05183ec95fb 0x20e2580c1df05dd 0xa944684839828e))) (q (q (w 0x135e1bc84d6854b 0x1832468c9710cc1 0x145a222c447088a 0x1212223c21d11a2) (w 0x156c27645178a6e 0x190426345378a7e 0x23462e380088ab7 0x1ada581c0df0b19)) (q (w 0x26342e04b0581aa 0x2c1e1c4849a931b 0x126c24b845f0715 0x141c46f83aa9613) (w 0x1e943dc88ec9617 0x114409b873691db 0xbe4226895e8e6f 0x1484133854e92bf))))))) (q (q (q (q (q (q (w 0x2c3e05c858c961b 0x23c00883170c09 0x15841a7803d0782 0x47408d84870912) (w 0x1de433880ff01fa 0x17ac2f285b10b76 0xa8c06a844904fe 0x41201ec57d08ea)) (q (w 0xde455c408f835a 0x3fe3cb849281fb 0x146a1a7c43d1339 0x113c3e043c18772) (w 0xf3c087451b8ca2 0x17ae28e856e8b63 0x229255cc5811545 0x8f2588c0db03de))) (q (q (w 0x1f7a08bc1c7022e 0xa8408b8153029a 0x2c44452827d01be 0x168c2f185d513f6) (w 0x36c581414d8b82 0x27ee26784ec82a7 0x1822581c0b3161d 0x4e45838a03089a)) (q (w 0x2c3e13382ec9407 0x202a588c9b10292 0x182424d480b8312 0x2c4e22f84630f2e) (w 0x126424d84630c11 0x13e41e084fc962b 0x1b403585968783 0x82e055820a962f)))) (q (q (q (w 0x70a58cc1391301 0x25c4b9474d8e9a 0x23024b9c28104fa 0x15b258dca35044e) (w 0x13f258ec22b0452 0xcb42334b1f893e 0x2c863198ad50bd6 0x14a425f832d0a9d)) (q (w 0xef428c493f927e 0xdd21dec53f0a86 0x18fc26545198666 0x9122a1c49f113a) (w 0x24a2591c2230452 0x11444744b2583aa 0x2106420855e91d3 0x125a593c96101fd))) (q (q (w 0x236c0fd4b298c12 0xa440d282ce83f7 0x25c0fd48db851a 0x2cae17e837483f7) (w 0x1a22156c5bf0559 0x68c43445bf80d2 0x27942da4b2d92aa 0x14c2597c9c30726)) (q (w 0x25142a74b3187a2 0xf2c19684109667 0x1a7a1e5c54f0a9a 0x1fa43514b358fd2) (w 0x2cde0ea86788fd3 0xf5e31483d70839 0x13c24a6c51d1299 0x1b45304b398e76))))) (q (q (q (q (w 0x270c1cc83b5068a 0xc5c3a0841d083e 0x16842e0872f0f72 0x298606b843d113a) (w 0x23d259dc0690d31 0xf5e397874b07ae 0x2cf60038191137d 0x1a4a396c72d0515)) (q (w 0x3ca59fc69b0876 0x272c1244b41809e 0xf5e07183d69397 0x272a5a1c0e311e9) (w 0x272e2de85c10162 0x9225a2c1e7119d 0x71416f814b049a 0x1ee41a2841e968f))) (q (q (w 0xd1621c889d0b42 0x2d26001800501e5 0xae60a4894b0571 0x3d25a5c2a50889) (w 0x6da5a6c003000a 0x38c3614b4f8526 0x2d4e293854e96a3 0x2d562c281d51155)) (q (w 0x8f25abc4b709e1 0x162459b45df8bbe 0x14c6298854e966f 0x267a5acc1f1119d) (w 0x2ac3b4499f8c8a 0x1ad23b4c5010a06 0x2a414647758eea 0x2d7609486b496b7)))) (q (q (q (w 0x107245fc189117d 0x2d7e1c989870222 0x2d8607083350841 0x20aa5b1c15514d5) (w 0x106427e4b65856e 0x2a8e55186d696cf 0x2da6094812d0d11 0x2dae0a382c3145d)) (q (w 0x1c0c35f80d50f99 0x193c4114b6d8dae 0x5140a381e496df 0x2dce094861896e3) (w 0x1a225bac1250d75 0x2dde0eb868d01aa 0x2c02582cb050da1 0x4bc3514b798566))) (q (q (w 0x272e03489ca96f7 0x2df609688f90d0d 0x1a325bfc1290d39 0x2df41774b8180d2) (w 0x2e16572811c9707 0x2e1e34e80d50d41 0x2e260f08133143d 0x26625c5c13305e1)) (q (w 0x5140b58177125e 0x4b43434b8d84c2 0x2e3e5918a54825b 0x41408583d3015d) (w 0x4cc0ef82e8820b 0x25d616489748217 0x10425c8c32d097d 0x2b5431989ad0976)))))) (q (q (q (q (q (w 0x2e563ad88849727 0x2ad41238b978192 0xefc45a4b99840a 0x2e6e0108860916b) (w 0x28f414688fd131d 0x1d1a47ec0eb08b6 0x1d1e034837d03ae 0xbb417581e10279)) (q (w 0x263e0a18145059a 0x23e16282e7011d 0x263a085c2c50215 0x1bda4c7c1e11716) (w 0xbb25c5c6d901c6 0x42c09988ff91fe 0x2cfe0348b3e973b 0x1a32470c13311c1))) (q (q (w 0x46c034869301c6 0x51440d4b9f823e 0x2e8e03485bc9743 0x1f2a5d2c1890db1) (w 0xcb449c47cb83fa 0x7f44cc84bf05ee 0x2d2249cc2631166 0x1c4a5d3c103084a)) (q (w 0x264c51747138e52 0x18cc47285009327 0x10541f948e58a3a 0x147451a43f387da) (w 0x2ea62568712882b 0x2a2e3fe8a8b0a5d 0x23bc1778ba70011 0x2a2c190856e974f)))) (q (q (q (w 0x9240b5894a9517 0x5024a5ca37048e 0xdec45a4bab839a 0x1cbc39a866506f2) (w 0x22d6256872915be 0x68c0d480a9174d 0x2bf45588885051a 0x1ec257ec2b7040a)) (q (w 0x1ec6034887103ae 0x1b4a5d3c1af03c9 0x13ba5d6c6b301ae 0x228c5b64b5796ae) (w 0x16d42f387cc9147 0x2dc41168932975f 0x1abc3a386869763 0x230452a47478d42))) (q (q (w 0x2ed611188b29767 0x56a3fac4ad0fe9 0x1d3c5b94bb78056 0xf65bf869d007a) (w 0x4cc085898f11fd 0x263e2568b3891ff 0x846459821114a9 0x1d1e23e88ff0e8d)) (q (w 0x1a7401e80d5175d 0xf635086af0e8e 0x1d1e34d84cf0061 0x281a47fc80b0dad) (w 0x340174b398a16 0x53c0e88169038a 0x172428a85a70282 0x1fd426b853f05e6))))) (q (q (q (q (w 0x19942ea83ff0802 0x170433f87130c8a 0x1ab412684ad0e52 0x9740a4819504c6) (w 0xf4006c6af04c2 0x1ca432287f4805f 0x2c840b4c6ad007b 0xbc16489750d0e)) (q (w 0x199c4cf8a4485e7 0x52c3d881c507ea 0x5a41be806914aa 0x7243438b7105e6) (w 0xbb417589750246 0x1a1a017c02f0592 0x524470803d807a 0x97413182610d5a))) (q (q (w 0x624141402f805e 0x2c42d1824703ce 0x3545bf88f50b82 0xbce350802f0d3a) (w 0x7e60fc8b170bb5 0x16ec049829d023a 0x23d43a588a5131a 0x2dfc11884f30312)) (q (w 0x1a84017869d01aa 0x7440ab89e6853b 0x7b40358b170282 0x16ec452811d0126) (w 0x1aac47a874b0312 0x9840a48195053a 0x1a7406a82f304ba 0xbe01786a116fe)))) (q (q (q (w 0xa7630c87150d71 0x91c5cc8ac50f4d 0x98c102892f0f5a 0x1a74224881885e7) (w 0x24cc3388293056a 0xbcc49c8b8d0e52 0xbce01786af0d5a 0x5222edc4cf0ce9)) (q (w 0x8143e587ad1742 0xbb4099803c8ccf 0x176a01ec02f056a 0x112433386ab0a16) (w 0x14d4017803d0d3a 0x3600682f30d5e 0x248201ec7670385 0x2e9c0d188ef0206))) (q (q (w 0xbb409e8a3703ca 0xfd439842f3856e 0xadc1768123148a 0xdf40b4802f001a) (w 0x11f434382f302ee 0x5a6017800d146e 0x77c0f087cb0291 0x340178a3702d2)) (q (w 0x75c1be88b682d3 0xadc57e880f099a 0x98412e814904c6 0xbce0b4800d005e) (w 0x20d4333ca4f1751 0x8fc2fa80ef0012 0x1a9c1458921137e 0x1aac4078a610352))))))))) (q (q (q (q (q (q (q (q (w 0x238434e8b7f15fa 0x52435682f30d0e 0x93412e826304c2 0x11f400682b702d2) (w 0x5ac52a400d805e 0x5a61788903005f 0xbce4cc8bb10a99 0x24323b3c9a50d39)) (q (w 0xcac01c47b18746 0x2992195c081010e 0x11cc1a747f586aa 0x11ce23c8b60869f) (w 0x221a23cc0a31519 0x16243a4488783fa 0x135e2bd84d6916f 0x2dea018c5810061))) (q (q (w 0x1174424490d96fa 0x11d623a87269093 0x2662393ca030ca1 0xafc47e499984c6) (w 0x109e213828e91fb 0x145a23bc47716bd 0x15e45ab45178b06 0x24b62c4892c933f)) (q (w 0x22aa424c5231091 0x15ec47845858b0a 0xac45c681489157 0x26965b8802e91e3) (w 0x29c2501c02f0291 0x280a530c2c316e2 0x68c0c84a03858e 0x292e0f08a4a94cb)))) (q (q (q (w 0x524538c25d15c5 0x15b41498972951b 0x1c4c28484cd09a6 0x1c4439a814f0062) (w 0x1ca42e086450b46 0x1c1437d818913ce 0x2b1600686a892e7 0x157a571c50b0d5d)) (q (w 0x1abc267891f01f6 0x1d045718b850d3a 0x1aac39485c10ce2 0x188c35340fb8d5a) (w 0x4dc09c80fa8c47 0x234a48fc123158a 0xb8c1234b5781d6 0x2c43508205051a))) (q (q (w 0xb8c572811e85c7 0x16ec5c280cf01aa 0x4dc09c874b0d3a 0xb8e091891f158a) (w 0x203c49081a916c9 0x16ec5c24b5f856e 0x2d7c5b0c0cf0e96 0x2b1409c81230f96)) (q (w 0x2e8c3464b6585c6 0x16ec5c38b8496e7 0x4e45b28b7d8e96 0x2d960918ac5026e) (w 0xa340298afd0321 0xadc57ec2051562 0x2b1409b813916fa 0xb8e171812316ca))))) (q (q (q (q (w 0x18245c2c43514ad 0x1a4c4af8819120a 0x1a7403480d70d36 0x1ca433885bd11ea) (w 0x24cc12482930162 0x24e42558b8d02e2 0x4dc131812305e6 0xbce56282e30272)) (q (w 0x236646c8bb11765 0x4dc09182f316f9 0x252a179cac50272 0x2cb40c8820314ee) (w 0x2d8415b8921051a 0x2b1417981390246 0x48c5be82e304c6 0xbce5628139026e))) (q (q (w 0x2df253bc2631731 0x29dc09c81370246 0xbce1718ac505e6 0xc253bc0d50d39) (w 0x240a39dc4cf0e76 0x22224d2c2f1134a 0x1a725b0c6731462 0x1abc28586a10c46)) (q (w 0x1adc22186728c47 0x1bbc37686e71362 0x110c35946e78526 0x238c4ce4b7d8da6) (w 0x1bd454e86d70726 0x1aba471c6bf0e06 0x126c1fa86ab1112 0x1aba54ec2ed049a)))) (q (q (q (w 0x125a5c3c3771156 0x16c63cb845f0b62 0x7243568b871539 0xbcc00686a905de) (w 0x2e36221869c953b 0x1ab435386ab0ce6 0xa4c15a8b998d5e 0x4944e14a9d953a)) (q (w 0x1bdc36089c380d2 0x270c35e4ba18d36 0x267a4e1c6970de6 0xfdc14f849b06ee) (w 0x22245b083f50d42 0x1a9435586af053f 0xbbc12681c90d5a 0x1aa454e82f305da))) (q (q (w 0x267e3948645001a 0xb04162867d02d1 0xa4c1798a9d1732 0x26c43114169933e) (w 0x1abc1268b608c47 0x238a5b0c2f10cfb 0x1aac37386231362 0xbcc4cf81691496)) (q (w 0x20dc07d4169953a 0x68c43480eb01f7 0xbb4177826103ca 0x3ea0b4c16905e6) (w 0x23ea07dc169056a 0xbcc07d8a4b132a 0x5a615a89aa81f7 0x724357829f0d49)))))) (q (q (q (q (q (w 0x191417682ef049a 0x269214fc6ad0e52 0xa4c33e82f301f6 0x3ec56286ad053e) (w 0x84c25b40fb85e6 0x104c29e83b30292 0x10d424b886b07ea 0x199428586730abe)) (q (w 0x6ac14987290ce2 0x23ec1498b610d5e 0xbcc07d8a4b158a 0x23c207dc6ab0d5a) (w 0x5dc4cc429f8356 0x2e741664623828a 0xa7c0d58903176a 0x98c178862312ee))) (q (q (w 0xbc207dc0fb05e6 0xbb415b8a71005e 0xbb43bd80fb05e6 0x1bea017c2f301f6) (w 0x1ff42b746678cce 0x14bc4c9467d892e 0x199c297c67d08ba 0x34017824d05de)) (q (w 0x1dec17980fb14e2 0xbe07d802f04c2 0x25dc17882b71405 0x3ec538802f04c6) (w 0x68c510402f85e6 0x2e1c24d40fb9562 0x2bea33ecba907ea 0x19f438184cf0942)))) (q (q (q (w 0x1ca4322818913ce 0x1a84250c89d0c7e 0x93407d86670392 0xbc17982ef05da) (w 0x202c36a40fb801a 0x202c39d86d88ccf 0x22f40f388ff0392 0xbc170895b02d6)) (q (w 0x22ca33ec0fb0526 0xb840d5814903fe 0x19f633e802f01f6 0x19f41788a970d41) (w 0x1d92373c0fb05e6 0x3425086fb148e 0xbc437386af049a 0x12e2250c2f30cfa))) (q (q (w 0x202c0c482810ebe 0x1ca433884b9899e 0x228a3afc89d0bce 0x2a5c1308149058a) (w 0x1dec3af86ae8ef7 0x13cc11881d1039a 0xbcc17888530526 0x1b9c250802f01f6)) (q (w 0x204c00d40fb8cfa 0x216c473401b8936 0x26b417d886b089e 0x79c333878710c6) (w 0xbc178816b117a 0x9841768293056e 0x128600682f301f6 0xadc55887d705dd))))) (q (q (q (q (w 0x77c4b9466794e2 0x1bec36a8149148e 0x128433386a08cfb 0x1b9e17980fb005e) (w 0x1e1c1fa872b1675 0x77c2bb87910ea6 0x14240e4824d0292 0x199c177867d1326)) (q (w 0xbc2798a710942 0x3ec1768231001a 0x128452986e705e6 0xbe07d82f314e2) (w 0x3ee01886470e45 0xbce36883fb0da9 0x1aaa000c00103ed 0x14fc0fbc6af0a16))) (q (q (w 0x12863948665095a 0x1a520fbc1f70e69 0x2062323cb6916ea 0x1bba333c905170a) (w 0x1bf233ec6fd07f6 0x1a62373c6fb0e76 0x272c3a3472b9396 0x4e439486450e56)) (q (w 0x1b9e091800d0dce 0xc2395c1c905ce 0x19140e486af099e 0x1bf239dc6ad0e52) (w 0x281a3a3c6f91672 0x4e40eb869b144a 0x19c4373800d0e8e 0x75c34c47478e52)))) (q (q (q (w 0xa4c3a386fb0272 0x1b9e00686e705d6 0x1cee39d891f1531 0x1cec10287cb1035) (w 0x1b9e37382f08e77 0x1d1e52a816b0421 0xbb43a381451769 0xc0a373c6e70e56)) (q (w 0x1cec37346138c26 0x1b9c12684a08dcf 0x2a945be46e78d5a 0x1cae2af85630a12) (w 0x12e4395813313c1 0x73417882eb0526 0x133c01887610392 0x168c11886af09e6))) (q (q (w 0x1ca433886450b82 0x12e6373873b005e 0x126c395c4cf0df9 0xc427883f506ee) (w 0x1ca432284ad1752 0xb9c0e4824d001a 0x1cec350475f8972 0x1de03b87508e77)) (q (w 0x4cc50a86f10d2a 0x19243b347618246 0x1dc34447618ec2 0x4e409b82a30d72) (w 0x133c09187610cce 0x192203bc3f5120a 0x126c1498819135e 0x1424552807705de))))))) (q (q (q (q (q (q (w 0xfd41bb84ed0a7e 0x167c3a086650ce2 0x17043948ba9120a 0xbc267873b15d6) (w 0x98412e824d0dce 0x1abc256875f0972 0x2dc43a340778d5a 0x12e60f3866284bb)) (q (w 0x10aa333c9010ab9 0x35413f46e78746 0x2a023afc2a30e77 0x17d454547618886) (w 0x136c4e98ad7047e 0x203c560814312aa 0xadc3e58b5f1056 0x1dee01886f48ecf))) (q (q (w 0x2bf403b8767005d 0x2292409c077056e 0x1b540f380d50312 0x25d409c88b30d76) (w 0xb9c3a3825d028a 0x77c3ff425d801a 0x72436a81490ea6 0xb842e085d50a5e)) (q (w 0x974538874704c2 0x976409800d00ee 0x29aa297c96d0f11 0x2d9453d47538e22) (w 0x22ca12ec07704ba 0x79c45f485391e6 0x142455285030de2 0x19fc2d1871f0a7e)))) (q (q (q (w 0x1b5437d87110b82 0x24c10b81f890d7 0x79c40586a09147 0xbb4178829310a6) (w 0x1e2424c48bd9026 0x24543c38797080e 0x3445e824d10d6 0xb8c12e8813005e)) (q (w 0x23e441b402f80ee 0x976487830280ef 0x1b5a07dc4cd01f5 0x133440142e385e6) (w 0x204e1638b0085e7 0x126417786030ae1 0x2472301c4650592 0x21ae1d3897b040e))) (q (q (w 0x4fa1d2c0c30749 0x22f6044808500ba 0x238e3578b250d45 0x1abc355850b0e45) (w 0x11f452787290cca 0x814443881a91e3 0x81442688609037 0x23c4443cb97109b)) (q (w 0x1b4c59286dc91e3 0x1a82479c8b50c1e 0x238e01788f111c6 0x238a478c3771655) (w 0x213a471c02f16f6 0x157247dc2030186 0x14e41ff86af099e 0x7dc32286710a76))))) (q (q (q (q (w 0x23d20fbc7290942 0x213c058881b019e 0xbc0fb820516f6 0x10bc39f842a8943) (w 0x23cc21a83a310d6 0x13cc23e802f0e5e 0x2dec25088e303ee 0xf4428241f7805e)) (q (w 0x24a44d389708abb 0x135c496860d08fe 0x1ca42cf85f70ce2 0x12b43518aeb0536) (w 0xffc20086a10d5e 0x7de01784a103ee 0xae2250c0e912d5 0x1a8a39fc28f057a))) (q (q (w 0x63415c481b805e 0xc144f842b98e7e 0x172e2e582dc8e7f 0x10c41c784350c61) (w 0x13cc41246318866 0x96c12c8a6890d7 0x22dc342837911c7 0x2cdc2fb86450eae)) (q (w 0x1cd23abc1d50e52 0x1d5c1ff88b50a1a 0x155c0ea898f06f6 0xbc5bd881b03ee) (w 0x1d5e1ce850483ef 0x10ba40dc12f16b9 0x7dc35648b588b6 0x23ce14b859a83ef)))) (q (q (q (w 0x2c7a47fc207129d 0x38c35049018726 0x81c3ad8506920b 0x243e18884a68eb7) (w 0x141a48ec2271369 0x2a1248fc0a70152 0x21040dc494f92a2 0xb742fc85fd0f4a)) (q (w 0x7542ba82a9099e 0x194428d8b268373 0x1bac24f81b88a37 0x19420dcc47b0d6e) (w 0x22e41ad45fd9022 0x1bae32882fb1292 0x92a420c0051269 0x22c43758841050e))) (q (q (w 0x10941cd802b0612 0x10241f68aa707e2 0x1bae3288969018a 0xf1c45748418f82) (w 0xc245a68861075e 0x10241f683f10056 0x143758841018a 0xce430446eb8ca2)) (q (w 0x19442f884309083 0x1b444e286b68be3 0x11443cc847b160a 0x17c423dc435089e) (w 0x17c632888790f2e 0x1944131872711b1 0x10c41b584928d6f 0x1a8c0dc84510da3)))))) (q (q (q (q (q (w 0x17f43cc81230d6e 0x17c44af86090a36 0x19422f8c6510dd6 0x24e435146d18da2) (w 0x24dc17d81b90976 0x1e64368844b08a2 0x18242fe851b0246 0xc2f887d912be)) (q (w 0x10c20dcc6eb0ca2 0xc2417d85af089a 0x10241f683f10736 0x1bac32881b9018a) (w 0x10244d041b98f82 0x19440dc8309818a 0x15c428480fa8373 0xf0c1d640fb8ade))) (q (q (w 0x16be09b86028a37 0x20d22f8ca911569 0x180e4b480c50746 0x1b4619c89ed06e9) (w 0x1b42375c8330ca1 0x180c00286eb0702 0x31418583f10ca2 0xe6c49146d192d2)) (q (w 0x194441988a907e2 0x271c3b3813a8e4f 0xd5c24c843101d6 0x1c9c17c880306ba) (w 0x3140dc8651089e 0x1b46368860312d2 0x70c38084c109f9 0x12b42ba87650e72)))) (q (q (q (w 0x199433d866b0baa 0x289450544c18fee 0x19ec26081d70d2e 0x79c35687f70cca) (w 0x19c539824b049a 0xce44e38375105a 0x180c0dc86eb0702 0x20d41c786510da2)) (q (w 0x31418583f107ea 0x20d20dcc9cd12d2 0x130600289dd075e 0x15d60dc875b0191) (w 0x1e5c1ba8a090925 0x1f0c21883a1009e 0x2423d833f0ca2 0x6e4328884d0eb6))) (q (q (w 0x6e4004447b8aea 0x231c08482fa8aeb 0x10ac227844d0896 0x6e4328823f0f66) (w 0x4261d1850711fe 0x2074004844d0f85 0x23fc0dc86510212 0x1d5a084c47b0746)) (q (w 0x147c457447b8a46 0x42608489cc8a47 0xe043cb839d1039 0xb2e1658a2e8c07) (w 0x19ae00380ef13e5 0xe7e40f839f1039 0x10ac1cd83e501fd 0xda421546d18ca2))))) (q (q (q (q (w 0xe7e19c839e86d3 0xe7c4db844d0dd5 0x19442ba80c3074a 0x2092061c9cd12d2) (w 0xe7e368843101de 0x113c00381b9067e 0x25a408480c30ca2 0x4240dc839e874b)) (q (w 0x30c19f800712d2 0x12f401b8330873f 0xb343a382ea897b 0x6406986128aeb) (w 0x18ec3b781191176 0x196c32b86550e82 0x1a6c24f84fd03ae 0xc2069c6c10e02))) (q (q (w 0x167c2c7869703ae 0x206433886770cf6 0x1bfa069c0d3099e 0x79c06987030b4a) (w 0x15d414782910526 0x12f40a2814304c2 0x19c028806f0276 0xfac1ba838f142e)) (q (w 0x126c18783050246 0x19443cb82fb1066 0x30c1ea81090372 0x34e4b480b1086a) (w 0x1bc09d89390d6d 0x17f418284bb06ea 0x10243cb82fb107e 0xcfc1d2810901a6)))) (q (q (q (w 0x1144225844d0186 0x30e4b48651073e 0x112c061881f05f5 0x25a4328839f089a) (w 0x101c4b640c3939a 0x6cc3fe887a81a7 0x426227886d028e 0x2b5a08cc39b0f2d)) (q (w 0x20ca0dcc2b70bea 0x284519430f8672 0xe961878650873f 0x1c8c332867b09ed) (w 0x1ab435786ab0a16 0xfd41d2842b071e 0x3ea1d2c6511162 0x4dc08086a30ec6))) (q (q (w 0x194413880f111d6 0x3ac0dc813a81e3 0x1ab407886a112c6 0xf8c1ba804f0322) (w 0x20cc4db842b0862 0xe940848499061e 0x3c632883f51162 0x30c217839f07d9)) (q (w 0x194407884928187 0x1bac1b440f192d2 0x46432880f10702 0x3c64b4865101e2) (w 0x273207dc33f0cd5 0xc3c06140f181e2 0x3c41d1842b0ca2 0x30e42189cd12d2)))))))) (q (q (q (q (q (q (q (w 0x1e22078c42306e9 0x2a844224101860a 0x1a7409886868213 0x2240d680648263) (w 0xaa440c41ad8106 0x1ac43e686c28373 0xda624f8892861f 0x17aa1cfc7c50d41)) (q (w 0x1e1a135c51d04d6 0xf4445743a59066 0x27e04f80ae87a3 0xfc2211c7e90d89) (w 0x1072012c0250042 0x189425ec0c301c6 0x30c3a544f78e2a 0x4b609686a88aeb))) (q (q (w 0x175a2d2cb7b0d51 0x30c49445f58126 0x1946061872e8bfb 0x2b1a32bcb890291) (w 0x1e7a32dc0c3168a 0x1aa2335c0c302aa 0x4ac3434677825e 0xa8c06c865a8cf7)) (q (w 0x1ade1c6849a8cb7 0x1ca2334c0a30cd1 0x4dc58a46d18186 0x9a44238a1e8dd7) (w 0x1c9e2c087028dff 0x15b2394c1270d39 0x49c35d456d8362 0x46a397c81b0dbe)))) (q (q (q (w 0xa0a2f0c0c30bc2 0x160437a47398efe 0x1ade09c86b68e8f 0x5243a5c1e1143d) (w 0x1ca639486a28eaf 0x2bca393c57b0e4d 0x554345475b8efa 0x1d9e57f8a328ecb)) (q (w 0xfba2aec3c50ab9 0x1d6c40c43ef871e 0xbb442a885c8eb7 0x1674406476f85de) (w 0x2cd434f80c30cfe 0x1b14211880c8efb 0x30c33f859d0efa 0x161c2bd86fc8efb))) (q (q (w 0x19fe061867e8f33 0xadc517899314c5 0xadc4478ad68f3f 0x1f16061888a8f83) (w 0x2ac23e6c8391569 0x198a3f4c95900a6 0x17b2331c7610fe6 0x46a2f6c27f0fe6)) (q (w 0x30c08f411b8186 0x121e0618486823f 0x48208ec0c30239 0x30c20f41218186) (w 0x1076061841c883f 0x122220dc0c30835 0x30c24244898186 0xf7e06183de890b))))) (q (q (q (q (w 0xf721f0c0c307c1 0x30c21043dd8186 0x1d8606187728843 0x17422dec0c30b79) (w 0x30c38d45d18186 0x1dce06188708e37 0x18623f9c0c31111 0x30c45346198186)) (q (w 0x170606185c08fef 0x15da401c0c31139 0x30c45245778186 0x206e06188f4901b) (w 0x2672398c0c30e61 0x30c399481d8186 0x209606189428e67 0x1cd22d0c0c30b41))) (q (q (w 0x30c33a47358186 0x210e0618acc8ceb 0x233a339c0c30ce5 0x30c56348478186) (w 0x1616061858490ab 0x202a42ec0c315bd 0x30c455480b8186 0x21c60618b2490db)) (q (w 0x23b233cc0c30cf1 0x30c0a648798186 0x145e0618516829b 0x279a2a1c0c30a85) (w 0x30c1eb48898186 0x1e8606187a087af 0x26321a2c0c30689 0x30c3a1488b8186)))) (q (q (q (w 0x223e0618b548e87 0x2d6244ec0c3166d 0x30c01e48a58186 0x36061800c807b) (w 0x176a453c0c31751 0x30c14e45db8186 0x22ae0618b9e853b 0xba389c0c30e25)) (q (w 0x30c0fb402f8186 0x122e061848a83ef 0x1e72467c0c3131d 0x30c5a1479d8186) (w 0x23b60618b7291b3 0xf7a061c0c30c61 0xac55943df8c3e 0x23d6114894c8c63))) (q (q (w 0x1b3a491c51f02f5 0x24a637286b50ebe 0x2b8249acb330925 0x106a4a1c11b0e2a) (w 0x1a4348494d8666 0xe141e887968d23 0x97c528854e87a3 0x25a615b829e92b7)) (q (w 0x13ba386c70d0239 0x18bc322848906a2 0x3144d0496b86f2 0x25ee21a881892e7) (w 0x4724c6c9eb097d 0x1d3408f498f81aa 0x3224cac0690e9b 0x18124cec003000e)))))) (q (q (q (q (q (w 0x7024cfc3b70132 0x57c4ec49a182be 0x70c0488045002e 0x175408f811d038a) (w 0xb7c16e821b0e82 0x17545a340458c02 0x1de424249a58c02 0x12162c183fb0aea)) (q (w 0x1702087c07d021d 0xba090c1210e82 0x6c400d4583948a 0x1804338892c9357) (w 0x15fc14d85c10da2 0x26be3d28802925b 0x12c08683cf0449 0x39c003828f051a))) (q (q (w 0x26c60c4880c844b 0x2bb24dac2a915e5 0x75c38549b78b3a 0x19be337884e8e17) (w 0x25ea4e2c9870db9 0x694439497b8526 0x21844338959048e 0x1fd41ba41a5840a)) (q (w 0x18ca439c48f0feb 0x1f124a9c8e512a6 0x187c1ed49cb8726 0x38c06b8774939b) (w 0x27661c984208eeb 0x10824f3c5890d45 0x28643e844218c4a 0x6840cd82808c4b)))) (q (q (q (w 0x108e59a84228337 0x24924f6c44f0d4d 0x1a408e49258da2 0x27ce1c9841c93e3) (w 0x15ba501c0670b79 0x1dfc1404a078f46 0xb6c36885f6942b 0xa744a186d2943f)) (q (w 0x250e2a388b2853b 0x288627c86550cfd 0x28662948a190a9d 0xbc2523c59f0aed) (w 0x110c32d4a518272 0x110e22188788cb7 0x249243cc61f07c1 0x27944014a5383aa))) (q (q (w 0x292c4098a8c93cb 0x10ec2434a638272 0x29c615a828e94d3 0x78a53dc22914fd) (w 0x46a0f1c145028e 0x99c1754a7f819e 0x2a1632085769503 0x2282491c9ad1245)) (q (w 0x2286267857b0da2 0x114e22982f9120d 0x1222483c0ab041d 0x6a440749ad86fa) (w 0x28a43124a8b8c4a 0x1e5a546c1a3035e 0x2a46249856f0a4e 0x2a5e0a38529145d))))) (q (q (q (q (w 0xf1421280a90755 0x2b2c29c89e28153 0x18ac2f180bd127a 0xe4c31386550c3a) (w 0x71c0c489e08c4f 0x10c302462b838a 0x20744618095076a 0x4740088629068a)) (q (w 0x35440d85750b76 0xc5e2d08651062e 0x10400881850fbd 0x16ec40d811d0502) (w 0x10640185e70aea 0x6161778a2b05d9 0xed62be84490b41 0x123c3c4848d0661))) (q (q (w 0xf7e1ef85748893 0x19d2247c35f020d 0x2c5439346058a16 0x10ba461c49908ca) (w 0x20fa4f1c42b1472 0x1a0a4f5c9eb15d2 0x279c4014127824e 0x132e54284ca8d07)) (q (w 0x28ae36b82550d9d 0xbaa456c8ad0b81 0x7c44064a3984da 0x2a660ea81c0950b) (w 0x98c4bb829f05e1 0x1d7e3bf875e853f 0x1e823bfc57b0ae9 0x19254ec06903ae)))) (q (q (q (w 0x22e044808b008e 0x83a1a9c3531235 0xa3453281911486 0x1a401e491b851e) (w 0x2a9e0538b409543 0x2ace17682210309 0x174203fc07f021d 0x1f9c219410f80d2)) (q (w 0xf9408447e78862 0x3241b788b09583 0x1e642de436f8042 0x19c058836f1163) (w 0x12ec51b81090246 0x80c10286ff02ee 0x24e21b7ca45047e 0x2abc039804f1242))) (q (q (w 0xdbc0a489550346 0x8fc01081fd040a 0x1cc027886886df 0x5244aa81a3155e) (w 0x2b1611f802103fa 0x1c64039804f1241 0x22c2039ca3b155e 0x1cc14f81231576)) (q (w 0xdbc56280670162 0x16f2039c2030042 0x14c21b7c0670162 0x265c25f82f7065a) (w 0x206a298c1fd040a 0x279c40d4719819e 0x25dc55787d29163 0x81415b8a371236))))))) (q (q (q (q (q (q (w 0xbc23e9c1fd0406 0x48c09685a5155e 0x2b1e59883ca958b 0xeb41e1c3c30a9d) (w 0x1e6440d4acb9536 0x10bc0678ac50162 0x81410181fd1596 0x8fc3db80c5158e)) (q (w 0x29940448686958f 0xf2c2b4842706d6 0x33c034842f0866 0x114c1d6881b0b7a) (w 0x1f4c47e813f13ce 0x80c1028ac5158e 0x31411f8a730162 0x208a044c7b7003a))) (q (q (w 0x283c278445383aa 0x279c39083650956 0x22c43ba86dc86cb 0xa4c042870705ba) (w 0x12fc2ab857102ee 0xd6420885531292 0xbd417c835506ae 0xd941bb83750682)) (q (w 0x15dc2cf85c10c02 0x744f385750ef2 0x3140148089158a 0x2c411f87b714e6) (w 0x195458f4365840a 0x1ba437883930cfe 0x3140f383650df2 0x1edc4f382050112)))) (q (q (q (w 0x1aa42c3800c8113 0x137a044c08906cb 0x15c42158357035e 0x270c4c386928dd3) (w 0x1d0430e80690d4a 0x1c3c2e0867f0b7a 0x1be609c812307ea 0x1a6c3608069165d)) (q (w 0x228438086ef0dee 0xa4c37c854f0a12 0x1be609c8123056a 0x12ec37c8827085d) (w 0x5244cc8acb050e 0x290c51b82eb05e2 0x8fc06280b103ce 0x1edc044820303fa))) (q (q (w 0x188c29846f9840a 0x188e37c823f040a 0x21ec22788090dd1 0x81404482030c46) (w 0x1be44b487b7018a 0x188c079891a8c47 0x1be44b48977026e 0x2240fe8203040a)) (q (w 0x23ac09a8b288c47 0x279c52346e99352 0x1c064f389fa8df3 0x16f40dd85190991) (w 0xddc4f386830c7e 0x48c58a87288e43 0x279c27583770e42 0x1be637c8701099e))))) (q (q (q (q (w 0x1c0604281a70321 0x29cc05886f90d5d 0x12ac3db86230052 0x8fc0448205132e) (w 0x26444c546f983fa 0x26444b047218f0e 0x11841a047d38f2e 0x271436d4809889e)) (q (w 0x72433c86e11047 0xaf42a2814902fe 0x15c42b5861d0526 0x182442083570cfe) (w 0xdd4404849307ea 0x279c39081230fa6 0x118415e89fe82ff 0x8140bf86f88a8b))) (q (q (w 0x29cc12180b103fa 0x224014801d018a 0x2263db8623047e 0x2ab20bfc4050191) (w 0x282c379462381ce 0x35c50586bc8de7 0x1a0c40d86530de6 0x279c2ba46bd93ce)) (q (w 0x13ec1c986f28df3 0x22c61e383ae8de7 0x1b92112c4690449 0x22c42a7446983aa) (w 0x10345a9491b9306 0x25a655d854e92c3 0x1740be81770101 0x1cbc3aa80e7155a)))) (q (q (q (w 0x2043aa49998246 0x6f427840818246 0x16f43228639094e 0x270e17e86d10cfe) (w 0x271607780e70c91 0x25a455d8b31092d 0x12c082872893ff 0x2240fe82030512)) (q (w 0xa2611f812305da 0xa3c07387210e5d 0x80c4ff4a0f8246 0x27fe0448003047e) (w 0xbb41448a0f158a 0xa26091823f0112 0x27fc3aa806f1331 0x8fc0fe8205132e))) (q (q (w 0xa2414281230112 0x266415f87289333 0x248414f49998512 0xa2414282871332) (w 0xdb406442898246 0x25a455d89351536 0x1ecc4e787e686db 0x1e64006881b0f92)) (q (w 0xa1414382b506da 0x1cc14480030162 0x8fc10282030112 0x5dc298407383fa) (w 0x8144cb807305d6 0x4f2039c1fd047e 0xbb451b87d70c46 0x89409e436d856e)))))) (q (q (q (q (q (w 0xdb40bb8a4502fe 0xadc1768a370006 0x1e242278894844b 0x89455d8a910192) (w 0x1cc15b8a37155e 0xc0fe8203040a 0xae2039c23f0112 0x2a7c25d83230fea)) (q (w 0x1e8c23386bc844b 0x153c2848553044a 0x43421886bc8573 0x33c147804b00ae) (w 0x2342025c9e71036 0x12a1b6c00301de 0x149c15c80b1015e 0x2c40f3854f0a12))) (q (q (w 0x7f411f80730512 0x12e1018089040a 0xd6a15cc3e70619 0xcec15c837506ba) (w 0xc025817f05ea 0xdd2025c2030112 0xcec15c805906be 0xae6001817f05ea)) (q (w 0x14244a2836d0d79 0xafc05882b90a9e 0x79c0258285050e 0x8fc04480730512) (w 0x2c450182050406 0x12e03989e70512 0x1cc4f3828906dd 0x232c5608430850f)))) (q (q (q (w 0xc07780fb0f66 0x22040bf81088573 0x5fc1c188bc857f 0x22f20bfc0031576) (w 0xddc4e1435b8926 0x2c40bf83eb06b6 0x246c4f389970956 0x5fe00182bf0192)) (q (w 0x16f403489fb0d35 0x191415c817f0e0e 0x5dc25d817d0da2 0x22405882030a62) (w 0x265c25589e70512 0x81403981fd047e 0x27ea025c2870096 0x922039c6af03aa))) (q (q (w 0x8140a482651636 0x22044c04b03fa 0x16ec3a8417d88f2 0xf241d6417f8aea) (w 0x1c14096810e8407 0x202c36a410f8d2a 0xe2c58a4287801a 0x2192144c45f026a)) (q (w 0xa2424b8499081a 0xae609a828991d6 0x46a15fc43b07ad 0xc54275435b8e82) (w 0xadc14f435d8622 0x29cc439429f92ee 0x24e43fc8bb711de 0x25540a1829f10d2))))) (q (q (q (q (w 0x35440d429f84c6 0x4cc1afc6d50d76 0xd7a1b6c1230272 0xbc40918b890272) (w 0xdbe0c4888886bf 0x22aa1d6c6d50e0a 0x10bc2ba84678b76 0x123455d80a1014a)) (q (w 0x48c2c1835f075a 0x1fe445982f102e2 0x2c4006802f04c6 0x9e12180270296) (w 0x245a121c7050ba1 0x25dc1788b8f0356 0xd7e57b82631496 0xeb636a829315a1))) (q (q (w 0x2c4006836d06bd 0x14744c9435f805e 0x14c60c4899486db 0x48c00686d50d2a) (w 0x18622c1c9330392 0x14c434446238ebe 0x48c47681230c46 0x2e944ca869a8a63)) (q (w 0x79c05885308c47 0x160c298c623026e 0x7245b88a5506da 0x2bdc05882631266) (w 0x48c013835f005e 0x62439c811a8b07 0x2c429889e116ee 0x14c609b812303ce)))) (q (q (q (w 0x12344208a670861 0x147431988e512d2 0xbc13181370a62 0x192440c45318146) (w 0x2e3c29882868d7b 0x79c13185830526 0x9c1af802f15ee 0x1bf4395866c850f)) (q (w 0x2bdc0f3800d075a 0x28021d6c02f0526 0x14c64d78561086a 0xeb4298880b0db1) (w 0x5dc2a68ad50a12 0x240c37f8293171e 0xd7c143897705e2 0x98c0138af703ce))) (q (q (w 0x2b940e34027805e 0x9f4143c5e90f22 0x7021afc9e10312 0x2b4c2e641c18312) (w 0xd7c35083ad8382 0x1a02298c13906bf 0xa4c29882f102d6 0x1aba298c1e70296)) (q (w 0x1a8434e83ad0546 0x24cc4bb81c9026e 0x160c11185308b07 0x91c0f382490296) (w 0x14c6013802f04c6 0x6245bb828704f5 0xb244bb427b875a 0x7241b74287826e)))))))))) (q (q (q (q (q (q (w 0x52c13d82931266 0x9c124824703ce 0xbc298828704c6 0xbc40b58902804f) (w 0x298c01386a084f7 0x292c4bf40278a62 0xa1e131897705e2 0x3600680270d51)) (q (w 0x98c09c885305e1 0x298c393402786ca 0x161c354436f8f7a 0x9c1438139075b) (w 0xd7a013c00d06de 0x92412381e70296 0x9240b582eb0526 0x174a143c261004e))) (q (q (w 0x139c325435f88ce 0xccc1af81c116ee 0x184304842f06ce 0x267435080a1014a) (w 0x50c20484911576 0x159c09e81230162 0x251c14982c90ad2 0x5c413d82eb146a)) (q (w 0x9c0a5815902d6 0x186143800d04c2 0xbec55d8a670f15 0x23944a989230822) (w 0xbac1648633065a 0x29540518ad502ee 0x514143806115ee 0x4dc166406184c2)))) (q (q (q (w 0x5140b5827b05d6 0x188a0b5c2610286 0x24cc0e481230af6 0x5140a18137059a) (w 0x1e640b582490162 0x9840138061001a 0x10343cb88c282d7 0x1e640b586ff0f02)) (q (w 0x9840a2800d00c2 0x5ae2c086ac80c3 0x32030c00d00c2 0x2e44319417182d6) (w 0x29840e0c21115aa 0x5c4030802704c6 0x5242948b6a804f 0x15ec01386ae80c3))) (q (q (w 0x354550400d801a 0x206c3a78846804f 0x98624f8a2082e3 0x922017c16b005d) (w 0x98c57b827b8096 0xd7e1318b1a850f 0x28dc0d781a3053d 0x98c025835f1296)) (q (w 0x34017828706ca 0x1cb415b88c0853f 0x98c14f87ad0f96 0xa7e006802f050e) (w 0x2aec4ce80a10fb5 0x1eb412387a70812 0xa1c14f8205156a 0x341b2802f04c6))))) (q (q (q (q (w 0xac0148860801b 0x8e0118b9a8057 0x1b9408e84430b69 0x1c3416d86b50dba) (w 0x2dbc372402f93ce 0x1c1c57287930e86 0x1ca41ba83770e7a 0x15241f88b0b0852)) (q (w 0xa4c15e82bb0be2 0x33c0a58b9513ce 0xac44288df034a 0x140c11581490046) (w 0x814125824702da 0x1c1c572803c8143 0xdd439e8797025a 0x237c0678b0b0852))) (q (q (w 0x8c0158205110a 0x9ba131cab10302 0x28413189730a92 0x92c0b681a5172a) (w 0x81412385030456 0x16e2050c00d109a 0x5b6394811b1556 0x2b940b6871b0dc9)) (q (w 0xdd41bb873d0e0e 0xac0118b490852 0x237c06780b113ce 0x5b63948885040a) (w 0x1e5c4e284750ffd 0xbc1ba83770e7a 0x3bc02a804f07d2 0x1ca40b680090192)))) (q (q (q (w 0x22cc44288df049a 0xa4c0588b9513ce 0xaec46d80cf0286 0x340a382bd040a) (w 0x5140ad8b22805f 0x1b7c0348760834b 0x1cf43cb87070d2a 0x28341f481f706ea)) (q (w 0xb3c394847b110a 0x279c0738055009e 0xbc14980b1001a 0x2844438205034a) (w 0x1ffa131cb950012 0x52c497826503ee 0x1a3a143c7e50b96 0x1c1c0968287132a))) (q (q (w 0xfa41ba873d0f2e 0x52405889e70192 0x14402b888511be 0x98c43381810012) (w 0xbc1498b95001a 0x69610281a50142 0x17ec31083dd0dd9 0x1e5c52786a306b6)) (q (w 0x524394837504ca 0xe3c28480eb0852 0x140c46f8b0b019e 0x81400687d9110a) (w 0x8c0158003172a 0x3141148ab5049a 0xa4c01781a5156a 0x1cb2011c0a10162)))))) (w 0x15c2050286 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,1581239),(7,145141507874825),(13,68009751991583458383241356),(17,133603347882167),(18,118761685377159),(19,2176931996571732779025),(21,1094478076094898345),(24,202318260568112),(26,954875282531164297),(30,216195874005663758),(32,316930786121301579682527002642),(34,15975456864322124513294),(37,1121499123834839191),(48,1139547607875813544),(49,626464157735231702525732356240),(57,1657463209928228929),(59,7121253957702868238369),(63,66498631664601462463430801),(64,67706930240855147390500897),(68,9298280512273448853676),(69,515044718053547161499015979144),(71,58337496888945382551404692),(79,116562393989269),(80,133603213631638),(84,121510397894811),(96,3173083187703512645638),(97,4442347877523953975019148354519062),(101,14362787991),(102,202317388062793),(105,1089994819513278665),(114,1094495670428213395),(120,8154447284910452949134),(125,1089991520709730443),(126,29319550543490297289408561),(127,123709823844564),(128,1139534415615680711),(130,56826155070416369027793036),(132,9298280542512569057480),(133,869295894763380881),(135,1008885487810953238),(139,93702893101279751723859995),(140,1013430327111737553),(141,157232310468630),(142,157232310468622),(143,157232310435854),(144,70370489188366),(147,11806492703664504242205),(150,15033565217),(152,85771571175457),(160,222104838832168),(166,4722929465262350942250),(168,1612355193629237289),(169,213858971246598),(171,234211372496470026),(176,11806479192865622065184),(180,986394433816969373),(181,2031745),(182,41875610968184036472246928797925957688),(183,13423141001),(184,55617339787097661344317466),(189,136905573990569),(190,846779544417419398),(191,576510784042172430),(194,869298094256513184),(205,1414190210337841178),(214,515044717463179285298995609736),(218,8744666513181148037259),(220,1711436584052072477),(224,76473745406944700699934888),(229,222105711312945),(231,102816485294234),(241,12886384817),(251,1116993321895460961),(252,4206100871776380796943),(253,34456525915544701768908806),(257,1089988771729023122),(261,950361788171845811),(264,8929061902373466046632),(274,42041886263636132621472769440740393099),(289,67705158993078919230570510),(302,3173164278885084381190),(304,70376529748018),(309,76473745663669672883962017),(317,9187320823005027131558),(324,1121520013012082833),(334,10552519497145680920598),(338,1842040971433844776),(341,19345063877848428003524636),(342,37478951172067865624117276),(348,136904298438801),(351,38690238350585758451458080),(357,76473560966526660678877340),(369,9150593984536695742522),(377,9335169527060293648493),(384,3210053252989193617426),(388,1121520016703283335),(391,94907539848284712645083162),(395,38689205310399630700445725),(399,118211527385238),(400,995413729243398294),(405,53198934889708114599313542),(414,9335146996416430424203),(418,4722803382066446860314),(419,199018182058061),(423,12765583798204147130397),(425,7564079388915934544008),(430,1657395038864875591),(436,199019994177610),(438,1139547611231387825),(447,3542153209056254820368),(453,123709286916241),(463,1135009371148263485),(466,1139534415212937376),(470,1835137),(474,563003285104230429),(478,7627107077052457967525339045756980),(480,921139219441970303187357696050),(481,1121530461929758904),(485,9187577550176570228920),(488,1121520017106198737),(491,38689205310399632579715104),(493,12618090910408166268998),(494,1540279456911474710),(495,576509136654090262),(496,1540278906820018198),(503,972895727079022663),(505,9150593985088197378198),(514,136903762043084),(522,1139547611231355047),(525,1558296054712647754),(526,1558296054712647706),(527,1558296054712582170),(528,1292583126337929242),(529,136352328237113),(531,8154375214670621786268),(546,1837537373954220104),(547,36272091640008664647409713),(548,76473118393306922014220424),(553,202318528774209),(554,121510733349021),(564,138551351017521),(567,9298172442926029996188),(569,190221619183627),(571,856757874586225719177231654945),(572,103366643605651),(578,544988887400505424),(579,12987084341976316444704),(580,12987084341976316379168),(581,38690090776631518031183904),(583,66498631741153310279942292),(592,986399382491603083),(596,196819158614071),(602,1288077325875019790),(603,4612231013912730566708),(604,11585361491348481859613),(606,1558296054712647739),(608,1089990971020722311),(613,70375321452586),(618,14020102025498824507437),(619,1657393389329195085),(635,3394610782212584636438),(648,309520375144662246738926862376),(651,7708187196958688130282974519984208),(652,114362498007115),(653,1089990421198299282),(657,9187573047126296010952),(663,76473487328188397547880663),(667,7627097173532180577965786828046384),(673,70376462303274),(674,1139534414541709485),(680,1121523865061097589),(685,233653469462570),(686,133605495578802),(694,1139544861982433421),(698,3506304),(699,3473536),(706,544971292731113504),(710,213856219643910),(711,13651153631026661179442),(712,216055242899462),(713,213308745809960),(714,34456525915544702910005266),(715,222652312666118),(716,224851335921670),(717,224853617901608),(718,3449143),(719,3481969),(720,576514084792041504),(721,3547451),(722,15033958433),(724,3350797),(725,3514641),(726,3547409),(727,139103321989277),(728,8301976188856250376332),(729,3383583),(733,3514655),(734,70370891841550),(735,85771570872335),(736,3539072),(737,213310893555784),(738,179773641162792),(739,120960977158283),(740,222656742391880),(744,216193674982375438),(746,3547439),(747,34456378341592113233592338),(748,1666430276136091730),(749,70377133736028),(751,2029367051181713702926),(752,2066283055127843782678),(753,3547447),(754,3383611),(755,3416379),(757,1139547611231649980),(758,309521584070553912365539541018),(759,1121520017039032524),(762,34456378341592113233592343),(766,562985691509030944),(768,3547457),(769,1094498418939273366),(770,4722929499351238410332),(771,11806479223652350386217),(772,136904298930380),(773,1288077325875019802),(774,224306009833544),(775,563003285842886688),(776,3173218324833016274950),(777,1837515931799576582),(778,181972664418344),(780,1288061931168702486),(781,2842967),(782,3449175),(783,3514711),(786,8929070911222122463402),(787,104878779481598909382877239),(788,3514715),(789,1360189351711260686),(790,576509136654090295),(792,109413756493959),(793,1139547611231617208),(794,563003285842821152),(795,3023207),(796,3449191),(797,3481959),(798,2974017),(799,3416427),(800,3481963),(801,1824024375511933004),(803,123155772473377),(804,1135030266030686301),(806,111526358554691710335696904),(808,576514084792107040),(809,3416435),(810,3449203),(811,9187347842403029721233),(813,8965694149300729634845),(817,37783396492986988307562525),(819,517290344743221004575411198405677370736680),(820,102266997989527),(821,70372435509262),(823,100617260548239),(825,563016481593065532),(826,576529479565672540),(827,15032918049),(828,576496490458251296),(829,9664208929),(830,9298167937122211668057),(831,3440768),(833,3408064),(834,202318260568129),(840,117657408552975),(859,1013428676904624273),(862,114857251031329094979526716),(872,3383424),(883,1094495670428688586),(884,1121520015696437393),(885,1121520016233603229),(889,111834567520333372242714674),(892,3506368),(895,1121515067424448672),(896,62870636644069923250847880),(899,12886081585),(900,14832836817),(901,20267221009),(903,2064513),(904,136354475090016),(905,576527279736946744),(906,1288079525166710806),(907,708176663915671775896394014742),(908,85220741349398),(910,2031721),(911,3449209),(912,139104932864160),(913,206716307144792),(914,83022926962826),(915,16913465473),(916,12886179873),(917,138553498378336),(918,103366643826860),(919,123158188490785),(920,576514084523606048),(921,70376462270502),(922,8121122904),(923,1013430325634900122),(925,1414163272303001629),(926,14228791441),(927,9335038907827155951770),(928,3547423),(930,166029947174954),(931,136354072633434),(932,1441222253865271328),(933,1121502421430042769),(934,216195874005630990),(937,13208985772636647456806),(938,123158188392481),(939,9187347842403029745809),(940,1094477525801844870),(941,4722929483404963971104),(942,1135043461848178866),(945,9664208945),(946,100065222123536),(947,972895731106365619),(948,1099011912224940214),(949,139104596893867),(950,220455571390504),(951,9150454358654328242320),(952,1139547611231568050),(953,1585320401054203921),(954,7084400972809869197339),(955,1139513522008596634),(956,3514721),(957,13577920650811833794608),(958,1116998272919011378),(959,3506301),(960,76169447916704787734986908),(961,3099395317540793450536),(962,123709890978001),(963,139103322177696),(964,139103322218696),(965,139102919434394),(966,1094495120471548102),(967,1139534415481012378),(968,3481903),(970,1396217593001721878),(971,15101231313),(972,16913268865),(973,777500098112323837167787278395),(974,3247018808625516986390),(975,9335169528157993132214),(976,70372435558414),(977,139103053766856),(978,3416445),(980,1121530459983323305),(981,9150593972441799458873),(983,1139516821147631770),(984,1094495120403849351),(986,139104933011634),(987,842273747645841542),(988,3416411),(989,1139547611231748312),(990,16644833409),(991,1121523865665331384),(992,76472601740338977031028882),(993,120960977617035),(994,576511335945879578),(995,196820702117926),(998,74962366798520776748540039),(999,136351858475181),(1000,8929070911221921120426),(1001,139104932864209),(1002,102816753819802),(1005,102816283836554),(1006,7121280982050149761170),(1007,1918659564040838266886),(1008,234210822807764998),(1009,199025228611682),(1010,38688024574640084572438542),(1011,76170591763467142023053466),(1012,1094478076094898315),(1013,136351925076011),(1014,1523755),(1015,8929066404872709161106),(1016,85222285721734),(1017,563016481593032760),(1018,995409880146993294),(1019,576491542320398358),(1021,1139531116342493384),(1022,1117027414004408500),(1024,990912328639144083),(1025,3408000),(1026,139104060145781),(1027,851282596369686674),(1028,1139534415615582346),(1029,70372771192882),(1030,576493191252230170),(1031,9335169527061367193780),(1032,123709756735648),(1033,1139516820207960209),(1034,1139544860908855483),(1035,1657454966879551568),(1036,208915598639164),(1037,70370891874326),(1038,12765561280206010277917),(1039,123709488177302),(1040,1094495120404332698),(1041,846816881224440323224990384150),(1042,576524531696156754),(1043,123709890977992),(1044,7084252354570109820987),(1045,9335169527058145902764),(1046,114362766647431),(1047,972895731106144403),(1048,120410751983816),(1049,123709622509772),(1050,118211594076295),(1051,10470162465),(1052,136352328261805),(1053,105565599039531),(1054,121510196502728),(1055,9298280542513307254996),(1056,1121520016971997387),(1057,10552519480646496944142),(1058,136905573990600),(1059,576493741612089370),(1060,1139544311488749772),(1061,139104597278924),(1063,100617260548230),(1064,119857236893723),(1066,601692661014597148005957599258),(1067,17833685210871661313736710),(1068,1135043461982617789),(1069,136355885326525),(1070,544988887132012576),(1071,9150454358654328406176),(1073,1117016417008984224),(1076,869297544030929050),(1077,6863013036624933077107),(1078,8389263408),(1079,1139547611231781084),(1080,68723839295520),(1082,1094495120471548054),(1083,16309264597),(1084,1932092074401251350),(1085,1139544861244612796),(1086,118211594494102),(1087,100065222246415),(1088,8154384215269987958920),(1089,120410617782426),(1092,70371965747238),(1093,576493741612023834),(1094,1121520016703504534),(1095,66524816007200),(1096,916185041101049062167285293083),(1097,199019994038346),(1098,1121529362753708233),(1099,102815746965565),(1100,136902151184556),(1101,869295894494970001),(1102,4362567712),(1103,14161502355),(1104,8389558332),(1105,4206132398073284059151),(1106,4722884429816101527578),(1107,70376865071160),(1108,118761685926023),(1109,10552519497144875614230),(1110,576490992228941846),(1111,1121530462735098056),(1112,1103514964244193426),(1113,101167352135848),(1114,1139531116342124698),(1115,175926222979104),(1116,130307229155533),(1117,196820702347334),(1119,172629432950834),(1120,9298280542510085734567),(1122,123709354016928),(1123,1135043461848400082),(1124,63140926257734053179022696360545189960),(1125,986403780672577675),(1126,1396163716999209010),(1127,70376865005616),(1129,869297544366366874),(1130,1139544861982859464),(1131,101167352135815),(1132,576510784042172438),(1134,10551947485560401297437),(1135,16309199026),(1136,106114483200145),(1137,299614435835041842712264810553),(1139,1099011914372661460),(1140,1013430326641533073),(1141,123708816728209),(1143,1139540462862344379),(1144,111060204527687),(1145,15089729419809256800296),(1146,76473745663667472048791724),(1147,106115489857593),(1148,869293696008650897),(1149,968376736503980166),(1150,9335142492817742848157),(1151,133605361115283),(1152,1666395090153300018),(1154,12482994203),(1155,1089987120515678387),(1156,120960977551387),(1157,118761684885527),(1158,810745250980831265),(1159,1612345846639697958),(1160,1711438235534524508),(1161,8929206035155875692742),(1162,139104530129109),(1164,116008611299462),(1165,9187568539678109270162),(1166,139102986346675),(1167,16308723859),(1168,1139516821147566234),(1170,576496490189815840),(1171,9187568543526937108682),(1172,94909974863554933334474802),(1173,846779546229678251),(1174,4612231004564666982459),(1176,116008611340426),(1179,9298280542513307295960),(1181,96718788498638895130804256),(1182,1540279456911474743),(1183,9335173998771600531624),(1184,1139547609687875765),(1185,9187582058721449492648),(1188,9298280542512233480392),(1190,1558357077675171922),(1191,76473561092630749182853276),(1192,139104597278893),(1195,986403230916870298),(1196,1094478076094898330),(1197,1121515066753458342),(1198,100065692762251),(1199,1089994819580379341),(1200,1139547610023633080),(1201,9799082127),(1202,1139547609688015048),(1203,1089992070801309901),(1205,15200693630820455677984),(1206,1089990971088363721),(1207,886396503815591451385930514503),(1208,224854490382385),(1209,118761685704839),(1210,1139516820946133137),(1212,121510599155912),(1213,208922041884797),(1214,136905506857170),(1216,123709823385745),(1217,1089990971155439762),(1218,76473708779200817468481708),(1219,12618090910408166268950),(1220,1094493471136882835),(1221,1139547610023592096),(1222,128107534418070),(1223,1288061931168702478),(1224,136904298930385),(1225,139104597016753),(1226,216195874005630993),(1229,4612231018311045414952),(1231,28110587807869520008265734),(1232,1360118426768850985),(1233,57128644878783260614418486),(1234,1072111387911986405949902684174),(1235,11806479223652350337056),(1236,123709890822301),(1237,557135888794703072937349742737),(1238,12987084341976315985937),(1240,70372704010266),(1241,981904030141407378),(1242,11806492736650255532061),(1243,1896063275637334054),(1244,74961702841851407526166688),(1245,28723388481),(1246,139102986313901),(1247,103366643761299),(1248,544755278406032920444406988938),(1251,968388282651123847),(1252,1139531116342476954),(1253,4722884447410435317786),(1254,15827824379233628250182),(1256,1094490170655686802),(1257,130304208887976),(1258,133605361377458),(1259,133605361377461),(1260,12765664862997775466522),(1261,8966104026351219949714),(1262,118211795402887),(1263,76473561110659443088392348),(1265,8117553796211801292946),(1266,576524531696025650),(1267,1572993),(1268,11437499272096421175334),(1269,5111783780456443651942878536745110),(1270,139103322218586),(1271,9187451444437859106966),(1272,157232310468625),(1273,12765664863547799822362),(1274,1089992620221554834),(1275,1823999081979174918),(1276,1121523865128444088),(1278,1013431426690056349),(1280,1121520017039106208),(1282,128107467563142),(1283,1139544860841803964),(1284,119311374540934),(1285,203417436708914),(1288,123157516910631),(1289,15906472107),(1290,1292566082363932698),(1291,133055739748507),(1292,9335174016364055011498),(1293,76473487157030168680571050),(1294,139104596877450),(1295,576496490458316832),(1297,73146948904731627220058258),(1298,9298248963432396005392),(1299,1135043461848441042),(1300,1139547611231781052),(1301,9150449853946866901047),(1302,869297544769216672),(1303,139104597016748),(1304,123705796304985),(1305,972895731106365586),(1306,136905573728423),(1307,1139516821147680944),(1308,74960522106096258303525032),(1309,9335174003719671251113),(1310,990912328639144093),(1311,9187460452737296728210),(1312,199018853187643),(1316,136354474958935),(1318,134704335896755),(1319,136354475982937),(1320,1013416031379914897),(1321,70373106712608),(1322,8929061902373466046630),(1323,123709823844433),(1324,9298167934925336166493),(1325,819740898048262171),(1326,1013430877001801888),(1327,1013428127618662560),(1330,11879669898),(1331,102265051635847),(1332,106390195055573522862243872),(1333,196820299743270),(1334,4021768550023289995304),(1335,9150454358654328373421),(1336,869297543829495962),(1337,101167351849095),(1338,13356577722031506194474),(1339,10469466139),(1340,138555109113961),(1341,136904768463029),(1342,9150598488137800417440),(1343,157240564908054),(1344,1121502422705283248),(1345,136355683123305),(1346,4722884429266077171738),(1347,1062225701984066208323351543830),(1348,9298122849998177460310),(1349,5132063721130307070606631761248429),(1350,626472922447491476327232839853),(1351,9335115474518849102011),(1352,9335174021314072215740),(1353,1013416031648415889),(1354,117661100073106),(1355,139104932561077),(1356,166030618214438),(1358,8590385169),(1359,136903225057464),(1361,113648177466575609580175416),(1362,134156727836887),(1363,981883135527706767),(1364,990912328102273181),(1368,1094478076094898346),(1369,869298094189404320),(1370,1094477526137757831),(1371,6899911046515666509959),(1372,206716307144760),(1374,133603079397554),(1375,936859786657513607),(1377,120410617364555),(1380,968375087236694151),(1383,103365502779450),(1384,172627352576050),(1387,1139516821147631786),(1388,1139544861982597307),(1389,14362787863),(1390,102266795638827),(1393,138546586230899),(1394,1179663),(1395,136351656640551),(1396,1094495120403939478),(1398,1396163716999208998),(1399,747734221765796387574675292166),(1400,869298093987987513),(1401,1441222253865304096),(1402,1819518574713471015),(1404,105565532856492),(1409,213858702778378),(1411,123709554950289),(1412,1013428674152865937),(1413,1094494570581213330),(1414,1121529912375124149),(1415,1121502422705283232),(1416,9187347838004714799261),(1417,1121520017105748125),(1418,1121520016233332893),(1419,27179237391),(1420,123709823656081),(1421,9298280542510085726375),(1422,139104060121269),(1423,203417369329714),(1424,9335174031207529119901),(1430,869297544769151130),(1438,103366643777683),(1439,9298140877039728304143),(1444,119857237680263),(1445,37782510950181813489213480),(1446,119859250946183),(1447,8707655931444491026493),(1448,837769592356388891),(1451,986394433817034909),(1453,950362888019001491),(1457,196820299743287),(1459,111829881506892948152139803),(1461,139104597057717),(1462,11585690321747621150840),(1464,12148154512),(1468,869297544030847121),(1469,12885696545),(1471,10469777441),(1472,102264245534735),(1473,58337607582917875112615969),(1476,1121502421430018193),(1477,1135026965348057115),(1478,85770296336475),(1481,76473745663671871773016233),(1482,133603213631635),(1488,10552672637125198479484),(1490,138550948364331),(1491,130304007536784),(1493,222104838873128),(1494,981886983817609243),(1497,76171514204243722117767348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546581,get4 s2546581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2a017cabd04dd 0x2e54102816d01d6 0x28a455a824d018a 0xbc12f81490352) (w 0x2ac40be8ab50056 0x28401189590fd2 0x213a011c00d040a 0x16c458a402b8fe2)) (q (w 0xbe09187290102 0x2c400e80211036 0x1a8a040c0cf13ce 0x7c4f3802f14a6) (w 0xac040824b0cde 0x68c0d388b3049a 0x34146828b00a6 0x240436e402b8286))) (q (q (w 0x294a017c6db0dc2 0x12ec4a1405393ce 0x28622b89668103 0x137c0b6c1471435) (w 0xce41ba417d9426 0x69e03687e0834b 0x81617b8527140d 0x912114c3fb090d)) (q (w 0xe6c4e4424b84f6 0x994125426385ee 0x22d4397427b82b2 0x1ad4092868e850f) (w 0x1474280429f8262 0xb3e17c88488577 0x24ea1adc00511f5 0x1624579435f8afe)))) (q (q (q (w 0xd9e44c89e686cb 0x29a21b7c5871359 0x1dc39444438afa 0x119e2c489b480ef) (w 0x148a23ac58712d5 0x15ec3ad447b85ee 0x139e0d58a8c8977 0x176a0bec17d09b9)) (q (w 0x160446745238af6 0x122e2c5848a8a63 0x14da2b3c2bd1515 0x102c4f545378b02) (w 0xb444f382dc8aff 0xd9e1b387268b07 0x18122c4c581114d 0x97c49f458b8af2))) (q (q (w 0x159e0a385668b63 0x15c22e5c2fd07c1 0xa8426a45db86ae 0x17c609b849689ab) (w 0x20722fdc5810d31 0x200c1c984350f72 0x18862c086be8c0b 0x1b02311c5810dad)) (q (w 0x293451a464b8af6 0x1abc1da869c8cdb 0x19be32986f2876b 0x1aa2340c00d0d45) (w 0x24740a446db96fe 0x2dfc15a885e8dc3 0x1a9a379c12316f6 0x2eb408e470581ae))))) (q (q (q (q (w 0x824283470d9086 0x1cc43544209874e 0x7ee10a81fa874f 0x1b0a10ac23d0476) (w 0x10f418b471b9456 0x1ce64f3877c862f 0x21ba3a1c6010e91 0x1fd20d9c5eb0366)) (q (w 0x4041f5474f954e 0x10c44fa84328ea3 0x128619f84a08eb7 0x13a41ba82fd094d) (w 0x19ac3a2815500ce 0x18242a944e986ee 0xc431b88ba8ebf 0x1d863b186788c6f))) (q (q (w 0x1df6475838914bd 0x20da331c1f10cc5 0x3434f479388ca 0x1eb619484be8f4f) (w 0x13bc25884af14d9 0x201441247b389e2 0x13dc35047b98726 0x279c0068adb02da)) (q (w 0x68c0d581af0f72 0x127c091839307aa 0x1eb44de84350936 0x6ac0d78a290286) (w 0x13de4de844f0d4e 0x6bc3d6ca290d55 0x13de27b87b98356 0xc8c27b89130d49)))) (q (q (q (w 0x6bc514845d0f12 0x13de4de844f0356 0xf82173c2e70e41 0xb9c2a943e18c36) (w 0x119434e42e789ee 0x181435344f7937a 0x1ee417389e709ee 0x26f2173c9bd089e)) (q (w 0x33c56744f793da 0xe4c00689e70f8a 0x26f421a81a309ee 0x68c0b644f78356) (w 0x1a840d581af1452 0x1a943dc82e709ee 0xb9c080891285cf 0x11740d581af1452))) (q (q (w 0x17ea080c9bd089e 0x21445d641af9026 0xbbc080885e85cf 0x4060068147058e) (w 0xd60f080350115 0x222a045c51d02f5 0x4ac349417b8312 0x2d4436344f78dba)) (q (w 0x15143048a908c0b 0x75427747b9857a 0xe243b184ee8f93 0x167c1bb89e70d46) (w 0x133400689e70aee 0x1ff424982bd0ae2 0x1ee60a389510f72 0x2a0c35289cb0ef5)))))) (q (q (q (q (q (w 0x2a9c3fa8a090a96 0x75427684ab1692 0x15dc32a859f005e 0x10d400689e70cfe) (w 0xa2c0f380cf0aca 0x13340d482bd051e 0xbe3dc8465089e 0xc843a883e70e9d)) (q (w 0x11741d78545005e 0xaf44df828f0516 0x1ee4232844f0352 0xbe3dc845d0f2e) (w 0xc8c112834106e9 0x9340338553097e 0x126c09188b7134a 0x1804227800d13ce))) (q (q (w 0x50c2e086a303aa 0x279c3dc845d0f2e 0xbc4078609001a 0x8962a282bd028e) (w 0x203c112804b0055 0xae15e8147005e 0x6a40048a290f99 0xac55887e9172a)) (q (w 0x128a017c00d057a 0x186c40e404b92de 0x612112c393130e 0xebe146828f0402) (w 0x12921f3c2671459 0x1d5222ec16702be 0x13c2252c1230932 0xc6e18d831d0c9a)))) (q (q (q (w 0xc762f588f50c65 0x19d22a2c7690a9d 0x1094236454b8afa 0x11b62b78501078a) (w 0x1d122cfc3fb0e61 0xd5c26f461b8312 0x1ca22b5c56b12a2 0xc72326c5a508a2)) (q (w 0x12b45b1431d8366 0x1d3e33d86a28ceb 0x12f61c986270979 0xddc27187e306e9) (w 0x1d4600685a48c4f 0x1da61c481351189 0xd240d08615066d 0x68424f84c68343))) (q (q (w 0x70c444804302be 0x15dc32085c10baa 0x11743f0415f8436 0xa2c0f384fd072e) (w 0x18ec0af81810986 0x86c40186530aee 0x57e33c8293124a 0x1a5c1a4c0690089)) (q (w 0x4c42e0815f0987 0xa2c1cb85d882bf 0x150c22e81810fc2 0x194c2bb863b093e) (w 0x17041cbc4c31006 0xa4c492821b0d4a 0x1a94098815f0cf2 0x1a420afc41701d6))))) (q (q (q (q (w 0xa3c0c081c3072e 0x249433c821b0526 0x344f385c10baa 0x10bc10189c0872f) (w 0x48c3aa829f08a2 0x1d6c1998339072e 0x1a0400589e702be 0x1a040ea8023001a)) (q (w 0x74e0e9834882bf 0x279c3a88a49074d 0xe241bb86a5001a 0x1e8c1c3838312ca) (w 0x2aa41da4203870e 0x1abc1b486aa8693 0x344f385770c82 0x8c1bb83490666))) (q (q (w 0x279c39587c88693 0x1d441a44397801a 0x279c3688645072e 0xd261bb8389001a) (w 0x10d422a872f0b41 0x191410183970692 0xddc1c383890da2 0x10ba101c00d13ce)) (q (w 0xd2622884950a36 0x8c09180eb0ea2 0x57c101800d0e52 0x9343a143978d02) (w 0x5bc00e82490b82 0xe9e00689e70066 0x1ecc26284e30945 0x19142a18183093e)))) (q (q (q (w 0x15dc320863b0da2 0x124c20983b30d56 0xccc00689e7084e 0x299438043b583aa) (w 0x130e4168248892b 0x6543d9862714d5 0xecc016814b156e 0x19141da841305fa)) (q (w 0x15dc320863b0da2 0x130c213849303aa 0x344f386ab093e 0x109c24986090046) (w 0x130c44e82930436 0x1d241d38071049a 0x344f385c10c02 0xa4c53f828e832b))) (q (q (w 0x15d42dd80b1113a 0x29e21d9c00d13ce 0x1aac24f8a6b1126 0xb40a582471636) (w 0x130c0ca8333060e 0x1d2412684950766 0x17043008071074e 0x279c2bb86410c76)) (q (w 0xd22016c023001a 0x257c01680eb026a 0x1a040af82030046 0x74124402d872e) (w 0xa3c24a803302de 0x22dc44e824d0526 0x279c2e0860100e2 0x225c44e4033801a))))))) (q (q (q (q (q (q (w 0xcc340416f892a 0x1a040af820301d6 0x4fc0d64033872e 0xdd401484c2832b) (w 0x15ac3fe84928053 0x7f40d6813f1012 0x341248245003a 0xac37043078006)) (q (w 0x6b409f80231012 0x56409fc01f1166 0x8c001800d060e 0xc1e03880290672) (w 0xc1c13d813f0495 0xce4011800d11fa 0x1a04101824d0052 0xc002815f00e2))) (q (q (w 0xcc1d38194827f 0xce409f8397005a 0x80c006824d0052 0x140af80710d02) (w 0xe5c529402d8006 0x1a04016800d13ce 0x1d52016c0050006 0x12b429b4033801a)) (q (w 0x4fe09586990d36 0x57e5898991092d 0x80e0918195962a 0x125c03183cf0f2d) (w 0x4fc3c9802f094a 0xb64149829f0406 0x191433281230066 0x170436889250c02)))) (q (q (q (w 0x1a0400689e70e0e 0x19bc4014033849a 0xa401084c280c7 0x4fe48084f68053) (w 0x4fc48081d30d25 0x170434086a513ce 0x344f388030ca6 0x4fe01186ab005a)) (q (w 0xcc09f81e711ad 0x15d43988a868067 0x9343b18924827f 0xa7e4ca86868407) (w 0x1a14245837b11c5 0x1a9c3568437113a 0x1aa439886510696 0x279c36886450d02))) (q (q (w 0x293c3a8802d001a 0xd34286837e860f 0x14c4342872305fe 0x1a9435583db03aa) (w 0x187c03a86ad0d4e 0x1b4433286450df2 0xb4019830708fa 0xd26340800d13ce)) (q (w 0x14c4342834d06fd 0x1a941fe83f703aa 0x1d434083490d5a 0x344f386d10c8a) (w 0x8c019830708fa 0xd043fa85da80eb 0x1d4439e837502de 0x28d401582bd0a4e))))) (q (q (q (q (w 0x1c400186811636 0x2ad401686310066 0x22cc1258ab7003e 0x14a00fc07504f6) (w 0xa24394402b801a 0xb600681230ea2 0xcc016802b0d01 0x7e03a801f049a)) (q (w 0x2e9437b80e31019 0x2e94406402d8bfa 0x14e0e985c08067 0x33c350829b0065) (w 0x1b4432280728067 0x153c25582270382 0x1a0400689e70aa6 0x1bf2039c8b3003e))) (q (q (w 0x227203ac6d510e2 0xd04526842f0066 0x2a7c1968abf0a9a 0x27e2019c1e70006) (w 0xca0b7c411097e 0x1d4328843505ea 0xcb42a682270382 0x22cc03983f502de)) (q (w 0x1a0400689e714e6 0xaa019c751003e 0x1a040198073849a 0x21c435740338ea2) (w 0x99452a8b930d42 0x1d44019814502b2 0xd02019c01f0d02 0x1e5c001849306aa)))) (q (q (q (w 0x434149876082df 0x70600689e70dd2 0xe7c17388470d41 0xd6424c81230382) (w 0x5bc207860912f2 0x2d3400689e703ce 0xa400280af0d02 0x148428e85070f2e)) (q (w 0x5be002851f0756 0x152424d81230055 0x147c3cb816f049a 0xeac280816f8d02) (w 0x103442241c1800a 0x5be0b781c105ee 0x5142d881e70059 0x93452a824503aa))) (q (q (w 0x1a0400689e70056 0x8441138a34805b 0xac0ac824d1166 0x1a840b78681005a) (w 0x48c0ca87288057 0xc24006802b005b 0x279c39482dc8057 0x113c3c585ee82b3)) (q (w 0xe245338159073e 0xa20acc38911d2 0x124c492824d1082 0x17043008159094a) (w 0x1a0400f802b13ce 0x2eca0b7c00d0612 0x147c2958925049a 0x1f4c24b88450246)))))) (q (q (q (q (q (w 0x344f3860905f6 0x6563c28381070a 0x11441cf813105b9 0x5640ca816f089e) (w 0xac34085c10c02 0xc2400f800d13ce 0x14242b084688263 0x48c50f824d0a9e)) (q (w 0x279c36886710936 0xe7c21a8131001a 0xac2288681089e 0x11343048309003e) (w 0x566184801f0056 0x48c42080730051 0x1a040ac84990926 0xae184801f0056))) (q (q (w 0x4c401583890ec5 0x2cfc0e2402b8d02 0x9242ea814b082a 0x279c1d185c10ca2) (w 0x31441a8763001a 0xac019897307ea 0x1cc41884c080e7 0x3144ee83770052)) (q (w 0xac01989730816 0xfd400689e70e62 0x80c015803312e6 0x692014c00d13ce) (w 0x277426084050e7a 0x1c44b980c50616 0x1c601580330052 0x2d3a039c02b0065)))) (q (q (q (w 0x4c616f82db0392 0x2b4436984430db1 0x19245a6810d0526 0x17fc2f28779090e) (w 0x79c0d981310bee 0x271c281883d06ae 0x524202873d00be 0x15241d180af0326)) (q (w 0x277401183f50816 0x1cc4b980c5106a 0x93412f826500e2 0x344f380050006) (w 0x91a014c0290056 0x31441a82490cda 0x15c2038c03300bf 0x101426d82bd08ae))) (q (q (w 0x3142608ab71636 0x2ad412588b312e6 0xa4038801f04f6 0x18f426440298056) (w 0x1cac126818906be 0x21bc02f86d50dfa 0xce41ab89830046 0x1cf44e3833312f2)) (q (w 0x3144ee8835000a 0xa44b984050816 0x279c2e0405f8056 0x1a540e98071801a) (w 0xa400689e700be 0x1a0401580330056 0x20d2014c02b0ea2 0x34394402b818a))))) (q (q (q (q (w 0xa4c3f4839e8067 0x1ce51388a880bf 0x2be16c84e50abd 0x96412d853b0ccd) (w 0x50458b866a82b3 0x62430d81cd03a2 0xadc5ad87c082df 0x65609a877c8327)) (q (w 0x26520d2cb0f0309 0x16442d341b383ae 0x80e2278b188383 0xa94450821d143d) (w 0x9d43fb421d92e2 0xb444f3881b143e 0x97e1998890848b 0x22d422d838f0862))) (q (q (w 0x10c44bd828e84f7 0x224c26383330302 0x139444442a5899e 0xaf62bb863b14d6) (w 0x1a8416cc00d0f3d 0x13b40ea8ad10d46 0x140c266829303ce 0x19142d188d50ade)) (q (w 0x1cd436885c10a12 0x1604203878907ea 0xc1e20486ad095a 0x75c3518a510d0d) (w 0x13b412681c903aa 0x191425684cf0b12 0xc1c35785790da2 0xc1e20486ad07ea)))) (q (q (q (w 0x22ec3c482f306b9 0x191431d86af0096 0x1b442bb850b0a1a 0xf542c084ad0e6a) (w 0x20cc1a1840707ea 0x1aac20486ad0806 0x12e18386ab093e 0x1a1a179c3a30f35)) (q (w 0x142c4504307832a 0xcb628487348613 0x29da1a1c44f0a5d 0x1a1c0b88349832a) (w 0x1a8c4f382dd03ba 0x13c42328a5682e3 0x12c14c82d30d3a 0x22921a6c6a313ce))) (q (q (w 0x77434f86870692 0x12ac1a682dd02e2 0x1a8c025824d0aa6 0x279c36886450bee) (w 0x1a740ee830685bb 0x1a8c4f38127124a 0x5c4256834c8693 0x93416e86ad0846)) (q (w 0x1b4432285f70692 0x119424b42dd93ce 0xd5609187290693 0xb76355804b05ba) (w 0x7760ee812b0bf9 0x93445281710d3d 0x1a74394812701aa 0x17dc0ee8687032a)))))))) (q (q (q (q (q (q (q (w 0xb74357829b0da2 0x49e35586a313ce 0x13c2060c1f50181 0x1a820b8c53f05ae) (w 0x4ac1834127824e 0x21d20cac6a30e52 0x1b4216ec6a70162 0x1c741a6430793ce)) (q (w 0xb7c357824d0c66 0x17dc322816106ca 0x1a8c4f381d5060e 0x12c09381950d42) (w 0x16d43d28818824f 0x114405887290236 0x58621a804b10ea 0x1f1442a838f0ecd))) (q (q (w 0x12c0b086a70046 0x1abc21a812713ce 0x24dc191810882c3 0x1f14356838f07d6) (w 0x279c02586a70ce6 0x58435586af086a 0x2c412689ee832b 0x19cc40d8a1f0d5a)) (q (w 0x1aac35189e70096 0x65422888270e52 0x586357843502c2 0x1a8c22887291139) (w 0x19cc41f86ac832b 0x26a422f89130646 0x65435380d70d3a 0x1abc21a804b0d56)))) (q (q (q (w 0x253455f419582c2 0xe3c3bf80250c52 0x207c01183eb018e 0x1a9c18283851312) (w 0x49c02584511352 0x209a012c6af086a 0x35c353878d060a 0x654012804b0d3a)) (q (w 0x9434e416182c2 0x1abc35181610552 0x1a7422889a912da 0x12c35781610552) (w 0x34c3c440258d46 0x271a0b0c025089e 0x31c09d80031012 0x262440f83a50046))) (q (q (w 0x11943c48161070a 0x49c025802508c2 0x14c1c48686804b 0x48c24986a313ce) (w 0x96012804b092e 0x3434f85811539 0x2c1a093c0250d5a 0x4ee012804b0272)) (q (w 0x49e09d81270d0d 0x1bfc0808a190291 0x5f2080c2b7034a 0x34477826b1172) (w 0x2c344e9828e8277 0x262440f80c71692 0xadc0068a290116 0x113c4b68161889e))))) (q (q (q (q (w 0x40409b813b0f12 0x40609380250096 0x1a7c09c8a9d0d0d 0x1abc2bd8025001a) (w 0xf4424d413b8202 0x49e093804b0276 0x40435781d710d9 0x4e4343849306ee)) (q (w 0x940258127092e 0x15ec15188468203 0x49c1a186ae824f 0x3434f86ab03e2) (w 0x1a7402580d50926 0x40435080250dd6 0x3428e85448277 0x196c16e881a82fb))) (q (q (w 0x5f4357857b01aa 0x1bac091869d0276 0x1a84012804b0936 0x7c4093413b8202) (w 0x1f4c23d86af0d56 0x3543cb800d0d3e 0x4ec1e885f10d3a 0x40435080250096)) (q (w 0x18640588602824f 0x1a8409181370d3a 0x9408085c10e82 0x4ee09386ad0b02) (w 0x157435784b90d39 0x1e5c3c386a71352 0x4ec24b8785070a 0x1a8402585c10b46)))) (q (q (q (w 0x49c35685810202 0x1a9c331869c8277 0x1e1c3c289a90d5e 0x1a84006869f070a) (w 0x1aac09386ad0202 0x9402584970276 0x4e40eb86868277 0x1b4432284f10276)) (q (w 0x1ab42c08377095a 0x27c209dc025024e 0x1ab42c085c10e82 0x4e43438123024e) (w 0x126c09b869d01aa 0x4ec08086a1004a 0x10e42e141278096 0x6240a6413b886e))) (q (q (w 0x7a40f7816e829b 0x5362e0814d0baa 0x24320b7c9d50d55 0x15bc0cac22b03c2) (w 0x116c164897505de 0x65417741ef8246 0x1a8c0cac12305da 0x28ca135c6a90cee)) (q (w 0x14b41ce83cd01ca 0xb040a48b8910b2 0x7bc006826b058a 0x9ae35486770d46) (w 0xb1442d82c10cad 0x19dc351826b032a 0x8043ee426b8d52 0xe8c19085050146)))))) (q (q (q (q (q (w 0x9343fb42a9801a 0x1aac285852285bb 0x10d435686af0552 0x12dc28b42a988b2) (w 0x14fc241847f07fe 0x1994317850b0fe6 0xb7e2be86d10ce2 0x1aac09186af11ee)) (q (w 0x1aa433b86a303de 0x141451e87dc860f 0xaa418383a301ca 0x1aa40f7800d0d5a) (w 0x19dc351812304d6 0x1a8c0918b0f0426 0x2e245c140e58cee 0x34072885f0246))) (q (q (w 0x1aa433b86a30246 0x229408887f681cb 0x19a419042a983e2 0xe8c179850508b2) (w 0x170415485a30d56 0xad43508293049a 0x784178800d0d3e 0x39416282c10292)) (q (w 0x7bc357857d04d6 0x1aa433b86a30246 0x3963548b7f025a 0x211c11b821b0b25) (w 0x65c0c388571606 0x5543d0866b03a2 0x17042f181210172 0x65e28386aa830f)))) (q (q (q (w 0x55411e81e703e2 0x178c1c78187022a 0x3434f85c10f8a 0x1aa433b86a30b0e) (w 0x61e07286a701c6 0x7be5c488e11621 0x65417788170ae5 0x10ec24086af0592)) (q (w 0x1b443228187086a 0x39435386a90b0e 0x19dc35181230db6 0x2de40ca8a2e830f) (w 0x6563548123025a 0x2052135c985145d 0x43a054c0a909fe 0x161c364410f9422))) (q (q (w 0x17743298a0a8553 0x1aac13082a90472 0x3456d87af03ce 0xbac126876b0a12) (w 0x3415b816d0346 0x161c50885e084c3 0x3456d881b0552 0x6140918261019e)) (q (w 0x68c175824d028e 0x98615b800d02da 0x10720d9c1b30d25 0xdc22482fd07c2) (w 0x113c21a80cf1692 0x112430f85ca8553 0x1427d80370cb2 0xaa43d78a2303ce))))) (q (q (q (q (w 0x113c56d81b30726 0x151c13081370272 0x23bc407812305d6 0x6a40c281a30a12) (w 0x1aac0b681810ed6 0x51c15b800d0d4a 0x147453740058286 0xadc006876b0346)) (q (w 0x7142c08ae6806f 0x16e42fd879100d2 0x6dc0e4811b1036 0x5b656d851d0aca) (w 0x4e40b682bb0f3d 0xb3c1d580cf001a 0x26fc2d780f30092 0x1401b8869056e))) (q (q (w 0xbbc273885e8093 0x51c15b800d05da 0x17ac5d38a6e81e7 0x50c15b800d11de) (w 0x5b4091804882db 0x113c00280f30272 0x14079813902da 0x6de32886a88093)) (q (w 0x77c0b681030279 0x21a40798049146e 0xaea024c005006e 0x50c0a3826d0152) (w 0xdc145804910d2 0x1600682b7000a 0x1415b851d145d 0x644003820e806f)))) (q (q (q (w 0x3429487d10e5a 0x12601b8005056e 0x52451d81730f51 0xf2a054c0050092) (w 0x28dc1768ba70272 0x2b6405481450442 0x2b2054c2b70092 0x8ba04dc3d30136)) (q (w 0x123409e40ad84ce 0x5cc0bb81e10aaa 0x26c05681491476 0xa3414581a50206) (w 0x1415b80490152 0x48c0c0829e8093 0xadc4a087d1030a 0xdc0068adb001a))) (q (q (w 0x52451d81e10392 0xde00280491282 0x1742024c00d0edd 0x2bb204dcae502aa) (w 0xbac0aa859d049a 0x26c08f81c90b6e 0x2b6c34f809b95ca 0xadc35280490246)) (q (w 0x28ba024c00d006e 0x2a6176885f0456 0xadc00680490272 0x2a2024c037000a) (w 0xdc00282b7001a 0x2b638c828c8153 0x2b448e8435036d 0x3456d87bd056e))))))) (q (q (q (q (q (q (w 0xdc0548123149e 0xb74175413d8092 0x79c34f809b03c2 0x1ef40548123056e) (w 0x124002813d0292 0x34352803715b6 0x48c15b8adb015a 0xdc02487bd0152)) (q (w 0x3456d4005801a 0x2f40348242806f 0x1263648a110d2a 0x1a2c3618189004d) (w 0x3545c0409b8d62 0x16f42df881b0b7a 0xc740b087888153 0x16bc54b84090fa2))) (q (q (w 0x2b600682b7000a 0x8040b980f30291 0x2b5c17682ef0c4a 0x279c00687ed056e) (w 0x1a6a079c70f0302 0x7ac3f0413d8af6 0x15ec366416183e6 0x11b20b6c9e7001a)) (q (w 0x28a42f583610206 0x248454b87d10a3a 0x343cc87bd056e 0x2b44f3410393ce) (w 0x8be0808ada830b 0x3cc08181850e1d 0x160436541858302 0x12121c9e7001a)))) (q (q (q (w 0x40c0c287270202 0x1a84079818113ce 0x49c35240f38312 0x173c2ce88cd0203) (w 0x2dc2081c0690386 0xdb410682671526 0x17ea0c2c9e7001a 0x4dc09c8621004e)) (q (w 0x9a130c9e70246 0x6bc3108267824a 0x29c04e8149011e 0xbb43ee822102e6) (w 0x340c2862304c2 0x1c3c0e480f313ce 0x616006885e811f 0x26542fd41af93ce))) (q (q (w 0x6bc0918139045e 0x6be0e489e7001a 0xdb420489070ecd 0x144c98227035e) (w 0x3cc4f3800d011e 0x83a047c3ad0e1e 0x341068567167a 0x22320d7c22113ce)) (q (w 0x241c0d7800508f2 0x279c006820d041e 0x2b40be41af8442 0x17ac514848d13a6) (w 0x75c08140ad84d2 0x2b412185fb0207 0x279c09c824d01e6 0xbac11083ad035e))))) (q (q (q (q (w 0x23c0f389e705de 0x5b4081813c815b 0x9341d689e70272 0x3cc4f382ef05d6) (w 0x23e056808f03ce 0xbea056c12715b5 0x2c5454f89a9091e 0x6e1c5801a8207)) (q (w 0x177c0bec0690279 0xbc405e8139035f 0x28c44683670d4a 0x83410789070566) (w 0x88c0f389e7001a 0x6ba130c16d0e4e 0xd9c1788139045e 0x5b44f3800d0566))) (q (q (w 0x4f409c801a835f 0xb3403481430362 0x1e5c05e86eb0bbe 0x2ac446897d0d4a) (w 0x9840d788070146 0x34393816d02aa 0x88c0f380f313ce 0xaec0b5401b811e)) (q (w 0x201c0558223041a 0x279c006808f056e 0x20dc013401b8036 0xaec31086230bf6) (w 0x834055814903c2 0x3415b82c9100e 0x279c0e4822301e6 0x9e047801b0356)))) (q (q (q (w 0x27408182f90ebd 0x344038781014e 0x1d3204ec22313ce 0x34034812515b6) (w 0x1bfc20480a793ce 0x192c09e872713ce 0x7840bb809d056a 0x6ac01387270292)) (q (w 0x6c0e482e505c2 0x23c11180f313ce 0x9e227842e8037 0x1aaa00dc01b0759) (w 0x28544c7408f8eba 0x27603480d5024a 0x28e2055c2b70e59 0x1c32081c9e7001a))) (q (q (w 0x99a092c5d30b76 0x4e431085fb03ae 0x1cb43de86230b5e 0x6c079814304d2) (w 0x5b64f382ef05d6 0x1ebc3e08193105d 0x33c3d74193800a 0x1a2c0eb803d0136)) (q (w 0x6c07989e7001a 0x2a3c2a48192807b 0x1cb40d4876b0f9e 0x279c2d7800d15ae) (w 0x8142a480fe8137 0x113c43d822b0206 0x71a081c9e705d6 0x16e40c9c79102aa)))))) (q (q (q (q (q (w 0x48c079803d0e1a 0x26c08181390b5e 0x6c4f382eb05de 0x2b5a01ec3ad02da) (w 0x8ac03b409b9256 0x263c09182ed02e6 0x70c2e985bb13ce 0x1a7435080f30392)) (q (w 0x6c01e809b1326 0xf64f383ad0b5e 0x192c0bb87bf014d 0x4e409b81e5027a) (w 0x1c9c079836705da 0x1de0e4879913ce 0x296a01ec03d0e1d 0x34140827d03e2))) (q (q (w 0x1d9204dc6ab13ce 0x340e381c303ae 0x2d8a053c0f313ce 0x1b0c24f84c709c2) (w 0x179c31f86390136 0x2c6405385cd0b9e 0x524134854d0ad2 0x3cc00687b50d56)) (q (w 0xb2415b82930036 0xf438782c3058e 0x249a04dc3ad13ce 0x49422780ff1082) (w 0xbc40918139014e 0x524134817712c2 0xb2415b801b0f6a 0xf438782c3058e)))) (q (q (q (w 0x26e04d83ad13ce 0x279c09c809d0bf5 0x1d1a04ec7bd01e6 0x1ef406780d90f1e) (w 0xa040c985e8814f 0x188c310809d014e 0xadc164809b0486 0x279c01e82930e1e)) (q (w 0x38c3ce403d81e6 0x2841ba81b305fa 0x2b6c2b884df06ae 0x124424686a10d4a) (w 0x1ed42a983f50812 0x48c09c807702ee 0x3439682ed05d6 0xf4033801b01e6))) (q (q (w 0x6e0b589e704d2 0x1de03487210279 0x279c01e82e503c2 0x4e4572409b82d6) (w 0x6c04d82f1013b 0x5ac01e89e704d2 0x4e4030817c8037 0x6c0b5803d13ce)) (q (w 0x5ac03089e68137 0x103c25f40618036 0xbb41168a7b0a9e 0x279c03083670292) (w 0x6e04d801b02d6 0x77c17783891355 0x50c4f3817d0272 0x279c409807680c3))))) (q (q (q (q (w 0x6c03089e7013a 0x6e1d6803d02d6 0x40201ec52516d5 0x1dc43554061817a) (w 0x2dfc0f7812c80ef 0x19fa04dc47d0246 0x15d204ec01b136e 0x6c2de40a18036)) (q (w 0x38c14d827e814f 0x7c40df88ac81b3 0x1aaa079c01b150a 0x7fc35540ff8746) (w 0x40e10086aa8203 0x1aaa092c5030d55 0x1414355413d8a02 0x5b63ac86aa82d7))) (q (q (w 0x1aaa0b9c4f3041d 0x6c2a041778a3a 0x64e00d853c82fb 0x1aaa0d4c01b0a7d) (w 0xe8435541ab873a 0x6c627983b0835f 0x1aaa0d9c3a90d55 0x6c27741df89fe)) (q (w 0x7be00d84ea83cb 0x13b20ffc01b0ac5 0x6c2af42018036 0x83600d8488840b) (w 0x1aaa107c01b0ac1 0x6c16d4207840e 0x8be00d84f0845b 0x1ff2121c8210d55)))) (q (q (q (w 0x6c328426189e6 0x9a646386aa84cf 0x18b213ec01b0fed 0xb3c355429f8036) (w 0xace27989128553 0x1b42161c9150d55 0x6c2e042c58036 0xb3600d867e858f)) (q (w 0x15da167c01b1005 0x6c40642db8036 0xb8643b86aa85bb 0x206a172c8df0d55) (w 0x6c46442f38036 0xc7647386aa860f 0x2252191c4f312d9 0x6c3f2434389e6))) (q (q (w 0xd5e4ed86aa869b 0x1cc21aec9d70d55 0x13cc4a443678036 0xe062798a1686db) (w 0x23021cbc01b0e65 0x6c412439d89e6 0xe8e3da86aa8743 0x1aaa1d2c4f31449)) (q (w 0xcf435543a7954a 0xea600d85a0867b 0x1aaa1d6c4f31055 0x6c42343b193a2) (w 0xed657486aa8767 0x19e21e5c01b1015 0x17ac35543cd8036 0xf4659086aa879f))))))))) (q (q (q (q (q (q (q (q (w 0x22221dec01b0779 0x6c1eb43d38036 0xf8600d87a087af 0x222a1a2c01b0689) (w 0x6c55143f78036 0x84627982108807 0x34a203c01b0e25 0x6c0fb40d389e6)) (q (w 0x102647f86aa83ef 0x30a205c01b11b1 0x13cc26040c38036 0x3ee27980fa881b) (w 0x19aa208c91f0d55 0x1b9c35544138036 0x107600d87c4882b 0x112084c4f30211))) (q (q (w 0x6c4e540458036 0x10e627987d0884f 0x2692221c01b1249 0xaec35544498036) (w 0x115e3dd86aa8577 0x132a020c01b0081 0x6c18b44598036 0x8a600d8228862f)) (q (w 0xf7a090c01b0241 0x6c15f43df8036 0x8e01186aa857f 0x1fba22fc4f31235) (w 0x6c4f2446189e6 0x11b627988b088d3 0x1d6a23dc01b09a9 0x6c274448789e6)))) (q (q (q (w 0xebe1d786aa8913 0x287a246c01b0ec1 0x6c4d8448f8036 0x129600d89108923) (w 0x1aaa0bfc01b02fd 0x824355408b8116 0xc6e00d831a8413 0x14a02fc05f0d55)) (q (w 0x6c0bd40538036 0x12de00d8a5282f7 0x18e279801b00c5 0x74a057c01b015d) (w 0x6c09841d38036 0x12e627989068263 0x4fa039c0730d55 0x1aaa09fc01b09e6))) (q (q (w 0x6c10e44bf8f62 0x130600d859e843b 0x5c215ec01b0579 0x6c0a641718036) (w 0x9ae279826a829b 0x2a20dbc01b036d 0xf4355401b8036 0x1d603a86de807b)) (q (w 0x19c2054c3a90df9 0x127c2ad44c3858a 0xfec37a44c585b6 0x87c23444c98de2) (w 0xb1c2d181ed15a2 0x1bec1a786be8997 0x13562568a6a869f 0x1b0a26dc1450b61))))) (q (q (q (q (w 0xdec07e44e196c6 0x138e5b186c481fb 0x1242273c65d0781 0x187416644e983e2) (w 0x10c4ec44eb930e 0x4ec2c680e1023a 0x2ec42e82670622 0x18a42dd84eb016a)) (q (w 0x4d458440438142 0x4dc52e85f089db 0x118c1c28a5e89df 0xe1609b84ef1352) (w 0x27da231c9fd092d 0x57c37544ef8022 0xad41d7415f826e 0xdec29c8306875f))) (q (q (w 0x19c41d4854b04ce 0x59c5a544f1858a 0x80427881e50632 0x19141e6844308ea) (w 0xfd40db4167858a 0x11d603483e0836f 0x1bd2278c63b05b5 0x8642ca434f869e)) (q (w 0x8de11b823b0126 0x13ce361817f0d8d 0x48227bc3fb0b11 0x12f435f40f381e6) (w 0x1a9a25ec6b90d66 0xfd425e86a1044a 0x48c1c686b71316 0x3434f8061106e)))) (q (q (q (w 0x1ca400286a50db6 0x1b6c22784350f12 0x22fa112c6db024e 0x168c0ca86a103e2) (w 0x1a7c22d86a7058e 0x11942d2800d0592 0x55411e4225844a 0x178c25ec1f1071b)) (q (w 0x44424844fb858e 0xa1a088c1f109f6 0x28c1da4027804e 0xa1e1ab816f0822) (w 0xd5e1c883bf0741 0xc6618c82ff0945 0x8b2130c54904c1 0x20a4372422d84aa))) (q (q (w 0x130c40c4391873e 0x104626784c4876b 0x130e12a83fb0915 0x103207ec0fd0751) (w 0x75c23a440d818a 0x13ee15a82ee88eb 0x13fe037873d06e9 0x1bf436f81d510d9)) (q (w 0xf14422884b03ee 0x1cf41c18387078e 0x341ba83770712 0xf94052896312e6) (w 0xe1e03480a68707 0x1a8c05886870cf6 0x10821c1c00d0706 0xe1c343442181c6)))))) (q (q (q (q (q (w 0xe1c0938754870f 0x1c52280c0b1001a 0x25cc48c44218842 0x133c102450387ca) (w 0xae4235810d0526 0x1e9408d829d1716 0x4c42fb85f90b66 0x49404f84dd0a12)) (q (w 0x211204fc1ab0746 0x52404f832308da 0xa44126895b04ca 0x2c74191808e813f) (w 0x2140bc826f0072 0x23e41c84df15f2 0x27c36e84210d9d 0x27e148800d071e))) (q (q (w 0x436091849b0b49 0x341b5808f013e 0xcec037833312e6 0x13602a804d067e) (w 0x13202ac4b70d9d 0x9041f280a50162 0xe0c2818501047e 0x1361c1850300ae)) (q (w 0xf140fb84930d51 0x15e4b982b308be 0x202047c1f70d51 0x2062a7855303be) (w 0x23c27682e705e5 0x8c0d582fb0102 0xdac086897300ae 0x294058833b067e)))) (q (q (q (w 0x14041c183e5001a 0xf944b98009009a 0x3c4249404d814a 0xfd45728a4f0712) (w 0x29c166861d07ba 0x32401480210d4a 0x134052838f0162 0x22ac3b48a4e80af)) (q (w 0x18742dd82e707ba 0x1a9416680a105e6 0xe3c0588023108a 0xeac1e382f71366) (w 0x13402b80a50362 0xe2447489b280af 0x1694394867b09da 0x343408057014a))) (q (q (w 0x2424179404d809a 0x20643c80a080af 0x29402683e91529 0x23e5b1868a809b) (w 0x1f6c0c8814702e5 0x21b434d409f88c2 0x282064c11f00d2 0x1c1c06480f18b76)) (q (w 0x19f438140c98eaa 0xe441cf86ce821b 0x4c64e08646824b 0x4c20bcc7170dc5) (w 0x13406541318246 0xad403f82ee8197 0x15c21a83a880ff 0xddc39e812d021e))))) (q (q (q (q (w 0x134058893106ea 0x15e06583e90736 0x12ac1d085510d31 0x11d4047849f09aa) (w 0x1e540aa82cd0c72 0x23e16385e302aa 0x1a7a087c87f014d 0x2c402b84ff011e)) (q (w 0xfa41f2804d071e 0x15e06580ff0736 0x2c4047812d021d 0x3fc02683e5071e) (w 0x12f4270408f8196 0x2400e83310956 0x1a7c2f18639013e 0x23c39e82c7059a))) (q (q (w 0xfa41f280a50162 0xe6c19c82fb0852 0x3fc0268057067e 0x108436140578196) (w 0x2944ae408f8d8e 0x1e54178410f809a 0x41c163807d0bc6 0x271c36d85a502aa)) (q (w 0x48c34f81310012 0x1341e283c90162 0xfa415982f90682 0x43c07a80cb07ca) (w 0x1a9a03ec057014a 0x1aa44258b8b0c6a 0x841ba837705e6 0xd0403e80090162)))) (q (q (q (w 0xbe4052846d021e 0xf941f482b3078a 0x27a03ec0cb00ae 0x29405882f3019e) (w 0x169204fc07d009a 0xdd409686db00fe 0x27c06381230042 0xf2417c80a50682)) (q (w 0xf941f482b3078a 0x1f402680cb00ae 0x1f602680a512ba 0x1a403687650429) (w 0x1fe138803b10fe 0x27e346814d0d35 0x31e058812d070d 0x23c20d89a3051d))) (q (q (w 0x7ea047c6c70d92 0x1d1411e823b04f2 0x33c01f808f02aa 0x29c31485d50bc6) (w 0xe3c05082c705e6 0xd6404281c90016 0x271c24a83330682 0x134058801d0042)) (q (w 0x31c39e810f00ae 0x24065807d0356 0x22010c10f014a 0xdd41a08353003a) (w 0x43c02b83e9014a 0x1f40d580c70e7a 0x1c9401081230196 0x32a00ec10f014a))))))) (q (q (q (q (q (q (w 0x18ba00ec01d024e 0xd3c36b4021858a 0x1b540eb861a80af 0xea42ea86c90d2a) (w 0x204478807d858e 0xf341df8446811f 0x29645083b5091e 0x16a063c3e31411)) (q (w 0x16ec03c811d01f2 0x18342d480a10b56 0xeec0f284d309a2 0x3a02dc1d70636) (w 0x1ec00b80910382 0x16b40e2811f023a 0x16c32785d50e82 0x840eb8773041a))) (q (q (w 0x5e14c873a801f 0x13f2010cadb0101 0x127202dc4a307de 0xcbc0d6407988a2) (w 0x24607186a680f7 0x1b52065c99f07b9 0x1b7c34a86fd03ba 0x10f416a80fc81eb)) (q (w 0x3e60ec81db055a 0x64a07ec423096d 0x43e25984a30626 0x982098c4090011) (w 0x343ee41ab8456 0x6c60948316835b 0x3a01ac1430069 0x3e34786df00d2)))) (q (q (q (w 0x253c49481251139 0x213c0f38a4d0202 0x8c00182cf0bce 0x3a43948425009a) (w 0x3c44c741c1801a 0x75e36786b501e3 0x1a320edc0530d11 0x75c0ed80f100a6)) (q (w 0x9dc0e140f18e52 0x175408e81c38b06 0x1be416385bb0c02 0x2140d1818e83af) (w 0x13fc02e832500b2 0x21619f806f0e7a 0x9340fb8a350491 0x213c526844301ea))) (q (q (w 0x193402680030ec6 0x10c422d800d0d02 0xcfc21981af010a 0x19c07840858046) (w 0x162078c023001a 0xb2c3b581b50ada 0xc4278a4d0202 0x10cc0268023001a)) (q (w 0x1bc078404d867e 0xbd40428471009a 0xcfc2188433035e 0xd3425d8ba4809b) (w 0x10d4033806f0ec6 0xdd2042c33f0862 0x12840928085061a 0xc026833d12ae))))) (q (q (q (q (w 0x1a0432682430046 0x136006833f0862 0x17c006864d1139 0x134227868108a2) (w 0x1a82026c33f0862 0x3422781250766 0x1c07489e3019e 0x7040cb81e70046)) (q (w 0x124436a405f809a 0x17c23882bb03ee 0xbd417b819703ce 0x3a44f180cf0006) (w 0x8c02681c1000e 0x1b3c25d86d880bf 0x83c1b286e4810b 0x9fc2f285f70ce2))) (q (q (w 0x65c28481e7010a 0x10d439480cf027a 0x1fec092800713c6 0x340e0833f00be) (w 0x13602680e90046 0x1b3c37281890821 0x17e0068125113a 0x132042c0d507ed)) (q (w 0x21aa019c03300be 0x1c0018433003a 0x3a402fc04d067e 0x19c037862a81e3) (w 0xce078803281eb 0x1a3c007837d0dbd 0x3c63aa848d001f 0x7dc36f80530d29)))) (q (q (q (w 0xa3c0c680890203 0xc3aa80f10526 0x18da044c00d0076 0x1cac37d849f03aa) (w 0x31c08481f70dbe 0x22427f82fd060a 0x74001884f001a 0x3c640f88268113)) (q (w 0x74078839b0111 0x3bc19f84311196 0xce026803301f6 0x13fc1f884050201) (w 0x74112873f089e 0x232c3c582630862 0xcfc00180fb01de 0x226019804d001a))) (q (q (w 0xc9c1f5405f80be 0xe043d183050fea 0x1c001886a81f7 0x10ac00e8089009a) (w 0x2c408d4101867e 0x894050886b0b76 0xc02f80cf0202 0x224019804d000e)) (q (w 0x8617e80208067 0x13619f844b0861 0x1b1435881b90d99 0xb140408671017a) (w 0x113c22880f10d4a 0x10c41c7801d086a 0x1e5c1ba82fd0866 0x136019833f009a)))))) (q (q (q (q (q (w 0x3c34d84cf02cd 0x121c064804906fa 0xcc19f803b000e 0x3e05e83d50e0e) (w 0x12636280530d15 0x3e0268033001e 0x17e364836f0d15 0x2843bc836f0d51)) (q (w 0x27c24f82a48113 0x10d402f80890d36 0x19c405087790862 0x90c167863f058a) (w 0xcc19f800f0d4a 0xdd2007c04d0eaa 0xf1400e873f063e 0x30a044c4310866))) (q (q (w 0x115c56d86a91492 0x1a945048a05013f 0xca404f40c3890e 0x121c0618375064e) (w 0x10c43d180890d4a 0xcfc0038003001e 0x3e02687550066 0x4245b6849f1175)) (q (w 0xc14063873f0942 0x1f41bb837505fa 0x1c24383c50006 0xb3431c82c70b46) (w 0xcfc21884350866 0xe9434c404d8066 0xf8c1ba407d8e16 0x1f42bf836d12ae)))) (q (q (q (w 0x121c00e8431078a 0x10cc16385d5000e 0x13f40f387af067e 0x11840c0849f0742) (w 0x1c1668655009a 0x10cc019838f001e 0x1fc047400f867e 0x17c30580bd096a)) (q (w 0xb1c2dd87790bc6 0x3c07f86a50142 0xcc2188435071e 0x3e096833f0866) (w 0x3c41ba80210d49 0xe3c00e800f0f0a 0xcc19f84330862 0x2b6c04086a4801f))) (q (q (w 0xcfc2194021871e 0x68c01c8880809b 0xd8c02c818f0286 0x171c22a87a30fce) (w 0xe007833f0006 0x16619f88270861 0xed436684890151 0xb3431c82c70baa)) (q (w 0x1f60f38b1e80bf 0x60402f8293051a 0x195421a800708c2 0x12843d186db059a) (w 0xe3c02c80030862 0xe019833f009a 0xbdc27f8305090d 0x3c19f80070006))))) (q (q (q (q (w 0xbf401980208007 0x10cc0d784ff0486 0xe19f800f0006 0x3e001806f0259) (w 0x17c40af83c91371 0x11443a7842d020e 0xc023806f067e 0x1bc41b800f0246)) (q (w 0x114441b40218006 0x10b408c8498808f 0x48c010800f008e 0x3e001806f067e) (w 0x29c01b80bd0091 0x1bc03380330d4a 0x3c2010c003001e 0x171c0108433003a))) (q (q (w 0x99c5084037867e 0xfc423083f501ea 0x1754028800706e6 0xcc2188435058e) (w 0x90c01b800f0006 0xcfc219801d067e 0x2b6c17940038042 0xc07780cf050e)) (q (w 0x134419b400f8066 0x166452084590c2e 0x2d424f8add0d86 0x86167863f017a) (w 0x133414980fb0ae1 0x1b0c52082810d9a 0x33c24f8add061e 0xb1c2d1804f01d2)))) (q (q (q (w 0xc07782cf0c7e 0x184c1cb40378066 0x13840aa8599095e 0xdc059804789d2) (w 0x47400880210d4a 0xb3417985bb0c72 0xec20b800f0142 0xcc00180ef019e)) (q (w 0x125c27f8646801f 0x24f404083f505fa 0x2841c784250c3e 0x6b405e83b105ca) (w 0x1c14387290d4a 0x1a7c09180e9067e 0xcc00180ef001e 0x2f407986a0801f))) (q (q (w 0xcc067869f0d4a 0x4600180ef001e 0x55402381f30479 0xb1c2f1812100da) (w 0x11a010c2cd0c72 0xf5401080b30172 0x3c16686390022 0x33c019803b0d3e)) (q (w 0xfda001c00301de 0x1ac436186cd0546 0x2c408f400f95ba 0x8607f842e8023) (w 0xa1a019c4b3121d 0x13c453540378412 0x5f427a82388077 0x96c2c9404784aa)))))))) (q (q (q (q (q (q (w 0x269c1e68443054e 0x7fa024c2c50bee 0x2632026c2a10336 0x1312027c4570116) (w 0x11fc2134051857a 0x16608a8113130e 0x1b3a02fc0cf0839 0x4ea037c6dd01c6)) (q (w 0x10ec2c5407f8b1a 0x34088869e8103 0x343e7810a8113 0x1c8c1dc841c8117) (w 0xde400a86110226 0xf8401984830902 0x5542568531094e 0xb3431c82c50cca))) (q (q (w 0x72435383d50067 0x226c0a482c105d2 0x394006869f0d5a 0x4b404d808b0246) (w 0x1bca047c47d16fe 0xf604d800d007a 0xf4350847d030d 0x5aa01ec47d025a)) (q (w 0x1a8204fc22b0442 0x2a623e812d030e 0xcc55c81cd046d 0x1a9c1ea815d02aa) (w 0xce126847d01ca 0x27c3ea838f00bd 0x2a4138803304da 0xb1416386650bc6)))) (q (q (q (w 0x3434f809b0d5a 0xf4357843b011e 0xce23e80e50d4e 0x38c0f8843b0bd9) (w 0xad416486a10d5e 0x48c177403d8526 0x1a9c3568033007a 0x784006869f01ca)) (q (w 0x2dfc04d808b0292 0xaaa02fc47d025a 0x19cc040825709b2 0x25d4357843b05be) (w 0x2dfc09680f705a2 0x22423e800d0d3e 0x22604480328103 0x1a8416f81950d5d))) (q (q (w 0x84c040824d0112 0x1ab4019803d00be 0x3434f8b7f0136 0xce23e80e50d4e) (w 0x19ca01ec1270d51 0xcc01e405f971a 0xcc09385a48067 0x21c0ba80388067)) (q (w 0x21f417d40398106 0x2060f3827c807b 0xcaa041c0af0351 0x55a044c14503c6) (w 0x17dc1e981c3007e 0x22e16385d5058a 0x754047c045058d 0x12040ce81fe813f))))) (q (q (q (q (w 0x17240f782010282 0x2a628984d71336 0xdec242855903dd 0x95c12881930152) (w 0x101c3d286450cca 0x2a61fd82cf058a 0x2be179890b0839 0xe5a061c0dd05e5)) (q (w 0x8f2009c013002a 0x58c4d040c783e2 0x26e04d86a88193 0xf7206ec9870de9) (w 0x1c7c2ce861d008e 0x26ec02189cc808f 0xfc1a580ca8087 0x99c30f8311002a))) (q (q (w 0x2841ef82f3014e 0x56275813f0de2 0x372065c4730b19 0x1874411861d008e) (w 0x31e05e80c6808f 0x4ec05a80bb0195 0x13240bc839307ae 0x1a941fc83fb05c6)) (q (w 0x1cd457a84d48177 0xd5c18c85c909ee 0xd2c1668639093e 0x292065c26706ce) (w 0x12b405440a58536 0x3760ea81c48153 0x10e35282e30085 0x1b5c38d848b0da9)))) (q (q (q (w 0x1834479804081cb 0xd1421b837b016a 0x96c1eb84c10816 0x10607187ab04b2) (w 0x5a074c4651301 0x1b5c36586bf03e2 0x10d40678020802f 0x1d3a010c26705e6)) (q (w 0x1fa077c1231302 0x5fc1ed806b0622 0xd9c13380a10c3e 0x3c61c7825e80ff) (w 0x33c06a827b0d75 0x1b5402186d681e7 0xffc28780f88087 0x3942c2822d0806))) (q (q (w 0x1b4a07ac6c30e36 0x134c06540438086 0x10c03f8a410dea 0x2ec00a80b5093e) (w 0x7dc005840d0d4a 0x18fc05086290b76 0x3d436940158d06 0xb1433285f70dae)) (q (w 0x1b2c07184e88087 0x104060407f8dea 0x4c25b88bf00d6 0x168c36384f30816) (w 0x155c021807f058e 0x10c03f888f002a 0x55a00ac557002a 0x1ac269829503ea)))))) (q (q (q (q (w 0x1354342889d117e 0x1bc436a86fb02fe 0x18e41628645002a 0x5616385a3059a) (w 0x2c41fa849f00b5 0x1162020c48b0d4a 0x96c03581bf0342 0x1a1426a889d04b2)) (q (w 0x1b5c24f8055013e 0xb3431c82c50c8a 0xa5422e81a08087 0x12dc22c84c700d6) (w 0x1fac04f849f113a 0xb7202dc2cd0c72 0x54c2c6818903ea 0x75c12d806b0b26))) (q (q (w 0x75425b8295052e 0x2c021805b113a 0x105c341863f03ee 0x87c2e283028017) (w 0x100c200801903b2 0x5442c2822d0986 0x1c6c07288bb09aa 0x17dc36b849f0d86)) (q (w 0xb3431c82c50cca 0x10ac19c884a8033 0x13e427e8509071e 0x5c24f81f108b6) (w 0x168c16686550d96 0x1ac0d04017858e 0x10e0a78459052a 0x2b7444e809f0d0a)))) (q (q (q (w 0xb14322849f09aa 0x91202dc2cd0c72 0x7c412a84c30082 0x6400b84ad00b6) (w 0xb3432a86390016 0x2272005c015082e 0x191434281890086 0x3cc26a811d058a)) (q (w 0x2c24f86d50df6 0x195431f8015082e 0xb3434185bb0c72 0x5640d4400b8142) (w 0x199433883ff0802 0x142c16287350c8a 0x5636b86d9095a 0x87426780cd0889))) (q (q (w 0xb1433886451032 0xa6c2fe835f02c6 0x5416285f70d5e 0xedc3c140158016) (w 0x43c23d8163068e 0x18fc2478673134e 0x17dc33286710c72 0x1a0c14d85fd0742)) (q (w 0x1bf428582c5059a 0x5424f86d50df6 0x13bc22c400b8016 0x9d413982f3023a) (w 0x50433083c103ea 0x16ec14a82970b36 0x5616686550142 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,1794187),(2,139102583791803),(5,74961665822245421465477152),(6,1581239),(7,9297996782746332479514),(8,157240296472590),(9,7717642247),(10,2515315931222468792361985637679136),(13,837755302261817366),(14,1728663),(15,117660295028871),(16,66196621237316332162383894),(17,12550856818),(18,15101255872),(19,9335038905077034336289),(20,16711606407),(21,118211594346631),(22,136904298725409),(23,1139534413333717165),(24,202318260568112),(25,1761313),(26,524949448326762066995364200593),(27,986406528109142130),(28,62871522038245865408266374),(29,7718371366),(30,968390482211733654),(34,1950094376000815118),(35,69955653855569445169670854628402978838),(36,14315236417676849315872),(37,15101272279),(38,114859537981668596111482906),(39,9335174016365933805682),(40,7717863462),(41,4362338321),(42,864793386929291296),(43,856729468851422489244722987090),(44,103367400765086945106993167),(47,5755947167478973161532),(48,15099944983),(49,981848498159411250),(55,981890284365807643),(56,3539127),(57,9298276024068795850866),(58,9298167925031744307232),(59,1139547609016713330),(60,8302021240248908120221),(61,4401797928711388312316342732701834),(62,203421664567378),(64,98410049232918),(65,7708246677015855167254771943309368),(66,32989308600349),(68,58035117783512547746480262),(69,1318502716879800993031740314574866),(71,35737349390350),(72,14630215707),(77,136904231624737),(78,47832514355238),(79,4362338318),(80,428),(82,4612226513059197706272),(83,2147663886),(84,4612231007314452602913),(85,1139516821147631788),(86,15100985367),(87,7969961764346053001242),(97,50029926727699),(99,11437499287489785290790),(100,166030081343529),(102,202317388062793),(105,1013429777355841651),(108,11585118278275161350194),(110,166030618181646),(116,1139534411521564817),(119,123709823647777),(120,916185044643296820423945576475),(126,1116998272918495264),(127,120410953375858),(129,102816485367922),(130,56826155070416369027793036),(134,9298276029016866521177),(139,93702893101279751723859995),(141,157232310468630),(142,157232310468622),(143,157232310435854),(144,1745010702),(146,1135012671697158205),(147,1843415),(150,15033565217),(152,986388932970201202),(160,222104838832168),(166,8389091383),(171,234211372496470026),(175,136904298733725),(176,4242998862973134766086),(180,986394433816969373),(182,842271545871089778),(183,120410953105522),(184,931042135182645053182674739233),(185,819754100241612915),(187,139104933027954),(189,4027015194),(191,50031738748942),(194,1116998823077904544),(203,14094319730),(210,1121502422705201312),(211,234210822807765007),(213,134704738541683),(216,53332421337117),(217,120410684416114),(219,123159865688096),(229,222105711312945),(231,102816485294234),(233,238048629751825),(235,7083842490719061409806),(239,134704335839346),(247,202317388120144),(251,136351723864161),(252,4206100871776380796943),(257,1139534415481282705),(258,1711436585663037500),(259,100617327632498),(260,118210050547826),(261,950361788171845811),(264,6863017558368784285811),(266,6287829244992428595538186706436102),(276,12987052816778924843040),(279,202317119488048),(293,1121499123901980838),(302,3173164278885084381190),(307,53332488683552),(308,1135043459768008818),(309,9335169497371130560627),(323,986406528377864306),(324,1121520013012082833),(335,48384350666807),(338,114861309292490270379581538),(340,139103322153074),(342,37478951172067865624117276),(348,136904298438801),(349,139104932741234),(351,4612122917624860860448),(353,139102651064434),(354,413),(355,432),(358,420),(359,416),(364,1139547061542723771),(365,424),(368,14832803954),(371,119859250954267),(377,2147696662),(384,3210053252989193617426),(387,7707625170669437038695704552898632),(388,68727597850684),(398,1098998170208862322),(400,995413729243398294),(406,16442663000),(417,1121516168412733555),(420,1139534415279685789),(426,1139534415279947809),(429,118210050842771),(430,120410953130098),(434,175926223011872),(436,199019994177610),(447,3542153209056254820368),(450,123709488111773),(453,123709286916241),(454,170427993702422),(459,7718092838),(462,9298280510623979987059),(464,63779392733266),(465,139104932479090),(466,9297807598024261525520),(467,134155117191282),(470,9335169497370795016307),(471,7121285473553672781938),(478,931043344219167655751412285492),(480,921139219441970303187357696050),(481,1121530461929758904),(485,4027015218),(486,35738154827808),(487,1139547609687883890),(488,9335174000970690699378),(489,3221569574),(499,1121502422638174368),(505,9150593985088197378198),(514,136903762043084),(517,50031738748950),(520,8389550122),(521,3691331598),(522,990912328974811250),(526,50583642456090),(527,1558296054712582170),(529,136352328237113),(531,517964540790104090),(540,6936818044912748806259),(548,130872972157190267312799758),(553,202318528774209),(556,6577274922),(558,196819158507561),(560,6899902032168378056819),(561,123709554950301),(563,1441220604597633053),(564,63779392602162),(567,9298172442926029996188),(570,450577),(571,856757874586225719177231654945),(572,103366643605651),(583,35738154893344),(584,3959832602),(594,208915598835804),(596,196819158614071),(602,1288077325875019790),(603,4362534944),(604,950359589014364275),(607,986406525491798130),(610,7718404138),(613,63227422007349),(618,196820702486566),(621,139104932520117),(624,13208706526370006368314),(625,13208733547967770591296),(627,990463861641951598581708652594),(628,63225878470682),(629,517963990832963606),(633,8043618185727237685262),(637,869297544232173725),(648,309520375144662246738926862376),(652,114362498007115),(664,8120827952),(677,563013732344275036),(708,8120893496),(710,213856219643910),(711,13651153631026661179442),(715,222652312666118),(718,3449143),(721,3547451),(722,15033958433),(733,3514655),(746,3547439),(747,34456378341592113233592338),(749,1139531665762771132),(753,3547447),(755,3416379),(762,34456378341592113233592343),(766,562985691509030944),(768,3547457),(770,981886985562406939),(771,11806479223652350386217),(773,1288077325875019802),(775,563003285842886688),(781,166030215667760),(783,3514711),(788,3514715),(794,563003285842821152),(796,3449191),(797,3481959),(799,3416427),(801,1824024375511933004),(803,123155772473377),(804,1135030266030686301),(809,3416435),(810,3449203),(825,563016481593065532),(826,196820702486583),(832,1499200),(833,3408064),(862,114857251031329094979526716),(898,14629969947),(900,14832836817),(901,20267221009),(904,136354475090016),(913,206716307144792),(916,12886179873),(917,138553498378336),(918,103366643826860),(923,1013430325634900122),(924,136352328237106),(928,3547423),(930,166029947174954),(933,1121502421430042769),(935,12886081569),(937,13208985772636647456806),(939,9187347842403029745809),(948,123709353599121),(950,220455571390504),(954,7084400972809869197339),(955,1139513522008596634),(956,3514721),(968,3481903),(977,139103053766856),(979,1581110),(982,1139547610761625714),(983,1139516821147631770),(987,842273747645841542),(992,76472601740338977031028882),(993,120960977617035),(995,196820702117926),(1005,102816283836554),(1007,1918659564040838266886),(1008,234210822807764998),(1021,1139531116342493384),(1024,990912328639144083),(1032,123709756735648),(1036,208915598639164),(1039,123709488177302),(1043,123709890977992),(1051,10470162465),(1053,105565599039531),(1058,136905573990600),(1063,100617260548230),(1067,17833685210871661313736710),(1073,1117016417008984224),(1076,869297544030929050),(1080,68723839295520),(1086,118211594494102),(1089,120410617782426),(1094,1121520016703504534),(1097,199019994038346),(1102,4362567712),(1103,14161502355),(1105,4206132398073284059151),(1111,1121530462735098056),(1114,1139531116342124698),(1115,175926222979104),(1117,196820702347334),(1126,1396163716999209010),(1129,869297544366366874),(1134,10551947485560401297437),(1148,869293696008650897),(1154,12482994203),(1168,1139516821147566234),(1174,4612231004564666982459),(1182,1540279456911474743),(1209,118761685704839),(1216,123709823385745),(1219,12618090910408166268950),(1235,11806479223652350337056),(1263,76473561110659443088392348),(1268,11437499272096421175334),(1273,12765664863547799822362),(1280,1121520017039106208),(1288,123157516910631),(1294,139104596877450),(1304,123705796304985),(1305,972895731106365586),(1306,136905573728423),(1307,1139516821147680944),(1311,9187460452737296728210),(1312,199018853187643),(1324,9298167934925336166493),(1330,11879669898),(1336,869297543829495962),(1338,13356577722031506194474),(1340,138555109113961),(1342,9150598488137800417440),(1344,1121502422705283248),(1348,9298122849998177460310),(1355,139104932561077),(1356,166030618214438),(1369,869298094189404320),(1377,120410617364555),(1380,968375087236694151),(1389,14362787863),(1390,102266795638827),(1393,138546586230899),(1394,1179663),(1395,136351656640551),(1398,1396163716999208998),(1399,747734221765796387574675292166),(1400,869298093987987513),(1411,123709554950289),(1419,27179237391),(1420,123709823656081),(1423,203417369329714),(1430,869297544769151130),(1451,986394433817034909),(1457,196820299743287),(1459,111829881506892948152139803),(1461,139104597057717),(1468,869297544030847121),(1476,1121502421430018193),(1477,1135026965348057115),(1488,10552672637125198479484),(1490,138550948364331),(1493,222104838873128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13442b986430659 0x1a940a08465099a 0xb4c012869d0062 0xa4c162864504b6) (w 0x12dc14b82950532 0x1ab400586a1113a 0x190c35240178d5e 0x67c01287230282)) (q (w 0x58c12c820506a2 0x123c33986650ce2 0xa6c28582c50bfa 0x5c00586ad0d42) (w 0x10c4037400b8d46 0x116c45a80f1019e 0x33c03780d50d6a 0x18fc16686550d9e))) (q (q (w 0x24435040178d06 0xa5414b808a8033 0x36c44e81d50312 0x96c2fa40258d42) (w 0x12dc2488295052e 0x2c1798231113a 0x3f401286a10d5a 0x183c1fa80ae8017)) (q (w 0x72c02440258876 0x269c0358b170b1a 0x1a8a020c2c50bee 0x10e2d2800b8016) (w 0x1a94213843501dd 0x2c00c86a70066 0xb5c01840198086 0x12639185890ab2)))) (q (q (q (w 0x16e12c85150105 0xddc2c482d7045d 0x11941a4849907ea 0x1abc03fc4ad0246) (w 0x1ab416286450e52 0x175a041c00b0086 0x16c17f83fd053e 0x181c06c892d009a)) (q (w 0x10741ca86a10536 0xb1433886650bee 0x5c2026c2c70b46 0xff41bf81ef0ab2) (w 0x134220843f0092 0x1914097812b0d4a 0x12b401982c50cca 0x6435689050106))) (q (q (w 0x1ca200cc6a70016 0xb1432286ad00fe 0xa6c0248818809b 0x1e41fa86a10d5e) (w 0x134356874f0712 0x199433880430e52 0x2c09182c50c8a 0x1cda005c6a30032)) (q (w 0x102c3534019819e 0x20444138a008087 0x1360a68b8a8093 0x7c42748155022d) (w 0xb342ce81890f4e 0x31a02dc2c70baa 0xcc352869f02aa 0x165c2f94079801a))))) (q (q (q (q (w 0x73442b823c80ff 0x37c30d815503a2 0xb1c2ea82cd0b3a 0x12d4036860b017a) (w 0x215a041c0a10b76 0x1e9a045c1d1039a 0x16c14386a50106 0x6242094083801a)) (q (w 0x724578823a8177 0x5ec149861b02aa 0xb342ce80bb0226 0x1a7c09182c70baa) (w 0x1a7c05e80bb801a 0xa1c35280830183 0x5ea041c05b001a 0x13cc20584911146))) (q (q (w 0x16c00686050d8e 0x22c1e940c78106 0x2e411a806b0312 0x1341798491023a) (w 0x22a026c0a10b76 0x554209811700da 0x16740c480df0c36 0x22e16385d5059a)) (q (w 0x15c1de816510ad 0xe3c0ce82af01ee 0x65c1e985f30cbe 0x8cc0358b170746) (w 0x2e40f381e9046a 0x12440bd811d0166 0x1342ab808b05e6 0x28433285bb0c52)))) (q (q (q (w 0x62416880c7058a 0x1a92026c08300b6 0x3402680330182 0x15e1bc8306809b) (w 0x16e01980a90d49 0x24c10b81f90239 0x12440bd82f30b76 0x13435040838142)) (q (w 0x2e4059825c809b 0x1b40b0408b817a 0xb342ce80a7047a 0x7ac18080508173) (w 0x8f41cb84b103e6 0x1674361815509c2 0x852060c2cd0c72 0xfe01f815500da))) (q (q (w 0x47a063c08b0f8d 0x1d042f1811b007e 0x32e030804c807f 0xbca06cc00d0d86) (w 0x1a843d380910196 0x32c00c82f28123 0x66006804d0d3e 0x1a9405e80bb0d41)) (q (w 0x2ee006869f0066 0x2c64226807b104d 0x19c09c8389160e 0xc02680a70036) (w 0x80c007401b8032 0x1ac438580d50d16 0x6c06c80cb15ba 0x13416385d50032)))))) (q (q (q (q (q (w 0x9a2007c0bb001a 0x4dc074876900f2 0x38c57281208033 0x1a8402180190d4e) (w 0x187c2f1893d071e 0xfd435280a1058e 0x57c231838500c2 0x134006869f026e)) (q (w 0x3c0484019801e 0xccc20f86a68037 0x10d414f82fd06ea 0xe245838b1907ea) (w 0xb9c09080670246 0x1a9434f80bd001e 0x3401980a10c52 0x6400d8837009a))) (q (q (w 0x132c20c8282801f 0x6616385a303da 0x6e1d1820b0575 0x13f41c78ac308b1) (w 0x522021c2cd0caa 0x103c0244035806a 0xcc35240499022 0xe2c4318034809b)) (q (w 0x2e007800a806b 0x1692030c00f0d45 0xf444ef4079801e 0x227425b8293049a) (w 0xa243a7407b82ee 0x3c01640918246 0x1db40f984e68177 0x2a640cc80130fc2)))) (q (q (q (w 0x12c41b2824f01ba 0x1b3c02a8155095a 0x8c4007849f09c2 0xb1c2ea82c50bee) (w 0x4e16686550c72 0x138c30d84e51481 0x27a2065c231093e 0xf2c0aa861b05a6)) (q (w 0x4c06580d583e2 0xb1c2f185d5001e 0xb3c31f82cd0c72 0x32c36740138aae) (w 0x18e416385d5001e 0x32e167863f059a 0x1f8427e82190741 0x2fc05b8a9907b2))) (q (q (w 0x3040aa84a90962 0x1754118849f09c2 0xb3432a8639058e 0x4c02680d50196) (w 0x32c16385e30baa 0xddc03383748027 0x37405bc2fd0666 0x554254889308a6)) (q (w 0xb14322849f0db2 0xb3431c82c70baa 0x4c06582cf0c7e 0x17542f180cb01aa) (w 0x88c54b4013858e 0x4c11883a30036 0x29200dc6af0016 0x6c00580130a6a))))) (q (q (q (q (w 0x1e4009c0610d42 0x1ca4048800a8037 0x4e009801b001e 0xafc352401b8d3e) (w 0x1b9436e806f004a 0x1b92048c00f0d9e 0x24436f40a586d2 0xc0984091801e)) (q (w 0x183c0668056817f 0x1b4c267843b0c6a 0x19c432286d90daa 0x3c41d40c1858a) (w 0x1a3415c81248197 0x1c40e983cd01ab 0x6c00786cf03aa 0x35444e40718016))) (q (q (w 0x356005800f00a6 0xbcc0f380b1109d 0x1b942f380170506 0x32c24f84110d06) (w 0x2c014800f0d9e 0x197c1e040178036 0x1b40358b170002 0x27c329821b0003)) (q (w 0x240468683113a 0x4c007849f00aa 0x6c00580290a6a 0x5743ef40d98006) (w 0x1ac0048211011a 0xa5414b824d00da 0x3c44e84b703ae 0x136c001802903aa)))) (q (q (q (w 0x155c06c800b0036 0x2340d340d9802e 0x2404f845d0822 0xb3431c849f0db2) (w 0x37625b889d0436 0x1ac5d2815707a5 0x75c14b8871011a 0x12dc10d80dd0012)) (q (w 0x3640ea800f113a 0x6c0058029002e 0x1b403f408d8006 0xcd426981f5055e) (w 0x124400c81b102fe 0x1b7422c84c502f6 0x32c36f849f00de 0x66046800f0d9e))) (q (q (w 0x30c1cc809309f9 0x27c329821b0002 0x1543698683113a 0x14d4009800f093e) (w 0x6241e9407f8016 0x124206ec06b02ae 0x37206dc1f501b6 0x12dc0eb821b052e)) (q (w 0x36c00781d5113a 0x66046801900fe 0xde428840db8aae 0x10ec0c1854b019a) (w 0x114c44e821b08ba 0x1543698411099e 0x191431c8871093e 0xb1416680750032))))))) (q (q (q (q (q (q (w 0x36c0468091001e 0x15601480be8033 0x1bc04140758016 0x1be009800f0d9e) (w 0xaec12683c300f5 0x30403dc4b702ee 0x1ba046c00b0a6a 0x1ee005807500f6)) (q (w 0x1ec041cb8b0105 0x1d4037808d10e2 0x15400d406f8026 0x6403740558016) (w 0x6cc03b40198036 0xa40018009040e 0x127c064801480df 0x12dc16385d50312))) (q (q (w 0x36403f8015913a 0x1842ab800b0a6a 0x5c438801480c3 0x184038800b0a6a) (w 0x21435a40158032 0x1c2c34782b9024a 0x175400786cf0196 0x22ba007c00b058e)) (q (w 0xaec18e801d103e 0x5e03781770552 0x3a02ac01500a9 0x6c00c8015002e) (w 0x21c4041400f8016 0x5400b801301aa 0x154005801b0032 0x2ec03c800f801e)))) (q (q (q (w 0x9c4005c00f0016 0x4e39584c4801f 0x2a00ac1690015 0x40c005401783fa) (w 0x6e158800a8033 0x2a02ac16d0015 0x3ac005406181da 0x1c6073800a80df)) (q (w 0x2a03ac2b50015 0xa3c00540778516 0x1ee146800a80f3 0x2a03fc2910015) (w 0xa140054083856e 0x23644f800a810b 0x2a048c8010015 0x28dc00540bb9242))) (q (q (w 0x306434800a817f 0xab2065c4790015 0x2cb400540d5801e 0x36e5bc800a81b3) (w 0x2a06ec35b0015 0x1f0400540df85b2 0x3963ed800a81c7 0x2a073c4390015)) (q (w 0x234c00540e994e2 0x3b6396800a81d7 0x2a011c0230015 0x118400540ef8496) (w 0xbe017800a81e3 0x2a079c2090015 0x2d5c00540f58f5e 0x7e00f800a81ef))))) (q (q (q (q (w 0x2a002c0050015 0xf9c00540f9854a 0x3f60e7800a81f7 0x2a055c0ab0015) (w 0x13ec0054101875e 0x41e3db800a8207 0xfa005c7770015 0x3c000403f801e)) (q (w 0x24c04a8b1e8003 0x42656d80a6801f 0x3fc01b80730011 0x1e8c2ed87fa806f) (w 0x1f0a01ec87d007a 0x3fc01b853305c2 0x2201bc35d074e 0x1044366406180c2))) (q (q (w 0x42e149807880e7 0x1b32087c4110ded 0x1b02088c6cb0612 0x60403c4113894a) (w 0x2e0058728822b 0x299450e81ab017d 0x12e4051800707da 0x2fe07a800502e6)) (q (w 0x43c356805f0d5d 0x3ac07282930006 0x50c136405f80f6 0x1c532819105d6) (w 0x60402f808502e6 0x1c1434e405f817e 0x1d2c56d812305e6 0x93404040eb9712)))) (q (q (q (w 0x35c28481128103 0x19c41a180af108a 0x237434e40af858a 0x99c1fa80af0d4a) (w 0x4e409980130c92 0x43c05085bb00e6 0x104434d40138246 0x1cc0aa81c700d2)) (q (w 0x1a92057c2db0f22 0x233404888830642 0x5cc25c80a3049a 0x64407280d903ce) (w 0x36c3ab40d78006 0x2bc0c0801301b3 0x604039805f01ae 0x4e166859d017e))) (q (q (w 0xb1433888190d5d 0x8a4508405f8c92 0x8f4091813915ce 0xdc43528adb010e) (w 0x10d4190806506d6 0x1c04888830866 0xfb4025805e80cb 0x1a9457180628097)) (q (w 0x78403286ad0096 0x3a42ce80a10ef2 0x28c04680c10292 0x39c149811101e2) (w 0x4c05d807f03ce 0x11d434c404b859a 0x18e53c8b6280bf 0x444025805f0612)))))) (q (q (q (q (q (w 0x4c05d80e70526 0x1b32025c2db0c76 0x2b6c1c6405f80c6 0x220c40c83210d9a) (w 0x6dc1f640638122 0x4e452c806301d6 0xb14338874b0246 0x23414982cd0b3a)) (q (w 0x24421a806280cb 0xb342ce82c50ce2 0x6fc20840638526 0x2b6c34f8109047a) (w 0xb342ce888d106e 0x1940318ba10d7a 0xa4c04681e70146 0x39c078807f0292))) (q (q (w 0x16ec05d80e90182 0x12c16286710142 0x227435140138026 0x2e14980850016) (w 0x4c03d81e70e71 0x1d12005c0130016 0x104402f404b83aa 0x2c0c082db0c76)) (q (w 0x18e085889c8017 0x1b12032c0130d45 0x18c03dc6e30cea 0x2c00982db0c76) (w 0x9c25c807e80c7 0x2d8c1aa8710804f 0x2f4097804707ea 0x18ec351804d0066)))) (q (q (q (w 0x1a7c01382db059a 0x2e005801300c6 0x9e16d863b00f5 0x133c0ea80310d59) (w 0x9c02f82c50c8a 0x4c00582db0c76 0xa4c08a804a8017 0xb6c3c88027913a)) (q (w 0x25c021403180ca 0x1e417986c70302 0x127c000800f0186 0x2c29a80450062) (w 0x1a0c32982c70aae 0x12dc10d82930026 0x603281d5113a 0x12c40c5808b0171))) (q (q (w 0x5542088397095e 0xb6c31d86e509c6 0x2e16d8791004e 0x224c0df80b7072d) (w 0x127c039809f08a6 0x18fc00586cd0d8a 0x416286450d06 0x2c5c5d540018026)) (q (w 0x1e4420983d30192 0x1fa005c15505b6 0x7cc0f5800b0302 0x554576823d03ce) (w 0x13405e82cd0b3a 0x6000800b8d3e 0x51c055822716d5 0x18ec26a86ac801f))))) (q (q (q (q (w 0x3f2009c15505b6 0x2a040e487450302 0xb6c3c880130036 0x9e18a808a8027) (w 0x2e45b183970316 0x1a8c45b82531532 0x18ec3c882c50bee 0x4e009815505b6)) (q (w 0xbf41bb851908b1 0x135445d8531037e 0xc603382db0c76 0x2c00080130d3d) (w 0x2e06d81488003 0x4e03480410d31 0x5545b18027072d 0x1ac17982db0c76))) (q (q (w 0x33c05085bb023a 0x362013c69f0002 0x4344c3404381f6 0x1a0401340458dee) (w 0x1d040088448808f 0x26404b858e8023 0xbcc053806d0082 0x11a2025c2cd0caa)) (q (w 0x14202fc093012a 0x42028c1bb037a 0xbca008c2c703aa 0x2bbc06a80d100be) (w 0x2a64284815d0332 0x3bc0a58a3502b6 0x22740ea824d0436 0x1b416385d5096e)))) (q (q (q (w 0xa42ab80470022 0x2d9c36e4011804e 0x33c42780f903ce 0x34053811d0162) (w 0xb1433880a10b76 0xb3c31f82cd0caa 0x19605a80c280c7 0x3bc0ad81450739)) (q (w 0x11c01484b7049a 0x392008c0270022 0x184014c003020e 0x17c02040618006) (w 0x1bb43778a890096 0x9ac124404180da 0x29c08e80b10eea 0x155c05085bb001a))) (q (q (w 0x12c02880308097 0x1b8c26a814b005e 0x12e1668639001a 0x29453a81bf00c5) (w 0x1b7c26a804b0dca 0x3437186dd093e 0xb3c31f82cd0c72 0x754018404b83ee)) (q (w 0x14637d849f013e 0xbc07680170759 0x1c0c24f8030802f 0x4d402e8038805f) (w 0x17c06140318712 0x4c34c8693074a 0xbc233869d0062 0x1b41498009002e)))))))) (q (q (q (q (q (w 0x27c44e81d500ce 0x34c02980dd0c02 0x1840fb804b00a2 0xa4c44e4031858e) (w 0x32c4274017802e 0x412004c1070012 0x1c09a805d0112 0x194349400780e2)) (q (w 0x22009c06d0026 0x119c34e8013000e 0x19c0208293005e 0x180404f889d03aa) (w 0x7dc028801700a6 0xb1c0308031001a 0x1e0138011008e 0x16240a5824d1591))) (q (q (w 0x2600686e309aa 0x12dc126807d048d 0xe3c06282cd0caa 0xfd4004801f0056) (w 0x18e4003801f12e6 0x1e0088027059a 0x3dc00a80751565 0x48c00586468013)) (q (w 0x40c47c812c8017 0x2e09180fb0016 0x1a008c729000d 0x7c01440138b4a) (w 0xcc008806f0002 0x1d2c0054015800e 0x28443a9400b8246 0x191c005869d0252)))) (q (q (q (w 0x2e1668639001a 0x2c02486750d59 0x403782cd0c72 0x48c00a800d0d3e) (w 0x1c4532400b800e 0x11dc21a8980802b 0x187c091846307ea 0x1d3c02680a10c52)) (q (w 0x1c00980110d4e 0x16c37a40118016 0x284401d40138de2 0x11400980590e22) (w 0x14050861f0136 0x1a7c05e81210066 0x27ca009c04d001a 0x4c35384eb1462))) (q (q (w 0x1a7c00080bd019e 0x2843148011001a 0x1c02681230016 0x1e01f82c68003) (w 0xce41ba87090829 0x154202830b097e 0x3fc079816f1466 0xe00180010046)) (q (w 0x1a7c003c001000d 0x2cc1298aee8017 0x1b434f821b02aa 0x12dc44e808f0baa) (w 0x4011800b058e 0x272005c6a303aa 0x108c34f804d02aa 0x8c00585a5005a))))) (q (q (q (q (w 0x28fc027400b8002 0xc15d8361003a 0x3cc04183cf0f5a 0x46000800b000a) (w 0x2c41fa80210d51 0x20c07f803d1466 0x400280f30586 0x38a009c00b001a)) (q (w 0xfcc34381df0266 0x4c23a803f0162 0x37c00280f30586 0x44163800f030a) (w 0x49c000800b0106 0x3434f800b000a 0x15c31a400f8016 0xc353843b0c1e))) (q (q (w 0x133c01f80cd15b6 0x3c00686af0d52 0x19c432282c70a6a 0xe000800b058a) (w 0xb1c00680ad007d 0x1a7c00180010016 0xfa001c00b001a 0x3c000803715b6)) (q (w 0x2c0068003058e 0x38420080c68023 0x1ab435480250c1e 0xfc56d86a70d5e) (w 0xb1c31c801102aa 0xc0078001059a 0x1a001c00b001a 0x2c0068003015a)))) (q (q (q (w 0xe005800d0d3e 0x1e176808100ed 0x1435480a90d5d 0x3434f804d0066) (w 0xc005809b0d5a 0x1d40d28006801f 0x1a7c0918043106e 0x34001803315b6)) (q (w 0xcc01a80118016 0x48c004883701b6 0x4e005800f0006 0x4c00c801b01d9) (w 0x20dc06d8b190896 0xc09180010012 0x1a004c00b001e 0x1d40808103002a))) (q (q (w 0x11bc1c48a7c800f 0xcc0028123106e 0x3c0088009000e 0xcc091800115b6) (w 0x2c00680030d3e 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h31 h39 h55 h59 h61 h76 h79 h95 h111 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u103 := (R (R (R Z3928 u12 12) u39 39) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u23 := (R (R (R Z3922 u12 12) u76 76) u87 87)
  have u51 := (R (R (R Z3934 u12 12) u76 76) u115 115)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have u56 := (R (R (R Z3936 u12 12) u76 76) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1268,Z2240,Z3619⟩,⟨Z400,(R (R Z1471 u31 31) u61 61),Z2450,Z3884⟩,⟨Z700,(R u51 Z1766 51),(R (R (R Z2959 u113 113) u123 123) u125 125),Z4166⟩,⟨Z1023,(R u103 Z2039 103),(R u63 (R u56 Z3269 56) 63),Z1023⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R Z2302 u61 61),Z3724⟩,⟨(R u65 Z443 65),Z1509,(R u51 Z2598 51),(R (R Z3924 u12 12) u76 76)⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1827 98),Z2995,(R (R u15 Z750 15) u31 31)⟩,⟨(R u18 Z1094 18),Z2096,Z3337,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1375,Z2337,Z3806⟩,⟨(R Z536 u12 12),Z1538,(R u53 Z2707 53),Z3960⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1903 u97 97) u117 117),(R Z3094 u59 59),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2137 34),Z3491,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z294 u66 66),Z1425,Z2369,Z3849⟩,⟨(R u15 Z633 15),Z1643,(R u56 Z2870 56),Z4076⟩,⟨(R u18 Z973 18),(R u98 Z1948 98),(R Z3200 u61 61),(R u18 Z973 18)⟩,⟨Z1225,(R Z2196 u59 59),Z3578,Z1225⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1280,Z2255,Z3635⟩,⟨Z404,Z1490,Z2459,Z3896⟩,⟨Z720,Z1781,Z2965,Z720⟩,⟨(R u53 (R u23 Z1038 23) 53),(R u103 Z2046 103),(R u63 (R u56 Z3273 56) 63),(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1325 82),Z2320,Z3739⟩,⟨(R u65 Z450 65),Z1516,(R (R (R u51 Z2620 51) u55 55) u59 59),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u15 Z781 15),(R u98 Z1837 98),Z3004,(R u15 Z781 15)⟩,⟨(R u82 Z1109 82),Z2109,Z3380,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1392 u95 95) u123 123),Z2345,Z3829⟩,⟨(R (R Z560 u76 76) u79 79),Z1542,(R (R (R u53 Z2724 53) u55 55) u61 61),Z4041⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),Z3113,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R u98 Z2152 98),Z3510,Z1182⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z1438,Z2375,Z3861⟩,⟨Z653,(R Z1653 u95 95),(R u56 Z2878 56),Z4115⟩,⟨Z995,(R u103 Z1985 103),Z3222,Z995⟩,⟨Z1236,Z2211,Z3594,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1286 u81 81),(R Z2271 u76 76),Z3644⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2479,Z3907⟩,⟨(R u15 Z725 15),(R u34 Z1800 34),Z2971,(R u15 Z725 15)⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2067,Z3319,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1341,(R (R Z2326 u111 111) u125 125),Z3760⟩,⟨Z512,Z1527,(R u56 (R u51 Z2654 51) 56),Z3944⟩,⟨Z791,Z1850,(R Z3016 u114 114),Z791⟩,⟨(R u82 Z1119 82),(R Z2116 u97 97),Z3456,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1398,Z2359,Z3833⟩,⟨(R u15 Z619 15),Z1606,(R u56 (R u53 Z2756 53) 56),Z4054⟩,⟨(R u51 Z926 51),(R u34 Z1922 34),(R Z3121 u123 123),(R u51 Z926 51)⟩,⟨(R u56 (R u23 Z1189 23) 56),(R u98 Z2160 98),Z3540,(R u56 (R u23 Z1189 23) 56)⟩⟩,⟨⟨(R u103 Z333 103),Z1447,Z2381,Z3873⟩,⟨(R Z665 u79 79),(R (R Z1657 u95 95) u128 128),(R u56 (R Z2884 u55 55) 56),Z4124⟩,⟨(R u82 Z1000 82),(R u119 (R u103 Z2000 103) 119),(R (R Z3227 u125 125) u128 128),(R u82 Z1000 82)⟩,⟨Z1248,(R (R Z2221 u111 111) u123 123),Z3602,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1297 18),Z2294,Z3691⟩,⟨(R u1 Z424 1),Z1503,(R (R Z2485 u111 111) u128 128),Z3916⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1811 34),(R Z2990 u50 50),(R (R u15 Z745 15) u31 31)⟩,⟨(R u18 Z1081 18),Z2083,Z3327,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1364 u31 31) u59 59),Z2331,Z3787⟩,⟨(R u15 Z529 15),Z1533,(R u56 Z2665 56),Z3951⟩,⟨Z823,(R u103 Z1880 103),Z3087,Z823⟩,⟨(R u23 Z1130 23),(R u34 Z2125 34),Z3464,(R u23 Z1130 23)⟩⟩,⟨⟨Z244,Z1407,Z2364,Z3840⟩,⟨Z628,(R Z1628 u31 31),(R u56 Z2768 56),Z4064⟩,⟨Z951,(R u98 Z1938 98),Z3194,Z951⟩,⟨(R u56 Z1197 56),Z2185,Z3559,(R u56 Z1197 56)⟩⟩,⟨⟨Z377,Z1464,(R u63 (R u15 Z2398 15) 63),Z3880⟩,⟨Z680,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z4138⟩,⟨(R u82 Z1010 82),(R u56 Z2025 56),(R u63 Z3265 63),(R u82 Z1010 82)⟩,⟨(R Z1259 u17 17),Z2228,Z3615,(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1273,Z2250,Z3620⟩,⟨Z401,(R (R Z1473 u31 31) u61 61),Z2453,Z3885⟩,⟨Z701,(R (R Z1768 u33 33) u39 39),(R (R (R Z2960 u113 113) u123 123) u125 125),Z4167⟩,⟨(R u53 (R u23 Z1027 23) 53),(R u103 Z2041 103),(R u63 Z3270 63),(R u53 (R u23 Z1027 23) 53)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1319 82),Z2307,Z3733⟩,⟨(R u65 Z446 65),Z1510,(R (R (R u51 Z2615 51) u55 55) u59 59),(R (R Z3925 u12 12) u76 76)⟩,⟨Z777,(R u98 Z1828 98),Z2997,Z777⟩,⟨(R u82 Z1103 82),Z2102,Z3339,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1381,Z2339,Z3823⟩,⟨Z554,Z1539,(R u53 Z2719 53),Z4034⟩,⟨(R u82 Z906 82),Z1905,(R Z3096 u59 59),(R u82 Z906 82)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u98 Z2145 98),Z3493,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),Z1427,Z2370,Z3854⟩,⟨(R u15 Z634 15),Z1644,(R u56 Z2871 56),Z4077⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R Z3201 u61 61),(R u18 Z981 18)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2198,Z3579,(R (R Z1230 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z88,(R Z1282 u81 81),Z2257,Z3639⟩,⟨Z405,(R (R Z1495 u95 95) u125 125),Z2460,Z3901⟩,⟨Z721,(R u103 Z1790 103),Z2966,Z721⟩,⟨(R u53 (R u23 Z1039 23) 53),Z2052,(R u63 Z3274 63),(R u53 (R u23 Z1039 23) 53)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3741⟩,⟨(R u65 Z452 65),Z1521,Z2647,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u15 Z785 15),(R u98 Z1838 98),Z3007,(R u15 Z785 15)⟩,⟨(R u82 Z1113 82),(R Z2112 u97 97),Z3397,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),Z2356,Z3830⟩,⟨(R (R Z561 u76 76) u79 79),Z1547,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4048⟩,⟨Z917,(R u34 Z1916 34),(R (R Z3118 u123 123) u128 128),Z917⟩,⟨(R u23 Z1184 23),(R u98 Z2154 98),Z3536,(R u23 Z1184 23)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R Z1441 u76 76),Z2376,Z3864⟩,⟨Z654,(R (R Z1654 u95 95) u128 128),(R u56 (R Z2880 u55 55) 56),Z4121⟩,⟨(R u82 Z997 82),(R u119 (R u103 Z1987 103) 119),(R (R Z3224 u125 125) u128 128),(R u82 Z997 82)⟩,⟨Z1239,(R (R Z2217 u111 111) u123 123),Z3595,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1288,(R Z2273 u76 76),Z3651⟩,⟨(R u1 Z420 1),Z1500,(R (R Z2482 u111 111) u128 128),Z3908⟩,⟨(R u15 Z726 15),(R u34 Z1801 34),Z2977,(R u15 Z726 15)⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),Z2076,Z3323,(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z174,Z1344,(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨(R u15 Z524 15),Z1528,(R u51 Z2655 51),Z3945⟩,⟨Z817,Z1852,(R Z3017 u114 114),Z817⟩,⟨(R u82 Z1120 82),Z2117,Z3460,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1399,Z2361,Z3835⟩,⟨(R u15 Z620 15),Z1617,(R u56 (R u53 Z2757 53) 56),Z4055⟩,⟨(R u23 Z934 23),(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),(R u23 Z934 23)⟩,⟨(R u23 Z1190 23),(R u98 Z2161 98),Z3542,(R u23 Z1190 23)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1452,(R u63 Z2385 63),Z3874⟩,⟨(R Z666 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,Z4130⟩,⟨(R u82 Z1007 82),(R u119 (R u103 Z2003 103) 119),(R Z3229 u128 128),(R u82 Z1007 82)⟩,⟨Z1251,(R (R Z2222 u111 111) u123 123),Z3603,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1299 18),(R Z2297 u61 61),Z3718⟩,⟨(R u65 Z437 65),Z1504,(R (R Z2486 u111 111) u128 128),Z3917⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1813 34),(R Z2991 u50 50),(R (R u15 Z747 15) u31 31)⟩,⟨(R u18 Z1083 18),Z2091,Z3328,(R u18 Z1083 18)⟩⟩,⟨⟨Z194,(R (R Z1366 u31 31) u59 59),Z2332,Z3789⟩,⟨(R u15 Z530 15),Z1534,Z2693,Z3952⟩,⟨(R (R Z824 u76 76) u79 79),(R u103 Z1882 103),Z3091,(R (R Z824 u76 76) u79 79)⟩,⟨(R u23 Z1132 23),(R u34 Z2128 34),Z3465,(R u23 Z1132 23)⟩⟩,⟨⟨(R Z272 u2 2),Z1412,Z2365,Z3841⟩,⟨(R u15 Z630 15),(R Z1629 u31 31),Z2799,Z4068⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u98 Z1942 98),Z3195,(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨(R u56 Z1200 56),(R Z2191 u59 59),Z3560,(R u56 Z1200 56)⟩⟩,⟨⟨Z378,(R Z1468 u31 31),(R u63 (R u15 Z2401 15) 63),Z3881⟩,⟨Z681,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),Z4139⟩,⟨(R u82 Z1011 82),(R u56 Z2028 56),(R u63 (R u56 Z3266 56) 63),(R u82 Z1011 82)⟩,⟨(R Z1260 u17 17),Z2229,Z3616,(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1274,Z2252,Z3632⟩,⟨Z402,Z1478,Z2456,Z3886⟩,⟨Z718,(R u103 Z1777 103),(R (R Z2961 u123 123) u125 125),Z718⟩,⟨(R u53 Z1032 53),(R u103 Z2042 103),(R u63 Z3271 63),(R u53 Z1032 53)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1322 82),Z2309,Z3735⟩,⟨(R u65 Z447 65),Z1513,(R (R (R u51 Z2616 51) u55 55) u59 59),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u15 Z779 15),(R u98 Z1829 98),Z2998,(R u15 Z779 15)⟩,⟨(R u82 Z1107 82),Z2103,Z3341,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1389 u95 95) u123 123),Z2341,Z3826⟩,⟨Z558,Z1540,(R (R (R u53 Z2721 53) u55 55) u61 61),Z4035⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z3111,(R u82 Z907 82)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u98 Z2148 98),Z3495,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1429,Z2371,Z3858⟩,⟨Z651,Z1646,(R u56 Z2872 56),Z4078⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),Z3220,(R u18 Z983 18)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2200,Z3589,(R (R Z1231 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1283 u81 81),Z2261,Z3641⟩,⟨Z406,(R (R Z1496 u95 95) u125 125),Z2474,Z3902⟩,⟨Z722,(R (R Z1796 u97 97) u115 115),Z2968,Z722⟩,⟨Z1057,Z2055,Z3317,Z1057⟩⟩,⟨⟨Z139,(R u82 Z1332 82),(R Z2324 u111 111),Z3756⟩,⟨(R (R Z507 u66 66) u76 76),Z1525,(R u56 (R u51 Z2652 51) 56),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u15 Z786 15),(R u98 Z1839 98),(R Z3013 u114 114),(R u15 Z786 15)⟩,⟨(R u82 Z1114 82),(R Z2114 u97 97),Z3399,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1394,Z2357,Z3831⟩,⟨(R (R Z563 u76 76) u79 79),Z1551,Z2753,Z4049⟩,⟨(R u23 Z922 23),(R u34 Z1917 34),(R (R Z3119 u123 123) u128 128),(R u23 Z922 23)⟩,⟨(R u56 (R u23 Z1186 23) 56),(R u98 Z2157 98),Z3538,(R u56 (R u23 Z1186 23) 56)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R Z1444 u76 76),Z2377,Z3866⟩,⟨Z663,(R (R Z1655 u95 95) u128 128),(R u56 (R Z2881 u55 55) 56),Z4122⟩,⟨(R u82 Z998 82),(R u119 (R u103 Z1990 103) 119),(R (R Z3225 u125 125) u128 128),(R u82 Z998 82)⟩,⟨Z1242,(R (R Z2219 u111 111) u123 123),Z3596,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1290 18),(R Z2275 u76 76),Z3665⟩,⟨(R u1 Z421 1),Z1501,(R Z2483 u111 111),Z3909⟩,⟨(R u15 Z729 15),(R u34 Z1802 34),Z2978,(R u15 Z729 15)⟩,⟨Z1076,Z2077,Z3324,Z1076⟩⟩,⟨⟨Z186,Z1355,Z2329,Z3763⟩,⟨(R u15 Z525 15),Z1529,(R u51 Z2656 51),Z3946⟩,⟨Z818,(R u53 Z1872 53),Z3071,Z818⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),Z3462,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1401,Z2362,Z3837⟩,⟨(R u15 Z621 15),Z1620,(R u53 Z2762 53),Z4056⟩,⟨(R u51 (R u23 Z935 23) 51),(R u98 Z1936 98),(R Z3123 u128 128),(R u51 (R u23 Z935 23) 51)⟩,⟨(R u56 (R u23 Z1191 23) 56),Z2170,Z3543,(R u56 (R u23 Z1191 23) 56)⟩⟩,⟨⟨Z353,Z1453,(R u63 (R u15 Z2392 15) 63),Z3875⟩,⟨(R Z670 u79 79),(R u98 Z1735 98),Z2922,Z4131⟩,⟨(R u82 Z1008 82),(R (R u103 Z2006 103) u111 111),(R u63 Z3235 63),(R u82 Z1008 82)⟩,⟨Z1254,Z2223,Z3613,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1303 18),(R Z2299 u61 61),Z3719⟩,⟨(R u65 Z440 65),Z1506,(R Z2487 u128 128),(R (R Z3918 u12 12) u76 76)⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1814 34),Z2992,(R (R u15 Z748 15) u31 31)⟩,⟨(R u18 Z1087 18),Z2093,Z3333,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1367 u31 31) u59 59),Z2333,Z3801⟩,⟨(R u15 Z531 15),Z1535,(R (R (R Z2695 u114 114) u115 115) u120 120),Z3958⟩,⟨(R (R Z825 u76 76) u79 79),Z1887,(R Z3092 u59 59),(R (R Z825 u76 76) u79 79)⟩,⟨(R u23 Z1135 23),(R u34 Z2131 34),Z3467,(R u23 Z1135 23)⟩⟩,⟨⟨Z275,Z1421,Z2367,Z3847⟩,⟨(R u15 Z631 15),(R Z1630 u31 31),(R (R (R Z2800 u114 114) u117 117) u120 120),Z4069⟩,⟨Z970,(R u98 Z1943 98),(R Z3198 u61 61),Z970⟩,⟨(R u56 Z1202 56),(R Z2193 u59 59),Z3574,(R u56 Z1202 56)⟩⟩,⟨⟨Z395,(R (R Z1469 u31 31) u61 61),Z2435,Z3882⟩,⟨Z694,Z1746,(R (R Z2938 u59 59) u61 61),Z4140⟩,⟨(R u82 Z1012 82),(R u56 Z2031 56),(R u63 Z3267 63),(R u82 Z1012 82)⟩,⟨Z1262,Z2231,Z3617,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1277,Z2254,Z3633⟩,⟨Z403,Z1479,Z2458,(R (R Z3895 u12 12) u76 76)⟩,⟨Z719,(R u103 Z1779 103),(R (R (R Z2964 u113 113) u123 123) u125 125),Z719⟩,⟨(R u23 Z1037 23),(R u103 Z2044 103),(R u63 (R u56 Z3272 56) 63),(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1323 82),Z2311,Z3737⟩,⟨(R u65 Z449 65),Z1515,(R (R (R u51 Z2619 51) u55 55) u59 59),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u15 Z780 15),(R u98 Z1836 98),Z3003,(R u15 Z780 15)⟩,⟨(R u82 Z1108 82),Z2106,Z3352,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),Z2343,Z3828⟩,⟨(R (R Z559 u76 76) u79 79),Z1541,(R (R (R u53 Z2722 53) u55 55) u61 61),Z4040⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3112,(R u82 Z910 82)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2151 98),Z3496,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1433,Z2374,Z3860⟩,⟨Z652,Z1649,(R u56 Z2874 56),Z4114⟩,⟨(R u18 Z985 18),Z1955,Z3221,(R u18 Z985 18)⟩,⟨Z1235,Z2205,Z3591,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1285 u81 81),Z2266,Z3642⟩,⟨(R u1 Z408 1),(R (R Z1497 u95 95) u125 125),Z2476,Z3903⟩,⟨Z723,Z1799,Z2969,Z723⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),Z2064,Z3318,(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),Z1337,(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨(R (R Z509 u66 66) u76 76),Z1526,(R u56 (R u51 Z2653 51) 56),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u15 Z787 15),(R u98 Z1840 98),(R Z3015 u114 114),(R u15 Z787 15)⟩,⟨(R u82 Z1115 82),(R Z2115 u97 97),Z3427,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1395,Z2358,Z3832⟩,⟨Z618,Z1552,(R u56 (R u53 Z2755 53) 56),Z4050⟩,⟨(R u51 (R u23 Z924 23) 51),(R u34 Z1918 34),(R (R Z3120 u123 123) u128 128),(R u51 (R u23 Z924 23) 51)⟩,⟨(R u23 Z1187 23),(R u98 Z2158 98),Z3539,(R u23 Z1187 23)⟩⟩,⟨⟨(R u103 Z330 103),(R Z1446 u76 76),Z2380,Z3868⟩,⟨Z664,(R (R Z1656 u95 95) u128 128),(R u56 (R Z2883 u55 55) 56),Z4123⟩,⟨(R u82 Z999 82),(R u119 (R u103 Z1994 103) 119),(R (R Z3226 u125 125) u128 128),(R u82 Z999 82)⟩,⟨Z1247,(R Z2220 u123 123),Z3601,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1293 18),Z2276,Z3670⟩,⟨(R u1 Z423 1),Z1502,(R (R Z2484 u111 111) u128 128),Z3915⟩,⟨(R u15 Z735 15),(R u34 Z1810 34),(R Z2989 u50 50),(R u15 Z735 15)⟩,⟨(R u18 Z1077 18),Z2080,Z3325,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z1363 u31 31) u59 59),Z2330,Z3784⟩,⟨Z528,Z1530,(R u56 Z2664 56),Z3950⟩,⟨Z819,(R (R Z1874 u33 33) u39 39),Z3085,Z819⟩,⟨Z1126,(R u34 Z2122 34),Z3463,Z1126⟩⟩,⟨⟨(R u65 Z239 65),Z1403,Z2363,Z3839⟩,⟨(R u15 Z622 15),Z1623,(R u56 Z2767 56),Z4063⟩,⟨(R u51 (R u23 Z936 23) 51),(R u98 Z1937 98),Z3177,(R u51 (R u23 Z936 23) 51)⟩,⟨(R u56 (R u23 Z1192 23) 56),Z2174,Z3553,(R u56 (R u23 Z1192 23) 56)⟩⟩,⟨⟨Z363,Z1455,(R u63 Z2394 63),Z3877⟩,⟨Z671,(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z4132⟩,⟨(R u82 Z1009 82),Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1009 82)⟩,⟨(R Z1256 u17 17),Z2226,Z3614,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1306 18),(R Z2300 u61 61),Z3722⟩,⟨(R u65 Z441 65),Z1507,(R u53 (R u51 Z2499 51) 53),(R (R Z3923 u12 12) u76 76)⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1826 98),Z2994,(R (R u15 Z749 15) u31 31)⟩,⟨(R u18 Z1089 18),Z2094,Z3335,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1370,Z2335,Z3803⟩,⟨Z532,Z1536,(R (R (R Z2696 u114 114) u115 115) u120 120),Z3959⟩,⟨(R (R Z826 u76 76) u79 79),(R u103 Z1893 103),(R Z3093 u59 59),(R (R Z826 u76 76) u79 79)⟩,⟨(R u23 Z1141 23),(R u34 Z2134 34),Z3488,(R u23 Z1141 23)⟩⟩,⟨⟨Z289,Z1424,Z2368,Z3848⟩,⟨(R u15 Z632 15),(R Z1631 u31 31),(R (R (R Z2802 u114 114) u117 117) u120 120),Z4070⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),(R Z3199 u61 61),(R u18 Z972 18)⟩,⟨Z1222,(R Z2195 u59 59),Z3575,Z1222⟩⟩,⟨⟨Z399,(R (R Z1470 u31 31) u61 61),Z2448,Z3883⟩,⟨Z695,(R u51 Z1754 51),Z2948,Z4165⟩,⟨Z1021,(R Z2033 u39 39),(R u63 Z3268 63),Z1021⟩,⟨Z1265,Z2235,Z3618,Z1265⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
