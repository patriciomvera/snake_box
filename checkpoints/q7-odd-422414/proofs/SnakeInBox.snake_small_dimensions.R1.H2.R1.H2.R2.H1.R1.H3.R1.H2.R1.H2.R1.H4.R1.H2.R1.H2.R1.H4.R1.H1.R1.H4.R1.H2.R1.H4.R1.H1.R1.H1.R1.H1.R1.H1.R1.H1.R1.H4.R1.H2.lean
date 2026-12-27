import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2573788 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 113262180548666) (lf 155655) (lf 155655)) (lf 11142112670088899674126) (lf 133605361377491) (lf 1117027414004367540)) (node (lf 113811198697611) (lf 12685058197) (lf 12765570287955625001034) (lf 3244315)) (node (lf 84628054252200188107210772) (lf 4228341807) (lf 128108608413863) (lf 3539287)) (node (lf 10846928735012546469894) (lf 129207314768011) (lf 1974479) (lf 3441023))) (node (node (node (lf 10134610055) (lf 119861129461846) (lf 10134610055) (lf 10134610055)) (lf 62125695639569) (lf 14832804051) (lf 2072701)) (node (lf 82209907429036952849055752) (lf 12282282134) (lf 51133398229021) (lf 3408175)) (node (lf 50031738707987) (lf 56630687948871) (lf 136904835915977) (lf 3539303)) (node (lf 11879653543) (lf 14832771277) (lf 13577380161132188991536) (lf 1245208))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 12617996332616565440534) (lf 1139544861982818492)) (node (lf 14161436819) (lf 11584834533905444192282) (lf 6376087639) (lf 3359035)) (node (lf 51131384569877) (lf 5436416071) (lf 1630362445917274154) (lf 3441009)) (node (lf 102815948431499) (lf 114912858300615) (lf 1666395641519685682) (lf 128653330300956))) (node (node (lf 112710479093899) (lf 133603213598867) (lf 119311441764505) (lf 3416479)) (node (lf 118207768879251) (lf 11658617006051033448476) (lf 133606435250403) (lf 3244363)) (node (lf 1319069) (lf 15638012041) (lf 13429788193594314162220) (lf 3449251)) (node (lf 11879686315) (lf 14027399313) (lf 68727329415221) (lf 2064508)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 11879702699) (lf 1089990970954121427) (lf 66528306077753)) (node (lf 927837190414786694) (lf 31339772796967) (lf 12765570287405265141786) (lf 3178789)) (node (lf 119307817394327) (lf 1540256) (lf 1908841) (lf 3473755)) (node (lf 100617059360903) (lf 1679437) (lf 1925295) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 133055269191766) (lf 13355901063) (lf 13355901063)) (lf 11879702673) (lf 16443482325) (lf 14020102025498824900700)) (node (lf 3422740499) (lf 31339772715033) (lf 14832853205) (lf 3522863)) (node (lf 120407060603019) (lf 12027664488512367419398) (lf 132506789159081) (lf 3359083)) (node (lf 15637749897) (lf 14832738445) (lf 16175177937) (lf 119856968712216))) (node (node (node (lf 11476770955) (lf 136355146301546) (lf 11476770955) (lf 11476770955)) (lf 63225878470707) (lf 118211661586583) (lf 210015311609918)) (node (lf 86321931657363) (lf 102816351084699) (lf 14832836769) (lf 3506491)) (node (lf 85837127663781805736230924) (lf 5973352521) (lf 130307900137643) (lf 3539313)) (node (lf 129205167055019) (lf 936862535504150670) (lf 134706483585203) (lf 138548935098396))) (node (node (lf 1171471) (lf 1089973376486105234) (lf 136903762043081) (lf 3547567)) (node (lf 118209782145171) (lf 16980091067) (lf 1892455) (lf 3408207)) (node (lf 1319057) (lf 58829174317131) (lf 130307900154029) (lf 3187075)) (node (lf 15906250925) (lf 63227757764691) (lf 13724918087124272185396) (lf 133052584837166)))) (node (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 1089990970954113170) (lf 13872528070709319761976)) (node (lf 26939175854089) (lf 11437260579666835947542) (lf 120410684874907) (lf 3326245)) (node (lf 972865490711134344) (lf 1679561) (lf 66527500755017) (lf 3514795)) (node (lf 1035923583082487942) (lf 5167996941) (lf 1080992568866095278) (lf 117657408552976))) (node (node (node (lf 40133852274697) (lf 128657491050586) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 52232775721043) (lf 139104664527069)) (node (lf 10134659219) (lf 66524279021593) (lf 139103053766869) (lf 3391797)) (node (lf 837755303000948874) (lf 118210990497927) (lf 1080992019110232232) (lf 3506539)) (node (lf 58827026571307) (lf 44535523139655) (lf 132507057660081) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 11289920815357093109778) (lf 118761685827734) (lf 3162371)) (node (lf 1237015) (lf 103366643761306) (lf 14765719712) (lf 3547567)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 68727060930667) (lf 3473779)) (node (lf 1053937981860438154) (lf 62127843385361) (lf 134156727763122) (lf 1687630))) (node (node (lf 43431850270727) (lf 7852171315) (lf 136903762026649) (lf 3211535)) (node (lf 963870386017198226) (lf 139100906021021) (lf 1612345848116297798) (lf 3539279)) (node (lf 1482925) (lf 12175256455500821782538) (lf 139104127393965) (lf 3416479)) (node (lf 1433647) (lf 63227757748243) (lf 136905641320629) (lf 113261912113206)))) (node (node (node (node (lf 79187223900077411688054791) (lf 131955220676686) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941189333009) (lf 6241853525) (lf 16712106200)) (node (lf 44533509398541) (lf 100617260679318) (lf 120960977551514) (lf 3244331)) (node (lf 50029725442067) (lf 1630279) (lf 62129453998121) (lf 3408231)) (node (lf 3825541159) (lf 100344827939109294114947084) (lf 70926084153425) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 138553095848026) (lf 900812294652502150) (lf 900812294652502150)) (lf 16174686353) (lf 12617996333166656897094) (lf 139104597410012)) (node (lf 12013723795) (lf 11584834534455804051498) (lf 16980353229) (lf 3424567)) (node (lf 981886983751221386) (lf 963883583378350214) (lf 59930564976683) (lf 3342701)) (node (lf 58827026554891) (lf 12322848423588720623686) (lf 64329148424243) (lf 113260167282716))) (node (node (lf 15944059559947) (lf 133603213615283) (lf 66526426882073) (lf 3260675)) (node (lf 47832447000599) (lf 68723570860085) (lf 1859683) (lf 3293509)) (node (lf 10805813401) (lf 15638077641) (lf 68726792478765) (lf 3252619)) (node (lf 4094009387) (lf 14027448465) (lf 68727597867123) (lf 1917034))) (node (node (lf 9961593105863866925062) (lf 93091568025198314593337364) (lf 136903761928345) (lf 3391763)) (node (lf 48932092846101) (lf 16980091053) (lf 15638257891) (lf 3408215)) (node (lf 56628540153895) (lf 120410282221707) (lf 1135037413930401964) (lf 3539325)) (node (lf 34637770743847) (lf 133605092925651) (lf 139104933028021) (lf 131953610063926))))) (node (node (node (node (node (lf 141838208024582) (lf 117660227125306) (lf 141838208024582) (lf 141838208024582)) (lf 11142112670088899641358) (lf 120410953375891) (lf 1135041812513849524)) (node (lf 783705509597364358) (lf 16443220149) (lf 12765570287955625000986) (lf 3277083)) (node (lf 84628054252200188107210760) (lf 4228309039) (lf 15504007367) (lf 3359067)) (node (lf 100617059377319) (lf 981897982156300426) (lf 1974447) (lf 3473791))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 11215841098488869093392) (lf 16443416787) (lf 68727329366077)) (node (lf 7674638256168252850316) (lf 100617260679318) (lf 68725718605853) (lf 3440943)) (node (lf 50031738707979) (lf 47834057990151) (lf 136904835915945) (lf 3211625)) (node (lf 15637749927) (lf 15906513101) (lf 13577380161132188794928) (lf 102264782405656))) (node (node (node (lf 5033385995) (lf 138553901154406) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 119311441748167) (lf 1056863)) (node (lf 15944596496403) (lf 103916399648939) (lf 6376087631) (lf 3391803)) (node (lf 51131384569869) (lf 5973286983) (lf 1630361895557480490) (lf 3457393)) (node (lf 129205167038635) (lf 14027448523) (lf 1666395090623021106) (lf 131951865233436))) (node (node (lf 774704907479523466) (lf 837769598330101906) (lf 14564384969) (lf 3449251)) (node (lf 100615582834823) (lf 12685107381) (lf 15705358563) (lf 3342667)) (node (lf 10805780625) (lf 8560262142083443769480) (lf 139104396091627) (lf 3473785)) (node (lf 12684992683) (lf 16174948497) (lf 64329148440629) (lf 126455514972206)))) (node (node (node (node (lf 9799024774) (lf 131953878499386) (lf 9799024774) (lf 9799024774)) (lf 11879702695) (lf 981902380739747986) (lf 13872528070710125199448)) (node (lf 927837190347636870) (lf 34638441930791) (lf 121510733439179) (lf 3195173)) (node (lf 7969714099905612644488) (lf 12617908384) (lf 66528037642343) (lf 3490139)) (node (lf 127005875364007) (lf 5436448843) (lf 1892559) (lf 1179664))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 16174686383) (lf 14832803989) (lf 14020102025498824900668)) (node (lf 5570224147) (lf 66524279136297) (lf 14832853197) (lf 3244337)) (node (lf 120409073885339) (lf 118211393167559) (lf 136904835670185) (lf 3391851)) (node (lf 1044931881915957384) (lf 15906480269) (lf 16175177905) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 63225610002451) (lf 118761685926086) (lf 8658067577)) (node (lf 954848893111279762) (lf 846779546229620890) (lf 14832771233) (lf 3522875)) (node (lf 103914654638235) (lf 7047159881) (lf 15772442795) (lf 3359091)) (node (lf 129205167022219) (lf 1712209) (lf 133605898215603) (lf 1425454))) (node (node (lf 25839664226315) (lf 1482805) (lf 119311441666201) (lf 3383707)) (node (lf 118209782145159) (lf 139100906021045) (lf 57731273482311) (lf 3440975)) (node (lf 160532187676712) (lf 58829979623499) (lf 139104396091597) (lf 3219847)) (node (lf 12684992653) (lf 63228026200147) (lf 13724936101522781667380) (lf 136351119769646)))) (node (node (node (node (lf 4764852231) (lf 119860592590926) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 1744981) (lf 136905641238745)) (node (lf 44531361898505) (lf 11437260579666835849238) (lf 120960977617098) (lf 3211559)) (node (lf 972865490711117960) (lf 1745097) (lf 66527500754985) (lf 3162467)) (node (lf 1035927981531652230) (lf 6241787981) (lf 1974385) (lf 119856431841296))) (node (node (node (lf 756688309946753158) (lf 131956025983066) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879653521) (lf 52232775721031) (lf 139104664527037)) (node (lf 12013707411) (lf 1531963) (lf 139103053766861) (lf 3522869)) (node (lf 981870491076804746) (lf 127008023109831) (lf 1117020816129196200) (lf 3539307)) (node (lf 58827831877675) (lf 44535523106831) (lf 1085497268139327664) (lf 1277980))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 102816619602099) (lf 118211594469526) (lf 3187075)) (node (lf 47830433718291) (lf 102816283967642) (lf 14765654176) (lf 3178821)) (node (lf 1318945) (lf 15638012103) (lf 62129722712141) (lf 3506547)) (node (lf 1053944578930204810) (lf 14027448525) (lf 1099011914909499570) (lf 1753174))) (node (node (lf 43433863553039) (lf 4094107701) (lf 16711885001) (lf 3457297)) (node (lf 963870386017198214) (lf 12685058205) (lf 1612345848116297766) (lf 3162451)) (node (lf 12081004712) (lf 120410416455883) (lf 1135039063399416012) (lf 3441021)) (node (lf 26941189349415) (lf 63228026183699) (lf 139104664576213) (lf 119858981978166)))) (node (node (node (node (lf 9597689991) (lf 133054732320846) (lf 9597689991) (lf 9597689991)) (lf 62125695688745) (lf 7852466261) (lf 136905574121688)) (node (lf 82208726765350394861289480) (lf 12282380454) (lf 120410617757850) (lf 3309867)) (node (lf 32437539397643) (lf 47834058006599) (lf 13282196222757367775272) (lf 3424615)) (node (lf 3825606697) (lf 14027432139) (lf 70926084153393) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 8855234388183685070992) (lf 12617996333166656897046) (lf 139104597409980)) (node (lf 14161207443) (lf 11584834534455804051482) (lf 14832738461) (lf 3473719)) (node (lf 1286173) (lf 1035941177416278150) (lf 58830516477995) (lf 3285391)) (node (lf 10994520702001000833034) (lf 12322848423588720623630) (lf 63228563054643) (lf 117658213859356))) (node (node (lf 24740957921293) (lf 102816619585683) (lf 66526426767385) (lf 3293443)) (node (lf 47832446984211) (lf 68723570860061) (lf 63229100089443) (lf 3342661)) (node (lf 10805813401) (lf 14027399305) (lf 68727060930637) (lf 3375481)) (node (lf 4094042157) (lf 16174948557) (lf 66528306159701) (lf 1966192))) (node (node (lf 96216999387275) (lf 12685058227) (lf 9150562459341049888920) (lf 3473689)) (node (lf 48932092846089) (lf 16980091037) (lf 128108608643271) (lf 3424599)) (node (lf 56628540203047) (lf 129206375243915) (lf 1135039063399170220) (lf 3359103)) (node (lf 25841409253391) (lf 118211795902611) (lf 136905641074869) (lf 133053121708086))))) (node (node (node (node (node (lf 1138823) (lf 119859250413626) (lf 1138823) (lf 1138823)) (lf 11142112669538808283150) (lf 133605092909203) (lf 1135043461982617780)) (node (lf 927820697673220230) (lf 1098981675319574676) (lf 12765570287955624935450) (lf 3490077)) (node (lf 84628054252200188107194376) (lf 12685025441) (lf 15504007335) (lf 3391835)) (node (lf 100616656707719) (lf 1053955576194228362) (lf 1925351) (lf 3506559))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 11879702701) (lf 14832836821) (lf 68727329235005)) (node (lf 7674638256168252833928) (lf 31339772813337) (lf 68725718556701) (lf 3457327)) (node (lf 10404369013426299748362) (lf 56630151012359) (lf 136905372803273) (lf 3309929)) (node (lf 11879653513) (lf 14027432077) (lf 13577380161131920359472) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 63225475784723) (lf 119311441748119) (lf 1056831)) (node (lf 29139004497941) (lf 103916399648923) (lf 6376054863) (lf 3440955)) (node (lf 85837127663781805736280084) (lf 7047028807) (lf 15906726091) (lf 3482023)) (node (lf 129204227498123) (lf 14027448519) (lf 134706483716307) (lf 133051376877596))) (node (node (lf 918828892453707914) (lf 1089973376620331187) (lf 16711885015) (lf 3482023)) (node (lf 118207768879239) (lf 12685107373) (lf 16242229475) (lf 3490125)) (node (lf 10805780625) (lf 1663051) (lf 139104127639757) (lf 3506553)) (node (lf 15906218155) (lf 8855378520966094717072) (lf 68727597867093) (lf 128654538260526)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 1089988771796639890) (lf 13872528070710125199416)) (node (lf 1187857) (lf 30239992635415) (lf 121510733439131) (lf 3227941)) (node (lf 972865490711134356) (lf 1441952) (lf 62129454243913) (lf 3539291)) (node (lf 127005875298439) (lf 6241755211) (lf 1892527) (lf 100065222246416))) (node (node (node (lf 13745036271623) (lf 138552827412566) (lf 13745036271623) (lf 13745036271623)) (lf 11879686289) (lf 9003002018649834406036) (lf 14020102025498824769596)) (node (lf 3422773267) (lf 66524279136281) (lf 16980353243) (lf 3162419)) (node (lf 120409073868947) (lf 113812943986823) (lf 1117024664621465800) (lf 3441003)) (node (lf 1400875) (lf 8707854109071898132620) (lf 16175145169) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 63225878437907) (lf 118761685926038) (lf 8658067569)) (node (lf 954862087250813074) (lf 103366643826858) (lf 14564335777) (lf 3244349)) (node (lf 121506840682651) (lf 99135754527527676485877768) (lf 1062978719843958954) (lf 3391859)) (node (lf 837765199746654346) (lf 44535523123217) (lf 134156727894226) (lf 1490998))) (node (node (lf 43431850270731) (lf 4094074931) (lf 16711885013) (lf 3408135)) (node (lf 819738705199775878) (lf 103916399599773) (lf 57731273482279) (lf 3457359)) (node (lf 1417385) (lf 58829979639883) (lf 139104396091565) (lf 3375485)) (node (lf 15906349229) (lf 63227623530515) (lf 139104933028083) (lf 138550143057966)))) (node (node (node (node (lf 4764917767) (lf 126457662455886) (lf 4764917767) (lf 4764917767)) (lf 26941189365777) (lf 5973385299) (lf 136905574121688)) (node (lf 26939175837705) (lf 11437260579116744491030) (lf 990912328639266970) (lf 3309863)) (node (lf 1269787) (lf 1745101) (lf 66528037642313) (lf 3342691)) (node (lf 1384489) (lf 7315529805) (lf 70926084186217) (lf 126453501706256))) (node (node (node (lf 900803498022609030) (lf 133055537627226) (lf 900803498022609030) (lf 900803498022609030)) (lf 16174686377) (lf 52232775720983) (lf 139104664395965)) (node (lf 14161191059) (lf 33539064487979) (lf 16980353237) (lf 3359031)) (node (lf 981886983818403986) (lf 118211393151111) (lf 1925227) (lf 3178861)) (node (lf 32438747488267) (lf 52232104534087) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 1777753) (lf 3195139)) (node (lf 30238247673863) (lf 1548349) (lf 14497218720) (lf 3195205)) (node (lf 18143888220177) (lf 13490512009) (lf 62129722712109) (lf 3539315)) (node (lf 1417261) (lf 14027448521) (lf 133605831098546) (lf 1785946))) (node (node (lf 43433863536651) (lf 7852204085) (lf 14564270233) (lf 3490065)) (node (lf 963870385950048390) (lf 16980091061) (lf 1612345848116068390) (lf 3342675)) (node (lf 1368103) (lf 113813212455051) (lf 1135039063399415980) (lf 3473789)) (node (lf 26941189349391) (lf 12470512453668838203410) (lf 139104664576181) (lf 126456051843126)))) (node (node (node (node (lf 10134560903) (lf 136353267253326) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 7852499029) (lf 16712007896)) (node (lf 82209907429036952849072140) (lf 12282380438) (lf 1810525) (lf 3522861)) (node (lf 50029725442059) (lf 56630151028807) (lf 13282196226605859799080) (lf 3457383)) (node (lf 7046832169) (lf 14832738507) (lf 62129454063665) (lf 138548129792016))) (node (node (node (lf 1812062219) (lf 131956831289446) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 12617969311018801217558) (lf 139104597278908)) (node (lf 12013756563) (lf 11584834534455803985946) (lf 16980353181) (lf 3506487)) (node (lf 15944730714125) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3375473)) (node (lf 10994736874783114616842) (lf 12322848423588720590862) (lf 1666395641519816786) (lf 119857237147676))) (node (node (lf 42333143965709) (lf 133603213631667) (lf 14564384981) (lf 3326211)) (node (lf 47832446984199) (lf 68723570810909) (lf 194620672491619) (lf 3211591)) (node (lf 10805813393) (lf 15638143177) (lf 68727060930605) (lf 3408249)) (node (lf 7315267629) (lf 14027432081) (lf 66528306159669) (lf 1982578))) (node (node (lf 113809185431691) (lf 12148170901) (lf 1794139) (lf 3490073)) (node (lf 84626873552489231146975240) (lf 9298010295745849426076) (lf 128108608643239) (lf 3473751)) (node (lf 56628003266567) (lf 129207314800843) (lf 1974507) (lf 3383707)) (node (lf 34637770711055) (lf 133605361361107) (lf 139104664330421) (lf 136351656640566))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 97318524510375) (lf 133605361344659) (lf 2039929)) (node (lf 927837190414786698) (lf 1499191) (lf 12765561280206010400794) (lf 3522845)) (node (lf 88520954929301) (lf 1540272) (lf 1044962122311188646) (lf 3440987)) (node (lf 127005875314855) (lf 1053962173263995018) (lf 1925327) (lf 3539327))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 11879702697) (lf 16443449557) (lf 68726792364093)) (node (lf 1812127763) (lf 66524279136309) (lf 68725718491165) (lf 3506479)) (node (lf 102814874558603) (lf 56630687883271) (lf 136905372803241) (lf 3342697)) (node (lf 15637815465) (lf 15906611405) (lf 16175177961) (lf 117657945423896))) (node (node (node (lf 9597722763) (lf 133056611369066) (lf 9597722763) (lf 9597722763)) (lf 32439284424723) (lf 119311441649815) (lf 778303)) (node (lf 46731190542357) (lf 103916399583387) (lf 14832836817) (lf 3473723)) (node (lf 85837127663781805736280076) (lf 4899528713) (lf 15906726059) (lf 3506545)) (node (lf 102816082649227) (lf 14027448463) (lf 134706483716275) (lf 136349911810076))) (node (node (lf 918828892453732493) (lf 1089971177462849682) (lf 14564384921) (lf 3514795)) (node (lf 118209782161559) (lf 12685107357) (lf 16242262243) (lf 3359055)) (node (lf 1319065) (lf 50033081294923) (lf 139104127639725) (lf 3539321)) (node (lf 12685025453) (lf 1728595) (lf 68727597867061) (lf 131953073193006)))) (node (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 11745419407) (lf 1089990970819895442) (lf 13872528070710125068344)) (node (lf 26939175854093) (lf 11437260579666835947558) (lf 121510733373595) (lf 3309861)) (node (lf 972861642219094152) (lf 178126521466952) (lf 62129454243881) (lf 3318163)) (node (lf 819750800968704134) (lf 7315497035) (lf 1695919) (lf 102264245534736))) (node (node (node (lf 22541666230281) (lf 126458467762266) (lf 22541666230281) (lf 22541666230281)) (lf 16174686381) (lf 1761367) (lf 14020102025498287898684)) (node (lf 82814444134824463330082835) (lf 66524279119897) (lf 14832853149) (lf 3309875)) (node (lf 120409073868939) (lf 127008023060679) (lf 1117024664621465768) (lf 3457387)) (node (lf 32438747504683) (lf 1695823) (lf 16175145137) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 11289920813158069854226) (lf 972895731106496662) (lf 8658034801)) (node (lf 954862087519248530) (lf 103366643826842) (lf 14765719760) (lf 3350935)) (node (lf 121508719730837) (lf 14027399367) (lf 1941613) (lf 3424627)) (node (lf 1053944579064430763) (lf 62127843434513) (lf 134156727894194) (lf 1523770))) (node (node (lf 25839664226311) (lf 3557187605) (lf 14564368537) (lf 3522823)) (node (lf 963853893275631750) (lf 139100906021037) (lf 56631493189671) (lf 3490127)) (node (lf 1482921) (lf 50033081278475) (lf 132507057627309) (lf 3391869)) (node (lf 8707709976289488486540) (lf 63228026216531) (lf 136905641320661) (lf 102266795671606)))) (node (node (node (node (lf 4765048839) (lf 128656685744206) (lf 4765048839) (lf 4765048839)) (lf 62125695688749) (lf 6241820755) (lf 16712106216)) (node (lf 44531361882121) (lf 100617327796375) (lf 120960977617050) (lf 3162411)) (node (lf 32437539397651) (lf 14228750536) (lf 66528037642281) (lf 3359079)) (node (lf 3288670247) (lf 7315628109) (lf 62129722695729) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 136354072559706) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030800529) (lf 52232641470535) (lf 139104127525053)) (node (lf 10403111059) (lf 33539064422427) (lf 14832803997) (lf 3408183)) (node (lf 981886983818403978) (lf 127008023044231) (lf 59930565173291) (lf 3244397)) (node (lf 58827831894059) (lf 43435743043599) (lf 64329148555347) (lf 102265050841116))) (node (node (node (lf 7453250302387237781643) (lf 138555109113976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816485367955) (lf 66526426882121) (lf 3227907)) (node (lf 47830433718279) (lf 33539064504349) (lf 120960776274080) (lf 3227973)) (node (lf 88521223381137) (lf 14564335817) (lf 68726792478797) (lf 3309941)) (node (lf 3288703019) (lf 16174948559) (lf 2007157) (lf 1884262))) (node (node (lf 43433863536647) (lf 7852236853) (lf 16711884953) (lf 3522833)) (node (lf 48929945329673) (lf 12684992669) (lf 1612345298024710182) (lf 3359063)) (node (lf 56628003282983) (lf 129207314784459) (lf 1080994218401956012) (lf 3506557)) (node (lf 26941189316623) (lf 120410953392339) (lf 139104933028053) (lf 128655075131446)))) (node (node (node (node (lf 13355786375) (lf 138552290541646) (lf 13355786375) (lf 13355786375)) (lf 62125695672337) (lf 14564368595) (lf 136905574121688)) (node (lf 82209907429036952849072136) (lf 100617260679318) (lf 51133398294557) (lf 3359023)) (node (lf 50031738724379) (lf 56630687899719) (lf 136905372803303) (lf 3506535)) (node (lf 7046897705) (lf 15906480331) (lf 13577380161132188991568) (lf 85772107743256))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 32439284441139) (lf 12617996333166656798742) (lf 139104060407996)) (node (lf 14161240211) (lf 11584825526706189451290) (lf 9298154428528259072156) (lf 3522871)) (node (lf 51131384602653) (lf 1646665) (lf 1630362445917470762) (lf 3408241)) (node (lf 102816082665643) (lf 12322848423038629232654) (lf 1666395641519816754) (lf 126454307012636))) (node (node (lf 42334217707533) (lf 133602945163411) (lf 136903762043093) (lf 3350935)) (node (lf 100615582834835) (lf 68723570745373) (lf 194621209395299) (lf 3375433)) (node (lf 10805813393) (lf 14564270217) (lf 62129722466349) (lf 3424633)) (node (lf 90673421238059478307651596) (lf 16174948553) (lf 68727329415253) (lf 2031736))) (node (node (lf 113809185431687) (lf 16443154611) (lf 50033349713947) (lf 3522841)) (node (lf 84628054144109948558278664) (lf 4228341815) (lf 15638257831) (lf 3490135)) (node (lf 56628540137479) (lf 120410416439435) (lf 1974503) (lf 3408255)) (node (lf 11142112670088899674150) (lf 120410819158163) (lf 1135043461982863540) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5a42cc4010895 0x394005485b86ae 0x217e3be871690bb 0x218638d87610d45) (w 0xb3a431c04d0105 0x1d843af4865822a 0x1d7c3b0874090cf 0xc5a435c5a510d3)) (q (w 0x1df434f446b88d6 0x21be285860a90db 0x1922438c0210015 0x1d6a439c66b0ef6) (w 0x1df43bd48758efa 0x21e642f875a90ef 0x21ee285886f09e2 0x1a3a360c77d0d81))) (q (q (w 0xc3c0b586d90e1e 0x21fe332871c90fb 0x21dc3ad488189ee 0x220e437864910ef) (w 0x124a43ac8750d69 0xe6c42d488586fa 0x22263be873c910f 0x1c4433a477b8ef6)) (q (w 0x222e0bd81fe8ceb 0x1922446c86d0e79 0x394228488f8f0a 0x224e0db82009123) (w 0x2a44ac7cb0f9e 0x1da4356489784c2 0x1ab60b5824f0d12 0x192c2f382d90c55)))) (q (q (q (w 0x86c28b85a085b3 0xd3c1ab84509133 0x1c5e44487169137 0x142c27a889d8b3e) (w 0x168244fc64b0aa2 0x1544285861110d2 0x79431d48a18c96 0x107c44348a383c6)) (q (w 0x126424b84d109a6 0x229e1eb84d4914b 0x1f82454c66b0ed9 0x1d1437648ab85f6) (w 0x19241de87830ddb 0x22be11a830c915b 0x1bba458c3df09a9 0x22ce35386ef8e22))) (q (q (w 0x1f5245ac6630d71 0xbfc3e748b78982 0x1c0e3be87029173 0x22ee25e82fb02a1) (w 0x1b0a364c6670d91 0x1b2438548bd8ee2 0x22fe381876c8d93 0xbf245dc1611175)) (q (w 0x2306184830d03ce 0x12d4461c3d5062d 0x231626884d50972 0x1922461c4ab1185) (w 0xf4c26947818f02 0x11d423783170972 0x12d418b48c7918a 0x6dc3ec48c98972))))) (q (q (q (q (w 0x18fc0f4830a9197 0xdcc24c48cd85f2 0x11aa468c4b3119f 0x9243e6446188c2) (w 0x234e33286a488d7 0x1a7e335869f0405 0x4d609b80090269 0x1f4a09bc3d3062d)) (q (w 0x1ad246ac7d1098a 0x199c35e48d78efa 0x134c44384928ccf 0x1d8437d48d9895a) (w 0x1bde3be86f691b7 0x19a43a448dd8eb6 0x1d143c148df8b4a 0x80c352c6490d4a))) (q (q (w 0x238e33486a891c3 0x236c37548e58406 0x23a61de843f11cf 0xbe4475c2250615) (w 0x23be259831691db 0x5ca478c7710edd 0x89c0b948f38346 0x23de112817291eb)) (q (w 0x1f3247cc2f90615 0x23f63e588fb8606 0x197e0b5865f0d21 0x23da348c5ed0c31) (w 0x78416648f7844e 0x23ca47fc2e5060e 0x23ce30c861d0be2 0xb32480c2e9059d)))) (q (q (q (w 0x2a481c2cf00a2 0x100c2264905838e 0x24261158306920f 0x1b9a485c5ed0b9d) (w 0x144005490d9152 0x24463be86e6921f 0x1be4382c7710e09 0xfbc3ea49138906)) (q (w 0x23dc47c49158fba 0x21fc37e48f982e6 0x5ca48bc43f09ea 0x186430e8283034e) (w 0x8bc185491983ce 0x246248ec2f91237 0x2466184830d08ee 0x53c067491f82ce))) (q (q (w 0x1f4a067c2810856 0x1a8c33186fb087e 0x248613d829a8df7 0x33a491c8f70416) (w 0xc043e740b18162 0x1d8437540cf8f96 0x1f4c47487d0924b 0x22de45b87d2924f)) (q (w 0x20ba494c37f0925 0x13d2495c83f07de 0x1f5c3ed892d8a16 0x24bc38b85a4925f) (w 0x24be3eb87db0a16 0x1f74498c4db0fb1 0x24be49787de9267 0xb323c2c7110f09)))))) (q (q (q (q (q (w 0x24de171893584a6 0x37c49cc25b0539 0x1d0e332874281bf 0xe8c2bd493b8b4a) (w 0x24fe3be8728927b 0x6dc15e49418eb6 0x2f4133494385b6 0x16824a2c2cd05a2)) (q (w 0x1d843a74947911a 0x1ca24a4c6c50e9f 0x252e2d087299112 0x2a3bec77d0e95) (w 0x1cf203fc07f00fa 0x1dc435b494d8efa 0x8f4166494f8e9a 0x1d2a4a8c2d5035a))) (q (q (w 0x254e31688a99152 0x18424aac1d10599 0x198c3b949578eb6 0x1d723afc75f0c5a) (w 0x1834314895991e2 0x25760f0817292b7 0xb4c4afc1e303a1 0x19424b1c2cf12c3)) (q (w 0xc34489658ed2 0x6c40dc896782d6 0x25a62ec87de8373 0x1d6a4b5c7710e99) (w 0x25be2df896d8efa 0x25c6335874b0b7d 0x1d363a687710e31 0x14f24b4c9690fc1)))) (q (q (q (w 0x1944001497386ca 0x1ad414846518ca6 0x194e3ad823d0cd6 0x17024bac8f10e7d) (w 0x21d430849778bb2 0x1dc435048758526 0xc1a361c6c312f3 0x25f611a897b85fa)) (q (w 0x25fe40781b70fd5 0x1f6a4c0c17b0525 0x2dc00549838aa2 0x191c12482c0930b) (w 0x19a633486ca930f 0x1db2365c17b09ed 0x199435d46c18d82 0x253e4a785c09313))) (q (q (w 0x1b9a4c5c50b0c21 0x175c31c46e79112 0x175c16a863c9113 0x263e1198172931b) (w 0x12c4477499185ea 0x109c30044b18926 0x264e11587da91df 0x26562de854f1111)) (q (w 0x1cba4cbc12d092d 0x262438e49998e8a 0x18e414186009313 0x92415d499b8c7e) (w 0x267e0db8540933b 0x18ea4d0c7710e55 0x9ec13149a38bae 0x269e211840c934b))))) (q (q (q (q (w 0x18fa2d8c5b10aed 0xae24d4c2d50a9e 0x223410049ab8cd2 0x25e64bc872a911b) (w 0x18fa4d6c17b051d 0x1da437949af8852 0x230e25488c28de7 0x133a4d8c4d109aa)) (q (w 0xd7c05249b387ae 0x26de174863c936b 0xd561aa83530355 0x18ba4c5c6431315) (w 0x6b416949b98aa2 0xcac22e83169377 0x11424dec453089a 0x13da4dfc4630656))) (q (q (w 0x1cac38d8543076a 0x1a8435186610cc6 0x191c26d81b7040a 0x1cae200849a8cc3) (w 0x1c6a4e0c5510b45 0x251c10147618ec2 0x270e2558316928f 0x271622e84a9099d)) (q (w 0x271e013802b08a5 0xf224e4c425062d 0x124a4e5c0230056 0x2dc22649cd8992) (w 0x13cc29b85a0939f 0x118c18b49d183fe 0xcd422949d388ba 0x275e239831693ab)))) (q (q (q (w 0x1764307896d0b81 0x19ac3a585bc93b3 0x276e4e984508e97 0x270a4eec421062d) (w 0x23943b349df8952 0x27860f1821091cb 0x112a4f1c9530b81 0x265429e49e58782)) (q (w 0x279e46b873c932b 0x27a627a89890525 0x27ae28485d70c29 0x1cf43b685a10c52) (w 0x142430e49ed8c86 0x1a8c38e89d093df 0x19ac33186650e7a 0xa4c35a86b90d76))) (q (q (w 0x191c32182ad0a16 0x69c30e466382f6 0x19ae4cc85408ccb 0x262a09bc3d5026d) (w 0x1ad6323817b11ca 0x142c354c8df0d51 0x1c761e2844a8d73 0x8ec18648df89aa)) (q (w 0x1b4a472c16f02e2 0x1b4e187800312ca 0x31c0618031005a 0x25960aa81010206) (w 0x27462c6858909c5 0x8fe11f824712cd 0x18d44f8c2830c09 0x27d64e885ce93e7))))))) (q (q (q (q (q (q (w 0x173a4fbc3df062d 0x97415149f989b2 0x13541d084d093f7 0xc4418a847b13fb) (w 0x28062bb863893ff 0xa6a501c25d05a5 0xb42502c16f0322 0x79c1844a0785ca)) (q (w 0xd5c2684a09861a 0x109c31c4a0b89a6 0xf6c2d48317141b 0x28460d3823a941f) (w 0x284e410811f0f75 0xce250ac4a30c5d 0x10042264a1786a2 0x12cc1bb84989433))) (q (q (w 0x118623088909437 0x125c448c4290b99 0x12b431e4a1d87fa 0x2886075800a943f) (w 0xe7424b4a2381d2 0xb140984a258936 0x9742ea4a27817a 0x5a41ee84d29453)) (q (w 0x192443b860e9457 0x1dfa516c5d910ef 0x19242408a2f8e0a 0xbc15881029463) (w 0xd9c1b786d29467 0xdbe232844c86cf 0x125c24980530709 0x9fc2e48600946b)))) (q (q (q (w 0x13440af83e4946f 0x28e618a8313099e 0x14f251dc3a70af1 0x5641844a3d8aa2) (w 0x11d42378316947f 0x275e23689d69483 0x1c224fbc3db13ed 0x150c240872f0e8a)) (q (w 0xa0c166472f86da 0x6c01c4a4384fe 0x173a00dc0a50146 0x8f42e8403984ba) (w 0x199e33386fe814b 0xc32052c5d70149 0x6840c84a458466 0x292617d8308948f))) (q (q (w 0x1e1632487850dfd 0xa82525c77f0c91 0x1dc43bf4a4d830a 0x1dfe324876f8ede) (w 0x1b6c1874a4f8c52 0x29463b6862a8db7 0x231a529c0b901d9 0x1c5c27848c782ce)) (q (w 0x1bfa52bc59f14ab 0x1dbc31746ff8e22 0x19a43c3476f8c92 0x296e32482c114b3) (w 0x1e1c35fc6d10d7d 0xab452ec6490522 0xb6c3b74a5f81b2 0x112c014844c8edf))))) (q (q (q (q (w 0x298e16d82ba94c3 0x112a532c1670611 0x112a533ca610676 0x119430c4a6988aa) (w 0x29b623284ce94d7 0xa74537c0270321 0x5bc5374a718536 0x17aa537c29b053a)) (q (w 0xe8c26745eb84ea 0x29d618b8a73874e 0x33a3bdc77b0c91 0x142c2784a7785d2) (w 0x29ee05d829c94f3 0x29f62f882550b9d 0x18a236bc6d7061d 0x2a062cf8a7f92ea))) (q (q (w 0x1852541c2c304c5 0x108c30a4a858a3e 0x2a262f68638950f 0x124a545c319089d) (w 0x14c2546c3770956 0x1b641874a8f8346 0x2a4626c85cc8db3 0x17342ea827f0c09)) (q (w 0x29be53786049527 0x1c2a54ac46514cd 0x4bc24d470b8e22 0x296652c8648952f) (w 0xa6a54cc45d14cd 0x296415d4a9b82ea 0x1c6e492871a94b3 0x17cc492c4b50c71)))) (q (q (q (w 0x2a7e1178172953b 0x28be3248a2f0905 0x2a86269842509a9 0xee2551c8c90c71) (w 0x2e40054aa58642 0x2aa6199844a954f 0x27ca555c17509e5 0xc0c3e549f38852)) (q (w 0x21be327886e955b 0x2262526c0e31499 0x193c43d48998c9e 0x28e625b8a3890f7) (w 0x283a44ac0cf1129 0x23544934a0f898e 0x196e32d8002924f 0xa32ec65d0005))) (q (q (w 0x195c00146558caa 0xe32c80028caf 0x6232cc66d0031 0x19e405740198cde) (w 0x19b6344816a815f 0x5aa337c68b02d5 0x1a3c0b546798d1a 0x77e34e81de82d7)) (q (w 0x9e2344c6b104f1 0x1b5418742798d66 0xd3636f834c861f 0x19221ccc6e50731) (w 0x1e0c324468b8f0e 0x2be3b880ae8c93 0x19ca344c7710d11 0x1c4433e46738e8a)))))) (q (q (q (q (q (w 0x1a1638886848cfb 0x19da1ccc7110731 0x1b4433f46778da2 0x1a1e36886868cff) (w 0x77a00cc6d10031 0x1b4413c41df8da2 0x1a363b4871284f3 0x1952347c7690d2d)) (q (w 0x1dac33746558ed6 0xc3e3b5830e8cdf 0x19e232bc7590cad 0x1d6436b46798eb2) (w 0xe39d80028d2f 0x1b6232dc70f0cb5 0x1b3c32e469d8e1e 0x1ac62118a368cbb))) (q (q (w 0x250a2d8c3a30b61 0xf7c50746b38602 0x1b461ce84ce8d9f 0x2a9236ac5f102e5) (w 0x16b430a46d786da 0x1b6638286e88c2b 0x5ca36fc11f14c5 0xd2443e46e583ce)) (q (w 0x1444289887c8693 0x1c4602881d08e1f 0x1c4e16780510265 0x258a39dc95f059d) (w 0x168a3a2c009017e 0x8d40b947598ef6 0x183c46e843a8ed3 0x1dc611787688ed7)))) (q (q (q (w 0xefa3c1c6bf0521 0x1084448478791ce 0x173c21185d49123 0x250e0f6857691bb) (w 0x2496492895f8c7a 0x18bc507c8bf0909 0x28de16d84a3023e 0x21f2531c5ef1509)) (q (w 0x292a542c5170a2a 0xf9c5484aa58e0a 0x2abe05d840a9523 0x1c52558c0c10815) (w 0x57c26947158cba 0x18aa559c4bb07ba 0x2ade2d18ab592ea 0x5ca55cc3e70ba1))) (q (q (w 0xba431f4abb8a46 0x1d662a88758957b 0xa6a55fca2308a5 0x1cec5014ac18342) (w 0xe6c249473b84ba 0x2b1619b84529587 0x167a563c2d50615 0x1d3c3754ac992ea)) (q (w 0x1c419283bc9597 0xfce1f9836680e3 0x1c62566c6d90901 0x22fc2414acf91e2) (w 0x1dae06c876a917f 0x47c45fc8bf0c59 0x16e42414ad185b6 0xee2569c62d0dbe))))) (q (q (q (q (w 0x114256ac59f0dce 0xab43b54ad781a2 0x1d7e3af860e8ed7 0x16f2392c69d0e49) (w 0x266437e4ad992d6 0xc8426d84390a7a 0x28f256dc3ef06da 0x176426d886f1282)) (q (w 0x2b761e584d29283 0x5ca568c4a315a1 0x156c43e4adf85e6 0x84c2d2455b8aba) (w 0x8ea304c609061a 0x2b86186830903ce 0x1cf43ad86090c21 0xc2a304c75b0c16))) (q (q (w 0x22b2571c22f05ca 0x1dec2cf48ad8642 0x2a1e2d68a8695cb 0x257c31c4ae7946a) (w 0x125a574c5f712bf 0xd942494aeb822a 0x175c30c4aed87ce 0x128c08f8ad295df)) (q (w 0x2bc619084f095a7 0x29ea579c4a30905 0x8f41674af58182 0x2be63a7870695ef) (w 0x114a57dc2e7019d 0x942294afd8632 0x2bfe1d1899a804b 0x5ca580c36d0901)))) (q (q (q (w 0xdb45184b038bea 0x1ce632f87389463 0x5ca506c4251419 0x266a118c2370462) (w 0x23c43144237941a 0x2c162a88628941b 0x2c1e18c83e70895 0x114422580bb081d)) (q (w 0x2c2e11c830a9613 0x1842586c2a70c19 0xfe42e645eb8bd6 0x17ac3054b0f8be6) (w 0x2c462fa85ce8bd7 0x1972589c57d1469 0xef41dc803f001e 0x10fc05583f50dea))) (q (q (w 0xe7c1c240ab8872 0x2c5612a81728deb 0x14f258bc31908a1 0x1c9a1c6c397071a) (w 0xcbc22543978cbe 0x2c664488a928e4f 0x1262582c5d91609 0xb4258dc12f0702)) (q (w 0xcdc2284b1d85d2 0x2c8613d8266963f 0xc5a591c2d305a2 0x49c1684b258662) (w 0x3840054b278396 0x126405f840c9653 0x12ac1bb8a8d1657 0x27dc2694b2d862a)))))))) (q (q (q (q (q (q (q (w 0x2cc62068492965f 0x10e2599c3210871 0x3043a24b3587ce 0x2cde190843e8e8b) (w 0x2ce616781e10e21 0xc2408880b10225 0xb940e182d08163 0x2cbc22e84d08223)) (q (w 0x2cf61c284989677 0x28d42068009017e 0x2d0612e829a967f 0xc325a1c2ef02e5) (w 0x1a640de4b458472 0xcc422841bd8cf2 0x1c96392851a8d33 0x26525a3c56b0c71))) (q (q (w 0x125c24c83e706ca 0x2d261f38492932b 0x117e234845f062d 0x2c7a5a5c0510399) (w 0x11c418b4b4d81d6 0xe8442d447188f2 0x149430e43a1884a 0x216e301861888f3)) (q (w 0x185a595cb2b0925 0xbbc31f4b4f8bf2 0xbac31e4b518ace 0xb1c2a64b538bf2) (w 0xddc50d85650c7e 0x151c31989449437 0x2d5e2c284e496ab 0x6ea5acc3590c39)))) (q (q (q (w 0x16f2347c66d0d1e 0x180a5adc7810e9e 0x148c30e4b5d8506 0xe6c1ce8a6c96bf) (w 0x14c40b7860296c3 0xfae1f583f296c7 0x61c1f9c25302e5 0x288c5b2c2a1053a)) (q (w 0x2cca5b3c1cb0386 0x1e163c28b3387de 0x18625b4c7030901 0x101c2ea4b6b8be2) (w 0xe9c1cf849296db 0x2dc62598a8896df 0x117a5b9c2f715bd 0xb3a5bac40116de))) (q (q (w 0x2cd42e64b7784ba 0x117c5ba8b70966b 0x2dd62b6863a96e3 0x2de618b856b1511) (w 0x2ac62e68ab10b9d 0x29c25bdc2e5060d 0x140764b7d84ba 0x2b4e16d8ad296ff)) (q (w 0x2e06442841f1655 0x2caa5c1c1a70a61 0x17dc30c4b8586e6 0x149c28f8190970f) (w 0x2e2e2b3863a9713 0x2e3621484231109 0x2e12574cae9062d 0x9042df4b8f862a))))) (q (q (q (q (w 0x15944cd4b918bc2 0xcac5844b93862e 0x17643164b958626 0x1b7618786dc972f) (w 0x26425ccc2f502e5 0x26461868309045a 0x26425cdc2f91731 0x5e42794b9d82c6)) (q (w 0xa243064b9f8a26 0x142410985a08513 0x17a25d0c617060e 0x27222f4c69d0eae) (w 0xba41844ba3873a 0x9dc20d85e8974b 0x1014074844c84ef 0x18bc13b86288837))) (q (q (w 0x17a613d86e484ef 0x27725d3c26105a5 0x1a743ab4ba9873a 0x2eae37f87528eaf) (w 0x266a5d6c5d70b81 0x250a5d7c3150ad6 0x250e31e86390746 0x5ca5d8c3150aed)) (q (w 0xfbc21d4bb385ee 0x2ede1f78438976b 0x2ee619584050895 0x2caa5ddc6c90579) (w 0x275c2328bbd8956 0x2e4e4648b92977f 0x18625e0c23d0535 0x11cc4644bc38bf2)))) (q (q (q (w 0x1b5a5e2c4d509a6 0x18f2566c36d159a 0x17d431d4bc78bea 0x2b6656c86f89793) (w 0x275a5e5c6690579 0x7a431d4bcd87a6 0xc242148b5c979f 0x84c1834bd18c32)) (q (w 0x2f56171817297a7 0x185c5ebc4270c05 0x8cc116817297b3 0x2ade3228ab697b7) (w 0x8ea5eec2df10f9 0x17643af4bdf8342 0x17942ad475f8c8a 0x47c2414be18bce))) (q (q (w 0x18b45f0862e97c7 0x2f9e2e3854c97cb 0x2fa601380bb0015 0xb4a5f5c46708a1) (w 0xb6c3174bed8392 0x145428b855a97df 0x2b605686ac97e3 0x1ab625d84b7062d)) (q (w 0x9ec1694bf3899e 0x4ac1684bf585a2 0x109c20f85cc97ef 0x2fee20f840a97f3) (w 0x244e5db83ef1225 0xc5a5fec37d1701 0x10944e14bbd977a 0x126405f84929387)))))) (q (q (q (q (q (w 0x2abe20f8aae97ff 0x2cca600c6f712ad 0xb323c3c3210f0e 0x1d5c2f54c0384b2) (w 0x131436b80aa8bd7 0x134a055c6f71222 0xbcc184475787b2 0x184443c84f4980b)) (q (w 0x79c0f4863e90f3 0x9642f885ce980f 0x2a465488a3c9813 0xb32605c2e517a9) (w 0x802606c2d1017a 0x47c3594c0f843a 0x2dc025800a9823 0x30562c787ca9827))) (q (q (w 0x1e0a60bc5810fb5 0x162c3eb4c1981a2 0x30760d2830c9837 0x1f6260fc4290c31) (w 0xb6c3d94c218b0e 0x1acc36089b89847 0x17543ee4c2585b6 0x26844b58994984f)) (q (w 0x18745b18618932b 0x30a64a6859e96c7 0x1f323a6c74d0b79 0x9fc1334c2b82f6) (w 0x30be2a785a2985b 0x1132618c2e90f9d 0x1cf46174c33930a 0x112c5f48450985f)))) (q (q (q (w 0xa4c4c484f6986b 0x21bc4b685bc9313 0x13cc0f9853e92db 0x1d0c43f89990b42) (w 0x238c10041f38c86 0x1aa63548202986f 0x22364e081b71119 0x125a61cc1f30ee9)) (q (w 0x98a61dc317084a 0x30f62ea85cd04fe 0x114c22683510675 0x1752620c403187f) (w 0x9fc2ea4c438802 0x1752622c4010b9a 0x311e2008c4504c6 0x30ea624c1c71645))) (q (q (w 0xe1424a4c3b944a 0x31360c582a09897 0xcd44ea841f08a1 0x314636182b8989f) (w 0x25e42a04c538402 0xc5a62ac20112f3 0x9a414e4c57865e 0x3166150819102de)) (q (w 0x316e0be817712cd 0x170262ec4db0b79 0x8743c74c5f9292 0x318e12485c098c3) (w 0x14242eb8ab50b41 0xca255ac61d0c32 0x2d645b143298dba 0x31964b585c08dbb))))) (q (q (q (q (w 0xa3a633c8e303fd 0x8bc5bd4c698492 0xd741a9845098d7 0x31be31a8b5c98db) (w 0x31c63a78aef0b81 0xddc24c83a70a99 0x15ee0f6857a98e7 0x2c5a628cc510409)) (q (w 0x191c6294b1788aa 0x1034210849898a7 0x175c4374c75952e 0x31e624e849898ef) (w 0x18ec63dc1e90aed 0x5d45e04c7d860e 0x19a40ff82b918ff 0x25643154c8191c6))) (q (q (w 0x135425b813692b3 0x32162b8863e9907 0x1344643cbcd09a5 0x322e2a8862a9913) (w 0x323609b8bcd183d 0x259a647c3510679 0x512648c05900b6 0x16fa649c1190186)) (q (w 0x2a0c2a64c9589b6 0x18e431d839d04f6 0xd7430b4a838aca 0x17340608a83062e) (w 0x18645fc85ed0b9e 0x1cc3c54a838bda 0x235264cc7d1192f 0xc841de4c9b88ca)))) (q (q (q (w 0x327e1e785a4993b 0x69c650c2c3060d 0xd74298816f04c6 0x328e2e785cd0182) (w 0xc5c63984651561 0xc1a652cbf906ba 0x98c6528ca7858a 0x69c2e780c102de)) (q (w 0x17341ae8ca30a62 0x329625584989947 0x26b43e54ca986ee 0x185a556caad135b) (w 0x328e2be85851946 0x167a655c64d0fc1 0xb940f74cad8c9a 0x328e651861883df))) (q (q (w 0x186a2bdc57b05a1 0x1a2a657c35706b2 0x196c34d49ab9356 0x22e43e641bb8376) (w 0x121436c83ba8d37 0x108420746d98c8e 0x1b9c1dd48b9891a 0x32c61e7836d1382)) (q (w 0x32ce31d84290c01 0x283c4dc4cb58c7e 0x283e323864506da 0x18324b7c96f0c19) (w 0x1f724acc64512b2 0x19146584cb78b9e 0x142c4ac4cb18c8e 0x2be42424cb98aa2))))))) (q (q (q (q (q (q (w 0xfbc5684cbb8b7e 0x159c6598b50997b 0xbbc4a24b5185de 0x32fe210840a9967) (w 0x15da4d7c9af0c01 0x18ec0e883a70b06 0x17fa451c8a30c7a 0x31b429949af935e)) (q (w 0x33060178c908a67 0xee2661c58d187d 0xe940a84cc586da 0xe120a8c4bb09a6) (w 0x2b521d2c49b144a 0x6241514ad58aa2 0xfee1fd8316998f 0x33263ce85d90f31))) (q (q (w 0x1702665c5d91069 0x138a666c7070e9e 0x12fa667c57d0afe 0x18ea668c4d113fa) (w 0x1cc4744cd38bda 0x23a63238321079e 0xd3266ac4db0fe9 0xc428883bd1222)) (q (w 0xc221a6c647079a 0xe9c2bb43cd85c6 0xc341e688f699af 0xf340b94cd991fa) (w 0x243648683ba99b7 0x2ae266ec45509a9 0xc4c25f4ab98bae 0x33865058cdf8622)))) (q (q (q (w 0x18f2671c5510fb1 0x134266bc63b19ae 0x339e24e8ce588aa 0x3b266ec3cb19b9) (w 0x1f62674c44d14c2 0x33b63eb8ceb8b0a 0x127425188a50fa9 0xf741f08316914b)) (q (w 0x33be1ae8a8e87bb 0x1872678c6170c32 0x180c2138313151e 0xe4c1a44cf399e2) (w 0x167c0ed819b04e6 0x19342d0862b0c52 0x290c02882ce8693 0x168267ac27f0506))) (q (q (w 0xbc45fb4cf78a16 0x2fde174830685e3 0x18fa67cc45311a9 0x15f43ec4cfb9192) (w 0x1f2a67fc1b719fb 0x14c0984d018b06 0x17e4175863a9a07 0x185c29288c89a0b)) (q (w 0x1872683cb530bf2 0x8d42d94d098a4e 0x34241d086170c62 0x27dc2674d0b8a4e) (w 0x2cfc56d87d49a1b 0x15fc2c087d70fa2 0x1f4c3ec87dd08aa 0x2fda687c56b08be))))) (q (q (q (q (w 0x112c3e94d11846a 0x341c68881729a27 0x34245e181729a0f 0x184c17a863c9a23) (w 0x345e17a89089a2b 0x17343ee4d19819e 0x15ac17a863a9a37 0x5cc68a8425062e)) (q (w 0x344429385250c26 0x2d3c68581729a2b 0x153c6874d0b9a2a 0x160464d857d0b66) (w 0x92414d87cc9a1f 0x1a8445e82b9047a 0x18fc64c82d50402 0x84c2d582310342))) (q (q (w 0x1f2c06781b71a1e 0x15f43ec85830b02 0x17b43ee85f70f9e 0x341c0b986cf0c2e) (w 0x2d3c6858d151a22 0x242447e46cf9a2a 0xdb43ea490984a6 0x342e49987d69a0f)) (q (w 0x18b2687c36d0909 0x23c437c4d118efe 0x3476236861c9a2b 0x115413f88651225) (w 0x347430e860316ba 0x1f5c3ee83210c42 0x27dc5b148658fa2 0x13440b483e49227)))) (q (q (q (w 0x244c18a84290afa 0x188443283590c26 0x1f741f78acd0fb2 0xf2c25187d10fae) (w 0x219456887ce90cb 0x175c54a87d307de 0x184c48984230fba 0x18841ac87db0c9a)) (q (w 0x2a042a887d90b0e 0x19342eb83cb0946 0x1f42432c7db0a12 0x219426189138b0e) (w 0x128c54085510fb2 0x193428485d70796 0x6e40dd48658fb6 0xfc413682b505be))) (q (q (w 0x16fc3158327008a 0x1f4c29e853f0b7a 0x112c49f877d11e2 0x167c18c873d0e7e) (w 0x1f64499855114ae 0xf2c43287d5171a 0x108c30985090bae 0x19341ac8531032a)) (q (w 0x17dc3f083d70fb6 0x1f5c09b85ef0fba 0x2b360b087b2856b 0x184c64684d1056a) (w 0x219451c87b2856b 0x17bc2fb87e108da 0x1c6c2784865856a 0x130c3ec89330dae)))))) (q (q (q (q (q (w 0x1d34278471b8642 0x21962d688648e9b 0x3264568c5890f95 0xf2c1de886507ba) (w 0x219615a87d10986 0x344146829f0f99 0xfbc2e08441047a 0x1c19d428d82ea)) (q (w 0x108c14fc40f1612 0xa3427a4c8d952a 0x1bac4b588db0ec2 0x219438d428d8dd2) (w 0x32343e98321051a 0x11f42eb83cb0fba 0x1f5c30983590a12 0xa3615a87d10986))) (q (q (w 0x2b9215ac64d15a9 0x2fea38dc64d0aa2 0x6dc29f486588be 0x2b961c0800a95ab) (w 0x1daa5fdc8b30405 0x148418b476b88b2 0x23f43bd85a0991b 0x3476183858d0426)) (q (w 0x275c236825d1709 0x1f343ef829d14da 0x41406882a90562 0x16843a4867f01fe) (w 0x197c3e7802f0442 0x50416f82dd05b6 0x1e840a984cf08aa 0x1b6c25187d502ce)))) (q (q (q (w 0x5843d984a507a2 0x1e2c1e787d10726 0x12741e584d302d2 0x168410e8c149a3f) (w 0x347c31587750e86 0x5a43c583cf0fa2 0x347e24e83cb09a6 0x3486018802f10f9)) (q (w 0x284082819f1a3d 0x189432686770cfe 0x50c0a0813f0c4e 0x67c2d04d1f805e) (w 0x16842878c1a9a47 0x19cc05083cf0fa2 0x1d2469181050cf6 0x1f6c326802f1a3e))) (q (q (w 0x50c0a0813f0c4e 0x19d43a385a2820b 0x1b6c1e880310142 0x29943d081050cbe) (w 0x12940a182df05ba 0x1f6c32684a7027e 0x28631382d508aa 0x4162c0858b0a61)) (q (w 0x4fe26d88810c91 0x50640784590f45 0x1a6a0a1c3ef17c5 0x248c18446738566) (w 0x2206339830d0cf7 0x9a2491c2270619 0x347e13f85c90182 0x133c6868359151d))))) (q (q (q (q (w 0xd642c185309a47 0xc4c18a83e49a4b 0x22040b081349a4f 0xf3c1dc4d298566) (w 0x34b613f829a9a57 0x34be2268d1f0539 0x12741e785511501 0x1f6c3f087d10fb2)) (q (w 0x17b42c785890926 0x2c13480530b06 0x62405e827f1a3e 0x34c62eb82a1053a) (w 0x2dc07780050261 0x186430e85091a62 0x11543e984590fbe 0xd4c18b4d318f42))) (q (q (w 0x271424684ab0896 0x89c10849c5899e 0x16346928d338306 0x2c028804b138a) (w 0x187469780eb01d2 0x25a44b849c58c32 0x1f744998a1f0e7a 0x8f4622827f0b4a)) (q (w 0xa6c0b983cf0a16 0xc1411287d10fb6 0x138c2c785830426 0x5a43c585890422) (w 0x34cc2c687d70fbe 0x217c49984f292e3 0x167c18c873d10b2 0x142c3ec8551113e)))) (q (q (q (w 0x13cc2a7889c913f 0x10041fb89331336 0x227c3f084ad0926 0x1f443ed83cf0a16) (w 0x5d42c785890b06 0x12c2c687d712e2 0x5a43c5805100a6 0x2fc226489d8fbe)) (q (w 0x271444e813101d2 0x5a40b0878b1a62 0x191415984551a52 0x2a44ec8810ce6) (w 0x113453089c581d2 0x34be07582a09a53 0x34a4201800b0312 0x133c25687e09a53))) (q (q (w 0x1f6c1e7834f113e 0x16242c187d10676 0x5d40c587d70b1e 0x1c6425689949a63) (w 0x142c44f84f30fc2 0x1f6449987db079e 0x163c2c485830fa2 0x1f740ba818b0fae)) (q (w 0x894108489f8802 0xe7c2bb8055009e 0x1624256899b0932 0x22a431549958b06) (w 0xb6c2a885bd1a6b 0x1f6c4ca87e112d2 0x16242c187d91266 0x26561f387dd0c8a))))))))) (q (q (q (q (q (q (q (q (w 0x265469bc58d0fad 0x191420083f7113e 0x125244fcd290fbe 0x25c24cac4ab06f2) (w 0x34c424d8055009e 0x34a4002889f0896 0x5a40b0878b0f66 0x11543ef84590fa6)) (q (w 0x227444086730c8a 0x163454a489f8f42 0x12a426784950782 0x112c4ca8353062e) (w 0x82c18343c18c3a 0xa6c0c58d2318de 0xf0420083f71a3e 0xf0630e86191a52))) (q (q (w 0xa6c05d818901dd 0x1f424b8cd1f053a 0x13d419089958b1e 0xd941908d2a9a47) (w 0x160c24d87d10fb6 0x348c38f86ef0b1e 0x191c0ba818b0fae 0x163c2c483849a47)) (q (w 0x3bc24d8a25000a 0x348c150829b0172 0x1e2c1e087d312e2 0x142430c82b302d2) (w 0xd4c5334d238c3a 0x348c44f4d298896 0x2274440867308aa 0x227e56784f2913b)))) (q (q (q (w 0x278618289e105f9 0x2784567c8f7060d 0xa5c13f82690bda 0x34ae17c83069a47) (w 0x34e60b98d31844a 0x283c3ed4d3b84fe 0x16242c187d10fb2 0x128c16d8d3d8b1e)) (q (w 0x35063d9811f1a7f 0xa8414d80b904d1 0x350c0c18d389a87 0x35043f085ed0bf2) (w 0x5843ea84550c32 0x22041598673113a 0x35060c181729a73 0xf2c2674d459a86))) (q (q (w 0x3526105829a9a8f 0x3514141827f060e 0x299a6a5cd310566 0xa6c68f844b06aa) (w 0x163c2c68183044e 0xacc6a585f502e6 0x1a410843559a62 0x1bb415f83bb035a)) (q (w 0x122438687090cd2 0x17341e7836d07ce 0xb543e887d90fb6 0x16242c189d1047a) (w 0x89c14d83070b1e 0xacc0b98d450306 0x27d215fcd310c8e 0x15dc3204d4584aa))))) (q (q (q (q (w 0x19026a5c315096a 0x327a6a6c4cf0b62 0x1f44285893314aa 0x2324197832b0fae) (w 0x352c58483191a9a 0x35142c482130fb6 0xafc68c82f5060e 0x19141598d3106aa)) (q (w 0x1f821aac7df0faa 0x11643e983551a7e 0x1e8422a8d390fbe 0x1ecc08f81690f16) (w 0x1f54440867302c2 0x2c1c2444881913a 0x33a52ac3b9113b 0xda440c2b31102))) (q (q (w 0xd6c26a4b0786b6 0x43408980e3006e 0x89411481730502 0x59c184830d044e) (w 0x33c34d888108aa 0x2904458410d8566 0xf8c64c42818622 0x2eac2e1488187ae)) (q (w 0x187268cc3ef176a 0x2a9a69cc44b06a6 0x34fe16782d1038e 0x290a392c31b0e49) (w 0x117409b4d458392 0x274c26a4d4d89a6 0x354623189c29a9f 0x2aba2d8c1e90b61)))) (q (q (q (w 0x10a46374aaf888a 0x22e605f88b898df 0x29126a9c1591809 0x19344e04d5582c6) (w 0x2e5e3258b969383 0x2ed24dcc64d1371 0x3ac6634bb58982 0x1b5e26186d6998f)) (q (w 0x2d42599c4c31665 0x11a469c4b5182e2 0x1e1626187849a73 0x1c92612c64d1849) (w 0x193c44147258642 0x28b63258a2c9107 0x2a02397c4c30e5d 0xc741a64a818c9a))) (q (q (w 0x2efe2368bbe869b 0x2ad2304c64f0c11 0xc046404ab58c9a 0x21c00280889903) (w 0x3c400380f2810f 0x3c62608bb68113 0x330a079c4691729 0x193c58244c18b1e)) (q (w 0x286e2598a1a960b 0x24225dbc0091891 0x130c518490984f6 0x1e1e26287869463) (w 0x2b6a1a6c45b0699 0x1934446445b898a 0x2b6e0f28576911b 0x312617482e30c09)))))) (q (q (q (q (q (w 0x330e029848f070d 0x355e46e86050b9d 0xa82012c0210049 0x1c0984d598312) (w 0x128c5cb4d5b800a 0x357e26d84f29abb 0xc1a6b0c0170301 0x275c30c4d6385ea)) (q (w 0x359e1b68a369acb 0x35a61598583019d 0x6426b5c32109e9 0x210a6b6c269000e) (w 0xa826b7c81f0642 0x2ccc3e94d718042 0x5d44fc84f29ae7 0x62c54749f98536))) (q (q (w 0x9ec30b8caf0536 0x62c6784caf8506 0x35de15980ce9aeb 0x24326bcc2f902e5) (w 0x15443ea862b06da 0x17b468f87e10936 0xacc32386450bae 0x35ee22280ee921b)) (q (w 0x243430c85cd0212 0x12c027878b079e 0x1f44134800b00f6 0x2e413d87db0fb2) (w 0x83c150829b1ae2 0xacc2c4858f13a2 0x33c03482d50ce6 0x35ec2e6420f8566)))) (q (q (q (w 0x78c0e98269000a 0xa6c10880b904f6 0xc1c30c8d750212 0x584691490d861a) (w 0x35f6074830d0536 0x15446218d670fa9 0x1ecc69887e119e6 0x60c14b8b7302e6)) (q (w 0x1f6c32386451afa 0x163c3e887d90b1a 0x16244e8890d0506 0x35a4186820f019e) (w 0x359e33983070566 0x18742ea810912e1 0x13d427b85091266 0x33c3398175052e))) (q (q (w 0x10fc37e887f0566 0x43432387d301a2 0x348c64588aa92e3 0x23c44b8829b0172) (w 0x1f4c190843f0df2 0x34448685d71ace 0xb5408686470c8a 0x1f5c4e887db041e)) (q (w 0x1f442c487d90b1a 0xc3415980cf0b1e 0x83e6b48673060e 0x18743ea83651399) (w 0xf3c28486d70772 0x244442f878b09ea 0xc84315876d02d2 0x13043f087d30aa2))))) (q (q (q (q (w 0x62468f85d71a76 0xa740ba8d750306 0x1f643e8820f0542 0x16342c4858f0fae) (w 0xc3416a80cf0fb6 0xacc3238645060e 0x245a107c6731ad2 0x300421f44c18c8e)) (q (w 0x191c32283210a16 0x140b380ee8df3 0xc1c05c81e303a6 0x22ae33982b30536) (w 0x13344e986330759 0x47c1aa82bf0992 0x1e2c0b087b313c2 0xa6c13d820f0566))) (q (q (w 0x5a43ea83070ce6 0xc1c13d82690e56 0x15433982b30536 0x3ac00580510092) (w 0x19cc10888ab01d2 0x219c2f540498b12 0x1bac250849f0946 0xdb408f83bb0db2)) (q (w 0x1cac0b087d50f66 0xc1c13d82690b6a 0x1e2c1e7834d0536 0x2c025804f00f6) (w 0x191407380e90f42 0x19cc08682b30c8e 0x163c3e885890fb2 0x1f6c10787df0a16)))) (q (q (q (w 0x1a42c687d71ad2 0x1e2a15fc0490042 0x127e1e7835582d2 0xafc05c802101dd) (w 0x19cc150829b0092 0x127456e404982ce 0x126024830c857f 0x17ae2a885890fb1)) (q (w 0x142c42b46d98fc2 0x191443c48ab9086 0x245e4488ab0921b 0x1240c18b73060d) (w 0x2e6418349718ce6 0x5cc69886d8939b 0x60c14e830704f6 0x19cc6b487db0092))) (q (q (w 0x1f8450a87d493c3 0x5cc1348d310802 0xa7418382d504f6 0x27842cf873f11e2) (w 0x60c1598645187e 0x83c3ef850b0312 0x127c024818b0fae 0x1ecc6b487db061a)) (q (w 0x243e8867312e2 0x27862c4893292e3 0x21bc26c85d70b9e 0x1d0442f886709e6) (w 0x142c0ba810d0e7a 0x62c3eb820f0fbe 0x19cc14b8d690fb6 0xf942674a158092))))))) (q (q (q (q (q (q (w 0x2b7618983150842 0x167c36c8d311731 0x19144b88307142a 0x83c3ef850b0306) (w 0x19cc024818b0fae 0x35a43ed830d093e 0x30414e46d98fa2 0x2c0748c3f12e3)) (q (w 0x1240c581890db2 0xfc32d46d98ce6 0x1bbc0b583b9077a 0x1c7c06980d7055e) (w 0x1304486821f0442 0x1f4c190892f125a 0x5a43d0878b0db2 0x19143e8849f02ce))) (q (q (w 0xc340ba810d0c8e 0x1f5c10787df0a16 0x1f6c33980490316 0x1b6a024c58f1ad2) (w 0x124067420f8bb6 0x14142e740498566 0x1c7e0d08d428db3 0x185a486cc910291)) (q (w 0x29fc2d04a158506 0x1e2c1e7899494ff 0x2e666bb80490452 0xa72600c58f1aed) (w 0x24ba691c61704fe 0xa740ba827f19e2 0x164c10986450542 0x8940b98c4d1732)))) (q (q (q (w 0x19cc6bb8049044e 0x31365b98308925f 0x24be21f80d1125d 0x1f7a69dc27f1a91) (w 0x359e284850b0c2e 0x1f7c6b4c50b1a6d 0x35fe16d8b969afb 0x359a6c0c58d1aed)) (q (w 0x5cc6c087d71a76 0x1246bb8227044a 0x95414d4d3b8ce6 0x13d4278817513c2) (w 0x35dc113822502e6 0x35226c1c6730092 0x8940b98d4984aa 0x1246bb82270ce6))) (q (q (w 0x12842af83989b0b 0x19bc18783eb00be 0x8f434987b30b86 0x1f5414d818102c2) (w 0x287c0ba81990612 0x176c4b484f305ea 0xc746c287dd13c2 0x21bc30885d71b06)) (q (w 0xbfc08683010fbe 0x89c112817304d6 0x1df442f87470ce6 0x2444038874110ce) (w 0x84c69d85a50e7a 0x8a43c586470c8a 0x30043e88d770092 0x22e41e0405f9732))))) (q (q (q (q (w 0x17ec69c83531612 0x187430c8b6b0a62 0x24ba0c0ca6d08ca 0x17c0c087d30642) (w 0x434159864709d2 0x8940b985930ce6 0x30043e88d77044e 0x34ec2d2873d0dee)) (q (w 0x19145cc80490426 0x18f202fcd771a6e 0x60617a83090996 0x25a43ee825513f1) (w 0x219c30585d70302 0x169439e874110be 0x19146c087d70a16 0x5cc5cc8213021a))) (q (q (w 0x1246bb8227044a 0x4363ef805f0ce6 0x62c69284cd0c39 0x17c65783090536) (w 0x8940b98593021a 0x19cc0248d77044e 0x9fc266861885ff 0x434657830905fe)) (q (w 0x89c11281730b26 0x17c33980491aee 0x20fc285885280bf 0x20a42ec882c821b) (w 0xc061b6854285ff 0x264a187c5d70ba5 0x1260248d7700be 0x187430b842716b9)))) (q (q (q (w 0x8d45fb8527060e 0x31ac484825d02e6 0x17e2c180cf11fa 0x15f451487451af5) (w 0x109c0848603199e 0x2fdc186861d0c2e 0xb3a18ec30705c6 0x15fc0c84399816e)) (q (w 0x9c5c4831d046a 0x33c02f829d0536 0x24da02fc58311fa 0xc7647e80cf16ce) (w 0x24dc1e0c711059d 0xc741f5c2e302e2 0x9c0b7819101de 0x23f414e83990536))) (q (q (w 0x160c067890905c6 0x41c67a8284863b 0xe64013800b063a 0xc24484829d0536) (w 0x160c47e80cf05c6 0x2dc0c88298820f 0x12b455e4299800e 0xc1a250c563063b)) (q (w 0x158c55e455f8ee2 0x19ce11a83068bf7 0x41c3b8469382e6 0x1f423a3c30d0e23) (w 0x2dec0b949098b02 0x1c440838583019e 0x355c0c384e2925f 0x278612e8b411327)))))) (q (q (q (q (q (w 0x12142a181151375 0x1f442df836d047a 0x61c3eb85811266 0x26ee3ee87d90c8e) (w 0x24cc4fcc57f0fad 0x23f414d823d0b7e 0x25a4316876d0efa 0x1ecc3ea84a30fba)) (q (w 0x1df44dd87e10c8a 0x18b43b68703127e 0x128c4f087dd12d2 0x2bec3ea87e10f66) (w 0x24bc1838bf705aa 0x23f406786450afa 0x1c44083805f0b06 0x26ee5e085be925f))) (q (q (w 0x25a447e876d0efa 0x31413c4b678fba 0x1a740b582af04f3 0x8f43e88c99069a) (w 0x26ec3aa829b0b02 0x59c0b487a10f16 0x18b42ac8557094a 0x25a44998b670c56)) (q (w 0x1f843d987dd0fae 0x19143e587d90fbe 0x33c5fb805f11fa 0x1c441838afb05aa) (w 0x15fc0ca85830e8e 0xf9c3a5876c9377 0x153c2bc8b6f0c56 0xabc30745798c8a)))) (q (q (q (w 0x1f4c34e845902d6 0x1e2c51a83f7069a 0xf6c4fb88810f42 0x1274252816702d2) (w 0x18ac31685590aae 0x1d1c322875b0eda 0x1f7c3ec8195125e 0x112a3a5c7d100be)) (q (w 0xc841f387d3099a 0x1df427b85bd0632 0x15e42d9874b10be 0x1f5c3e889691266) (w 0x1f2c3f087b30fba 0x5d40d181870b02 0x24bc02f88fd1376 0xb540678b7b17ee))) (q (q (w 0x1d1c388830715f6 0x59c3d045798b06 0x15e23a5c4590e8f 0x15f44f045798afa) (w 0x41c02f88fd0af2 0x160c38880cf17ee 0x160c0678b7b02e6 0x2dd202fc711020e)) (q (w 0x274a083c56d135e 0xb7454245798976 0x18ac2d084a5094e 0xc22388c6450c52) (w 0x227c315492f82d2 0x227e322855109b6 0x130622c83210981 0x26ee4e086e70779))))) (q (q (q (q (w 0x5aa542c3d10ab5 0x6845a04afb85be 0x24dc0b94b6796fa 0x2dd61f9829b041a) (w 0x2dd45ccc22516f5 0x32be21186029803 0x119430e86191a52 0x136c45485c299eb)) (q (w 0x21044248d259372 0x34ee427885310ae 0x35de3cc83cf1035 0x1db4540877d0b82) (w 0x1f84322862d0aa2 0x360645485c09af7 0x191442589e3108d 0x278c4264d7b9af6))) (q (q (w 0x35ee3228d7b10a2 0x360e42885d91099 0x2f844dc83cf1591 0x19142ec88471036) (w 0x33246c187e11593 0x2c12664cd3b1af6 0x43441d85d91b02 0x278a6bdc50b1156)) (q (w 0x35ec428884d1b06 0xc5c19f8d3b1992 0x2c2424c849d0956 0xf9c222844915ba) (w 0x136c3eb49e38c8a 0x2a0269dc5bf1993 0x4343cc881b079e 0x1df43ec85511a76)))) (q (q (q (w 0x34ee322862d0eda 0x206c3d8834d1591 0x214c086883f0f32 0x20da086cd3b12d2) (w 0x3582564c7c70946 0x1a7444f8a570d2a 0x142c26d83cf0aa2 0x20bc4098831069a)) (q (w 0x129425387930f52 0xd362ec86450946 0xf3c2a88c290b7d 0x1e243e0850b09b6) (w 0x17641a687bf0f72 0x128c41a434d8c8a 0x434564834d0f8a 0x278c24d87db0fc2))) (q (q (w 0x214077804f19ea 0x96c69980690042 0xb5416282c3047a 0xa840b0816902ce) (w 0xc341838b410536 0x5bc0ca82270306 0x16342c4858f1802 0x13e14387cb00be)) (q (w 0x26e40a386870ef1 0xc1a086c2df00b6 0xd361718937040e 0x142c2df894d0b41) (w 0x1a3a34ac64509b6 0x1b3417041d983b2 0x18ac02487110cf2 0x168428b877d0eda)))))))) (q (q (q (q (q (q (q (w 0x1c4632287510e86 0x1e2634d816119b1 0x253616f88358f66 0x1f744f1c259159d) (w 0x1504396874f0b82 0x6b411e836507ce 0xb441678499092e 0x23f252bc69b11fa)) (q (w 0x278e34d82d513c6 0x2843ef85090c3d 0x1d0c10987110b42 0x170413f8751060e) (w 0x8f44f187dd04ce 0x4b402f87db0c8a 0x189431387d914ae 0xb544a682dd093a))) (q (q (w 0x5a43c584a30faa 0xf9c34d8cd9106a 0xb3410483068e23 0x1a6c16a88fd0e22) (w 0x168c0508d468e23 0x24fc183873d0426 0x1f6c32281ad0a82 0x189c24e82d500be)) (q (w 0x336441a81690f16 0x4dc1c2494d8d36 0x9f4267842d0736 0x84c47b80a104fe) (w 0x25341668307093a 0x1e2c388849306ca 0x4bc0b4805f11fa 0x189c66c87d914ae)))) (q (q (q (w 0x1a6c16a849d0c4a 0x9f641a84a30faa 0x10b61b989d7099d 0x9f647e858904f9) (w 0x18963fd85d90ff9 0x23f2313c9690fb9 0x163c47e47118b12 0x189e3108626906b)) (q (w 0x5cc4a6c227060d 0xb44029813293c7 0x10a45b14a57981a 0x1a6c24f8cd8959f) (w 0x14c2600c05f0fb6 0x185c23985091a3a 0x1f6c32386450c32 0x33d647e894d00be))) (q (q (w 0x1f4c3eb893315e1 0x18a42eb8cf495e3 0x84c2d1873f11e2 0x17ac13e8645060e) (w 0x23f416a805f0fb6 0x23f42c787d11802 0x34ce285860c9a3b 0xab406c84590df1)) (q (w 0x1e843e687df0fa6 0x2da237cc05f0fb6 0x167c3ea873d06da 0x1f7c37c850b0802) (w 0x1f5c3ec85cd07ce 0x19142c6858913a2 0x59c02f87db0c8e 0x23f42c787d11802))))) (q (q (q (q (w 0x175c313869b19b2 0x17c3ed85eb04fa 0x2a025b4c8fd1a3a 0x1f446008b691afa) (w 0x23f42f58d1d0b1e 0x9f613e805f0fb6 0x23f25b4c2590fb9 0x17ae02f87db0bd6)) (q (w 0x1f4268ecbd30b45 0x30041dd4d3b906a 0x2fc2ea4d618c8e 0x4c0eb81ba9af7) (w 0x35841dc85410b46 0x464488893f0e86 0x283c3b68775023a 0x191c32284a31372))) (q (q (w 0x17c3ed88fb0092 0xdb460085eb04fa 0x1c443ec88350fa2 0x30c0628c908233) (w 0x358208ec147028a 0x1a0a01ec03d0086 0x3fa001c1250006 0x52404a861d08aa)) (q (w 0xf400180a70186 0x142c03887df023a 0x1e2c3d0858d0fae 0x674284816902ce) (w 0x24443a185a30b3e 0x1db43ba867f0d0e 0x191c32289b90ef2 0x33640a988fd0092)))) (q (q (q (w 0x9f402f87db0d36 0x300438887d90bd6 0x1ecc08c88350fa2 0xc8415a403d8f12) (w 0x17242008d670fa6 0x3042c68b230fae 0xb4c24c849706ca 0x1f6c34d88fd0c8e)) (q (w 0x300438887d900be 0x4643ea88350fa2 0x1e243d9803d093a 0x2bc453686268377) (w 0x217c01e849d0e22 0x1cfc478862b0e7a 0x20d43e88c010b3e 0x9f4322805f0fb6))) (q (q (w 0x10042e642b58bd6 0x1f4c19080aa8d07 0x175c15a85b50d06 0x1cf439f88f10c56) (w 0x17c3ed86450b3e 0x30043ec85eb04fa 0x4643ea88350fa2 0x1e243d9803d094a)) (q (w 0x2ae38884e909c6 0x168c061809101fd 0x1b433f87430cba 0x10fc49387010dfa) (w 0x29b43e980d90e4a 0x143428787df0db6 0x191c32280ab0a16 0x17ac02f87db02a6)))))) (q (q (q (q (q (w 0x1f3441a87d11802 0x1e2c25284a7093a 0xf40b387a102d2 0x1a6c66c87890f66) (w 0x23f426784551a6e 0x2c006803d093a 0x1f540dd812d025e 0x1a6c3c487b30232)) (q (w 0x2465ac831680db 0xf9c3158d150881 0xe6c30c84930bae 0x1f5c37c83210122) (w 0x19143e980d90b1a 0x17ac13e88fd0c8e 0x59c3d087cd0fa2 0x133408c87d5093a))) (q (q (w 0xf40b4806d1a4e 0x1a6c66c87890f66 0x298201ec05f106a 0xab44ac40918802) (w 0x1f6c31387df0a16 0x1f342f5827d00be 0x16343eb86dd0157 0x24402f88fd0c42)) (q (w 0x1b42668d27007a 0x6ec096812f0016 0x4643ea883500be 0x1ecc0b387a102d2) (w 0xf634d8cd90f12 0x1ecc3d080d50239 0x33640a9816102ce 0x310c685406d8d36)))) (q (q (q (w 0xb2406c87d30b1a 0x1f540b384990f42 0xf40e48cd90946 0x13643e688fd0d36) (w 0x8840368acd093a 0x14fc2a085a306ca 0x1dd4343893f0e86 0x336432287790eda)) (q (w 0x17ac13e805f0fb6 0xf40e487d9035a 0x1b63e688fd0d36 0x138c3418a6b0155) (w 0x3643e9858d0fae 0x128c3ea81670f42 0x18ac2eb87890f66 0x1f6c66c86451372))) (q (q (w 0x1f642f5827d00be 0x23f434d803d0392 0x127c4ca41198f9a 0x336408c806d0377) (w 0x23f434d805f0fb6 0x1b634d8cd906aa 0xad634d816919b1 0xc313c36d1a75)) (q (w 0x1f34053804901aa 0x1db449f85410086 0x1f642f581ad0232 0x23f434d803d0392) (w 0x59c66c406d80da 0x1b43d040a78d36 0x87c55a406d814e 0xaa43ef866d08ca))))) (q (q (q (q (w 0x25943e982a5055a 0x17c3ed86470876 0x19f403685eb04fa 0x29e3e6878b0dfe) (w 0xa9415480f91219 0x324410f81de81ab 0x2542d140f98cda 0x191407e8149012e)) (q (w 0x3e204ac6850cfa 0x31407b809b0442 0x29c06a8095027a 0x1b466c815308fe) (w 0x1d0c3bc86850cea 0xdac328878b0eea 0x24fc2a0836d00f2 0x1f6c13e89b90eda))) (q (q (w 0x1f642f581ad00be 0x23f434d803d0392 0x1f3447d86550ce2 0x1b6c28c85a080f3) (w 0x51408e80c70442 0x54c322836b00f2 0x1dd43a1868519b2 0x26e43b6893f0a82)) (q (w 0x6b402f87db04fa 0xf40e487d90bd6 0x19743c588fd0d36 0xdc460089c080f3) (w 0x51c08e805d0442 0x197437180790006 0x1a1466c81530092 0x24fc2a087750e86)))) (q (q (q (w 0x1f6c13e89b90eda 0x1f642f581ad00be 0x23f434d803d0392 0x13ac1de40038f16) (w 0x168c2cf808f0a36 0xc5c1b8833f1802 0x12a425587230dc6 0xaa424c866f0cbe)) (q (w 0x16c02e82a5055a 0x52404a87d5022a 0xc0618c93028a 0x1b40a986470c8a) (w 0x1dd43a186ef0d0a 0x24fc2a083650a7e 0x1f6c13e89b90eda 0x1f642f581ad00be))) (q (q (w 0x1e2c47e803d0392 0xe34d8cd90f9a 0x10e0218059028d 0xd2c32c828b12c9) (w 0x5ac2cf869d068a 0x19141108099011e 0xb43ba874311e2 0x6ec4e0407980ba)) (q (w 0x31c0628079011f 0x1b40a38145021a 0xc3ba87430cfa 0x1db449f85410086) (w 0x6b402f87db1372 0xf40e487d90bd6 0x54c13e868511fa 0x1f343c5869b19b2))))))) (q (q (q (q (q (q (w 0x1a04313812480f3 0x25415282a90cf2 0x1f6c024813d00b6 0x1a1402187d900be) (w 0x434d8cd902a6 0x167c2868c1a812b 0xdac3e8869d07a2 0x5ac340812506da)) (q (w 0x1914110821f0cf2 0x23c02f87db0092 0x2540a480c7018a 0x10c001800100f2) (w 0x1f3466c81530f16 0x1dd43a1868500da 0x26e43b6893f0a82 0x6b402f87db04fa))) (q (q (w 0xf40e487d90bd6 0xad456688fd0d36 0x2ad2000c69b19b2 0xe12001c3070426) (w 0xb1c24c839b0b1e 0x9f402f87db0006 0xf40e481c70bd6 0xe267869b11fa)) (q (w 0x32e405585d70d05 0x1f4c2c687d709c6 0xc3ef8459055a 0x9f402f87db08aa) (w 0x23f401e81c90fb2 0x34da021c69b0f9a 0x1a740b5821f1142 0x40408180c50062)))) (q (q (q (w 0x33640a982ad1466 0x7243ec805f0fb6 0x1f3447e869b007a 0x1cf468e403180da) (w 0x30ec49f8c01058e 0xdcc1f385410fa2 0x1f4c1d6843b06ca 0x133423289d708e6)) (q (w 0x10c01887df0006 0x1f540b4878b00c6 0x127425384a3094a 0x191433e86ff0002) (w 0x17ac3ed8cd90c8e 0x15d43ec81c7035a 0x1a6c01e81c9037e 0x1b4310805f11fa))) (q (q (w 0x33d2000c7890f66 0x1a6c24c82c70bd6 0x35a43084003807a 0x10c00187df055a) (w 0x127425185d70faa 0x15044dc862b06ca 0x43b287310eee 0x1f6c32287890f66)) (q (w 0x6b42f5827d00be 0x1a6c01e81c90fb2 0x33643a387cd11fa 0x8b466d40018d36) (w 0x1f72001c30d0466 0xe0454b40318ba2 0x10e02f87da807b 0x26e4036c9751381))))) (q (q (q (q (w 0x23e5ab854c80f3 0x256116823307e5 0xb4a04bc25d0599 0x96c14e8099816e) (w 0x2d04013829c8137 0xfcc14e40a784ba 0xa6a055c027030a 0x32c43ea40d587e6)) (q (w 0x3e647f817281ef 0x13fc67840fd87d6 0x2ef2086c61700be 0x10ec3ea85b712e6) (w 0x119423687d3176a 0x168439e86f7127e 0x1f7432386450aa2 0x466675845501a2))) (q (q (w 0x14c408c863b0fc1 0x1f6c2eb861906ba 0x2843d941198a12 0x18a4315821302c2) (w 0x15442d0873f11e2 0x164c29885850fb2 0x84c1ae85090c8a 0x254184878b034e)) (q (w 0x18ec3f0805f0fb6 0x69c06a81e703d2 0x28630c80490f9e 0x84c05081e90231) (w 0xc1c5a0829b0542 0x5b402487cf05ca 0xb4c0108c128143 0x35602487cf0546)))) (q (q (q (w 0x18342de84150691 0x1d3c39e876d0c16 0x14fc396893f10ce 0x154432289330a16) (w 0x25ba08cc7dd0fb2 0x128c3d941258c8a 0x1ac445c863c827b 0x114c1a889c88377)) (q (w 0x25c5a841df889a 0x1f4213ec2e50386 0xb54166428b8b16 0x35606a8210856b) (w 0x2c0978af30fa9 0x1db438180d50312 0xf9c05f862b0f66 0xb5417681e7022a))) (q (q (w 0x97404b8a031452 0x1243e786470c8a 0x16243ec855113a2 0x271206ac5830fb6) (w 0x12342054189998e 0x32d45d8860085db 0x8245fb434b99ae 0x1243e780010fc2)) (q (w 0x123c52b435191fa 0x11fe2c48cd686d7 0xba42c183511486 0x2fdc1138d3102e6) (w 0x1243e780010fc2 0xdb465d435191fa 0x23c3e887d91266 0x175c31887d70792)))))) (q (q (q (q (w 0x18641ac852106a6 0x4cc239804b0c3a 0x232425e87d514ae 0x1f74323849d095a) (w 0xb3411e8351012e 0x1f3c60682d1022a 0x69c5fb448f8092 0x1243e7857107e6)) (q (w 0x7a45bd451986a2 0xc5c28dc52b07e6 0xb341a8861d0a32 0x123c31f863d0bee) (w 0xf2228cc0490f9e 0x1402587d1067a 0x1f643ea813308b6 0x15941d187d3177e))) (q (q (w 0x275c2328473073e 0x1f74168851908aa 0x153c6068351012e 0x1243e7848f0c7e) (w 0xc84220433d8fae 0xf2437f83ef0fa2 0x3ac01487530fa6 0xa842df80d10042)) (q (w 0x15941d180ab1266 0x1f3c323839f0ae2 0x116e3ee83510092 0x1872011c0231ae1) (w 0xf2228cc35906ae 0x146c30e432d865a 0x49c005845b062e 0xcf417887d505a2)))) (q (q (w 0x8f431f85d70fae 0x17dc6068097059a 0x1243e7848f0c7a 0x2eac2e0451b86a2) (w 0x117c3e983ef1666 0x116c3ee851b08aa 0x303416881270016 0x1f5c19e82f10faa)) (w 0x123c31f863d0bae 0x1f3c04b82cd047a 0x28dc3510092 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12214837311),(1,12550668433),(12,130868802688602808906743815),(13,515043509127709532471063355532),(17,12282093703),(18,118211594018951),(24,134154512908402),(28,1099011914909311159),(30,1058466323049701515),(33,917567),(36,516155),(39,1135009922716000302),(47,1974335),(54,14056981996249687916592),(56,100949106390483070995275783),(60,37783101309053563100954672),(63,113809252556943),(67,113261375783055),(68,117659959230615),(71,1090000867967975594),(72,1094495120471548039),(74,842273747646161041),(75,1094478076094898346),(76,842270998262898835),(77,102816619511955),(80,616567892894602463990108176447),(82,133604756594739),(83,133603213631623),(85,842273747176317063),(86,34456378341592113233592347),(87,126033542186047456325828627),(88,995414275643351176),(103,12483674175),(106,601694173906081824886473261119),(111,102816619372691),(120,12618090910408166268998),(121,9187568539678377894089),(123,4421874812761987860653281990811662),(124,102816418250920),(126,8633918500243649183912),(130,128106997809320),(131,76473708765689468830515373),(134,136905573589055),(136,129205167038618),(140,4908922517805486298066573117087786),(142,47189459980612944594928172468646584326),(146,299616552599050415966396022834),(154,119859250954395),(155,14228791503),(158,85770296336475),(159,316947410622438425180156444710),(160,9150422813659485626426),(161,856689267271199337875698573341),(168,923341288442667156),(181,222104838832168),(192,139104597188789),(196,7932924208295196156042),(220,32340684347767820887670790),(221,76473708765672976156090523),(222,32038452888361113923944458),(236,18438258805648117498970122),(239,995413729243398294),(247,8707705472689861116044),(249,8620303888645783627377463232553007),(263,15053088164031054315592),(280,132503232192657),(283,9335169527061367455961),(287,17833685210871661313736710),(315,63140926257734053179022696360545189960),(316,1072091135083769661873400815641),(318,9335169523209788121261),(320,132504641339545),(324,930969599633468175430514532391),(325,1892430),(326,75264672265606002170798171),(332,69519986937908557700620435),(335,4908912642396202648349303235002568),(346,102816283967549),(351,10738180177),(364,14020088512500382261301),(374,8154424767462272884882),(376,1139531114798727325),(383,9298249001915302977622),(384,13355924648408021327914),(391,1094498968359288949),(398,139104060399803),(404,25995004526041467670028294),(406,7674777890850203615367),(414,76473745605105282454880319),(420,63145794036037720617211347521329856569),(421,626472622208523650349258932396),(422,842273747780362407),(424,1491007),(426,1318928),(435,27506161805062804009533446),(437,66800641758581733673107611),(439,136903627784342),(454,1630361895557636173),(459,198465338834984),(460,846779546229465235),(464,14832836817),(466,8634062630277010899082),(480,70729097265498520043225259),(486,12550840480),(494,14228791441),(501,8633918500243850543278),(505,842273747646120104),(509,968389932053233811),(525,1094493471136735379),(534,9187469461035861795019),(557,42041744296667589235494367652875853874),(559,136903762043084),(560,968386083359498375),(565,100063276130355),(568,136903761952921),(572,136905372664009),(575,9335151511560124752044),(583,9335174019112901099583),(591,88518270001231),(592,1139543212648259771),(600,1139531116342493384),(608,2454429084703073424759330862997526),(652,16711819465),(653,76473745605105282454249535),(665,9150634525731381903510),(685,37783101318056363772248104),(687,16174776500),(700,121510599254173),(701,76171182140342293014855834),(728,130307833077937),(756,103915862761640),(765,1139543212648267963),(772,124525262923408076350095440),(778,1121530463808848081),(786,9150675031733708955702),(804,233105055793214),(808,213856219643910),(809,13909651209998920245270),(811,218254266155014),(813,222652312666118),(814,224851335921670),(816,2332742054721694262400277683683342),(817,20106865613482366968483541731550371862),(818,136903694622889),(819,2810167),(820,3547451),(821,1914089222441615402),(822,213308745809960),(825,16174776489),(826,3514641),(827,3547409),(828,218256548134952),(829,100617193644192),(830,3514649),(831,3547417),(833,1099011914909573335),(835,3547421),(836,126034796609696959604080660),(837,237503102304318),(838,3187043),(839,17531343052985563827470346),(840,139104933011672),(841,132503769088172),(842,20106926480521241346459497879342301232),(843,218258695880776),(844,972895730502123655),(846,222656742391880),(847,15237289854452420100110),(850,166584602312766),(852,2596428235151315378489095767769102),(854,14832697501),(856,136355885244595),(857,94905289007684416478355482),(858,20106865603576428544311360690059599886),(860,91580853747288713860874288),(863,3547447),(864,3121467),(865,2580783),(868,2842939),(869,13208332681418425950255),(871,139104932995244),(872,118761216123083),(873,3099395317538511470598),(874,1121531013698519208),(875,100949254004974105169363023),(876,1099011915244781735),(877,224306009833544),(879,94905288935628472513347613),(882,103915929870504),(883,3023183),(886,3481935),(887,3514703),(889,3187027),(890,1067481768373346442),(891,3383639),(893,11179690730671198224406),(895,3514711),(897,3383643),(898,3416411),(901,3514715),(903,36573880323514957748928556),(905,65893393987040003142942866),(906,195164521971718),(907,3023207),(909,37783101309060161110409278),(910,972895731106586831),(911,8929061901823508881577),(915,1040450275608510665),(916,3023211),(917,1094495120404332698),(919,32342381650910976496230442),(924,200664362090536),(925,73450877460088965743984778),(929,3481969),(930,1053958323832209555),(931,1318936),(933,88518806937687),(934,35063091988392191936053318),(935,3449203),(939,120960171901073),(940,316950433158366405036788400176),(943,309521584070553927758970847288),(944,3449191),(948,132503232192684),(949,316949224343168704206558650393),(951,316950432973840416403817455645),(952,16174710961),(957,202868486029374),(958,3383667),(959,209465555796030),(960,230906032537662),(961,15975159621799385645078),(962,316947410474810426097557692478),(963,284757342233196325944452268046),(1068,1094495120471548102),(1069,9298280542512233480372),(1070,968358042658816138),(1071,3383655),(1072,2941231),(1073,783720353071489158),(1074,9187460452737296728210),(1075,3449209),(1076,3088753),(1077,13909421554458692288560),(1078,3383599),(1079,13872496542763753201752),(1080,83022926962826),(1081,227057741840446),(1082,2596448042192239092483072089964566),(1083,38690090862203211029659704),(1084,316949223900487379383126261798),(1085,36574286196931022469922886),(1086,3099395317540793450536),(1087,3481959),(1088,132505177284623),(1089,36574286196931022201487422),(1090,1058466873409683663),(1091,119311240405195),(1092,139104060407925),(1093,91277699689437103546294314),(1094,2535581007247054731934273276076046),(1095,235304079048766),(1096,133605831188693),(1097,91277847263391892245962766),(1098,11142671185715952746510),(1099,1094477525801844870),(1100,13577348635934796931113),(1101,118211527385238),(1102,856719797112265680298453819418),(1103,20771540478413699246004402463181340710),(1104,309521583996834513706558095408),(1105,9335151508261589835914),(1106,720660611163987997),(1107,132505648357536),(1108,3121523),(1109,9298276032309361516649),(1110,316943783365292170086168641550),(1111,16174620832),(1112,132505648308384),(1113,2744623),(1114,3449143),(1115,14631485535),(1116,133055739748507),(1117,139098758217868),(1118,3416379),(1119,2596457949339552330425275408416794),(1120,1135009372759654556),(1121,121510733422799),(1122,139102718124192),(1123,16980238489),(1124,16980353224),(1125,128646820257835),(1126,139102986281120),(1127,990912328437964954),(1128,1139531116141191322),(1129,3481903),(1130,14362984543),(1131,3383607),(1132,9335038908926667669664),(1133,3449175),(1134,133605831123122),(1135,972895731106570400),(1136,38689094494803559316766734),(1137,3547439),(1138,1080963428049485968),(1139,2810191),(1140,2292167327460309667052344253267985),(1141,103365838479520),(1142,139099966382240),(1143,1117027414004408500),(1144,3416445),(1145,1121529912374952103),(1146,98967926202540),(1147,12081045679),(1148,1139509673516662944),(1150,12215238719),(1151,12550815917),(1152,139100771729562),(1153,103366643826827),(1154,842269349062525062),(1155,986407080079573139),(1156,1974350),(1157,1139547611231699122),(1159,94018647244934),(1160,3383631),(1161,1925198),(1162,133055537406035),(1163,9003105606939359002838),(1164,16711418009),(1165,132503769030816),(1166,139104395567264),(1167,2039961),(1168,103916131229862),(1169,11745435808),(1170,76473561182725833756418252),(1171,64685131804301781553561614),(1172,990912328639307915),(1173,8929260079443331440723),(1174,13208413754460270542886),(1175,1540241),(1176,128650578813027),(1177,133056611278947),(1178,846779546565255338),(1179,102816619602090),(1180,102816619348115),(1181,15680308985534809243696),(1182,1135039063399211180),(1183,3383659),(1184,309521584070648513799190675530),(1185,9335151511563212128465),(1186,8929070911221921120426),(1187,2596428236361126641819263000952846),(1188,3039547),(1189,13392912720395093475376),(1190,12617900201),(1191,1400683263504826418),(1192,102808431255595),(1193,13688060632172052840508),(1194,70729097265498520043225226),(1195,15200693644016407478328),(1197,316950433453554850310979813432),(1198,98967926169768),(1199,9335151511563212128460),(1200,70729134158986667462181002),(1201,8633918497494601515146),(1203,1918659564040838266886),(1204,138555109056627),(1205,3416435),(1206,299616552599090951114170499154),(1208,116010758881427),(1211,13651153631026661179442),(1212,1364650067902414890),(1213,9297996781648163995804),(1214,76171218804133664291889308),(1215,9150422825756194070571),(1216,93695551328666912121282582),(1217,131949784834155),(1218,85222285721734),(1219,94904920018759747295854618),(1220,255045269358192319330250965014),(1221,113643491664804369251631160),(1222,139102985822269),(1223,98967926177937),(1224,16979853457),(1225,5111781311830583937523975525310631),(1226,1433678),(1227,990912328639144083),(1228,3481963),(1229,9335169527061367455956),(1230,94904919870141509616984090),(1231,13355929156954310008879),(1232,3416427),(1233,139104060145781),(1234,851282596369686674),(1235,1103514963975757970),(1236,139102985756733),(1237,38689094494810157191938090),(1238,93698170950976262201860146),(1239,9150688575525389566132),(1240,120411020452000),(1241,132505916866767),(1242,65591900464948588764602508),(1243,139104597278907),(1244,14020088508102268911676),(1245,2535581007247571321844127028871182),(1246,968389382498779286),(1247,118211393167510),(1248,13577366650333239574576),(1249,121510733488328),(1251,118211594215559),(1253,936862535503896711),(1254,139100033482920),(1255,972895731106144403),(1256,1859759),(1257,14564384972),(1258,968389382498336903),(1259,16711885004),(1260,316950433453550335714759475250),(1261,118211191816342),(1262,121510196510920),(1263,14832853192),(1264,623996742166819330510256767145),(1265,103366174040236),(1266,7969961829225159319755),(1267,3023159),(1268,257522660594037598166517596182),(1269,136903694131305),(1270,8356969316130658788217708012601392),(1271,16711876713),(1272,1135043461982617789),(1273,136355885326525),(1274,134156727500975),(1275,16174973137),(1276,1974374),(1277,1094477526070509718),(1278,14497194144),(1279,1117010369090683032),(1280,76473561182725833756344492),(1282,8486326532155951661190),(1283,102815948423322),(1284,1417376),(1285,14765596832),(1286,15385161086953331720284),(1288,8855486591412219510928),(1289,8043744272225300602907),(1290,136904768463029),(1291,977398780709625990),(1292,1094495120471548054),(1293,9335110971468977643707),(1294,1094498968963555482),(1295,139104597270716),(1296,968374535333232778),(1297,118209782145162),(1298,120410617782426),(1299,851278746333962378),(1300,1094498968359362743),(1301,14765629585),(1302,37783396492988639521259576),(1303,38689094629935189986885658),(1304,38689574245281106435366974),(1306,8634067138824709456076),(1307,316950432973840415854866948125),(1308,1080982672120594589),(1309,1135037413930541228),(1310,13356005721448725102666),(1311,12617752729),(1312,14564294809),(1313,134702725243050),(1314,11342708881),(1315,1035925232752582790),(1316,16979853469),(1317,228707009282110),(1318,100616656593031),(1319,38690238436163497690366014),(1320,15200693646216236204092),(1321,819753548673900678),(1322,57495885677360311363497576222870290458),(1324,38689094494810157191938074),(1325,38689094494809606832078874),(1326,38689094494807957900247062),(1327,316949223531480426020239458329),(1328,118761685926023),(1329,9187573055923462799573),(1330,1540249),(1331,8486475169637500305608),(1332,118211594469465),(1333,16712106199),(1334,136903963369680),(1335,623996742240588306150480822446),(1336,1035928531555958952),(1337,15906570445),(1338,130306625142984),(1339,139100905914431),(1340,13208413754460270772294),(1341,116010759110803),(1342,1121529913046130869),(1343,316950433269073898775002185776),(1344,37783212016548400826384464),(1345,9335174031210683580598),(1346,309519165997517736970058792977),(1347,9187564034979104710865),(1348,1139547611231781084),(1349,972895731106103367),(1350,129207314825421),(1351,1080992019110232231),(1352,896342341883292443312474710090),(1353,9298276039463033012434),(1354,9187514494833246453960),(1356,8486470664938361307336),(1357,12282380327),(1358,139104530301141),(1359,132503232192680),(1360,14295892128),(1361,139104597409992),(1362,190773858123838),(1363,98416425255046),(1364,1040450275608510671),(1365,1612380482799722594),(1366,11437765008663691845682),(1367,119861331779735),(1368,9003105606939157643476),(1369,13758603409),(1370,75263601827462591728287792),(1371,309520072839564486373655674928),(1372,133602609111123),(1373,1121524415823511724),(1374,139104060407995),(1375,968389381894627466),(1376,100617260769449),(1377,990912328639324365),(1378,1040449725516660871),(1379,11812470845),(1380,9150566931049000927325),(1381,3039567),(1382,1318940),(1383,5111783788315420822729688700616904),(1384,1925166),(1385,517286693199637728055689100903967705489437),(1386,13355929156955920621615),(1387,118761685827607),(1388,1544798451580813394),(1389,1080994218401956011),(1390,8855410050012246818960),(1391,103915392925853),(1392,1080959579356135568),(1393,132503701921952),(1394,1058466322579603590),(1395,41377110008942423982986738212496064716),(1396,76473745650166570851860680),(1397,120960977616923),(1398,120960976576587),(1399,16711876725),(1400,108207790133609757563224143),(1402,14161469587),(1403,103366643630131),(1404,3039579),(1405,14905532195049333653533),(1406,118211594076231),(1407,76473708765677925569274061),(1408,104576031423286146071412815),(1409,1139545412208001192),(1410,114852565094406983399596124),(1411,941344690761965702),(1412,8929206035155875692742),(1413,132503768924305),(1414,113643749955257345633607733),(1415,1139544311555875029),(1416,1139544311555596466),(1417,8892321555856643178700),(1418,1094475326778867880),(1419,118207567044679),(1420,9298276039463033086162),(1421,1058466873409495179),(1422,139100771664026),(1423,1040450275608019079),(1424,1089975025887764626),(1425,8929066404872709161106),(1426,968390481809039495),(1427,1058449279075721355),(1428,968358042658750598),(1429,8929215044004330766538),(1430,1090000317138518221),(1431,132505916833952),(1432,73148129640483477639479442),(1434,846824740312332085432238661702),(1435,103366958029716727928578070),(1436,70729097265498520244568235),(1437,132505916858528),(1438,70730278001249820706291850),(1439,599233709292125307270466224332),(1440,133603213631654),(1441,1139514622124392616),(1442,16174547089),(1443,1139544862318362829),(1444,120960977551443),(1445,837765199746654363),(1446,1040450275608289415),(1447,139104932921525),(1448,9335169527061300076717),(1449,1139547609687875765),(1450,626471715514145429128184512692),(1453,38689906390261073732845630),(1454,1135041812513849533),(1455,136904701575337),(1456,136903627743435),(1457,623997044361407791259610415304),(1458,1040434330542112918),(1459,8966153550553756868782),(1460,102816485367922),(1461,136905506881717),(1462,1094498968963268755),(1463,130306826453197),(1464,9335174031209609765079),(1465,12684951709),(1466,842273747377684648),(1467,1094478076094898330),(1468,76473745663681218024734920),(1469,12550799533),(1470,8966153550553756844200),(1471,819738705199775883),(1472,599234011523580212577161568458),(1473,1080992019110232241),(1474,73148129640483477639520461),(1475,139104932790485),(1476,9187564044322335940742),(1477,1139544861915447469),(1478,1103511116020621519),(1479,8929215044004330725581),(1480,13651153627726985224245),(1481,9335169527061300281544),(1482,8929206035155875651785),(1483,14020088512500852293692),(1484,12550791341),(1485,16980091048),(1486,16979796113),(1487,13208413748962376736809),(1488,111230362982076263191945324),(1489,121510599155912),(1490,16980074656),(1491,1094477525197996179),(1492,121510196502728),(1494,1666466560019677234),(1495,9335169527061703000269),(1497,103915929796765),(1498,12618090910408166268950),(1499,8929066404873044705419),(1500,8966090515553747280019),(1501,12802319643320634392602),(1503,1121529362820833482),(1504,12282282035),(1505,139104932790453),(1506,139104932724896),(1507,1139544311153000629),(1508,1139544312226742453),(1509,15975159623998677270554),(1510,136903761993935),(1511,1139544858761240749),(1512,9298280542512569057440),(1513,1540145),(1514,103916399591592),(1515,1135041812513890484),(1516,9298280542513307263156),(1517,12081045649),(1518,309510400067786367853067042845),(1519,8855234388183685062800),(1520,37783396502006285545832488),(1521,104575551798932480008347677),(1522,7707632599821088302430669345620008),(1523,74055672631994578025996458),(1524,116009685147786),(1525,118210788794518),(1526,1058448728716075162),(1527,114852675792881974466011165),(1528,37783396483989687744757812),(1529,118761216082077),(1530,102816485294234),(1531,16980074672),(1532,133605831155925),(1533,12359597778953730048014),(1534,73148683047312037668110543),(1535,120960977551507),(1537,1094478076094881962),(1538,12148015261),(1539,139102986313901),(1540,1121529913046163637),(1541,12685107368),(1542,103366643761299),(1543,91278068624314179287916558),(1544,94905289007702009469853725),(1546,1695790),(1547,1695856),(1548,15975560445464823652402),(1549,1695846),(1550,11342708873),(1551,136904030486741),(1552,1695850),(1553,85770296074299),(1554,309519165923766777377276010522),(1555,124258908258418),(1556,13688060625574446301264),(1557,100062470725671),(1558,1103514961828012178),(1559,15201184540224685473840),(1560,16980090938),(1561,7969961829221534875782),(1562,972895730300936330),(1563,15975159617400802197518),(1564,7727877866085110128723784175968303),(1565,986407629500252314),(1566,8966135548799832473746),(1567,8486470663288824971398),(1568,69521315270132641979064454),(1569,1094498968963571890),(1570,1094498968963571893),(1571,73450582456316567458594962),(1572,1117027411990913211),(1573,579422437386256546727319519370),(1574,11275600029),(1575,968391031765778567),(1576,153522700935622380045549748238),(1577,235226743528457478738983337998),(1578,267427389981714203185978359822),(1579,1040449725651321031),(1580,599232499111764944048062873734),(1581,31131758528153741401669642),(1582,13651113095330943262802),(1583,1418697662014308402),(1584,6862837375892594237487),(1585,13651113095329265180727),(1586,1878064824006098994),(1587,15975159617400802197542),(1588,93695994050526330485137446),(1589,16174768301),(1590,128107534688406),(1591,134706416558269),(1592,15533280025125631705138),(1593,8670987648569556943002),(1594,599229175598864247485581377675),(1595,13873054991866326212696),(1596,120410080493661),(1597,1080994218401956017),(1598,9335151511563211997372),(1599,12281339943),(1600,130872971751863002314694698),(1601,995414278797525149),(1602,1139531665762648237),(1603,1121517268058628256),(1604,136903963304096),(1605,114852675792886373922201660),(1606,1121524415823773900),(1607,1035947225669755014),(1608,15717511525130361974661126),(1609,703177750965524787600633831443),(1610,13651113095330943262770),(1611,79170139185167),(1612,113259361722383),(1613,136903761969247),(1614,100949106390486919353589774),(1615,111225898279992691517685777),(1616,102816351125675),(1617,9187577560622870315190),(1618,120410282213530),(1619,102816351125659),(1620,129207314784410),(1621,16912490609),(1622,13577366650333306880080),(1623,1135041812513841332),(1625,76473487157030168680571050),(1626,9335169527061367193780),(1627,134155586650226),(1630,2596457949340327102683570799861789),(1631,995415378779332754),(1632,128754529720290032476517113862),(1633,1053963822531436699),(1634,100949253964441708053258310),(1636,126451555590243),(1637,8929205985121787617370),(1638,1562812850090164274),(1639,1974499),(1640,9298140916629864972444),(1641,1139547611231781052),(1642,8486321992267675230262),(1643,9335151511563211866284),(1644,102816552321087),(1645,102815881298080),(1646,10738147409),(1647,1135028616763613340),(1648,1135026966354985116),(1649,128651249983597),(1650,14765260889),(1651,10738180185),(1652,7969961829223346929810),(1653,1892458),(1654,868454),(1655,1080992019110371495),(1656,1121530463741853863),(1657,76171514204273412018700455),(1659,111225898316026438285582384),(1660,945869184734249055),(1661,139104060244156),(1662,1974378),(1663,132495110955051),(1664,1974318),(1665,914332989407846546),(1666,1139547610761617589),(1667,119853948723275),(1668,136905372663977),(1670,132505916866772),(1671,104576031423286146071388186),(1672,38690238436155800974508092),(1673,118761350283350),(1675,139104395632815),(1676,284755831186615783449415794710),(1677,134155586912370),(1679,134704335896755),(1680,25390246351217788077613065),(1681,1121523862846480534),(1682,2535585960821596911723025896276018),(1683,1080981022584717456),(1684,8597218685024632193230),(1685,16979984557),(1686,134702456807590),(1687,118209782268039),(1688,16979976365),(1689,113643749955257346237980728),(1690,13688060632172052971580),(1692,136903627784393),(1694,52895116708539651506798618),(1695,6936818041062713122950),(1696,824257699600760999),(1697,1089973376687440038),(1698,1103511113872875695),(1699,14765719633),(1700,1094475326913126575),(1701,76473561182725833286451372),(1702,990911229463224480),(1703,118211460300960),(1704,121510733488343),(1705,12147990681),(1706,11342651537),(1707,9298276039463032750258),(1708,100617059221639),(1709,102265051635847),(1710,114852565094406981922816029),(1711,13208386729564038815782),(1713,16980025520),(1714,16712106188),(1715,134148002750567),(1717,13208337187767973437478),(1718,599232499111751435999570624679),(1719,9298194954321929101383),(1721,103371053301484930229534799),(1722,9187577558970112794791),(1723,8929151952371149840465),(1724,139100905963688),(1725,1094498966211616915),(1727,114852565094406981989916701),(1729,9298249016208954138736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573788,get4 s2573788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd941f78ccd0911 0x1f44079832d0fa6 0xc5c01185190a36 0x49c3ea800b08b6) (w 0x191c3eb833d05e2 0x8f41a880970fba 0x30341688115059a 0x18f42fb85d70c7e)) (q (w 0xbc602487cf091e 0x148419ec9d70c39 0x111c19c445b862e 0x61c15085070052) (w 0xfcc273852316be 0x116c18885710aca 0x18fc2fb82f10b16 0x25c166848f0c7a))) (q (q (w 0xba402487cf06a2 0x1f4a178c0490f9e 0x11dc077445b88ca 0x9745eb448f88ca) (w 0x11dc077829d1a46 0x1f3c28dc61708ca 0x16de17883510092 0x17ae12e82530c05)) (q (w 0x17ac0b880ab0535 0x29c30b842717ae 0xd4402487cf0b6e 0x17c67845b785e2) (w 0x161c4994627831a 0x1f544748d190fa2 0x13240b484970f16 0x1f7422a8647081a)))) (q (q (q (w 0x17c3ed87cb0fa6 0xc1c18682c508da 0x5cc29181a70fae 0x344053805f0142) (w 0x94c11e82a101d6 0xd4430986270536 0x2e0a050c0490f9e 0x2842c6821100be)) (q (w 0x184c1a880230c4e 0xa82050c5b706ba 0x2860508351091e 0x16dc05086130219) (w 0x5cc06a86028143 0x14c42eb8a430626 0x1f3c2c6861d0c32 0xbc43f083510092))) (q (q (w 0x2bc206ac0a10b06 0x16fc694875110fe 0x175c30189330846 0x18643eb87d10a12) (w 0x16342c785890c3a 0x2d0414d87dd047a 0x1f3c06a816f0306 0x28417883510092)) (q (w 0x1f5414684ce81ab 0x108c30e8619092e 0xc1c30182c518de 0x68c0d38b410536) (w 0x1243e7816f16be 0xd4430e861905e2 0x3dc3ec410d8142 0x16143e88c99146a))))) (q (q (q (q (w 0x10a42118531020a 0x17ac3c58313062a 0x2dec47f822d0426 0x1f6c086893702e6) (w 0x1f2c02f86190c3a 0x1243e780a101aa 0x28617887e106a2 0xb8c679818702e5)) (q (w 0x1243e7805f05ca 0x26c05040d586a2 0x2861a880490f9e 0x3de3f082eb1685) (w 0x1243e7809b06a1 0x12417387ce8137 0x15342a785a0821b 0x13943ba87d90e86))) (q (q (w 0x16d44b48b97113e 0x1f5c28587e10c8a 0x327a146c0a10fbe 0x13643e884f30e2e) (w 0x1f744f08d570b0e 0x142c3c5821d051a 0x61c18687d702d2 0x1f6c0b984a30342)) (q (w 0x17c17282e30fc2 0x1f7c32287cb14ee 0x1ecc0ba82d50142 0x4bc3ea8053021a) (w 0xa6c14e80270016 0x1f3c169809b06a2 0x128c69e428d8092 0x4343d9811505aa)))) (q (q (q (w 0x9c005812f0faa 0x1f3c169809b053a 0xd4414d828d0092 0xa6c146818301ee) (w 0x3de1a880490f9e 0xb140248b1d0f9d 0x43602487cf01ee 0x1243e7804f06a1)) (q (w 0x344a027c10d03e2 0x1352086c3190642 0x7f41de83cb093e 0xf9c22a810d125a) (w 0x1df443385c10c16 0x1db43b9891110be 0x1f6c28586470c8a 0x2b2c2e0410d80be))) (q (q (w 0x32641b283e70776 0x5a424f808f092e 0x128c452854f0faa 0x4345cb862b093a) (w 0x2843ef86470c8a 0x17c3ed87cb0fba 0x1f843eb85870fa2 0x1ecc05087dd12d2)) (q (w 0xf3c03c410d8b0a 0xc45282130f16 0x1f6c02487cf061a 0x87455b407980be) (w 0x1e40b4849f0f16 0x17c3ed85510f96 0x24cc3eb858b0fa2 0x18ac3b6877d0b7e)))))) (q (q (q (q (q (w 0x1ecc08687d90aa2 0xb9c3f089690fb6 0x1f740278a7700be 0x3dc11e825d058a) (w 0xd4402487cf0c8a 0x227a027c2d50142 0x61c3eb80798a16 0xb9417187db02e6)) (q (w 0xd4402487cf00be 0x3de2ec817505aa 0x1f3a03cc5d900f1 0x13c1a88049126a) (w 0x1f7c2858042821b 0x13c16641fd8142 0xd22146c0490f9e 0xbc62a88b050832))) (q (q (w 0x10661a581e91969 0xbc43f085b797ee 0x1d0c3ad876d10de 0x16fc09287510efa) (w 0x2843ef87d91266 0xd4402780970fba 0x8f408680490f9e 0x7f402f87db051a)) (q (w 0xc6424f83bc824b 0x161c22587d11932 0xc243a587d30c8e 0x1f3c04a88f70f96) (w 0x2843ef83510092 0xc1c22a87db009e 0x219c2e0886f07ce 0x1cf43a089110efa)))) (q (q (q (w 0x25c3ee80a10fbe 0x1243e78351009e 0x1f6c146823d021a 0x1e2a086c12500be) (w 0x13c18342f1843a 0x161c1e787d08c4f 0x84c04a85a50f16 0x1914092810d0c4e)) (q (w 0xa3402487cf06a2 0x4360fe805f0fb6 0x182c109849f10d5 0x116418383090fa2) (w 0x141c3d085090b16 0x3ac01480e30fa6 0x1f7c322818d0542 0x4343eb804f0142))) (q (q (w 0xdb4145412586a2 0x2c143b68703090a 0x189c20c87e10946 0x49c09787b30faa) (w 0x94c08a81250016 0x1f7c32382cd05a2 0x1f5c3ee809b0142 0x25c27387d9021a)) (q (w 0x1243e78351009e 0x17c3ed85850b26 0x21f204dc10d0fae 0xeec02d8391068e) (w 0x244404e809f077a 0x16843a4873d0cee 0x1f4464c8d67093e 0x6542c285870fae))))) (q (q (q (q (w 0x153c0a683f30f66 0x1f2c3c58b5102a6 0x1064184863b0c7a 0x2fdc10988f7012a) (w 0x17742eb86470c8a 0x94c16887df0bb6 0x1f7404d8969059a 0xd4402780a1012e)) (q (w 0x10c2c980490f9e 0xa7401389848087 0x1f3c02882c90536 0x13e02183510092) (w 0x1f7406a80f70fbd 0x146c479405b8fc2 0x72c3ec805b13c2 0x29dc14e80270016))) (q (q (w 0x83417181730346 0x1243e782cf03c6 0xd4414d8043009e 0x1f7c6b384c080b7) (w 0x28a43e880d50bfe 0x1e843e9854b0b0e 0x37c07480bb03a2 0x61c3eb805b0012)) (q (w 0x17c17187db02e6 0x83406881e314ee 0xa6c14e82cf02ea 0x10c1a880490f9e) (w 0x2545ef404f809e 0x83402f830703c2 0x1164474405b8586 0x293407587a10fa6)))) (q (q (q (w 0x161c00587d70fa2 0xa8406881cb0b0a 0x78411d87db00b6 0x94c47b87cb00be) (w 0xc1c04a878b04b6 0x1f3c02780430586 0x26ea04dc3510092 0x1f4464c8319093e)) (q (w 0x4643eb858b0a0e 0x6b432387e112d2 0x1f6c184805b0fba 0x8ec0d387cb0426) (w 0x17c0f0825311ee 0x10c1618307012a 0x1f7c04d84e70fb2 0x1f3c1a8804f04ba))) (q (q (w 0x1f7c04d834b0092 0x17c1a8825304ba 0x13c161830703c2 0x26e02180490f9e) (w 0x424002846501dd 0x1f5c47487d08143 0x3ac2c285870fa6 0x1154050800b03a2)) (q (w 0x1e2c0d3809b0c3a 0x23dc04a823b0f96 0xc1c18487db03c2 0x96c161825300be) (w 0x13c02d82a101a2 0xd4402487cf0086 0x2c12d82ce8087 0x16e074829c809f))))))) (q (q (q (q (q (q (w 0xa04dc18b0535 0x22a45cb40a182c6 0x192c3bf8b9681ab 0x120c55c862c81bf) (w 0x223c439870b0eda 0x24cc28584f281ef 0x4665ec861c821b 0xc843e841258a4e)) (q (w 0x13440d280b0824f 0x182a0d2c167061a 0x192c2ad8bf108ae 0x142c61c862a83fb) (w 0xa2e2a8864d0bb2 0x21d2146c1670619 0xd1e156845901b2 0x16fa22bc2490521))) (q (q (w 0xbac16744c19a6a 0xf9c62f82c08a37 0x12424c8493022a 0x20540bd87f08bff) (w 0xc1c11786ce8c4f 0x6dc4bc88928cab 0xbe436746598092 0x17b430b46558caa)) (q (w 0x19be26d882e8cbf 0x19c602483030fdd 0x18ea340c2e90599 0x2774530468585d2) (w 0x1b760bd89e88d37 0x1be63f781b70fed 0x1eca381c04918d1 0x130c3e84711823e)))) (q (q (q (w 0x1c8e17a83088e2f 0x1c9610088b30775 0x1a2a398c8cb03fd 0x77c24b474b98ce) (w 0x21623a9c401144a 0x21623b2c35306ba 0x34a23bbc34f06ae 0x13ec05c800b06fe)) (q (w 0x224404888590ba2 0x1d9418b8ba30852 0x125c51287530e56 0x193432444fb8802) (w 0x12452c477f8092 0x20d60bd87ca8f13 0xa82435c2591621 0x91c14a48758156))) (q (q (w 0x22961f78c62913f 0x224c3fb817b1075 0x154456a48b38406 0x2e641138b749197) (w 0x70404b48e9860e 0x16245a548fb85ca 0x1742486c54d1436 0x2e4226491184ba)) (q (w 0x27442a581d0926b 0x2596116830a92b3 0x25be32683cf0eb1 0x102a4b9cbbb0909) (w 0x5ec279497595ea 0x29ec2ea49798a16 0x266429f49bb84be 0x272628f8616938b))))) (q (q (q (q (w 0x1a2a4eec4770c31 0x1c3c27949e19796 0x23541be88b693d3 0x283e1ec84d49407) (w 0x135426884b707b9 0x102a50dcab31482 0x1212519c5d511ba 0x22fa52bc62f0a72)) (q (w 0x2e1245fc3e70bae 0x84252cc3150956 0xf4c5204a7782ea 0x2a5e1d18a4094f7) (w 0x22da55bc137099d 0x11b42684ab9895a 0x1244ce4acb965e 0x134c23783dc933b))) (q (q (w 0x17b431e4af189a2 0x2cce334899c95e7 0x275a5a1c5510b41 0x283c6448b4b8956) (w 0x12bc6444a0f82d2 0x6dc4d54b5182c2 0x275c45849ab8092 0x2d664eb84d496af)) (q (w 0x2dd625b84bb026e 0x275a5c2c21d1381 0x2e8e26984d50976 0x1376336868d09b9) (w 0x98a270c4e11505 0x5a43ab4a838182 0x2eae22a84ce8eaf 0x134c2688a97046d)))) (q (q (q (w 0x23242684a97895a 0x161427385069763 0x2ef62b289d69777 0x29c25e5c1b70571) (w 0x9fc6794bd984aa 0x136c2e14bdf99e2 0x197c1ae8b8297e3 0xd7430c4b838d22)) (q (w 0x2d3e5a785f90a62 0x1582588c2551621 0x26842a147398e72 0x133a600c4db1496) (w 0x97c5b64c139482 0x267e1b6899e96db 0x2ada61cc1831a85 0x275c2684c5f970e))) (q (q (w 0x319e1f088c898c7 0xaf2634c16515e1 0x1b0e0db88930d86 0x32c628f822b14e1) (w 0x32e60b98b9b12c9 0x1f163e285d90f91 0x94265dc0a70015 0x1b2a128c69d0d5e)) (q (w 0x14ac30e4cc78642 0xd8401b4ccd862e 0x2dec0f08a06806f 0x33d621485ea86c3) (w 0x1e82685cc6f0c31 0x17b45584d1381b2 0x34663bd85a49a2b 0x2382481c9030015)))))) (q (q (q (q (q (w 0xc8409f48e182f6 0xf061e082cc9a3b 0x152602a85490de9 0x1f6237ac3f30781) (w 0x34763ee87d71a3a 0x2fee0bd8bfb1939 0x1f7269ac23d0f11 0x47c3dc4d378d22)) (q (w 0x61c6a14d3b9026 0x35861f98a709a7b 0x35a600280070265 0x35c60b983f30a35) (w 0x4e26bec27f02e5 0x212209cc005000e 0x17ac30c497f92fe 0x361612487889b03))) (q (q (w 0x35aa6c3c17b0fad 0x9641674d8982f6 0x205c2a888189b17 0x33365c38ccc9b1b) (w 0xf226c7c0bf059d 0x17c430b4d9180d2 0xfa61f486d29b27 0x19142e189490581)) (q (w 0x36560bd8d5e8da7 0x1da617487690695 0x16fa6cbc2f9020d 0xc2a6ccc24912d2) (w 0x36766bc8d9b8ee2 0x22526cfc5231735 0xbd466b4da19932 0xbc43ed4da382e2)))) (q (q (q (w 0x36962e2844e85e3 0x238c6d3c2f10405 0x36ae14185ce9b53 0x5ca6d6c8950fb1) (w 0x5c411d4daf8e46 0x58c5a24db182de 0x1f8444687da9b67 0x6dc6284db58f9e)) (q (w 0x3186630880a98a3 0x28fa5d9cd531765 0x8bc1834d5396e6 0x36e6190883c9b6f) (w 0x36ee119815d0619 0x6840d38b410231 0x24846a14dbd82de 0x37060ae89649b7f))) (q (q (w 0x1f6a4c1c9830fb1 0xd740824dc38afe 0x28a42a5873a820b 0x2457a80b7174e) (w 0x974053829d01de 0x365e0b88d969b8b 0x3ba6e3c09514e1 0xa742ea8185080e)) (q (w 0x2fe45494dc98536 0x185c23485309b97 0x7a418344698c32 0x37360e2854d03da) (w 0xc226e0c2f71b81 0x37040ae8adf95be 0x5bc4c9829a9b83 0x373e28284e29327))))) (q (q (q (q (w 0x11a26e8c25d0539 0x1252234c5850afa 0x348c08c4dd386ca 0x20440db884a9a47) (w 0xa840158c589bab 0x5bc69e4dd795ea 0x35866358d609a7b 0x216a1f5c25307d5)) (q (w 0x464298831306ba 0x49242dca7104a6 0xccc2284dd982de 0x36de17c8db68667) (w 0x376e0a6848d1ad1 0x18f24abc87312ad 0x335a6eec2f504fe 0x2abc2e64bcf979e))) (q (q (w 0x2e2a6efc5ed0d22 0x17b46784b8b85f2 0x378e28589569bc3 0xa6c53881a1060d) (w 0x15c42118a349bcb 0x379e31e863f0c02 0x29c4234827f04d1 0x159c4d78b8a88d3)) (q (w 0xbe42bb49af85f2 0x8dc6f4c63d073e 0x37ae22388ef0792 0x152c5148af51975) (w 0x97416780510b22 0x2a2a5c2e9012e 0x32ee55e830b1bb6 0xfca6e3c2331b8d)))) (q (q (q (w 0x2fdc14e82a10342 0xc246dd8b729bb7 0x37b620087dc9b77 0x36826f7cb1514e1) (w 0x37226d0c1f105e2 0x1c4411e87d51886 0xb5417d89e11356 0x1f6411a81b7060e)) (q (w 0x36dc2be8ccf1bde 0x37263e7804303e2 0x35825d0c2d51741 0x2fc65d4df19bb2) (w 0x28a416781e103ca 0xba412e88fb012e 0xa42238a16817f 0x32ee0f4823a942f))) (q (q (w 0x18726f9c1b70e95 0xa0c1834df58a3e 0x1dec64f4df79b62 0x33cc6a14df9843a) (w 0x64601581909bf7 0xbf268cc50b1a31 0xc34504823317b2 0x35b46a14bd98612)) (q (w 0x7c46f74d6d94e2 0x21146c18c949bfb 0x17646454dff909a 0x20f4421883f1076) (w 0x9742c280fc9077 0x293a07ecb41030e 0x14146ab4a4f8aa2 0x161412e8b4107d6)))))))) (q (q (q (q (q (q (q (w 0x25f60b6897c8a0b 0x185a645cc810d15 0x2e12700c1191bee 0x267c3dc4b858e86) (w 0x246a701c7bd0f82 0x1cc40e491b85ee 0xe746614e058f36 0xaee02482ba9987)) (q (w 0xb0215ec0490579 0x12415c42c18092 0x1b7e02486de8573 0x3272449c0491125) (w 0x130c6624c9d898a 0x365e32a8d96998b 0x21ca4d7c171135d 0x2e41cc4e078092))) (q (q (w 0x32c62938cb08733 0x1b0a67bc64f19ed 0x19546ec46c38092 0x249625a89249bb3) (w 0x2b72083c171020d 0x1244464add883e 0xa6605e8298911b 0x286a4b9c04912e5)) (q (w 0xc0c470415782ae 0x286e0248a5a91c3 0x1b72459c0491165 0x1244f046dd8606) (w 0xdae1b582d093c3 0xa2a52dc04915a5 0x131468e428b89b6 0x2b4e0218db4898b)))) (q (q (q (w 0x47268ec0431b51 0x12422b411d82aa 0x130e2618d0e88af 0x24925e5c0491795) (w 0x19343ac49258be6 0x24362b2890c8eb3 0x2fea262c0430989 0x37fc41e4bfb8606)) (q (w 0xc5459e4d0f909e 0x2cf61d2840d0842 0xfac65a81e90ed1 0x36c41834db585d2) (w 0x742704c2f51bff 0x47c3e04e0b83c2 0x2a12706c9ab0f12 0x16942f385e50562))) (q (q (w 0x2a1630586110b42 0x3c430584eb0b79 0x1dcc37b877d10ce 0x16ca37bc3ef0eda) (w 0x13c410983cb0a12 0x1cc1908893193a 0x1b9e3738c9c9c1f 0x12945ee4e118b4a)) (q (w 0x2c14157862b094e 0x1e843f087b30aa2 0x67c3ed85150fb2 0x1db44b488770c16) (w 0x2f7602188730eb6 0x1f6c44185850fad 0x1f745ee804312d2 0x11643d04bdd8fbe))))) (q (q (q (q (w 0x2f7470ac7d31c27 0x5d42624bdd8fbe 0x8f42c0829b0fa2 0x1d3c3eb89330b7e) (w 0x15f42bf80430f02 0x13163ee8bdd12d2 0x1f4a65eccbd0f51 0x5840b384c5898a)) (q (w 0x33dc60d87d09c2f 0x1f6c178855112de 0x1f5a60dc78b0086 0x38662c08127824e) (w 0x49a60dcc1b0afe 0x306c3ec85850b0e 0xae411e829c9837 0x37443e781b705b6))) (q (q (w 0x2a1270dc7e10fb2 0x1f5c3ed82f10a16 0x34470d85850afa 0x1cf43ad8c1b087e) (w 0x1a2c43986ff0cd2 0x1e2c3f08043111e 0x1ecc3ef87a108b2 0x5a40b08e170fa6)) (q (w 0x36d45fb4c1b82ce 0x286c2dd85429b6b 0xd946da87cf036e 0x12b424b8493022a) (w 0x2ed421d87d507ce 0x266444786ff03e2 0x10c3ee87d90c92 0x175c50f87d49b6b)))) (q (q (q (w 0x8f42e185bf07de 0xba429f81ad0d02 0x1f4424f85a29c37 0x15fc2c582f10fb6) (w 0x153c70d89330fae 0x7c417483eb196a 0x38763ec87dd02d2 0xbc42c08e0f0fa1)) (q (w 0xc7c1074e0f8f16 0xdc41f780f116b6 0x1cc035865d0dc6 0x153c1c78e0f0402) (w 0x1e2c4998c0115aa 0x1bbc3e987a108b2 0x1a2c471888f0dfe 0x1f74324899910fe))) (q (q (w 0x1ae3ec81b70086 0x83e2bf858b1b41 0x38743e7806b0fae 0x238c439873d02d2) (w 0x1d3c32489990d16 0x34c02187d90f02 0x1f7c22c8db501ae 0x1f4c0b387a11836)) (q (w 0x32d42a78cf680d7 0x7c470482f10fb6 0x15f43bd82e90fbe 0x5a402185850fae) (w 0x142c64f891281af 0x5cc39e8d3d0fae 0x382417887db10e6 0x1ac4d780d70afa)))))) (q (q (q (q (q (w 0x1e2c60d804303e2 0x742035c7df02d2 0x25c167805111fe 0x35e0f882e904ba) (w 0x2a7431c84ad1561 0x33dc441854f0bae 0x372402182f10fb6 0x1cf422c84e30fae)) (q (w 0x1e8403580d710e6 0x1f4c3ef816902ce 0x238c10780431836 0x10c3ec80d70d16) (w 0x1ae60d806b02d2 0x127c06bc6e7193d 0x1f6c3e88c990a16 0x15f42c387d705e2))) (q (q (w 0x5a43c5806b0b0a 0x2fda035c7d30fbe 0x32d458e81e50ed2 0xf0c51a420f85d2) (w 0x269c53984cf0926 0x12b40968a1f11de 0xfac10782e9196a 0x133c5c68d26841f)) (q (w 0x12b450f88ef0c02 0x2fc6e782a2863f 0x2af42568133016e 0xb3c02881d103ca) (w 0x796174825d012e 0x125c249825f1a05 0x7e427946e38baa 0x30820fcc4db0a7e)))) (q (q (q (w 0x327c2d087d10aa2 0x1b9e3f0878b05e2 0x1f6a3b4c49d1a8d 0x10c32487430dce) (w 0x7c46f88e010a12 0x383a3bdc06b02d2 0x6dc56a8c810a9e 0x37ea4d7c7d91266)) (q (w 0x15f454ecd651bee 0x296c3ea89af165a 0x1c2c334876d05b6 0x234c376887f1332) (w 0x1f743e787d70f66 0x223c34588730fc2 0x5840f8877b0c92 0x1dee021806b02d2))) (q (q (w 0xbc43ed85091685 0x15fc3f081f11c02 0x161432487430fb2 0x1dec03581690086) (w 0x153c18e477b8fa6 0x1d3c1f78e1b0faa 0x19243c08b5b1332 0x1f644998bcf0bae)) (q (w 0x22b24d7c2e90fba 0x161c3e88c99093e 0x1f6c0218bf7135e 0x161c64c48ad82d2) (w 0x6dc46987d90406 0x1f3c0ba874b0c92 0x1f5c17888ad1a86 0x5a470480430fa6))))) (q (q (q (q (w 0x1dec035865503e2 0x30dc29c83ba915b 0x1a2c39e85a30dda 0x1f44439849f0c92) (w 0x326402187db0fb2 0x5a45fb858b0426 0x1ac45685850caa 0x37cc3e745398ef6)) (q (w 0x5d417889af8fb2 0x22b42c285391a86 0x1ac32a8e090086 0x14e60f8877b02d2) (w 0x8f4178897d14e1 0xb6c15c8c8114fa 0x1ecc3ec87cf036e 0x138c34586690fc2))) (q (q (w 0x32723bdc04303e2 0x1f443bf849f0dda 0x1f843eb87cf0fb6 0x15f42c38c990fa6) (w 0x37140b481610ef6 0x7c4035891f0a72 0x32042bf82f08ef7 0x1f643e781b705b6)) (q (w 0x161434587e10f66 0x10c0b481610ef6 0x1ac48f85391b8a 0x6dc645477b83e2) (w 0x22b63ec87cf05e2 0xb545de897d8086 0x17b4264863915e6 0x37143bd86550d22)))) (q (q (q (w 0x247c0b481f10a72 0x7e4439406b80d6 0x33dc39e885f127e 0x2b8c66d41f98aa2) (w 0x35744184539915e 0x1d740fc88f10f82 0x1dee2ec886f0a16 0x20cc25186f7172d)) (q (w 0x1bde2ec877b0f86 0xb2e08a823d0595 0x1dee26a8aa108f5 0x2c12550c9ff07ca) (w 0x339c516406d80da 0x23c2c3838295c7 0x1d7c0a088028707 0x1e7a3afc0df0092))) (q (q (w 0x176422c8141197a 0x2d0e25180de965b 0x2d0a552c0491549 0x20845b987bb0092) (w 0xb54416882b1006 0x201425187b69687 0xfbc5528be28f6f 0x215c41b8ac9101e)) (q (w 0x2b8c3af4aa58f8e 0x2b2603583088ebf 0x1f543ee813d01bd 0x2b241738bdc827b) (w 0x20ec18c850695c7 0x139c6c686f7077a 0x326410081ad011e 0x234c2ec862b14f6))))))) (q (q (q (q (q (q (w 0x1db422a86490dda 0x221c1e5804310e6 0x128c3dd46f788de 0x134c2a786f71042) (w 0x37c2ec849d0c56 0x10c3f088730eda 0x69c0d087dd0fbe 0xc341098ae1034a)) (q (w 0xc2416a82e703e2 0x2b8c050806b15c6 0xc3438f8ae08143 0x2845ee82f303e2) (w 0x1ee2179cac900d6 0x2a400a834506ce 0x3c425187890912 0x5638883ef176a))) (q (q (w 0x5441985150ab5 0x67c268847b0826 0x182c24e87b70c56 0x1d7c06f85d907b2) (w 0x1f84135877b165a 0x1db43ad82fd19c2 0x1c143c088db10e6 0x565b982d51496)) (q (w 0x5600a822d0619 0x2d0c00a8b731549 0xbcc52287dd0086 0x56050806b1592) (w 0x7c45708db10e3d 0x28403580f1861a 0x37c24e8af085e7 0x31a424e8be28def)))) (q (q (q (w 0xfbc37b88110f92 0x37c24e8c688def 0x2ecc16a86f71072 0x1bde0218a4b0e0a) (w 0x2d0c37b81571549 0x1ac18482f3148a 0x563ee80a1002a 0x28626988871655)) (q (w 0x69423a846f1386 0xb94171817302af 0x540358ae30612 0x3c603580f105e7) (w 0x9ac3e981fd0fb5 0x182c209819f02e6 0x1344505845508f6 0x1d7c06f862b093a))) (q (q (w 0x21cc3b6875b0bb2 0x1f840f382d50086 0x29141798309061a 0x1f743ef806b01e2) (w 0x79c0ab823a81e3 0x13520abc309061a 0x12ac1ee819f9482 0x7c40ab8c690952)) (q (w 0x5603580f1002a 0x1ac4578b730989 0x3c60358309002a 0x55e268846f165d) (w 0x1f843ee80df093a 0x54078830905aa 0x563ef804300d6 0x79c1718dbd02e5))))) (q (q (q (q (w 0x5bc0d3811881e3 0xbce6e082fc83fb 0x248453884ff0c2d 0x2b84179827b0506) (w 0xc2407881e703e2 0x54035830d03fa 0xa0c658861685e7 0x147c6b644c584f6)) (q (w 0x7f417984c50232 0x54184830d01e2 0x5ca00ac06b03e2 0x20ba179c30d0e3e) (w 0x1bde21f8bb50642 0xbca38fc3cb1939 0x1c8c18482e905f2 0x18f200ac06b002a))) (q (q (w 0x5ca179c4d111de 0x32723afc91d115e 0x381440e877b879e 0x20ac41cc79b1082) (w 0x2a961e7888c9057 0x25f2282c50516cd 0x141416a806b148a 0x2b8e0f880151592)) (q (w 0xa0c49086d914e1 0x2b240f3817304aa 0x2482578c1f1002a 0x1b6612a82830db2) (w 0x2bc2596cdfd02e6 0xf3c06b4ae395c6 0x200428580d780e6 0x203c405878f100e)))) (q (q (q (w 0x12745f24af19006 0x15a5a1c33f1416 0x21c005837b00c2 0x1860d28a4d1482) (w 0x1845508b431055 0x4543b68c81035a 0x1e24439868b0dda 0x16142c381f10efe)) (q (w 0x8f40358a45032a 0x186024801504be 0x22ac42180d7103d 0xb54030882d0f3a) (w 0xa6c0f3816f05fa 0x1ac5228af10342 0x141457185850b0e 0x84c0f880151592))) (q (q (w 0x10fc66e8c9c80c3 0x1e0432488db0dda 0x20f440c80730642 0x12403088270f2e) (w 0x68415080d115e2 0x1414109806b148a 0x2b8c2c2858703e2 0x2b8c2c28def002a)) (q (w 0x2b2400a81f103ce 0xaf416c80ac80c3 0x2b62a889ab036e 0x6a06bc11f1849) (w 0xc3200dc4d5136a 0x52030c06b00c2 0x1ac18681e7165a 0x18403588af1592)))))) (q (q (q (q (q (w 0x209422c87ac80c3 0x12b44f98ab0832b 0x27fc5fc83171416 0x138c2c888c7118a) (w 0x30c418442d983e2 0x20c2282c06100d6 0x23623d6c9ab1c1a 0x16c46938aa30b92)) (q (w 0x12b426984d11416 0xb642c585050f5a 0xa6c11e82fb148a 0xb5400a830d0342) (w 0xb6603580610612 0xb64282cd791591 0xb66030806b0e46 0x1eb63df811f105d))) (q (q (w 0x11540fd871f09a9 0x1eb4190843f09ee 0x1bb46408a131a76 0x1a2c3c488db0ec2) (w 0x136402487810c92 0x282c25689f31562 0x2bc416a8aa10626 0x34ec59b87ac8e3f)) (q (w 0x1e043c488db1426 0x172c48647ad8092 0x126426984b107ca 0x11d43d684ad15ca) (w 0x1c7c0d28a4d08aa 0xa8411e825f01a2 0x84c0d08af10536 0xc2418682d505f6)))) (q (q (q (w 0x152c035816d148a 0x5416c85850b0e 0x134a00ac1f100c2 0x5428242d9895a) (w 0x1d7c03580610e46 0x5603580610e46 0x1302030c2270f95 0x154426d81751782)) (q (w 0x1f2a035c0790bb2 0x21a443740798b1a 0x1243e744b199ee 0x172e12d800a8a0b) (w 0x1eaa38fc4db12d9 0x1f723afc82308b2 0x20ea3d6c7e10bb2 0x3402415c84305b6))) (q (q (w 0xb6c3cf4869802a 0x200a0a0c14108b2 0x5060a087bb05b6 0x18bc31584a30f89) (w 0x1f2a3ddc62b1996 0x2c1c08947c5802a 0x19ec3e5496d89aa 0x385c1868e17002a)) (q (w 0x1f2c115830c8cf7 0x355c1a68b40936b 0x9743e589d113ff 0x293647b87ca9427) (w 0x5433d87cb1a92 0x1c6c3b489b89543 0x50622a81410ed3 0x1a72564caa1060d))))) (q (q (q (q (w 0x87c0b5839307a2 0x1e2c4dc871b150a 0x1d6c39e82b10fb2 0x17943d088730eda) (w 0x378c44182750a16 0x2a140a08194950b 0x1f6c3f087df0a16 0x1db40b081690fae)) (q (w 0x1f2c2c4804310e6 0xb5433d80151426 0x1f2c2c681671592 0xafc2cf4141802a) (w 0x23c43a182d51372 0x84c3ae87630616 0x142c2a888a10c22 0x504550830c832b))) (q (q (w 0xafe2c7881c8283 0xc3233dc2130619 0xbdc4754a138452 0x160c4c98a7091d7) (w 0x502542c57d04ba 0x1cf4373414190d2 0x1f840fc87d890d3 0x1f6c3eb850b0fba)) (q (w 0x2aac14d41f98fbe 0x1cf411e885f1543 0x84c0fc87ca9557 0x11413981d89593) (w 0x14fc315860d0332 0x23c443384f30a7a 0x1cfc3a0885f127e 0x136c2ec85a10e7a)))) (q (q (q (w 0x1fa43f2850b0aa2 0x1f9c3f587ed0fc6 0x9ce0b482f08333 0x142c43441f983f2) (w 0x1f6c3eb87df10e6 0x2b8e0b488698086 0x21a6571800310d1 0x1f7c3eb850b0dcd)) (q (w 0x3ec3054ae38fb6 0x19dc433809f0c1a 0xf3c64f87490e82 0x21a643487ca81f7) (w 0x97427183eb1aad 0xa841298d4095cb 0x1eea578cb99053a 0x1eee2a889b918f2))) (q (q (w 0x130207dc50b01f5 0x167c6bb85d909b6 0x1f5a260c5510a16 0x5d4086c7db021a) (w 0x94c596c29b160f 0x2cde3c0876111ee 0x8f468784c10fb1 0x25ac39e829b0b1e)) (q (w 0x1db416a883b1496 0xb8c0b48d4110e6 0x2e6459b830d060e 0x10c43487e10fbe) (w 0x2b5e18c8ad68983 0x138c260825d13fd 0x1f2a260c8690b12 0x7e6564830d03f2))))))))) (q (q (q (q (q (q (q (q (w 0x21a66a181a11ad9 0x154434a8aab19ed 0x201c2ec84db0a16 0x2044406880b1012) (w 0x20ac3df46958092 0x338c67b482b900e 0x1db439e81611056 0x176c194482b90e6)) (q (w 0x343c41587e093ff 0x84c11e8a4b12d6 0x1e043b08b2d0982 0x20ae26082130d2a) (w 0x20ac1848b071241 0x23dc34a87810ec2 0x1a5626081f90426 0x1e6c024896f057d))) (q (q (w 0x215c427880f1092 0x7e410982290d2a 0x1ac40341f98982 0x124406880b1012) (w 0x30457e84f480d7 0x350c1348175052e 0x142c596822984f6 0xb5403587810ec2)) (q (w 0x105c0ba89e8857f 0x8f41218b5b0536 0x18ac2ab855909b6 0x2114687880b01be) (w 0x20ec15f884d1b06 0x1e043b6896b0ec2 0xb5403588731496 0x1d841148aa080d7)))) (q (q (q (w 0x204426d80490f02 0x214442588431156 0x143443e42bf90aa 0x36fc0ba84f30a1e) (w 0x17842ef838d0366 0x2664315862f0a7e 0x154426d876d10fe 0x203c4248e070efe)) (q (w 0x1ac429884f1082 0x130418382d5057e 0x21f2035c1f90282 0x18ac1c6841d0bc2) (w 0x1eda0d9c2db17de 0x18ac31785d70d06 0x7e40ae8c6083f3 0xc3418382d5015a))) (q (q (w 0x33dc44c8213042e 0x1e72056c5b50aa2 0x2b43ec415d82d2 0x19a427182870fc2) (w 0x21cc3b6873d0d16 0x1a741e88222815b 0x66c33c816b0d56 0x7543b484551bc6)) (q (w 0x142c38d839305fa 0x18ac2f389b9083a 0x66e0b0855105aa 0xa742e98aaf0ed1) (w 0x175c341819b04aa 0xc3418382d50c56 0x5042a88cf70426 0x2b43f087d90a16))))) (q (q (q (q (w 0x10c439873d0eda 0x1ac26084e30282 0x6dc640406b8fae 0x1ae03587da815b) (w 0x66e2f284a50c51 0x1f7a0eac4c10f9d 0x36c4434406b80d6 0x5bc0b682fc83f3)) (q (w 0x7e4183822914e2 0x21fc2858589042f 0x5040b487d70efe 0x7560ea84c100d6) (w 0x29c2111c3e509a9 0x68417e827b0b12 0xc241868dbf03ce 0x1f6a15fc4c100d6))) (q (q (w 0xbf20eac2bf03aa 0xc245ec8a0911ca 0x5a457142bf8b12 0x1f6c3bf8743071b) (w 0x16243e582bf0f9e 0x1f8403584c103aa 0x75624e80de80d7 0x118c670877709a9)) (q (w 0x2a344e98a66857f 0x5bc61c43938802 0x13542bc84d2883b 0x1dfc3a185a50796) (w 0x1f5c18682130a16 0x1ac0b087db0f9e 0x1f7c3f084c10282 0x1e2c4b787d080d7)))) (q (q (q (w 0x10c0b487d905e2 0x1f2c03585850b16 0x1ac2c687db0fc2 0x13066d4868a894b) (w 0x2a2abc21d1549 0x3ac074817311f6 0x16346e8899307d6 0x124a2efc58504ba)) (q (w 0xf3c56946958802 0x1f64178878b0fa2 0x128c06b46ab9932 0x1f3c3ec87b30faa) (w 0x111c4fe822281af 0x69c5b28507065e 0xc340f38ae1030e 0x162c0b982330612))) (q (q (w 0x1ac2c282e309ce 0xc2418681e70282 0x26bc3e54223894a 0x4f609e87e08ed3) (w 0x36fc0ba85850ed1 0xc341098223019e 0x88e252806b0612 0x1f3c3d982db0279)) (q (w 0x35c3ed47698fc2 0xbf2406c7e10f6f 0xc2418681e70db2 0x1ac0a082230bbe) (w 0x88e035858d094a 0x1b6617381610611 0x1aac3ed482b8446 0x1f2c2c2858b0d57)))))) (q (q (q (q (q (w 0x1c9e39383169077 0x12946dd883b00d5 0x1ac2c682231056 0x1274097849680d7) (w 0x2c16a80df027a 0x29c402d80eb0ce6 0xf9c3ee805f053a 0x24cc2df85bd047a)) (q (w 0x25ac3eb87dd12d2 0x50402f857d1496 0x14e40b087e100d6 0xf9c6e9413d80d6) (w 0x2d6c2a18223822a 0x19a426d81b70d66 0x12452589a10d16 0x1f643b482db03aa))) (q (q (w 0x17643e787d70f66 0x58402f87dd0f96 0x4f4035857d0fc2 0xb6c0ea8b3a894b) (w 0x1f3c3d987dd0fc2 0x129409e806b00be 0x22bc626413d8282 0x1f7c252813d00d6)) (q (w 0x35fa09ec06b0afe 0x1c444f041d58946 0x1f643ea82db036e 0x12963e787b30fc2) (w 0x1da62008b190dc5 0x5042be84e3094a 0x4f40358a850f96 0x4f20a0c161027b)))) (q (q (q (w 0x1ac0a088af189a 0x1ac2c1806b0afe 0xba41f585b680d7 0x1f446b38df8827b) (w 0x10c3ed87d70f16 0x299c18986010f96 0x1a0458e81bb13a6 0x382465a85470aca)) (q (w 0x4f42c382e91b8e 0x1ac5fb806b0f8a 0x138c05f81d08283 0x152c16780510b0e) (w 0xba40a0825d012e 0x19cc6b040bf80d6 0x2fe03580bf05d2 0xba420c8209126d))) (q (q (w 0x1ac05f858917ee 0x25c106829a8283 0x2fc2c1814104ba 0x7e205fc06b05d2) (w 0x1c8c434414182d2 0x50605f806b0282 0x7e622583c5099d 0x23bc3008423096a)) (q (w 0x13245ca88c8841b 0x16441068a1f0c7a 0x16de0a08306894b 0x16dc16a816912f9) (w 0x50418680bf0f96 0x5a464c84c08283 0x161c0678dbf02ea 0x16dc05f87cb0282))))) (q (q (q (q (w 0x504434830c8283 0x2fc03585b705ea 0x153c1958cfa8283 0x1d0c22a8cf70896) (w 0x1f6c3ef87d71106 0x2f3c2eb85910c92 0x5406783070426 0x130605f87cb00d6)) (q (w 0x29c22dbc4ad0dc5 0x172426046019582 0x5041838bcf0c02 0x10042db44c180d6) (w 0xa8402b8a208b6f 0x151c2a281a100ce 0x18ec11d81350972 0xc1c5c58a1f0c7a))) (q (q (w 0x1e2c07d87d080af 0x1f6c3ef87d70f42 0x15c2eb8c9900cf 0x5840b38169010e) (w 0xc1c109860104be 0x13042c3815300d6 0x50405f87cb002a 0x3264178806680af)) (q (w 0x5a445687ca80cf 0x142c6fc40fb819e 0x1f6c3ef878b0fa2 0x5a4260c5870fae) (w 0x15c16a80cf01f6 0x134a02bc0bf0f96 0x231409b84631192 0x542718591161e)))) (q (q (q (w 0x1ac02b81410f96 0x28244c784c081f7 0x1c8c07d830d019e 0x2fc3e5806b00ae) (w 0x1ecc0aa878a80af 0x2fc28240fb8f42 0xf461e8887c8283 0x130637f89150875)) (q (w 0x13040688b070541 0x176c2aa83d08983 0x130441488250f22 0xe5413a87db0562) (w 0x1ec40a187a884eb 0x9d43d3879f0f46 0x287c2a78641093a 0x84c1828cf70b4a))) (q (q (w 0x1f5c28581690e16 0x175c0b381610fb6 0x1d84433886f1bc6 0x10745cd83070f02) (w 0x1f5c32487430fb6 0x59c3ef8e15111e 0x2fc0a0805700d6 0x18f20a0c0570b12)) (q (w 0x153c258414398ee 0xac670a87de84eb 0x220c19085d71669 0x1bfc3ef87d70fa2) (w 0x1f6c3e98043111e 0x5042c4858f09c6 0x384c3ef414180ae 0x59c158814087a3))))))) (q (q (q (q (q (q (w 0x130649181728283 0x1c8c02b850591da 0x13020a0c06b0282 0x13c2260c8ed0e46) (w 0x2c22371c50b1266 0x1b8c32083190992 0x352c1098cf70a9e 0x5cc17a8d63143e)) (q (w 0x1d843a185d71a62 0x1243c086491106 0x1ac2c4841d0f9e 0x2fc02b81410fae) (w 0x1c443ea441d8fbe 0x8f416a87890dc7 0x175c69885cf19ae 0x1f7c3e780491106))) (q (q (w 0x2fc20e85b70fae 0x15c0a0858909c6 0x1f3a20ec16100d6 0x227453c4791817e) (w 0x24cc3e8871106da 0x266a3d3c7d90faa 0xf2c693859f0a9e 0x163c3d384ad099e)) (q (w 0x192438587610e86 0x1e44024888f0f02 0x11540b481610a16 0x15c0a08589083a) (w 0x1e463eb87df00d6 0x1c441b683cf14a9 0x1f643c587d50fa2 0x12444786ef0e16)))) (q (q (q (w 0x16242c784550f9e 0x5a420e87910b6e 0x162427180bf02c2 0x130403580570282) (w 0x15e3ed806b00ae 0x50645787231b39 0xb5c15780c50d11 0xe3c39c85dd0486)) (q (w 0x8640db8ad50a86 0x1e843c58933042a 0x36b43d987dd0fb2 0x164c31085811932) (w 0x5a40b381610f96 0x1f5c3ef89a10afa 0x1a2c52588e30f9e 0x59c6e4421580be))) (q (q (w 0x1f2c02b806b042a 0x15c0358141017e 0x4f202bc0570b06 0x1ac02b858503ca) (w 0x1a946d040bf82c2 0x5063ec87cb019e 0x5a402b85850b16 0x14c55f40bf817e)) (q (w 0x16dc24b84930a06 0xbca10ac401095a 0x259210cc4bd05f6 0x5cc0a082af85f2) (w 0x2e943918d3d0b16 0x1ac02b8585017e 0xb5e5228cb88283 0x1f541e7836d0e49))))) (q (q (q (q (w 0x1f6c3e8878b05e2 0x1f640db82f39932 0x5406787cf042a 0x161405f8ba50f96) (w 0x1ac0a080570b16 0xc2c2d8863e802b 0x50625e82fb09a6 0x1c8c0a082d70029)) (q (w 0x1ac02b8585017e 0x15c2bf80570b1a 0x9b40cb81d8802b 0x16fc279853f008a) (w 0x154426d89410c56 0x217c28581990fca 0x23c43ad877d127e 0x17643f1886f0eba))) (q (q (w 0x15e3f387eb0fd2 0x2fe07780b71a7d 0x65e14d82070599 0x241a02dc25f00b5) (w 0xdfc2c8419981d2 0x31cc2bd41d98702 0x4bc0ec81cb011e 0xbbc6b841d989ca)) (q (w 0x7046b8420785a2 0x13bc1df4207840e 0x226c19d4215840a 0x10761a7833a85af) (w 0x2422260c3211035 0xfbc5f8457b8f0a 0x10fc260883e8d13 0x28c43ec44c1976a)))) (q (q (q (w 0x2463a47858fa2 0x13e02782d100aa 0x31623c8caf518b1 0x2f46bd47a78b06) (w 0x1f6426187d08f63 0xfa61f883e88f8b 0x2d321f8c24318b5 0x162c46a47e388ca)) (q (w 0x356a3f1c7e30fcb 0x4dc4e547e796a2 0x175415188dd0922 0x1fae3f1858709c6) (w 0xf223f3c7e711a9 0x12440108029026e 0x97451487eb11ba 0x1f9c46a858709c6))) (q (q (w 0x2ae462f44918fc6 0x329c14d47eb91aa 0xfac42d8cf303fa 0x124452c89d70fd6) (w 0x23542c785870b02 0x33ea248c7e30fce 0x343418b8b6314e6 0x356c16282a28fcf)) (q (w 0xcc426887e70296 0x114424683f70056 0x3ac232844d0122 0x22dc248c7e30922) (w 0x103c2118a6a8fc7 0x1144015813913f6 0x1f8c0758465089a 0x275a015c0070922)))))) (q (q (q (q (q (w 0x10b424c413986e6 0x9bc1c88148885b 0x2f2c2a0824f06e2 0x19a449f86af0dc2) (w 0x1db432d86570d0e 0x26e408b811b0ef2 0xb6c61281b70aa2 0x54c3d987cf0fb6)) (q (w 0x12bc3f089d71362 0x10b424e84ad0956 0x342da8a1d026e 0x46e46a83af08fa) (w 0x133a0a4ca0f1539 0x522127c4990786 0x46c52c89d70fd6 0x161c27185810fb2))) (q (q (w 0x163c3e5802b050e 0x15444a5411b91aa 0x46a137c6431196 0x235208dc8d50b16) (w 0x14ac42d43718292 0x93c254861d062e 0x1cec52c89d70fd6 0x162c2c785870b02)) (q (w 0xac002811b11aa 0xc5c5b08ca48237 0x113422883f70662 0xac08d80eb08ca) (w 0x1f5208dc8b70057 0x114419a83918e2e 0xac08d80eb08ca 0x134c5fc81368057)))) (q (q (q (w 0x9bc3f0411b9362 0xb6c640874884df 0x6dc32187e115c6 0x219c0a1449185e2) (w 0x7fc0b986a305f2 0x50e3238175030a 0x18f431f85d704e9 0xbe40d58dee84eb)) (q (w 0xd7c0a18275060a 0x2344127831706ba 0x11642488ab91622 0x59c0b487a105e2) (w 0x16043ed802b0fbe 0x1f643e581b70fae 0x161c2c584e3143a 0x122c196414391aa))) (q (q (w 0x46c25689c31526 0x287409b81431362 0x138c0158d5b0f66 0x1f3c46a85870b16) (w 0x12bc0b0811a8287 0x9d40a187d284eb 0x23542c3858b09c6 0x125c20f840c8287)) (q (w 0x93e46a8ab9049e 0x93c3f082db0515 0x1f640038d5b0f66 0x1f743e788d50b0e) (w 0x864178826e849f 0x12bc0b08c050eae 0x1f7428584db049e 0x1f7c3e787db0fae))))) (q (q (q (q (w 0x23542c387d90056 0x50c46a87cb0b02 0x163c01188d50b16 0x5840a0414391aa) (w 0x12bc0b084d28283 0x10c4219874c8433 0x7cc3b1860b049f 0x83c3f089690aa2)) (q (w 0x1f6432187dd1266 0x162c3eb850b0f96 0x9be3ed87df11aa 0xac572827503c9) (w 0x23542c584e30b1e 0x8f46f241e58286 0xb540f98751192a 0xa2c2a8850b09b6))) (q (q (w 0xbfc4118829104e 0x794107826f0fc2 0x1f7c2c7858b0f96 0x50c2c087d90056) (w 0x25a4127414391aa 0x23542c3814283cb 0x23640a58d5a8287 0x18141d28b6f0c7e)) (q (w 0x117423189d31386 0x311434189d51452 0xac00284010122 0x2c92107c14301d6) (w 0x274c530845107ee 0x190c02b87ec84df 0xdcc01183c880af 0xcd422889d307a6)))) (q (q (q (w 0x325213ac14301d6 0xa2e3ee87d912d2 0x9d40758d590b21 0x25ac14542758286) (w 0x80c14e86a1047a 0x12641cf85b30426 0x28ac0b08c991ab6 0x2cbc1ed87d70c8e)) (q (w 0x9bc2558baf062a 0x14cc0ba82750b02 0x83c150802b030a 0x1f2c0a180eb09c6) (w 0x3ac63588748057 0x160c13a81430056 0x634150402b84ea 0xae0a180eb0056))) (q (q (w 0x6362008a8d04dd 0x5cc06682f702a1 0x54618a8161180a 0xa846eb818517d6) (w 0x9bc6548a8d1ab6 0x3ac015818d000e 0x15a4047420f8286 0x3ac14e80ab0592)) (q (w 0x6341bb8ca90542 0x9bc015814301d6 0x16240a180eb041e 0xae01585850056) (w 0xfe45924143916e 0x6364e98a6108a2 0x18fa107cd2f0285 0x2ea44068b111af2)))))))) (q (q (q (q (q (q (w 0x6144e58151073e 0xac2718007041e 0xcd45f583d313aa 0x3ac0c683110f96) (w 0x103c053858f0286 0xe44627800713aa 0x50e0a180eb0056 0x54618885651545)) (q (w 0xac0c6c5870721 0x16041c841438286 0x50e0a1802b041f 0xac13ac58b0721) (w 0x42408d402b8286 0x59c4d884751386 0x138c4dd802b01de 0xf2464784ce8237))) (q (q (w 0x12641fe804b026e 0xae20a1c37f1252 0x6dc16d8bef0d82 0x1f6c3e787b30aa2) (w 0x127425684af0fc2 0xa7411e800b0286 0x190c3e58dd11376 0x138c3ec858f0056)) (q (w 0x23542c388d50236 0xa2e69c83168237 0x12b425584a91526 0x12b430e8a9285ef) (w 0x289424b8a1d13a6 0x1da217fc40109f6 0x16dc25584a90516 0xbfc02981290926)))) (q (q (q (w 0xac5b68a290016 0x1624537428b8802 0xc5c3b285d10c3a 0xe0424984ad0952) (w 0x274c015841b0016 0x100414584e3151a 0x190c37342ff8236 0x12b415f81690fb6)) (q (w 0x1f6c28584010926 0x217c39e8ad10fae 0x171c30d87df14f2 0x4a418c84d905fe) (w 0x1f6c3eb87650e56 0xe0424984a9062e 0x2164015841b0016 0xa2c2718a8d13a6))) (q (q (w 0x379208dc11b0802 0x4a648584cf13e6 0x187414d8cdf151d 0x29b426a82ff82c2) (w 0x2abc09b812914de 0xe442e785d511ba 0x4a6271811b116e 0x12c40b982130355)) (q (w 0xeb401a854f0ae2 0xf242eb804700fa 0x2abc29683750b9a 0x1154231844713a6) (w 0x377c5878137099e 0x2b43868486865b 0x1f3c3e582f10e22 0x1b0a1afc7d50fb2))))) (q (q (q (q (w 0xd7c38883651b22 0x1f643e787cb05e2 0x5a463e82d50faa 0x23141c8858f0b0e) (w 0xf9c2e48391026e 0x23244e9832b0896 0xcb424e84bd0972 0x97414b8ddf0fbe)) (q (w 0x138c0948b0f1622 0x1f5c07385870b1e 0xac074800b0722 0xcb608d88b70fb6) (w 0x119422e8aaf1525 0x10c61fc8ab686bf 0x7e2219c0d70fc1 0x22dc1c8835f0862))) (q (q (w 0x138a0fcc32d0236 0x46c0fc8431831a 0x1f2c0b080d683f3 0x1354094825d01af) (w 0xd7c3f087db0b1e 0x224409b8587065a 0x46c45b839103f2 0x7e621987ca8253)) (q (w 0x4a608d84310251 0x1f7a196c5ef14d5 0x175c26c831910f6 0x1754229845508ca) (w 0x97c202841b0ba2 0xbc438886c286bf 0x1f2c3ea87d90f9e 0x232431e82d51176)))) (q (q (q (w 0x134c25d88c08837 0x106c3f087db01ae 0xa7412a85c9019a 0x1a4023807d1ba2) (w 0x119c22183c90b1e 0x26fc1fc831706ea 0x1f5c3ed835f0016 0xac08d88b70252)) (q (w 0xd7e46484ce819b 0x2fcc2c78dd103f1 0x26fc066835f0fb6 0x33608d88b70252) (w 0x217c49681750541 0x175c22a886f0eb6 0x11943ef84530632 0x161c06685cd089a))) (q (q (w 0x22dc09487d70fb6 0xfe44de40cd8236 0x3320fcc3d3026e 0x22dc09481f90862) (w 0x10142ea40cd8236 0x3341c8412984be 0x12443d940cd8236 0x2584027411b8f9e)) (q (w 0x1f744a087da809f 0x250441444318fae 0x12b421887e088a7 0x2ec24d849706ca) (w 0x275c07787df016e 0x235452c84551482 0x13c08d4487916e 0x12b42578aa702d2)))))) (q (q (q (q (w 0x2c05b80bb092e 0x1f6424388b71362 0x163c3e5802b019a 0x13c1b8411b91aa) (w 0x2a9c46a8a590236 0x2ec24b84ad019a 0x22dc015800b016e 0x792027c8d50b1e)) (q (w 0x1f7449984310a16 0x1f841b887df0fa6 0x125c24d84ad06ca 0xa7457a8939017a) (w 0x22dc06688d514b2 0x46e3ec87db0fae 0x1d6c21b877d18b9 0x25a4127886f10f6))) (q (q (w 0x1f7c28587dd1266 0x23542c7811a83cb 0x161c015800b009e 0x269c4af404f91aa) (w 0x235452c8ab91252 0x31d208dc009116e 0x1f62127c009025e 0x163c62c41e583ca)) (q (w 0x1f4c1b881e4886f 0x1f6c3eb8a590236 0x22dc1bf858f049e 0x161c46a804f019a) (w 0xac005404f91aa 0x30fc1b989bc8237 0x46c074840317fe 0x93e027802b095a)))) (q (w 0xbc411480ad0e41 0x18f416a87d90f9e 0x8343e5829d1272 0x3343ab858f1c12) (w 0xe4407489bf1192 0x1f6c3ef850b009e 0xad8fae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12214837311),(1,12550668433),(10,136351723815006),(12,130868802688602808906743815),(13,62870636630567371377090700),(17,12282093703),(18,118211594018951),(21,12282028127),(24,134154512908402),(27,1049431081818857606),(28,1099011914909311159),(30,1058466323049701515),(33,63),(36,516155),(39,1080990368768909407),(43,343045836833112709596349580845558423568430),(45,133605092679827),(47,1974335),(48,11879653422),(51,41210936217151951820363633195668070432),(53,1135043457821179998),(54,309521584070648513798452412464),(56,100949106390483070995275783),(60,1892398),(63,113809252556943),(67,113261375783055),(68,117659959230615),(71,1090000867967975594),(72,1094495120471548039),(74,842273747646161041),(75,1094478076094898346),(76,842270998262898835),(77,127005875388591),(80,73148129640485127041220768),(82,133604756594739),(83,133603213631623),(85,842273747176317063),(86,5132063720527541454927024438272095),(87,126033542186047456325828627),(88,995414275643351176),(95,64684468167423723425685638),(102,1094506666282901599),(103,12483674175),(106,13688047119174080364604),(107,70730204065637143092895857),(111,37783396492988639789695036),(120,9298280513373228949681),(121,9187568539678377894089),(123,40378910957826702094111176657683841050),(124,102816418250920),(125,85772108693537),(126,1094501715594895534),(130,128107668955304),(131,9335169527061702738093),(134,108207790160633555424583718),(136,129205167038618),(140,1135044011537268916),(141,100615112966239),(142,5760432126539666074735619711574022),(146,9298280542513910939817),(147,126457662332999),(148,1094498968694874259),(154,119859250954395),(155,14228791503),(156,1121516718302814411),(158,626472622208523650349191848110),(159,316947410622438425180156444710),(160,16980459677),(161,601708380444876453190753673350),(164,343046002986612181501502194515907838402734),(168,139104597401805),(171,132505916407961),(174,138549270642704),(181,222104838832168),(192,139104597188789),(196,7932924208295196156042),(198,15772368991),(200,1035937327380496551),(202,3245502487017720809170522480508984),(203,6936818045462370459823),(204,986407080079843475),(205,114852675792889122365546525),(207,114362900807833),(210,14496899225),(217,34714700495735221733825297156590293775344506044445),(220,32340684347767820887670790),(221,76473708765672976156090523),(222,32038452888361113923944458),(234,114852565094406981922807837),(236,5111766455643455253428475841069195),(239,995413729243398294),(242,623996742129925801675538030679),(247,8707705472689861116044),(249,8620303888645783627377463232553007),(252,1094492920978464918),(254,1135044011536818345),(259,9334894775043940892811),(262,76473708779200819280601268),(263,16175022175),(266,454667422652547997477842833014256977657870),(267,32703909358607180338151841019842735613526756098151),(268,14698545309),(273,990912320115400731),(280,132503232192657),(283,9335169527061367455961),(287,17833685210871661313736710),(295,76473413563728998985449567),(296,282275719203508000156018958354),(311,986406529585561735),(313,131952200261679),(314,15503933535),(315,63140926257734053179022696360545189960),(316,1072091135083769661873400815641),(318,9335169523209788121261),(320,132504641339545),(324,930969599633468175430514532391),(325,8966135553749580963935),(326,1441945),(332,8486326528306989719699),(335,4908912642396202648349303235002568),(343,139099832058001),(344,136353804386393),(346,102816283967549),(348,1414163272303001642),(349,1414163272303001626),(350,1414163272302936090),(351,9298253506070055223452),(352,1414162721943142426),(357,846779545691775003),(363,69521167669158457826787462),(364,139102919458976),(374,8154424767462272884882),(376,131951059410991),(377,4868318108998522181930668511322154),(379,8966135554849361289426),(383,41875732781496899508458642451453067425),(384,13355924648408021327914),(391,1094498968359288949),(398,139104060399803),(399,5132063721132225748181771768725648),(404,25995004526041467670028294),(406,136905506873557),(409,1040450275608486038),(414,16712007884),(419,316949223900415307494430392345),(420,63145794036037720617211347521329856569),(421,626472622208523650349258932396),(422,842273747780362407),(424,1491007),(426,1318928),(431,139102718132424),(432,12550774938),(435,27506161805062804009533446),(437,8154375214670621786268),(439,136903627784342),(449,73148720008353628869181578),(454,911200040391341654888911208495),(456,14631419999),(457,73450914547251691101208776),(459,198465338834984),(460,103366643605651),(464,14832836817),(466,8634062630277010899082),(480,8633923006042299809964),(486,12550840480),(488,136349643120727),(494,14228791441),(500,34759827421229969580310534),(501,1053945129424298158),(504,2332732137901572505995236178280458),(505,842273747646120104),(509,968389932053233811),(524,626472622208523650349258932401),(525,2821376423085825160541649575479321044886585358),(526,1035942827086372998),(534,9187469461035861794970),(536,599235523049366221189108400202),(537,76170960693835117894705199),(539,599232499886541710890548478086),(553,40213487617670470609645401991813972042),(555,11437499272096421175318),(557,16711884886),(559,136903762043084),(560,968386083359498375),(564,41377130293830929880067882208961298578),(565,100063276130355),(568,136903761952921),(572,136905372664009),(575,9335151511560124752044),(583,1121515614361501830),(591,88518270001231),(592,1139543212648259771),(594,344406966300796463450203263974003684262049),(600,36574286196933771584536624),(608,6937183316948720518830955654995990),(609,12765628834750780792858),(610,9187564020133684224177),(622,3911169165217732329512),(624,9335174031210683621558),(642,139100301942944),(652,16711819465),(653,1139513522210095258),(668,16174768288),(676,130305953980587),(677,626471110977417104378448765102),(683,309519165923708230582120095758),(685,37783101318056363772248104),(687,16174776500),(700,121510599254173),(701,596725788804996018383469862974),(728,130307833077937),(741,842273747645841542),(751,76171477315283915418067127),(756,103915862761640),(757,9298262511619103187123),(765,1139543212648267963),(767,544759813427198308464242081834),(768,1035928531555983534),(772,124525262923408076350095440),(778,1121530463808848081),(786,9150675031733708955702),(787,8486430115490425069607),(804,233105055793214),(808,213856219643910),(809,13909651209998920245270),(810,16980582641),(812,32644945066125572801159182),(813,222652312666118),(814,224851335921670),(815,139104933011688),(816,2332742054721694262400277683683342),(817,20106865613482366968483541731550371862),(818,136903694622889),(819,2810167),(820,3547451),(821,1914089222441615402),(822,213308745809960),(823,8486484121854260568154),(824,102266795712559),(825,16174776489),(826,3514641),(827,3547409),(828,218256548134952),(829,1310769),(830,3514649),(831,3547417),(832,139100771729578),(833,1099011914909573335),(834,139104597409979),(835,3547421),(836,111829881547431942942285874),(837,237503102304318),(838,3187043),(839,17531343052985563827470346),(840,139104933011672),(841,132503769088172),(842,1094495670428688586),(843,218258695880776),(844,972895730502123655),(845,8154433776310325674119),(846,222656742391880),(847,15237289854452420100110),(850,166584602312766),(852,2596428235151315378489095767769102),(853,76171182126832593577050159),(854,14832697501),(856,136355885244595),(857,94905289007684416478355482),(858,20106865603576428544311360690059599886),(860,91580853747288713860874288),(863,3547447),(864,3121467),(865,32340979549718945017839630),(868,2842939),(869,13208332681418425950255),(871,139104932995244),(872,118761216123083),(873,319423290368873197568212156442),(874,1121531013698519208),(875,100949254004974105169363023),(876,1532061),(877,224306009833544),(878,31435871654542306642878486),(879,11585118278274758623261),(881,119857236893723),(882,103915929870504),(886,3481935),(887,3514703),(889,3187027),(890,70729097265501268822294696),(891,6937153602757642903437406078885910),(892,8633913996085943459883),(893,11179690730671198224406),(895,3514711),(897,11437499272096421175334),(898,3416411),(901,3514715),(903,36573880323514957748928556),(904,85768014356507),(905,65893393987040003142942866),(906,195164521971718),(909,37783101309060161110409278),(910,972895731106586831),(911,299616552599090953313529299026),(913,16980025504),(914,1906744597028558015456429025345550),(915,8523368657785053659340),(916,3023211),(919,32342381650910976496230442),(920,91282532736386614472073254),(924,37480832969660159670714408),(929,3481969),(930,1053958323832209555),(931,1318936),(933,38689094494803559316799526),(935,3449203),(937,1094495120403939478),(939,14765645969),(940,37783101309054662612598832),(943,8486466127797655748697),(944,3449191),(949,316949224343168704206558650393),(951,316950432973840416403817455645),(952,16174710961),(955,1094495120404390089),(957,100949475365900790123339790),(958,3383667),(959,1909594969065898043),(960,230906032537662),(961,15975159621799385645078),(962,70729761082525511001456702),(963,284757342233196325944452268046),(964,4722789854223926706202),(968,599232500034115663481835536518),(979,599235825281095878511418294406),(982,138554706436213),(984,133605830647955),(987,72544183234991230370684975),(989,4237484632559919008380440970196589169590755388),(994,12766200854575686836250),(1010,15503900767),(1011,616567288062699246550733357244),(1050,95664424280103),(1052,6774938895399978805198602399047727),(1068,1094495120471548102),(1069,5111783787408652625982783657197736),(1070,968358042658816138),(1071,3383655),(1072,2941231),(1073,783720353071489158),(1074,9187460452737296728210),(1075,3449209),(1076,73148498426729119549366446),(1077,1139544311555645621),(1078,3383599),(1079,13872496542763753201752),(1080,83022926962826),(1081,227057741840446),(1083,38690090862203211029659704),(1084,316949223900487379383126261798),(1086,3099395317540793450536),(1087,3481959),(1088,132505177284623),(1090,1058466873409683663),(1091,119311240405195),(1092,139104060407925),(1093,91277699689437103546294314),(1094,309519165923712734181814820878),(1095,235304079048766),(1096,133605831188693),(1097,11142315338119512449038),(1098,11142671185715952746510),(1099,1094477525801844870),(1101,118211527385238),(1103,93694038682141518159069203),(1104,309521583996834513706558095408),(1105,9335151508261589835914),(1106,111829918476942290041921591),(1107,132505648357536),(1108,3121523),(1111,16174620832),(1112,132505648308384),(1113,747786514375139103323181146126),(1114,3449143),(1115,14631485535),(1116,133055739748507),(1118,3416379),(1119,4969712802281476021418593589100570),(1120,1135009372759654556),(1121,121510733422799),(1122,139102718124192),(1123,16980238489),(1124,16980353224),(1126,139102986281120),(1127,990912328437964954),(1128,1139531116141191322),(1129,3481903),(1130,14362984543),(1131,3383607),(1132,9335038908926667669664),(1133,3449175),(1134,133605831123122),(1135,972895731106570400),(1136,38689426680315922522431502),(1137,3547439),(1138,1080963428049485968),(1139,2810191),(1140,103366643867823),(1141,96218878574749),(1142,139099966382240),(1143,1117027414004408500),(1144,3416445),(1145,1121529912374952103),(1146,98967926202540),(1147,12081045679),(1148,1139509673516662944),(1150,12215238719),(1151,12550815917),(1152,139100771729562),(1153,846779546229424262),(1154,842269349062525062),(1156,1974350),(1157,1139547611231699122),(1158,626468692609219500911581560987),(1159,94018647244934),(1160,1099011913835569335),(1161,1925198),(1163,9003105606939359002838),(1164,16711418009),(1165,132502762291357),(1166,139104395567264),(1167,2039961),(1168,103916131229862),(1169,11745435808),(1170,9335147007963584700620),(1171,64685131804301781553561614),(1172,990912328639307915),(1173,8929260079443331440723),(1174,13208413754460270542886),(1175,1540241),(1176,128650578813027),(1177,133056611278947),(1178,972895731106341011),(1179,102816619602090),(1180,102816619348115),(1181,15680308985534809243696),(1182,1135039063399211180),(1183,3383659),(1184,309521584070648513799190675530),(1185,9335151511563212128465),(1186,8929070911221921120426),(1187,2596428236361126641819263000952846),(1188,3039547),(1190,12617900201),(1191,1400683263504826418),(1192,102808431255595),(1193,13688060632172052840508),(1194,70729097265498520043225226),(1195,38690090808160015501213752),(1196,124806113878154),(1197,316950433453554850310979813432),(1198,98967926169768),(1199,9335151511563212128460),(1201,8633918497494601515146),(1203,1918659564040838266886),(1204,138555109056627),(1205,3416435),(1206,65288193085858804795572358),(1207,309519165923775795572653817873),(1208,116010758881427),(1209,232760536037143348928926007322),(1210,981902380739748023),(1211,13651153631026661179442),(1212,108203325476538538166509615),(1213,9297996781648163995804),(1215,9150639005139001606187),(1216,93695551328666912121282582),(1217,131957099831405),(1218,85222285721734),(1219,94904920018759747295854618),(1220,255045269358192319330250965014),(1221,113643491664804369251631160),(1222,139102985822269),(1224,16979853457),(1226,1433678),(1227,990912328639144083),(1228,3481963),(1229,9335169527061367455956),(1230,11585073225236054728730),(1231,109411771653779054783848495),(1232,3416427),(1233,139104060145781),(1234,851282596369686674),(1235,1103514963975757970),(1236,139102985756733),(1237,38689574254271261716135983),(1238,93698170950976262201860146),(1240,120411020452000),(1241,132505916866767),(1242,16174546990),(1243,139104597278907),(1244,14020088508102268911676),(1245,133605830877331),(1246,968389382498779286),(1247,118211393167510),(1248,13577366650333239574576),(1249,121510733488328),(1250,1914089222441812010),(1251,118211594215559),(1252,136905574195431),(1254,139100033482920),(1255,972895731106144403),(1256,1859759),(1257,14564384972),(1259,16711885004),(1260,316950433453550335714759475250),(1261,118211191816342),(1262,16712106137),(1263,14832853192),(1264,4722789854223926640666),(1265,103366174040236),(1266,7969961829225159319755),(1267,3023159),(1269,136903694131305),(1270,8356969316130658788217708012601392),(1271,16711876713),(1272,1135043461982617789),(1273,136355885326525),(1274,134156727500975),(1275,16174973137),(1276,1974374),(1278,14497194144),(1279,2454461274770835405505767825530886),(1280,76473561182725833756344492),(1281,129206979223647),(1282,8486326532155951661190),(1283,102815948423322),(1284,1417376),(1285,14765596832),(1286,15385161086953331720284),(1288,8855486591412219510928),(1289,11745362065),(1290,136904768463029),(1291,119310837670039),(1292,1094495120471548054),(1293,4722789853673566847002),(1295,139104597270716),(1297,118209782145162),(1298,120410617782426),(1299,851278746333962378),(1300,1094498968359362743),(1301,14765629585),(1302,37783396492988639521259576),(1303,38689094629935189986885658),(1304,38689574245281106435366974),(1305,8966135553199758000274),(1306,8634067138824709456076),(1307,316950432973840415854866948125),(1308,1080982672120594589),(1309,1135037413930541228),(1310,13356005721448725102666),(1311,12617752729),(1312,14564294809),(1313,134702725243050),(1314,11342708881),(1315,1035925232752582790),(1316,16979853469),(1317,228707009282110),(1318,12081045550),(1319,316950433269073898224575283262),(1320,15200693646216236204092),(1321,819753548673900678),(1323,517286689427102108695301729244003095109658),(1324,1089991520709894349),(1325,63145348290971402350547985950191345693),(1326,38689094494807957900247062),(1327,316949223531480426020239458329),(1328,118761685926023),(1329,9187573055923462799573),(1330,1540249),(1331,8486475169637500305608),(1332,118211594469465),(1333,16712106199),(1334,136903963369680),(1336,1035928531555958952),(1337,15906570445),(1338,130306625142984),(1339,792729753094307879),(1340,13208413754460270772294),(1341,119311039062169),(1342,1121529913046130869),(1343,316950433269073898775002185776),(1344,37783212016548400826384464),(1345,950361788171845811),(1347,9187564034979104710865),(1348,1139547611231781084),(1349,972895731106103367),(1350,129207314825421),(1351,1080992019110232231),(1352,896342341883292443312474710090),(1353,9298276039463033012434),(1354,9187514494833246453960),(1355,9335169527060226113689),(1356,8486470664938361307336),(1357,12282380327),(1359,132503232192680),(1363,98416425255046),(1364,1040450275608510671),(1366,11437765008663691845682),(1367,119861331779735),(1368,9003105606939157643476),(1369,13758603409),(1370,75263601827462591728287792),(1371,120960776306895),(1373,1121524415823511724),(1374,139104060407995),(1377,990912328639324365),(1378,1040449725516660871),(1379,11812470845),(1381,136905372696736),(1382,1318940),(1383,5111783788315420822729688700616904),(1384,1925166),(1386,13355929156955920621615),(1387,118761684787223),(1388,1544798451580813394),(1389,1080994218401956011),(1390,1080981022718935184),(1391,94569275588765),(1392,1080959579356135568),(1395,41377110008942423982986738212496064716),(1396,76473745650166570851860680),(1397,120960977616923),(1398,120960976576587),(1399,16711876725),(1400,102816619552918),(1401,1139547611231649980),(1403,103366643630131),(1404,3039579),(1405,14905532195049333653533),(1407,76473708765677925569274061),(1408,104576031423286146071412815),(1409,1139545412208001192),(1410,114852565094406983399596124),(1412,8929206035155875692742),(1413,132503768924305),(1414,113643749955257345633607733),(1416,1139544311555612853),(1417,8892321555856643178700),(1418,1094475326778867880),(1419,118207567044679),(1420,9298276039463033086162),(1421,1058466873409495179),(1422,139100771664026),(1423,1040450275608019079),(1424,1089975025887764626),(1425,8929066404872709161106),(1427,1058449279075721355),(1428,968358042658750598),(1429,8929215044004330766538),(1431,132505916833952),(1432,73148129640483477639479442),(1433,15975398314778928013338),(1436,70729097265498520244568235),(1437,132505916858528),(1438,599233709255209296722970951818),(1439,599233709292125307270466224332),(1442,16174547089),(1443,1139544862318362829),(1444,120960977551443),(1445,136904030511321),(1447,9335174029561080225960),(1449,1139547609687875765),(1450,626471715514145429128184512692),(1451,1121528812058255520),(1452,136903157973152),(1453,38689906390261073732845630),(1454,1135041812513849533),(1455,136904701575337),(1457,623997044361407791259610415304),(1458,1040434330542112918),(1459,8966153550553756868782),(1460,102816485367922),(1461,136905506881717),(1462,1094498968963309715),(1463,130306826453197),(1464,9335174031209609765079),(1466,1121517817142968477),(1467,1094478076094898330),(1468,76473745663681218024734920),(1469,12550799533),(1470,8966153550553756844200),(1471,819738705199775883),(1472,599234011523580212577161568458),(1473,9335174031211019157681),(1474,128452980529038364334481425),(1475,139104932790485),(1476,9187564044322335940742),(1477,139104597401773),(1479,8929215044004330725581),(1480,13651153627726985224245),(1481,9335169527061300281544),(1482,8929206035155875651785),(1483,14020088512500852293692),(1484,12550791341),(1485,16980091048),(1486,16979796113),(1487,13208413748962376736809),(1488,111230362982043276836438077),(1489,136903157612701),(1490,16980074656),(1491,1094477525197996179),(1492,121510196502728),(1493,14765654105),(1494,1666466560019677234),(1495,9335169527061703000269),(1496,139102718066848),(1498,12618090910408166268950),(1499,8929066404873044705419),(1500,8966090515553747280019),(1501,1089998668676251814),(1503,1121529362820833482),(1505,139104932790453),(1506,139104932724896),(1507,1139544311153000629),(1508,1139544312226742453),(1509,11585037196439035723823),(1510,136903761993935),(1511,9335151511563211866289),(1512,9298280542512569057440),(1513,1540145),(1514,103916399591592),(1515,1135041812513890484),(1517,12081045649),(1519,76171514204273412018692263),(1520,37783396502006285545832488),(1521,104575551798932480008347677),(1523,74055672631994578025996458),(1524,116009685147786),(1526,1058448728716075162),(1527,114852675792881974466011165),(1530,102816485294234),(1531,16980074672),(1532,133605831155925),(1533,2089320948200596116642836349575182),(1534,73148683047312037668110543),(1535,120960977551507),(1537,1094478076094881962),(1538,12148015261),(1539,139102986313901),(1540,1121529913046163637),(1541,12685107368),(1542,103366643761299),(1543,91278068624314179287916558),(1544,94905289007702009469853725),(1545,120960239370393),(1546,1695790),(1547,1695856),(1548,15975560445464823652402),(1550,11342708873),(1551,136904030486741),(1553,85770296074299),(1555,124258908258418),(1556,13688060625574446301264),(1557,100062470725671),(1558,1103514961828012178),(1559,15201184540224685473840),(1561,7969961829221534875782),(1562,972895730300936330),(1563,15975159617400802197518),(1565,986407629500252314),(1566,8966135548799832473746),(1567,8486470663288824971398),(1568,69521315270132641979064454),(1569,1094498968963571890),(1570,1094498968963571893),(1571,73450582456316567458594962),(1572,1117027411990913211),(1573,579422437386256546727319519370),(1576,264937908971150434294726705166),(1577,235226743528457478738983337998),(1578,267427389981714203185978359822),(1579,1040449725651321031),(1580,599232499111764944048062873734),(1582,13651113095330943262802),(1584,8855274904080005603375),(1585,136903963279520),(1586,1878064824006098994),(1587,139103053684881),(1588,14765203601),(1589,16174768301),(1590,128107534688406),(1591,134706416558269),(1592,15533280025125631705138),(1593,8670987648569556943002),(1597,1080994218401956017),(1598,9335151511563211997372),(1599,12281339943),(1601,995414278797525149),(1602,1139531665762648237),(1603,1121517268058628256),(1604,136903963304096),(1606,1121524415823773900),(1608,15717511525130361974661126),(1609,703177750965524787600633831443),(1610,13651113095330943262770),(1611,79170139185167),(1612,113259361722383),(1613,136903761969247),(1614,12322888959833724805134),(1615,111225898279992691517685777),(1616,102816351125675),(1617,9187577560622870315190),(1620,129207314784410),(1621,16912490609),(1622,13577366650333306880080),(1623,1135041812513841332),(1625,76473487157030168680571050),(1627,134155586650226),(1629,8855504605810728960144),(1631,995415378779332754),(1632,128754529720290032476517113862),(1633,128657693171867),(1634,12322906976431257542726),(1635,108202661326189092844003375),(1636,126451555590243),(1638,1139547609419579561),(1639,1974499),(1640,9298140916629864972444),(1641,1139547611231781052),(1642,8486321992267675230262),(1643,9335151511563211866284),(1644,102816552321087),(1647,1135028616763613340),(1648,1135026966354985116),(1650,14765260889),(1652,7969961829223346929810),(1653,1892458),(1654,868454),(1655,1080992019110371495),(1656,1121530463741853863),(1657,76171514204273412018700455),(1658,9298262516566905512115),(1659,13577348635934797389872),(1660,945869184734249055),(1662,1974378),(1663,132495110955051),(1664,1974318),(1665,914332989407846546),(1666,1139547610761617589),(1667,119853948723275),(1668,136905372663977),(1669,1121529362955043005),(1670,132505916866772),(1671,7505115550093248009750285254524978),(1672,38690238436155800974508092),(1673,83568722632727),(1674,76473745663672971553325268),(1675,139104395632815),(1676,316949224232528776009104212016),(1677,134155586912370),(1678,15975961310911032246286),(1679,134704335896755),(1680,25390246351217788077613065),(1681,9298280542513306984598),(1682,2535585960821596911723025896276018),(1683,1080981022584717456),(1684,8597218685024632193230),(1685,16979984557),(1686,134702456807590),(1688,16979976365),(1689,113643749955257346237980728),(1690,6604510890821396422682),(1691,139104932790386),(1692,136903627784393),(1693,8043708243427744768027),(1694,1089998115900416169),(1696,824257699600760999),(1697,1089973376687440038),(1698,1103511113872875695),(1702,990911229463224480),(1703,118211460300960),(1704,121510733488343),(1705,11275575449),(1706,11342651537),(1709,102265051635847),(1711,13208386729564038815782),(1712,8892366574258918637736),(1713,16980025520),(1714,16712106188),(1716,119857237680263),(1717,13208337187767973437478),(1718,73148498426729119549341864),(1719,9298194954321929101383),(1721,103371053301484930229534799),(1722,9187577558970112794791),(1726,134702188298408),(1728,76171514087164425658622131),(1729,9298249016208954138736),(1730,38689869402176441069002778),(1731,126447528566823),(1732,108202698242195238399959087),(1733,1094478076094881946),(1735,950362888019001491),(1737,136905507012789),(1738,108203104088588605979025455),(1739,139104463233197),(1740,111834936590322284357967927),(1741,132503769088160),(1743,1139547610560651453),(1744,91282754745903670759350319),(1745,1139544862251368629),(1746,74055672591451736891768982),(1747,91282754466612317631332366),(1749,1094498966950027442),(1750,11142887365099632590862),(1751,139099765014688),(1752,1080963428250927248),(1753,16174489745),(1755,16980517037),(1756,8855473044873370263623),(1759,1089975026156232870),(1761,1892464),(1765,9298276039463033053394),(1766,1058470170803413131),(1768,133603213631638),(1770,9298212957725321977899),(1772,136905439977641),(1773,1139513522344263830),(1774,139102986346675),(1775,9335174031210079535255),(1776,9335174031211019157671),(1777,316949224232528776009641082936),(1778,1035931280670605486),(1779,42041866003513379386973340070493716653),(1780,76473561182727483963441355),(1781,23112760262132732957335903419060965283370491895950),(1782,120410953375858),(1786,136905372786904),(1787,1103513862249234576),(1788,316946806048807612779791245329),(1789,623997044361407791257596911796),(1791,1080967276810059920),(1793,7342811698354348181614135569932316),(1795,227057741840443),(1796,1139542659268198544),(1797,1053939631262097546),(1800,2596428235152164041324071425015822),(1804,132506586898503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a64df83fb1379 0x8a41e98a6d0159 0x2c07489bf1192 0x13c015824f0722) (w 0xfdc2228ab6815b 0xf9c534424f8926 0x29e462e860b0632 0x1dcc42f877d10ce)) (q (w 0x142c26d86430eda 0xfee4f2849286e3 0x2ffa243c3730451 0x66461f84871aa2) (w 0xac08d80e90806 0x24e406b411b809e 0x8a41e984d30b1e 0x13c3f0839101d2))) (q (q (w 0x24e421944878fb6 0x12ec3ed858f0f96 0x3a41c88229090e 0xac00580ad009e) (w 0x46c0c640ad8236 0x4bc21b40ad815a 0xdfc08dc24f0932 0x8a625680090056)) (q (w 0x11144e98b6f046d 0x7b46f3424f895a 0xfdc4cd857702e2 0x2bfa219c4ad146a) (w 0x93c2678433062a 0x9a414d4487895a 0xde42fc8499025e 0xd645748a6b151e)))) (q (q (q (w 0x121c64d8a6d0c3a 0x2b411484ad0012 0x2732134c0cd009e 0x1e4415081830416) (w 0x15c424c812f0056 0x12b4219899b06f2 0xac1348c3f07ee 0x13c06680ad0452)) (q (w 0x29b416b8450890f 0x8a413484871936 0x13c066802b095a 0xac08d4229815a) (w 0xdfc004804f019a 0xcc1b1411b815a 0x21a418340338a5e 0x87467b426985fa))) (q (q (w 0x25dc41f87e90f32 0x1db43ba877d0e86 0xb5e3f085511372 0x210442b8d2510a5) (w 0x3544bb42d785ae 0x35642388491096 0x360c42889531a1d 0x8f406a82d7109e)) (q (w 0x9a416882d305aa 0x1f4019816f02da 0xf9c45c8081009a 0x274c195844b0792) (w 0xac3218137062e 0x39c24e80ad019a 0xdc4582407d809e 0x20442d814881ab))))) (q (q (q (q (w 0x1874195852b0792 0x1f42328137062e 0x2b41bf8229019a 0x46c25784a90956) (w 0x26fc18b407d809e 0x46c25584a900fa 0xde4249407d809e 0x52622289d30237)) (q (w 0x1cf449f89331479 0xb5e32185510b3e 0x1df41b8c3e718b9 0x167c1b2873d0926) (w 0x190c28585d905ae 0xb5e3ee87d90aa2 0x2d8c243c3f714cd 0xf2c16b87df0a32))) (q (q (w 0x1f843ed87d7099e 0x2b402781490923 0x13ee03e80cd0452 0x11943ef85d90e3d) (w 0xf9c248852d88aa 0x13c01584fb187e 0x1f7411487e10fb6 0x1f43eb87d9019a)) (q (w 0x3562ec80d489f7 0x190c31488a918b9 0x14bc2eb8d648a5f 0x154430e8d2907ce) (w 0x3543ef84ab13a6 0x3343ee84fb093a 0x1f6c11487e10fb2 0x1f603e804f0fae)))) (q (q (q (w 0x36fc47181751b4d 0x142c18f859f0e92 0x187464c87df1c12 0x133c1e583dd06b2) (w 0x15943e589d3062e 0x14404785890a9e 0x2c6c249849907ee 0x3343238643095a)) (q (w 0x161c3ed87d70702 0x8a602780ad00fa 0x5242678dcd1279 0x14404785890f22) (w 0xac58d84930932 0x8a4066838109ca 0x13ee02780ad00fa 0x1db442f8169042d))) (q (q (w 0x142c06686430c52 0xcc0b78268842f 0x14424d81690892 0x85c2a7808f038a) (w 0x12743ed87d709aa 0x12ac18b89d3095e 0x76462c80e70952 0xe0427d85890012)) (q (w 0x1f743ef85d90056 0x1f411487e1019a 0x19a019c04f015a 0x176401983dd01f6) (w 0x1f843ee86430fbe 0x161c3e584af0952 0x240ec8c5901ce 0x8a405684fb0b12)))))) (q (q (q (q (q (w 0x13c015807d019a 0x3ee3218a7e8067 0xcc30e852b08d1 0x274c18b858903b2) (w 0x8a427d84ab0952 0x2402780cd00fa 0x23bc20d4033815a 0x1a40658b1d1c12)) (q (w 0x4d421b81cf1bd6 0x1d5c0b0813d1c12 0x4dc2b883ab09a6 0x117423189d3046e) (w 0x24066802b08ce 0x13c1c8858f015a 0xbe4500407d8066 0x33470484a5041a))) (q (q (w 0x133c1ec83d30b1e 0x13c1c8807d118a 0x118c5ca407d8066 0x32c464807c8197) (w 0x33402780330722 0x281c2ba83ac80fb 0x11e025804d008e 0xb5416288f10f75)) (q (w 0x291c49683070e32 0x111c14e82a102ea 0x35c02383c90632 0xdd42c784d302c2) (w 0x190c22e89d3026e 0x2b402780cd0056 0x1f643ed83910fae 0xcc03e87e10fbe)))) (q (q (q (w 0x17641b8844a808f 0x1df41c887dd078a 0x133c1e5859f0e7a 0x11c2a8850b0c86) (w 0x1f5c3ef80cd009e 0x1f643ed807d0fc2 0x127406a40478066 0x1f7c03e80470fc2)) (q (w 0x1f743ed87d7009e 0xd7a023c7d9019a 0x29b2026cb87026e 0x2d8c21484230e3a) (w 0x11c2328a6b009a 0xcc02783910196 0xcc1c88587019a 0x11e0db87ce8067))) (q (q (w 0x190c29e87290b3d 0x15446148c5c809f 0x23bc50f407d8c86 0x12b411b817103da) (w 0x2b45fe8576815b 0x33652c84ad046e 0x35e18a839f1655 0xca09ac51907c9)) (q (w 0x73e46a81c58b02 0x1262074c0e91881 0x31640ecc379025e 0x2c267814913a6) (w 0xa2c2c1802b01d2 0x7141c88033199e 0x45c1f84149839e 0x4745e58ad503ba))))) (q (q (q (q (w 0x1a1c334893f112a 0x5dc3bc876d11c6 0xb6c330862d02fa 0x1f443d987cf0f16) (w 0x39c3d081691932 0x2c01d86430f4e 0x160c3e5802b01d2 0x15f43ec87d709b6)) (q (w 0xa2c3ee87e10bb2 0x73c1c88033199e 0x254c64a40e7838a 0xb4c168823d05aa) (w 0x94c349411d8c86 0x1db45cb82d5059e 0x126c1f38c5d0efa 0x4bc08e80550382))) (q (q (w 0x11e43ef85d901ce 0x1f844e9831709aa 0x12b425584a9095e 0xa2c3ee8149093a) (w 0xcc2be8ccf0fb2 0xe44074800b0fae 0x15601581c5039e 0xe444fb89d3090d)) (q (w 0xf6c1ef81cf038a 0x162c019c03300aa 0x2a073c8d500ab 0x125c249805300b6) (w 0x16e073802b0802 0x382409e8d3d02e5 0xcc2c2858d015a 0x134c02d8169099e)))) (q (q (q (w 0x2c201899680b7 0x16c35540e983b2 0x16343e5858502d2 0x274c07484d30066) (w 0xac0738055099e 0x6b454d820480b7 0x5a464c86ab05a6 0x1df44bb823d0c8e)) (q (w 0x2c143bc876d11c6 0x112c3ee83e71172 0x132418b832f10b2 0x1f643ed80e70066) (w 0x1f8425484ab093a 0x28d208ec055095a 0x4743e5411b8236 0xcc2c6858509aa))) (q (q (w 0x16c07384ab13a6 0x148430e405b8fbe 0x29b425584a9062e 0x39c019805b08ca) (w 0xca02dc0550722 0x16e02d80e78afe 0x47651a83810925 0x5d419783590a0d)) (q (w 0x238c0ec820307ca 0x168c44687490f9e 0xf743c58c99043a 0x139c08d855107ee) (w 0x2c2c287cb0fb2 0x190c26681990b1a 0x16c1e580330c8e 0x1f6c015839111aa))))))) (q (q (q (q (q (q (w 0x1aaa09ec7e101ce 0x11744e983dd01d2 0x163426885850f96 0x2354073805b0066) (w 0x4f609e802b0722 0x14242a7861d1335 0xf2c32185a50b46 0xfdc1ee878b043a)) (q (w 0x13340cc800b0236 0x1f6c015805b0b0a 0x4f42c687cb01ce 0x52601988d50722) (w 0x4bc2198b5f040d 0x238c44987cf03b2 0x326410e81490e92 0x46c1fb83dd0f16))) (q (q (w 0x16c26681990016 0x1f6407387db0056 0x4f42c687cb0b0a 0x52601988d50722) (w 0x11944e983a3046d 0x4f40a484d102ef 0x66209ec8d500b6 0x14c1cd800b13a6)) (q (w 0x4f420084970926 0xac1c888d500b6 0x8740368cea8057 0x16343ee87df0f96) (w 0xc5c3c587770a32 0x12ac25487e107ba 0x1f6c015849d095a 0xf2c01988d50722)))) (q (q (q (w 0x4da015c0e700b6 0x154015403387ee 0x15652087a08057 0x312a02dc02b0f99) (w 0x1252036c009016e 0x33a405b806d0736 0x1b646a802b089a 0x87c28681b30f65)) (q (w 0x1db44e0859f033a 0x1d443be87431332 0x1e2c03683e70b86 0x190c0b0816902ce) (w 0xf2c3e7805b0492 0x13343ec84db0aa2 0x141a036c7d70fb6 0xcdc073c50902ea))) (q (q (w 0x87407485a10406 0x5a43c58c990d56 0x238c3a1858d0f96 0x154430787670ec6) (w 0x191c32187e10bb2 0x1e8415689d308aa 0x16c3ef88d508ce 0x368209ec7db0fb2)) (q (w 0x261c36388d302d2 0x52602d82b3036e 0x5f617481bb0d01 0x5243e781d903a2) (w 0x126408a858d0f96 0x2b44cd839f16de 0x1f64273857f027a 0x274c22e84d30fba))))) (q (q (q (q (w 0x161446a8a6d099e 0x160c0dc87ca827b 0x3a41b2800d0a86 0x92c1f387cf0926) (w 0x325462e82410492 0x217c49f877d173e 0x1f842ec860f0eb6 0x274c22a8643175e)) (q (w 0x133c23387a1055a 0x16c46a8a6d0fbe 0x1f5c3ee87d909b6 0xec420b83288293) (w 0x35429689410682 0x274c1c4842f05ae 0x217c2798a79002e 0xab422a898b0eb6))) (q (q (w 0x16c46a84670f42 0x1f743ec84db0a16 0xed41a089fe8333 0xf9c29e859f18ba) (w 0x93c4cd8cf90a9e 0xc6400b81990fc2 0x1df43a18a7909e6 0x1d6c3b1885f127e)) (q (w 0x5243ed850b1316 0x1f7432187d909b6 0xe2422e8455085e 0x119c3d082ad13a6) (w 0x235453687df099e 0x5e09e87d700b6 0x1d0c2c4838d0f95 0x15f43ed898b0ec6)))) (q (q (q (w 0x4f43eb80171726 0x117423187a1055a 0x133c269845508ce 0x29b43ef805b0c86) (w 0x7243e5401791aa 0xf9c4ec87e0827b 0xe8c1568493046e 0x274c3ef87a1110e)) (q (w 0x1154232846708ba 0x16c3ee88d50c86 0x6665618a348293 0x188403686ab00f1) (w 0x6641fb83dd13ee 0x10ca036c2b311aa 0x26720d9c99b14e6 0x2eb450f41bb9292))) (q (q (w 0x314c35082d512d6 0x6dc64c821d1126 0x71602d82490f16 0x126416a81151339) (w 0x73e188839b0fce 0x73c106c519062d 0x136c2e187550cd2 0x7143e5858d0fae)) (q (w 0x134403687e10366 0x16c3ee82490292 0x1f6c1ee83e70fb2 0x23540cc83f713ee) (w 0x2e143b1406d802e 0xab42c6860f0f96 0x1f7c3d087d70bb2 0x115423284670a5a)))))) (q (q (q (q (q (w 0xf9c02d88d50c86 0x254431541c58fb6 0x1df447882010b82 0x1d2439e873f11c6) (w 0x1f2c64c821d1382 0x190c3ef85d90b1a 0xf743c583cb0c8e 0x73e4fb87db0aa2)) (q (w 0x27c04e8cc10f65 0x92c3e58c99043a 0x31c42c686770482 0x4ac3d087490e82) (w 0x3458f80e50b3e 0xe6c07485090932 0x54c0e781350c3a 0x15440e284d10922))) (q (q (w 0x16c3ee86430c42 0x1f6c1f387d90796 0xfdc1ee878b13ee 0x1f3c00b88d50332) (w 0x29cc55e40e980da 0x71646a801702ee 0x71455e8adb0d01 0x5dc0d98b5304ce)) (q (w 0x1b43e780e90fc2 0xfdc4fb84030056 0x1b600b88d50332 0x1f2c4718c99181d) (w 0x183c0d681c90ece 0x1f6c3c5808f0f9e 0xe8c12485d9055a 0x1f7c3d089f707ba)))) (q (q (q (w 0x11744e98149110e 0x190c22a846508ce 0x16c3ee88d50c8e 0x2612074c06d002e) (w 0x113408ec497023a 0xf6c4fb83f714c2 0x2a3408e414991aa 0x47646a8a61089a)) (q (w 0x29cc2ff81ad011d 0xab43a341b38736 0x306444d41c580b6 0x6cc4bb83170eaa) (w 0x73e2ec86470492 0x161410086b90fad 0x6b43e58c99043a 0xe6c539808f0b12))) (q (q (w 0x1e2c1e586470c86 0x161403387ca842f 0x85c13780e50b12 0x73c3e78b1b0016) (w 0x190c3ef85d9038a 0x13440a9805b0fba 0x100c1f381490fb6 0x3a408e83f707ba)) (q (w 0x39600b88d500da 0x39428c858516c5 0x3a40a4811d07ee 0x1884036801711aa) (w 0x142c2ee84dc81cb 0x17042e1819d043e 0x1d0c4b585a30b3e 0x34422b86bb0d6e))))) (q (q (q (q (w 0x2e4c0e2854f1136 0xf2c32187df1336 0x23540bb84d10a6a 0x16c12483dd0f16) (w 0x22240d940e98fba 0x924074820d14e6 0x5243ed805b0fba 0x5dc08e83f707ce)) (q (w 0x1b400b80e50fc2 0x30bc55e40e991aa 0x8740bd820310da 0x16143e587d71932) (w 0x1e2c07487cf0b12 0x4743ed83f707ba 0x3943f081770292 0x190c00b83cb00da))) (q (q (w 0x5e02d88d50c8e 0x4c2036c37313a5 0x134c072c2b302c2 0x154410e84b081d3) (w 0x18943fa807f0f1a 0x217c08641498fee 0x1f5c2ec886f0eb6 0x5243eb817b0fba)) (q (w 0x1f842c5802b0fb6 0x12c07480570fbe 0x126422183c90b1e 0x11540368bff0926) (w 0x5c2c08a6d0b16 0x3940be87ce80af 0xf242c7804b03a2 0x2ffc24984990886)))) (q (q (q (w 0x15c05684d300da 0x5c2c3801714da 0x113405b8ce880af 0x125a056c02b092e) (w 0x15c26740e59866 0x1f5c0f2845280af 0x11542c087db0b16 0x1f8452c89d70fbe)) (q (w 0xd9400b80570fb2 0x160421840e98926 0x107c59583650b16 0x275c3ef845501d2) (w 0x1f643f0801714b2 0x280c5c040e980ae 0x1604066410d802e 0x29644eb810d01d2))) (q (q (w 0x15e267801700ae 0x13e2a884db009d 0x15c1e989d307f5 0x5c02b8033002e) (w 0x3361e184928067 0x1f2074c58b002d 0x142c414804f15da 0xf5c3ed83cb03ca)) (q (w 0x1eb43f0801700ae 0x1f601987d90fbe 0x161c03e80e90fad 0xb6c4ce407d802e) (w 0x58439987b30cd2 0x1f3c3ee8933147a 0xb82086c7d900b6 0x19e434e86cd094e)))))))) (q (q (q (q (q (q (q (w 0x18a4120821f02d6 0x1db464a89c10c56 0x1cb449f874f0e7a 0x13c51e850f0a1a) (w 0x27ac2a8864309b6 0x43415987dd009e 0x125c249811506ca 0xf5c3ed805b0796)) (q (w 0xf643c581370826 0x322402b8bcd0fc2 0x1f5c3ec807d002e 0x269c30c404f81d2) (w 0x2f3409b804f07fe 0x1f4019801700ae 0x332019c0170b0e 0x4dc1e9895f0846))) (q (q (w 0x5c019805707ae 0x83c00bc0170b0e 0x1d8c0f98c148067 0x15442ec839110de) (w 0x1f5c26d87db0a16 0xd0c43e404f8fba 0x162c5d5804e80af 0x1f643ef83910066)) (q (w 0xa2464a4033802e 0x217c3be886709e6 0x136c2cf873d0e82 0x162c2a887d70a16) (w 0xcc1e583d70fb6 0x16c1c886430fb2 0x5c3ee87df0bb2 0xce00b87e1031a)))) (q (q (q (w 0x1c72027c6471311 0x119409b86190846 0xcc5368391116e 0x3052019c017116e) (w 0x1d6c42f84f302f6 0x16043ed898b0a16 0x7142c587d709b6 0x1f7426784d308aa)) (q (w 0x1f7c3ec805b0722 0x5c45b8a6d002e 0x29e418c844a80fb 0x18343ad885f01d3) (w 0x190c4af85d70846 0x274c46281c5026e 0x1f6426d803307a6 0x162c3eb850b0fba))) (q (q (w 0xf5c3ed87df116e 0x13400b839100fa 0x1f41ea83d313a6 0x5c0198391116e) (w 0x5e00b83910b0e 0xa4400580d11589 0x175c2e8823d017a 0x1cb435f88670c1e)) (q (w 0x115432386430e66 0x16c23387a1055a 0xcc51e8dc28067 0x125c249805306ca) (w 0x1132019c0170802 0xcc04880ad1652 0xc5454984d909c6 0x1f643ef87e1146a))))) (q (q (q (q (w 0x100424b849300a6 0x1b42674033802e 0x5c20084930066 0x66403683fa8067) (w 0x5c20084930066 0x305203ec7e50067 0x16043ed88a104e6 0x134c0e2807d0fae)) (q (w 0x1f843ef87d911aa 0x1f4a03ec4550066 0x43614980ad9a26 0x33609b83fd0199) (w 0xcc46a801700fa 0x5c06684ce80fb 0xce01988d500fa 0x1f2c03ec1b70a85))) (q (q (w 0x2af44e884d90f9e 0x289c3ad8c43127e 0x7142eb814b0c1e 0x134c31c863f08aa) (w 0x28d40cc8b6f099e 0xcc32187d90fbe 0x125c249805306ca 0x133a029c0170802)) (q (w 0x124c029806d07f6 0x2352029c0170802 0x52602980cd8b02 0xf2417880690d69) (w 0x5ec43c831902d2 0x163c3eb87cb0a16 0x16c46a86430b16 0x4320bec7db038a)))) (q (q (q (w 0x163c3eb87cb02f6 0x183c3b386bf0b16 0xdcc520895f0bae 0x191c321814902fa) (w 0x133c22a805b11aa 0x1f7c01984d3038a 0x52c513410d80a6 0xf4c49281368293)) (q (w 0x2354086814b87ae 0xce00b803300a6 0x119453683fb0331 0x50a086c40100a7) (w 0xcc08688d5000a 0x24c2d14143802e 0x30c33f874301fe 0x10f40dc87010dfa))) (q (q (w 0x1e8468982a50552 0x7fc10187d30f66 0x3fe02d86470c86 0x18ac47f82d512a9) (w 0x142430b85d70b92 0x1a8c478876109ea 0x58409880ff0d42 0x5ec1f381530c86)) (q (w 0x2c006805b0f96 0x18aa006c7d90aa2 0x175c2e481ad056a 0x142427586170a7e) (w 0x2684478873d0b42 0x1a410186a110da 0xbc400683190792 0x5840b481310f16)))))) (q (q (q (q (q (w 0x5ec46a86470c86 0x1f6c2a8805b0f96 0x24c101400d8fb2 0x5a43c582f10b46) (w 0x1d0c469867d0206 0x3414986bb0d7a 0x1f6432386430aa2 0x1f2c0bd87db02a6)) (q (w 0x3602d80ad0f42 0x1f84485814915e5 0x1f5c2718143001a 0x124c2c0858b0b1e) (w 0x115409c847717fe 0x235464484cf085a 0x360198017021a 0x2f34049c5ef0c31))) (q (q (w 0x43446a800d026e 0x472006c0170066 0x10044428a8d13a6 0x2352019c00d002e) (w 0x3600680330b0e 0x14dc0ff403384ea 0x13cc0b482f119ee 0x1d0c2c787cb02f6)) (q (w 0x1d6c3b188e310be 0x1f5c4c5850b0ece 0x134c2c087db0066 0x11543ec83910c8e) (w 0x1f7c23387a1055a 0x3402d88b714da 0x8f41874033899e 0x191c32182910c1a)))) (q (q (q (w 0x3fc0e284d081ff 0x1d243a086bf10ce 0x15443ef850b0b3e 0x1f843eb84e3065a) (w 0xfe449280d11552 0x4dc0fc87db13a6 0xcc1e583d707a6 0x16c1c886430fb2)) (q (w 0x161c00b800d116e 0x1f5a006c00d0722 0x175c29085510a5e 0x186430e87db07ce) (w 0x7143ef84791a72 0x1f74006849d09aa 0x39c30640178fc2 0x1dcc35f88670526))) (q (q (w 0x114458280d10ef2 0x190c2bf832f0fb6 0x16c006849d0c8e 0xce3f085d90fb2) (w 0xc6402785831069 0x16c0ef844b01a2 0x1f5c00684ab13a6 0x39e0b48c98809f)) (q (w 0x84c3e5817b0406 0x183428485b30b06 0x1df42a788e30eb6 0xf9c62e852f0eaa) (w 0x190c06a87db009e 0x135402d849d0c8e 0x1f842ec84ab13a6 0x1f5c26d800d095a))))) (q (q (q (q (w 0xc5c25680330fb2 0x3425589d30952 0xf9c577852e809f 0x148469485510fae) (w 0x1f7c23c861d0fb6 0x1f843ee849d009e 0xc5c3ec801709ce 0x12b425589d30952)) (q (w 0x3543eb4017801a 0x9244a78294809f 0xb3c3e587cf02f6 0x9fc3eb80d10b12) (w 0x2d74301852118da 0x18741f3848d0bae 0x7143ef8d390c32 0x1f74256864709aa))) (q (q (w 0x12ac18b89d300b6 0x3fe00b800d0952 0x5ec1498ad71259 0x1afc42f85890f96) (w 0x142c30687670eb6 0x16143eb857d0fb6 0x274c02d86470c86 0x176407f80170956)) (q (w 0x1f7400684ad0fc2 0x5ec0738204821b 0x27b2073c05b0c8e 0x5a42a7878b043a) (w 0x234c07381ad0a9a 0x5ec14986bb11ae 0x122c06885890f96 0x34a463687d709ca)))) (q (q (q (w 0x11e430e87db0a42 0x191c26a810d0fbe 0x12b43f0805b093a 0x12a4255831713a6) (w 0x5e07f8017001a 0xf24010816701d9 0x26fc22584030916 0x274c26a83170656)) (q (w 0x3425484ab0056 0x100417b4017802e 0x5c66780e7801a 0xa44052860c81ff) (w 0x1c8442f86bf0eb6 0x190c0e2850b14f2 0x1f2a052c05b0c8e 0x34e43ef410d93a2))) (q (q (w 0x136407f87db014a 0x34425782bf01ce 0x1f5c18c84ad03be 0xc5c4e98859065e) (w 0x100400684a90956 0x2c43d04017802e 0xd6c26384cb055a 0x29625484ab062e)) (q (w 0x16143ee84e70065 0x1afc4c087ca8067 0x1f6430687670b12 0xcc3eb80d50a16) (w 0x3443ef85d9014a 0x191c321889b0a32 0x16c3ee84c7093a 0x27dc3ed84ad0fc2))))))) (q (q (q (q (q (q (w 0x3425484ab062e 0x1ddc18b4033802e 0x12a425580170066 0x154460b4017801a) (w 0x183c3ae88f10c52 0x1e842c382ad0fb2 0x127432184551482 0x235425687e100b6)) (q (w 0xce00b800d0956 0x1352052c0170199 0x235400688c3038a 0x154450640b1802e) (w 0x161c30687d90eba 0x127432187d70a16 0x12b43d687e111aa 0x162c00b87db001a))) (q (q (w 0x1eb401980a50162 0x5c00688d5095a 0x2d745e980fa819b 0x142424e86190bae) (w 0x18742c387d90aa2 0x275c23c87db11aa 0x12ac18b80cd0fbe 0x12b400b87e10952)) (q (w 0x15405840cd801a 0x16c00684ab055a 0x262c32985ce80ab 0x1f6c2c587d709c6) (w 0x2b42c385d70b02 0x191c22a8a410066 0x3425588d500b6 0x5c3ef8055019a)))) (q (q (q (w 0x2c600b87e48067 0x1b7443c84350fa5 0xc642c787cb02f6 0x15446a805b0c86) (w 0x5c3ed87d70a16 0x9cc0bd894680ab 0x163c03484d50f96 0x2a4c24580550792)) (q (w 0x2c43eb84e30a16 0x191c32187d90aa2 0x12b43f0805b0952 0x33446a800d1186) (w 0x2943ed80330fbe 0x5c46a8587002e 0x34255833d0067 0x191c34f89ec80ab))) (q (q (w 0x275c13984d4814b 0x12ac01985811186 0x23542c787cb001a 0x122c1e440b1802e) (w 0x2942eb80690b9a 0x1f2c0bd80b101f6 0x15428483530b1e 0x16043ed855109c6)) (q (w 0x1f8402d849d0fb2 0x275c2c587d7095a 0x12ac18b80cd0066 0x235400688c30952) (w 0x5c46a8587002e 0x13a019c20f002f 0x1f6401987db0b16 0x1f843ee87df093a))))) (q (q (q (q (w 0x22dc1c880cb1192 0x632027c017001a 0x25b2027c04f002e 0x16c15687a1034a) (w 0x296321895a80ab 0x8f42d089e7051d 0x175c0b485cf05e2 0x191c32181c5014a)) (q (w 0x142c027800d093a 0x154402d817b0fbe 0xab40ca40a58fb6 0x135422a84670f42) (w 0x16c45b8643014a 0x29600b87df0fb6 0x5a43d082f10cc5 0x26fc46280d1118e))) (q (q (w 0x2943f088c908c6 0x163c3eb84e30f96 0x3401987db0b16 0x22dc3ef805b0722) (w 0x1e0a019c0170fb2 0x167c11e874900aa 0x1f5c271850b0ba6 0x3443f08aa90aa2)) (q (w 0x1f6c1fc842b0852 0x4dc0fc869b118a 0x131c1eb83d907aa 0xcc1e583d30996) (w 0x3432386430fb2 0x13c3ef805b0722 0xe442c38017116e 0x2b3c30c4033802e)))) (q (q (q (w 0x5ec1398202809f 0x13d202ac05b0c8e 0x1a41e4831913de 0xe74471885f00aa) (w 0x18a418b87790eda 0x15442eb842902f6 0x1f6c30c87d70f96 0x1f642c0858b0b1e)) (q (w 0x16c1c8849d0c86 0xcc45b846509aa 0x5c00688c90fc2 0x15600b83910b0e) (w 0x16e0ad869119bd 0x841e48587070d 0x26fc02d80ed000a 0xc441958b951772))) (q (q (w 0x3401584d500aa 0x22dc01984650722 0x307c09b402b802e 0xe4401984650056) (w 0x360068017116e 0x2a3200bc0730aad 0x11745c989d30802 0xc541fe8a348057)) (q (w 0x15622c87a48067 0x216202dc48b099d 0x31469040a598ae 0x2a52058c1010206) (w 0x3162328a6307f2 0x2142065c34f0895 0x213a066c64f0c96 0x1f5206ac64b0c9a)))))) (q (q (q (q (q (w 0x3ee1f380e78f0a 0x341b6871112e5 0x192c16d89e081ff 0x20743dc8d3b036e) (w 0x4060068817103e 0x3408f82db12e5 0x1ed415689568207 0x47600687c70f3e)) (q (w 0x1dba098c36d0205 0x12441987bd0aa2 0x26e20a1c00d01aa 0x1db42a084c3056e) (w 0x223c43989990e16 0x154432680490efe 0x34d407b4149801a 0x3fa07bc00d0092))) (q (q (w 0x40c3d940ff836e 0x3da081c36d036e 0x1f0442482db0c96 0x1eca081c7110206) (w 0x1c3433487d90d66 0x15fc53383e70906 0x1f2c24e8cdf0e22 0x1f843ea800d0b06)) (q (w 0x584458417d8afa 0x8120bec17d0d5a 0x636006817b0d4a 0x5220cacb6b0ee1) (w 0x5263ed87d906da 0x3de16d811f01ed 0x52624e81490fa1 0x1f6a0ccc7d502fa)))) (q (q (q (w 0x3dc3d941b382fa 0x7160be80d5093a 0x8842f28b0d02d5 0x169432d83670aba) (w 0x48428580710b3e 0x1f443e6878b0246 0xf9c24184810fae 0xcfc1f0834f0896)) (q (w 0x1cf43ad87db0d5a 0x223c43987050dde 0x13541e585851496 0x12424e81c502c2) (w 0x5f406a80150332 0x1c63ea87df001a 0x1c4454a88bf0c31 0x486006849d19be))) (q (q (w 0x48e0be85850291 0x4820a4c1611745 0x48603881231846 0x584356851909a9) (w 0xc32038c0710242 0x19340d941218cca 0x1c63f087d500e2 0x1f2a066c0cd10ad)) (q (w 0x50a081c58d0206 0x40408188310afe 0x1f2c232849d0b0a 0x3da080c0710b1a) (w 0x204c40e87b90c96 0x1f042ac8e028207 0x160c2be870f0f96 0x183c3e185e70bca))))) (q (q (q (q (w 0x26843ad82ad0a16 0x1efc3cf87b5023a 0x3dc52588730f8e 0x4760068049002a) (w 0x25fc3e381311091 0x35432585830afa 0x40e08182b3023a 0x21f42be85591061)) (q (w 0x179428985111066 0x18b43088de30bce 0x23c43ad82ad17de 0x5452588730fe6) (w 0x1ef4417864b05b6 0xe2408188370f52 0x119c2bc89d30202 0x1154024849d08ca))) (q (q (w 0x1f62038c00d00e2 0x15444cf41019602 0x4761b68a3c8207 0x1f82091c7db0fb2) (w 0xf8426a407180e2 0xf840b284d48263 0x59619884608287 0x113461e80b90ba9)) (q (w 0x406006810082fb 0x32606480e10215 0x28ba085c0eb0d31 0x6dc16041998e22) (w 0x6ce38686690fb2 0x1f5400687110906 0x173c2e6823d07ce 0x160c3e5857f09c6)))) (q (q (q (w 0x38413141c5893a 0x1c2070c44d0ba2 0x6dc39741cf9192 0x2074327881883cb) (w 0x2124327884483e7 0x20dc3278832841b 0x17440708a52841f 0x662070c44d14c2)) (q (w 0x6663ea800d0092 0xf9c0cc864f0fbd 0x368c15987db01c2 0x85e39384e281c3) (w 0x88618983110b9a 0x19a415d82d518f9 0x127438881010e1a 0x7943e542298622))) (q (q (w 0x8de2e789f509b2 0x83c11b823d0451 0x7cc106822107ce 0x7140e780e1002a) (w 0x3860068071093a 0x38607084bd00e1 0xdb40f282150fad 0x1bb43ec87d1036e)) (q (w 0x120c386870911c6 0x3464c80490e22 0x16cc69483e70faa 0x22c40b48173045e) (w 0x15fc33981cf13ee 0x17cc24e85830f96 0x3842fa89f30c62 0x85c0be41c580e2))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c32787da83cb 0x7941f38199042b 0x520f2c3110566 0x7140e781e5042a) (w 0x1c407085f3093a 0x8bc2d940e1801a 0x1c425e80e0838b 0x175c05c85d081c3)) (q (w 0x5a40b3806719d2 0x1c9c1a784d502a6 0x4c2033c44d0896 0xf9c0cc413182d2) (w 0x12d4464821500ce 0x16243e5849d0972 0x12f403880e10afa 0x15f410a406780e2))) (q (q (w 0x38403380150333 0x4043e84067801a 0x40638882ba81c3 0x19e038869100cd) (w 0x7120e7c4631191 0x73c03341e58ada 0x1c443e2406780e2 0x138c291861680e3)) (q (w 0x136408e421782e6 0x26842eb8a90823b 0xdb45258a4f1462 0x8a603387ce8443) (w 0x173211bc4211531 0x88208ec3e7023a 0x192c3ef4221801a 0x17c3f080e7049f)))) (q (q (q (w 0x93e12787e084d3 0x8dc54983e704d1 0x337c24e857f199e 0x112c2818b1884d3) (w 0x23f43f080d501f6 0x3ee2c6849d0992 0x1f42066c0d50199 0x1f843ec87db0442)) (q (w 0x177c07d8cd9019a 0x407340d5893a 0x8dc54983e70fc2 0x33406a806b09c6) (w 0x8a466f849d04d2 0x942000c7d5001a 0x144413880a90bca 0x255c4d688770526))) (q (q (w 0x20f43fc82ad02f6 0x1afc22a884f0f5e 0x378a054c00d0d16 0x1e9440a87f1055a) (w 0x18ba06ac00d103a 0x17945f0869d15f6 0x1efc28a85170bce 0x1db46f1895710ee)) (q (w 0x1eaa07dc00d10e6 0x3462110c2ad12f2 0x8cc3fa878d079e 0x1d8426c81730442) (w 0x88600682130f02 0x8842a682c30b9d 0xc2450489f305c6 0x336424e80fb061a))))) (q (q (q (q (w 0x16242da80a901aa 0xe32054c45519b2 0x3406688730e7a 0x1f7c05487e081ab) (w 0x19c06a8cd108ce 0x162447e87cb0712 0x1ac25f839d074e 0x19c3e7800d019a)) (q (w 0x161466f857d046e 0x149c6b040018002 0x6b40f7406b8c3a 0x5ec293820502e6) (w 0x6543eb87cd0b66 0x38438688e300be 0x1ac3ea84e31812 0x5a43e58c990f9e))) (q (q (w 0xea454a83e70b06 0x12fc668857f074e 0x19c24e80c513ee 0x17e000846519be) (w 0xbcc67481ad174d 0x38426183e7022a 0xeea035c00d0086 0x1ac38486ed093e)) (q (w 0x3464c87db06da 0x1f3c07e87d10fb2 0x11942c687cb0faa 0x1f6a035c16702d2) (w 0x1f8407380a98c9a 0x17241f382ff06a2 0x33440358619152a 0x19c24e805f065a)))) (q (q (q (w 0x17e000846519be 0x5ec3c6406b8afa 0x3468840c58f2a 0x1f84326804301ab) (w 0x4cc16782d50fb6 0x17142a687cf0396 0x1ac30c85d70b92 0x10145d484bf074e)) (q (w 0x17c2c28a95046e 0x127466f800108ca 0x24d4674400180ce 0x19e00686a480bf) (w 0xa72035c3e71515 0x48c3f040e1955e 0xb441b081d081f7 0x436c822881fb))) (q (q (w 0x108421489108003 0x20f40bd87f88247 0x7be16a8308832b 0x1752110c12102e5) (w 0x35a4005425180be 0x172434082cf038e 0x2fda134c2e9080a 0x9be4e8886b11ee)) (q (w 0xba466b8bcf16f5 0x9ce006887284e3 0xb3a13ac8c90001 0x3b42e482899ad2) (w 0x141a145c2e904e2 0x63c5e783590b8a 0x5940d2830b09aa 0x1144202828b02ce)))))) (q (q (q (q (q (w 0xcbc2c6857f0e4e 0xba418889d30626 0x1a142d58bf682cb 0xba43898680831f) (w 0xa2c2e4818e8517 0x22c40b38251080a 0x594271831113a6 0x9c41348250831f)) (q (w 0x59c0d288f884a3 0x21ac0c7859104a2 0xc444e9816509c6 0x596000822904ea) (w 0x1aa20c7c00d145d 0xbc40bd850b093e 0x8543ef87d70fb6 0xba43e883090f9a))) (q (q (w 0x16243e58c990afa 0x161446481cf0262 0x12f4000822902ca 0x341c3ec41658002) (w 0x596021816484a3 0x1a141d3845f0d21 0x40b285ed0452 0x25c085890e82cb)) (q (w 0x27cc46481cf16ee 0x25a085c1290072 0x3692028cb7700a2 0x73c27185031446) (w 0x97434088a30216 0x8a400082e900a2 0x16142a5405182ca 0x97434081c90afa)))) (q (q (q (w 0x594000822900a2 0x2444070869080a3 0x14411485ed04ba 0xa7a000c00102ca) (w 0x1460008a67046e 0x25e0ea86c10dbd 0x10e2070c1890545 0x34242410b801a)) (q (w 0x59600684828253 0x10fa0c4c00d0901 0x3422041c9801a 0x756006843a839f) (w 0xeea114c00d0911 0x341de4237801a 0x9d600683b884d3 0x1bea151c00d077d))) (q (q (w 0x3451642b5801a 0xb5e0068a5c856f 0x21da170c00d14bd 0x3434542f3801a) (w 0xbfe006878085ef 0x223a187c00d1495 0x343244329801a 0xcc6006876a865b)) (q (w 0x296a19bc00d1435 0x3451b4341801a 0xd9e0068e0686a3 0x1c6a1b8c00d17c5) (w 0x3409f4375801a 0xe360068b5a827f 0x37a1c8c00d0e49 0x343c440df801a))))) (q (q (q (q (w 0xeae006896e873b 0x295a1d8c00d0efd 0x344d543b5801a 0xeee00687588773) (w 0x23821dec00d0e95 0x345fd43bf801a 0xf1600689e08787 0x378a1e9c00d1b09)) (q (w 0x3452743df801a 0xfee0068df887e3 0x255a209c00d0ded 0x3400a4417801a) (w 0x106e00684c0802b 0x142006c00d1a31 0x2f44268442b93be 0x1b0a216c16708ee))) (q (q (w 0x1bfc0e44431823e 0x10d666785cc8867 0x98a056c0ad0f99 0xc1c13d817305ca) (w 0x10de30b85270b5e 0x1bf437682a30fa1 0x1f4c093810b0873 0x32640f583ad06ca)) (q (w 0x16bc5158173060e 0x27dc4eb85270b4e 0x1f2c21b82550c2e 0x3042bf85810b06) (w 0x10d41f38ccf0b9e 0x3ba0f5c46508aa 0x6ac0c98dd11376 0x14ec6634035806a)))) (q (q (q (w 0x814376887f0546 0x72415a817b0dfa 0xd405380ad0f9a 0xc1c2b782fd02e6) (w 0x1f643eb87d10b66 0x326427186450ee2 0x64e2b781c4806b 0x160c2f881270069)) (q (w 0x28ac0b087d30b02 0x275c59785830f96 0x119422a857f13ee 0x184c2398b7908ee) (w 0x2ac201ac57d03d6 0xd468641c58daa 0xd423684ce806b 0xd423685ef0c2a))) (q (q (w 0x58448d40358fba 0x1f6407f87ce83d7 0xb5463587d10faa 0x71411781eb060e) (w 0x22443e589df0002 0x16042be8ccf0b06 0xd424e8d0908f2 0x28240b940ff8fba)) (q (w 0x22bc55885f1038b 0x119423687dd199e 0x270c01a80ff0992 0xd601a80ff08e6) (w 0x3fe5a5847913bd 0x3434267831515cd 0xad20f5c57d0b02 0x2b43e788b3024e))))))) (q (q (q (q (q (q (w 0x9fc5218de50fa6 0x84c182861717ae 0x19540c985b303a2 0x64e3e58c9908aa) (w 0x35b215ac4390391 0x10d66b08a7104f6 0x10d405681270569 0xc1c3e985b51bb2)) (q (w 0x28464c81930b5e 0xe7c1bc83db1456 0x11945958b3f06ca 0x3fc0f5845508da) (w 0x15fc2c1842d0f96 0xd42da85810afa 0x2bac4ce40ff8caa 0x73c3e687cf07ce))) (q (q (w 0x1bc4375866911b6 0x133a0c9c321193a 0xc9c32e41eb9a16 0xd0c6fa86db0fae) (w 0x3440ea81cf08aa 0x31c11e87cd053a 0xaec4ce805900ba 0x236c0a38c93028a)) (q (w 0x1c3438386870cd2 0x1c4425182db06e2 0x1f843d087cf07de 0x19543ea878b0f66) (w 0x5a40b3816102a6 0x1f4c063c0ff006a 0x34342c08050828b 0x187430c851f0846)))) (q (q (q (w 0x1194226846508f2 0x29b2028c0ff028a 0x103c21084230c2a 0x3fc55780bb0822) (w 0x14602880350b6a 0x112c23c857f0675 0x116c06387d314c2 0x1462c08051018e)) (q (w 0x3bc0b982e30731 0xfcc14e829b0156 0x290a063cc6b1bb2 0x16bc30b857d03a2) (w 0x16d46ec8173060e 0x240288c6b006a 0x58414480511206 0x185a07fc05101fe))) (q (q (w 0x3fc0b9827f0b5e 0x37640288c6b060e 0x376460580350b6a 0x160c02880350b6a) (w 0x2a605487e080a3 0x186207fc21d00f1 0xba407841459a5a 0xa2624e89b8828f)) (q (w 0x3ba15acd2d1391 0xa8219dc0050012 0x114430e8353151e 0x104630e80148687) (w 0xeea216c8f1061d 0x6dc19b44358086 0x10e61b5808e886f 0xe9204cc25b0131))))) (q (q (q (q (w 0xa2221dc12d0176 0x11ec539428985aa 0xf242c38cc2887b 0xfbc0c7443f8996) (w 0x6ee0dd88a48883 0x2122221c6cf0fbd 0x2a1c267444789b6 0x15fc533842b1a1a)) (q (w 0x12b459f444d8b02 0x117656c810a88a7 0x2292230c4f909c5 0x22c45d8446995f2) (w 0x15ac2b18a3488f3 0xa7e14f84088903 0x73a0b2caf902c9 0x128c07b440987de))) (q (q (w 0x120e326881e81ef 0xc3a242c6ff039d 0xb8c474448798ca 0x12460b08c048913) (w 0x55a24ac66b0659 0xb42252c2810d5a 0x266419644b185ce 0x24e5fc80928983)) (q (w 0x1544326827314a1 0x137606082668987 0x4da0a1c4750285 0x139e267863d0bee) (w 0x28ac0198a0b062d 0xa52279c75702d2 0x335a27cc11515ee 0x18ea27dc1710bf2)))) (q (q (q (w 0x1292175c2eb1486 0x1bbc19444a582b6 0x12561b684948a07 0xb3c2ea87b105d9) (w 0x14460b380ac85db 0x15f46678dab0781 0x8a212cc25902e2 0x1f643ee83ef06da)) (q (w 0x1342289c7d10faa 0x140c36b451593be 0x232426483628a2f 0x10cc19443638996) (w 0x33228fc3210867 0x14b626984bd1746 0xb3a015c4630055 0xba44db84970d62))) (q (q (w 0x340c24b452f895a 0x2f9c5c545338926 0xb7c33645378ace 0x119421542df85ba) (w 0x10c06f453b94da 0x130626085428a83 0x5d42a5c0670405 0x7b431b8a3a8aaf)) (q (w 0xc24078830c8abb 0x15a6326832881e3 0x7240e7841507e9 0x11bc23a8b9287eb) (w 0x11944ee80ee8adf 0x842bacbd70ae3 0x15e608c81a30542 0x1ec2c78d27099d)))))) (q (q (q (q (q (w 0x21c1e38a6c80f7 0x840b3816901de 0x13c5b18aa700f6 0x4840d3852b17ee) (w 0x96c12e8dd916be 0x3ba027c61d0042 0x32bc42d8aa914ca 0x20c043804b163a)) (q (w 0xb9463581e1012a 0x13c0b98b7b1732 0x94c12d825d0c32 0x12c503404f8042) (w 0x2e640f080950106 0x84129817316f6 0x20c0258b1c80f7 0x15d45fb809510c6))) (q (q (w 0x96c010804f04a6 0x2fdc2bc404b84ba 0x13c03d804b044e 0x12e129825b04ba) (w 0x14c4189835d1b01 0x13e129825d0232 0x1f743e98bb50fa9 0x1e2a03dc2ff11b6)) (q (w 0xfea041c7db193e 0x107c30c40879956 0x842189ccaf081a 0xd8a1e3c8f71942) (w 0x151c4ae863f034e 0x15da07ecb1d01fa 0x124c1cf81e90a8a 0x1bfc2b443638c7e)))) (q (q (q (w 0x1f543ed87e1176a 0x103622a87dd0fa6 0x1ecc25189831501 0x161c3ea87db0fc2) (w 0x7ac2eb83cb1a4e 0xb9c206861916c6 0x277c24b42e782d2 0x142429582e7081b)) (q (w 0x46418982c50a46 0x2fdc183830d02e6 0x3ac06380d116f6 0x96c129804301c6) (w 0x1f42173c25d0b96 0x1f843c587d90756 0x13c2c585850fb6 0x38c07580c703fa))) (q (q (w 0x84c12e85cb0086 0xd8a189c2e7012a 0xc4c50f84ad134e 0x3ac12e80c704b6) (w 0xb9c0a385cb01c6 0x7f41b08172818f 0x584063813301fa 0xf1c17381470612)) (q (w 0xa5c129825b04ba 0x172c014801d0046 0x2acc0af8c62803b 0xc8420440c78d5a) (w 0x23145e68bc481c7 0x12e41778c8481d7 0x149c635817281fb 0x195412e82530232))))) (q (q (q (q (w 0xb9e211840e828f 0x94c02583c70f95 0x72c21c404b852e 0x3bc09a8a6c8627) (w 0x247c1838095026b 0x17ac18a8cf5028e 0x7400285750c32 0x25612e825b04a6)) (q (w 0xe8c536891f01dd 0x51c00281cb15b6 0x96c00e80950c7e 0x119469c8a7486c3) (w 0x4bc173891f01de 0x18fc2fb836105a2 0x1412d825d0c7a 0x1642173c095003a))) (q (q (w 0x187431885210626 0x12f446484730c32 0x7412e809505ce 0x25602581f1028e) (w 0x31bc173c5710c31 0xdec0474361800a 0x2d7c2958591062e 0x3c40b4813486c7)) (q (w 0x18642f58315123e 0xd8400282530aea 0x96c00e8147012a 0x11b45c3413584ba) (w 0x123c1b1861c86c3 0x81c1b082e70c66 0x25416182c5026a 0x96c12e804b03e2)))) (q (q (q (w 0x12e0a3801d000a 0x7ac657871d01dd 0x14173848f123e 0x97412d801d0096) (w 0x162c027409584a6 0x46404a8307034e 0x94c025814704ba 0x232425680f2812b)) (q (w 0x123c48f84e701de 0x96c12e809505d2 0x76025801d000a 0x4941508b6517bd) (w 0x74129825d02e6 0x2562448d408097 0xfac0e583990015 0x2540b9893705c6))) (q (q (w 0x6845c18d4281df 0x4960b48a1281e7 0x3c209ac0d90391 0x10fa078c30905d2) (w 0x291c0c88abd0046 0x3c42c58a0710b6 0x1ea0c8cb7b02da 0x378405b80bb092e)) (q (w 0x119426482fd091e 0x68c208845502c2 0x291c538830d02da 0x542c58a051bca) (w 0x1ee14b802701a2 0xc346df81e71629 0x72e14d8a450612 0x2f3a0f5c08d06aa)))))))) (q (q (q (q (q (w 0x132455a42078bda 0x260c3d9853305b6 0x1f3c12dc7db0f6e 0x2abc6ad88ce86c7) (w 0x18641738d650992 0x2e400a83631a3e 0x81c1b1c7e102c2 0x84c6d88d430b0e)) (q (w 0x7ac00a829b060e 0xd8a1bdc7cb00f6 0x356c24c436385e2 0xb9c2648139078f) (w 0xd8c2f686911bbe 0x540b0858b09c6 0xdec6df85870172 0x1f2c03d81eb0536))) (q (q (w 0x18b424e8c8686c7 0xee4425437b885a 0x197c2eb837b1022 0x36fc0d385870c2e) (w 0xc34570812105aa 0x8f40f583630612 0x1f2c00a807b0536 0x22f45e587d880f7)) (q (w 0x1f3c0f5c7310d42 0xdee0b4836385e2 0xdec18681a10dc9 0xdee11e817505aa) (w 0x1ecc0f582db0fc1 0xc2410981610f9e 0xbc40f54409860e 0x102413d837a83d7)))) (q (q (q (w 0x8f415081750f96 0x29221bdc07b053a 0x19c398440982c2 0x7ac16a83070426) (w 0xa7411e81750f96 0x264203dc07b0542 0x68457041eb82d2 0x1ec3e74411861a)) (q (w 0x1ee2c3837b03d6 0xc241868a450bd1 0x265403d87d086f7 0x7ac40f407b8086) (w 0x1802216c8190c9a 0x4940b4830d0b16 0x332092c07b085a 0x8b4183442d83d6))) (q (q (w 0xd541bd443985f2 0x1f2a092c08d024a 0xa7411e817506c6 0xc1c16a89130542) (w 0x10c15081830342 0x24cc03e4363824a 0x1a844d087d70fb2 0x1f4178873080fb)) (q (w 0x18c4eb83ad06ca 0x1194266833b0f9e 0x1f442c3810902da 0x187417d86350c66) (w 0x10441838cf11bc2 0x6840c381a30f96 0x49402181750306 0x356c468406386c6))))) (q (w 0x377c0498317091e 0xd74291858709c6 0x69c18382fb0d22 0x350c05c87d10cbe) (w 0x5bc1b180630536 0xc7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(1,12550668433),(6,38690090848697359413002288),(10,16644497536),(11,37783101309046414865981457),(12,130868802688602808906743815),(13,62870636630567371377090700),(14,1121499123834839191),(17,12282093703),(18,118211594018951),(21,9335169523211935883479),(24,134154512908402),(25,8966171583096624423118),(26,136905371951218),(27,1049431081818857606),(28,1099011914909311159),(30,1058466323049701515),(33,63),(35,102261762416683),(36,516155),(37,9298280512273448853676),(38,1139547609419604168),(39,623997044287575755326783643816),(40,136905372213377),(41,9187532511981139058898),(42,7600743172038122463310),(43,26901698881742490174849064),(45,986407079811612875),(47,7969961829223347151000),(48,11879653422),(49,76473745650140180089479246),(51,20335034430),(53,972895727079022663),(54,986407629835854027),(56,104580717400719211002290235),(60,1892398),(61,1080966177432272974),(63,113809252556943),(65,111230030490289986723242032),(67,76166496068300092482117649),(68,117659959230615),(71,1090000867967975594),(72,1094495120471548039),(74,842273747377684647),(75,37783396492986988307562525),(76,842273747041968275),(77,127005875388591),(80,73148129640485127041220768),(82,73450766923757856256327884),(83,133603213631623),(84,16913399937),(85,842273747176317063),(86,117659959230487),(87,126033542186047456325828627),(88,381130874163315303672878127829024814317585),(95,64684468167423723425685638),(98,8486322008206566809616),(99,136902620717201),(100,65289927079803932852248712),(101,972895731106586825),(102,138555110064257),(103,12483674175),(106,4722929496600915460156),(107,8929291605748087439565),(111,4612231017210392854588),(112,7932924208295196278922),(113,103367400792108542871592982),(114,66499000725604620498452614),(115,70730204155683842242003006),(116,886430358055637240948099702882),(117,139104932716704),(119,56524034350026397706281094),(120,136901748514976),(121,5132066196407472253557359301238953),(123,8965694149300729634845),(124,102816418250920),(125,109417084915129649931706447),(126,139101979762861),(127,127001176711185),(128,11585257889863274291250),(129,896306371543924372040243961903),(130,128107668955304),(131,9335169527061702738093),(133,1540279456911474758),(134,1859630),(136,129205167038618),(140,1135044011537268916),(141,8634067138824709456011),(142,7342836464707931695615793362001999),(144,136903694557344),(145,1094496219781619895),(146,1080966177432412238),(147,126457662332999),(148,1558296054712582170),(152,14497161361),(154,12617969311017995788313),(155,14228791503),(156,1121516718302814411),(158,129205167022126),(159,38689869460746876463071270),(160,16980459677),(161,13490135185),(162,1121515066753458342),(163,1121528810917257395),(164,16711811229),(165,1139544312092696783),(168,139104597401805),(171,132505916407961),(174,138549270642704),(178,1670886045396910106),(181,222104838832168),(187,9335142493367700218065),(190,73450582442805770187129014),(192,139104597188789),(196,1558296054712647754),(198,38689426536200734379425806),(199,4722780864068645797914),(200,338961451468489878458431121997735409303719),(201,2453380090100033872967423660764442704298033166),(202,8855473083357954695207),(203,6936818045462370459823),(204,16644923521),(205,114852675792889122365546525),(207,114362900807833),(210,14496899225),(217,12803094261906182365210),(220,32340684347767820887670790),(221,287236849089221411937397956634),(222,32038452888361113923944458),(226,12080971936),(228,1540279456911376406),(229,837770147146236049),(231,1540278906820018198),(234,1540279456911474710),(236,990912328303599755),(239,995413729243398294),(242,1139543212446843053),(245,2072721),(247,1310781),(249,1117024662808698958),(252,1094492920978464918),(254,1135044011536818345),(259,76473745663680669208248497),(262,1117024664687747178),(263,1117024663614005338),(266,16644964481),(267,9187577555674530742444),(268,14698545309),(272,1121515066552058016),(273,990912320115400731),(276,1558295504352788506),(280,132503232192657),(283,1504246261309063182),(287,17833685210871661313736710),(295,16913465473),(296,128657490829387),(300,1094507213153018030),(301,2776769487173485325334037532235937294116585519),(308,1504246261309030414),(311,139104529899695),(312,1139544862251368635),(313,27717009470),(314,1504246261309063238),(315,63140926257734053179022696360545189960),(316,1072091135083769661873400815641),(318,9335169523209788121261),(320,132504641339545),(324,14020520895449146466411),(325,9335034388832083738770),(326,1441945),(332,8486326528306989719699),(335,599232500292505204447992463560),(337,1504245711217672206),(343,139099832058001),(344,136353804386393),(346,9187564043223428407462),(347,4612231017210124419128),(348,1414163272303001642),(349,1414163272303001626),(350,1414163272302936090),(351,9298253506070055223452),(352,1414162721943142426),(357,846779545691775003),(363,4722645736836559159318),(364,139102919458976),(367,1747465378990456861),(368,38690090731581227435180057),(371,1121530457768476806),(373,1139540460647653546),(374,601707171555927807610074914994),(376,131951059410991),(377,4722911482202137542712),(379,28992077886),(383,28186771518),(384,13355924648408021327914),(391,27918336062),(393,599234314308446429700265574539),(398,139104060399803),(399,5132063721132225748181771768725648),(404,28723642430),(406,28455206974),(408,38690090862199362336251929),(409,1040450275608486038),(411,576493191252230170),(413,117657945956491),(414,16712007884),(416,7708172398800220013494626989596701),(417,75264487744112722691154070),(419,316949223900415307494430392345),(420,63145794036037720617211347521329856569),(421,626472622208523650349258932396),(422,842273747780362407),(424,38690238400125353480118301),(426,1318928),(431,139102718132424),(432,16980582613),(435,27717009467),(437,8154375214670621786268),(439,136903627784342),(440,12765561280206010277917),(442,4612194984016132833342),(449,73148720008353628869181578),(454,4722888963654916128830),(456,198094285300995605387404460046),(457,73450914547251691101208776),(459,198465338834984),(460,103366643605651),(462,576493741612089370),(464,14832836817),(466,8634062630277010899082),(469,37783101309046415067316241),(472,233104854622267),(474,63145347830456800377835441619514777626),(476,4722848401019082522671),(477,4612194984014522073136),(478,4722645732437975711782),(479,4722830383871055749134),(480,8633923006042299809964),(481,255041945181199821217651351566),(482,576493741612023834),(483,8117553791813754781831),(486,12550840480),(488,136349643120727),(489,4722884429816101527578),(494,14228791441),(495,38690090848697359949873208),(500,34759827421229969580310534),(501,1053945129424298158),(504,38690238436166247341850686),(505,842273747646120104),(506,846853145309220564801958363154),(509,38689795660246588066226193),(516,2072733),(518,120410617741466),(520,1080959579289026704),(521,846820508149126327687409426454),(523,4722911475605067776056),(524,626472622208523650349258932401),(525,846824135369716858559388114966),(526,1035942827086372998),(533,8486497688185728516296),(534,136355549159553),(536,264946673683342639256731623438),(537,4722762847470307754006),(538,563012083009585200),(539,4722848400468722704410),(540,16979959953),(541,70730241049204429214081162),(542,74962145536684829408034968),(544,38689869393186286123597850),(545,139104395559032),(547,9150638968851158327395),(550,1121528812863676616),(553,626470808524551736640463814860),(555,11437499272096421175318),(557,16711884886),(558,35063091961362347096424518),(559,136903762043084),(560,15705383139),(564,104878595014158172287361079),(565,100063276130355),(568,136903761952921),(572,139104395919520),(575,9335151511560124752044),(576,76473450488742895968469198),(577,1135020364452995150),(578,1932092074401251350),(579,4722888963653842223154),(583,1121515614361501830),(584,1482909),(586,38689611206323248063561770),(591,88518270001231),(592,1139543212648259771),(594,16174522521),(600,102815746990234),(608,4722848421910810181674),(609,4612208498113751007292),(610,9187564020133684224177),(622,1089987120515678387),(624,9335174031210683621558),(633,1094503367077224593),(636,767579650769819194992057606166),(637,9335174029561348718773),(641,22482518078),(642,139100301942944),(648,117659959304215),(649,104581012674759272432328730),(650,120411020394656),(651,316944992623171196288982704190),(652,16711819465),(653,1139513522210095258),(655,38689426653311919024750614),(662,1080978270516912257),(663,1139547059864952986),(665,8117553796211801292946),(667,76473524266702093262626986),(668,16174768288),(669,9187514494833112236232),(672,563016481593065532),(676,130305953980587),(677,4722645732437975678990),(683,6161789015459375734798),(685,37783101318056363772248104),(686,130307833176253),(687,16174776500),(692,235303877877822),(695,9335169527061300322457),(701,596725788804996018383469862974),(728,130307833077937),(757,9298262511619103187123),(765,1139543212648267963),(768,1035928531555983534),(772,124525262923408076350095440),(778,1121530463808848081),(787,8486430115490425069607),(808,213856219643910),(810,16980582641),(812,32644945066125572801159182),(813,222652312666118),(814,224851335921670),(815,139104933011688),(819,2810167),(820,3547451),(822,213308745809960),(823,8486484121854260568154),(824,102266795712559),(825,16174776489),(826,3514641),(829,1310769),(830,3514649),(832,139100771729578),(833,1099011914909573335),(834,139104597409979),(836,111829881547431942942285874),(838,3187043),(839,17531343052985563827470346),(840,139104933011672),(841,132503769088172),(842,1094495670428688586),(843,218258695880776),(854,14832697501),(856,136355885244595),(863,3547447),(864,3121467),(865,32340979549718945017839630),(868,2842939),(869,13208332681418425950255),(872,118761216123083),(873,319423290368873197568212156442),(877,224306009833544),(881,119857236893723),(886,3481935),(887,3514703),(889,3187027),(890,70729097265501268822294696),(892,8633913996085943459883),(895,3514711),(897,11437499272096421175334),(898,3416411),(901,3514715),(904,85768014356507),(906,195164521971718),(913,16980025504),(924,37480832969660159670714408),(929,3481969),(930,1053958323832209555),(935,3449203),(937,1094495120403939478),(939,14765645969),(943,8486466127797655748697),(944,3449191),(952,16174710961),(955,1094495120404390089),(957,100949475365900790123339790),(963,284757342233196325944452268046),(968,599232500034115663481835536518),(984,133605830647955),(1052,6774938895399978805198602399047727),(1070,968358042658816138),(1072,2941231),(1074,9187460452737296728210),(1075,3449209),(1078,3383599),(1079,13872496542763753201752),(1080,83022926962826),(1087,3481959),(1088,132505177284623),(1091,119311240405195),(1093,91277699689437103546294314),(1096,133605831188693),(1099,1094477525801844870),(1103,93694038682141518159069203),(1106,111829918476942290041921591),(1107,132505648357536),(1111,16174620832),(1112,132505648308384),(1114,3449143),(1118,3416379),(1120,1135009372759654556),(1121,121510733422799),(1122,139102718124192),(1123,16980238489),(1124,16980353224),(1126,139102986281120),(1129,3481903),(1132,9335038908926667669664),(1133,3449175),(1134,133605831123122),(1135,972895731106570400),(1137,3547439),(1138,1080963428049485968),(1139,2810191),(1141,96218878574749),(1142,139099966382240),(1145,1121529912374952103),(1146,98967926202540),(1150,12215238719),(1151,12550815917),(1152,139100771729562),(1154,842269349062525062),(1156,1974350),(1157,1139547611231699122),(1158,626468692609219500911581560987),(1160,1099011913835569335),(1161,1925198),(1163,9003105606939359002838),(1164,16711418009),(1166,139104395567264),(1167,2039961),(1168,103916131229862),(1169,11745435808),(1171,64685131804301781553561614),(1172,990912328639307915),(1173,8929260079443331440723),(1174,13208413754460270542886),(1175,1540241),(1176,128650578813027),(1177,133056611278947),(1179,102816619602090),(1181,15680308985534809243696),(1185,9335151511563212128465),(1186,8929070911221921120426),(1190,12617900201),(1196,124806113878154),(1198,98967926169768),(1199,9335151511563212128460),(1201,8633918497494601515146),(1203,1918659564040838266886),(1204,138555109056627),(1205,3416435),(1208,116010758881427),(1210,981902380739748023),(1211,13651153631026661179442),(1213,9297996781648163995804),(1217,131957099831405),(1222,139102985822269),(1224,16979853457),(1227,990912328639144083),(1228,3481963),(1229,9335169527061367455956),(1230,11585073225236054728730),(1231,109411771653779054783848495),(1232,3416427),(1233,139104060145781),(1234,851282596369686674),(1235,1103514963975757970),(1236,139102985756733),(1240,120411020452000),(1241,132505916866767),(1242,16174546990),(1243,139104597278907),(1244,14020088508102268911676),(1245,133605830877331),(1247,118211393167510),(1250,1914089222441812010),(1251,118211594215559),(1255,972895731106144403),(1257,14564384972),(1259,16711885004),(1261,118211191816342),(1262,16712106137),(1263,14832853192),(1265,103366174040236),(1272,1135043461982617789),(1274,134156727500975),(1275,16174973137),(1276,1974374),(1278,14497194144),(1283,102815948423322),(1284,1417376),(1285,14765596832),(1288,8855486591412219510928),(1290,136904768463029),(1291,119310837670039),(1292,1094495120471548054),(1295,139104597270716),(1298,120410617782426),(1300,1094498968359362743),(1301,14765629585),(1305,8966135553199758000274),(1306,8634067138824709456076),(1308,1080982672120594589),(1310,13356005721448725102666),(1311,12617752729),(1314,11342708881),(1315,1035925232752582790),(1318,12081045550),(1328,118761685926023),(1330,1540249),(1331,8486475169637500305608),(1333,16712106199),(1334,136903963369680),(1336,1035928531555958952),(1337,15906570445),(1339,792729753094307879),(1340,13208413754460270772294),(1341,119311039062169),(1342,1121529913046130869),(1344,37783212016548400826384464),(1345,950361788171845811),(1348,1139547611231781084),(1350,129207314825421),(1351,1080992019110232231),(1353,9298276039463033012434),(1355,9335169527060226113689),(1359,132503232192680),(1364,1040450275608510671),(1366,11437765008663691845682),(1367,119861331779735),(1368,9003105606939157643476),(1369,13758603409),(1371,120960776306895),(1373,1121524415823511724),(1374,139104060407995),(1379,11812470845),(1381,136905372696736),(1382,1318940),(1384,1925166),(1386,13355929156955920621615),(1389,1080994218401956011),(1390,1080981022718935184),(1391,94569275588765),(1392,1080959579356135568),(1400,102816619552918),(1401,1139547611231649980),(1409,1139545412208001192),(1412,8929206035155875692742),(1413,132503768924305),(1416,1139544311555612853),(1417,8892321555856643178700),(1419,118207567044679),(1422,139100771664026),(1424,1089975025887764626),(1425,8929066404872709161106),(1427,1058449279075721355),(1429,8929215044004330766538),(1431,132505916833952),(1432,73148129640483477639479442),(1433,15975398314778928013338),(1436,70729097265498520244568235),(1437,132505916858528),(1438,599233709255209296722970951818),(1439,599233709292125307270466224332),(1442,16174547089),(1443,1139544862318362829),(1444,120960977551443),(1445,136904030511321),(1447,9335174029561080225960),(1449,1139547609687875765),(1450,626471715514145429128184512692),(1451,1121528812058255520),(1452,136903157973152),(1455,136904701575337),(1457,623997044361407791259610415304),(1459,8966153550553756868782),(1460,102816485367922),(1461,136905506881717),(1462,1094498968963309715),(1463,130306826453197),(1464,9335174031209609765079),(1466,1121517817142968477),(1467,1094478076094898330),(1469,12550799533),(1470,8966153550553756844200),(1471,819738705199775883),(1473,9335174031211019157681),(1476,9187564044322335940742),(1479,8929215044004330725581),(1480,13651153627726985224245),(1484,12550791341),(1485,16980091048),(1486,16979796113),(1487,13208413748962376736809),(1488,111230362982043276836438077),(1489,136903157612701),(1490,16980074656),(1491,1094477525197996179),(1492,121510196502728),(1495,9335169527061703000269),(1498,12618090910408166268950),(1499,8929066404873044705419),(1501,1089998668676251814),(1503,1121529362820833482),(1505,139104932790453),(1506,139104932724896),(1507,1139544311153000629),(1508,1139544312226742453),(1509,11585037196439035723823),(1510,136903761993935),(1511,9335151511563211866289),(1512,9298280542512569057440),(1513,1540145),(1514,103916399591592),(1517,12081045649),(1519,76171514204273412018692263),(1524,116009685147786),(1526,1058448728716075162),(1527,114852675792881974466011165),(1530,102816485294234),(1531,16980074672),(1535,120960977551507),(1537,1094478076094881962),(1538,12148015261),(1539,139102986313901),(1540,1121529913046163637),(1541,12685107368),(1542,103366643761299),(1544,94905289007702009469853725),(1545,120960239370393),(1546,1695790),(1550,11342708873),(1551,136904030486741),(1555,124258908258418),(1557,100062470725671),(1558,1103514961828012178),(1562,972895730300936330),(1563,15975159617400802197518),(1565,986407629500252314),(1567,8486470663288824971398),(1569,1094498968963571890),(1570,1094498968963571893),(1571,73450582456316567458594962),(1572,1117027411990913211),(1576,264937908971150434294726705166),(1578,267427389981714203185978359822),(1580,599232499111764944048062873734),(1584,8855274904080005603375),(1587,139103053684881),(1588,14765203601),(1589,16174768301),(1591,134706416558269),(1593,8670987648569556943002),(1597,1080994218401956017),(1599,12281339943),(1601,995414278797525149),(1603,1121517268058628256),(1606,1121524415823773900),(1608,15717511525130361974661126),(1611,79170139185167),(1612,113259361722383),(1614,12322888959833724805134),(1615,111225898279992691517685777),(1617,9187577560622870315190),(1620,129207314784410),(1621,16912490609),(1622,13577366650333306880080),(1625,76473487157030168680571050),(1627,134155586650226),(1629,8855504605810728960144),(1631,995415378779332754),(1634,12322906976431257542726),(1635,108202661326189092844003375),(1636,126451555590243),(1638,1139547609419579561),(1639,1974499),(1641,1139547611231781052),(1642,8486321992267675230262),(1643,9335151511563211866284),(1647,1135028616763613340),(1648,1135026966354985116),(1650,14765260889),(1652,7969961829223346929810),(1653,1892458),(1654,868454),(1655,1080992019110371495),(1656,1121530463741853863),(1657,76171514204273412018700455),(1659,13577348635934797389872),(1662,1974378),(1663,132495110955051),(1664,1974318),(1666,1139547610761617589),(1670,132505916866772),(1671,7505115550093248009750285254524978),(1674,76473745663672971553325268),(1675,139104395632815),(1677,134155586912370),(1678,15975961310911032246286),(1679,134704335896755),(1681,9298280542513306984598),(1683,1080981022584717456),(1685,16979984557),(1688,16979976365),(1689,113643749955257346237980728),(1691,139104932790386),(1694,1089998115900416169),(1697,1089973376687440038),(1698,1103511113872875695),(1702,990911229463224480),(1703,118211460300960),(1704,121510733488343),(1705,11275575449),(1706,11342651537),(1711,13208386729564038815782),(1713,16980025520),(1714,16712106188),(1716,119857237680263),(1717,13208337187767973437478),(1718,73148498426729119549341864),(1719,9298194954321929101383),(1721,103371053301484930229534799),(1722,9187577558970112794791),(1726,134702188298408),(1731,126447528566823),(1732,108202698242195238399959087),(1733,1094478076094881946),(1735,950362888019001491),(1737,136905507012789),(1738,108203104088588605979025455),(1739,139104463233197),(1740,111834936590322284357967927),(1741,132503769088160),(1743,1139547610560651453),(1745,1139544862251368629),(1750,11142887365099632590862),(1751,139099765014688),(1752,1080963428250927248),(1753,16174489745),(1755,16980517037),(1756,8855473044873370263623),(1765,9298276039463033053394),(1768,133603213631638),(1770,9298212957725321977899),(1772,136905439977641),(1773,1139513522344263830),(1774,139102986346675),(1775,9335174031210079535255),(1776,9335174031211019157671),(1778,1035931280670605486),(1780,76473561182727483963441355),(1782,120410953375858),(1787,1103513862249234576),(1789,623997044361407791257596911796),(1791,1080967276810059920),(1796,1139542659268198544),(1797,1053939631262097546),(1800,2596428235152164041324071425015822),(1804,132506586898503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1044183816105f9 0x5b40b781830342 0x193412d880a80fb 0x185c68f89130fc2) (w 0x253410981a70f96 0x5b40b082fd060e 0xa8414d80b902de 0x494031807b00fa)) (q (w 0x24e241881880fb 0x11b404981370a59 0x18c03e81211182 0x1ec10a816f00f6) (w 0x1f610a807a80c7 0x35b432f81050d21 0x4943e88e090b16 0x368a049c07d00c6))) (q (q (w 0x4260b981058bf2 0x18c04985891a62 0x33bc14d406380fa 0x1f612a8b6b1b26) (w 0x1f6c32680630fc1 0x2484184406380f6 0x18e2c0806280f7 0x1f62049c24f0029)) (q (w 0x6cc09441258cb2 0x18c3e841298e22 0x54325881c80c7 0xc342628a9e8367) (w 0x180212ac8af0612 0x358c12983eb0b0a 0x2d9c0fe804e84b7 0xa6a027c3071bca)))) (q (q (q (w 0x2e64578801d012a 0x542c781f2812b 0x520f9c063012a 0x14045474363842a) (w 0xa6c00e82a086f7 0x2f7c27f8d22875b 0x7840c887d0887f 0x10fc6ed8bf703d2)) (q (w 0xd8c1d681f3003a 0xba4679419180c6 0x161c2c583eb0782 0x7cc0c888ff0fa2) (w 0x6460318363075a 0xcec05b858712c5 0x23cc232848f0fa2 0x97405388ff053a))) (q (q (w 0xd8c48f83ad0322 0x123a0c8c06303e6 0xa740558ccf1376 0xeb447986550096) (w 0x7ce031819118d6 0xa740f98dd901dd 0xeb4635804b0156 0x3be0c880630caa)) (q (w 0xfcc28d82990265 0x158c33981730626 0x31ac17484a10bf6 0x5840778015049e) (w 0x4ce0c8857f00c6 0x64407785810365 0x6cc2c0881e8367 0x19cc37a41b38322))))) (q (q (q (q (w 0x31ac09981b305d2 0x6ca099c19100c6 0x18c099822b17ee 0x64403185390322) (w 0x23746248de48267 0x15fc2c18ccf0b9e 0x644077813304ba 0x1234000406380c6)) (q (w 0x15b431f8b7705da 0x97446e8a2905de 0x2640f1839881df 0x4cc4ac8a288267) (w 0x374400480990176 0x4ce34487d88133 0x2cfa0c8c4b3171d 0x6ce5d78a350846))) (q (q (w 0x34320f1c1711965 0x15da0f9c4ad13a6 0x28212ecadb03c6 0x134416c842702ee) (w 0x5de2f685cc8143 0x2eba12cc58304b1 0xc0c44542998966 0xbbe0248c5085db)) (q (w 0x35a0cdc64b0335 0x24a408d40d7874e 0xe66004843a8237 0x24320e5c0f10395) (w 0x11dc2b7437786ee 0x97612e85728877 0x321f8c64d07e1 0x10c073400d8c9e)))) (q (q (q (w 0x19e021806681cf 0x2c2189cb270625 0x285c30e40b182aa 0x61c2c582a10a0e) (w 0x193c1ef41558a46 0x636181818c87bf 0x21a015c4650055 0x148c27140878086)) (q (w 0x5ec28583468607 0x10fe2568d68868f 0x1342241c131192d 0x16a4267448982c2) (w 0x114c0d9841f0c72 0x181c14c84ad146a 0x7ca0d9c063075e 0x28d40d981f387ee))) (q (q (w 0xa6403183af095a 0x31fc5e541b38c0e 0xa664718669040a 0x41c13e84e301dd) (w 0x3be1748063075e 0x9f600a84ad049d 0x12040f98b03134d 0x15fc07786730ad6)) (q (w 0x26dc1748063075e 0x14bc096827d157a 0x38459841f38126 0x17f449b85f50a92) (w 0xebc7048253069a 0x38655e89b700c6 0x2fdc053831f0831 0x4b40f980e10016)))))) (q (q (q (q (q (w 0x24c174852f025e 0x193c3cb40a784fa 0x2db45d740e18f36 0x2c4a096c533146a) (w 0xb6459783db083e 0x1044358829a83e7 0xe8c46c89230c72 0x10b41f28d2702e6)) (q (w 0x13443918a0b03e6 0x18c1d782d9119a 0x94e13e8093002a 0x19cc38082d50531) (w 0x1cc0db81730216 0x11541ae81e5024e 0x27dc3e9847b0f96 0x10041f385831a1a))) (q (q (w 0x6cc0968b110066 0x15fc2be84e30fb2 0x29c3ef87cf042a 0x59c0b081690f16) (w 0x191413e809304a6 0xce03183af002a 0x274c5a386b10539 0x102a053c033155e)) (q (w 0x2abc20f80a712e2 0x29e00a824f0066 0x133c21185a90c71 0x5412780a71a1a) (w 0x8a42dd8300814f 0x19a438289a10582 0x6dc11b86f10dd2 0x35ca096c36d00e6)))) (q (q (q (w 0x133c46d845513a6 0x4b418083cb0e5a 0x93c5d787dd1266 0xc02096c1b70a6a) (w 0x266410282a309de 0xb0436388d30dda 0x6dc09685d5047a 0x47c2c187cb00e6)) (q (w 0xdb43eb80150086 0x138c03180330faa 0xf02096c57f0a6a 0x19cc1f981731a2e) (w 0x4b43e782e901de 0x15fc00a824f0a6a 0x1ecc1aa80a719fa 0x4943e740a782c2))) (q (q (w 0x158c3ec83eb06da 0x1f2c3ea80630a9e 0x18ec13f8600824b 0x93c019857f024a) (w 0x1dc41828213002a 0x18c11587cb00e6 0x8f4519412586aa 0x1f3c09480011376)) (q (w 0x5cc17c80ef020e 0x16cc2c185290f96 0x232424e8161075e 0xdb42bf84e31ac6) (w 0x1f54265857d0fb2 0x93c09280630066 0x1a4a019c0a7002a 0x358c01986370ada))))) (q (q (q (q (w 0x29c00a824f024a 0x192c3cd403386c6 0xbd45e340a78f3a 0xcc5a2842c81df) (w 0x1cc6d780a6820f 0x22bc0838063136a 0x1cc68041258066 0x18c092891d014e)) (q (w 0x1f2a053c1070066 0x33403987230a0a 0x18c08380a701c2 0x2042053c0150066) (w 0x24a066c80f0c96 0x155a049c033123a 0xbf4186807b0426 0xcc04989b5014e))) (q (q (w 0x29e01983090086 0x29c60580330611 0x36bc1278033115e 0x29e0198093115e) (w 0x22bc053849102e5 0x25da019c0930066 0x24e3ea87df07de 0x1e4c419877b105d)) (q (w 0x193c3e140a79042 0x193c40740e18f8e 0xcc10a41079016 0x5d41d64015802a) (w 0x84c5c182031ada 0xbe469883070f96 0x5b40b88645002a 0x193447187e10067)))) (q (q (q (w 0x350c6ef815c824b 0x13640ba83ad0542 0x1dec2cc84f109ea 0x4943788721193a) (w 0xc84274864d08fa 0x54504817100c6 0x35b418e80a6824b 0x32ec3538b830dde)) (q (w 0xbe46988033060e 0x5b40928cab0872 0x10bc00a806302e2 0x127c031403389d2) (w 0x68405f823a824b 0x2fdc1748ddb0156 0x5ca05fc015075a 0x4a62748015169e))) (q (q (w 0x3ce0b780f30029 0x34434884550391 0x4b600a82a11a86 0x13d43e5859b0405) (w 0x5bc09681750306 0x236c3b080bf0252 0x327437886eb11c6 0x5448f8169024a)) (q (w 0x18c190842f0c8a 0x684105823a824b 0x4a600a83ad17ee 0xc3439180f302e5) (w 0x13a400a812501e2 0x1f2a019c0331956 0x197c69e41258306 0x5cc3eb812d8a46))))))) (q (q (q (q (q (q (w 0x520aec015017e 0x10bc0ae412d825a 0x6ce0b48015123e 0x2d3c0b4858d1c11) (w 0x6ce00a81b302de 0x5cc079c12d01e5 0x82e18681e58e46 0x5465581b301e2)) (q (w 0x12b428940338066 0x127c11b8365011e 0x1a8435387050dde 0x2c740ba81150406) (w 0x18c1d783ad157a 0x17020d9c645002a 0x324436d82430bc6 0x8de02c805d0cba))) (q (q (w 0x45c061824d015d 0x1641f4823701a6 0xc8c18d802f00ba 0x1f74134809f013a) (w 0x1f3c3d0849f06aa 0x25ac33a86ef123e 0x5d410186a10d4e 0x78466981b31a86)) (q (w 0xc1c3e58cbb0426 0x18c21c82f91a62 0x54c0b681710c8a 0x1f8400a80331412) (w 0x35a4523402f8c9a 0x2c74256861d0a42 0x78431f89d7062e 0x2fdc07e836103d2)))) (q (q (q (w 0x20b405f82f91a62 0xdea019c015075a 0x1a043f0405986a6 0x30d40b982970382) (w 0x37dc0d1805908a2 0x119404a86190c3a 0xeb4326808d0066 0x741a14059802a)) (q (w 0x4a430e88ff09fe 0x5a4019879d08ca 0x193402c8015075a 0x7448f8014803b) (w 0x34c427f8d6c803b 0x1a440d38d4302e6 0x54232861d1786 0x4ec017801d0fa6))) (q (q (w 0x74c10885908067 0x3594002802302a2 0x350c05c85ed05ce 0x18c1d7829b0542) (w 0xbe46b18173025a 0x1872011c015060e 0x5cc01181a308b6 0xcc1838d6305f2)) (q (w 0x5409d802f003a 0x186200ec64d0fc2 0x20b446084650506 0x79400a830901e2) (w 0x74078830d1412 0x193409d8015005e 0x10e464b87ca803b 0x492017c0631a62))))) (q (q (q (q (w 0xebc0b480231932 0x3772019c0f300c6 0x2f0c5a7809b0992 0xcc64c81730f96) (w 0x5403183af02d2 0x1f82019c7e1005e 0x19340198a090416 0x5cc0cb825a8067)) (q (w 0xba401781a107e6 0xcc1d687e117ee 0x1f6c00a864d003a 0x1f2432687c2803b) (w 0x82c0b98491005f 0x3c41868a090342 0x2b32019c01d002a 0x334a019c033003a))) (q (q (w 0x10e46a183071976 0x5c40b682f91a62 0x2d3a02cc015075a 0x17600a816f0b1a) (w 0x26e00e84090f65 0x2763bd88e70391 0x20b442180731ade 0x1f6c1d7864d0f3a)) (q (w 0x115423285c702aa 0x248c09086170f96 0x34414d8063034e 0x5840e5830d0542) (w 0x26c01784911a86 0x5401983ad003a 0xbc0b08491038a 0x75200ec01d0136)))) (q (q (q (w 0xecc49d402f87d2 0x743e98433065a 0x34403185090426 0x119422a827b053a) (w 0x5cc1418619142a 0x54184830d03ce 0xa0c6ba87cb0a96 0x79c0b9807b02ea)) (q (w 0x5418682130612 0x3c40674033803a 0x6d4017409b802a 0xef4191831b0dfe) (w 0x209c1c484330652 0xcc405884d062e 0x13f43e58a7d0136 0x34422a846508da))) (q (q (w 0x18646788d7506ba 0xa0c50a8175053a 0x18c0b9807b04f6 0x79c10980f1003a) (w 0xbe00a8309061a 0x209c41e80490a3d 0x147c3eb40339016 0x1f4c031845500f7)) (q (w 0x69c30b85c702aa 0xa8406881fd0536 0x484232830d0342 0x26e00e8015005e) (w 0x200c03983210139 0x26a04ec78f100e 0x554019809d0092 0xa8430b80d10b8e)))))) (q (q (q (q (q (w 0x1f2c22a84650536 0x4840d081fd034e 0xc340178a451246 0x7400a806301e2) (w 0xce03d87d2805f 0x119422a801d00c6 0x3dc3ea4049802a 0x172429987b30fc2)) (q (w 0xa845ef8cf104be 0x132402480d1053a 0xbc0b08015003a 0x5b40d3897a8093) (w 0x2d8c298807d00f7 0x18c1d78d2706b2 0x1f8204dc0150c3a 0xd5204ec2d501aa))) (q (q (w 0xc1c11287cb010e 0x1f403d8173013a 0x18642eb8063003a 0x127400a861d0a12) (w 0x5a40b0809b099e 0x1f5a03dc049005e 0xcb40ba887f1ad6 0x18c00e8dfb028a)) (q (w 0x1ec00a861d0a12 0x16244c1407b8092 0x29b43e5849d1502 0x127c3e987e107f6) (w 0x1ec30e850906aa 0x12430c85d70136 0x74017816902c2 0x10c3e78063002a)))) (q (q (q (w 0xeec3ec40498fb6 0x1243f080ff0b0a 0xd5403187db079e 0xba024c02f0086) (w 0x17ac07c407b86aa 0x185c30e84271bee 0x541d6818b030e 0x1cf464f87da80fb)) (q (w 0x5d400e820310da 0x326403e850900f6 0x1241d6818b0f96 0xebc0178169002a) (w 0x2f54183407b80c6 0x10c03d407d96f6 0xeb40c3807d0426 0x13a03dc0150092))) (q (q (w 0x1ec0248015012a 0xa7404c848e809f 0x12c67981a30c3a 0xb94171807d0156) (w 0xeb403d804f060a 0xbe00a802f0092 0x5743e987870fa9 0x2dc61d854d06ca)) (q (w 0x123c3ee8be9039a 0x18cc27281850676 0x247c64c847308aa 0x378423287cb02d2) (w 0x33c40d1861d0b22 0xc1c17c81730306 0x2fdc18680231ac6 0x18c1d78015005e))))) (q (q (q (q (w 0x30ec371839c8093 0x31643c8823d017a 0x11cc3e78049053a 0x68c0c1861d030a) (w 0xbe401181731bc2 0xc1c6b18bf705aa 0x540178409003a 0x5cc6988d6c8047)) (q (w 0x545c180f3169e 0x291c21f863e8093 0x257469881e9163a 0x33c40d085f902e6) (w 0x8c02483ad05d2 0x8e00a802f0812 0x18fc26484ff0c39 0x6840c581691976))) (q (q (w 0x541d680f105d2 0x152a024c023005e 0xebc0b480431932 0x18c3e58213003a) (w 0x12c4c88ae08097 0xbc02480f302ea 0x1640f5823a8097 0xbc02480f30096)) (q (w 0x34c402e81728097 0xbc02480f30096 0xbe409681728093 0x1241838d6317ee) (w 0x1dea011c02f0046 0x15fc300402f8a06 0x160c01140498046 0x13e0b48b448097)))) (q (q (q (w 0x16601182550029 0x126011822b0091 0x51422a84650065 0x18c0688297056a) (w 0x8bc0b9801500a2 0x8c02c8043046a 0x155c15040498092 0x8ac3e58c990092)) (q (w 0x13c03183af0426 0x164021801500a2 0x33fc3e740498046 0x10c17b88e3040a) (w 0x12c3e583af1932 0x164028804f00c6 0x8a02ec0150046 0x1f6203dc015028e))) (q (q (w 0x1f843e787b31822 0x14417b87d50cd2 0x12c2be80430f96 0x16432a816100f6) (w 0xca03ec0150046 0xa8426780d108aa 0x17403e817513be 0xebc2d985250a76)) (q (w 0x7b4031804300a2 0x9ec0b0807b05fa 0x16402483070caa 0x1872019c0150046) (w 0x5401984cd0b5a 0x8c2bf802300b2 0x123c04c82fc8067 0x195430e8a150232)))))))) (q (q (q (q (q (q (q (w 0xc1c02c81610046 0xa7414d80270092 0x2e22024c0150066 0x9c01180490b06) (w 0x54019829d0536 0x5b40258a70802b 0x8c019857f002a 0x8e093810a802b)) (q (w 0x543e640278dfe 0x12615682f28067 0x12e20282610ba9 0x16600380090109) (w 0x1f7a02ec9a9133d 0x219c03dc7d71a66 0xc6427a407d85fe 0x5ec034859d0792))) (q (q (w 0x2161e5818d05da 0x21e14a8667039d 0x75204acdb91031 0x109460f409987ce) (w 0x29841c080e48137 0x6f204ec6950802 0xaec15c804103ae 0x27e0b38a968083)) (q (w 0x1f4c05684590a3d 0x2e8c1f080c68157 0x1e8402180aa815f 0xf741f18a388157) (w 0x2acc6a789d307b2 0x2fe01a824e816f 0x162c3e8811d01cd 0xfc418785d71342)))) (q (q (q (w 0x16142bf87db0c9a 0x1f5424e804319d6 0x30e46487e113be 0x1cf43b68ba11371) (w 0xfc413985d712d2 0x127402187d91306 0x1f6c32680c30fba 0x2672061c8c90fc2)) (q (w 0xb6c38883710d92 0x25e1248096818f 0x14e2061c5850185 0x1f3415687a102ce) (w 0xfbc19840cf8fbe 0x30e2bf80c281a7 0xefc072c5811931 0x3c6109822b0f96))) (q (q (w 0x1324079c5810855 0xb5406f40f98186 0x3f63ef80430616 0x3e407e823901e1) (w 0x1f8406187d7093a 0x25a43d080d30fa6 0x1f743ef88c9049e 0x34e4ef87d50f9a)) (q (w 0xab4069807d0fb5 0x1f7c06180430f42 0x1f744648969049e 0xb54532407d8f9a) (w 0x34e3ee804301be 0x1f206fc7710519 0x1f7c3f0849d01a6 0x1f4a03ec0151192))))) (q (q (q (q (w 0x10c22a84650af6 0x30c3eb89df0faa 0x8a069c07d0fba 0x3e630c80f188aa) (w 0x29ac3e983ef0b0e 0x26e431687d90bae 0x9cc3b685690dfe 0x3f602187db0c9a)) (q (w 0x1f4c05684f90881 0x10aa07fc7cd0086 0x5ec07f84650b0e 0x299435f85890f96) (w 0x543e680fd05aa 0xd043e7849d00fa 0x1db43ee85690e16 0x19a44ef87d504e6))) (q (q (w 0x1f6c326804305ee 0x30c3eb88c90fc2 0x1a2207fc6ad0f66 0x29ac3e984410596) (w 0xfc429f85d7035a 0x3fc3ec89831266 0xd043e780fd05aa 0x1db433489a112d6)) (q (w 0x9cc17b830f0e16 0x10c3ed864d0ad2 0x1f844ef87d5093a 0x1f7435687b31192) (w 0x3f603e80c30fae 0x1f4c1f7858101cd 0x277c24e80f30faa 0x3f406980c30fba)))) (q (q (q (w 0x10aa069c0fd0afa 0x1f3a073c465114e 0x1f4c1f780c70a72 0x1274069805101ce) (w 0x23243f089df0faa 0x1f7406186ad0f66 0x3f400a87cd00fa 0x36245be87cc80fb)) (q (w 0xcb407b887f0f9e 0x160c3e887d30f96 0x14242938581089a 0x277c3ea80430c3a) (w 0x1f5c35687b30fc2 0x13242da88c9017e 0x2ac2063c07d0186 0x277c18a857d09c6))) (q (q (w 0x30c06380e700fa 0x366a069c0c716b2 0x175c2f880d505aa 0xe8430a40d58086) (w 0x127406380d501a6 0x16d446480bf0fc2 0x333c48b40c780fa 0x1f44ef85810002)) (q (w 0x35607b87ce81a7 0x34c214860504b2 0x277c3ea80bf018e 0x1ab43d988c90fc2) (w 0xb7a05fc07d0b6a 0x362426f850f0d1a 0x1f4400087d3198e 0x161c00a87cd0b6a)))))) (q (q (q (q (q (w 0x18b43ec85890f96 0x277c24e85d707e2 0x30c3eb86ad0f66 0xcb443f82730eda) (w 0x23243f087db0c9a 0x31e03e80bf0086 0x13dc3ef84d91945 0x34e143817b125a)) (q (w 0x354488812312e9 0x277c3ea80d30f9a 0x30c3eb86ad0f66 0x1f6c326832d10fe) (w 0x2fc02188c90fc2 0x212069c07d018e 0x142c1688375035a 0x63c3ef87cb022a))) (q (q (w 0x1f340008a6b0b1e 0xb5455883e71752 0x26e444885cd0072 0x1f5c24e87d909c6) (w 0x238c139876d0186 0x10c196887f05ee 0x1f5407b87cf018e 0x193435687b313be)) (q (w 0x2fc46487e10fb6 0x49c069403980fa 0x162400087cb0fa6 0x30c4ef80390b0e) (w 0x142c708403980fa 0x5cc17a8a6480fb 0xf0a042c8ed1246 0x323205fc073043a)))) (q (q (q (w 0x30e60384b9096a 0x10c1f789a30719 0x6dc23586d2818f 0x1f2c0f187cf0e22) (w 0x7a4063801d044a 0x33241f781e103ce 0x23242928c07097a 0x7a46698c070186)) (q (w 0x12b43ea87d903ce 0x334c3ee401d980e 0x740f381e90187 0x7458487d2803b) (w 0x334c25a88c906a6 0x301c25681e703d2 0x47c0b288a4803b 0x20043dc87f107de))) (q (q (w 0x120c10140c79026 0x5ec6c4872111c6 0x201c234818881a7 0x1f34069882f1256) (w 0x1fea063c671018e 0x31c41f881b01a6 0x35b43e987cb0ce2 0xe0c2c38b090626)) (q (w 0x232429083530b12 0x23c31d83650bae 0x5c41098509003a 0x12f424e81e102da) (w 0x7a466984b9096a 0x187460384ad03ce 0x23e2a88cac803b 0x31e194870b0a25))))) (q (q (q (q (w 0x2292069c1b70789 0x25ac45e899d131a 0x39e10a804881ab 0x3ce193817f09ed) (w 0x3f60da80750319 0x14f206dc0db113d 0x201a07fc38b072a 0x1fda085c80909b6)) (q (w 0x1004012411999aa 0x47644b8bec804b 0x362a090c14313bd 0xb8c601412385c6) (w 0x4a65c18bf6824b 0x1f8201bc1a9006d 0x25a403d40938126 0x2dd45e684d0825b))) (q (q (w 0x1f5c09987d48277 0x7520a2c7d30267 0x50c28a41478dfe 0x2ffc1e3800a8287) (w 0x5566e58a6082a7 0x13420aeca8d13a5 0xa2a0b2c4d314f6 0x185a0bfc2e91b1e)) (q (w 0x54431e84e31b3e 0x11b42f684b91a2a 0xdd43ed415193ae 0x32c53341838fc2) (w 0xde01b861e8197 0x275a05bc15f016d 0x6920afc4d11456 0x277c0ab418588ee)))) (q (q (q (w 0x2d5c4ef41578502 0xa4a0c3cacb0956 0x116409a4189855a 0x62e0b38164826b) (w 0x63e0df801503c5 0x16fa0cbc167033d 0xa24168419f8c46 0x14fc1b281ad0932)) (q (w 0x170a0d0c551147a 0x194434b824507da 0x158439c87350e6e 0x4c0ee819d0b2e) (w 0x8141de8345007e 0x21fc17b88e31abe 0xe3c187896b065a 0x130a0d1c4db0982))) (q (q (w 0xfe406541a98bb2 0x6ce4d984cf1a1a 0x13420dac77713bd 0x2d5412e41bd897a) (w 0x26dc3488b5314e6 0x20e0c015157a 0x310c3ee41b5836a 0x72e0938926838b)) (q (w 0x7362bb83110879 0x77611582e908fd 0xc740218215018d 0x1f4c1378167039a) (w 0x17f46a2822b079a 0x9fc16781150bf2 0xba4113817303ba 0x31e17483070b1e))))))) (q (q (q (q (q (q (w 0x9bc06381bf03c5 0x78418340c7802a 0xba400a81e3039b 0x73617481cc83bb) (w 0x1e843ef80e70f99 0x1e843ef845901cf 0x9c43e985d70bda 0x774063801511fa)) (q (w 0x2af465d830683c3 0x14da0f2c16d05d2 0x7940a681e106d6 0x281c1668ba502d2) (w 0x77406382e9039a 0x7361748a64829b 0x5360e68c6b0299 0x17b466b84e10251))) (q (q (w 0x19540a682e9002a 0x69c264861c8253 0xc240a6817317ee 0x7762fc81cd85d2) (w 0x2fdc18481691975 0x1a1406381cd02de 0x5be32a82e903ba 0x2af406385470781)) (q (w 0xba40948015128a 0x7360a6816f16a6 0x30b4004854703a1 0x2af45a98945039a) (w 0x54094816f136e 0x4a60a680c705d2 0x1f7c10a83470fad 0x23f43d087cd0fb6)))) (q (q (q (w 0x4a406387d30f96 0x38640e4416f802a 0x5ec14986bd0dfe 0x110c3eb80cf08b2) (w 0x23f405687a10f9a 0x53406387d30f96 0x31e0b780150252 0x116441b40cf8afe)) (q (w 0x7240e783ef0f52 0x175c15880e682df 0x4a40a682e919ae 0x161400a8043019e) (w 0xb2417540c7818e 0x15f42d581730782 0x31a067c2e9046a 0x2e8a063c2e914ca))) (q (q (w 0x11e2073c4b713ee 0x4a6256858103e6 0x13ec23286911289 0x53600a82e9018e) (w 0x11e5d280470fb1 0x11c1e687710151 0x15fc21541c9861a 0x200422a88a6839b)) (q (w 0x21fc37f8cc7176a 0x1c820eec6bb0d7a 0xb407983270032 0x13c0dc878f00de) (w 0xa5415282a90496 0x191406c81dd0526 0xf0a00cc17b036e 0x200426b80730796))))) (q (q (q (q (w 0x84c4538bd10f1e 0x1e8c18684771b66 0x16d40c388050032 0x6dc40380cd006a) (w 0x22c42c081cc8033 0x643e984651676 0x202c01a857f0216 0x1be46ea80cd0c9a)) (q (w 0x6dc00a80470392 0x53405440198fb2 0x6dc3e78215035a 0x33c5fb402d8fb2) (w 0x1f3c1278b1d18d6 0x6dc00c802d00a2 0x660f881ad0fb2 0xb617688611b29))) (q (q (w 0xa4406889db0159 0x1f7c3d088b5055a 0x39410086a30f9a 0x8e410980150c8a) (w 0xd7a023c1670caa 0x2b43eb89d3065e 0x1914147829102f6 0x13e00a87cd02ce)) (q (w 0x1aec46980e50401 0x1f7c3d082ad009e 0x8f400a86450f9a 0x60402381670caa) (w 0x1dc411e82130472 0x12e42b58640808f 0x13c0238308809f 0x8d41178d7d0032)))) (q (q (q (w 0x13e028824e808f 0x2a4023c0470612 0x9944978db080df 0x7c410a8015040e) (w 0x17a066c06f008e 0x299423280cf89ba 0x2f3c13f8215040e 0x11c00a80cd018e)) (q (w 0xce2023c30700de 0x5da00fc1ab003e 0x854037c65f0606 0x2694060827b04ca) (w 0x5cc00a804705d2 0x11c13d80a905f2 0x9944578c0a819b 0x5402880350b6a))) (q (q (w 0x93c066804704f6 0x536256849681e7 0x1b1c46982ed13f1 0x8f43e687cf0572) (w 0xba400c80cd05aa 0x6060798015008e 0xab43d08b9d01c9 0x1f3432281f7051e)) (q (w 0x5ec4fc40e5802a 0x22d407282ef0357 0x110c3e782b90d8a 0xb5411e87cd0fb2) (w 0xba400c80cd05f2 0x6040798015008e 0x3362c087f0808f 0xca072c04f0619)))))) (q (q (q (q (q (w 0x30ac4fc40f39b0e 0xdb40664181802a 0x4640c385430fe6 0x33601a80150fee) (w 0x14240b98a150611 0x1f644fc8035005a 0x7fc35089a1019a 0x8d4322857f0302)) (q (w 0x394109804f045e 0xf02016c24f0032 0x365c1e0403585d2 0x2f2454f8306809f) (w 0x102c05a8284819b 0x287c25a80010ba2 0xebc02385f501de 0x15b40b9802d1212))) (q (q (w 0x1f3a05ac02d019a 0x267c3ea40cd8782 0x80435089a10fb2 0xebc00c86451932) (w 0x8e4109854f1212 0x17f422940e5860e 0x12b450f84cf13a6 0xdb40398c5481df)) (q (w 0x39440488050f1e 0x16c41e0817301de 0x15ac18382130472 0x7c4322854f0ada) (w 0xebc01680470032 0x332072c0b51212 0xb402381f11b2e 0x5a458540b5816a)))) (q (q (q (w 0x1c603887d4819b 0x326410086a10e0a 0x127425683070426 0x64322863f0282) (w 0xb40668909075e 0xb45cd80e5016a 0x27dc29485b2816b 0x8d425a855d1192)) (q (w 0x134a066c02d016a 0x396039888106aa 0x22f43e786e30579 0x3cc10240ef8d42) (w 0xb5400c864501de 0xba417d80e50afe 0x3ce484802d019a 0x45406887530159))) (q (q (w 0x22d43ee82bd0526 0x1a843518249117a 0xab40d5820505de 0x1f643e787df0f42) (w 0x6400a86450f9a 0x59c17482d50caa 0x334079812901ca 0x8d41838909005a)) (q (w 0x5fc4e7402d816a 0x2d606389010516 0x31ea066cb390d01 0x12b424c863f073e) (w 0x39608a87110faa 0x85412482070fb9 0x5407282c10f9a 0x22f401687cf0282))))) (q (q (q (q (w 0x191410982010d42 0x11c18380cd0032 0xb405440cd83e2 0x309a066c0cd01cb) (w 0x3ce1f384d90b76 0x277423b863509a1 0x334072811982ce 0x47c24c820e82ff)) (q (w 0x131c44386c3022a 0xa340d2821308de 0x834083817301c2 0xba416a802d02fe) (w 0x39417a82f905f6 0x84c218417f819a 0x59c16c828d041e 0xb4106810701c2))) (q (q (w 0x242c230865e81c3 0x5fc08c80e0820f 0x39417d82e905aa 0x7c5dd40e1819a) (w 0x81410081750426 0x924019401f8c8a 0x2efa019c7dd0572 0x20141e7839106ca)) (q (w 0x28ac5da878f18c2 0x1e8c40089d701b2 0x236c019880b0fde 0x7c35086a3117a) (w 0x11cc3ee86350fa6 0x41c30b845508ca 0x6400a864516be 0xba416a802d008e)))) (q (q (q (w 0x162c07080cd01ca 0x39417a82f902e6 0x8740ca401f819a 0x19141028201018a) (w 0x3860168019002a 0x201c29f85951b29 0x202c40487ef0216 0x22f44d087610066)) (q (w 0x1d5c07086a10d46 0x242c3ee86170c6a 0x5400f84e30b22 0xb4023801903e2) (w 0x33407282e905aa 0x2adc09c8bbe803f 0x5a407080ef095a 0x5cc0d38361061a))) (q (q (w 0x7c427185911216 0xb5401680470032 0xbd417c82fb05d2 0x2aec00f80cd01ca) (w 0x39417a82f9003e 0xb410a401f819a 0x117200fc01f0067 0x1f5418c83ef1266)) (q (w 0x15dc1cf81910792 0x13243e9863f0fae 0x175c22a8465099a 0x335c30e858b0fba) (w 0x3940d38c99020e 0x11c184830702d2 0xcc00f8069005a 0x326407580a8819b))))))))) (q (q (q (q (q (q (q (q (w 0xb4182823301c3 0xae2072c033003e 0xbb412486a1117a 0x8743e787d70f9a) (w 0xba43ee878b002a 0x32642c580a9020e 0x39418687db02d2 0x11c00c80cd05aa)) (q (w 0x66019801f005a 0xcc01681090151 0xabc07040198032 0x6469580a8808f) (w 0x132431f40cd805a 0x5a40668cbb003a 0x5b405482f9008e 0x7c01681f10032))) (q (q (w 0x319c0af40198066 0x85a00fc169178a 0x368a016c90b0bda 0xfbc04340338bea) (w 0x11e32280d90642 0x1f4c05680e10395 0x161400a845508ca 0xf2c075801f0032)) (q (w 0x239411080a9178a 0x28240f880a9003e 0x62066c0190afa 0x406740e18b0a) (w 0x161c0e084ad016a 0x31c17484651bfe 0x5840b481f1002a 0x33e00c80cd00a2)))) (q (q (q (w 0xc1c11d81a70679 0x7c431f85670aca 0x7450840e58032 0x39426483070c3a) (w 0x5a402880a903e2 0x18d430c401d819a 0x11c3ea40e58992 0x1f6a023c17b0fa2)) (q (w 0x11c3e88193093e 0x92464c80150fae 0x1f3c0548a890fba 0x11e00a80ad0fa6) (w 0x11c2b286331ac9 0xb5400c8587019e 0x1e8407080a901ca 0x11e066816900a2))) (q (q (w 0xf9427283771951 0x146434880cb053e 0x3940238a6d08ca 0x161c00e82f906c2) (w 0x14407080a90032 0x543e680cd02d2 0x660cc8018803b 0x127406a401d803a)) (q (w 0x59c48c8018808f 0x117c6664019803a 0x1f2c2c18214803b 0x34c43e540518032) (w 0x13ec0b940cd8032 0x1f2c0288655129a 0x1f2a066c0cd0032 0x117c5e140cf93c6))))) (q (q (q (q (w 0x1f2c2c480cc81ab 0x6456840cd8032 0x6447a87ca81c3 0x3be06682f505f2) (w 0x1f52083cb9b0199 0xbec16a86e30376 0x49c13a4109819a 0x1f6c3e886ed093e)) (q (w 0x33416a899d0d8e 0xf9c53b80868217 0x2cf4512832100b2 0x42c08a87d70fa2) (w 0x2cfc1b2837903a6 0x543e980ad1656 0x195407082e905f2 0x3942c7858d02d2))) (q (q (w 0x3bc18680cd030a 0xd8432280190f96 0x1663ee8249020e 0x12643aa81151665) (w 0x741f3839b0b82 0xb5402c805314da 0xc3406680e501c2 0x9242eb80ef020e)) (q (w 0xa7a00ec5ed0fba 0x119453680cb0a32 0x1f7400e81090fa6 0x163c2c685d70bda) (w 0x3bc18680cd01ca 0x761b080190f96 0x1b8c08582510fa1 0x163417d87dd01ae)))) (q (q (q (w 0x1954070895f0b1e 0x1f4c06680e50c72 0xc3400e861908ca 0x7600c87cb01de) (w 0x1bc01680c11349 0xbe400a8107003a 0x38406682e905ea 0x1f3c00a87cd00a2)) (q (w 0x160c05480cd05d2 0x2fa00cc0190f96 0x2e9c3ee401d879e 0x14623b8142805b) (w 0xca2029ccdf0071 0x2f6c64c40598032 0x314039862680df 0x9240f7839c80e7))) (q (q (w 0x541e687cf0f9a 0x1443d040878032 0x6bc381816b0552 0x1f8416d82b903f6) (w 0x1b8c08b865b003e 0x1d403b87b3010e 0x22d43348c050fa2 0x1f3c12482ff05ee)) (q (w 0x7c447e826b079a 0x14600c80150f9a 0x3414063856501a9 0x5a40284075820a) (w 0x1f72028cc990fba 0x16d41334077912e 0x2a62da840e810f 0x1f7205fc3fd0fb9)))))) (q (q (q (q (q (w 0x10143ee40c1880e 0x32e2e487dc818b 0x18aa066c0190b3d 0x17bc3ee40d58032) (w 0x3962da84e481c3 0xb5a077ca930fb9 0x6417041078032 0x42e2da899a8213)) (q (w 0xbca08bc01904e5 0x6417b41198032 0x5ae00c82fe8287 0xcb20b6c019061d) (w 0x6419b41758032 0x60644887dc82ff 0xd420c2c0190681 0x6413b41918032))) (q (q (w 0x6565b887dc8327 0x1f720ccc01906cd 0x31143ee41a5988e 0x6ae60487dc834f) (w 0x2eda0d7c5b51645 0x16d463741bb8b6a 0x4fe00c813e8383 0x1f720e4c90b0fb9)) (q (w 0x2443ee41cb93ea 0x73634187dc8123 0x1f720e9c5b50695 0x641da41dd8ea6) (w 0x79600c83b883c3 0xef20f3caf30fb9 0x641df41e98032 0x7b600c83d283d7)))) (q (q (q (w 0x1f720f7c01907f5 0xafc3ee41f38726 0x7ee2da8d9683ef 0x105a0fec5b51a1d) (w 0x645f741ff8032 0x82e2da841a840f 0x1f7206bc5b501ad 0x1ec43ee41f983f2)) (q (w 0x600087dc841b 0x1f720c6c0190319 0x1a543ee417d82fa 0x8562da8b20841f) (w 0x3da052c0a50fb9 0x110207bc7dd0032 0x16d459e42178032 0x8962da84528443))) (q (q (w 0x1f72113c5b51289 0x16d4616417782ee 0x8be27987dc8457 0x147a033c01900cd) (w 0x364c3ee42358032 0x8e600c84c0846f 0x1f7211dc0190929 0x6428b424384b2)) (q (w 0x9362da825c848b 0x282041c0190105 0x16d421d40a18b6a 0x94e00c8486849f) (w 0x78a017c019005d 0x16d404f41e38b6a 0x27604e87dc813f 0x1f2055c0190155))))) (q (q (q (q (w 0x6421b407d8032 0x1ee00c807a84ab 0x1f72024c0190091 0x6407e404b8096) (w 0x48e09187dc81fb 0x34a092c1250fb9 0x6409640d38032 0x47608e87dc825b)) (q (w 0x137212cca190fb9 0x5543ee425b8b6a 0x52e0a587dc82ab 0x1f720a8c1510fb9) (w 0x16d40c74025804a 0x6600c81a2831f 0x1f720d1c1b30fb9 0x16d402741b3836a))) (q (q (w 0xce01987dc809f 0x31a2028c5b500a1 0x2b7405441218242 0x6d626d83008153) (w 0xaf212ecded0749 0x47c25182db03c2 0x5d426d89c4823f 0x10c40a881703c3)) (q (w 0x8ec337853e84bf 0x98602181751332 0x8ea06ac6c101a9 0x10c02c423b8086) (w 0x1f644988ad484cb 0x142c6af42678fae 0x956124825484d3 0x1e2135c23d0061)))) (q (q (q (w 0x353424441038206 0xf546a7426f82c2 0x58413786ad0976 0x9ce64184d084df) (w 0x4ee0b0813b0291 0x1ab20a4c4af0001 0x161c000427788ea 0x83405c81dc84f7)) (q (w 0x9aa0d2c1a5038a 0xfbc129426b8bae 0x9f62a881e084a7 0x304a02cc48500b1) (w 0xa061e4848b06e6 0xbc414083cb0019 0x160409087cb0fb6 0x1f7c3eb80430b1e))) (q (q (w 0x3d401080290112 0xa0e2c580150176 0xa0409b84230c31 0xa4044828308ee) (w 0x5405d80f50042 0x540c580888043 0x8605d8021197e 0x1fc3e582f103d5)) (q (w 0xf22014c0690102 0x16e1fb813700b6 0x1fe1e486d1070d 0x1f6c178800d0fbd) (w 0x108c2c586190fae 0xf2c1ec813707ae 0x10c3e5805b00fe 0x111405d858f10e2))))))) (q (q (q (q (q (q (w 0x362c380210892 0x62c26a8421026d 0x14076805b82ce 0x111405d8015001a) (w 0x8f465b400d8042 0x3b423380f48043 0x1f2a03fc015000a 0x56460e40818422)) (q (w 0x354c00a800501da 0x44c00a800501da 0x5400280ed02b2 0x28fc076408980fe) (w 0x134207ac015000a 0x14076807f02b2 0x22407a814f002a 0x32641788dac80ff))) (q (q (w 0x1fc42e40898f96 0x50c0398c3680ff 0x3640c4407383d2 0x2aa4006833281eb) (w 0x53e0b1830c8227 0x170a0a1c0430285 0x1f7a035c4f100d6 0x57404e4159855a)) (q (w 0x10c0b5409d9bda 0x58e2a4810a82bb 0x5ae11e85d7196d 0x3d208bc043022d) (w 0x59207ac04302f6 0x56e0ad827304ee 0x6266a784b909a5 0x3841ee813707c9)))) (q (q (q (w 0x277426a89fd0a32 0x80a070c16708ee 0x10c10041378086 0x80e02182048403) (w 0xa3a102c0430525 0x10c14a42118086 0xa0602182b684ef 0x422083c043020d)) (q (w 0x10c08c41098086 0x5b6021816c8233 0xdd20bac04302e9 0x10c09f42838086) (w 0xa1602183aa827f 0xf7a0f4c04303d1 0x10c0f742878086 0x7fe02181fe83df))) (q (q (w 0x8d210bc043042d 0x10c26142358086 0x8e602182388513 0x912145c0430ad1) (w 0x10c01742458086 0x1260218048805f 0x60a06dc04301b5 0x10c00c41838086)) (q (w 0x6a602181a88033 0x9f2039c04300e5 0x10c02c427d8086 0x78602181e080b3) (w 0x41a021c04304a5 0x412129c11904d6 0x5428841058caa 0x39e0738aca84d7))))) (q (q (q (q (w 0x10d2027c2e9009d 0x26fc4ef428d8796 0xc640568058851f 0xa3c1e481970fa6) (w 0xf9c00688c30956 0x541bf849b0932 0x230c2558196851f 0xa43eb42918316)) (q (w 0x5400485810f9a 0xfd2014c28f0b16 0x8fc3798327001e 0x1bfc10d87d30cda) (w 0x694136824703b6 0x34c132818d03d2 0x6dc0bd825502fe 0x1f643eb87cf0fb6))) (q (q (w 0x1604271847d0f9a 0x1f2c00a803b0b0e 0xa409781150b1e 0x37b424b400f8b16) (w 0xee02581a48053 0x5fe1438b171259 0x41c13285b9028d 0x36615680d90092)) (q (w 0x782083cb69184d 0xab40ff41478032 0x7fe45a815c83b7 0x1eca10dc2ad050d) (w 0xe45154097812e 0xe211fc46313a6 0x8fe11f84d10262 0x324054807f089d)))) (q (q (q (w 0x1ab40a4834f06b6 0x12bc26a826f094a 0x237a03fc46709a2 0x135426881b300b6) (w 0x344102405b88ce 0x1f82064c17b02fe 0x1f6a0a4c7d90352 0x34225417f825a)) (q (w 0xe4006c9bf0656 0x8160db8d008353 0x460088013027d 0x3ca009c1bf0f95) (w 0x5ec6638277047a 0x6fe1db8a3c81e7 0x91e11e83e7184d 0x29212ac71509bd))) (q (q (w 0x29625484ab1aa2 0x4a4050894305b1 0x52c16c40a1895a 0x294036820e8253) (w 0x98412f406d8226 0x3fc2a980cc814b 0x44e256809c81ff 0xc61f385d70061)) (q (w 0x38e42080e3106d 0xaea0a5c1951a6d 0x8f42eb811501aa 0x3566138d1b092e) (w 0xf9c4af8b6f0c71 0x6562df85c30bae 0x5a4268813113bd 0x112c06280ec8263)))))) (q (q (q (q (q (w 0x11d44ef40ed88a2 0x55e0b3815684bf 0x2cea02ac0551039 0x277c643426182c2) (w 0x2d2c0af426d9362 0x282c1f2426f8262 0x2d24011428f89a6 0x134c14784550736)) (q (w 0x136c0cf428f89a2 0x1b2a0cfc7d704ce 0x99c26d817b0032 0x26840ae87610fae) (w 0x7940cf81b702da 0x26840ae874f0492 0x7bc3e5401982da 0x3740798058833f))) (q (q (w 0x331c07e80db04aa 0x1afc29a817b0642 0x36e0ae87610286 0x37607a86670269) (w 0x5da07ec8af1b5d 0x340209ac1c91506 0x11540ed40198032 0x6de46388c50f42)) (q (w 0x6f41098ac70201 0x27c12780830faa 0x1f7c3ed850b173a 0x84c5638040813f) (w 0x20c2ee817b02f2 0xab411f807b0e06 0x19a404f87a10156 0x50c39e875b0d7e)))) (q (q (q (w 0x1f3c00a82490332 0x142c0db87d10a6a 0x1063ef87db0fae 0x16c3e9801d15a1) (w 0x20e3eb8b9d0f16 0xa1c089827b19c9 0x1e8415680150156 0x6dc3e880410106)) (q (w 0x1f7c3ed87d70a16 0x1f442c4819e8083 0x142c02083550b0e 0x1063ef87db0fae) (w 0x334304855500ad 0x17743e981890796 0x3fc2df81330bb6 0x924050817914f2))) (q (q (w 0x142c3e782691262 0x1d8408b873d0fb2 0x5b44d0815d0e9e 0x2143e540578fae) (w 0x1f445ce878b03de 0xa1c0d98ce48107 0x1e8405582ad0312 0x15c0db87d10106)) (q (w 0x15e00a87d70a16 0x92422b80d100d5 0x1d840a186bf1262 0x32da035c15d0e9e) (w 0xcc0be80c504c6 0xf442eb87d300d6 0xab4143807b08aa 0x1d6c02b81670f42))))) (q (q (q (q (w 0x142c02084e3022e 0x1f3c3ed87d70fbe 0xac2684033802a 0x284094402b895a) (w 0xac14787d28083 0xae256801f01d6 0x15e1be800f02a5 0x1ae1788c9903d5)) (q (w 0x58402b807b95a2 0x1bfc00f84ad0056 0x1ea015c7d704ca 0x15e00f87d701d6) (w 0x36232800d0099 0x34da023c047042d 0x11e3e9804702a2 0x1b8c023800d00f5))) (q (q (w 0xac3ea805702c2 0x1f3c3eb801f02da 0x24c412481948057 0x542568105026a) (w 0x1b8c023404d8f9e 0x1f3c0b6813b001a 0x1d3c3eb804d0faa 0x3601584e302ba)) (q (w 0x112c69b80bb0151 0x1f4c18c846508a2 0x1f441e78245198a 0x1e2c02687d5001a) (w 0x1f6c3eb87d9003e 0x1d3c13286ef09c6 0xcc006c02b02ba 0x156c19f83e48057)))) (q (q (q (w 0xd240988587032e 0x105422a87a1151a 0xaac15682a707ce 0x9240bf897710de) (w 0x1d0c3ef850b12d2 0x1d6c3e787e10762 0x5743a781170eda 0x7da023c7db0fae)) (q (w 0x13604e81f3095e 0x15e3e98d8915a1 0x1f6c3eb87df0a16 0x132407440838fa2) (w 0x2746f6804d09b2 0x11c2c38083034a 0xec443f87df002a 0x1f6c3eb87cf0fc2))) (q (q (w 0x1e8405b807e808f 0x58445282ad0fa6 0x1f3c04b896902fe 0x45c3ad87df0fc2) (w 0x1aa026c15d0e9e 0x3dc3e587b3016e 0x1f4402b807f8b12 0x11c3ea804d0b0e)) (q (w 0x1f7c1d8850b10fe 0x1f3c3ed87d70fc2 0x3662026c02b008f 0x15e3e787d71262) (w 0x2c2041c15d0e9e 0x2b41e8821f055a 0x1d5c0c5878b0f42 0x81c0cd849d094e)))))))) (q (q (q (q (q (q (w 0x33dc1e582190f66 0x1f644c1850b011e 0x1f6c3eb87e10fbe 0x1cf4132867d0f9e) (w 0x6943e981170eda 0x20e27180150106 0x86a042c25f0315 0x56c13987a108aa)) (q (w 0x1f5408f87b302c2 0x1f5c3f087df0fb2 0x99438587cf0fb6 0x45c3b681430cd2) (w 0x11d405540838106 0x13543c58039047e 0xf2c24f83cf09a6 0x1f643e8850b0306))) (q (q (w 0x543ed87d70fbe 0xac0268083012f 0x1f5c137807a809b 0x1ecc057807a8107) (w 0x1f543f087d7030a 0x36c3e5409d8106 0x27403f85890fa6 0x161c3e880830faa)) (q (w 0x1f84145870b0f9e 0x45c3b681430cd2 0x1ea03fc7db0fae 0x1f5c03f81690b0e) (w 0x5cc116801a80f7 0xf7425f82370752 0x2914670809b0a62 0x6e07080af02be)))) (q (q (q (w 0x1f5424e8a0b04d9 0x4ec3d9811f040e 0x1e2c33d828480ff 0x1c2041c7d10fb6) (w 0x2bc0af826f093a 0x260c3ec807f0106 0x88c2e1407f8fc2 0x24c412481ed147a)) (q (w 0x5b44d0815d0e9e 0x4e40a9409b8fb2 0x1f4c1f380f1001e 0x26c0d280d50c32) (w 0x1f54144849d0bae 0x1ecc08f82db040e 0x1f644c1807f02c2 0x1f3c3ed87d70fc2))) (q (q (w 0x1c2c37f84e3002a 0x1db40a1866904ca 0x13403dc07b022e 0x643e7402b8056) (w 0x91c55640198fb2 0x94437185830452 0xab400c81a50faa 0x59c0b087a10156)) (q (w 0x1afc2c087d101fa 0x1f7c13281430e16 0x546db87cf0fae 0x66015857d09c6) (w 0x2aa026c57d0055 0x1fe00a8157034a 0x1294055800104c1 0x1fc3ea811f0f66))))) (q (q (q (q (w 0x1d3c02b85810fa2 0x57438586690eda 0x1f641328143022e 0x1f3c3eb87e10fbe) (w 0xac02684e3002a 0x338401c40198032 0xe60738acb030e 0x1f6412482050571)) (q (w 0x1ecc16d81430cd2 0x1f2a026c7e10f9e 0x160c093805901e6 0x1340d287d3015a) (w 0x47c3ea85810fa2 0x19a43b687610f66 0x59c0b0870b0d7e 0x9940a1811702ba))) (q (q (w 0x1f5c3f087d90072 0x138c32a80150f9e 0xac00c80398afa 0x2b404c82528033) (w 0xab4140806d0fa6 0x1f8422a80850f42 0x99437f80411362 0x8bc044402b802a)) (q (w 0x10605084ad0b1a 0xc2026c01700f1 0x3640ea8049047a 0x2b43d084550212) (w 0x8fc09081310fa6 0x1043f0804d0f16 0x1f6c3e7802b0fa2 0x99437f87d90fbe)))) (q (q (q (w 0xae00a814311c6 0x1f2c24e805d01a5 0x10242c680710dc6 0x162c3e8816d1342) (w 0x994385802b0faa 0x1f82018c7cf0fb2 0x162c3e880310206 0x1f6c3e7802b0faa)) (q (w 0xae0b689a10fb2 0x238c2c5858d0111 0xae01581690286 0x1f2a018c1f103a1) (w 0x7c40454041838e 0x1760f8859080af 0x1d12036c2090f95 0x6ec3e5407183e2))) (q (q (w 0x2160e587ca80ff 0x1f2a045c94d0f95 0x7c41e0409991d6 0x2760f88e0a8137) (w 0x1f2a04fc11d0f95 0x7c402740a1831e 0xd60f88034809f 0x1f2a054c9050f95)) (q (w 0x7c404440b19246 0x2de2c580188113 0xca023c57d008d 0x11a019c5850afa) (w 0x32019c0330b0a 0x11e01986550b0a 0xcc2c2803900f5 0x640158033808e)))))) (q (q (q (q (q (w 0x22200cc0190afe 0x1e405b803300ce 0x3600c801f001a 0x7e137804d0f15) (w 0x5c058809915bd 0x6443d980af0f16 0x1f6400f87d504a2 0x5e3f089830fb6)) (q (w 0x1f8400b804d06a9 0x1f3c3ec87d10fb6 0x3403d8033016e 0x15fc01c400d8032) (w 0x543e68019001a 0x5e0bd8276801b 0x1afc2eb80210421 0x1e7200cc1430232))) (q (q (w 0x7e421881f005e 0x1472010c16b0511 0x6a4536402b872e 0x154105402f88ca) (w 0x1d7c20940339026 0x5bc019832101c6 0xe600081a28067 0x335a023c2b30019)) (q (w 0x9f43f0404d8456 0x1d417480ce80ab 0x340f18067801a 0x1fc12d83a480eb) (w 0x1ee0068bf505a6 0x1f643ed80550fad 0x22612b800c80ab 0x3204cc2e30019)))) (q (q (q (w 0x4f400640af8386 0x1de03b800c816f 0x3205dc12f0019 0xb2400640c58256) (w 0x33e162800c819b 0x32069c2cd0019 0x4c00640d585a6 0x106020800c8027)) (q (w 0x3206cc2e90019 0xb0c00640db85ca 0x39e163800c81c7 0x32074c8ff0019) (w 0x1c400640eb940e 0x3c6088800c80e3 0x3207bc9970019 0x3034006402d805a))) (q (q (w 0x3fe55e800c81fb 0x32080cc0b0019 0x1fc00641038356 0x41658e800c80ff) (w 0x32084cbf70019 0x11c347403d807a 0x446340800c808f 0x32001c0030019)) (q (w 0x9c4006411983b2 0x47e113800c823b 0x32094c9b70019 0xbac006412b8732) (w 0x4ce258800c825f 0x3204dc09b0019 0x93400641358486 0x4ee0d7800c8273))))) (q (q (q (w 0x3209ec1e30019 0x48c006404b8096 0x496092800c8247 0x320a8c9010019) (w 0xc74006409f813e 0x31e063800c82a7 0x32050c0a10019 0x684006404f809e)) (q (w 0x5861e6800c82bf 0x320b5cbf50019 0xd400640b5816a 0x2a6054800c806b) (w 0x309a006c1070019 0x30605480770182 0x41e0e280cd04b9 0x37b401d81550015))) (w 0x77 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,1310865),(6,124258908282994),(7,14698537099),(8,517972787932028935),(9,11611234350),(10,183),(11,11437445226701466755094),(12,68308773433751125872795686),(13,623997044287575772367670091890),(14,34155954825249060334985233),(15,623991300635166644618685767694),(16,68308921007717462867148851),(17,12618608887587232473170),(18,986406525491798130),(19,15828342356412694454354),(20,990912328974418034),(21,36271907132028932963270696),(22,93468824330354),(23,136903627768015),(24,1053936882281431087),(25,56829527426905171605481103130450649110),(26,1139539360531972143),(27,9187577545773355704454),(28,72846267115958794622451826),(29,623996741539562493402816790642),(30,129207314825355),(32,11476754478),(33,522480784801194034),(35,1918668573440794230794),(36,544999332492271641),(37,124259243548786),(38,5132043911671826842771677682745459),(39,9335137997462036176943),(40,9187406389744115245071),(41,138553297944732),(42,9298240005718479364138),(43,927820147581829167),(44,47834259308566),(45,118208238657650),(46,1080992568866095151),(47,7969961829223347151000),(48,11879653422),(49,1499214),(51,1139547611029930030),(53,8855364976075572961327),(54,11879669806),(55,927840491163475983),(56,128657021624367),(57,69520835506133846121111594),(58,76473745650137980193366062),(59,98415552807026),(60,1892398),(61,579422134675060176569446064174),(62,299615645461887276137289482254),(63,819739803905843246),(64,792727004046802990),(65,8855364984874418020459),(66,134152364900398),(67,819754100241612915),(68,12148170899),(69,12617850926),(71,13577366650333239771216),(72,986407080079450226),(73,111834936590378910347878450),(74,8855473096552094556231),(75,9298276037814302589134),(76,1548469),(77,1053945678844493871),(78,1053939631060500527),(79,8670663344861400154158),(80,139099831689262),(82,579425459663894030720105799722),(83,6774919088359793276237139554197518),(84,94018043166766),(85,7896026202250874249295),(86,117659959230487),(87,15772000427),(88,11342708782),(90,1139530566989136028),(91,15771983918),(93,14698111115),(95,120410819158130),(96,68312389252322244730699822),(97,1139547610761625714),(98,14698127515),(99,2072790),(100,7261870225915882372859095769604143),(101,134704335839346),(102,12013887643),(103,12685041819),(105,12617924778),(106,11946770586),(107,1067473522573025395),(108,2072765),(109,1548461),(110,36573806464473370882072601),(111,16174710937),(112,136905305038962),(113,12685041835),(114,15436898419),(115,12684976283),(116,1458349),(117,11611226266),(118,65289927250954462520459378),(119,9298276030116244635762),(120,15772000410),(121,7261870192064704909931283600498710),(122,93696215596118192817561625),(123,120960977617043),(124,103372345154604268534816850),(125,109417084915129649931706447),(126,12617859219),(127,16980476124),(128,1548456),(129,136904365744242),(130,16979935386),(131,579424250775008486667003707506),(132,2072752),(133,9335169523761758765171),(134,1859630),(136,16980000938),(137,1139539913039601778),(139,413),(140,120960977576075),(141,1053963273782313099),(142,139104597442794),(143,846776797584769139),(144,14698094737),(145,12147966066),(146,12148097138),(147,126457662332999),(148,16980541660),(149,1053962723153600659),(150,113648325319807451179917368),(151,139104060088490),(152,14698610833),(153,11409793178),(154,16174719090),(155,1360113478899384334),(156,8855504637148823732339),(157,819748601005752435),(158,1139510772894089331),(159,517972787932479526),(160,16980459677),(161,432),(162,111834272426527470155358258),(163,307043890308155370335036063782),(164,9298212921990590636092),(165,1139547609620996210),(166,139102919475354),(167,11812413585),(168,16980000922),(169,16980476123),(171,16175030425),(172,136343267500057),(173,13892821145),(174,420),(175,940943845723931660218104897634),(176,1482912),(177,626472621396740794924316057715),(178,120960171901081),(181,12148097178),(186,424),(187,1139547610090717298),(192,124259646742642),(193,1135039054674198608),(198,463901001343385614),(201,7707625170669437038695704552898632),(209,8892366592403075424370),(211,1017933926738862194),(218,109412029908202684592807978),(220,32340684347767820887670790),(223,896306371543924375888534757391),(224,134705007009907),(226,1017933926738837618),(228,1139547610090455154),(230,1099002568590942322),(231,1540278906820018198),(233,626472622134709627167352127603),(238,986406526230118514),(239,995413729243398294),(240,517973337956999210),(243,1139547609687883890),(244,26391433527334),(245,463901001410535438),(252,968388832742522994),(253,139104395567219),(254,7505115550093174195750185911320626),(255,311),(256,1360113478899417102),(257,1360112928808026126),(262,124255217016946),(263,990912328974811250),(264,1396146674501828646),(266,851280397144834163),(272,579422134970316159343226077299),(274,626468390119487666072776704115),(276,1558295504352788506),(277,1103481976277581939),(280,132503232192657),(282,463919145969901590),(284,58830449360938),(285,486447589735653418),(287,14429716625),(296,128657490829387),(300,986407080079573106),(301,950359589014364275),(302,70730241089747271422132338),(306,428),(309,14362615831),(311,136903895810193),(314,1504246261309063238),(315,1396146124410372118),(316,1072091135083769661873400815641),(321,563012083009781840),(322,4612194984014454849553),(324,563013732679901244),(326,941321049181347888),(328,14698537113),(374,11142297321521979711530),(376,131951059410991),(426,1318928),(439,136903627784342),(464,14832836817),(466,8634062630277010899082),(516,2072733),(518,120410617741466),(526,1035942827086372998),(538,563012083009585200),(547,9150638968851158327395),(559,136903762043084),(568,136903761952921),(591,88518270001231),(672,563016481593065532),(687,16174776500),(810,16980582641),(856,136355885244595),(863,3547447),(869,13208332681418425950255),(887,3514703),(895,3514711),(901,3514715),(935,3449203),(944,3449191),(1052,6774938895399978805198602399047727),(1074,9187460452737296728210),(1087,3481959),(1088,132505177284623),(1114,3449143),(1129,3481903),(1133,3449175),(1156,1974350),(1176,128650578813027),(1199,9335151511563212128460),(1203,1918659564040838266886),(1204,138555109056627),(1217,131957099831405),(1228,3481963),(1244,14020088508102268911676),(1251,118211594215559),(1257,14564384972),(1272,1135043461982617789),(1298,120410617782426),(1306,8634067138824709456076),(1310,13356005721448725102666),(1314,11342708881),(1318,12081045550),(1328,118761685926023),(1330,1540249),(1337,15906570445),(1384,1925166),(1463,130306826453197),(1471,819738705199775883),(1480,13651153627726985224245),(1487,13208413748962376736809),(1513,1540145),(1546,1695790),(1555,124258908258418),(1565,986407629500252314),(1567,8486470663288824971398),(1593,8670987648569556943002),(1611,79170139185167),(1612,113259361722383),(1627,134155586650226),(1634,12322906976431257542726),(1643,9335151511563211866284),(1652,7969961829223346929810),(1653,1892458),(1654,868454),(1664,1974318),(1678,15975961310911032246286),(1691,139104932790386),(1704,121510733488343),(1706,11342651537),(1716,119857237680263),(1719,9298194954321929101383),(1731,126447528566823),(1738,108203104088588605979025455),(1745,1139544862251368629),(1780,76473561182727483963441355),(1782,120410953375858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1dc01289c70101 0x37b40828a4d0176 0x33c24681e68103 0x18140c0811a82ab) (w 0x69c0e68ded0076 0x46e05881728077 0x74a0b6c4471081 0x1f52044c0e30112)) (q (w 0x1f643e887d7036a 0x38c4f8808482df 0x3f402680d2810b 0x4140098066809b) (w 0xde01b810e81a7 0x2dc05484030749 0x5e6568807a821f 0x42a087c07f021e))) (q (q (w 0x42e256822514e6 0x42c0becd01012d 0xffc37f802308aa 0x2a41d2826507ce) (w 0x43c3e9807f016e 0x8e60a8179182a 0x5f425681630931 0x2dc1d2822107ee)) (q (w 0x305401180070276 0x2fc24b402380fe 0xf404f407f8952 0x354453080ef09c6) (w 0x1fc6f68029029a 0xf602080c08053 0x4643588d0112bd 0x25a04fc4ad029a)))) (q (q (q (w 0x27c68080bf982a 0xf406a802d0016 0xb60118ad109c6 0x133c1328455004d) (w 0x12b424c83850736 0xc1a013c3a507ce 0x1fc013808500da 0xb400280290fa6)) (q (w 0x8e0118c1515a2 0x340431c8de90931 0x354358817d095a 0xb400283a50046) (w 0x542002cc1515a2 0x2b440548d010112 0x2943ec40238026 0x854115863b0a9e))) (q (q (w 0x3054011800702a2 0x8e0d6800515a2 0x2b4401181ad00a9 0x9e04c8a648047) (w 0xc1a011c5810045 0x26640b74029842a 0x2b440d6802302ea 0x41405f4005800a)) (q (w 0x166808ad1000a 0x48c0b980610211 0x2dc00280bf0026 0x1f544c1823a800b) (w 0x8e3ec87e10fa2 0x25a002cd010009 0x1460a8ad1020a 0x1240b640059a02))))) (q (q (q (q (w 0x1f3423385bd0f42 0x2dbc53983e708aa 0x18fc2eb813901ae 0x5743a784ad19ae) (w 0x4c0d68d0100aa 0x5bc05b800501ce 0x2dc60a81751332 0x364026402d835a)) (q (w 0x25c568802d0142 0xb66808c1515a2 0x41c01ec0c7012d 0x305456884e3005a) (w 0xea030c0050176 0x1b609281c50102 0x1840368c150079 0xf60168ad109c6))) (q (q (w 0xf2030cb6f1469 0x2934183403d9a02 0xf9c613800d019e 0x1f443ea82510452) (w 0x99438584e3005a 0x2b440028115007a 0x19540334005982a 0x4c0b0811a801b)) (q (w 0x346808054805b 0x3600281ad0026 0x305403d403d95a2 0x3ea033cad1007a) (w 0x1f5c3e887d51262 0x1b60ba8999182a 0x19c00681051a02 0xa243ec400d95a2)))) (q (q (q (w 0x9ac02c80951ade 0x8c1f381070fa6 0x38c6138cb70bae 0xb40b9808b05aa) (w 0x48c0d680130082 0x4345688d01182a 0x3440ee826a8027 0x9dc276815e8047)) (q (w 0x1f843ed849f0306 0x1f5c3e687d90fa2 0x5d435f876d1332 0x2b446808143022e) (w 0x8c06a830d047a 0x3312011c30d182a 0x3ec24f818309d6 0x1f643e887d50fb6))) (q (q (w 0x5d437789990fae 0xc34011802d84ca 0x30540698013149a 0x34680812315a2) (w 0x40408f400d800a 0x4e01e81610162 0xa9416e85e104f1 0x75c02280470482)) (q (w 0x23c21a8a3d033a 0x1e8424f87b31262 0x1f4402a87e10fb6 0x59c3eb87cd0fb2) (w 0x1cf44cc8c150026 0x1d40a1811702ea 0x2b44062803d000a 0x1b2009cd01001a)))))) (q (q (q (q (q (w 0xf40098ad100ea 0x5da009cd01000a 0x20a011c1c902aa 0x119412c403d84de) (w 0x242020c0d1015a 0x12740c9404588ca 0xf9c1b283690926 0x49c11a805904ea)) (q (w 0xa0c28680450fa6 0x260c005803d093e 0x1f643e887e10fb6 0x45c377876d0fae) (w 0x384020860704ca 0x2ec1068c1515a2 0x3404006810d0046 0xc2a005c0050026))) (q (q (w 0x5dc0678a4d005a 0x94411483e7184e 0x99438587d10faa 0x40c6808c15022a) (w 0x2b44005800d021a 0x512002c0050026 0x54002400b86de 0xb540a487de800b)) (q (w 0x1603c8004801b 0x422009c2f100e5 0x2461f8587013a 0x21c12d80b9000e) (w 0x8e0028151018e 0x4c016c1691489 0x1405781730b0e 0x6b40118055035a)))) (q (q (q (w 0x10341ab80a28027 0x31cc03281690262 0x39413286ff0066 0x8cc056813301e2) (w 0x1400480571aaa 0x35405c8c3f0fa6 0x8e2c3813b000e 0x20e424e8541003d)) (q (w 0x24c64c87db01ee 0x9940ae86ef0e9e 0x2e461f87d30046 0xb54003823d04b6) (w 0x4ec06a858702e6 0x41400280f1023e 0x3408f401f8026 0x1d3c082823d03fa))) (q (q (w 0x4c06a801f02ba 0x18642958c3a801b 0x7e07b81c10c2e 0x10c1f785d701f1) (w 0x1bbc37f87d1014e 0xb464c801f04ca 0x96c05c8c3f0fa6 0x161c0b98007047a)) (q (w 0x3c408f813b01aa 0x210c0568016803f 0x28944dc81df0ffe 0xda00bc7db01ee) (w 0x5c3ec402388e2 0x289424e81c10046 0x22d408b876d01ee 0x1c16a800502ba))))) (q (q (q (q (w 0x5743a7800a800f 0x2cc05c802d000e 0x3540b98071047a 0x414075811f0276) (w 0x14009800d003e 0x2e1198306800f 0x57445a8d870421 0x15f40048030801b)) (q (w 0x4140a881fb010e 0x4e2be80068013 0x260028009000d 0x5e12082a70421) (w 0x442ac803f12cd 0x460c681e10472 0x440dc83251211 0x1b2c2df80170496))) (q (q (w 0x1f84498817b173e 0x1f5c4b487df0fb2 0x1d3c45a817510fe 0x4c3e6800502ba) (w 0xaa008c009000e 0x7ac0c6819d0362 0x153c44085b2802f 0x1f4411883b70a7a)) (q (w 0x2e4400b85811932 0x36543658509068a 0x1f5c3ec87e11262 0x57443f89990e9e) (w 0x164c002801302ea 0x1c00886070012 0x2f4c17640078f9a 0x2640b581ad0fae)))) (q (q (q (w 0x140ba88d3000e 0x9fc6d140078f9a 0x7a2004c171006a 0x234c100401182f6) (w 0x161c028401382ea 0x264183821303d6 0xab453287a0803f 0x1f6c00f87df025a)) (q (w 0x45c3ad87d70f9a 0x7e04c80050afa 0x440b9800b05e1 0x1f5c0d680e7015e) (w 0x5cc016806a8017 0x2c08f80db0b0e 0x15f400f87d70f9a 0x73a005c007000a))) (q (q (w 0xa4088401181e6 0x4dc1018213035a 0x7c0d680fc803f 0x7e06c817b031a) (w 0x8e0468355047d 0x234c00f85871932 0x31c00287d702ea 0x6e2005c7cd0016)) (q (w 0x2e7c2df801f8496 0x2e440c680170bb2 0x4fc1a2815d0e9e 0x5d443f8d9502f6) (w 0xc9c00f8276802f 0x5ec09f87d3015a 0x3474109814f0046 0x5ec45a814303d6))))))) (q (q (q (q (q (q (w 0x1f844988b9100aa 0x1f6c287815d0e9e 0x5d443f87d91b2a 0x7e00287d70016) (w 0x1a40fa828d0791 0x15451e8365003e 0x5d44cc85810fb6 0x4fc18c87e11262)) (q (w 0x1f5c0bd800b0fb2 0x8c64b402b800a 0x4fc1928593002e 0x7a00bc00502f6) (w 0x1f4c00b87db037e 0x266401587d1024e 0x4fc3f0893102ea 0x1f5c0bd800b0fb2))) (q (q (w 0x16ac0974017800a 0x2f406680870052 0x51c09f401f809e 0x36409e804c8053) (w 0x5ec01481ad003e 0x5c31087d70fb2 0x1f340058005000e 0x4c1098108800f)) (q (w 0x364004811f035a 0x15fc003400b800a 0x422005c00b0027 0x2c002800900de) (w 0x1614003858b0026 0x5a40014009800e 0x2e2c280068007 0x1f6c3c582f10509)))) (q (q (q (w 0x1400bc0030027 0x243f0800b0fb2 0x162c003857f0fa2 0x42003c015000e) (w 0x107407640098642 0x1c0a5400b899e 0x9740958b7e8023 0x119401c401f83ba)) (q (w 0xe841074029800e 0xcd401283730792 0x714674807708be 0xebc0318ded0096) (w 0x3d2007c00f000e 0x35a4005402583fe 0x15942a389d3020a 0x1024089800101fe))) (q (q (w 0x1c0638585002a 0xae0ac87a08017 0x1c0f380110001 0x37b425680608023) (w 0x17a016c0c702a6 0x31c00a80b50196 0x1f7c02487cc8063 0x4742eb803108aa)) (q (w 0x1e8406c857f0022 0xb400a80c70282 0x15ac4e94011800e 0x44094805d0062) (w 0x504016800101fe 0x1c00280c70016 0x1f5c011806a8017 0x542be87cd000a))))) (q (q (q (q (w 0x2400240118b0a 0xd54137801a8013 0x1f5c3ed801d0f16 0x161400580050fa2) (w 0x1c2be80110fa6 0x1f7a00dc0150f9a 0x1e8409387d701ba 0x443e98585000a)) (q (w 0x4600a87cd0036 0x1f443ec80170fc1 0x15fc008800b000a 0x714067855e802f) (w 0xa409a8015003e 0x138c002800700ba 0x1f4c05680088037 0x22d446d87610036))) (q (q (w 0x1f443e687d702ba 0x260088015002e 0x422a81a3012d 0x2ac156803b0032) (w 0x1f343eb87df02f6 0x5c27187a10fa2 0x1400580110012 0x162c000c015000e)) (q (w 0xe9c4328d368013 0x79c061800f02ee 0x161c271804b01b2 0xd2005c007018e) (w 0x32007c00501d2 0x3c11e80050056 0x42c380090016 0x26a005c0150f9a)))) (q (q (q (w 0x1413b823d01d2 0x9dc16a8020801b 0xba006c007001a 0x3406880ad03f2) (w 0x1f643f087db02f6 0x140ae88b50fae 0x161c27185810016 0x540008009000e)) (q (w 0x1f6a005c0150f9a 0x1d843e985810192 0x57401282ad116a 0x143d087d70fbe) (w 0x1f34004800b0002 0x87403e4001802a 0x1fe43fe87f5079e 0x38400287f10f1a))) (q (q (w 0x48402d87d302ae 0x54000800702ce 0x2e14880008013 0x87414285850fed) (w 0x1e343fc87ff0012 0x16c06380050fe2 0x55c00a81670242 0x2600580070002)) (q (w 0x1f84035801319d9 0x59c02d80c70fa2 0x3264004800702ae 0x1400081210016) (w 0x401380de8013 0x33ac14287d08017 0x16c06387e10b16 0x1f6c000800702ce)))))) (q (q (w 0x1e2c002800b05e2 0x56c029400d8006 0x343eb806b02ca 0x2400a80050f9a) (w 0x59c001805b018e 0x58001000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h92 h95 h96 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573788 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4053,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1153 u55 55),Z2102,(R Z3015 u114 114)⟩,⟨Z342,(R u82 Z1331 82),(R Z2297 u61 61),Z3445⟩,⟨Z588,(R u63 Z1568 63),Z2630,Z3724⟩,⟨(R Z938 u17 17),Z1898,(R u127 (R u119 Z2840 119) 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1201,(R u98 Z2148 98),Z3177⟩,⟨Z379,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2338,Z3538⟩,⟨Z637,Z1763,Z2681,Z3792⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R Z2881 u55 55),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,(R Z2196 u59 59),(R Z3229 u128 128)⟩,⟨(R u65 Z452 65),(R Z1473 u61 61),(R u63 Z2394 63),Z3589⟩,⟨Z690,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨Z1057,Z1985,(R (R Z2935 u59 59) u61 61),Z3956⟩⟩,⟨⟨Z282,Z1280,Z2253,Z3331⟩,⟨Z542,(R Z1521 u32 32),Z2525,Z3665⟩,⟨(R u112 (R u96 Z819 96) 112),(R u98 Z1841 98),(R Z2779 u50 50),Z3861⟩,⟨(R u82 Z1103 82),(R u112 Z2055 112),Z2972,(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1159 119),(R Z2111 u97 97),Z3086⟩,⟨(R Z351 u79 79),Z1343,(R Z2302 u61 61),Z3488⟩,⟨Z598,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2647,Z3738⟩,⟨Z960,Z1905,(R u127 (R u119 Z2847 119) 127),Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1216 96),(R u98 Z2160 98),(R Z3198 u61 61)⟩,⟨(R u1 Z420 1),Z1402,(R u112 Z2356 112),Z3543⟩,⟨Z653,(R Z1768 u33 33),Z2692,Z3801⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R u119 Z2888 119),Z3930⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4160,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1248,Z2211,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z486,Z1490,(R u112 Z2474 112),Z3595⟩,⟨Z697,(R u34 Z1810 34),Z2736,Z3832⟩,⟨Z1064,(R Z2006 u111 111),Z2948,Z3960⟩⟩,⟨⟨Z300,(R Z1286 u81 81),Z2257,Z3339⟩,⟨Z554,(R u96 Z1530 96),Z2594,Z3682⟩,⟨(R u112 (R u96 Z823 96) 112),Z1855,Z2789,Z3866⟩,⟨(R u82 Z1115 82),Z2067,(R Z2989 u50 50),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),(R Z2116 u97 97),(R Z3096 u59 59)⟩,⟨Z359,(R Z1364 u59 59),Z2320,Z3496⟩,⟨(R Z616 u92 92),(R u98 Z1735 98),Z2655,Z3763⟩,⟨(R Z966 u81 81),(R u34 Z1912 34),(R u119 Z2855 119),Z3907⟩⟩,⟨⟨⟨Z159,Z4128,Z159,Z159⟩,Z1224,Z2171,Z3220⟩,⟨(R u65 Z434 65),Z1414,Z2361,Z3564⟩,⟨(R Z665 u79 79),Z1781,(R Z2696 u114 114),Z3808⟩,⟨Z1027,Z1959,Z2901,Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1260 u17 17),(R (R Z2221 u111 111) u123 123),Z3317⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3620⟩,⟨Z723,(R u98 Z1827 98),Z2755,Z3839⟩,⟨(R Z1072 u81 81),Z2030,(R (R Z2961 u123 123) u125 125),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z307,(R u18 Z1297 18),Z2265,Z3384⟩,⟨(R Z561 u79 79),Z1536,(R (R Z2615 u55 55) u59 59),Z3688⟩,⟨(R u82 Z910 82),(R Z1874 u33 33),Z2799,Z3875⟩,⟨Z1129,Z2080,Z2995,Z4038⟩⟩⟩,⟨⟨⟨⟨Z113,Z4110,Z113,Z113⟩,Z1188,(R u34 Z2128 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z369,(R (R Z1388 u92 92) u95 95),(R (R Z2326 u111 111) u125 125),Z3521⟩,⟨Z625,Z1746,Z2666,Z3786⟩,⟨(R u18 Z972 18),Z1929,Z2876,Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4132,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1228 96),(R Z2191 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R Z1469 u61 61),(R u112 Z2369 112),Z3575⟩,⟨(R Z670 u79 79),(R Z1794 u97 97),Z2710,Z3817⟩,⟨Z1039,(R Z1979 u55 55),Z2922,Z3949⟩⟩,⟨⟨Z249,Z1268,Z2233,Z3323⟩,⟨Z522,Z1507,Z2488,Z3639⟩,⟨(R u96 Z815 96),(R u98 Z1837 98),Z2762,Z3854⟩,⟨(R u18 Z1081 18),(R u112 Z2046 112),Z2966,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R Z326 u15 15),Z1311,Z2269,Z3403⟩,⟨Z581,(R u96 Z1541 96),(R u119 Z2621 119),Z3718⟩,⟨Z926,Z1887,(R Z2804 u114 114),Z3879⟩,⟨Z1140,Z2093,Z3004,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4054,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1154 u55 55),Z2103,(R Z3016 u114 114)⟩,⟨(R Z347 u79 79),(R u82 Z1332 82),(R Z2299 u61 61),Z3446⟩,⟨Z590,(R u63 Z1571 63),(R u119 Z2632 119),Z3733⟩,⟨Z948,(R Z1900 u97 97),(R u127 (R u119 Z2841 119) 127),Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1203 u32 32),(R u98 Z2151 98),Z3195⟩,⟨Z403,(R (R Z1393 u95 95) u123 123),Z2339,Z3539⟩,⟨Z638,Z1764,Z2682,Z3794⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R Z2883 u55 55),Z3924⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4157,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,Z2198,(R u63 Z3235 63)⟩,⟨Z460,Z1478,(R u63 Z2396 63),Z3591⟩,⟨Z691,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨Z1058,(R u119 Z1987 119),(R (R Z2938 u59 59) u61 61),Z3957⟩⟩,⟨⟨(R Z294 u66 66),(R Z1282 u81 81),(R u112 Z2254 112),Z3333⟩,⟨Z546,(R u96 Z1527 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3670⟩,⟨(R u96 Z820 96),Z1850,Z2781,Z3862⟩,⟨(R u82 Z1107 82),(R u112 Z2057 112),Z2975,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4061,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u119 Z1162 119),(R Z2112 u97 97),(R Z3092 u59 59)⟩,⟨(R Z352 u79 79),Z1346,Z2307,Z3489⟩,⟨Z613,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2652,Z3739⟩,⟨Z961,(R u34 Z1906 34),(R u127 (R u119 Z2849 119) 127),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1217 96),(R u98 Z2161 98),(R Z3199 u61 61)⟩,⟨(R u1 Z421 1),Z1403,(R u112 Z2357 112),Z3547⟩,⟨Z654,Z1777,Z2693,Z3803⟩,⟨(R Z1021 u92 92),(R u98 Z1950 98),(R u119 Z2889 119),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1251,(R (R Z2217 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨(R Z507 u66 66),(R Z1494 u95 95),(R u112 Z2476 112),Z3596⟩,⟨Z700,(R u34 Z1813 34),(R u119 Z2739 119),Z3833⟩,⟨Z1069,Z2011,Z2958,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z303,Z1288,Z2258,Z3341⟩,⟨Z558,Z1533,Z2597,Z3683⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1860,Z2793,Z3868⟩,⟨(R u82 Z1119 82),Z2070,(R Z2990 u50 50),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,Z2117,Z3111⟩,⟨Z360,(R Z1366 u59 59),(R (R Z2323 u111 111) u125 125),Z3500⟩,⟨(R Z617 u92 92),(R u98 Z1736 98),Z2656,Z3765⟩,⟨(R Z969 u81 81),(R u34 Z1916 34),Z2859,Z3908⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4129,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u96 Z1225 96),Z2175,Z3221⟩,⟨(R u65 Z440 65),Z1447,Z2363,Z3570⟩,⟨(R Z666 u79 79),Z1789,(R Z2697 u114 114),Z3809⟩,⟨Z1032,Z1965,(R Z2911 u128 128),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3318⟩,⟨Z516,(R (R Z1499 u95 95) u125 125),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3632⟩,⟨Z777,(R u98 Z1828 98),Z2756,Z3840⟩,⟨(R Z1074 u81 81),(R u112 Z2039 112),(R Z2962 u123 123),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z310,(R u18 Z1299 18),(R u112 Z2266 112),Z3395⟩,⟨(R Z563 u79 79),(R u96 Z1538 96),(R (R Z2616 u55 55) u59 59),Z3697⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,(R Z2800 u114 114),Z3876⟩,⟨Z1130,Z2083,Z2997,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1189,(R u34 Z2131 34),(R (R Z3121 u92 92) u123 123)⟩,⟨Z374,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3524⟩,⟨Z626,Z1751,(R Z2671 u50 50),Z3787⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),Z2877,Z3916⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1231,(R Z2193 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R Z1470 u61 61),(R u112 Z2370 112),Z3577⟩,⟨Z671,(R Z1795 u97 97),Z2719,Z3823⟩,⟨(R Z1044 u17 17),(R Z1982 u55 55),Z2932,Z3950⟩⟩,⟨⟨Z261,Z1273,Z2243,Z3325⟩,⟨Z528,Z1510,Z2499,Z3641⟩,⟨(R u112 Z816 112),(R u98 Z1838 98),Z2767,Z3858⟩,⟨(R u18 Z1087 18),(R u112 Z2051 112),Z2968,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z329,(R u82 Z1319 82),Z2273,Z3436⟩,⟨Z585,(R u96 Z1542 96),Z2623,Z3719⟩,⟨Z935,Z1888,(R Z2805 u114 114),Z3880⟩,⟨Z1141,Z2094,Z3007,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1155 u55 55),Z2106,(R Z3017 u114 114)⟩,⟨(R Z348 u79 79),(R Z1337 u92 92),(R Z2300 u61 61),Z3456⟩,⟨Z591,(R u96 Z1646 96),(R u119 Z2633 119),Z3735⟩,⟨Z951,(R Z1901 u97 97),(R u127 (R u119 Z2843 119) 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1210 96),(R u98 Z2154 98),Z3196⟩,⟨Z405,Z1397,Z2348,Z3540⟩,⟨(R Z644 u15 15),Z1765,Z2690,Z3799⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R Z2884 u55 55),Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1245,Z2200,(R u63 Z3236 63)⟩,⟨Z471,Z1479,(R u63 Z2399 63),Z3593⟩,⟨Z694,(R u34 Z1802 34),(R u119 Z2729 119),Z3830⟩,⟨Z1059,(R u119 Z1990 119),Z2946,Z3958⟩⟩,⟨⟨(R Z298 u66 66),(R Z1283 u81 81),(R u112 Z2255 112),Z3335⟩,⟨Z547,(R u96 Z1528 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3677⟩,⟨(R u112 Z821 112),Z1852,Z2787,Z3863⟩,⟨(R u82 Z1109 82),Z2060,Z2977,Z4029⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,(R u119 Z1168 119),(R Z2114 u97 97),(R Z3093 u59 59)⟩,⟨Z353,Z1355,Z2309,Z3491⟩,⟨(R Z614 u92 92),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2653,Z3741⟩,⟨Z963,(R u34 Z1910 34),(R u127 (R u119 Z2850 119) 127),Z3901⟩⟩,⟨⟨⟨Z146,Z4123,Z146,Z146⟩,(R u96 Z1222 96),Z2166,(R Z3200 u61 61)⟩,⟨(R u1 Z423 1),Z1404,(R u112 Z2358 112),Z3553⟩,⟨Z663,Z1779,(R Z2694 u114 114),Z3805⟩,⟨Z1023,Z1955,(R u119 Z2891 119),Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1254,(R (R Z2219 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),(R u112 Z2479 112),Z3601⟩,⟨Z701,Z1824,(R Z2751 u125 125),Z3835⟩,⟨(R Z1070 u81 81),Z2018,(R (R Z2959 u123 123) u125 125),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z304,(R u18 Z1293 18),(R u112 Z2261 112),Z3342⟩,⟨(R Z559 u79 79),Z1534,Z2598,Z3684⟩,⟨(R u82 Z906 82),Z1866,Z2794,Z3873⟩,⟨(R u82 Z1120 82),Z2074,Z2992,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1185,(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z365,(R Z1367 u59 59),(R Z2324 u111 111),Z3505⟩,⟨Z618,(R u98 Z1739 98),Z2664,Z3774⟩,⟨Z970,(R u34 Z1917 34),Z2870,Z3912⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4130,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u96 Z1226 96),Z2177,Z3222⟩,⟨(R u65 Z441 65),Z1452,(R u112 Z2367 112),Z3572⟩,⟨(R Z667 u79 79),Z1790,Z2700,Z3810⟩,⟨Z1037,Z1969,Z2912,Z3944⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,Z2223,Z3319⟩,⟨Z520,Z1500,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3633⟩,⟨Z788,(R u98 Z1829 98),Z2757,Z3841⟩,⟨Z1076,(R u112 Z2042 112),(R (R Z2964 u123 123) u125 125),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z316,(R u18 Z1303 18),(R u112 Z2267 112),Z3397⟩,⟨(R Z564 u79 79),(R u96 Z1539 96),(R (R Z2619 u55 55) u59 59),Z3706⟩,⟨Z917,Z1882,(R Z2801 u114 114),Z3877⟩,⟨Z1132,(R Z2089 u33 33),Z2998,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R u34 Z2134 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z377,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2329,Z3534⟩,⟨Z627,Z1752,(R Z2673 u50 50),Z3789⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),Z2878,Z3917⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4154,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,(R Z2194 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R Z1471 u61 61),(R u112 Z2371 112),Z3578⟩,⟨Z676,(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R Z1046 u17 17),(R Z1983 u55 55),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨Z262,Z1274,(R u112 Z2250 112),Z3327⟩,⟨Z532,Z1519,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3644⟩,⟨(R u96 Z817 96),(R u98 Z1839 98),Z2768,Z3859⟩,⟨(R u18 Z1089 18),(R u112 Z2052 112),Z2969,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z330,(R u82 Z1322 82),Z2276,Z3437⟩,⟨Z586,Z1551,Z2624,Z3721⟩,⟨Z936,Z1892,(R u127 (R u119 Z2834 119) 127),Z3881⟩,⟨Z1146,Z2096,Z3010,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,Z2109,Z3071⟩,⟨(R Z350 u79 79),Z1341,(R Z2301 u61 61),Z3458⟩,⟨Z592,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z2644 u123 123),Z3737⟩,⟨Z952,(R Z1903 u97 97),(R u127 (R u119 Z2846 119) 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1213 96),(R u98 Z2157 98),Z3197⟩,⟨(R u1 Z417 1),Z1398,Z2349,Z3542⟩,⟨Z652,Z1766,Z2691,Z3800⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R u119 Z2886 119),Z3929⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1247,Z2205,(R u63 Z3246 63)⟩,⟨Z472,Z1481,(R u112 Z2472 112),Z3594⟩,⟨Z695,(R u34 Z1803 34),(R u119 Z2730 119),Z3831⟩,⟨Z1063,(R u119 Z1994 119),Z2947,Z3959⟩⟩,⟨⟨(R Z299 u66 66),(R Z1285 u81 81),(R u112 Z2256 112),Z3337⟩,⟨Z548,(R u96 Z1529 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3680⟩,⟨(R u112 (R u96 Z822 96) 112),Z1854,Z2788,Z3864⟩,⟨(R u82 Z1113 82),Z2064,Z2978,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 Z1174 119),(R Z2115 u97 97),(R Z3094 u59 59)⟩,⟨Z356,(R Z1363 u59 59),Z2311,Z3495⟩,⟨(R Z615 u92 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2654,Z3756⟩,⟨(R Z964 u81 81),(R u34 Z1911 34),(R u127 (R u119 Z2852 119) 127),Z3902⟩⟩,⟨⟨⟨Z158,Z4127,Z158,Z158⟩,(R u96 Z1223 96),Z2170,(R Z3201 u61 61)⟩,⟨Z429,Z1410,(R u112 Z2359 112),Z3560⟩,⟨Z664,Z1780,(R Z2695 u114 114),Z3806⟩,⟨Z1025,Z1958,(R u119 Z2892 119),Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1259 u17 17),(R Z2220 u123 123),(R u63 Z3269 63)⟩,⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3613⟩,⟨Z716,(R u98 Z1826 98),Z2753,Z3837⟩,⟨(R Z1071 u81 81),Z2021,(R (R Z2960 u123 123) u125 125),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z306,(R u18 Z1296 18),(R u112 Z2262 112),Z3349⟩,⟨(R Z560 u79 79),Z1535,Z2610,Z3686⟩,⟨(R u82 Z907 82),Z1867,Z2795,Z3874⟩,⟨Z1126,Z2076,Z2994,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4109,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1186,(R u34 Z2122 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z366,Z1381,(R (R Z2325 u111 111) u125 125),Z3517⟩,⟨Z624,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2665,Z3784⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z2872,Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4131,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1227,Z2181,Z3223⟩,⟨(R u65 Z443 65),Z1455,(R u112 Z2368 112),Z3574⟩,⟨(R Z668 u79 79),Z1792,Z2707,Z3813⟩,⟨Z1038,Z1971,Z2920,Z3945⟩⟩,⟨⟨⟨Z244,Z4167,Z244,Z244⟩,Z1267,Z2231,Z3321⟩,⟨Z521,Z1506,(R (R u112 Z2487 112) u128 128),Z3635⟩,⟨Z814,(R u98 Z1836 98),Z2761,Z3848⟩,⟨(R u18 Z1077 18),(R u112 Z2045 112),Z2965,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z319,(R u18 Z1306 18),(R u112 Z2268 112),Z3399⟩,⟨Z580,(R u96 Z1540 96),(R (R Z2620 u55 55) u59 59),Z3716⟩,⟨Z924,Z1886,(R Z2802 u114 114),Z3878⟩,⟨Z1135,Z2091,Z3003,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4113,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1198,(R u98 Z2145 98),(R (R Z3123 u92 92) u128 128)⟩,⟨Z378,(R (R Z1391 u92 92) u123 123),Z2336,Z3536⟩,⟨Z628,Z1754,Z2678,Z3791⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R Z2880 u55 55),Z3918⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1236,(R Z2195 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R Z1472 u61 61),Z2380,Z3579⟩,⟨Z687,Z1799,(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨Z1051,(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61),Z3955⟩⟩,⟨⟨Z263,Z1277,Z2252,Z3328⟩,⟨Z541,Z1520,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3652⟩,⟨(R u112 Z818 112),(R u98 Z1840 98),Z2769,Z3860⟩,⟨Z1100,(R u112 Z2054 112),Z2971,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z333,(R u82 Z1323 82),Z2294,Z3439⟩,⟨Z587,(R u63 Z1566 63),(R u119 Z2627 119),Z3722⟩,⟨Z937,Z1893,(R u127 (R u119 Z2837 119) 127),Z3882⟩,⟨(R Z1151 u55 55),Z2097,(R Z3013 u114 114),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
